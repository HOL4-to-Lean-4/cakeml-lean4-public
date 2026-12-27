import CakeML.Aux.M20PartF.Basic

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

variable {s t : state α β γ} {r : fmap Nat (word_loc α)}

theorem grow_var (hr : SUBMAP s.regs r) {v x} (h : get_var v s = some x) :
    get_var v {s with regs := r} = some x := by
  simp only [get_var,FLOOKUP] at *
  have hh := hr v (by simp [FDOM,h])
  cases he : r.look v <;> simp [FDOM,FAPPLY,h,he] at hh
  exact congrArg some hh.symm

theorem grow_vars (hr : SUBMAP s.regs r) {vs xs} (h : get_vars vs s = some xs) :
    get_vars vs {s with regs := r} = some xs := by
  induction vs generalizing xs with
  | nil => exact h
  | cons v vs ih =>
    rw [get_vars] at h ⊢
    split at h <;> try contradiction
    rename_i x l hv hl
    rw [grow_var hr hv, ih hl]
    exact h

theorem grow_exp (hr : SUBMAP s.regs r) {e x} (h : word_exp s e = some x) :
    word_exp {s with regs := r} e = some x := by
  cases e with
  | Const | Lookup => rw [word_exp] at h ⊢; exact h
  | Var v =>
    rw [word_exp] at h ⊢
    split at h <;> try contradiction
    rename_i w hv
    rw [grow_var hr hv]
    exact h
  | Load a =>
    rw [word_exp] at h ⊢
    split at h <;> try contradiction
    rename_i w ha
    rw [grow_exp hr ha]
    exact h
  | Shift sh a b =>
    rw [word_exp] at h ⊢
    split at h <;> try contradiction
    rename_i u v ha hb
    rw [grow_exp hr ha,grow_exp hr hb]
    exact h
  | Op op es =>
    simp only [word_exp] at h ⊢
    split at h <;> try contradiction
    rename_i hall
    have hm : es.map (word_exp {s with regs := r}) = es.map (word_exp s) := by
      apply List.map_congr_left
      intro a ha
      have hx : (word_exp s a).isSome := (List.all_eq_true.mp hall) _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hx
      rw [grow_exp hr hy,hy]
    rw [hm,if_pos hall]
    exact h
termination_by sizeOf e
decreasing_by all_goals first | decreasing_tactic | have := List.sizeOf_lt_of_mem ha; omega

theorem upd {f g : fmap Nat (word_loc α)} (h : SUBMAP f g) (n : Nat) (v : word_loc α) :
    SUBMAP (FUPDATE f (n,v)) (FUPDATE g (n,v)) := by
  intro i
  specialize h i
  simp only [FDOM,FAPPLY,FUPDATE] at *
  split <;> simp_all


def grows (s t : state α β γ) (r : fmap Nat (word_loc α)) (i : asm.inst) :=
  ∃ r', inst i {s with regs := r} = some {t with regs := r'} ∧ SUBMAP t.regs r'

theorem grow_assign (hr : SUBMAP s.regs r) {v e} (h : assign v e s = some t) :
    ∃ r', assign v e {s with regs := r} = some {t with regs := r'} ∧ SUBMAP t.regs r' := by
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_,by rw [assign,grow_exp hr hw]; rfl,upd hr v (Word w)⟩

theorem grow_arith (hr : SUBMAP s.regs r) (a : asm.arith) (h : inst (.Arith a) s = some t) :
    grows s t r (.Arith a) := by
  unfold grows
  cases a
  case Binop op d i ri =>
    cases ri
    case Imm => simp only [inst] at h ⊢; exact grow_assign hr h
    case Reg j =>
      cases op <;> simp only [inst, reduceCtorEq, implies_true, not_false_eq_true] at h ⊢
      all_goals try exact grow_assign hr h
      by_cases he : i = j
      · rw [if_pos he] at h ⊢
        obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_,by rw [grow_var hr hx]; rfl,upd hr d x⟩
      · rw [if_neg he] at h ⊢
        exact grow_assign hr h
  case Shift => simp only [inst] at h ⊢; exact grow_assign hr h
  all_goals
    rw [inst] at h ⊢
    split at h <;> try contradiction
    rename_i hv
    rw [grow_vars hr hv]
    simp only at h ⊢
    first
    | cases h
    | split at h <;> try contradiction
      rename_i hp
      first | rw [if_pos hp] | rw [if_neg hp]
      cases h
    first
    | exact ⟨_,rfl,upd hr _ _⟩
    | exact ⟨_,rfl,upd (upd hr _ _) _ _⟩


theorem grow_mem (hr : SUBMAP s.regs r) (op : asm.memop) (i a : Nat) (off : Int)
    (h : inst (.Mem op i (.Addr a off)) s = some t) :
    grows s t r (.Mem op i (.Addr a off)) := by
  unfold grows
  cases op <;> rw [inst] at h ⊢ <;> try contradiction
  all_goals
    first
    | obtain ⟨w,hw,hm⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hm
      refine ⟨_,?_,upd hr i _⟩
      rw [grow_exp hr hw,Option.bind_some]
      simp only [mem_load] at hx ⊢
      rw [hx]; rfl
    | split at h <;> try contradiction
      rename_i he hv
      rw [grow_exp hr he, grow_var hr hv]
      first
      | simp only [mem_store,Option.map_id] at h ⊢
        split at h <;> try contradiction
        rename_i hp
        cases h
        exact ⟨_,by simp [hp],hr⟩
      | obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_,by simp only [hx]; rfl,hr⟩

theorem grow_fp (hr : SUBMAP s.regs r) (op : asm.fp)
    (h : inst (.FP op) s = some t) : grows s t r (.FP op) := by
  unfold grows
  cases op <;> rw [inst] at h ⊢
  case FPMovFromReg =>
    split at h
    · rename_i hp
      rw [if_pos hp]
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      cases x <;> simp only at h <;> try contradiction
      cases h
      exact ⟨_, by rw [grow_var hr hx]; rfl,hr⟩
    · rename_i hp
      rw [if_neg hp]
      split at h <;> try contradiction
      rename_i h₁ h₂
      cases h
      exact ⟨_, by rw [grow_var hr h₁,grow_var hr h₂]; rfl,hr⟩
  case FPMovToReg =>
    obtain ⟨x,hx,h⟩ := Option.map_eq_some_iff.mp h
    simp only [get_fp_var] at hx ⊢
    rw [hx,Option.map_some]
    split at h <;> rename_i hp
    · rw [if_pos hp]; cases h; exact ⟨_,rfl,upd hr _ _⟩
    · rw [if_neg hp]; cases h; exact ⟨_,rfl,upd (upd hr _ _) _ _⟩
  case FPFromInt =>
    split at h <;> rename_i hp
    · rw [if_pos hp]
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_,by simp only [get_fp_var] at hx ⊢; rw [hx]; rfl,hr⟩
    · rw [if_neg hp]
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_,by simp only [get_fp_var] at hx ⊢; rw [hx]; rfl,hr⟩
  case FPToInt =>
    simp only [get_fp_var] at h ⊢
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i he
    rw [if_pos he]
    split at h <;> rename_i hp
    · cases h; exact ⟨_,by rw [if_pos hp]; rfl,hr⟩
    · obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_,by simp only [hp,hx,↓reduceIte]; rfl,hr⟩
  all_goals
    simp only [get_fp_var] at h ⊢
    repeat
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      rw [hx,Option.bind_some]
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hx,Option.map_some]
    first | exact ⟨_,rfl,hr⟩ | exact ⟨_,rfl,upd hr _ _⟩

theorem grow_inst (hr : SUBMAP s.regs r) (i : asm.inst)
    (h : inst i s = some t) : grows s t r i := by
  cases i with
  | Skip => rw [inst] at h; cases h; exact ⟨_,by rw [inst],hr⟩
  | Const => unfold grows; rw [inst] at h ⊢; exact grow_assign hr h
  | Arith a => exact grow_arith hr a h
  | Mem op i a => cases a; exact grow_mem hr op i _ _ h
  | FP op => exact grow_fp hr op h

end Aux.M20PartF
