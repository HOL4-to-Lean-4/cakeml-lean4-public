import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Compiler.Backend.WordAlloc

open Classical
noncomputable section
namespace Aux.M12PartJ
open HOL wordSem wordLang word_alloc
set_option pp.structureInstances false

/-- Two local environments agree on the names in `L`. -/
def agree {β : Type} (L : HOL.num_set) (s t : HOL.num_map β) : Prop :=
  ∀ n v, sptree.lookup n L = some () → sptree.lookup n s = some v → sptree.lookup n t = some v

theorem agree_domain {β : Type} (L : HOL.num_set) (s t : HOL.num_map β) :
    agree L s t ↔ ∀ n v, sptree.domain L n → sptree.lookup n s = some v → sptree.lookup n t = some v := by
  unfold agree
  constructor
  · intro h n v hn
    obtain ⟨_,hu⟩ := (Aux.domain_iff _ _).mp hn
    exact h n v hu
  · intro h n v hn
    exact h n v ((Aux.domain_iff _ _).mpr ⟨_,hn⟩)

theorem get_vars_mono {α C F : Type} (ls : List Nat) (s s' : state α C F) (xs : List (word_loc α))
    (h : get_vars ls s = some xs)
    (hr : ∀ n ∈ ls, ∀ v, sptree.lookup n s.locals = some v → sptree.lookup n s'.locals = some v) :
    get_vars ls s' = some xs := by
  induction ls generalizing xs with
  | nil => exact h
  | cons a ls ih =>
    cases ha : get_var a s with
    | none => simp [get_vars,ha] at h
    | some v =>
      cases ht : get_vars ls s with
      | none => simp [get_vars,ha,ht] at h
      | some vs =>
        have ha' : get_var a s' = some v := hr a (by simp) v ha
        have ht' := ih vs ht (fun n hn => hr n (by simp [hn]))
        simpa only [get_vars,ha,ht,ha',ht'] using h

theorem op_mono {α C F : Type} (s s' : state α C F) (b : asm.binop) (x y : wordLang.exp) (w : word_loc α)
    (h : word_exp s (.Op b [x,y]) = some w)
    (hx : ∀ v, word_exp s x = some v → word_exp s' x = some v)
    (hy : ∀ v, word_exp s y = some v → word_exp s' y = some v) :
    word_exp s' (.Op b [x,y]) = some w := by
  cases h1 : word_exp s x with
  | none => simp [word_exp,the_words,h1] at h
  | some a =>
    cases h2 : word_exp s y with
    | none => cases a <;> simp [word_exp,the_words,h1,h2] at h
    | some c =>
      simp only [word_exp,List.map_cons,List.map_nil,h1,h2,hx a h1,hy c h2] at h ⊢
      exact h

theorem shift_mono {α C F : Type} (s s' : state α C F) (b : ast.shift) (x y : wordLang.exp) (w : word_loc α)
    (h : word_exp s (.Shift b x y) = some w)
    (hx : ∀ v, word_exp s x = some v → word_exp s' x = some v)
    (hy : ∀ v, word_exp s y = some v → word_exp s' y = some v) :
    word_exp s' (.Shift b x y) = some w := by
  cases h1 : word_exp s x with
  | none => simp [word_exp,h1] at h
  | some a =>
    cases h2 : word_exp s y with
    | none => cases a <;> simp [word_exp,h1,h2] at h
    | some c =>
      simp only [word_exp,h1,h2,hx a h1,hy c h2] at h ⊢
      exact h

theorem var_mono {α C F : Type} (s s' : state α C F) (n : Nat)
    (hr : ∀ v, sptree.lookup n s.locals = some v → sptree.lookup n s'.locals = some v) :
    ∀ v, word_exp s (.Var n) = some v → word_exp s' (.Var n) = some v := by
  simpa only [word_exp,get_var] using hr

theorem const_mono {α C F : Type} (s s' : state α C F) (i : Int) :
    ∀ v, word_exp s (.Const i) = some v → word_exp s' (.Const i) = some v := by
  simp only [word_exp]; exact fun _ h => h

theorem inst_live {α C F : Type} (bits : Nat) (hb : bits = HOL.dimindex α) (i : asm.inst)
    (st s1 : state α C F) (t : HOL.num_map (word_loc α))
    (ts : HOL.fmap stackLang.store_name (word_loc α)) (live : HOL.num_set)
    (h : inst i st = some s1) (ha : agree (get_live_inst bits i live) st.locals t) :
    ∃ t', inst i {st with locals := t, store := ts} = some {s1 with locals := t', store := ts} ∧
      s1.store = st.store ∧ agree live s1.locals t' := by
  cases i with
  | Skip => cases h; exact ⟨t,rfl,rfl,ha⟩
  | Const r j =>
    simp only [inst,assign,word_exp,Option.map_some,Option.some.injEq] at h
    subst h
    refine ⟨sptree.insert r (.Word (HOL.i2w j)) t,by simp only [inst,assign,word_exp,Option.map_some]; rfl,rfl,?_⟩
    intro n v hl hv
    have hn := ha n v
    simp only [get_live_inst,set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
    grind
  | Arith a =>
    have key : ∀ (r : Nat) (e : wordLang.exp), assign r e st = some s1 →
        (∀ w, word_exp st e = some w → word_exp {st with locals := t, store := ts} e = some w) →
        agree (sptree.delete r live) st.locals t →
        ∃ t', assign r e {st with locals := t, store := ts} = some {s1 with locals := t', store := ts} ∧
          s1.store = st.store ∧ agree live s1.locals t' := by
      intro r e he hw hag
      unfold assign at he ⊢
      cases hx : word_exp st e with
      | none => simp [hx] at he
      | some w =>
        simp only [hx,Option.map_some,Option.some.injEq] at he
        subst he
        refine ⟨sptree.insert r w t,by simp only [hw w hx,Option.map_some]; rfl,rfl,?_⟩
        intro n v hl hv
        have hn := hag n v
        simp only [set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
        grind
    cases a with
    | Binop b r1 r2 ri =>
      cases ri with
      | Reg r3 =>
        refine key r1 _ h (fun w hw => op_mono _ _ _ _ _ _ hw (var_mono _ _ _ ?_) (var_mono _ _ _ ?_)) ?_
        · intro v; exact ha r2 v (by simp [get_live_inst,Aux.lookup_insert])
        · intro v; exact ha r3 v (by simp [get_live_inst,Aux.lookup_insert])
        · intro n v hl; exact ha n v (by simp only [get_live_inst,Aux.lookup_insert]; grind)
      | Imm j =>
        refine key r1 _ h (fun w hw => op_mono _ _ _ _ _ _ hw (var_mono _ _ _ ?_) (const_mono _ _ _)) ?_
        · intro v; exact ha r2 v (by simp [get_live_inst,Aux.lookup_insert])
        · intro n v hl; exact ha n v (by simp only [get_live_inst,Aux.lookup_insert]; grind)
    | Shift b r1 r2 ri =>
      cases ri with
      | Reg r3 =>
        refine key r1 _ h (fun w hw => shift_mono _ _ _ _ _ _ hw (var_mono _ _ _ ?_) (var_mono _ _ _ ?_)) ?_
        · intro v; exact ha r2 v (by simp [get_live_inst,Aux.lookup_insert])
        · intro v; exact ha r3 v (by simp [get_live_inst,Aux.lookup_insert])
        · intro n v hl; exact ha n v (by simp only [get_live_inst,Aux.lookup_insert]; grind)
      | Imm j =>
        refine key r1 _ h (fun w hw => shift_mono _ _ _ _ _ _ hw (var_mono _ _ _ ?_) (const_mono _ _ _)) ?_
        · intro v; exact ha r2 v (by simp [get_live_inst,Aux.lookup_insert])
        · intro n v hl; exact ha n v (by simp only [get_live_inst,Aux.lookup_insert]; grind)
    | _ =>
      simp only [inst] at h ⊢
      split at h
      case h_2 => cases h
      rename_i hg
      rw [get_vars_mono _ _ {st with locals := t, store := ts} _ hg (by
        intro n hn v
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
        exact ha n v (by simp only [get_live_inst,Aux.lookup_insert]; grind))]
      dsimp only at h ⊢
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (simp only [Option.some.injEq] at h
           subst h
           try simp only [*,if_true,if_false]
           refine ⟨_,rfl,rfl,?_⟩
           intro n v hl hv
           have hn := ha n v
           simp only [get_live_inst,set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
           grind)
  | Mem m r a =>
    obtain ⟨a,off⟩ := a
    cases m <;> simp only [inst] at h ⊢ <;> try (cases h; done)
    all_goals
      split at h
      case h_2 => cases h
    all_goals
      first
      | (rename_i w hw
         rw [op_mono _ {st with locals := t, store := ts} _ _ _ _ hw
          (var_mono _ _ _ (fun v => ha a v (by simp [get_live_inst,Aux.lookup_insert]))) (const_mono _ _ _)]
         simp only [mem_load,Option.map_eq_some_iff] at h ⊢
         obtain ⟨x,hx,h⟩ := h
         subst h
         refine ⟨sptree.insert r _ t,⟨x,hx,rfl⟩,rfl,?_⟩
         intro n v hl hv
         have hn := ha n v
         simp only [get_live_inst,set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
         grind)
      | (rename_i w x hw hx
         rw [op_mono _ {st with locals := t, store := ts} _ _ _ _ hw
          (var_mono _ _ _ (fun v => ha a v (by simp [get_live_inst,Aux.lookup_insert]))) (const_mono _ _ _),
          show get_var r {st with locals := t, store := ts} = _ from
            ha r _ (by simp only [get_live_inst,Aux.lookup_insert]; grind) hx]
         have hag : agree live st.locals t := fun n v hl => ha n v (by
           simp only [get_live_inst,Aux.lookup_insert]; grind)
         simp only [mem_store,Option.map_eq_some_iff] at h ⊢
         first
         | (obtain ⟨m,hm,h⟩ := h
            subst h
            exact ⟨t,⟨m,hm,rfl⟩,rfl,hag⟩)
         | (split at h
            next hd =>
              cases h
              exact ⟨t,by rw [if_pos hd],rfl,hag⟩
            next => cases h))
  | FP f =>
    cases f
    case FPMovToReg r1 r2 d =>
      simp only [inst,Option.map_eq_some_iff] at h ⊢
      obtain ⟨x,hx,h⟩ := h
      by_cases h64 : HOL.dimindex α = 64
      · rw [if_pos h64] at h
        subst h
        refine ⟨_,⟨x,hx,by rw [if_pos h64]; rfl⟩,rfl,?_⟩
        intro n v hl hv
        have hn := ha n v
        simp only [get_live_inst,hb,h64,if_true,set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
        grind
      · rw [if_neg h64] at h
        subst h
        refine ⟨_,⟨x,hx,by rw [if_neg h64]; rfl⟩,rfl,?_⟩
        intro n v hl hv
        have hn := ha n v
        simp only [get_live_inst,hb,h64,if_false,set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
        grind
    case FPMovFromReg d r1 r2 =>
      simp only [inst] at h ⊢
      by_cases h64 : HOL.dimindex α = 64
      · have hag : agree live st.locals t := fun n v hl => ha n v (by
          simp only [get_live_inst,hb,h64,if_true,Aux.lookup_insert]; grind)
        rw [if_pos h64] at h ⊢
        split at h
        case h_2 => cases h
        rename_i w hw
        rw [show get_var r1 {st with locals := t, store := ts} = _ from
          ha r1 _ (by simp [get_live_inst,hb,h64,Aux.lookup_insert]) hw]
        cases h
        exact ⟨t,rfl,rfl,hag⟩
      · have hag : agree live st.locals t := fun n v hl => ha n v (by
          simp only [get_live_inst,hb,h64,if_false,Aux.lookup_insert]; grind)
        rw [if_neg h64] at h ⊢
        split at h
        case h_2 => cases h
        rename_i w w' hw hw'
        rw [show get_var r1 {st with locals := t, store := ts} = _ from
          ha r1 _ (by simp [get_live_inst,hb,h64,Aux.lookup_insert]) hw,
          show get_var r2 {st with locals := t, store := ts} = _ from
          ha r2 _ (by simp [get_live_inst,hb,h64,Aux.lookup_insert]) hw']
        cases h
        exact ⟨t,rfl,rfl,hag⟩
    case FPLess r a b =>
      simp only [inst] at h ⊢
      split at h
      case h_2 => cases h
      rename_i hx hy
      cases h
      simp only [show get_fp_var a {st with locals := t, store := ts} = _ from hx,
        show get_fp_var b {st with locals := t, store := ts} = _ from hy]
      refine ⟨_,rfl,rfl,?_⟩
      intro n v hl hv
      have hn := ha n v
      simp only [get_live_inst,set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
      grind
    case FPLessEqual r a b =>
      simp only [inst] at h ⊢
      split at h
      case h_2 => cases h
      rename_i hx hy
      cases h
      simp only [show get_fp_var a {st with locals := t, store := ts} = _ from hx,
        show get_fp_var b {st with locals := t, store := ts} = _ from hy]
      refine ⟨_,rfl,rfl,?_⟩
      intro n v hl hv
      have hn := ha n v
      simp only [get_live_inst,set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
      grind
    case FPEqual r a b =>
      simp only [inst] at h ⊢
      split at h
      case h_2 => cases h
      rename_i hx hy
      cases h
      simp only [show get_fp_var a {st with locals := t, store := ts} = _ from hx,
        show get_fp_var b {st with locals := t, store := ts} = _ from hy]
      refine ⟨_,rfl,rfl,?_⟩
      intro n v hl hv
      have hn := ha n v
      simp only [get_live_inst,set_var,Aux.lookup_insert,Aux.lookup_delete] at hn hv ⊢
      grind
    all_goals
      have hag : agree live st.locals t := ha
      refine ⟨t,?_⟩
      simp only [inst,get_fp_var,set_fp_var] at h ⊢
      first
      | (simp only [Option.map_eq_some_iff] at h ⊢
         obtain ⟨x,hx,h⟩ := h
         subst h
         exact ⟨⟨x,hx,rfl⟩,rfl,hag⟩)
      | (repeat' split at h
         all_goals first
           | (cases h; done)
           | (simp only [Option.map_eq_some_iff] at h
              obtain ⟨x,hx,h⟩ := h
              subst h
              exact ⟨by simp [*],rfl,hag⟩)
           | (cases h
              exact ⟨by simp [*],rfl,hag⟩))

theorem inst_dead {α C F : Type} (bits : Nat) (hb : bits = HOL.dimindex α) (i : asm.inst)
    (st s1 : state α C F) (live : HOL.num_set)
    (h : inst i st = some s1) (hd : remove_dead_inst bits i live) :
    ∃ t', s1 = {st with locals := t'} ∧
      ∀ n, sptree.lookup n live = some () → sptree.lookup n t' = sptree.lookup n st.locals := by
  cases i with
  | Skip => cases h; exact ⟨st.locals,rfl,fun _ _ => rfl⟩
  | Const r j =>
    simp only [inst,assign,word_exp,Option.map_some,Option.some.injEq] at h
    subst h
    refine ⟨_,rfl,?_⟩
    intro n hl
    simp only [remove_dead_inst] at hd
    simp only [Aux.lookup_insert]
    grind
  | Arith a =>
    cases a <;> simp only [inst,assign,Option.map_eq_some_iff] at h <;> simp only [remove_dead_inst] at hd
    all_goals first
      | (obtain ⟨x,hx,h⟩ := h
         subst h
         refine ⟨_,rfl,?_⟩
         intro n hl
         simp only [Aux.lookup_insert]
         grind)
      | (repeat' split at h
         all_goals first
           | (cases h; done)
           | (try dsimp only at h
              repeat' split at h
              all_goals first
                | (cases h; done)
                | (cases h
                   refine ⟨_,rfl,?_⟩
                   intro n hl
                   simp only [set_var,Aux.lookup_insert]
                   grind)))
  | Mem m r a =>
    obtain ⟨a,off⟩ := a
    cases m <;> simp only [remove_dead_inst] at hd
    all_goals
      simp only [inst] at h
      split at h
      case h_2 => cases h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨x,hx,h⟩ := h
      subst h
      refine ⟨_,rfl,?_⟩
      intro n hl
      simp only [Aux.lookup_insert]
      grind
  | FP f =>
    cases f <;> simp only [remove_dead_inst] at hd
    case FPMovToReg r1 r2 d =>
      simp only [inst,Option.map_eq_some_iff] at h
      obtain ⟨x,hx,h⟩ := h
      by_cases h64 : HOL.dimindex α = 64 <;> simp only [hb,h64,if_true,if_false] at h hd <;> subst h
      all_goals
        refine ⟨_,rfl,?_⟩
        intro n hl
        simp only [set_var,Aux.lookup_insert]
        grind
    all_goals
      simp only [inst] at h
      split at h
      case h_2 => cases h
      cases h
      refine ⟨_,rfl,?_⟩
      intro n hl
      simp only [Aux.lookup_insert]
      grind

end Aux.M12PartJ
