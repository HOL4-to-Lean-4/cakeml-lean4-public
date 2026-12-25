import CakeML.Compiler.Backend.Semantics.WordSem

/-! Helper lemmas for WordProps: list rearrangement and "frame" forms of the leaf operations. -/

open Classical
noncomputable section
namespace Aux.M12PartC
open wordSem stackLang

theorem flush_true {α C F : Type} (s : state α C F) : flush_state True s =
    { s with locals := HOL.LN, stack := [], store := HOL.FEMPTY, locals_size := some 0 } := by
  simp [flush_state]

theorem flush_false {α C F : Type} (s : state α C F) : flush_state False s =
    { s with locals := HOL.LN, locals_size := some 0 } := by
  simp [flush_state]

theorem list_rearrange_perm {α : Type} [Nonempty α] (f : Nat → Nat) (xs : List α) :
    (list_rearrange f xs).Perm xs := by
  unfold list_rearrange
  split
  · rename_i h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [Aux.GENLIST_eq]
    have e1 : (List.range xs.length).map (fun i => HOL.EL (f i) xs)
        = ((List.range xs.length).map f).map (fun i => HOL.EL i xs) := by
      simp [List.map_map, Function.comp_def]
    have e2 : (List.range xs.length).map (fun i => HOL.EL i xs) = xs := by
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        simp [Aux.EL_eq i xs hi']
    have p1 : ((List.range xs.length).map f).Perm (List.range xs.length) := by
      apply (Aux.perm_ext_iff_of_nodup _ List.nodup_range).2
      · intro a
        simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact h1 b hb
        · intro ha; exact h4 a ha
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.1 (List.nodup_range (n := xs.length)))
        intro a b ha hb hab he
        exact hab (h2 a b (List.mem_range.1 ha) (List.mem_range.1 hb) he)
    rw [e1]
    have := p1.map (fun i => HOL.EL i xs)
    rw [e2] at this
    exact this
  · exact List.Perm.refl _

theorem get_vars_congr2 {α C F C' F' : Type} (xs : List Nat) (s : state α C F) (t : state α C' F')
    (h : s.locals = t.locals) : get_vars xs s = get_vars xs t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [get_vars, get_var, h, ih]

theorem word_exp_congr {α C F C' F' : Type} (s : state α C F) (t : state α C' F')
    (h1 : s.locals = t.locals) (h2 : s.store = t.store) (h3 : s.memory = t.memory)
    (h4 : s.mdomain = t.mdomain) : ∀ e, word_exp s e = word_exp t e
  | .Const _ => by simp only [word_exp]
  | .Var _ => by simp only [word_exp, get_var, h1]
  | .Lookup _ => by simp only [word_exp, get_store, h2]
  | .Load a => by
      simp only [word_exp, word_exp_congr s t h1 h2 h3 h4 a, mem_load, h3, h4]
  | .Op op es => by
      have : es.map (word_exp s) = es.map (word_exp t) :=
        List.map_congr_left (fun e he => word_exp_congr s t h1 h2 h3 h4 e)
      simp only [word_exp, this]
  | .Shift sh a b => by
      simp only [word_exp, word_exp_congr s t h1 h2 h3 h4 a, word_exp_congr s t h1 h2 h3 h4 b]
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem he; omega)

/-- The normalised state for `inst`. -/
def instN {α C F : Type} (s : state α C F) : state α Unit Unit :=
  { locals := s.locals, locals_size := none, fp_regs := s.fp_regs, store := s.store, stack := [],
    stack_limit := 0, stack_max := none, stack_size := HOL.LN, memory := s.memory,
    mdomain := s.mdomain, sh_mdomain := HOL.EMPTY, permute := fun _ n => n,
    compile := fun _ _ => none, compile_oracle := fun _ => ((), []), code_buffer := default,
    data_buffer := default, gc_fun := fun _ => none, handler := 0, clock := 0, termdep := 0,
    code := HOL.LN, be := s.be, ptr_eq_oracle := none, ptr_eq_rel := fun _ _ _ _ _ => False,
    ffi := ⟨fun _ _ _ _ => .Oracle_final .FFI_failed, (), []⟩ }

def instB {α C F C' F' : Type} (s : state α C F) (t : state α C' F') : state α C F :=
  { s with locals := t.locals, fp_regs := t.fp_regs, memory := t.memory }

theorem word_exp_instN {α C F : Type} (s : state α C F) (e : wordLang.exp) :
    word_exp (instN s) e = word_exp s e := word_exp_congr (instN s) s rfl rfl rfl rfl e

theorem get_vars_instN {α C F : Type} (s : state α C F) (xs : List Nat) :
    get_vars xs (instN s) = get_vars xs s := get_vars_congr2 _ _ _ rfl

theorem get_var_instN {α C F : Type} (s : state α C F) (x : Nat) :
    get_var x (instN s) = get_var x s := rfl

theorem get_fp_var_instN {α C F : Type} (s : state α C F) (x : Nat) :
    get_fp_var x (instN s) = get_fp_var x s := rfl

theorem assign_form {α C F : Type} (r : Nat) (e : wordLang.exp) (s : state α C F) :
    assign r e s = (assign r e (instN s)).map (instB s) := by
  simp only [assign, word_exp_instN]
  cases word_exp s e <;> rfl

theorem inst_form {α C F : Type} (i : asm.inst) (s : state α C F) :
    inst i s = (inst i (instN s)).map (instB s) := by
  cases i with
  | Skip => rfl
  | Const r j => simp only [inst]; exact assign_form _ _ _
  | Arith a =>
    cases a with
    | Binop => simp only [inst]; exact assign_form _ _ _
    | Shift => simp only [inst]; exact assign_form _ _ _
    | _ =>
      simp only [inst, get_vars_instN]
      split <;> (try rfl) <;> (try (split <;> (try rfl) <;> (try (split <;> rfl))))
  | Mem m r a =>
    obtain ⟨a, off⟩ := a
    cases m <;> simp only [inst, word_exp_instN, get_var_instN] <;> (try rfl) <;>
      split <;> (try rfl)
    · simp only [mem_load]; rename_i w _
      show _ = ((if s.mdomain w then some (s.memory w) else none).map _).map _
      split <;> rfl
    · rename_i w _
      show _ = ((mem_load_byte_aux s.memory s.mdomain s.be w).map _).map _
      cases mem_load_byte_aux s.memory s.mdomain s.be w <;> rfl
    · rename_i w _
      show _ = ((mem_load_32 s.memory s.mdomain s.be w).map _).map _
      cases mem_load_32 s.memory s.mdomain s.be w <;> rfl
    · simp only [mem_store]; rename_i w _ _ _
      show _ = (if s.mdomain w then _ else none).map _
      split <;> rfl
    · rename_i ad x _ _
      show _ = ((mem_store_byte_aux s.memory s.mdomain s.be ad (HOL.w2w x)).map _).map _
      cases mem_store_byte_aux s.memory s.mdomain s.be ad (HOL.w2w x) <;> rfl
    · rename_i ad x _ _
      show _ = ((mem_store_32 s.memory s.mdomain s.be ad (HOL.w2w x)).map _).map _
      cases mem_store_32 s.memory s.mdomain s.be ad (HOL.w2w x) <;> rfl
  | FP f =>
    cases f with
    | FPMovToReg r1 r2 d =>
      simp only [inst, get_fp_var_instN]
      cases get_fp_var d s
      · rfl
      · simp only [Option.map_some]; split <;> rfl
    | FPMovFromReg d r1 r2 =>
      simp only [inst, get_var_instN]
      split <;> split <;> rfl
    | FPToInt d1 d2 =>
      simp only [inst, get_fp_var_instN]
      split
      · rfl
      · split
        · rfl
        · split
          · split
            · rfl
            · cases get_fp_var (d1/2) s <;> rfl
          · rfl
    | FPFromInt d1 d2 =>
      simp only [inst, get_fp_var_instN]
      split
      · cases get_fp_var d2 s <;> rfl
      · cases get_fp_var (d2/2) s <;> rfl
    | _ =>
      simp only [inst, get_fp_var_instN]
      first
        | (split <;> rfl)
        | (rename_i d1 d2; cases get_fp_var d2 s <;> rfl)

/-- The normalised state for leaf programs. -/
def lfN {α C F : Type} (s : state α C F) : state α Unit F :=
  { locals := s.locals, locals_size := s.locals_size, fp_regs := s.fp_regs, store := s.store,
    stack := s.stack, stack_limit := 0, stack_max := s.stack_max, stack_size := HOL.LN,
    memory := s.memory, mdomain := s.mdomain, sh_mdomain := s.sh_mdomain, permute := s.permute,
    compile := fun _ _ => none, compile_oracle := fun _ => ((), []), code_buffer := default,
    data_buffer := s.data_buffer, gc_fun := s.gc_fun, handler := s.handler, clock := 0,
    termdep := 0, code := HOL.LN, be := s.be, ptr_eq_oracle := none,
    ptr_eq_rel := fun _ _ _ _ _ => False, ffi := s.ffi }

/-- Restore the constant part of the state from `s`. -/
def lfB {α C F C' : Type} (s : state α C F) (t : state α C' F) : state α C F :=
  { s with locals := t.locals, locals_size := t.locals_size, fp_regs := t.fp_regs,
           store := t.store, stack := t.stack, stack_max := t.stack_max, memory := t.memory,
           permute := t.permute, data_buffer := t.data_buffer, handler := t.handler, ffi := t.ffi }

theorem word_exp_lfN {α C F : Type} (s : state α C F) (e : wordLang.exp) :
    word_exp (lfN s) e = word_exp s e := word_exp_congr (lfN s) s rfl rfl rfl rfl e

theorem get_vars_lfN {α C F : Type} (s : state α C F) (xs : List Nat) :
    get_vars xs (lfN s) = get_vars xs s := get_vars_congr2 _ _ _ rfl

theorem get_var_lfN {α C F : Type} (s : state α C F) (x : Nat) :
    get_var x (lfN s) = get_var x s := rfl

theorem gc_form {α C F : Type} (s : state α C F) :
    gc s = (gc (lfN s)).map (lfB s) := by
  unfold gc
  show _ = Option.map _ (match s.gc_fun (enc_stack s.stack, s.memory, s.mdomain, s.store) with
    | none => none
    | some (wl, m, st) =>
      match dec_stack wl s.stack with
      | none => none
      | some stack => some { { { lfN s with stack := stack } with store := st } with memory := m })
  cases s.gc_fun (enc_stack s.stack, s.memory, s.mdomain, s.store) with
  | none => rfl
  | some p =>
    obtain ⟨wl, m, st⟩ := p
    dsimp only
    cases dec_stack wl s.stack <;> rfl

theorem pop_env_form {α C F C' : Type} (s : state α C F) (t : state α C' F) :
    pop_env (lfB s t) = (pop_env t).map (lfB s) := by
  unfold pop_env
  simp only [show (lfB s t).stack = t.stack from rfl]
  split <;> rfl

theorem alloc_form {α C F : Type} (w : HOL.word α) (names : wordLang.cutsets) (s : state α C F) :
    alloc w names s = ((alloc w names (lfN s)).1, lfB s (alloc w names (lfN s)).2) := by
  unfold alloc
  simp only [show (lfN s).locals = s.locals from rfl, flush_true]
  cases cut_envs names s.locals with
  | none => rfl
  | some envs =>
    dsimp only
    have hg : gc (push_env envs none (set_store store_name.AllocSize (.Word w) s)) =
        Option.map (lfB s) (gc (push_env envs none (set_store store_name.AllocSize (.Word w) (lfN s)))) :=
      gc_form (push_env envs none (set_store store_name.AllocSize (.Word w) s))
    rw [hg]
    cases gc (push_env envs none (set_store store_name.AllocSize (.Word w) (lfN s))) with
    | none => rfl
    | some s1 =>
      dsimp only [Option.map_some]
      rw [pop_env_form]
      cases pop_env s1 with
      | none => rfl
      | some s2 =>
        dsimp only [Option.map_some]
        have hst : get_store store_name.AllocSize (lfB s s2) = get_store store_name.AllocSize s2 := rfl
        rw [hst]
        cases get_store store_name.AllocSize s2 with
        | none => rfl
        | some aw =>
          dsimp only
          have : has_space aw (lfB s s2) = has_space aw s2 := rfl
          rw [this]
          cases has_space aw s2 with
          | none => rfl
          | some h => dsimp only; split <;> rfl

theorem pop_env_keep {α C F : Type} {s t : state α C F} (h : pop_env s = some t) :
    t.ffi = s.ffi ∧ t.data_buffer = s.data_buffer ∧ t.stack_max = s.stack_max := by
  unfold pop_env at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem gc_keep {α C F : Type} {s t : state α C F} (h : gc s = some t) :
    t.ffi = s.ffi ∧ t.data_buffer = s.data_buffer ∧ t.stack_max = s.stack_max := by
  unfold gc at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl⟩

theorem alloc_keep {α C F : Type} (w : HOL.word α) (names : wordLang.cutsets) (s : state α C F) :
    (alloc w names s).2.ffi = s.ffi ∧ (alloc w names s).2.data_buffer = s.data_buffer := by
  unfold alloc
  simp only [flush_true]
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · rename_i s1 h1
      obtain ⟨a1, a2, _⟩ := gc_keep h1
      have b1 : s1.ffi = s.ffi := a1
      have b2 : s1.data_buffer = s.data_buffer := a2
      split
      · exact ⟨b1, b2⟩
      · rename_i s2 h2
        obtain ⟨c1, c2, _⟩ := pop_env_keep h2
        have d1 := c1.trans b1
        have d2 := c2.trans b2
        split
        · split
          · split <;> exact ⟨d1, d2⟩
          · exact ⟨d1, d2⟩
        · exact ⟨d1, d2⟩

theorem share_inst_form {α β C F : Type} (op : asm.memop) (v : Nat) (a : HOL.word α) (s : state α C F) :
    (share_inst op v a s : Option (result β) × state α C F)
      = ((share_inst op v a (lfN s) : Option (result β) × state α Unit F).1,
         lfB s (share_inst op v a (lfN s) : Option (result β) × state α Unit F).2) := by
  have key : ∀ r : Option (ffi.ffi_result F), (sh_mem_set_var r v s : Option (result β) × state α C F)
      = ((sh_mem_set_var r v (lfN s) : Option (result β) × state α Unit F).1,
         lfB s (sh_mem_set_var r v (lfN s) : Option (result β) × state α Unit F).2) := by
    intro r; cases r with
    | none => rfl
    | some r => cases r <;> simp only [sh_mem_set_var, flush_true] <;> rfl
  cases op with
  | Load => exact key _
  | Load8 => exact key _
  | Load16 => exact key _
  | Load32 => exact key _
  | Store =>
    simp only [share_inst, get_var_lfN]
    split
    · unfold sh_mem_store
      simp only [show (lfN s).sh_mdomain = s.sh_mdomain from rfl, show (lfN s).ffi = s.ffi from rfl,
        flush_true]
      split
      · split <;> rfl
      · rfl
    · rfl
  | Store8 =>
    simp only [share_inst, get_var_lfN]
    split
    · unfold sh_mem_store_byte
      simp only [show (lfN s).sh_mdomain = s.sh_mdomain from rfl, show (lfN s).ffi = s.ffi from rfl,
        flush_true]
      split
      · split <;> rfl
      · rfl
    · rfl
  | Store16 =>
    simp only [share_inst, get_var_lfN]
    split
    · unfold sh_mem_store16
      simp only [show (lfN s).sh_mdomain = s.sh_mdomain from rfl, show (lfN s).ffi = s.ffi from rfl,
        flush_true]
      split
      · split <;> rfl
      · rfl
    · rfl
  | Store32 =>
    simp only [share_inst, get_var_lfN]
    split
    · unfold sh_mem_store32
      simp only [show (lfN s).sh_mdomain = s.sh_mdomain from rfl, show (lfN s).ffi = s.ffi from rfl,
        flush_true]
      split
      · split <;> rfl
      · rfl
    · rfl

theorem jump_exc_form {α C F : Type} (s : state α C F) :
    jump_exc s = (jump_exc (lfN s)).map (fun q => (lfB s q.1, q.2)) := by
  unfold jump_exc
  simp only [show (lfN s).handler = s.handler from rfl, show (lfN s).stack = s.stack from rfl]
  split
  · split <;> rfl
  · rfl

end Aux.M12PartC
