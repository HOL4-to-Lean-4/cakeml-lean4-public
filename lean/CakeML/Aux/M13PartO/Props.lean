import CakeML.Compiler.Backend.Semantics.StackSem

/-! Helpers for `StackProps`: how the operations of `stackSem` commute with a change of the clock. -/

open Classical
noncomputable section
namespace Aux.M13PartO
open stackSem

theorem inst_upd {α C F C' F' : Type} (g : state α C F → state α C' F') (i : asm.inst) (s : state α C F)
    (h : instN (g s) = instN s) (hg : ∀ t : state α Unit Unit, instB (g s) t = g (instB s t)) :
    inst i (g s) = (inst i s).map g := by
  rw [inst_form i (g s), h, inst_form i s, Option.map_map]
  congr 1
  funext t
  exact hg t

theorem gc_set {α C F : Type} (x : state α C F) (k : Nat) :
    gc ({x with clock := k}) = (gc x).map (fun s => {s with clock := k}) := by
  unfold gc
  dsimp only
  by_cases h : x.stack.length < x.stack_space
  · simp only [if_pos h]; rfl
  · simp only [if_neg h]
    cases enc_stack x.bitmaps (x.stack.drop x.stack_space) with
    | none => rfl
    | some wl =>
      dsimp only
      cases x.gc_fun (wl, x.memory, x.mdomain, x.store) with
      | none => rfl
      | some v =>
        obtain ⟨wl', m, st⟩ := v
        dsimp only
        cases dec_stack x.bitmaps wl' (x.stack.drop x.stack_space) <;> rfl

theorem alloc_set {α C F : Type} (w : HOL.word α) (y : state α C F) (k : Nat) :
    alloc w ({y with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (alloc w y) := by
  have e : gc (set_store .AllocSize (.Word w) ({y with clock := k})) =
      (gc (set_store .AllocSize (.Word w) y)).map (fun s => {s with clock := k}) :=
    gc_set (set_store .AllocSize (.Word w) y) k
  unfold alloc
  rw [e]
  cases gc (set_store .AllocSize (.Word w) y) with
  | none => rfl
  | some s1 =>
    simp only [Option.map_some]
    cases HOL.FLOOKUP s1.store .AllocSize with
    | none => rfl
    | some w1 =>
      dsimp only
      cases has_space w1 s1.store with
      | none => rfl
      | some b => cases b <;> rfl

theorem store_const_set {α β C F : Type} (t1 t2 : Nat) (y : state α C F) (k : Nat) :
    store_const_sem (β := β) t1 t2 ({y with clock := k}) =
      HOL.PAIR_MAP id (fun s => {s with clock := k}) (store_const_sem (β := β) t1 t2 y) := by
  have e : ∀ r, get_var r ({y with clock := k}) = get_var r y := fun _ => rfl
  unfold store_const_sem
  simp only [e]
  by_cases h : ¬ List.Pairwise (· ≠ ·) [0,1,2,3,t1,t2]
  · simp only [if_pos h]; rfl
  · simp only [if_neg h]
    generalize get_var 1 y = a
    generalize get_var 2 y = b
    generalize get_var 3 y = c
    rcases a with _ | (a | ⟨_, _⟩) <;> rcases b with _ | (b | ⟨_, _⟩) <;>
      rcases c with _ | (c | ⟨_, _⟩) <;> try rfl
    dsimp only
    cases copy_words (HOL.w2n a) b c y.bitmaps y.mdomain y.memory with
    | none => rfl
    | some v =>
      dsimp only
      by_cases hu : y.use_alloc = true
      · simp only [set_var, if_pos hu]; rfl
      · simp only [set_var, if_neg hu]; rfl

theorem sh_mem_op_set {α C F : Type} (op : asm.memop) (r : Nat) (a : HOL.word α) (z : state α C F) (k : Nat) :
    sh_mem_op op r a ({z with clock := k}) =
      HOL.PAIR_MAP id (fun s => {s with clock := k}) (sh_mem_op op r a z) := by
  have e : get_var r ({z with clock := k}) = get_var r z := rfl
  cases op <;>
    simp only [sh_mem_op, sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte, sh_mem_load16,
      sh_mem_store16, sh_mem_load32, sh_mem_store32, e]
  case Load =>
    by_cases h : z.sh_mdomain a
    · simp only [if_pos h]; cases ffi.call_FFI z.ffi _ _ _ <;> rfl
    · simp only [if_neg h]; rfl
  case Store =>
    rcases get_var r z with _ | (w | ⟨_, _⟩) <;> try rfl
    dsimp only
    by_cases h : z.sh_mdomain a
    · simp only [if_pos h]; cases ffi.call_FFI z.ffi _ _ _ <;> rfl
    · simp only [if_neg h]; rfl
  case Load8 | Load16 | Load32 =>
    by_cases h : z.sh_mdomain (HOL.byte_align a)
    · simp only [if_pos h]; cases ffi.call_FFI z.ffi _ _ _ <;> rfl
    · simp only [if_neg h]; rfl
  all_goals
    rcases get_var r z with _ | (w | ⟨_, _⟩) <;> try rfl
    dsimp only
    by_cases h : z.sh_mdomain (HOL.byte_align a)
    · simp only [if_pos h]; cases ffi.call_FFI z.ffi _ _ _ <;> rfl
    · simp only [if_neg h]; rfl

theorem word_exp_set {α C F : Type} (s : state α C F) (y : wordLang.exp) (k : Nat) :
    word_exp ({s with clock := k}) y = word_exp s y :=
  word_exp_congr ({s with clock := k}) s rfl rfl rfl rfl y

/-- The programs that neither run another program nor look at the clock. -/
def isLeaf : stackLang.prog → Bool
  | .Seq _ _ | .If _ _ _ _ _ | .Loop _ | .Call _ _ _ | .JumpLower _ _ _ | .RawCall _ | .Tick
  | .ShMemOp _ _ _ => false
  | _ => true

theorem alloc_res {α C F : Type} (w : HOL.word α) (s : state α C F) :
    (alloc w s).1 ≠ some .TimeOut ∧ (alloc w s).2.clock = s.clock := by
  constructor
  · unfold alloc
    repeat' split
    all_goals simp
  · obtain ⟨_, _, _, _, e⟩ := alloc_frame w s
    rw [e]

theorem store_const_res {α β C F : Type} (t1 t2 : Nat) (s : state α C F) :
    (store_const_sem (β := β) t1 t2 s).1 ≠ some .TimeOut ∧
      (store_const_sem (β := β) t1 t2 s).2.clock = s.clock := by
  constructor
  · unfold store_const_sem
    repeat' split
    all_goals simp
  · obtain ⟨_, _, e⟩ := store_const_frame (β := β) t1 t2 s
    rw [e]

theorem sh_mem_op_res {α C F : Type} (op : asm.memop) (r : Nat) (a : HOL.word α) (s : state α C F) :
    (sh_mem_op op r a s).1 ≠ some .TimeOut ∧ (sh_mem_op op r a s).2.clock = s.clock := by
  constructor
  · cases op <;>
      simp only [sh_mem_op, sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte, sh_mem_load16,
        sh_mem_store16, sh_mem_load32, sh_mem_store32] <;>
      repeat' split
    all_goals simp
  · obtain ⟨_, _, e, _⟩ := sh_mem_op_frame op r a s
    rw [e]

theorem leaf_res {α C F : Type} (p : stackLang.prog) (hp : isLeaf p = true) (s : state α C F) :
    (evaluate (p,s)).1 ≠ some .TimeOut ∧ (evaluate (p,s)).2.clock = s.clock := by
  rw [evaluate.eq_def]
  cases p <;> first | (cases hp; done) | skip
  case Alloc n =>
    dsimp only
    repeat' split
    all_goals first | exact alloc_res _ _ | exact ⟨by simp, rfl⟩
  case StoreConsts t1 t2 stub =>
    dsimp only
    split
    · exact ⟨by simp, rfl⟩
    · exact store_const_res _ _ _
  case Inst i =>
    dsimp only
    split
    · rename_i h
      obtain ⟨_, _, _, rfl⟩ := inst_frame h
      exact ⟨by simp, rfl⟩
    · exact ⟨by simp, rfl⟩
  all_goals
    dsimp only
    repeat' split
    all_goals exact ⟨by simp, rfl⟩

theorem leaf_set {α C F : Type} (p : stackLang.prog) (hp : isLeaf p = true) (s : state α C F) (k : Nat) :
    evaluate (p,{s with clock := k}) = HOL.PAIR_MAP id (fun s => {s with clock := k}) (evaluate (p,s)) := by
  have e : ∀ r, get_var r ({s with clock := k}) = get_var r s := fun _ => rfl
  rw [evaluate.eq_def (p,{s with clock := k}), evaluate.eq_def (p,s)]
  cases p <;> first | (cases hp; done) | skip
  case Alloc n =>
    simp only [e, alloc_set]
    repeat' split
    all_goals first | rfl | simp_all
  case StoreConsts t1 t2 stub =>
    simp only [store_const_set]
    split <;> rfl
  case Inst i =>
    have e' : inst i ({s with clock := k}) = (inst i s).map (fun s => {s with clock := k}) :=
      inst_upd (fun s : state α C F => {s with clock := k}) i s rfl (fun _ => rfl)
    simp only [e']
    cases inst i s <;> rfl
  all_goals
    simp only [e, word_exp_set]
    repeat' first | rfl | split
    all_goals simp_all [HOL.PAIR_MAP, empty_env, set_var, set_store]

end Aux.M13PartO
