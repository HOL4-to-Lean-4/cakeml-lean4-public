import CakeML.Aux.M13PartN.Instances

/-! Labels in the output of `comp`. -/

open Classical
noncomputable section
set_option maxHeartbeats 1000000
namespace Aux.M13PartN
open HOL asm wordLang stackLang backend_common misc word_to_stack

/-- `m` collects something that the straight-line code of `comp` does not contain. -/
structure Meas {M : Type} (m : stackLang.prog → M) (e : M) (op : M → M → M) : Prop where
  seq : ∀ p q, m (.Seq p q) = op (m p) (m q)
  left : ∀ x, op e x = x
  right : ∀ x, op x e = x
  skip : m .Skip = e
  load : ∀ r n, m (.StackLoad r n) = e
  store : ∀ r n, m (.StackStore r n) = e
  inst : ∀ i, m (.Inst i) = e
  shmem : ∀ o r a, m (.ShMemOp o r a) = e
  salloc : ∀ n, m (.StackAlloc n) = e
  sfree : ∀ n, m (.StackFree n) = e
  get : ∀ r n, m (.Get r n) = e
  set : ∀ s r, m (.Set s r) = e
  size : ∀ r, m (.StackGetSize r) = e

namespace Meas
variable {M : Type} {m : stackLang.prog → M} {e : M} {op : M → M → M}

theorem sload (h : Meas m e op) (l : List (Nat × Nat)) (p : stackLang.prog) :
    m (wStackLoad l p) = m p := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [wStackLoad, h.seq, h.load, h.left, ih]

theorem write1 (h : Meas m e op) {g : Nat → stackLang.prog} (hg : ∀ x, m (g x) = e) (r : Nat)
    (kf : Nat × Nat × Nat) : m (wRegWrite1 g r kf) = e := by
  unfold wRegWrite1; dsimp only; split
  · exact hg _
  · simp only [h.seq, h.store, h.right, hg]

theorem write1g (h : Meas m e op) {g : Nat → stackLang.prog} {c : M} (hg : ∀ x, m (g x) = c) (r : Nat)
    (kf : Nat × Nat × Nat) : m (wRegWrite1 g r kf) = c := by
  unfold wRegWrite1; dsimp only; split
  · exact hg _
  · simp only [h.seq, h.store, h.right, hg]

theorem write2 (h : Meas m e op) {g : Nat → stackLang.prog} (hg : ∀ x, m (g x) = e) (r : Nat)
    (kf : Nat × Nat × Nat) : m (wRegWrite2 g r kf) = e := by
  unfold wRegWrite2; dsimp only; split
  · exact hg _
  · simp only [h.seq, h.store, h.right, hg]

theorem winst (h : Meas m e op) (aw : arch_width) (i : asm.inst) (kf : Nat × Nat × Nat) :
    m (wInst aw i kf) = e := by
  unfold wInst
  split
  all_goals (try dsimp only)
  all_goals (try split)
  all_goals (try rw [h.sload])
  all_goals first
    | exact h.inst _
    | exact h.write1 (fun _ => h.inst _) _ _
    | exact h.write2 (fun _ => h.write1 (fun _ => h.inst _) _ _) _ _

theorem wshare (h : Meas m e op) (o : memop) (v : Nat) (a : addr) (kf : Nat × Nat × Nat) :
    m (wShareInst o v a kf) = e := by
  unfold wShareInst
  split
  all_goals dsimp only
  all_goals rw [h.sload]
  all_goals first
    | exact h.shmem _ _ _
    | exact h.write1 (fun _ => h.shmem _ _ _) _ _

theorem single (h : Meas m e op) (x : Sum Nat Nat × Sum Nat Nat) (kf : Nat × Nat × Nat) :
    m (wMoveSingle x kf) = e := by
  obtain ⟨k, f, f'⟩ := kf
  rcases x with ⟨a | a, b | b⟩ <;>
    simp only [wMoveSingle, h.seq, h.inst, h.load, h.store, h.left]

theorem moveAux (h : Meas m e op) (kf : Nat × Nat × Nat) : ∀ xs, m (wMoveAux xs kf) = e
  | [] => by simp only [wMoveAux, h.skip]
  | [x] => by simp only [wMoveAux, h.single]
  | x :: y :: ys => by simp only [wMoveAux, h.seq, h.single, h.moveAux kf (y :: ys), h.left]

theorem live (h : Meas m e op) (bits : Nat) (l : cutsets) (bs : misc.app_list Nat × Nat)
    (kf : Nat × Nat × Nat) : m (wLive bits l bs kf).1 = e := by
  unfold wLive; split
  · exact h.skip
  · simp only [h.seq, h.inst, h.store, h.left]

theorem smove (h : Meas m e op) (n a b i : Nat) (p : stackLang.prog) :
    m (stack_move n a b i p) = m p := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [stack_move, h.seq, h.load, h.store, h.left, h.right, ih]

theorem retAux (h : Meas m e op) (k f n : Nat) : m (copy_ret_aux k f n) = e := by
  induction n with
  | zero => exact h.skip
  | succ n ih => simp only [copy_ret_aux, stackLang.list_Seq, h.seq, h.load, h.store, h.left, ih]

theorem free (h : Meas m e op) (n : Nat) (p : stackLang.prog) : m (SeqStackFree n p) = m p := by
  unfold SeqStackFree; split
  · rfl
  · simp only [h.seq, h.sfree, h.left]

theorem cret (h : Meas m e op) (perf b : Bool) (kf : Nat × Nat × Nat) (vs : List Nat) (p : stackLang.prog) :
    m (copy_ret perf b kf vs p) = m p := by
  unfold copy_ret; dsimp only; split
  · rfl
  · simp only [h.seq, h.retAux, h.free, h.left]

theorem cdest (h : Meas m e op) (d : Option Nat) (a : List Nat) (kf : Nat × Nat × Nat) :
    m (call_dest d a kf).1 = e := by
  cases d with
  | some d => exact h.skip
  | none =>
    unfold call_dest; dsimp only
    cases a.getLast? with
    | none => exact h.skip
    | some x => dsimp only; rw [h.sload, h.skip]

theorem args (h : Meas m e op) (d : Sum Nat Nat) (n : Nat) (kf : Nat × Nat × Nat) :
    m (StackArgs d n kf) = e := by
  unfold StackArgs; rw [h.smove, h.salloc]

theorem hargs (h : Meas m e op) (perf : Bool) (d : Sum Nat Nat) (n : Nat) (kf : Nat × Nat × Nat) :
    m (StackHandlerArgs perf d n kf) = e := h.args _ _ _

theorem pop (h : Meas m e op) (perf : Bool) (kf : Nat × Nat × Nat) (p : stackLang.prog) :
    m (PopHandler perf kf p) = m p := by
  simp only [PopHandler, h.seq, h.load, h.set, h.sfree, h.left]

/-- `PushHandler` contains exactly one `LocValue`. -/
theorem push (h : Meas m e op) (perf : Bool) (a b : Nat) (kf : Nat × Nat × Nat) :
    m (PushHandler perf a b kf) = m (.LocValue kf.1 a b) := by
  cases perf <;> simp only [PushHandler, stackLang.list_Seq, h.seq, h.inst, h.load, h.store, h.salloc,
    h.get, h.set, h.size, h.skip, h.left, h.right, if_true, if_false, Bool.false_eq_true]

theorem suf (h : Meas m e op) (perf : Bool) : m (if perf then perf_call_suffix else .Skip) = e := by
  cases perf <;> simp only [perf_call_suffix, stackLang.list_Seq, h.seq, h.inst, h.skip, h.left,
    if_true, if_false, Bool.false_eq_true]

theorem pre (h : Meas m e op) (perf : Bool) (a b k : Nat) (hl : ∀ r a b, m (.LocValue r a b) = e) :
    m (if perf then perf_call_prefix a b k else .Skip) = e := by
  cases perf <;> simp only [perf_call_prefix, stackLang.list_Seq, h.seq, h.inst, h.skip, h.left, hl,
    if_true, if_false, Bool.false_eq_true]

end Meas

theorem meas_lab : Meas stackProps.extract_labels [] (· ++ ·) := by
  constructor <;> simp [stackProps.extract_labels]

theorem comp_lab (ac : asm_config) (perf : Bool) (p : wordLang.prog) (bs kf) :
    stackProps.extract_labels (comp ac perf p bs kf).1 = wordConvs.extract_labels p := by
  have H := meas_lab
  have hl : ∀ r a b, stackProps.extract_labels (.LocValue r a b) = [] := by
    intros; simp [stackProps.extract_labels]
  fun_induction comp ac perf p bs kf
  all_goals (try simp only [wordConvs.extract_labels])
  case case2 => exact H.moveAux _ _
  case case3 => exact H.winst _ _ _
  case case4 => rw [H.sload, H.free]; simp only [stackProps.extract_labels]
  case case6 => rw [H.sload]; exact H.write1 (fun _ => by simp only [stackProps.extract_labels]) _ _
  case case10 ih => exact ih
  case case11 e1 _ _ e2 ih1 ih2 => rw [e1] at ih1; rw [e2] at ih2; rw [H.seq, ih1, ih2]
  case case12 e0 _ _ e1 _ _ e2 _ _ _ e3 ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    rw [H.sload]; simp only [stackProps.extract_labels, ih1, ih2]
  case case13 e0 _ _ e1 _ _ e2 _ _ ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    rw [H.sload]; simp only [stackProps.extract_labels, ih1, ih2]
  case case14 e0 _ _ e1 _ _ e2 _ _ _ ih1 ih2 =>
    rw [e1] at ih1; rw [e2] at ih2
    rw [H.seq, H.sload]; simp only [stackProps.extract_labels, ih1, ih2, List.nil_append]
  case case15 e1 ih1 => rw [e1] at ih1; simp only [stackProps.extract_labels, ih1]
  case case19 => rw [H.sload]; exact H.set _ _
  case case21 => exact H.write1 (fun _ => H.get _ _) _ _
  case case22 d as _ _ kf q0 d' e =>
    have h1 := H.cdest d as kf
    rw [e] at h1
    rw [H.seq, h1, H.free]; simp only [stackProps.extract_labels, List.nil_append]
  case case23 d as bs kf q0 d' e vs l r a b _ _ e1 _ _ e2 _ _ _ ih =>
    have h1 := H.cdest d as kf
    rw [e] at h1
    have h3 := H.live (isa_bits ac) l bs kf
    rw [e1] at h3
    rw [e2] at ih
    have h4 := H.pre perf a b kf.1 hl
    have h5 := H.suf perf
    simp +zetaDelta only [stackProps.extract_labels, h1, h3, H.args, h4, h5, H.cret, ih, List.nil_append,
      List.cons_append, dite_eq_ite]
  case case24 d as bs kf q0 d' e vs l r a b _ _ e1 _ _ e2 _ _ _ hc h1' h2' _ _ _ e3 _ _ ih1 ih2 =>
    have h1 := H.cdest d as kf
    rw [e] at h1
    have h3 := H.live (isa_bits ac) l bs kf
    rw [e1] at h3
    rw [e2] at ih1
    rw [e3] at ih2
    have h4 := H.pre perf a b kf.1 hl
    have h5 := H.suf perf
    simp +zetaDelta only [stackProps.extract_labels, h1, h3, H.push, H.hargs, h4, h5, H.cret, H.pop, ih1, ih2,
      List.nil_append, List.cons_append, dite_eq_ite]
  case case25 l bs _ _ _ e1 =>
    have h3 := H.live (isa_bits ac) l bs ‹_›
    rw [e1] at h3
    rw [H.seq, h3]; simp only [stackProps.extract_labels, List.nil_append]
  case case27 => exact H.write1 (fun _ => hl _ _ _) _ _
  case case28 => rw [H.sload]; simp only [stackProps.extract_labels]
  case case29 => rw [H.sload]; simp only [stackProps.extract_labels]
  case case32 => exact H.wshare _ _ _ _
  case case33 =>
    rw [H.sload]
    exact H.write1 (fun _ => by simp only [stackProps.extract_labels, List.nil_append]) _ _
  all_goals simp only [stackProps.extract_labels, List.nil_append]

end Aux.M13PartN
