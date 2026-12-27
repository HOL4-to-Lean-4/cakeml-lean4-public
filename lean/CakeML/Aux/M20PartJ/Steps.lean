import CakeML.Aux.M12PartF.Words
import CakeML.Aux.M20PartJ.Layout
open Classical HOL asm backend_common stackLang stack_remove misc stackSem
open wordSem (word_loc Word)
noncomputable section
namespace Aux.M20PartJ
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {α C F : Type}
abbrev Regs (α : Type) := fmap Nat (word_loc α)
abbrev puts (r : Regs α) (i : Nat) (v : word α) := FUPDATE r (i,Word v)
def Runs (s : state α C F) (p : prog) (t : state α C F) : Prop :=
  evaluate (p,s) = (none,t) ∧ t.clock = s.clock

theorem seqRun {s t u : state α C F} {p q : prog} (hp : Runs s p t)
    (hq : Runs t q u) : Runs s (.Seq p q) u := by
  refine ⟨?_, hq.2.trans hp.2⟩
  rw [evaluate]
  simp only [hp.1,fix_clock, ← hp.2, Nat.min_self, if_true]
  exact hq.1

theorem instRun {s t : state α C F} {i : asm.inst} (h : stackSem.inst i s = some t)
    (hc : t.clock = s.clock) : Runs s (.Inst i) t := by
  refine ⟨?_,hc⟩
  rw [evaluate, h]

theorem putLookup (r : Regs α) (i j : Nat) (x : word α) :
    FLOOKUP (puts r i x) j = if j = i then some (Word x) else FLOOKUP r j := by
  by_cases h : j = i <;> simp [puts,FLOOKUP,FUPDATE,h]

theorem selfPut (r : Regs α) (i : Nat) (x : word α)
    (h : FLOOKUP r i = some (Word x)) : puts r i x = r := by
  cases r with
  | mk look fin =>
    change look i = _ at h
    unfold puts FUPDATE
    congr 1
    funext j
    by_cases hj : j = i
    · subst j; simp [h]
    · simp [hj]

theorem movRun (s : state α C F) (i j : Nat) (x : word α)
    (h : FLOOKUP s.regs j = some (Word x)) :
    Runs s (move i j) {s with regs := puts s.regs i x} := by
  refine instRun ?_ rfl
  simp [stackSem.inst, get_var, h, set_var, puts]

theorem conRun (s : state α C F) (i : Nat) (w : Int) :
    Runs s (const_inst i w) {s with regs := puts s.regs i (i2w w)} := by
  refine instRun ?_ rfl
  simp [stackSem.inst, assign, word_exp, set_word, set_var, puts]

theorem fromNat (n : Nat) : (i2w (Int.ofNat n) : word α) = n2w n := by
  rw [Int.ofNat_eq_natCast, i2w, if_neg (Int.not_lt.mpr (Int.natCast_nonneg n)), Aux.M12PartF.num_natAbs]
  rfl

theorem cnRun (s : state α C F) (i n : Nat) :
    Runs s (const_inst i (int_of_num n)) {s with regs := puts s.regs i (n2w n)} := by
  have h := conRun s i (Int.ofNat n)
  rw [fromNat] at h
  exact h

theorem addRun (s : state α C F) (i j : Nat) (x y : word α)
    (h : FLOOKUP s.regs i = some (Word x)) (e : FLOOKUP s.regs j = some (Word y)) :
    Runs s (add_inst i j) {s with regs := puts s.regs i (x + y)} := by
  refine instRun ?_ rfl
  simp [stackSem.inst, assign, word_exp, get_var, h, e, wordSem.word_op,
    word_add, n2w, set_word, set_var, puts]

theorem subRun (s : state α C F) (i j : Nat) (x y : word α)
    (h : FLOOKUP s.regs i = some (Word x)) (e : FLOOKUP s.regs j = some (Word y)) :
    Runs s (sub_inst i j) {s with regs := puts s.regs i (x - y)} := by
  refine instRun ?_ rfl
  simp [stackSem.inst, assign, word_exp, get_var, h, e, wordSem.word_op,
    word_add, n2w, set_word, set_var, puts]

theorem leftRun (s : state α C F) (i n : Nat) (x : word α)
    (h : FLOOKUP s.regs i = some (Word x)) (hn : n < dimindex α) :
    Runs s (left_shift_inst i n) {s with regs := puts s.regs i (x <<< n)} := by
  refine instRun ?_ rfl
  have hn' : w2n (i2w (Int.ofNat n) : word α) = n := by
    rw [fromNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hn Nat.lt_two_pow_self)
  simp only [left_shift_inst, stackSem.inst, assign, word_exp, get_var, h, hn',
    wordSem.word_sh, if_neg (show ¬(n ≠ 0 ∧ n ≥ dimindex α) from fun h => Nat.not_le_of_gt hn h.2)]
  rfl

theorem rightRun (s : state α C F) (i n : Nat) (x : word α)
    (h : FLOOKUP s.regs i = some (Word x)) (hn : n < dimindex α) :
    Runs s (right_shift_inst i n) {s with regs := puts s.regs i (x >>> n)} := by
  refine instRun ?_ rfl
  have hn' : w2n (i2w (Int.ofNat n) : word α) = n := by
    rw [fromNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hn Nat.lt_two_pow_self)
  simp only [right_shift_inst, stackSem.inst, assign, word_exp, get_var, h, hn',
    wordSem.word_sh, if_neg (show ¬(n ≠ 0 ∧ n ≥ dimindex α) from fun h => Nat.not_le_of_gt hn h.2)]
  rfl

theorem incRun (s : state α C F) (aw : arch_width) (i : Nat) (x : word α)
    (hw : arch_width_bits aw = dimindex α) (h : FLOOKUP s.regs i = some (Word x)) :
    Runs s (add_bytes_in_word_inst aw i) {s with regs := puts s.regs i (x + bw)} := by
  refine instRun ?_ rfl
  have hb : (i2w (int_of_num (arch_bytes aw)) : word α) = bw := by
    rw [(width_data aw hw).1]
    exact fromNat _
  simp only [add_bytes_in_word_inst, stackSem.inst, assign, word_exp, get_var, List.map_cons, List.map_nil, h, hb]
  simp [wordSem.word_op, word_add, set_word, set_var, puts, n2w]
  rw [show (i2w (↑(arch_bytes aw)) : word α) = bw from hb]

theorem loadRun (s : state α C F) (i j : Nat) (a x : word α)
    (h : FLOOKUP s.regs j = some (Word a)) (hd : s.mdomain a) (hm : s.memory a = Word x) :
    Runs s (load_inst i j) {s with regs := puts s.regs i x} := by
  refine instRun ?_ rfl
  simp [stackSem.inst, word_exp, get_var, h, wordSem.word_op, word_add, mem_load, hd, hm,
    set_var, puts, Aux.M12PartF.i2w_ofInt, n2w]

theorem storeRun (s : state α C F) (i j : Nat) (a x : word α)
    (h : FLOOKUP s.regs j = some (Word a)) (hd : s.mdomain a)
    (hv : FLOOKUP s.regs i = some (Word x)) :
    Runs s (store_inst i j) {s with memory := UPDATE a (Word x) s.memory} := by
  refine instRun ?_ rfl
  simp [stackSem.inst, word_exp, get_var, h, hv, wordSem.word_op, word_add, mem_store, hd,
    Aux.M12PartF.i2w_ofInt, n2w]

theorem skipRun (s : state α C F) : Runs s .Skip s := by
  exact ⟨by rw [evaluate],rfl⟩

theorem lessRun (s t : state α C F) (i j : Nat) (x y : word α) (p q : prog)
    (hi : FLOOKUP s.regs i = some (Word x)) (hj : FLOOKUP s.regs j = some (Word y))
    (ht : word_lo x y → Runs s p t) (hf : ¬word_lo x y → Runs s q t) :
    Runs s (.If .Lower i (.Reg j) p q) t := by
  unfold Runs
  rw [evaluate]
  simp only [get_var_imm, get_var, hi,hj, wordSem.word_cmp]
  split
  · exact ht (by assumption)
  · exact hf (by assumption)

def selectCode : prog :=
  .If .Lower 3 (.Reg 2) (move 3 0) (.If .Lower 4 (.Reg 3) (move 3 0) .Skip)

theorem selectRun (s : state α C F) (x y z : word α)
    (h0 : FLOOKUP s.regs 0 = some (Word (mid x z)))
    (h2 : FLOOKUP s.regs 2 = some (Word (atWord x 255)))
    (h3 : FLOOKUP s.regs 3 = some (Word y))
    (h4 : FLOOKUP s.regs 4 = some (Word (z - bw * n2w 255))) :
    Runs s selectCode {s with regs := puts s.regs 3 (choicePtr x y z)} := by
  refine lessRun _ _ _ _ _ _ _ _ h3 h2 ?_ ?_
  · intro h
    rw [choicePtr, if_neg (fun hh => Nat.not_le_of_gt h hh.1)]
    exact movRun _ _ _ _ h0
  · intro h
    refine lessRun _ _ _ _ _ _ _ _ h4 h3 ?_ ?_
    · intro h'
      rw [choicePtr, if_neg (fun hh => Nat.not_le_of_gt h' hh.2)]
      exact movRun _ _ _ _ h0
    · intro h'
      rw [choicePtr, if_pos ⟨Nat.le_of_not_gt h,Nat.le_of_not_gt h'⟩, selfPut _ _ _ h3]
      exact skipRun s

def capCode : prog := .If .Lower 5 (.Reg 0) (.Seq (move 3 2) (add_inst 3 5)) .Skip

theorem capRun (s : state α C F) (x u : word α) (m : Nat)
    (h0 : FLOOKUP s.regs 0 = some (Word (u - x)))
    (h2 : FLOOKUP s.regs 2 = some (Word x))
    (h3 : FLOOKUP s.regs 3 = some (Word u))
    (h5 : FLOOKUP s.regs 5 = some (Word (cap α m))) :
    Runs s capCode {s with regs := puts s.regs 3 (clipped x u m)} := by
  refine lessRun _ _ _ _ _ _ _ _ h5 h0 ?_ ?_
  · intro h
    have he : ∀ (r : Regs α) (i : Nat) (a b : word α), puts (puts r i a) i b = puts r i b := by
      intro r i a b
      unfold puts FUPDATE
      congr 1
      funext j
      by_cases h : j = i <;> simp [h]
    rw [clipped, if_pos h, BitVec.add_comm, ← he s.regs 3 x]
    refine seqRun (movRun _ _ _ _ h2) (addRun _ _ _ x (cap α m) ?_ ?_)
    · simp [putLookup]
    · simp [putLookup, h5]
  · intro h
    rw [clipped, if_neg h, selfPut _ _ _ h3]
    exact skipRun s

def Before (s : state α C F) (ps : List prog) (t : state α C F) :=
  ∀ q qs, evaluate (list_Seq (ps ++ q :: qs),s) = evaluate (list_Seq (q :: qs),t)

theorem doneSteps (s : state α C F) : Before s [] s := fun _ _ => rfl

theorem step {s t u : state α C F} {p : prog} {ps : List prog}
    (hp : Runs s p t) (hq : Before t ps u) : Before s (p::ps) u := by
  intro q qs
  have e : list_Seq ((p::ps) ++ q :: qs) = .Seq p (list_Seq (ps ++ q :: qs)) := by
    cases ps <;> rfl
  rw [e, evaluate]
  simp only [hp.1,fix_clock, ← hp.2, Nat.min_self, if_true]
  exact hq q qs

theorem boundRun (s : state α C F) (aw : arch_width) (hw : arch_width_bits aw = dimindex α)
    (i : Nat) : Runs s (const_inst i (int_of_num (max_stack_alloc * arch_bytes aw)))
      {s with regs := puts s.regs i (bw * n2w 255)} := by
  have h := cnRun s i (max_stack_alloc * arch_bytes aw)
  have e : (n2w (max_stack_alloc * arch_bytes aw) : word α) = bw * n2w 255 := by
    rw [Nat.mul_comm, (width_data aw hw).1]
    exact BitVec.ofNat_mul _ _
  rw [e] at h
  exact h

def capInt (aw : arch_width) (m : Nat) : Int :=
  if m * arch_bytes aw < 2 ^ arch_width_bits aw then int_of_num (m * arch_bytes aw) else -1

theorem capConstRun (s : state α C F) (aw : arch_width) (hw : arch_width_bits aw = dimindex α)
    (m : Nat) : Runs s (const_inst 5 (capInt aw m)) {s with regs := puts s.regs 5 (cap α m)} := by
  have h := conRun s 5 (capInt aw m)
  have e : (i2w (capInt aw m) : word α) = cap α m := by
    unfold capInt cap dimword
    rw [hw, (width_data aw hw).1]
    split
    · rw [Nat.mul_comm]
      exact (fromNat _).trans (BitVec.ofNat_mul _ _)
    · rw [i2w, if_pos (by decide), Aux.M12PartF.num_natAbs]
      rfl
  rw [e] at h
  exact h

end Aux.M20PartJ
