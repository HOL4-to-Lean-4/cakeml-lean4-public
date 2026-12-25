import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.WordSimp
import CakeML.Aux.M12PartF.Relations
import CakeML.Aux.M12PartF.Words
import CakeML.Aux.M12PartF.Semantics
import CakeML.Aux.M12PartF.Environments

open Classical
noncomputable section
namespace word_simpProof
open HOL wordLang wordSem stackLang word_simp

/- HOL4: is_gc_word_const (Loc _ _) = T /\ is_gc_word_const (Word w) = (w && 1w = 0w) -/
def is_gc_word_const {α : Type} : word_loc α → Prop
  | .Loc _ _ => True
  | .Word w => (w &&& HOL.n2w 1) = HOL.n2w 0

/- HOL4: gc_fun_const_ok (f:'a gc_fun_type) =
    !x y. f x = SOME y ==> EVERY2 (\a b. is_gc_word_const a ==> b = a) (FST x) (FST y) -/
def gc_fun_const_ok {α : Type} (f : gc_fun_type α store_name) : Prop :=
  ∀ x y, f x = some y → HOL.LIST_REL (fun a b => is_gc_word_const a → b = a) x.1 y.1

/- HOL4: sf_gc_consts (StackFrame _ l0 sv h) (StackFrame _ l0' sw h') =
  (EVERY2 (\(ak, av) (bk, bv). (ak = bk) /\ (is_gc_word_const av ==> bv = av)) sv sw /\   l0 = l0' /\ h = h') -/
def sf_gc_consts {α : Type} (x y : stack_frame α) : Prop :=
  match x, y with
  | .StackFrame n l0 sv h, .StackFrame n' l0' sw h' =>
      HOL.LIST_REL (fun a b => a.1 = b.1 ∧ (is_gc_word_const a.2 → b.2 = a.2)) sv sw ∧ l0 = l0' ∧ h = h'

/- HOL4: get_above_handler s = case EL (LENGTH s.stack - (s.handler + 1)) s.stack of
                          | StackFrame _ _ _ (SOME (h,_,_)) => h -/
def get_above_handler {α C F : Type} (s : state α C F) : Nat :=
  match HOL.EL (s.stack.length - (s.handler + 1)) s.stack with
  | .StackFrame _ _ _ (some (h,_,_)) => h
  | .StackFrame _ _ _ none => HOL.ARB

/- HOL4: int_bit b (i:int) = if i < 0 then ~(BIT b (Num (int_not i))) else BIT b (Num i) -/
def int_bit (b : Nat) (i : Int) : Prop := if i < 0 then ¬ HOL.BIT b (int_bitwise.int_not i).natAbs else HOL.BIT b i.natAbs

/- HOL4: evaluate (SmartSeq p1 p2,s) = evaluate (Seq p1 p2,s) -/
theorem evaluate_SmartSeq {α C F : Type} (p1 p2 : wordLang.prog) (s : state α C F) : evaluate (SmartSeq p1 p2,s) = evaluate (.Seq p1 p2,s) := by
  unfold SmartSeq
  split
  · rename_i h
    subst p1
    rw [evaluate, show evaluate (.Skip,s) = (none,s) from by rw [evaluate]]
    simp [fix_clock]
  · rfl
/- HOL4: ∀p1 s. evaluate (Seq p1 Skip,s) = evaluate (p1,s) -/
theorem evaluate_Seq_Skip {α C F : Type} (p1 : wordLang.prog) (s : state α C F) : evaluate (.Seq p1 .Skip,s) = evaluate (p1,s) := by
  rw [evaluate, fix_clock_evaluate]
  generalize evaluate (p1,s) = rt
  obtain ⟨r,t⟩ := rt
  by_cases h : r = none
  · subst r
    simp only [ite_true, evaluate]
  · simp [h]
/- HOL4: evaluate (Seq Skip p,s) = evaluate (p,s) -/
theorem evaluate_Skip_Seq {α C F : Type} (p : wordLang.prog) (s : state α C F) : evaluate (.Seq .Skip p,s) = evaluate (p,s) := by
  rw [evaluate, show evaluate (.Skip,s) = (none,s) from by rw [evaluate]]
  simp [fix_clock]
/- HOL4: ∀(s:('a,'c,'ffi) wordSem$state) names c c' exit_names. (∀(v:('a,'c,'ffi) wordSem$state). evaluate (c',v) = evaluate (c,v)) ⇒ evaluate (Loop names c' exit_names,s) = evaluate (Loop names c exit_names,s) -/
theorem evaluate_Loop_body_cong {α C F : Type} (s : state α C F) (names exit_names : HOL.num_set) (c c' : wordLang.prog) : (∀ v : state α C F, evaluate (c',v) = evaluate (c,v)) → evaluate (.Loop names c' exit_names,s) = evaluate (.Loop names c exit_names,s) := by
  intro h
  generalize hn : s.clock = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
      rw [evaluate, evaluate]
      split
      · rfl
      · dsimp only
        rw [h]
        split
        · split
          · rfl
          · apply ih _ ?_ _ rfl
            simp only [dec_clock, fix_clock] at *
            omega
        · rfl
/- HOL4: ∀(s:('a,'c,'ffi) wordSem$state) names c c' exit_names. (∀(v:('a,'c,'ffi) wordSem$state). R v.gc_fun ⇒ evaluate (c',v) = evaluate (c,v)) ⇒ R s.gc_fun ⇒ evaluate (Loop names c' exit_names,s) = evaluate (Loop names c exit_names,s) -/
theorem evaluate_Loop_body_cong_gc {α C F : Type} (s : state α C F) (names exit_names : HOL.num_set) (c c' : wordLang.prog) (R : gc_fun_type α store_name → Prop) : (∀ v : state α C F, R v.gc_fun → evaluate (c',v) = evaluate (c,v)) → R s.gc_fun → evaluate (.Loop names c' exit_names,s) = evaluate (.Loop names c exit_names,s) := by
  intro h hs
  generalize hn : s.clock = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
      rw [evaluate, evaluate]
      split
      · rfl
      · rename_i env he
        dsimp only
        rw [h {s with locals := env} hs]
        have hg := Aux.M12PartF.evaluate_gc_fun c {s with locals := env} _ _ rfl
        split
        · split
          · rfl
          · apply ih _ ?_ _ ?_ rfl
            · simp only [dec_clock, fix_clock] at *
              omega
            · simpa only [dec_clock, fix_clock, hg] using hs
        · rfl
/- HOL4: evaluate (Seq_assoc p1 p2,s) = evaluate (Seq p1 p2,s) -/
theorem evaluate_Seq_assoc_lemma {α C F : Type} (p1 p2 : wordLang.prog) (s : state α C F) : evaluate (Seq_assoc p1 p2,s) = evaluate (.Seq p1 p2,s) := by
  have h : ∀ fuel a b (u : state α C F),
      evaluate (Seq_assoc_fuel fuel a b,u) = evaluate (.Seq a b,u) := by
    intro fuel
    induction fuel with
    | zero => exact fun a b u => evaluate_SmartSeq a b u
    | succ fuel ih =>
        intro a b u
        have hi (p : wordLang.prog) (v : state α C F) :
            evaluate (Seq_assoc_fuel fuel .Skip p,v) = evaluate (p,v) := by
          rw [ih, evaluate_Skip_Seq]
        cases b with
        | Skip => exact (evaluate_Seq_Skip a u).symm
        | Seq b1 b2 =>
            rw [Seq_assoc_fuel, ih]
            exact (Aux.M12PartF.seq_cong _ _ _ _ u (ih a b1 u) (fun _ => rfl)).trans
              (Aux.M12PartF.seq_assoc a b1 b2 u)
        | If c r ri b1 b2 =>
            rw [Seq_assoc_fuel, evaluate_SmartSeq]
            apply Aux.M12PartF.seq_cong _ _ _ _ u rfl
            intro v
            exact Aux.M12PartF.if_cong _ _ _ _ _ _ _ v (hi b1) (hi b2)
        | MustTerminate b =>
            rw [Seq_assoc_fuel, evaluate_SmartSeq]
            apply Aux.M12PartF.seq_cong _ _ _ _ u rfl
            intro v
            exact Aux.M12PartF.must_cong _ _ v (hi b)
        | Loop ns b es =>
            rw [Seq_assoc_fuel, evaluate_SmartSeq]
            apply Aux.M12PartF.seq_cong _ _ _ _ u rfl
            intro v
            exact evaluate_Loop_body_cong v ns es b _ (hi b)
        | Call ret dest args handler =>
            rw [Seq_assoc_fuel, evaluate_SmartSeq]
            apply Aux.M12PartF.seq_cong _ _ _ _ u rfl
            intro v
            exact Aux.M12PartF.call_map_cong _ hi ret dest args handler v
        | _ => exact evaluate_SmartSeq _ _ _
  exact h _ p1 p2 s
/- HOL4: evaluate (Seq_assoc Skip p,s) = evaluate (p,s) -/
theorem evaluate_Seq_assoc {α C F : Type} (p : wordLang.prog) (s : state α C F) : evaluate (Seq_assoc .Skip p,s) = evaluate (p,s) := by
  rw [evaluate_Seq_assoc_lemma, evaluate_Skip_Seq]
/- HOL4: dest_If_Eq_Imm x2 = SOME (n,w,p1,p2) ⇔ x2 = If Equal n (Imm w) p1 p2 -/
theorem dest_If_Eq_Imm_thm (x2 : wordLang.prog) : dest_If_Eq_Imm x2 = some (n,w,p1,p2) ↔ x2 = .If .Equal n (.Imm w) p1 p2 := by
  cases x2 <;> simp [dest_If_Eq_Imm, dest_If]
  rename_i c k r q q'
  cases c <;> cases r <;> simp [dest_If_Eq_Imm, dest_If]
/- HOL4: dest_If x2 = SOME (g1,g2,g3,g4,g5) ⇔ x2 = If g1 g2 g3 g4 g5 -/
theorem dest_If_thm (x2 : wordLang.prog) : dest_If x2 = some (g1,g2,g3,g4,g5) ↔ x2 = .If g1 g2 g3 g4 g5 := by
  cases x2 <;> simp [dest_If]
/- HOL4: dest_Seq p1 = (x1,x2) ==> evaluate (p1,s) = evaluate (Seq x1 x2,s) -/
theorem dest_Seq_IMP {α C F : Type} (p1 : wordLang.prog) (s : state α C F) (x1 x2 : wordLang.prog) : dest_Seq p1 = (x1,x2) → evaluate (p1,s) = evaluate (.Seq x1 x2,s) := by
  intro h
  cases p1 <;> simp only [dest_Seq, Prod.mk.injEq] at h
  all_goals obtain ⟨rfl,rfl⟩ := h
  all_goals first | rfl | exact (evaluate_Skip_Seq _ _).symm
/- HOL4: dest_Seq_Assign_Const v p = SOME (q,w) ==> evaluate (p,s) = evaluate (Seq q (Assign v (Const w)),s) -/
theorem dest_Seq_Assign_Const_IMP {α C F : Type} (v : Nat) (p : wordLang.prog) (s : state α C F) (q : wordLang.prog) (w : Int) : dest_Seq_Assign_Const v p = some (q,w) → evaluate (p,s) = evaluate (.Seq q (.Assign v (.Const w)),s) := by
  intro h
  unfold dest_Seq_Assign_Const at h
  generalize hd : dest_Seq p = pq at h
  obtain ⟨p1,p2⟩ := pq
  dsimp only at h
  cases p2 with
  | Assign m e =>
      cases e with
      | Const c =>
          by_cases hm : m = v
          · simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl,rfl⟩ := h
            subst m
            exact dest_Seq_IMP p s p1 _ hd
          · simp [hm] at h
      | _ => cases h
  | _ => cases h
/- HOL4: i2w (-i - 1) = ~(i2w i:'a word) -/
theorem i2w_not {α : Type} (i : Int) : HOL.i2w (-i - 1) = HOL.word_1comp (HOL.i2w i : HOL.word α) := by
  simp only [Aux.M12PartF.i2w_ofInt, Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.not_eq_neg_add, BitVec.sub_eq_add_neg]
  rfl
/- HOL4: i2w (int_not i) = ~(i2w i:'a word) -/
theorem i2w_int_not {α : Type} (i : Int) : HOL.i2w (int_bitwise.int_not i) = HOL.word_1comp (HOL.i2w i : HOL.word α) := by
  simpa [int_bitwise.int_not] using (i2w_not (α := α) i)
/- HOL4: b < dimindex(:'a) ==> ((i2w i:'a word) ' b = int_bit b i) -/
theorem i2w_bits {α : Type} (b : Nat) (i : Int) : b < HOL.dimindex α → HOL.fcp_index (HOL.i2w i : HOL.word α) b = int_bit b i := by
  intro hb
  cases i with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, Aux.M12PartF.i2w_ofInt, BitVec.ofInt_natCast,
        HOL.fcp_index, if_pos hb, BitVec.getLsbD_ofNat]
      simp [hb, Nat.testBit_eq_decide_div_mod_eq, int_bit, HOL.BIT,
        Int.not_lt.mpr (Int.natCast_nonneg n)]
  | negSucc n =>
      have he : Int.negSucc n = -(n : Int) - 1 := by omega
      rw [he, i2w_not, HOL.fcp_index, if_pos hb, BitVec.getLsbD_not,
        Aux.M12PartF.i2w_ofInt, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
      have hi : int_bitwise.int_not (-(n : Int) - 1) = (n : Int) := by
        unfold int_bitwise.int_not
        omega
      simp [hb, int_bit, hi, HOL.BIT, Nat.testBit_eq_decide_div_mod_eq,
        show -(n : Int) - 1 < 0 from by omega]
/- HOL4: i2w (int_and i j) = (i2w i && i2w j:'a word) -/
theorem i2w_int_and {α : Type} (i j : Int) : HOL.i2w (int_bitwise.int_and i j) = (HOL.i2w i &&& HOL.i2w j : HOL.word α) := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  rw [int_bitwise.int_and, Aux.M12PartF.getLsbD_bitwise _ _ _ _ hn,
    BitVec.getLsbD_and, Aux.M12PartF.getLsbD_i2w_bits _ _ hn,
    Aux.M12PartF.getLsbD_i2w_bits _ _ hn]
  simp
/- HOL4: i2w (int_or i j) = (i2w i || i2w j:'a word) -/
theorem i2w_int_or {α : Type} (i j : Int) : HOL.i2w (int_bitwise.int_or i j) = (HOL.i2w i ||| HOL.i2w j : HOL.word α) := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  rw [int_bitwise.int_or, Aux.M12PartF.getLsbD_bitwise _ _ _ _ hn,
    BitVec.getLsbD_or, Aux.M12PartF.getLsbD_i2w_bits _ _ hn,
    Aux.M12PartF.getLsbD_i2w_bits _ _ hn]
  simp
/- HOL4: i2w (int_xor i j) = (word_xor (i2w i) (i2w j):'a word) -/
theorem i2w_int_xor {α : Type} (i j : Int) : HOL.i2w (int_bitwise.int_xor i j) = HOL.word_xor (HOL.i2w i : HOL.word α) (HOL.i2w j : HOL.word α) := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  rw [int_bitwise.int_xor, Aux.M12PartF.getLsbD_bitwise _ _ _ _ hn,
    HOL.word_xor, BitVec.getLsbD_xor, Aux.M12PartF.getLsbD_i2w_bits _ _ hn,
    Aux.M12PartF.getLsbD_i2w_bits _ _ hn]
  simp
  cases decide (Aux.M12PartF.readBits (int_bitwise.bits_of_int i).1 (int_bitwise.bits_of_int i).2 n) <;>
    cases decide (Aux.M12PartF.readBits (int_bitwise.bits_of_int j).1 (int_bitwise.bits_of_int j).2 n) <;> rfl
/- HOL4: i2w (i - j) = (i2w i - i2w j:'a word) -/
theorem i2w_sub {α : Type} (i j : Int) : HOL.i2w (i-j) = (HOL.i2w i - HOL.i2w j : HOL.word α) := by
  simp only [Aux.M12PartF.i2w_ofInt, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
/- HOL4: word_op op (MAP (i2w) ws) = OPTION_MAP i2w (int_op op ws) -/
theorem int_op_correct {α : Type} (op : asm.binop) (ws : List Int) : wordSem.word_op op (ws.map (fun i => (HOL.i2w i : HOL.word α))) = ((int_op op ws).map (fun i => (HOL.i2w i : HOL.word α))) := by
  cases op with
  | Add =>
      simp only [word_op, int_op, Option.map_some]
      congr 1
      induction ws with
      | nil => simp [HOL.FOLDR, Aux.M12PartF.i2w_ofInt]
      | cons i is ih =>
          simpa [HOL.FOLDR, Aux.M12PartF.i2w_ofInt, BitVec.ofInt_add] using
            congrArg (fun w => BitVec.ofInt (HOL.dimindex α) i + w) ih
  | And =>
      simp only [word_op, int_op, Option.map_some]
      congr 1
      induction ws with
      | nil => simp [HOL.FOLDR, Aux.M12PartF.i2w_ofInt, BitVec.ofInt_neg]
      | cons i is ih => simpa [HOL.FOLDR, i2w_int_and] using congrArg (fun w => HOL.i2w i &&& w) ih
  | Or =>
      simp only [word_op, int_op, Option.map_some]
      congr 1
      induction ws with
      | nil => simp [HOL.FOLDR, Aux.M12PartF.i2w_ofInt]
      | cons i is ih => simpa [HOL.FOLDR, i2w_int_or] using congrArg (fun w => HOL.i2w i ||| w) ih
  | Xor =>
      simp only [word_op, int_op, Option.map_some]
      congr 1
      induction ws with
      | nil => simp [HOL.FOLDR, Aux.M12PartF.i2w_ofInt]
      | cons i is ih => simpa [HOL.FOLDR, i2w_int_xor] using congrArg (fun w => HOL.word_xor (HOL.i2w i) w) ih
  | Sub =>
      cases ws with
      | nil => rfl
      | cons i is =>
          cases is with
          | nil => rfl
          | cons j js =>
              cases js with
              | nil => simp [word_op, int_op, i2w_sub]
              | cons k ks => rfl
/- HOL4: int_unsigned (dimindex(:'a)) i = &w2n (i2w i:'a word) -/
theorem int_unsigned_i2w {α : Type} (i : Int) : int_unsigned (HOL.dimindex α) i = (HOL.w2n (HOL.i2w i : HOL.word α) : Int) := by
  rw [Aux.M12PartF.i2w_ofInt]
  change _ = ((BitVec.ofInt (HOL.dimindex α) i).toNat : Int)
  rw [BitVec.toNat_ofInt]
  unfold int_unsigned
  have hp : (0 : Int) < (2 : Int) ^ HOL.dimindex α := Int.pow_pos (by decide)
  have hn := Int.emod_nonneg i (by omega : (2 : Int) ^ HOL.dimindex α ≠ 0)
  simpa only [Int.natCast_pow] using (Int.toNat_of_nonneg hn).symm
/- HOL4: int_signed (dimindex(:'a)) i = w2i (i2w i:'a word) -/
theorem int_signed_i2w {α : Type} (i : Int) : int_signed (HOL.dimindex α) i = HOL.w2i (HOL.i2w i : HOL.word α) := by
  unfold int_signed
  rw [int_unsigned_i2w]
  generalize (HOL.i2w i : HOL.word α) = w
  have hd : 0 < HOL.dimindex α := by unfold HOL.dimindex; split <;> omega
  have hb : HOL.dimindex α - 1 < HOL.dimindex α := by omega
  have hm : HOL.word_msb w ↔ 2 ^ (HOL.dimindex α - 1) ≤ w.toNat := by
    rw [HOL.word_msb, HOL.fcp_index, if_pos hb, ← BitVec.msb_eq_getLsbD_last,
      BitVec.msb_eq_decide]
    simp
  change (if (w.toNat : Int) < (2 ^ (HOL.dimindex α - 1) : Nat) then (w.toNat : Int)
    else (w.toNat : Int) - (2 ^ HOL.dimindex α : Nat)) = HOL.w2i w
  rw [HOL.w2i]
  by_cases h : HOL.word_msb w
  · rw [if_pos h]
    have hn := hm.mp h
    rw [if_neg (by omega)]
    change (w.toNat : Int) - (2 ^ HOL.dimindex α : Nat) = -((-w).toNat : Int)
    rw [BitVec.toNat_neg]
    have hp := Nat.two_pow_pos (HOL.dimindex α - 1)
    have hw := w.isLt
    have hz : 0 < w.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega), Int.natCast_sub (by omega)]
    omega
  · rw [if_neg h]
    have hn : ¬ 2 ^ (HOL.dimindex α - 1) ≤ w.toNat := fun hn => h (hm.mpr hn)
    rw [if_pos (by omega)]
/- HOL4: i2w (&w2n w / &(2 ** n)) = w >>> n -/
theorem i2w_lsr {α : Type} (w : HOL.word α) (n : Nat) : HOL.i2w ((HOL.w2n w : Int) / (2:Int)^n) = HOL.word_lsr w n := by
  rw [Aux.M12PartF.i2w_ofInt]
  have hcast : (HOL.w2n w : Int) / (2:Int)^n = ((HOL.w2n w / 2^n : Nat) : Int) := by
    simp only [Int.natCast_ediv, Int.natCast_pow]
    rfl
  rw [hcast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w.isLt)
/- HOL4: n < dimindex(:'a) ==> i2w (w2i w / &(2 ** n)) = w >> n -/
theorem i2w_asr {α : Type} (w : HOL.word α) (n : Nat) : n < HOL.dimindex α → HOL.i2w (HOL.w2i w / (2:Int)^n) = HOL.word_asr w n := by
  intro _
  rw [Aux.M12PartF.i2w_ofInt, Aux.M12PartF.w2i_toInt, HOL.word_asr, BitVec.sshiftRight_eq,
    Int.shiftRight_eq_div_pow]
  rfl
/- HOL4: 0 < n /\ n < dimindex (:'a) ==> i2w (&w2n (w:'a word) / &(2 ** n) + (&w2n w % &(2 ** n)) * &(2 ** (dimindex (:'a) - n))) = word_ror w n -/
theorem i2w_ror {α : Type} (w : HOL.word α) (n : Nat) : 0 < n ∧ n < HOL.dimindex α → HOL.i2w ((HOL.w2n w : Int) / (2:Int)^n + ((HOL.w2n w : Int) % (2:Int)^n) * (2:Int)^(HOL.dimindex α-n)) = HOL.word_ror w n := by
  intro hn
  simpa only [Aux.M12PartF.i2w_ofInt, ← Int.natCast_pow, ← Int.natCast_ediv,
    ← Int.natCast_emod, ← Int.natCast_mul, ← Int.natCast_add, BitVec.ofInt_natCast,
    HOL.w2n, HOL.word_ror] using Aux.M12PartF.rotate_nat w n hn.2
/- HOL4: 0 < n /\ n < dimindex (:'a) ==> n2w (w2n (w:'a word) DIV 2 ** n + (w2n w MOD 2 ** n) * 2 ** (dimindex (:'a) - n)) = word_ror w n -/
theorem n2w_ror {α : Type} (w : HOL.word α) (n : Nat) : 0 < n ∧ n < HOL.dimindex α → HOL.n2w (HOL.w2n w / 2^n + (HOL.w2n w % 2^n) * 2^(HOL.dimindex α-n)) = HOL.word_ror w n := by
  intro h
  have he := i2w_ror w n h
  simpa only [Aux.M12PartF.i2w_ofInt, ← Int.natCast_pow, ← Int.natCast_ediv,
    ← Int.natCast_emod, ← Int.natCast_mul, ← Int.natCast_add,
    BitVec.ofInt_natCast] using he
/- HOL4: word_sh sh (i2w i:'a word) (w2n (i2w j:'a word)) = OPTION_MAP i2w (int_sh (dimindex (:'a)) sh i j) -/
theorem int_sh_correct {α : Type} (sh : ast.shift) (i j : Int) : wordSem.word_sh sh (HOL.i2w i : HOL.word α) (HOL.w2n (HOL.i2w j : HOL.word α)) = ((int_sh (HOL.dimindex α) sh i j).map (fun x => (HOL.i2w x : HOL.word α))) := by
  unfold int_sh word_sh
  rw [int_unsigned_i2w]
  simp only [Int.natAbs_natCast]
  generalize hn : HOL.w2n (HOL.i2w j : HOL.word α) = n
  by_cases hz : n = 0
  · cases sh <;> simp [hz, HOL.word_lsl, HOL.word_lsr, HOL.word_asr, HOL.word_ror]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_rotateRight, Nat.shiftLeft_eq, Nat.mul_mod]
  · by_cases hl : HOL.dimindex α ≤ n
    · simp [hz, hl]
    · simp only [hz, false_and, hl, and_false, ↓reduceIte, Option.map_some]
      cases sh with
      | Lsl => simpa only [Option.map_some, Option.some.injEq] using congrArg some (Aux.M12PartF.i2w_shiftLeft i n).symm
      | Lsr => simpa only [int_unsigned_i2w, Option.map_some, Option.some.injEq, Int.natCast_pow] using congrArg some (i2w_lsr (HOL.i2w i : HOL.word α) n).symm
      | Asr => simpa only [int_signed_i2w, Option.map_some, Option.some.injEq, Int.natCast_pow] using congrArg some (i2w_asr (HOL.i2w i : HOL.word α) n (by omega)).symm
      | Ror => simpa only [int_unsigned_i2w, Option.map_some, Option.some.injEq, Int.natCast_pow] using congrArg some (i2w_ror (HOL.i2w i : HOL.word α) n ⟨by omega, by omega⟩).symm
/- HOL4: int_bit n (&w2n w) = word_bit n w -/
theorem int_bit_unsigned {α : Type} (n : Nat) (w : HOL.word α) : int_bit n (HOL.w2n w : Int) = HOL.word_bit n w := by
  have hd : 0 < HOL.dimindex α := by
    unfold HOL.dimindex
    split <;> omega
  have hg : w.getLsbD n = w.toNat.testBit n := rfl
  rw [int_bit, if_neg (by omega : ¬ (HOL.w2n w : Int) < 0), Int.natAbs_natCast]
  by_cases hn : n < HOL.dimindex α
  · have hl : n ≤ HOL.dimindex α - 1 := by omega
    rw [HOL.word_bit, HOL.fcp_index, if_pos hn, hg, Nat.testBit_eq_decide_div_mod_eq]
    simp only [hl, true_and, HOL.BIT, decide_eq_true_eq]
  · have hf := Nat.testBit_lt_two_pow (BitVec.toNat_lt_twoPow_of_le (by omega : HOL.dimindex α ≤ n) (x := w))
    have hl : ¬ n ≤ HOL.dimindex α - 1 := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq] at hf
    have hh := of_decide_eq_false hf
    simp only [HOL.word_bit, hl, false_and, HOL.BIT, hh]
/- HOL4: int_and (&w2n w1) (&w2n w2) = 0 ⇔ w1 && w2 = 0w -/
theorem int_and_unsigned_eq_0 {α : Type} (w1 w2 : HOL.word α) : int_bitwise.int_and (HOL.w2n w1 : Int) (HOL.w2n w2 : Int) = 0 ↔ (w1 &&& w2) = HOL.n2w 0 := by
  rw [Aux.M12PartF.int_and_natCast, Int.natCast_eq_zero]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.toNat_and, BitVec.toNat_ofNat] using h
  · intro h
    have hh := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_and, BitVec.toNat_ofNat] using hh
/- HOL4: int_cmp (dimindex (:'a)) cmp i j = word_cmp cmp (i2w i:'a word) (i2w j) -/
theorem int_cmp_correct {α : Type} (cmp : asm.cmp) (i j : Int) : int_cmp (HOL.dimindex α) cmp i j ↔ asm.word_cmp cmp (HOL.i2w i : HOL.word α) (HOL.i2w j : HOL.word α) := by
  cases cmp <;> simp [int_cmp, asm.word_cmp, int_unsigned_i2w, int_signed_i2w,
    ← Aux.M12PartF.word_lt_w2i, int_and_unsigned_eq_0, HOL.word_lo,
    Int.natCast_inj, BitVec.toNat_inj]
/- HOL4: is_gc_const i ==> is_gc_word_const (Word (i2w i)) -/
theorem is_gc_const_i2w {α : Type} (i : Int) : is_gc_const i → is_gc_word_const (.Word (HOL.i2w i : HOL.word α)) := by
  intro h
  change int_bitwise.int_and i 1 = 0 at h
  have he := i2w_int_and (α := α) i 1
  rw [h] at he
  simpa [Aux.M12PartF.i2w_ofInt, is_gc_word_const] using he.symm
/- HOL4: ∀x. sf_gc_consts x x -/
theorem sf_gc_consts_refl {α : Type} (x : stack_frame α) : sf_gc_consts x x := by
  cases x with
  | StackFrame n l0 sv h =>
      exact ⟨Aux.M12PartF.rel_refl _ (by intro a; exact ⟨rfl, fun _ => rfl⟩) sv, rfl, rfl⟩
/- HOL4: sf_gc_consts a b /\ sf_gc_consts b c ==> sf_gc_consts a c -/
theorem sf_gc_consts_trans {α : Type} (a b c : stack_frame α) : sf_gc_consts a b ∧ sf_gc_consts b c → sf_gc_consts a c := by
  cases a
  cases b
  cases c
  simp only [sf_gc_consts]
  intro h
  refine ⟨Aux.M12PartF.rel_trans _ ?_ _ _ _ h.1.1 h.2.1,
    h.1.2.1.trans h.2.2.1, h.1.2.2.trans h.2.2.2⟩
  intro a b c hab hbc
  exact ⟨hab.1.trans hbc.1, fun ha => (hbc.2 (hab.2 ha ▸ ha)).trans (hab.2 ha)⟩
/- HOL4: strip_const xs = SOME x ==> MAP (word_exp s) xs = MAP (SOME o Word o i2w) x -/
theorem strip_const_thm {α C F : Type} (xs : List wordLang.exp) (x : List Int) (s : state α C F) : strip_const xs = some x → (xs.map (word_exp s)) = x.map (fun i => some (.Word (HOL.i2w i))) := by
  intro h
  induction xs generalizing x with
  | nil => simpa [strip_const] using h.symm
  | cons e es ih =>
      cases e <;> simp only [strip_const] at h
      all_goals try { cases h }
      obtain ⟨ys, he, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [List.map, word_exp, ih ys he]
/- HOL4: the_words (MAP (SOME o Word) x) = SOME x -/
theorem the_words_thm {α : Type} (x : List (HOL.word α)) : wordSem.the_words (x.map (fun w => some (.Word w))) = some x := by
  induction x with
  | nil => rfl
  | cons w ws ih => simp [wordSem.the_words, ih]
/- HOL4: the_words (MAP (SOME o Word o i2w) xs) = SOME (MAP i2w xs) -/
theorem the_words_int_thm {α : Type} (xs : List Int) : wordSem.the_words (xs.map (fun i => some (.Word (HOL.i2w i : HOL.word α)))) = some (xs.map (fun i => (HOL.i2w i : HOL.word α))) := by
  simpa only [List.map_map] using
    (the_words_thm (xs.map (fun i => (HOL.i2w i : HOL.word α))))

/- HOL4: !bits e cs s. bits = dimindex (:'a) /\ (!v w. lookup v cs = SOME w ==> get_var v (s:('a,'c,'ffi) wordSem$state) = SOME (Word (i2w w))) ==> word_exp s (const_fp_exp bits e cs) = word_exp s e -/
theorem const_fp_exp_word_exp_lemma {α C F : Type} (bits : Nat) (e : wordLang.exp) (cs : HOL.num_map Int) (s : state α C F) : bits = HOL.dimindex α ∧ (∀ v w, sptree.lookup v cs = some w → wordSem.get_var v s = some (.Word (HOL.i2w w))) → wordSem.word_exp s (const_fp_exp bits e cs) = wordSem.word_exp s e := by
  rintro ⟨rfl,hcs⟩
  fun_induction wordLang.every_var_exp (fun _ => True) e with
  | case1 v =>
      cases hv : sptree.lookup v cs <;> simp [const_fp_exp, hv, word_exp, hcs]
  | case2 e ih => simp [const_fp_exp]
  | case3 op es ih =>
      have hm : (es.map (fun e => const_fp_exp (HOL.dimindex α) e cs)).map (word_exp s) =
          es.map (word_exp s) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro a ha
        exact ih a ha
      rw [const_fp_exp]
      split
      · rename_i ws hs
        have hw := strip_const_thm _ ws s hs
        have ht := the_words_int_thm (α := α) ws
        conv => rhs; rw [word_exp]
        rw [← hm, hw, ht]
        split
        · rename_i c hc
          rw [word_exp]
          have hop := int_op_correct (α := α) op ws
          rw [hc] at hop
          simp only [Option.map_some] at hop
          simp only [hop, Option.map_some]
        · rw [word_exp]
          simp only [List.map_map, Function.comp_def, word_exp]
          rw [the_words_int_thm]
      · rw [word_exp, hm, word_exp]
  | case4 sh e f ihe ihf =>
      rw [const_fp_exp]
      generalize he : const_fp_exp (HOL.dimindex α) e cs = e' at ihe ⊢
      generalize hf : const_fp_exp (HOL.dimindex α) f cs = f' at ihf ⊢
      have hshift : word_exp s (.Shift sh e' f') = word_exp s (.Shift sh e f) := by
        rw [word_exp, word_exp, ihe, ihf]
      cases e' <;> cases f' <;> dsimp only at hshift ⊢
      all_goals try exact hshift
      rename_i i j
      cases hk : int_sh (HOL.dimindex α) sh i j with
      | some k =>
          rw [← hshift]
          simp only [word_exp, int_sh_correct, hk, Option.map_some]
      | none => exact hshift
  | case5 e h1 h2 h3 h4 =>
      cases e <;> try { simp [const_fp_exp] }
      all_goals first
        | exact False.elim (h1 _ rfl)
        | exact False.elim (h2 _ rfl)
        | exact False.elim (h3 _ _ rfl)
        | exact False.elim (h4 _ _ _ rfl)
/- HOL4: !e cs s. (!v w. lookup v cs = SOME w ==> get_var v (s:('a,'c,'ffi) wordSem$state) = SOME (Word (i2w w))) ==> word_exp s (const_fp_exp (dimindex (:'a)) e cs) = word_exp s e -/
theorem const_fp_exp_word_exp {α C F : Type} (e : wordLang.exp) (cs : HOL.num_map Int) (s : state α C F) : (∀ v w, sptree.lookup v cs = some w → wordSem.get_var v s = some (.Word (HOL.i2w w))) → wordSem.word_exp s (const_fp_exp (HOL.dimindex α) e cs) = wordSem.word_exp s e := by
  intro h
  exact const_fp_exp_word_exp_lemma _ e cs s ⟨rfl,h⟩
/- HOL4: !e cs s c. (!v w. lookup v cs = SOME w ==> get_var v (s:('a,'c,'ffi) wordSem$state) = SOME (Word (i2w w))) /\ const_fp_exp (dimindex (:'a)) e cs = Const c ==> word_exp s e = SOME (Word (i2w c)) -/
theorem const_fp_exp_word_exp_const {α C F : Type} (e : wordLang.exp) (cs : HOL.num_map Int) (s : state α C F) (c : Int) : (∀ v w, sptree.lookup v cs = some w → wordSem.get_var v s = some (.Word (HOL.i2w w))) ∧ const_fp_exp (HOL.dimindex α) e cs = .Const c → wordSem.word_exp s e = some (.Word (HOL.i2w c)) := by
  rintro ⟨hc, he⟩
  rw [← const_fp_exp_word_exp e cs s hc, he]
  rw [word_exp]
/- HOL4: !moves x s s' v. set_vars (MAP FST moves) x s = s' /\ ALOOKUP moves v = NONE ==> get_var v s' = get_var v s -/
theorem set_vars_move_NONE {α β C F : Type} (moves : List (Nat × β)) (x : List (word_loc α)) (s s' : state α C F) (v : Nat) : wordSem.set_vars (moves.map Prod.fst) x s = s' ∧ HOL.ALOOKUP moves v = none → wordSem.get_var v s' = wordSem.get_var v s := by
  rintro ⟨rfl, hn⟩
  unfold get_var set_vars
  induction moves generalizing x with
  | nil => rfl
  | cons a as ih =>
      simp only [HOL.ALOOKUP] at hn
      by_cases h : a.1 = v
      · simp [h] at hn
      · simp only [h, ↓reduceIte] at hn
        cases x with
        | nil => rfl
        | cons b bs =>
            simpa [sptree.alist_insert, Aux.lookup_insert, Ne.symm h] using ih bs hn
/- HOL4: !moves x v w s s'. set_vars (MAP FST moves) x s = s' /\ get_vars (MAP SND moves) s = SOME x /\ ALOOKUP moves v = SOME w ==> get_var v s' = get_var w s -/
theorem set_vars_move_SOME {α C F : Type} (moves : List (Nat × Nat)) (x : List (word_loc α)) (v w : Nat) (s s' : state α C F) : wordSem.set_vars (moves.map Prod.fst) x s = s' ∧ wordSem.get_vars (moves.map Prod.snd) s = some x ∧ HOL.ALOOKUP moves v = some w → wordSem.get_var v s' = wordSem.get_var w s := by
  rintro ⟨rfl, hg, hm⟩
  induction moves generalizing x with
  | nil => simp [HOL.ALOOKUP] at hm
  | cons a as ih =>
      cases hv : get_var a.2 s with
      | none => simp [get_vars, hv] at hg
      | some b =>
          cases ht : get_vars (as.map Prod.snd) s with
          | none => simp [get_vars, ht] at hg
          | some bs =>
              simp only [List.map_cons, get_vars, hv, ht, Option.some.injEq] at hg
              subst x
              simp only [HOL.ALOOKUP] at hm
              by_cases ha : a.1 = v
              · simp only [ha, ↓reduceIte, Option.some.injEq] at hm
                rw [show v = a.1 from ha.symm, ← hm]
                simpa [get_var, set_vars, sptree.alist_insert, Aux.lookup_insert] using hv.symm
              · simp only [ha, ↓reduceIte] at hm
                simpa [get_var, set_vars, sptree.alist_insert, Aux.lookup_insert, Ne.symm ha]
                  using ih bs ht hm
/- HOL4: !s s' moves x v. get_vars (MAP SND moves) s = SOME x /\ set_vars (MAP FST moves) x s = s' ==> get_var v s' = case ALOOKUP moves v of SOME w => get_var w s | NONE => get_var v s -/
theorem get_var_move_thm {α C F : Type} (s s' : state α C F) (moves : List (Nat × Nat)) (x : List (word_loc α)) (v : Nat) : wordSem.get_vars (moves.map Prod.snd) s = some x ∧ wordSem.set_vars (moves.map Prod.fst) x s = s' → wordSem.get_var v s' = match HOL.ALOOKUP moves v with | some w => wordSem.get_var w s | none => wordSem.get_var v s := by
  rintro ⟨hg, hs⟩
  split
  · rename_i w hw
    exact set_vars_move_SOME moves x v w s s' ⟨hs,hg,hw⟩
  · rename_i hn
    exact set_vars_move_NONE moves x s s' v ⟨hs,hn⟩
/- HOL4: !moves v cs cs'. ALOOKUP moves v = NONE /\ lookup v cs = lookup v cs' ==> lookup v (const_fp_move_cs moves cs cs') = lookup v cs' -/
theorem lookup_const_fp_move_cs_NONE {α : Type} (moves : List (Nat × Nat)) (v : Nat) (cs cs' : HOL.num_map α) : HOL.ALOOKUP moves v = none ∧ sptree.lookup v cs = sptree.lookup v cs' → sptree.lookup v (const_fp_move_cs moves cs cs') = sptree.lookup v cs' := by
  rintro ⟨hn, he⟩
  induction moves generalizing cs' with
  | nil => rfl
  | cons a as ih =>
      simp only [HOL.ALOOKUP] at hn
      by_cases hq : a.1 = v
      · simp [hq] at hn
      · simp only [hq, ↓reduceIte] at hn
        simp only [const_fp_move_cs]
        split
        · rw [ih _ hn (by simpa [Aux.lookup_insert, Ne.symm hq] using he)]
          simp [Aux.lookup_insert, Ne.symm hq]
        · rw [ih _ hn (by simpa [Aux.lookup_delete, Ne.symm hq] using he)]
          simp [Aux.lookup_delete, Ne.symm hq]
/- HOL4: !moves q cs cs' x. ¬MEM q (MAP FST moves) /\ lookup q cs' = x ==> lookup q (const_fp_move_cs moves cs cs') = x -/
theorem lookup_const_fp_move_cs_SOME_part {α : Type} (moves : List (Nat × Nat)) (q : Nat) (cs cs' : HOL.num_map α) (x : Option α) : ¬ List.Mem q (moves.map Prod.fst) ∧ sptree.lookup q cs' = x → sptree.lookup q (const_fp_move_cs moves cs cs') = x := by
  rintro ⟨hn, he⟩
  subst x
  induction moves generalizing cs' with
  | nil => rfl
  | cons a as ih =>
      have hq : q ≠ a.1 := by
        intro h
        apply hn
        exact h ▸ List.Mem.head _
      have ht : ¬ List.Mem q (as.map Prod.fst) := fun h => hn (List.Mem.tail _ h)
      simp only [const_fp_move_cs]
      split
      · rw [ih _ ht, Aux.lookup_insert, if_neg hq]
      · rw [ih _ ht, Aux.lookup_delete, if_neg hq]
/- HOL4: !moves v w cs cs'. ALOOKUP moves v = SOME w /\ ALL_DISTINCT (MAP FST moves) /\ lookup v cs = lookup v cs' ==> lookup v (const_fp_move_cs moves cs cs') = lookup w cs -/
theorem lookup_const_fp_move_cs_SOME {α : Type} (moves : List (Nat × Nat)) (v w : Nat) (cs cs' : HOL.num_map α) : HOL.ALOOKUP moves v = some w ∧ HOL.ALL_DISTINCT (moves.map Prod.fst) ∧ sptree.lookup v cs = sptree.lookup v cs' → sptree.lookup v (const_fp_move_cs moves cs cs') = sptree.lookup w cs := by
  rintro ⟨hm, hd, he⟩
  induction moves generalizing cs' with
  | nil => simp [HOL.ALOOKUP] at hm
  | cons a as ih =>
      simp only [HOL.ALL_DISTINCT, List.map_cons] at hd
      simp only [HOL.ALOOKUP] at hm
      by_cases ha : a.1 = v
      · simp only [ha, ↓reduceIte, Option.some.injEq] at hm
        simp only [const_fp_move_cs]
        split
        · apply lookup_const_fp_move_cs_SOME_part
          refine ⟨?_, ?_⟩
          · simpa only [← ha] using hd.1
          · simpa [Aux.lookup_insert, ha, hm] using (by assumption : sptree.lookup a.2 cs = some _).symm
        · apply lookup_const_fp_move_cs_SOME_part
          refine ⟨?_, ?_⟩
          · simpa only [← ha] using hd.1
          · simpa [Aux.lookup_delete, ha, hm] using (by assumption : sptree.lookup a.2 cs = none).symm
      · simp only [ha, ↓reduceIte] at hm
        simp only [const_fp_move_cs]
        split
        · apply ih _ hm hd.2
          simpa [Aux.lookup_insert, Ne.symm ha] using he
        · apply ih _ hm hd.2
          simpa [Aux.lookup_delete, Ne.symm ha] using he
/- HOL4: !v moves cs. ALL_DISTINCT (MAP FST moves) ==> lookup v (const_fp_move_cs moves cs cs) = case ALOOKUP moves v of SOME w => lookup w cs | NONE => lookup v cs -/
theorem lookup_const_fp_move_cs {α : Type} (v : Nat) (moves : List (Nat × Nat)) (cs : HOL.num_map α) : HOL.ALL_DISTINCT (moves.map Prod.fst) → sptree.lookup v (const_fp_move_cs moves cs cs) = match HOL.ALOOKUP moves v with | some w => sptree.lookup w cs | none => sptree.lookup v cs := by
  intro hd
  split
  · rename_i w hw
    exact lookup_const_fp_move_cs_SOME moves v w cs cs ⟨hw,hd,rfl⟩
  · rename_i hn
    exact lookup_const_fp_move_cs_NONE moves v cs cs ⟨hn,rfl⟩
/- HOL4: !x y s cs. (!v w. lookup v cs = SOME w ==> get_var v s = SOME (Word (i2w w))) /\ get_var_imm_cs x cs = SOME y ==> get_var_imm x s = SOME (Word (i2w y)) -/
theorem get_var_imm_cs_imp_get_var_imm {α C F : Type} (x : asm.reg_imm) (y : Int) (s : state α C F) (cs : HOL.num_map Int) : (∀ v w, sptree.lookup v cs = some w → wordSem.get_var v s = some (.Word (HOL.i2w w))) ∧ get_var_imm_cs x cs = some y → wordSem.get_var_imm x s = some (.Word (HOL.i2w y)) := by
  rintro ⟨hc, hx⟩
  cases x with
  | Reg n => exact hc n y hx
  | Imm w =>
      simp only [get_var_imm_cs, Option.some.injEq] at hx
      subst y
      rfl
/- HOL4: (∀v w. lookup v cs = SOME w ⇒ get_var v s = SOME (Word (i2w w))) ∧ const_fp_if_args cmp lhs rhs cs = (lhs',rhs') ⇒ ∀p1 p2. evaluate (If cmp lhs' rhs' p1 p2,s) = evaluate (If cmp lhs rhs p1 p2,s) -/
theorem evaluate_const_fp_if_args {α C F : Type} (cmp : asm.cmp) (lhs lhs' : Nat) (rhs rhs' : asm.reg_imm) (cs : HOL.num_map Int) (s : state α C F) : (∀ v w, sptree.lookup v cs = some w → wordSem.get_var v s = some (.Word (HOL.i2w w))) ∧ const_fp_if_args cmp lhs rhs cs = (lhs',rhs') → ∀ p1 p2, evaluate (.If cmp lhs' rhs' p1 p2,s) = evaluate (.If cmp lhs rhs p1 p2,s) := by
  rintro ⟨hc, he⟩ p q
  cases rhs with
  | Imm i =>
      simp only [const_fp_if_args, get_var_imm_cs, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
  | Reg r =>
      cases hr : sptree.lookup r cs with
      | some w =>
          simp only [const_fp_if_args, get_var_imm_cs, hr, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [evaluate, evaluate]
          simp only [get_var_imm, hc r w hr]
      | none =>
          cases hl : sptree.lookup lhs cs with
          | none =>
              simp only [const_fp_if_args, get_var_imm_cs, hr, hl, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rfl
          | some w =>
              cases cmp <;> simp only [const_fp_if_args, get_var_imm_cs, hr, hl, cmp_symmetric,
                ↓reduceIte, Prod.mk.injEq] at he
              all_goals obtain ⟨rfl, rfl⟩ := he
              all_goals first | rfl | skip
              all_goals rw [evaluate, evaluate]
              all_goals simp only [get_var_imm, hc lhs w hl]
              all_goals cases hv : get_var r s with
              | none => rfl
              | some x => cases x <;> simp [wordSem.word_cmp, eq_comm]
/- HOL4: !k1 k2 v s. get_var k1 (set_var k2 v s) = if k1 = k2 then SOME v else get_var k1 s -/
theorem get_var_set_var_thm {α C F : Type} (k1 k2 : Nat) (v : word_loc α) (s : state α C F) : wordSem.get_var k1 (wordSem.set_var k2 v s) = if k1 = k2 then some v else wordSem.get_var k1 s := by
  exact Aux.lookup_insert v k2 s.locals k1
/- HOL4: !v addr x s. mem_store addr x s = SOME s' ==> get_var v s' = get_var v s -/
theorem get_var_mem_store_thm {α C F : Type} (v : Nat) (addr : HOL.word α) (x : word_loc α) (s s' : state α C F) : wordSem.mem_store addr x s = some s' → wordSem.get_var v s' = wordSem.get_var v s := by
  intro h
  unfold mem_store at h
  split at h <;> cases h <;> rfl
/- HOL4: !x v1 v2 s cs w. (!v w. lookup v cs = SOME w ==> get_var v s = SOME (Word (i2w w))) /\ lookup v2 (delete v1 cs) = SOME w ==> get_var v2 (set_var v1 x s) = SOME (Word (i2w w)) -/
theorem cs_delete_if_set {α C F : Type} (x : word_loc α) (v1 v2 : Nat) (s : state α C F) (cs : HOL.num_map Int) (w : Int) : (∀ v w, sptree.lookup v cs = some w → wordSem.get_var v s = some (.Word (HOL.i2w w))) ∧ sptree.lookup v2 (sptree.delete v1 cs) = some w → wordSem.get_var v2 (wordSem.set_var v1 x s) = some (.Word (HOL.i2w w)) := by
  rintro ⟨hc, hd⟩
  rw [Aux.lookup_delete] at hd
  split at hd
  · cases hd
  · rename_i hn
    simpa [get_var_set_var_thm, hn] using hc _ _ hd
/- HOL4: !x1 x2 v1 v2 v3 s cs w. (!v w. lookup v cs = SOME w ==> get_var v s = SOME (Word (i2w w))) /\ lookup v3 (delete v2 (delete v1 cs)) = SOME w ==> get_var v3 (set_var v2 x2 (set_var v1 x1 s)) = SOME (Word (i2w w)) -/
theorem cs_delete_if_set_x2 {α C F : Type} (x1 x2 : word_loc α) (v1 v2 v3 : Nat) (s : state α C F) (cs : HOL.num_map Int) (w : Int) : (∀ v w, sptree.lookup v cs = some w → wordSem.get_var v s = some (.Word (HOL.i2w w))) ∧ sptree.lookup v3 (sptree.delete v2 (sptree.delete v1 cs)) = some w → wordSem.get_var v3 (wordSem.set_var v2 x2 (wordSem.set_var v1 x1 s)) = some (.Word (HOL.i2w w)) := by
  rintro ⟨hc, hd⟩
  apply cs_delete_if_set x2 v2 v3 (set_var v1 x1 s) (sptree.delete v1 cs) w
  exact ⟨fun v w hv => cs_delete_if_set x1 v1 v s cs w ⟨hc, hv⟩, hd⟩
/- HOL4: !m1 m2 k x. lookup k (inter_eq m1 m2) = SOME x ==> lookup k m1 = SOME x /\ lookup k m2 = SOME x -/
theorem lookup_inter_eq_some {α : Type} (m1 m2 : HOL.num_map α) (k : Nat) (x : α) : sptree.lookup k (sptree.inter_eq m1 m2) = some x → sptree.lookup k m1 = some x ∧ sptree.lookup k m2 = some x := by
  intro h
  rw [Aux.M12PartF.lookup_inter_eq] at h
  cases hl : sptree.lookup k m1 <;> simp_all [Option.filter]
/- HOL4: !t k v f. lookup k (filter_v f t) = SOME v ==> f v -/
theorem lookup_filter_v_SOME {α : Type} (t : HOL.num_map α) (k : Nat) (v : α) (f : α → Prop) : sptree.lookup k (sptree.filter_v f t) = some v → f v := by
  intro h
  rw [Aux.M12PartF.lookup_filter] at h
  cases hl : sptree.lookup k t <;> simp_all [Option.filter]
  exact h.2 ▸ h.1
/- HOL4: !t k v f. lookup k (filter_v f t) = SOME v ==> lookup k t = SOME v -/
theorem lookup_filter_v_SOME_imp {α : Type} (t : HOL.num_map α) (k : Nat) (v : α) (f : α → Prop) : sptree.lookup k (sptree.filter_v f t) = some v → sptree.lookup k t = some v := by
  intro h
  rw [Aux.M12PartF.lookup_filter] at h
  cases hl : sptree.lookup k t <;> simp_all [Option.filter]
/- HOL4: !R l1 l2 l1' l2'. LIST_REL R (l1 ++ l2) (l1' ++ l2') /\ LENGTH l1 = LENGTH l1' ==> LIST_REL R l1 l1' -/
theorem LIST_REL_prefix {α β : Type} (R : α → β → Prop) (l1 : List α) (l2 : List α) (l1' : List β) (l2' : List β) : HOL.LIST_REL R (l1 ++ l2) (l1' ++ l2') ∧ l1.length = l1'.length → HOL.LIST_REL R l1 l1' := by
  intro h
  induction l1 generalizing l1' with
  | nil => cases l1' <;> simp_all [HOL.LIST_REL]
  | cons a as ih =>
      cases l1' with
      | nil => simp at h
      | cons b bs =>
          exact ⟨h.1.1, ih bs ⟨h.1.2, by simpa using h.2⟩⟩
/- HOL4: !l0 l1 l2 R. LIST_REL R (l0 ++ l1) l2 ==> LIST_REL R l0 (TAKE (LENGTH l0) l2) /\ LIST_REL R l1 (DROP (LENGTH l0) l2) -/
theorem LIST_REL_append_left {α β : Type} (l0 : List α) (l1 : List α) (l2 : List β) (R : α → β → Prop) : HOL.LIST_REL R (l0 ++ l1) l2 → HOL.LIST_REL R l0 (l2.take l0.length) ∧ HOL.LIST_REL R l1 (l2.drop l0.length) := by
  induction l0 generalizing l2 with
  | nil => intro h; exact ⟨True.intro, h⟩
  | cons a as ih =>
      cases l2 with
      | nil => simp [HOL.LIST_REL]
      | cons b bs =>
          intro h
          have ht := ih bs h.2
          exact ⟨⟨h.1, ht.1⟩, ht.2⟩
/- HOL4: !x1 x2 x3 x4 s. (push_env x1 x2 (set_store x3 x4 s)).stack = (push_env x1 x2 s).stack -/
theorem push_env_set_store_stack {α C F : Type} (x1 : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (x2 : Option (Nat × wordLang.prog × Nat × Nat)) (x3 : store_name) (x4 : word_loc α) (s : state α C F) : (push_env x1 x2 (set_store x3 x4 s)).stack = (push_env x1 x2 s).stack := by
  rfl
/- HOL4: !s. pop_env s = SOME s' ==> s'.gc_fun = s.gc_fun -/
theorem pop_env_stack_gc {α C F : Type} (s s' : state α C F) : pop_env s = some s' → s'.gc_fun = s.gc_fun := by
  intro h
  unfold pop_env at h
  split at h <;> cases h <;> rfl
/- HOL4: !l1 l2 k v. LIST_REL (\(ak,av) (bk,bv). ak = bk /\ (is_gc_word_const av ==> bv = av)) l1 l2 /\ is_gc_word_const v /\ ALOOKUP l1 k = SOME v ==> ALOOKUP l2 k = SOME v -/
theorem ALOOKUP_LIST_REL_sf_gc_consts {κ α : Type} (l1 l2 : List (κ × word_loc α)) (k : κ) (v : word_loc α) : HOL.LIST_REL (fun a b => a.1 = b.1 ∧ (is_gc_word_const a.2 → b.2 = a.2)) l1 l2 ∧ is_gc_word_const v ∧ HOL.ALOOKUP l1 k = some v → HOL.ALOOKUP l2 k = some v := by
  rintro ⟨hr, hp, hv⟩
  exact Aux.M12PartF.rel_alookup _ l1 l2 k v hr hv hp
/- HOL4: !l1 l2 k v. LIST_REL (\(ak,av) (bk,bv). ak = bk /\ (is_gc_word_const av ==> bv = av)) l1 l2 /\ ALOOKUP l1 k = NONE ==> ALOOKUP l2 k = NONE -/
theorem ALOOKUP_LIST_REL_sf_gc_consts_NONE {κ α β : Type} (l1 l2 : List (κ × word_loc α)) (k : κ) (v : β) : HOL.LIST_REL (fun a b => a.1 = b.1 ∧ (is_gc_word_const a.2 → b.2 = a.2)) l1 l2 ∧ HOL.ALOOKUP l1 k = none → HOL.ALOOKUP l2 k = none := by
  rintro ⟨hr, hv⟩
  exact Aux.M12PartF.rel_alookup_none _ l1 l2 k hr hv

/- HOL4: ∀l. ALL_DISTINCT (MAP FST l) /\ PERM l (f l) ==> ALL_DISTINCT (MAP FST (f l)) -/
theorem ALL_DISTINCT_PERM_FST {κ α : Type} (l : List (κ × α)) (f : List (κ × α) → List (κ × α)) : HOL.ALL_DISTINCT (l.map Prod.fst) ∧ HOL.PERM l (f l) → HOL.ALL_DISTINCT ((f l).map Prod.fst) := by
  rintro ⟨hd, hp⟩
  apply (Aux.M12PartF.distinct_iff _).mpr
  exact ((Aux.M12PartF.perm_iff _ _).mp hp |>.map Prod.fst).nodup_iff.mp
    ((Aux.M12PartF.distinct_iff _).mp hd)
/- HOL4: !f l' l k v. LIST_REL (\(ak,av) (bk,bv). (ak = bk) /\ (f av ==> bv = av)) l' l /\ ALOOKUP l' k = SOME v /\ f v ==> ALOOKUP l k = SOME v -/
theorem ALOOKUP_LIST_REL_value_rel {κ α : Type} (f : α → Prop) (l' l : List (κ × α)) (k : κ) (v : α) : HOL.LIST_REL (fun a b => a.1 = b.1 ∧ (f a.2 → b.2 = a.2)) l' l ∧ HOL.ALOOKUP l' k = some v ∧ f v → HOL.ALOOKUP l k = some v := by
  rintro ⟨hr, hv, hp⟩
  exact Aux.M12PartF.rel_alookup f l' l k v hr hv hp
/- HOL4: !l1 l2. ALL_DISTINCT (MAP FST l1) /\ PERM l1 l2 ==> ALOOKUP l1 = ALOOKUP l2 -/
theorem ALOOKUP_ALL_DISTINCT_FST_PERM {κ α : Type} (l1 l2 : List (κ × α)) : HOL.ALL_DISTINCT (l1.map Prod.fst) ∧ HOL.PERM l1 l2 → HOL.ALOOKUP l1 = HOL.ALOOKUP l2 := by
  rintro ⟨hd, hp⟩
  exact Aux.M12PartF.alookup_perm l1 l2 ((Aux.M12PartF.perm_iff _ _).mp hp)
    ((Aux.M12PartF.distinct_iff _).mp hd)
/- HOL4: !l1 f k v. ALL_DISTINCT (MAP FST l1) /\ PERM l1 (f l1) /\ ALOOKUP l1 k = SOME v ==> ALOOKUP (f l1) k = SOME v -/
theorem ALOOKUP_ALL_DISTINCT_FST_PERM_SOME {κ α : Type} (l1 : List (κ × α)) (f : List (κ × α) → List (κ × α)) (k : κ) (v : α) : HOL.ALL_DISTINCT (l1.map Prod.fst) ∧ HOL.PERM l1 (f l1) ∧ HOL.ALOOKUP l1 k = some v → HOL.ALOOKUP (f l1) k = some v := by
  rintro ⟨hd,hp,hv⟩
  rw [← ALOOKUP_ALL_DISTINCT_FST_PERM l1 (f l1) ⟨hd,hp⟩]
  exact hv
/- HOL4: !s s'. pop_env s = SOME s' ==> s'.gc_fun = s.gc_fun -/
theorem pop_env_gc_fun {α C F : Type} (s s' : state α C F) : pop_env s = some s' → s'.gc_fun = s.gc_fun := by
  exact pop_env_stack_gc s s'
/- HOL4: !s s'. pop_env s = SOME s' /\ gc_fun_const_ok s.gc_fun ==> gc_fun_const_ok s'.gc_fun -/
theorem pop_env_gc_fun_const_ok {α C F : Type} (s s' : state α C F) : pop_env s = some s' ∧ gc_fun_const_ok s.gc_fun → gc_fun_const_ok s'.gc_fun := by
  rintro ⟨h, hg⟩
  simpa only [pop_env_gc_fun s s' h] using hg
/- HOL4: !p s res s'. evaluate (p,s) = (res,s') /\ gc_fun_const_ok s.gc_fun ==> gc_fun_const_ok s'.gc_fun -/
theorem evaluate_gc_fun_const_ok {α C F : Type} (p : wordLang.prog) (s s' : state α C F) (res : Option (result α)) : evaluate (p,s) = (res,s') ∧ gc_fun_const_ok s.gc_fun → gc_fun_const_ok s'.gc_fun := by
  rintro ⟨he,hg⟩
  simpa only [Aux.M12PartF.evaluate_gc_fun p s s' res he] using hg
/- HOL4: !s s' s'l. LIST_REL (\a b. is_gc_word_const a ==> b = a) (enc_stack s) s'l /\ dec_stack s'l s = SOME s' ==> LIST_REL sf_gc_consts s s' -/
theorem enc_stack_dec_stack_is_gc_word_const {α : Type} (s : List (stack_frame α)) (s' : List (stack_frame α)) (s'l : List (word_loc α)) : HOL.LIST_REL (fun a b => is_gc_word_const a → b = a) (enc_stack s) s'l ∧ dec_stack s'l s = some s' → HOL.LIST_REL sf_gc_consts s s' := by
  rintro ⟨hr, hd⟩
  induction s generalizing s' s'l with
  | nil =>
      cases s'l <;> simp only [dec_stack] at hd
      all_goals cases hd
      trivial
  | cons f fs ih =>
      cases f with
      | StackFrame n l0 sv hi =>
          simp only [dec_stack] at hd
          split at hd
          · cases hd
          · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp hd
            have hp := LIST_REL_append_left (sv.map Prod.snd) (enc_stack fs) s'l
              (fun a b => is_gc_word_const a → b = a) hr
            simp only [List.length_map] at hp
            exact ⟨⟨Aux.M12PartF.rel_zip _ sv _ hp.1, rfl, rfl⟩, ih tail _ hp.2 ht⟩
/- HOL4: !s s'l s' gc_fun memory memory' mdomain store store'. gc_fun_const_ok gc_fun /\ gc_fun (enc_stack s,memory,mdomain,store) = SOME (s'l,memory',store') /\ dec_stack s'l s = SOME s' ==> LIST_REL sf_gc_consts s s' -/
theorem gc_fun_sf_gc_consts {α : Type} (s : List (stack_frame α)) (s'l : List (word_loc α)) (s' : List (stack_frame α)) (gc_fun : gc_fun_type α store_name) (memory memory' : HOL.word α → word_loc α) (mdomain : HOL.set (HOL.word α)) (store store' : HOL.fmap store_name (word_loc α)) : gc_fun_const_ok gc_fun ∧ gc_fun (enc_stack s, memory, mdomain, store) = some (s'l,memory',store') ∧ dec_stack s'l s = some s' → HOL.LIST_REL sf_gc_consts s s' := by
  rintro ⟨hf, hg, hd⟩
  exact enc_stack_dec_stack_is_gc_word_const s s' s'l ⟨hf _ _ hg,hd⟩
/- HOL4: !s s'. gc_fun_const_ok s.gc_fun /\ gc s = SOME s' ==> LIST_REL sf_gc_consts s.stack s'.stack -/
theorem gc_sf_gc_consts {α C F : Type} (s s' : state α C F) : gc_fun_const_ok s.gc_fun ∧ gc s = some s' → HOL.LIST_REL sf_gc_consts s.stack s'.stack := by
  rintro ⟨hf,hg⟩
  unfold gc at hg
  split at hg
  · cases hg
  · rename_i wl m st hgc
    split at hg
    · cases hg
    · rename_i stack hd
      cases hg
      exact gc_fun_sf_gc_consts _ _ _ _ _ _ _ _ _ ⟨hf,hgc,hd⟩
/- HOL4: !s s'. gc s = SOME s' ==> s'.handler = s.handler -/
theorem gc_handler {α C F : Type} (s s' : state α C F) : gc s = some s' → s'.handler = s.handler := by
  intro h
  unfold gc at h
  split at h
  · cases h
  · split at h <;> cases h <;> rfl
/- HOL4: !s s'. LIST_REL sf_gc_consts s.stack s'.stack /\ s'.handler = s.handler /\ s.handler < LENGTH s.stack ==> get_above_handler s' = get_above_handler s -/
theorem sf_gc_consts_get_above_handler {α C F G H : Type} (s : state α C F) (s' : state α G H) : HOL.LIST_REL sf_gc_consts s.stack s'.stack ∧ s'.handler = s.handler ∧ s.handler < s.stack.length → get_above_handler s' = get_above_handler s := by
  rintro ⟨hr, hh, hn⟩
  have h := Aux.M12PartF.rel_el sf_gc_consts s.stack s'.stack
    (s.stack.length - (s.handler + 1)) (by omega) hr
  unfold get_above_handler
  rw [hh, ← Aux.M12PartF.rel_length _ _ _ hr]
  cases he : HOL.EL (s.stack.length - (s.handler + 1)) s.stack
  cases he' : HOL.EL (s.stack.length - (s.handler + 1)) s'.stack
  rename_i n l sv hi n' l' sv' hi'
  simp only [he, he', sf_gc_consts] at h
  rw [h.2.2]
  cases hi' <;> rfl
/- HOL4: !s s' s'' s''' env handler. LIST_REL sf_gc_consts (push_env env handler s).stack s''.stack /\ pop_env s'' = SOME s''' /\ s''.handler = (push_env env handler s).handler ==> LIST_REL sf_gc_consts s.stack s'''.stack /\ s'''.handler = s.handler -/
theorem LIST_REL_call_Result {α β C F G H : Type} (s : state α C F) (s' : β) (s'' s''' : state α G H) (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (handler : Option (Nat × wordLang.prog × Nat × Nat)) : HOL.LIST_REL sf_gc_consts (push_env env handler s).stack s''.stack ∧ pop_env s'' = some s''' ∧ s''.handler = (push_env env handler s).handler → HOL.LIST_REL sf_gc_consts s.stack s'''.stack ∧ s'''.handler = s.handler := by
  rintro ⟨hr, hp, hh⟩
  cases hs : s''.stack with
  | nil => simp [pop_env, hs] at hp
  | cons f fs =>
      cases f with
      | StackFrame m e0 e hi =>
          simp only [push_env, hs, HOL.LIST_REL, sf_gc_consts] at hr
          have he := hr.1.2.2
          cases handler with
          | none =>
              simp only [Option.map_none] at he
              subst hi
              simp only [pop_env, hs, Option.some.injEq] at hp
              subst s'''
              exact ⟨hr.2, hh⟩
          | some h =>
              simp only [Option.map_some] at he
              subst hi
              simp only [pop_env, hs, Option.some.injEq] at hp
              subst s'''
              exact ⟨hr.2, rfl⟩
/- HOL4: !s s' s'' args lsz env x0 x1 x2 x3. s' = call_env args lsz (push_env env (SOME (x0,x1,x2,x3)) (dec_clock s)) /\ s''.handler = get_above_handler s' ==> s''.handler = s.handler -/
theorem get_above_handler_call_env_push_env_dec_clock {α C F G H I : Type} (s s' : state α C F) (s'' : state G H I) (args : List (word_loc α)) (lsz : Option Nat) (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (x0 : Nat) (x1 : wordLang.prog) (x2 x3 : Nat) : s' = call_env args lsz (push_env env (some (x0,x1,x2,x3)) (dec_clock s)) ∧ s''.handler = get_above_handler s' → s''.handler = s.handler := by
  rintro ⟨rfl, h⟩
  simpa [get_above_handler, call_env, push_env, dec_clock, HOL.EL] using h
/- HOL4: !s s' args lsz env x0 x1 x2 x3. s' = call_env args lsz (push_env env (SOME (x0,x1,x2,x3)) (dec_clock s)) ==> s'.handler < LENGTH s'.stack -/
theorem call_env_push_env_dec_clock_handler_length {α C F : Type} (s s' : state α C F) (args : List (word_loc α)) (lsz : Option Nat) (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (x0 : Nat) (x1 : wordLang.prog) (x2 x3 : Nat) : s' = call_env args lsz (push_env env (some (x0,x1,x2,x3)) (dec_clock s)) → s'.handler < s'.stack.length := by
  intro h
  subst s'
  simp [call_env, push_env, dec_clock]
/- HOL4: !l l' l'' n R. n <= LENGTH l /\ LIST_REL sf_gc_consts l l' /\ LIST_REL sf_gc_consts (LASTN n l') l'' ==> LIST_REL sf_gc_consts (LASTN n l) l'' -/
theorem EVERY2_trans_LASTN_sf_gc_consts {α β : Type} (l l' l'' : List (stack_frame α)) (n : Nat) (R : β) : n ≤ l.length ∧ HOL.LIST_REL sf_gc_consts l l' ∧ HOL.LIST_REL sf_gc_consts (HOL.LASTN n l') l'' → HOL.LIST_REL sf_gc_consts (HOL.LASTN n l) l'' := by
  rintro ⟨_, hr, ht⟩
  exact Aux.M12PartF.rel_trans sf_gc_consts
    (fun a b c hab hbc => sf_gc_consts_trans a b c ⟨hab,hbc⟩) _ _ _
    (Aux.M12PartF.rel_lastn _ _ _ n hr) ht
/- HOL4: !R s s' env h. LIST_REL R (push_env env h s).stack s'.stack ==> LIST_REL R s.stack (TL s'.stack) -/
theorem LIST_REL_push_env {α β C F C' F' : Type} (R : stack_frame α → stack_frame β → Prop) (s : state α C F) (s' : state β C' F') (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (h : Option (Nat × wordLang.prog × Nat × Nat)) : HOL.LIST_REL R (push_env env h s).stack s'.stack → HOL.LIST_REL R s.stack (s'.stack.tail) := by
  intro hr
  cases hs : s'.stack <;> simp_all [push_env, HOL.LIST_REL]
/- HOL4: !l h. LASTN (LENGTH l) (h::l) = l -/
theorem LASTN_LENGTH_CONS {α : Type} (l : List α) (h : α) : HOL.LASTN l.length (h :: l) = l := by
  simp [HOL.LASTN]
/- HOL4: !l n h t. n < LENGTH l /\ LASTN (n + 1) l = h::t ==> t = LASTN n l -/
theorem LASTN_TL_res {α : Type} (l : List α) (n : Nat) (h : α) (t : List α) : n < l.length ∧ HOL.LASTN (n + 1) l = h :: t → t = HOL.LASTN n l := by
  rintro ⟨hn, he⟩
  have ht := congrArg List.tail he
  simp only [List.tail_cons] at ht
  rw [HOL.LASTN, List.take_reverse, List.reverse_reverse, List.tail_drop] at ht
  rw [HOL.LASTN, List.take_reverse, List.reverse_reverse]
  have hi : l.length - (n+1) + 1 = l.length - n := by omega
  simpa only [hi] using ht.symm
/- HOL4: !l n. 0 < n /\ n <= LENGTH l ==> HD (LASTN n l) = EL (LENGTH l - n) l -/
theorem HD_LASTN {α : Type} [Nonempty α] (l : List α) (n : Nat) : 0 < n ∧ n ≤ l.length → HOL.HD (HOL.LASTN n l) = HOL.EL (l.length - n) l := by
  rintro ⟨hn, hl⟩
  rw [HOL.LASTN, List.take_reverse, List.reverse_reverse]
  have hk : l.length - n < l.length := by omega
  rw [List.drop_eq_getElem_cons hk, HOL.HD]
  have hg : ∀ (k : Nat) (xs : List α) (h : k < xs.length), HOL.EL k xs = xs[k] := by
    intro k xs h
    induction k generalizing xs with
    | zero =>
        cases xs with
        | nil => cases h
        | cons a as => rfl
    | succ k ih =>
        cases xs with
        | nil => simp at h
        | cons a as => exact ih as (by simpa using h)
  exact (hg _ _ hk).symm
/- HOL4: !s s' s'' s''' env names handler. cut_envs names s.locals = SOME env /\ push_env env handler s = s' /\ LIST_REL sf_gc_consts s'.stack s''.stack /\ pop_env s'' = SOME s''' ==> (!v w. get_var v s = SOME w /\ is_gc_word_const w /\ lookup v (all_names names) <> NONE ==> get_var v s''' = SOME w) -/
theorem push_env_pop_env_locals_thm {α C F : Type} (s s' s'' s''' : state α C F) (env : HOL.num_map (word_loc α) × HOL.num_map (word_loc α)) (names : wordLang.cutsets) (handler : Option (Nat × wordLang.prog × Nat × Nat)) : cut_envs names s.locals = some env ∧ push_env env handler s = s' ∧ HOL.LIST_REL sf_gc_consts s'.stack s''.stack ∧ pop_env s'' = some s''' → ∀ v w, get_var v s = some w ∧ is_gc_word_const w ∧ sptree.lookup v (all_names names) ≠ none → get_var v s''' = some w := by
  rintro ⟨hc,rfl,hr,hp⟩ v w ⟨hw,hgc,hn⟩
  have henv : env = (sptree.inter s.locals names.1, sptree.inter s.locals names.2) := by
    unfold cut_envs cut_names at hc
    repeat' split at hc <;> simp_all
  have he : sptree.lookup v env.2 = some w ∨
      (sptree.lookup v env.2 = none ∧ sptree.lookup v env.1 = some w) := by
    rw [henv]
    simp only [Aux.lookup_inter]
    unfold get_var at hw
    simp only [all_names, Aux.lookup_union] at hn
    cases h2 : sptree.lookup v names.2 <;> cases h1 : sptree.lookup v names.1 <;>
      simp_all
  cases hs : s''.stack with
  | nil => simp [push_env, hs, HOL.LIST_REL] at hr
  | cons frame fs =>
      cases frame with
      | StackFrame m e0 saved hi =>
          simp only [push_env, hs, HOL.LIST_REL, sf_gc_consts] at hr
          have hl : s'''.locals = sptree.union (sptree.fromAList saved)
              (sptree.fromAList (sptree.toAList env.1)) := by
            cases hi <;> simp only [pop_env, hs, Option.some.injEq] at hp <;>
              subst s''' <;> simp only [← hr.1.2.1]
          change sptree.lookup v s'''.locals = some w
          rw [hl, Aux.lookup_union, Aux.lookup_fromAList]
          have hq := Aux.M12PartF.env_to_list_lookup env.2 s.permute v
          rcases he with he | ⟨he2,he1⟩
          · rw [Aux.M12PartF.rel_alookup is_gc_word_const _ _ v w hr.1.1 (hq.trans he) hgc]
          · rw [Aux.M12PartF.rel_alookup_none is_gc_word_const _ _ v hr.1.1 (hq.trans he2),
                Aux.lookup_fromAList, Aux.M12PartF.alookup_toAList, he1]
end word_simpProof

namespace Aux.M12PartF
open HOL wordSem word_simpProof wordLang stackLang

def stack_rel {α C F G H : Type} (s : state α C F) (t : state α G H) : Prop :=
  HOL.LIST_REL sf_gc_consts s.stack t.stack ∧ t.handler = s.handler

def stack_post {α C F G H : Type} (s : state α C F) (r : Option (result α))
    (t : state α G H) : Prop :=
  match r with
  | none | some (.Result _ _) | some (.Break _) | some (.Continue _) => stack_rel s t
  | some (.Exception _ _) => s.handler < s.stack.length →
      HOL.LIST_REL sf_gc_consts (HOL.LASTN s.handler s.stack) t.stack ∧
        t.handler = get_above_handler s
  | _ => True

theorem stack_rel_refl {α C F : Type} (s : state α C F) : stack_rel s s :=
  ⟨rel_refl _ sf_gc_consts_refl _,rfl⟩

theorem stack_rel_trans {α C F : Type} (s u t : state α C F)
    (h : stack_rel s u) (g : stack_rel u t) : stack_rel s t :=
  ⟨rel_trans sf_gc_consts (fun a b c ha hb => sf_gc_consts_trans a b c ⟨ha,hb⟩) _ _ _ h.1 g.1,
    g.2.trans h.2⟩

theorem stack_post_trans {α C F : Type} (s u t : state α C F) (r : Option (result α))
    (h : stack_rel s u) (g : stack_post u r t) : stack_post s r t := by
  cases r with
  | none => exact stack_rel_trans _ _ _ h g
  | some r =>
      cases r with
      | Result _ _ | Break _ | Continue _ => exact stack_rel_trans _ _ _ h g
      | Exception _ _ =>
          intro hn
          have hl := rel_length _ _ _ h.1
          have gu := g (by rw [h.2, ← hl]; exact hn)
          refine ⟨?_,gu.2.trans (sf_gc_consts_get_above_handler s u ⟨h.1,h.2,hn⟩)⟩
          rw [h.2] at gu
          exact rel_trans sf_gc_consts (fun a b c ha hb => sf_gc_consts_trans a b c ⟨ha,hb⟩)
            _ _ _ (rel_lastn _ _ _ _ h.1) gu.1
      | _ => trivial

theorem inst_stack_handler {α C F : Type} (i : asm.inst) (s t : state α C F)
    (h : inst i s = some t) : t.stack = s.stack ∧ t.handler = s.handler := by
  unfold inst at h
  simp only [assign] at h
  all_goals repeat' first
    | split at h
    | (rw [Option.map_eq_some_iff] at h; obtain ⟨_,_,h⟩ := h)
  all_goals try { cases h <;> exact ⟨rfl,rfl⟩ }
  all_goals
    unfold mem_store at h
    split at h <;> cases h
    exact ⟨rfl,rfl⟩

theorem share_stack_post {α C F : Type} (op : asm.memop) (v : Nat) (ad : HOL.word α)
    (s : state α C F) : stack_post s (share_inst (β := α) op v ad s).1
      (share_inst (β := α) op v ad s).2 := by
  cases op <;> unfold share_inst
  all_goals simp only [sh_mem_set_var, sh_mem_store, sh_mem_store_byte, sh_mem_store16,
    sh_mem_store32]
  all_goals repeat' first | split | (dsimp only; split)
  all_goals first
    | trivial
    | exact stack_rel_refl _
    | exact ⟨rel_refl _ sf_gc_consts_refl _,rfl⟩

theorem alloc_stack_post {α C F : Type} (w : HOL.word α) (ns : wordLang.cutsets)
    (s : state α C F) (hg : gc_fun_const_ok s.gc_fun) :
    stack_post s (alloc w ns s).1 (alloc w ns s).2 := by
  unfold alloc
  split
  · trivial
  · rename_i env hc
    split
    · trivial
    · rename_i u hgu
      split
      · trivial
      · rename_i t hp
        have hr := gc_sf_gc_consts _ _ ⟨(show gc_fun_const_ok
          (push_env env none (set_store .AllocSize (.Word w) s)).gc_fun from hg),hgu⟩
        have hh := gc_handler _ _ hgu
        have hrt := LIST_REL_call_Result (set_store .AllocSize (.Word w) s) () u t env none
          ⟨hr,hp,hh⟩
        repeat' first | split | (dsimp only; split)
        all_goals first | trivial | exact hrt

theorem raise_stack_post {α C F : Type} (s : state α C F) (n : Nat) :
    stack_post s (evaluate (.Raise n,s)).1 (evaluate (.Raise n,s)).2 := by
  rw [evaluate]
  split
  · trivial
  · split
    · rename_i t l1 l2 hj
      unfold jump_exc at hj
      split at hj
      · rename_i hn
        split at hj
        · rename_i m e0 e h l1' l2' fs hs
          cases hj
          intro _
          refine ⟨?_,?_⟩
          · rw [← LASTN_TL_res _ _ _ _ ⟨hn,hs⟩]
            exact rel_refl _ sf_gc_consts_refl _
          · have he := congrArg (fun x => HOL.HD x) hs
            dsimp only at he
            rw [HD_LASTN s.stack (s.handler+1) ⟨by omega,by omega⟩, HOL.HD] at he
            simp only [get_above_handler, he]
        · cases hj
      · cases hj
    · trivial

theorem lastn_cons {α : Type} (xs : List α) (a : α) (n : Nat) (hn : n ≤ xs.length) :
    HOL.LASTN n (a::xs) = HOL.LASTN n xs := by
  simp only [HOL.LASTN, List.reverse_cons]
  rw [List.take_append_of_le_length (by simpa only [List.length_reverse] using hn)]

theorem unhandled_stack_post {α C F : Type} (s t : state α C F)
    (args : List (word_loc α)) (sz : Option Nat)
    (env : num_map (word_loc α) × num_map (word_loc α)) (x y : word_loc α)
    (h : stack_post (call_env args sz (push_env env none (dec_clock s)))
      (some (.Exception x y)) t) : stack_post s (some (.Exception x y)) t := by
  intro hn
  have hh := h (by simpa only [call_env, push_env, dec_clock, List.length_cons] using Nat.lt.step hn)
  simp only [call_env, push_env, dec_clock, Option.map_none] at hh
  rw [lastn_cons _ _ _ (by omega)] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  simp only [get_above_handler, call_env, push_env, dec_clock, Option.map_none, List.length_cons]
  rw [show s.stack.length + 1 - (s.handler+1) = (s.stack.length - (s.handler+1))+1 by omega,
    HOL.EL]
  rfl

theorem handled_stack_post {α C F : Type} (s t : state α C F)
    (args : List (word_loc α)) (sz : Option Nat)
    (env : num_map (word_loc α) × num_map (word_loc α))
    (n : Nat) (eh : wordLang.prog) (l1 l2 : Nat) (x y : word_loc α)
    (h : stack_post (call_env args sz (push_env env (some (n,eh,l1,l2)) (dec_clock s)))
      (some (.Exception x y)) t) : stack_rel s t := by
  have hh := h (call_env_push_env_dec_clock_handler_length s _ args sz env n eh l1 l2 rfl)
  simp only [call_env, push_env, dec_clock, LASTN_LENGTH_CONS] at hh
  exact ⟨hh.1, get_above_handler_call_env_push_env_dec_clock s _ t args sz env n eh l1 l2 ⟨rfl,hh.2⟩⟩

end Aux.M12PartF

namespace word_simpProof
open HOL wordLang wordSem stackLang word_simp

/- HOL4: !p s s' res. evaluate (p,s) = (res,s') /\ gc_fun_const_ok s.gc_fun ==> (case res of NONE => LIST_REL sf_gc_consts s.stack s'.stack /\ s'.handler = s.handler | SOME (Result _ _) => LIST_REL sf_gc_consts s.stack s'.stack /\ s'.handler = s.handler | SOME (Exception _ _) => s.handler < LENGTH s.stack ==> LIST_REL sf_gc_consts (LASTN s.handler s.stack) s'.stack /\ s'.handler = get_above_handler s | SOME (Break _) => LIST_REL sf_gc_consts s.stack s'.stack /\ s'.handler = s.handler | SOME (Continue _) => LIST_REL sf_gc_consts s.stack s'.stack /\ s'.handler = s.handler | _ => T) -/
set_option maxHeartbeats 2000000 in
set_option pp.structureInstances false in
theorem evaluate_sf_gc_consts {α C F : Type} (p : wordLang.prog) (s s' : state α C F) (res : Option (result α)) : evaluate (p,s) = (res,s') ∧ gc_fun_const_ok s.gc_fun → (match res with | none => HOL.LIST_REL sf_gc_consts s.stack s'.stack ∧ s'.handler = s.handler | some (.Result _ _) => HOL.LIST_REL sf_gc_consts s.stack s'.stack ∧ s'.handler = s.handler | some (.Exception _ _) => s.handler < s.stack.length → HOL.LIST_REL sf_gc_consts (HOL.LASTN s.handler s.stack) s'.stack ∧ s'.handler = get_above_handler s | some (.Break _) => HOL.LIST_REL sf_gc_consts s.stack s'.stack ∧ s'.handler = s.handler | some (.Continue _) => HOL.LIST_REL sf_gc_consts s.stack s'.stack ∧ s'.handler = s.handler | _ => True) := by
  let rec go (q : wordLang.prog) (u : state α C F) (hg : gc_fun_const_ok u.gc_fun) :
      Aux.M12PartF.stack_post u (evaluate (q,u)).1 (evaluate (q,u)).2 := by
    cases q with
    | Raise n => exact Aux.M12PartF.raise_stack_post u n
    | MustTerminate q =>
        rw [evaluate]
        split
        · trivial
        · have hrec := go q {u with clock := MustTerminate_limit α, termdep := u.termdep-1} hg
          dsimp only
          split
          · trivial
          · generalize evaluate (q,{u with clock := MustTerminate_limit α, termdep := u.termdep-1}) = rt at hrec ⊢
            obtain ⟨r,v⟩ := rt
            cases r with
            | none => exact hrec
            | some r => cases r <;> exact hrec
    | Seq p q =>
        rw [evaluate, fix_clock_evaluate]
        have hp := go p u hg
        have hbounds := evaluate_clock p u _ _ rfl
        have hgg := Aux.M12PartF.evaluate_gc_fun p u _ _ rfl
        generalize he : evaluate (p,u) = rt at hp hbounds hgg ⊢
        obtain ⟨r,v⟩ := rt
        dsimp only at hp hbounds hgg ⊢
        split
        · rename_i hr
          subst r
          exact Aux.M12PartF.stack_post_trans u v _ _ hp (go q v (hgg ▸ hg))
        · exact hp
    | If c v ri p q =>
        rw [evaluate]
        repeat' first | split | trivial | exact go p u hg | exact go q u hg
    | Loop ns body exits =>
        rw [evaluate]
        split
        · trivial
        · rename_i env he
          dsimp only
          rw [fix_clock_evaluate]
          have hb := go body {u with locals := env} hg
          have hbounds := evaluate_clock body {u with locals := env} _ _ rfl
          have hgg := Aux.M12PartF.evaluate_gc_fun body {u with locals := env} _ _ rfl
          generalize hev : evaluate (body,{u with locals := env}) = rt at hb hbounds hgg ⊢
          obtain ⟨r,v⟩ := rt
          dsimp only at hb hbounds hgg ⊢
          split
          · rename_i hc
            have hn : Aux.M12PartF.stack_rel u v := by
              cases r with
              | none => exact hb
              | some r => cases r <;> simp_all [cont_loop] <;> exact hb
            split
            · trivial
            · exact Aux.M12PartF.stack_post_trans u v _ _ hn
                (go (.Loop ns body exits) (dec_clock v) (hgg ▸ hg))
          · split
            · rename_i hr
              subst r
              split
              · trivial
              · rename_i t ht
                unfold cut_state at ht
                obtain ⟨e,_,ht⟩ := Option.map_eq_some_iff.mp ht
                cases ht
                exact hb
            · cases r with
              | none => exact hb
              | some r => cases r <;> exact hb
    | Call ret dest args handler =>
        rw [evaluate]
        split
        · trivial
        · rename_i xs hx
          split
          · trivial
          · split
            · trivial
            · rename_i args1 callee ss hc
              split
              · split
                · split
                  · trivial
                  · have hb := go callee (call_env args1 ss (dec_clock u)) hg
                    dsimp only
                    split
                    · trivial
                    · exact hb
                · trivial
              · rename_i ns names rh l1 l2
                split
                · trivial
                · split
                  · trivial
                  · rename_i envs he
                    split
                    · trivial
                    · have hb := go callee (call_env args1 ss (push_env envs handler (dec_clock u))) hg
                      dsimp only
                      rw [fix_clock_evaluate]
                      generalize hev : evaluate (callee,call_env args1 ss (push_env envs handler (dec_clock u))) = rt at hb ⊢
                      obtain ⟨r,v⟩ := rt
                      have hv := evaluate_clock _ _ _ _ hev
                      have hgg := Aux.M12PartF.evaluate_gc_fun _ _ _ _ hev
                      dsimp only at hb hv hgg
                      cases r with
                      | none => trivial
                      | some r =>
                          cases r with
                          | Result w ys =>
                              dsimp only
                              split
                              · trivial
                              · split
                                · trivial
                                · rename_i t hp
                                  have hpop := Aux.M12PartF.pop_clocks _ _ hp
                                  have hpg := Aux.M12PartF.pop_gc_fun _ _ hp
                                  split
                                  · have hn := LIST_REL_call_Result (dec_clock u) () v t envs handler ⟨hb.1,hp,hb.2⟩
                                    exact Aux.M12PartF.stack_post_trans u t _ _ hn
                                      (go rh (set_vars ns ys t) (by simpa only [set_vars, hpg, hgg, call_env, push_env, dec_clock] using hg))
                                  · trivial
                          | Exception w y =>
                              dsimp only
                              split
                              · exact Aux.M12PartF.unhandled_stack_post u v args1 ss envs w y hb
                              · rename_i n eh el1 el2
                                split
                                · trivial
                                · split
                                  · have hn := Aux.M12PartF.handled_stack_post u v args1 ss envs n eh el1 el2 w y hb
                                    exact Aux.M12PartF.stack_post_trans u v _ _ hn
                                      (go eh (set_var n y v) (by simpa only [set_var, hgg, call_env, push_env, dec_clock] using hg))
                                  · trivial
                          | _ => trivial
    | _ =>
        rw [evaluate]
        repeat' first
          | split
          | (dsimp only; split)
          | trivial
          | exact Aux.M12PartF.stack_rel_refl _
          | exact ⟨Aux.M12PartF.rel_refl _ sf_gc_consts_refl _,rfl⟩
          | exact Aux.M12PartF.alloc_stack_post _ _ _ hg
          | exact Aux.M12PartF.share_stack_post _ _ _ _
        all_goals try
          (have hi := Aux.M12PartF.inst_stack_handler _ _ _ (by assumption)
           exact ⟨by rw [hi.1]; exact Aux.M12PartF.rel_refl _ sf_gc_consts_refl _, hi.2⟩)
        all_goals try
          (simpa only [Aux.M12PartF.stack_post, Aux.M12PartF.stack_rel, flush_state, ↓reduceIte]
            using Aux.M12PartF.stack_rel_refl u)
        all_goals
          rename_i hm
          unfold mem_store at hm
          split at hm <;> cases hm
          exact ⟨Aux.M12PartF.rel_refl _ sf_gc_consts_refl _,rfl⟩
  termination_by (u.termdep,u.clock,sizeOf q)
  decreasing_by
    all_goals simp_wf
    all_goals simp_all +zetaDelta [Prod.lex_def, fix_clock, dec_clock, call_env, push_env,
      set_vars, set_var, sizeOf, wordLang.prog._sizeOf_1]
    all_goals omega
  rintro ⟨he,hg⟩
  have hp := go p s hg
  rw [he] at hp
  cases res with
  | none => exact hp
  | some r => cases r <;> exact hp
/- HOL4: ∀vs rest s. (!v w. lookup v cs = SOME w ==> get_var v s = SOME (Word (i2w w))) ==> evaluate (drop_consts cs vs,s) = (NONE, s) -/
theorem evaluate_drop_consts_1 {α β C F : Type} (vs : List Nat) (rest : β) (s : state α C F) (cs : HOL.num_map Int) : (∀ v w, sptree.lookup v cs = some w → get_var v s = some (.Word (HOL.i2w w))) → evaluate (drop_consts cs vs,s) = (none,s) := by
  intro h
  induction vs with
  | nil => rw [drop_consts, evaluate]
  | cons v vs ih =>
      simp only [drop_consts]
      split
      · exact ih
      · rename_i w hw
        rw [evaluate_SmartSeq, evaluate, ih]
        simp only [fix_clock, Nat.min_self, ↓reduceIte]
        rw [evaluate, word_exp]
        have hs : set_var v (.Word (HOL.i2w w)) s = s := by
          unfold set_var
          rw [Aux.M12PartF.insert_lookup_self _ _ _ (h v w hw)]
        change (none, set_var v (.Word (HOL.i2w w)) s) = (none,s)
        rw [hs]
/- HOL4: (!v w. lookup v cs = SOME w ==> get_var v s = SOME (Word (i2w w))) ==> evaluate (SmartSeq (drop_consts cs vs) p,s) = evaluate (p, s) -/
theorem evaluate_drop_consts {α C F : Type} (vs : List Nat) (p : wordLang.prog) (s : state α C F) (cs : HOL.num_map Int) : (∀ v w, sptree.lookup v cs = some w → get_var v s = some (.Word (HOL.i2w w))) → evaluate (SmartSeq (drop_consts cs vs) p,s) = evaluate (p,s) := by
  intro h
  rw [evaluate_SmartSeq, evaluate, evaluate_drop_consts_1 vs () s cs h]
  simp [fix_clock]
/- HOL4: ∀l m v w. lookup v (FOLDR delete m l) = SOME w ⇒ lookup v m = SOME w ∧ ~MEM v l -/
theorem lookup_FOLDR_delete {α : Type} (l : List Nat) (m : HOL.num_map α) (v : Nat) (w : α) : sptree.lookup v (List.foldr sptree.delete m l) = some w → sptree.lookup v m = some w ∧ ¬ List.Mem v l := by
  induction l with
  | nil => intro h; exact ⟨h, by intro h; cases h⟩
  | cons a as ih =>
      rw [List.foldr_cons, Aux.lookup_delete]
      split
      · simp
      · intro h
        have ht := ih h
        refine ⟨ht.1, ?_⟩
        intro hm
        cases hm with
        | head => contradiction
        | tail _ hm => exact ht.2 hm
/- HOL4: ∀xs l m. ~MEM v xs ⇒ get_var v (set_vars xs l m) = get_var v m -/
theorem get_var_set_vars_ignore {α C F : Type} (xs : List Nat) (l : List (word_loc α)) (m : state α C F) (v : Nat) : ¬ List.Mem v xs → get_var v (set_vars xs l m) = get_var v m := by
  intro hv
  unfold get_var set_vars
  induction xs generalizing l with
  | nil => rfl
  | cons a as ih =>
      cases l with
      | nil => rfl
      | cons b bs =>
          simp only [sptree.alist_insert, Aux.lookup_insert]
          have ha : v ≠ a := by intro h; exact hv (h ▸ List.mem_cons_self)
          simpa only [ha, ↓reduceIte] using ih bs (fun h => hv (List.mem_cons_of_mem a h))
end word_simpProof

namespace Aux.M12PartF
open HOL wordSem word_simpProof wordLang word_simp stackLang

def const_rel {α C F : Type} (cs : num_map Int) (s : state α C F) : Prop :=
  ∀ v w, sptree.lookup v cs = some w → get_var v s = some (.Word (HOL.i2w w))

theorem const_rel_empty {α C F : Type} (s : state α C F) : const_rel HOL.LN s := by
  intro v w h
  simp [sptree.lookup] at h

theorem const_rel_delete {α C F : Type} (cs : num_map Int) (s : state α C F)
    (n : Nat) (h : const_rel cs s) : const_rel (sptree.delete n cs) s := by
  intro v w hv
  rw [Aux.lookup_delete] at hv
  split at hv
  · cases hv
  · exact h v w hv

theorem const_rel_delete_set {α C F : Type} (cs : num_map Int) (s : state α C F)
    (n : Nat) (x : word_loc α) (h : const_rel cs s) :
    const_rel (sptree.delete n cs) (set_var n x s) := by
  intro v w hv
  exact cs_delete_if_set x n v s cs w ⟨h,hv⟩

theorem const_rel_insert_set {α C F : Type} (cs : num_map Int) (s : state α C F)
    (n : Nat) (x : Int) (h : const_rel cs s) :
    const_rel (sptree.insert n x cs) (set_var n (.Word (HOL.i2w x)) s) := by
  intro v w hv
  rw [Aux.lookup_insert] at hv
  rw [get_var_set_var_thm]
  split at hv <;> simp_all
  exact h v w hv

theorem const_rel_cut {α C F : Type} (cs : num_map Int) (s : state α C F)
    (names : cutsets) (env : num_map (word_loc α))
    (hc : cut_env names s.locals = some env) (h : const_rel cs s) :
    const_rel (sptree.inter cs (all_names names)) {s with locals := env} := by
  have he : env = sptree.union (sptree.inter s.locals names.2)
      (sptree.inter s.locals names.1) := by
    unfold cut_env cut_envs cut_names at hc
    repeat' split at hc <;> simp_all
  rw [he]
  intro v w hv
  simp only [Aux.lookup_inter, all_names, Aux.lookup_union] at hv
  change sptree.lookup v (sptree.union _ _) = _
  rw [Aux.lookup_union, Aux.lookup_inter, Aux.lookup_inter]
  cases h1 : sptree.lookup v names.1 <;> cases h2 : sptree.lookup v names.2 <;>
    simp_all only [Option.some.injEq, reduceCtorEq]
  all_goals simp only [show sptree.lookup v s.locals = some (.Word (HOL.i2w w)) from h v w hv]

theorem get_var_move {α C F : Type} (moves : List (Nat × Nat))
    (s : state α C F) (xs : List (word_loc α))
    (hx : get_vars (moves.map Prod.snd) s = some xs) (v : Nat) :
    get_var v (set_vars (moves.map Prod.fst) xs s) =
      match HOL.ALOOKUP moves v with
      | some n => get_var n s
      | none => get_var v s := by
  induction moves generalizing xs with
  | nil => cases hx; rfl
  | cons a ms ih =>
      simp only [List.map_cons, get_vars] at hx
      split at hx
      · rename_i x ys ha ht
        cases hx
        simp only [List.map_cons, set_vars, get_var, sptree.alist_insert, Aux.lookup_insert,
          HOL.ALOOKUP]
        by_cases hv : v = a.1
        · simp only [hv, ↓reduceIte, get_var] at ha ⊢
          exact ha.symm
        · simp only [hv, Ne.symm hv, ↓reduceIte]
          exact ih ys ht
      · cases hx

theorem const_rel_move {α C F : Type} (moves : List (Nat × Nat))
    (s : state α C F) (xs : List (word_loc α)) (cs : num_map Int)
    (hx : get_vars (moves.map Prod.snd) s = some xs)
    (hd : HOL.ALL_DISTINCT (moves.map Prod.fst)) (h : const_rel cs s) :
    const_rel (const_fp_move_cs moves cs cs) (set_vars (moves.map Prod.fst) xs s) := by
  intro v w hv
  rw [lookup_const_fp_move_cs v moves cs hd] at hv
  rw [get_var_move moves s xs hx v]
  split at hv <;> exact h _ _ hv

theorem const_rel_inst {α C F : Type} (i : asm.inst) (s t : state α C F)
    (cs : num_map Int) (hi : inst i s = some t) (h : const_rel cs s) :
    const_rel (const_fp_inst_cs (HOL.dimindex α) i cs) t := by
  unfold inst at hi
  simp only [assign] at hi
  all_goals repeat' first
    | split at hi
    | (rw [Option.map_eq_some_iff] at hi; obtain ⟨_,_,hi⟩ := hi)
  all_goals try { cases hi }
  all_goals try simp only [Option.some.injEq] at hi
  all_goals try subst t
  all_goals simp only [const_fp_inst_cs, const_rel, get_var, set_var, set_fp_var,
    Aux.lookup_delete, Aux.lookup_insert] at *
  all_goals intros v w hv
  all_goals repeat'
    (try simp_all only [Aux.lookup_delete, Aux.lookup_insert, ↓reduceIte, reduceCtorEq]) <;>
      first | exact h _ _ hv | split at hv
  all_goals try
    (unfold mem_store at hi
     split at hi <;> cases hi
     exact h v w hv)

theorem const_rel_filter {α C F : Type} (cs : num_map Int) (s : state α C F)
    (P : Int → Prop) (h : const_rel cs s) : const_rel (sptree.filter_v P cs) s := by
  intro v w hv
  exact h v w (lookup_filter_v_SOME_imp _ _ _ _ hv)

theorem const_rel_restored {α C F : Type} (cs : num_map Int)
    (s u t : state α C F) (names : cutsets)
    (env : num_map (word_loc α) × num_map (word_loc α))
    (handler : Option (Nat × wordLang.prog × Nat × Nat))
    (hs : const_rel cs s) (hc : cut_envs names s.locals = some env)
    (hr : HOL.LIST_REL sf_gc_consts (push_env env handler s).stack u.stack)
    (hp : pop_env u = some t) :
    const_rel (sptree.filter_v is_gc_const (sptree.inter cs (all_names names))) t := by
  intro v w hv
  have hw := lookup_filter_v_SOME _ _ _ _ hv
  have hi := lookup_filter_v_SOME_imp _ _ _ _ hv
  rw [Aux.lookup_inter] at hi
  split at hi
  · rename_i a ha
    exact push_env_pop_env_locals_thm s _ u t env names handler ⟨hc,rfl,hr,hp⟩
      v (.Word (HOL.i2w w)) ⟨hs v w hi, is_gc_const_i2w w hw, by rw [ha]; simp⟩
  · cases hi

theorem const_rel_alloc {α C F : Type} (cs : num_map Int) (s t : state α C F)
    (ns : cutsets) (w : HOL.word α) (hg : gc_fun_const_ok s.gc_fun)
    (hs : const_rel cs s) (he : alloc w ns s = (none,t)) :
    const_rel (sptree.filter_v is_gc_const (sptree.inter cs (all_names ns))) t := by
  unfold alloc at he
  repeat' first | split at he | (cases he; done)
  all_goals simp only [Prod.mk.injEq, true_and] at he
  all_goals subst t
  all_goals
    apply const_rel_restored cs (set_store .AllocSize (.Word w) s) _ _ ns _ none hs
    · assumption
    · apply gc_sf_gc_consts
      exact ⟨(show gc_fun_const_ok (push_env _ none (set_store .AllocSize (.Word w) s)).gc_fun from hg),by assumption⟩
    · assumption

theorem const_rel_share {α C F : Type} (cs : num_map Int) (s t : state α C F)
    (op : asm.memop) (v : Nat) (ad : HOL.word α) (hs : const_rel cs s)
    (he : share_inst (β := α) op v ad s = (none,t)) :
    const_rel (match op with | .Load | .Load8 | .Load16 | .Load32 => sptree.delete v cs | _ => cs) t := by
  cases op <;> unfold share_inst at he
  all_goals simp only [sh_mem_set_var, sh_mem_store, sh_mem_store_byte, sh_mem_store16,
    sh_mem_store32] at he
  all_goals repeat' first | split at he | (cases he; done)
  all_goals simp only [Prod.mk.injEq, true_and] at he
  all_goals subst t
  all_goals first
    | exact hs
    | exact const_rel_delete_set cs _ _ _ hs

theorem const_rel_delete_all_set {α C F : Type} (cs : num_map Int)
    (s : state α C F) (ns : List Nat) (ys : List (word_loc α))
    (h : const_rel cs s) : const_rel (delete_all ns cs) (set_vars ns ys s) := by
  intro v w hv
  have hh := lookup_FOLDR_delete ns cs v w hv
  rw [get_var_set_vars_ignore ns ys s v hh.2]
  exact h v w hh.1

theorem word_cmp_words {α : Type} (c : asm.cmp) (x y : HOL.word α) :
    wordSem.word_cmp c (.Word x) (.Word y) = some (asm.word_cmp c x y) := by
  cases c <;> rfl

end Aux.M12PartF

namespace word_simpProof
open HOL wordLang wordSem stackLang word_simp

/- HOL4: !bits p cs p' cs' s res s'. bits = dimindex (:'a) /\ evaluate (p, s) = (res, s') /\ const_fp_loop bits p cs = (p', cs') /\ gc_fun_const_ok s.gc_fun /\ (!v w. lookup v cs = SOME w ==> get_var v s = SOME (Word (i2w w))) ==> evaluate (p', s) = (res, s') /\ (res = NONE ==> (!v w. lookup v cs' = SOME w ==> get_var v s' = SOME (Word (i2w w)))) -/
set_option maxHeartbeats 4000000 in
set_option pp.structureInstances false in
theorem evaluate_const_fp_loop {α C F : Type} (bits : Nat) (p : wordLang.prog) (cs : HOL.num_map Int) (p' : wordLang.prog) (cs' : HOL.num_map Int) (s s' : state α C F) (res : Option (result α)) : bits = HOL.dimindex α ∧ evaluate (p,s) = (res,s') ∧ const_fp_loop bits p cs = (p',cs') ∧ gc_fun_const_ok s.gc_fun ∧ (∀ v w, sptree.lookup v cs = some w → get_var v s = some (.Word (HOL.i2w w))) → evaluate (p',s) = (res,s') ∧ (res = none → ∀ v w, sptree.lookup v cs' = some w → get_var v s' = some (.Word (HOL.i2w w))) := by
  let rec go (p : wordLang.prog) (cs : HOL.num_map Int) (p' : wordLang.prog)
      (cs' : HOL.num_map Int) (s t : state α C F) (r : Option (result α))
      (hg : gc_fun_const_ok s.gc_fun) (hs : Aux.M12PartF.const_rel cs s)
      (ht : const_fp_loop (HOL.dimindex α) p cs = (p',cs'))
      (he : evaluate (p,s) = (r,t)) :
      evaluate (p',s) = (r,t) ∧ (r = none → Aux.M12PartF.const_rel cs' t) := by
    cases p with
    | MustTerminate q =>
        generalize hq : const_fp_loop (HOL.dimindex α) q cs = qc at ht
        obtain ⟨q',ds⟩ := qc
        simp only [const_fp_loop, hq] at ht
        cases ht
        rw [evaluate] at he ⊢
        split at he
        · rename_i hz
          simp only [hz, ↓reduceIte]
          exact ⟨he,by intro hr; subst r; cases he⟩
        · rename_i hz
          simp only [hz, ↓reduceIte]
          generalize hev : evaluate (q,{s with clock := MustTerminate_limit α, termdep := s.termdep-1}) = qr at he
          obtain ⟨rq,u⟩ := qr
          have hi := go q cs q' _ {s with clock := MustTerminate_limit α, termdep := s.termdep-1}
            u rq hg hs hq hev
          rw [hi.1]
          dsimp only at he ⊢
          split at he
          · rename_i hr
            simp only [hr, ↓reduceIte]
            exact ⟨he,by intro hr; subst r; cases he⟩
          · rename_i hr
            simp only [hr, ↓reduceIte]
            cases he
            exact ⟨rfl,fun hh => hi.2 hh⟩
    | Seq a b =>
        generalize ha : const_fp_loop (HOL.dimindex α) a cs = ac at ht
        obtain ⟨a',ds⟩ := ac
        generalize hb : const_fp_loop (HOL.dimindex α) b ds = bc at ht
        obtain ⟨b',es⟩ := bc
        simp only [const_fp_loop, ha, hb] at ht
        cases ht
        rw [evaluate, fix_clock_evaluate] at he
        generalize hea : evaluate (a,s) = ar at he
        obtain ⟨ra,u⟩ := ar
        have ia := go a cs a' ds s u ra hg hs ha hea
        rw [evaluate, fix_clock_evaluate, ia.1]
        dsimp only at he ⊢
        split at he
        · rename_i hr
          subst ra
          simp only [ite_true]
          exact go b ds b' _ u t r (evaluate_gc_fun_const_ok a s u none ⟨hea,hg⟩)
            (ia.2 rfl) hb he
        · rename_i hr
          simp only [hr, ↓reduceIte]
          exact ⟨he,by intro h; subst r; cases he; contradiction⟩
    | Loop ns body exits =>
        simp only [const_fp_loop, Prod.mk.injEq] at ht
        obtain ⟨rfl,rfl⟩ := ht
        refine ⟨?_,fun _ => Aux.M12PartF.const_rel_empty t⟩
        refine (evaluate_Loop_body_cong_gc s ns exits body _ gc_fun_const_ok ?_ hg).trans he
        intro u hu
        exact (go body HOL.LN _ _ u _ _ hu (Aux.M12PartF.const_rel_empty u) rfl rfl).1
    | Assign v e =>
        have hw := const_fp_exp_word_exp e cs s hs
        have hev : evaluate (.Assign v (const_fp_exp (HOL.dimindex α) e cs),s) = (r,t) := by
          rw [evaluate, hw]
          simpa only [evaluate] using he
        rw [const_fp_loop] at ht
        split at ht
        · rename_i c hc
          cases ht
          refine ⟨hev,?_⟩
          intro hr
          subst r
          rw [evaluate, hc, word_exp] at hev
          have ht' := congrArg Prod.snd hev
          dsimp only at ht'
          subst t
          exact Aux.M12PartF.const_rel_insert_set cs s v c hs
        · cases ht
          refine ⟨hev,?_⟩
          intro hr
          subst r
          rw [evaluate] at hev
          split at hev
          · have ht' := congrArg Prod.snd hev
            dsimp only at ht'
            subst t
            exact Aux.M12PartF.const_rel_delete_set cs s v _ hs
          · cases hev
    | Store e v =>
        rw [const_fp_loop] at ht
        cases ht
        refine ⟨?_,?_⟩
        · rw [evaluate, const_fp_exp_word_exp e cs s hs]
          simpa only [evaluate] using he
        · intro hr
          subst r
          rw [evaluate] at he
          repeat' first | split at he | (cases he; done)
          all_goals
            have ht' := congrArg Prod.snd he
            dsimp only at ht'
            subst t
            intro n w hn
            rw [get_var_mem_store_thm _ _ _ _ _ (by assumption)]
            exact hs n w hn
    | ShareInst op v e =>
        cases op <;> simp only [const_fp_loop] at ht <;> cases ht
        all_goals refine ⟨?_,?_⟩
        all_goals try
          (rw [evaluate, const_fp_exp_word_exp e cs s hs]
           simpa only [evaluate] using he)
        all_goals
          intro hr
          subst r
          rw [evaluate] at he
          split at he
          · exact Aux.M12PartF.const_rel_share cs s t _ v _ hs he
          · cases he
    | Move pri moves =>
        rw [const_fp_loop] at ht
        cases ht
        refine ⟨he,?_⟩
        intro hr
        subst r
        rw [evaluate] at he
        split at he
        · rename_i hd
          split at he
          · rename_i xs hx
            have ht' := congrArg Prod.snd he
            dsimp only at ht'
            subst t
            exact Aux.M12PartF.const_rel_move moves s xs cs hx hd hs
          · cases he
        · cases he
    | Inst i =>
        rw [const_fp_loop] at ht
        cases ht
        refine ⟨he,?_⟩
        intro hr
        subst r
        rw [evaluate] at he
        split at he
        · have ht' := congrArg Prod.snd he
          dsimp only at ht'
          subst t
          exact Aux.M12PartF.const_rel_inst i s _ cs (by assumption) hs
        · cases he
    | Alloc n names =>
        rw [const_fp_loop] at ht
        cases ht
        refine ⟨(evaluate_drop_consts [n] _ s cs hs).trans he,?_⟩
        intro hr
        subst r
        rw [evaluate] at he
        split at he
        · exact Aux.M12PartF.const_rel_alloc cs s t names _ hg hs he
        · cases he
    | Call ret dest args handler =>
        cases ret with
        | none =>
          simp only [const_fp_loop] at ht
          cases ht
          refine ⟨(evaluate_drop_consts args _ s cs hs).trans he,?_⟩
          intro hr
          subst r
          rw [evaluate] at he
          repeat' first | split at he | (cases he; done)
          all_goals simp_all [bad_fun_return]
        | some ret =>
          rcases hret : ret with ⟨ns,names,rh,l1,l2⟩
          have hsize : sizeOf rh < sizeOf (wordLang.prog.Call (some ret) dest args none) := by
            rw [hret]
            simp [sizeOf, wordLang.prog._sizeOf_1]
            omega
          simp only [hret] at ht he
          simp only [const_fp_loop] at ht
          split at ht
          · rename_i hhandler
            subst handler
            generalize htr : const_fp_loop (HOL.dimindex α) rh
              (delete_all ns (sptree.filter_v is_gc_const (sptree.inter cs (all_names names)))) = tr at ht
            obtain ⟨rh',ds⟩ := tr
            cases ht
            rw [evaluate_drop_consts args _ s cs hs]
            rw [evaluate] at he ⊢
            simp only [add_ret_loc] at he ⊢
            cases hx : get_vars args s with
            | none =>
              simp only [hx] at he ⊢
              exact ⟨he,by intro hr; subst r; cases he⟩
            | some xs =>
              simp only [hx] at he ⊢
              by_cases hbad : bad_dest_args dest args
              · simp only [hbad,↓reduceIte] at he ⊢
                exact ⟨he,by intro hr; subst r; cases he⟩
              · simp only [hbad,↓reduceIte] at he ⊢
                cases hc : find_code dest (.Loc l1 l2 :: xs) s.code s.stack_size with
                | none =>
                  try simp only [hc] at he ⊢
                  exact ⟨he,by intro hr; subst r; cases he⟩
                | some ci =>
                  obtain ⟨args1,callee,ss⟩ := ci
                  try simp only [hc] at he ⊢
                  by_cases hnames : sptree.domain names.1 = HOL.EMPTY ∨ ¬ HOL.ALL_DISTINCT ns
                  · simp only [hnames,↓reduceIte] at he ⊢
                    exact ⟨he,by intro hr; subst r; cases he⟩
                  · simp only [hnames,↓reduceIte] at he ⊢
                    cases henv : cut_envs names s.locals with
                    | none =>
                      simp only [henv] at he ⊢
                      exact ⟨he,by intro hr; subst r; cases he⟩
                    | some envs =>
                      simp only [henv] at he ⊢
                      by_cases hclock : s.clock = 0
                      · simp only [hclock,↓reduceIte] at he ⊢
                        exact ⟨he,by intro hr; subst r; cases he⟩
                      · simp only [hclock,↓reduceIte] at he ⊢
                        rw [fix_clock_evaluate] at he ⊢
                        generalize hev : evaluate (callee,call_env args1 ss (push_env envs none (dec_clock s))) = cr at he ⊢
                        obtain ⟨rc,u⟩ := cr
                        have hg' := evaluate_gc_fun_const_ok callee _ u rc ⟨hev,hg⟩
                        cases rc with
                        | none => exact ⟨he,by intro hr; subst r; cases he⟩
                        | some rc =>
                          cases rc with
                          | Result loc ys =>
                              dsimp only at he ⊢
                              by_cases hloc : loc ≠ .Loc l1 l2 ∨ ys.length ≠ ns.length
                              · simp only [hloc,↓reduceIte] at he ⊢
                                exact ⟨he,by intro hr; subst r; cases he⟩
                              · simp only [hloc,↓reduceIte] at he ⊢
                                split at he
                                · rename_i hp
                                  try simp only [hp]
                                  exact ⟨he,by intro hr; subst r; cases he⟩
                                · rename_i v hp
                                  try simp only [hp]
                                  by_cases hdom : sptree.domain v.locals = HOL.UNION (sptree.domain envs.1) (sptree.domain envs.2)
                                  · simp only [hdom,↓reduceIte] at he ⊢
                                    have hstack := evaluate_sf_gc_consts callee _ u
                                      (some (.Result loc ys)) ⟨hev,hg⟩
                                    have hrestore := Aux.M12PartF.const_rel_restored cs (dec_clock s)
                                      u v names envs none hs henv hstack.1 hp
                                    have hs' := Aux.M12PartF.const_rel_delete_all_set _ _ ns ys hrestore
                                    have hp' := Aux.M12PartF.pop_gc_fun u v hp
                                    exact go rh _ rh' _ (set_vars ns ys v) t r
                                      (by simpa only [set_vars,hp'] using hg') hs' htr he
                                  · simp only [hdom,↓reduceIte] at he ⊢
                                    exact ⟨he,by intro hr; subst r; cases he⟩
                          | _ => exact ⟨he,by intro hr; subst r; cases he⟩
          · cases ht
            exact ⟨(evaluate_drop_consts args _ s cs hs).trans he,fun _ => Aux.M12PartF.const_rel_empty t⟩
    | If c lhs rhs a b =>
        have ia := go a cs _ _ s _ _ hg hs rfl rfl
        have ib := go b cs _ _ s _ _ hg hs rfl rfl
        rw [const_fp_loop] at ht
        split at ht
        · rename_i x y hx hy
          have hl := hs lhs x hx
          have hr := get_var_imm_cs_imp_get_var_imm rhs y s cs ⟨hs,hy⟩
          rw [evaluate, hl, hr] at he
          simp only [Aux.M12PartF.word_cmp_words] at he
          have hc := int_cmp_correct (α := α) c x y
          split at ht
          · rename_i hh
            simp only [hc.mp hh, ↓reduceIte] at he
            exact go a cs p' cs' s t r hg hs ht he
          · rename_i hh
            simp only [show ¬ asm.word_cmp c (HOL.i2w x : HOL.word α) (HOL.i2w y) from fun h => hh (hc.mpr h), ↓reduceIte] at he
            exact go b cs p' cs' s t r hg hs ht he
        · generalize hta : const_fp_loop (HOL.dimindex α) a cs = ac at ht ia
          obtain ⟨a',ds⟩ := ac
          generalize htb : const_fp_loop (HOL.dimindex α) b cs = bc at ht ib
          obtain ⟨b',es⟩ := bc
          generalize hargs : const_fp_if_args c lhs rhs cs = lr at ht
          obtain ⟨lhs',rhs'⟩ := lr
          cases ht
          rw [evaluate_const_fp_if_args c lhs lhs' rhs rhs' cs s ⟨hs,hargs⟩]
          rw [evaluate] at he ⊢
          split at he
          · rename_i x y hx hy
            try simp only [hx,hy]
            split at he
            · rename_i z hz
              try simp only [hz]
              split at he
              · rename_i htrue
                simp only [htrue, ↓reduceIte]
                exact ⟨ia.1.trans he,fun hr v w hv => by
                  have hh := lookup_inter_eq_some ds es v w hv
                  have hi := go a cs a' ds s t r hg hs hta he
                  exact hi.2 hr v w hh.1⟩
              · rename_i hfalse
                simp only [hfalse, ↓reduceIte]
                exact ⟨ib.1.trans he,fun hr v w hv => by
                  have hh := lookup_inter_eq_some ds es v w hv
                  have hi := go b cs b' es s t r hg hs htb he
                  exact hi.2 hr v w hh.2⟩
            · rename_i hz
              try simp only [hz]
              exact ⟨he,by intro hr; subst r; cases he⟩
          · rename_i hx
            try simp only [hx]
            exact ⟨he,by intro hr; subst r; cases he⟩
    | FFI idx a b c d names =>
        rw [const_fp_loop] at ht
        cases ht
        refine ⟨(evaluate_drop_consts [a,b,c,d] _ s cs hs).trans he,?_⟩
        intro hr
        subst r
        rw [evaluate] at he
        repeat' first | split at he | (dsimp only at he; split at he) | (cases he; done)
        all_goals
          have ht' := congrArg Prod.snd he
          dsimp only at ht'
          subst t
          exact Aux.M12PartF.const_rel_cut cs s names _ (by assumption) hs
    | Install a b c d e names =>
        rw [const_fp_loop] at ht
        cases ht
        refine ⟨(evaluate_drop_consts [a,b,c,d,e] _ s cs hs).trans he,?_⟩
        intro hr
        subst r
        rw [evaluate] at he
        repeat' first | split at he | (dsimp only at he; split at he) | (cases he; done)
        all_goals
          have ht' := congrArg Prod.snd he
          dsimp only at ht'
          subst t
          exact Aux.M12PartF.const_rel_delete_set _ _ a _
            (Aux.M12PartF.const_rel_filter _ _ _ (Aux.M12PartF.const_rel_cut cs s names _ (by assumption) hs))
    | StoreConsts a b c d ws =>
        rw [const_fp_loop] at ht
        cases ht
        refine ⟨he,?_⟩
        intro hr
        subst r
        rw [evaluate] at he
        repeat' first | split at he | (cases he; done)
        all_goals
          have ht' := congrArg Prod.snd he
          dsimp only at ht'
          subst t
          intro v w hv
          simp only [Aux.lookup_delete] at hv
          repeat' split at hv <;> try cases hv
          all_goals simpa [get_var, set_var, unset_var, Aux.lookup_insert, Aux.lookup_delete, *] using hs v w hv
    | _ =>
        simp only [const_fp_loop] at ht
        cases ht
        refine ⟨he,?_⟩
        intro hr
        subst r
        rw [evaluate] at he
        repeat' first | split at he | (cases he; done)
        all_goals
          have ht' := congrArg Prod.snd he
          dsimp only at ht'
          subst t
          first | exact hs | exact Aux.M12PartF.const_rel_delete_set _ _ _ _ hs
  termination_by sizeOf p
  decreasing_by
    all_goals subst_vars
    all_goals first | assumption | (simp [sizeOf, wordLang.prog._sizeOf_1] <;> omega)
  rintro ⟨rfl,he,ht,hg,hs⟩
  exact go p cs p' cs' s s' res hg hs ht he
/- HOL4: !p s. gc_fun_const_ok s.gc_fun ==> evaluate (const_fp (dimindex (:'a)) p, s) = evaluate (p, s) -/
theorem evaluate_const_fp {α C F : Type} (p : wordLang.prog) (s : state α C F) : gc_fun_const_ok s.gc_fun → evaluate (const_fp (HOL.dimindex α) p,s) = evaluate (p,s) := by
  intro hg
  generalize hp : const_fp_loop (HOL.dimindex α) p HOL.LN = rt
  obtain ⟨p',cs'⟩ := rt
  generalize he : evaluate (p,s) = ev
  obtain ⟨res,s'⟩ := ev
  have h := evaluate_const_fp_loop (HOL.dimindex α) p HOL.LN p' cs' s s' res
    ⟨rfl,he,hp,hg,by intro v w h; simp [sptree.lookup] at h⟩
  simpa [const_fp, hp] using h.1
/- HOL4: !bits N p1 interm dummy p2 s. bits = dimindex (:'a) ==> try_if_hoist2 bits N p1 interm dummy p2 = SOME p3 ==> gc_fun_const_ok s.gc_fun ==> evaluate (p3, s) = evaluate (Seq (Seq p1 interm) p2, s) -/
theorem evaluate_try_if_hoist2 {α C F : Type} (bits N : Nat) (p1 interm dummy p2 p3 : wordLang.prog) (s : state α C F) : bits = HOL.dimindex α → try_if_hoist2 bits N p1 interm dummy p2 = some p3 → gc_fun_const_ok s.gc_fun → evaluate (p3,s) = evaluate (.Seq (.Seq p1 interm) p2,s) := by
  intro hbits
  subst bits
  have hd (c : asm.cmp) (l : Nat) (r : asm.reg_imm) (b1 b2 i j : wordLang.prog)
      (t : state α C F) :
      evaluate (.If c l r (.Seq (.Seq b1 i) j) (.Seq (.Seq b2 i) j),t) =
        evaluate (.Seq (.Seq (.If c l r b1 b2) i) j,t) := by
    rw [Aux.M12PartF.seq_assoc, Aux.M12PartF.if_seq]
    exact Aux.M12PartF.if_cong _ _ _ _ _ _ _ t
      (fun v => Aux.M12PartF.seq_assoc b1 i j v)
      (fun v => Aux.M12PartF.seq_assoc b2 i j v)
  induction N using Nat.strongRecOn generalizing p1 interm p3 s with
  | ind N ih =>
      intro he hg
      by_cases hz : N = 0
      · cases p1 <;> simp [try_if_hoist2, hz] at he
      cases p1 with
      | If c l r b1 b2 =>
          rw [try_if_hoist2, if_neg hz] at he
          dsimp only at he
          split at he
          · cases he
          · try dsimp only at he
            split at he
            · cases he
            · cases he
              exact (evaluate_const_fp _ s hg).trans (hd c l r b1 b2 interm p2 s)
      | Seq a b =>
          rw [try_if_hoist2, if_neg hz] at he
          split at he
          · rename_i c l r b1 b2 hb
            have hb' := dest_If_thm b |>.mp hb
            subst b
            dsimp only at he
            split at he
            · cases he
            · try dsimp only at he
              split at he
              · cases he
              · cases he
                calc
                  _ = evaluate (.Seq a (.Seq (.Seq (.If c l r b1 b2) interm) p2),s) := by
                    apply Aux.M12PartF.seq_cong_gc _ _ _ _ s gc_fun_const_ok rfl _ hg
                    intro t ht
                    exact (evaluate_const_fp _ t ht).trans (hd c l r b1 b2 interm p2 t)
                  _ = _ := by
                    simp only [Aux.M12PartF.seq_assoc]
                    apply Aux.M12PartF.seq_cong _ _ _ _ s rfl
                    intro t
                    exact Aux.M12PartF.seq_assoc _ _ _ t
          · split at he
            · exact ((ih (N-1) (by omega) _ _ _ s he hg).trans (by
                simp only [Aux.M12PartF.seq_assoc]
                apply Aux.M12PartF.seq_cong _ _ _ _ s rfl
                intro t
                exact Aux.M12PartF.seq_assoc _ _ _ t))
            · cases he
      | _ => simp [try_if_hoist2, hz] at he
/- HOL4: try_if_hoist1 (dimindex (:'a)) p1 p2 = SOME p3 ==> gc_fun_const_ok s.gc_fun ==> evaluate (p3, s) = evaluate (Seq p1 p2, s) -/
theorem evaluate_try_if_hoist1 {α C F : Type} (p1 p2 p3 : wordLang.prog) (s : state α C F) : try_if_hoist1 (HOL.dimindex α) p1 p2 = some p3 → gc_fun_const_ok s.gc_fun → evaluate (p3,s) = evaluate (.Seq p1 p2,s) := by
  intro h hg
  unfold try_if_hoist1 at h
  split at h
  · cases h
  · have he := evaluate_try_if_hoist2 _ _ _ _ _ _ _ s rfl h hg
    exact he.trans (Aux.M12PartF.seq_cong _ _ _ _ s (evaluate_Seq_Skip p1 s) (by intro t; rfl))
/- HOL4: !bits p s. bits = dimindex (:'a) /\ gc_fun_const_ok s.gc_fun ==> evaluate (simp_duplicate_if bits p, s) = evaluate (p, s) -/
theorem evaluate_simp_duplicate_if {α C F : Type} (bits : Nat) (p : wordLang.prog) (s : state α C F) : bits = HOL.dimindex α ∧ gc_fun_const_ok s.gc_fun → evaluate (simp_duplicate_if bits p,s) = evaluate (p,s) := by
  rintro ⟨rfl,hg⟩
  have h : ∀ fuel p (s : state α C F), gc_fun_const_ok s.gc_fun →
      evaluate (simp_duplicate_if_fuel fuel (HOL.dimindex α) p,s) = evaluate (p,s) := by
    intro fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
        intro p s hg
        cases p with
        | MustTerminate q =>
            rw [simp_duplicate_if_fuel, evaluate, evaluate]
            split
            · rfl
            · dsimp only
              rw [ih q {s with clock := MustTerminate_limit α, termdep := s.termdep - 1} hg]
        | If c r ri p q =>
            rw [simp_duplicate_if_fuel, evaluate, evaluate]
            repeat' first | split | rfl | exact ih p s hg | exact ih q s hg
        | Seq p q =>
            rw [simp_duplicate_if_fuel]
            have he : evaluate (.Seq (simp_duplicate_if_fuel fuel (HOL.dimindex α) p)
                (simp_duplicate_if_fuel fuel (HOL.dimindex α) q),s) = evaluate (.Seq p q,s) :=
              Aux.M12PartF.seq_cong_gc _ _ _ _ s gc_fun_const_ok (ih p s hg) (ih q) hg
            split
            · exact he
            · rename_i r hr
              rw [evaluate_Seq_assoc]
              exact (evaluate_try_if_hoist1 _ _ r s hr hg).trans he
        | Loop ns body es =>
            rw [simp_duplicate_if_fuel]
            exact evaluate_Loop_body_cong_gc s ns es body _ gc_fun_const_ok (ih body) hg
        | Call ret dest args handler =>
            rw [simp_duplicate_if_fuel]
            exact Aux.M12PartF.call_map_cong_gc _ gc_fun_const_ok ih ret dest args handler s hg
        | _ => rfl
  exact h _ p s hg
/- HOL4: !c2 c2' res s s'. push_out_if_aux c2 = (c2',T) ==> evaluate (c2,s) = (res,s') ==> res <> NONE -/
theorem push_out_if_aux_T {α C F : Type} (c2 c2' : wordLang.prog) (res : Option (result α)) (s s' : state α C F) : push_out_if_aux c2 = (c2',True) → evaluate (c2,s) = (res,s') → res ≠ none := by
  have main : ∀ p (t : state α C F), (push_out_if_aux p).2 → (evaluate (p,t)).1 ≠ none := by
    intro p
    induction p using push_out_if_aux.induct with
    | case1 q c b he ih =>
        intro t ht
        have hb : b := by simpa only [push_out_if_aux, he] using ht
        rw [evaluate]
        split
        · simp
        · dsimp only
          split
          · simp
          · exact ih _ (by simpa only [he] using hb)
    | case2 n ns =>
        intro t _
        rw [evaluate]
        split <;> simp
    | case3 n =>
        intro t _
        rw [evaluate]
        repeat' first | split | (simp; done)
    | case4 dest args handler =>
        intro t _
        rw [evaluate]
        repeat' first | contradiction | split | (dsimp only; split) | (simp; done)
        all_goals rename_i hb
        all_goals intro hn
        all_goals simp only [Prod.fst] at hn
        all_goals rw [hn] at hb
        all_goals exact hb True.intro
    | case5 c r ri p q p' b hp q' b' hq hh ihp ihq =>
        intro t _
        rw [evaluate]
        repeat' first
          | split
          | (simp; done)
          | exact ihp _ (by simpa only [hp] using hh.1)
          | exact ihq _ (by simpa only [hq] using hh.2)
    | case6 c r ri p q p' b hp q' b' hq hh hh' ihp ihq =>
        intro t ht
        simpa only [push_out_if_aux, hp, hq, if_neg hh, if_pos hh'] using ht
    | case7 c r ri p q p' b hp q' b' hq hh hh' hh'' ihp ihq =>
        intro t ht
        simpa only [push_out_if_aux, hp, hq, if_neg hh, if_neg hh', if_pos hh''] using ht
    | case8 c r ri p q p' b hp q' b' hq hh hh' hh'' ihp ihq =>
        intro t ht
        simpa only [push_out_if_aux, hp, hq, if_neg hh, if_neg hh', if_neg hh''] using ht
    | case9 p q p' b hp hb ih =>
        intro t _
        rw [evaluate, fix_clock_evaluate]
        have hn := ih t (by simpa only [hp] using hb)
        split
        · contradiction
        · exact hn
    | case10 p q p' b hp hb q' b' hq ihp ihq =>
        intro t ht
        have hh : b' := by simpa only [push_out_if_aux, hp, if_neg hb, hq] using ht
        rw [evaluate, fix_clock_evaluate]
        split
        · exact ihq _ (by simpa only [hq] using hh)
        · assumption
    | case11 names body exits ih =>
        intro t ht
        exact False.elim ht
    | case12 p h0 h1 h2 h3 h4 h5 h6 =>
        intro t ht
        cases p <;> try { exact False.elim (by first
          | exact h0 _ rfl
          | exact h1 _ _ rfl
          | exact h2 _ rfl
          | exact h3 _ _ _ rfl
          | exact h4 _ _ _ _ _ rfl
          | exact h5 _ _ rfl
          | exact h6 _ _ _ rfl) }
        all_goals simp_all only [push_out_if_aux]
  intro h he
  have hn := main c2 s (by simpa only [h] using True.intro)
  simpa only [he] using hn
/- HOL4: !p s. evaluate (push_out_if p,s) = evaluate (p,s) -/
theorem evaluate_simp_push_out_if {α C F : Type} (p : wordLang.prog) (s : state α C F) : evaluate (push_out_if p,s) = evaluate (p,s) := by
  have main : ∀ p (t : state α C F), evaluate ((push_out_if_aux p).1,t) = evaluate (p,t) := by
    intro p
    induction p using push_out_if_aux.induct with
    | case1 q c b he ih =>
        intro t
        simp only [push_out_if_aux, he]
        apply Aux.M12PartF.must_cong
        intro u
        simpa only [he] using ih u
    | case2 n ns => intro t; rfl
    | case3 n => intro t; rfl
    | case4 dest args handler => intro t; rfl
    | case5 c r ri p q p' b hp q' b' hq hh ihp ihq =>
        intro t
        simp only [push_out_if_aux, hp, hq, if_pos hh]
        exact Aux.M12PartF.if_cong _ _ _ _ _ _ _ _
          (by intro u; simpa only [hp] using ihp u)
          (by intro u; simpa only [hq] using ihq u)
    | case6 c r ri p q p' b hp q' b' hq hh hh' ihp ihq =>
        intro t
        simp only [push_out_if_aux, hp, hq, if_neg hh, if_pos hh']
        rw [Aux.M12PartF.if_seq]
        apply Aux.M12PartF.if_cong
        · intro u
          rw [evaluate_Skip_Seq]
          simpa only [hp] using ihp u
        · intro u
          rw [Aux.M12PartF.seq_cong q' q p' p' u (by simpa only [hq] using ihq u) (by intro v; rfl)]
          apply Aux.M12PartF.seq_nonreturn
          generalize he : evaluate (q,u) = rt
          obtain ⟨res,v⟩ := rt
          exact push_out_if_aux_T q q' res u v (by simpa [hq] using hh'.2) he
    | case7 c r ri p q p' b hp q' b' hq hh hh' hh'' ihp ihq =>
        intro t
        simp only [push_out_if_aux, hp, hq, if_neg hh, if_neg hh', if_pos hh'']
        rw [Aux.M12PartF.if_seq]
        apply Aux.M12PartF.if_cong
        · intro u
          rw [Aux.M12PartF.seq_cong p' p q' q' u (by simpa only [hp] using ihp u) (by intro v; rfl)]
          apply Aux.M12PartF.seq_nonreturn
          generalize he : evaluate (p,u) = rt
          obtain ⟨res,v⟩ := rt
          exact push_out_if_aux_T p p' res u v (by simpa [hp] using hh''.1) he
        · intro u
          rw [evaluate_Skip_Seq]
          simpa only [hq] using ihq u
    | case8 c r ri p q p' b hp q' b' hq hh hh' hh'' ihp ihq =>
        intro t
        simp only [push_out_if_aux, hp, hq, if_neg hh, if_neg hh', if_neg hh'']
        exact Aux.M12PartF.if_cong _ _ _ _ _ _ _ _
          (by intro u; simpa only [hp] using ihp u)
          (by intro u; simpa only [hq] using ihq u)
    | case9 p q p' b hp hb ih =>
        intro t
        simp only [push_out_if_aux, hp, if_pos hb]
        exact Aux.M12PartF.seq_cong _ _ _ _ t
          (by simpa only [hp] using ih t) (by intro u; rfl)
    | case10 p q p' b hp hb q' b' hq ihp ihq =>
        intro t
        simp only [push_out_if_aux, hp, if_neg hb, hq]
        exact Aux.M12PartF.seq_cong _ _ _ _ t
          (by simpa only [hp] using ihp t) (by intro u; simpa only [hq] using ihq u)
    | case11 names body exits ih =>
        intro t
        apply evaluate_Loop_body_cong
        exact ih
    | case12 p h0 h1 h2 h3 h4 h5 h6 =>
        intro t
        cases p <;> try { exact False.elim (by first
          | exact h0 _ rfl
          | exact h1 _ _ rfl
          | exact h2 _ rfl
          | exact h3 _ _ _ rfl
          | exact h4 _ _ _ _ _ rfl
          | exact h5 _ _ rfl
          | exact h6 _ _ _ rfl) }
        all_goals first | rfl | rename_i ret dest args h; cases ret <;> rfl
  exact main p s
/- HOL4: !prog s s2 res. evaluate (prog,s) = (res,s2) /\ res <> SOME Error /\ gc_fun_const_ok s.gc_fun ==> evaluate (compile_exp (dimindex (:'a)) prog,s) = (res,s2) -/
theorem compile_exp_thm {α C F : Type} (prog : wordLang.prog) (s s2 : state α C F) (res : Option (result α)) : evaluate (prog,s) = (res,s2) ∧ res ≠ some .Error ∧ gc_fun_const_ok s.gc_fun → evaluate (compile_exp (HOL.dimindex α) prog,s) = (res,s2) := by
  rintro ⟨he, hn, hg⟩
  unfold compile_exp
  rw [evaluate_simp_push_out_if, evaluate_simp_duplicate_if _ _ _ ⟨rfl, hg⟩,
    evaluate_const_fp _ _ hg, evaluate_Seq_assoc]
  exact he

end word_simpProof
