import CakeML.Aux.M19PartC.Basic
import CakeML.Aux.M13PartK.Bitmaps

noncomputable section
open Classical HOL wordLang wordSem data_to_word sptree semanticPrimitivesProps
namespace Aux.M19PartC
variable {α C F : Type} {t : state α C F}

theorem numI (n : Nat) : (i2w (Int.ofNat n) : word α) = n2w n := by
  change i2w (n : Int) = _
  rw [i2w, if_neg (by omega), num_nat]

theorem numW {k : Nat} (h : k < 2^dimindex α) : w2n (n2w k : word α) = k :=
  Nat.mod_eq_of_lt h

theorem numSub {k l : Nat} (h : l ≤ k) : (n2w k : word α) - n2w l = n2w (k-l) := by
  rw [← Nat.sub_add_cancel h]
  simp [n2w, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem wordAnd (a b : word α) : word_op .And [a,b] = some (word_and b a) := by
  simp only [word_op, List.foldr, word_and, n2w]
  rw [show BitVec.ofNat (dimindex α) 0 - 1 = BitVec.allOnes _ by rw [← BitVec.neg_one_eq_allOnes]; simp]
  simp [BitVec.and_comm]

theorem wordOr (a b : word α) : word_op .Or [a,b] = some (word_or a b) := by
  simp [word_op, word_or, n2w]

theorem wordSub (a b : word α) : word_op .Sub [a,b] = some (a-b) := rfl

theorem shOk {n : Nat} (sh : ast.shift) (w : word α) (h : n < dimindex α) :
    word_sh sh w n = some (shift_lookup sh w n) := by
  rw [word_sh.eq_def, if_neg (by omega)]
  cases sh <;> rfl

theorem evalA {v : Nat} {e : exp} {x : word_loc α} (h : word_exp t e = some x) :
    evaluate (.Assign v e,t) = (none, set_var v x t) := by rw [evaluate, h]

theorem evalS {p q : prog} {l : spt (word_loc α)}
    (h : evaluate (p,t) = (none, {t with locals := l})) :
    evaluate (.Seq p q,t) = evaluate (q,{t with locals := l}) := by
  rw [evaluate]
  simp only [h, fix_clock, Nat.min_self, ↓reduceIte]

theorem evalSkip (s : state α C F) : evaluate (.Skip,s) = (none,s) := by rw [evaluate]

theorem evalIf {v k : Nat} {w : word α} {p q : prog}
    (h : lookup v t.locals = some (Word w)) (hk : k < 2^dimindex α) :
    evaluate (.If .Lower v (.Imm (Int.ofNat k)) p q,t) =
      if w2n w < k then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate]
  simp only [get_var, h, get_var_imm, word_cmp, word_lo, numI, numW hk]
  split <;> simp_all

theorem evalEq {v : Nat} {w : word α} {p q : prog}
    (h : lookup v t.locals = some (Word w)) :
    evaluate (.If .Equal v (.Imm (Int.ofNat 0)) p q,t) =
      if w = n2w 0 then evaluate (p,t) else evaluate (q,t) := by
  rw [evaluate]
  simp only [get_var, h, get_var_imm, word_cmp, numI]
  split <;> simp_all

theorem evalC (v k : Nat) (t : state α C F) :
    evaluate (.Assign v (.Const (Int.ofNat k)),t) = (none, set_var v (Word (n2w k)) t) := by
  apply evalA
  rw [word_exp, numI]

theorem evalMask {v : Nat} {w : word α} (h : lookup v t.locals = some (Word w))
    (k : Nat) (hk : k ≤ dimindex α) :
    evaluate (.Assign v (.Op .And [.Var v,.Const (Int.ofNat (2^k-1))]),t) =
      (none,set_var v (Word (n2w (w2n w % 2^k))) t) := by
  apply evalA
  simp only [word_exp, List.map, get_var, h, numI, the_words, wordAnd, mask w k hk, Option.map]

theorem evalSh {v r : Nat} {w n : word α} (sh : ast.shift)
    (h : lookup v t.locals = some (Word w)) (hr : lookup r t.locals = some (Word n))
    (hn : w2n n < dimindex α) :
    evaluate (.Assign v (.Shift sh (.Var v) (.Var r)),t) =
      (none,set_var v (Word (shift_lookup sh w (w2n n))) t) := by
  apply evalA
  simp only [word_exp, get_var, h, hr, shOk _ _ hn, Option.map]

theorem rotBit {m : Nat} (w : BitVec m) (n i : Nat) (hi : i < m) :
    (w.rotateRight n).getLsbD i = w.getLsbD ((n+i)%m) := by
  rw [BitVec.getLsbD_rotateRight, Nat.add_mod, Nat.mod_eq_of_lt hi]
  by_cases e : i < m - n%m
  · simp [e, Nat.mod_eq_of_lt (show n%m + i < m by omega)]
  · have hb := Nat.mod_lt n (show 0 < m by omega)
    simp only [e, decide_false, cond_false, hi, decide_true, Bool.true_and]
    rw [Nat.mod_eq_sub_mod (show m ≤ n%m + i by omega),
      Nat.mod_eq_of_lt (show n%m + i - m < m by omega)]
    congr 1; omega

theorem shiftAdd (sh : ast.shift) (w : word α) (m n : Nat) :
    shift_lookup sh (shift_lookup sh w m) n = shift_lookup sh w (m+n) := by
  cases sh <;> simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror]
  · exact BitVec.shiftLeft_add _ _ _ |>.symm
  · exact BitVec.shiftRight_add _ _ _ |>.symm
  · exact BitVec.sshiftRight_add |>.symm
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [rotBit _ _ _ hi, rotBit _ _ _ hi, rotBit _ _ _ (Nat.mod_lt _ (by omega)),
      Nat.add_mod_mod, Nat.add_assoc]

end Aux.M19PartC
