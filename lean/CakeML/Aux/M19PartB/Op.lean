import CakeML.Aux.M19PartB.Shift
open Classical
noncomputable section
namespace Aux.M19PartB
open HOL wordSem
open data_to_word (WordOp64_on_32 list_Seq)
open closSem (opw_lookup)
open sptree (lookup)
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]

theorem shadow {β : Type} (k : Nat) (x y : β) (t : spt β) :
    sptree.insert k x (sptree.insert k y t) = sptree.insert k x t := by
  induction k using Nat.strongRecOn generalizing t with
  | ind k ih =>
    have cases' : k = 0 ∨ (∃ m, k = 2*m+1) ∨ (∃ m, k = 2*m+2) := by
      by_cases h : k = 0
      · exact .inl h
      right
      by_cases hp : k%2 = 1
      · exact .inl ⟨k/2, by omega⟩
      · exact .inr ⟨k/2-1, by omega⟩
    rcases cases' with rfl | ⟨m,rfl⟩ | ⟨m,rfl⟩
    · cases t <;> simp [Aux.insert_zero]
    · cases t <;> simp [Aux.insert_odd, ih m (by omega)]
    · cases t <;> simp [Aux.insert_even, ih m (by omega)]

theorem one_ne_zero (hd : dimindex α = 32) : (n2w 1 : word α) ≠ n2w 0 := by
  intro he
  have := congrArg BitVec.toNat he
  simp [n2w, hd] at this

theorem neg_one : (i2w (-1) : word α) = BitVec.allOnes (dimindex α) := by
  rw [i2w, if_pos (by decide), Int.neg_neg, show Num 1 = 1 from Aux.M12PartD.Num_ofNat 1]
  exact BitVec.neg_one_eq_allOnes

theorem and_mask (x : word α) : word_and x (n2w 0 - 1) = x := by
  rw [show (n2w 0 : word α) - 1 = BitVec.allOnes _ by
    rw [BitVec.sub_eq_add_neg, show (n2w 0 : word α) = 0#(dimindex α) by rfl,
      BitVec.zero_add]
    exact BitVec.neg_one_eq_allOnes]
  exact BitVec.and_allOnes

theorem xor_neg (x : word α) : word_xor (i2w (-1)) x = ~~~x := by
  rw [neg_one]
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp [word_xor, h, BitVec.getLsbD_not]

theorem bits_and (hd : dimindex α = 32) (x y : word (Fin 64)) :
    (lo (opw_lookup .Andw x y) : word α) = word_and (lo x) (lo y) ∧
    (hi (opw_lookup .Andw x y) : word α) = word_and (hi x) (hi y) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i h <;> rw [hd] at h <;>
    simp only [opw_lookup, word_and, hi_bit hd, lo_bit hd, BitVec.getLsbD_and, h, decide_true, Bool.true_and]

theorem bits_or (hd : dimindex α = 32) (x y : word (Fin 64)) :
    (lo (opw_lookup .Orw x y) : word α) = word_or (lo x) (lo y) ∧
    (hi (opw_lookup .Orw x y) : word α) = word_or (hi x) (hi y) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i h <;> rw [hd] at h <;>
    simp only [opw_lookup, word_or, hi_bit hd, lo_bit hd, BitVec.getLsbD_or, h, decide_true, Bool.true_and]

theorem bits_xor (hd : dimindex α = 32) (x y : word (Fin 64)) :
    (lo (opw_lookup .Xor x y) : word α) = word_xor (lo x) (lo y) ∧
    (hi (opw_lookup .Xor x y) : word α) = word_xor (hi x) (hi y) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i h <;> rw [hd] at h <;>
    simp only [opw_lookup, word_xor, hi_bit hd, lo_bit hd, BitVec.getLsbD_xor, h, decide_true, Bool.true_and]

theorem carry_word (a b : word α) :
    word_add_carry a b (n2w 0) =
      (n2w (a.toNat + b.toNat), if dimword α ≤ a.toNat + b.toNat then n2w 1 else n2w 0) := by
  simp [word_add_carry, w2n]

theorem halves_Add (hd : dimindex α = 32) (x y : word (Fin 64)) :
    let l := word_add_carry (lo x : word α) (lo y) (n2w 0)
    let h := word_add_carry (hi x : word α) (hi y) l.2
    lo (opw_lookup .Add x y) = l.1 ∧ hi (opw_lookup .Add x y) = h.1 := by
  have hx : x.toNat < 2^64 := by simpa only [Aux.dimindex_64] using x.isLt
  have hy : y.toNat < 2^64 := by simpa only [Aux.dimindex_64] using y.isLt
  have hn := one_ne_zero hd
  have z : (if (n2w 0 : word α) = n2w 0 then 0 else 1 : Nat) = 0 := if_pos rfl
  have u : (if (n2w 1 : word α) = n2w 0 then 0 else 1 : Nat) = 1 := if_neg hn
  have carry (p : Prop) [Decidable p] :
      (if (if p then (n2w 1 : word α) else n2w 0) = n2w 0 then 0 else 1 : Nat) = if p then 1 else 0 := by
    by_cases h : p <;> simp only [h, if_true, if_false, z, u]
  simp only [carry_word, Nat.add_zero]
  dsimp only [word_add_carry]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [lo_val hd, hi_val hd, w2n, dimword, opw_lookup, word_add,
      BitVec.toNat_add, BitVec.toNat_not, hd, Aux.dimindex_64, z, u, carry]
  all_goals
    simp only [n2w, BitVec.toNat_ofNat, hd]
    first | omega | (split <;> omega)

theorem halves_Sub (hd : dimindex α = 32) (x y : word (Fin 64)) :
    let l := word_add_carry (lo x : word α) (~~~lo y) (n2w 1)
    let h := word_add_carry (hi x : word α) (~~~hi y) l.2
    lo (opw_lookup .Sub x y) = l.1 ∧ hi (opw_lookup .Sub x y) = h.1 := by
  have hx : x.toNat < 2^64 := by simpa only [Aux.dimindex_64] using x.isLt
  have hy : y.toNat < 2^64 := by simpa only [Aux.dimindex_64] using y.isLt
  have hn := one_ne_zero hd
  have z : (if (n2w 0 : word α) = n2w 0 then 0 else 1 : Nat) = 0 := if_pos rfl
  have u : (if (n2w 1 : word α) = n2w 0 then 0 else 1 : Nat) = 1 := if_neg hn
  have carry (p : Prop) [Decidable p] :
      (if (if p then (n2w 1 : word α) else n2w 0) = n2w 0 then 0 else 1 : Nat) = if p then 1 else 0 := by
    by_cases h : p <;> simp only [h, if_true, if_false, z, u]
  dsimp only [word_add_carry]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [lo_val hd, hi_val hd, w2n, dimword, opw_lookup, word_sub,
      BitVec.toNat_sub, BitVec.toNat_not, hd, Aux.dimindex_64, z, u, carry]
  all_goals
    simp only [n2w, BitVec.toNat_ofNat, hd]
    first | omega | split <;> omega

theorem eval_carry (s : state α γ ffi) (d a b : Nat) (x y z : word α)
    (hx : get_var a s = some (Word x)) (hy : get_var b s = some (Word y))
    (hz : get_var 29 s = some (Word z)) :
    evaluate (.Inst (.Arith (.AddCarry d a b 29)), s) =
      (none, set_var 29 (Word (word_add_carry x y z).2)
        (set_var d (Word (word_add_carry x y z).1) s)) := by
  rw [evaluate]
  simp only [inst, get_vars, hx, hy, hz]

theorem step_carry (s : state α γ ffi) (q : wordLang.prog) (d a b : Nat) (x y z : word α)
    (hx : get_var a s = some (Word x)) (hy : get_var b s = some (Word y))
    (hz : get_var 29 s = some (Word z)) :
    evaluate (.Seq (.Inst (.Arith (.AddCarry d a b 29))) q, s) =
      evaluate (q, set_var 29 (Word (word_add_carry x y z).2)
        (set_var d (Word (word_add_carry x y z).1) s)) := by
  rw [evaluate, eval_carry _ _ _ _ _ _ _ hx hy hz]
  simp only [fix_clock, set_var, Nat.min_self, ↓reduceIte]

theorem run_op (t : state α γ ffi) (x y : word (Fin 64)) (op : backend_common.opw)
    (hd : dimindex α = 32)
    (h11 : lookup 11 t.locals = some (Word (hi x))) (h13 : lookup 13 t.locals = some (Word (lo x)))
    (h21 : lookup 21 t.locals = some (Word (hi y))) (h23 : lookup 23 t.locals = some (Word (lo y))) :
    ∃ a b, evaluate (WordOp64_on_32 op, t) =
    (none, set_var 31 (Word (hi (opw_lookup op x y)))
      (set_var 33 (Word (lo (opw_lookup op x y))) (set_var 27 a (set_var 29 b t)))) := by
  have hz : (i2w 0 : word α) = n2w 0 := imm 0
  have ho : (i2w 1 : word α) = n2w 1 := imm 1
  have addz (a : word α) : word_add a (n2w 0) = a := BitVec.add_zero a
  have xorz (a : word α) : word_xor a (n2w 0) = a := BitVec.xor_zero
  have orz (a : word α) : word_or a (n2w 0) = a := BitVec.or_zero
  have mask (a : word α) : word_and a (-1#(dimindex α)) = a := by
    rw [BitVec.neg_one_eq_allOnes]
    exact BitVec.and_allOnes
  cases op
  case Andw =>
    refine ⟨Word (n2w 0), Word (n2w 0), ?_⟩
    rw [(bits_and hd x y).1, (bits_and hd x y).2]
    simp [WordOp64_on_32, list_Seq, evaluate, set_var, fix_clock, word_exp, get_var,
      Aux.lookup_insert, h11, h13, h21, h23, hz, the_words, word_op, and_mask, mask, xorz, orz]
  case Orw =>
    refine ⟨Word (n2w 0), Word (n2w 0), ?_⟩
    rw [(bits_or hd x y).1, (bits_or hd x y).2]
    simp [WordOp64_on_32, list_Seq, evaluate, set_var, fix_clock, word_exp, get_var,
      Aux.lookup_insert, h11, h13, h21, h23, hz, the_words, word_op, and_mask, xorz, orz]
  case Xor =>
    refine ⟨Word (n2w 0), Word (n2w 0), ?_⟩
    rw [(bits_xor hd x y).1, (bits_xor hd x y).2]
    simp [WordOp64_on_32, list_Seq, evaluate, set_var, fix_clock, word_exp, get_var,
      Aux.lookup_insert, h11, h13, h21, h23, hz, the_words, word_op, and_mask, xorz, orz]
  case Add =>
    let l := word_add_carry (lo x : word α) (lo y) (n2w 0)
    let h := word_add_carry (hi x : word α) (hi y) l.2
    refine ⟨Word (n2w 0), Word h.2, ?_⟩
    rw [(halves_Add hd x y).1, (halves_Add hd x y).2]
    simp only [WordOp64_on_32, list_Seq]
    rw [step_assign _ _ _ _ (Word (n2w 0)) (by rw [word_exp, hz])]
    rw [step_assign _ _ _ _ (Word (n2w 0)) (by rw [word_exp, hz])]
    rw [step_carry _ _ _ _ _ (lo x) (lo y) (n2w 0) (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23]) (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23]) (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23])]
    
    rw [eval_carry _ _ _ _ (hi x) (hi y) l.2 (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23]) (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23]) (by simp [get_var, set_var, Aux.lookup_insert, l])]
    simp only [set_var]
    rw [Aux.insert_comm _ _ 29 31 _ (by decide), 
        shadow, Aux.insert_comm _ _ 29 33 _ (by decide), 
        Aux.insert_comm _ _ 29 27 _ (by decide), shadow]
    all_goals rfl

  case Sub =>
    let l := word_add_carry (lo x : word α) (~~~lo y) (n2w 1)
    let h := word_add_carry (hi x : word α) (~~~hi y) l.2
    refine ⟨Word (~~~hi y), Word h.2, ?_⟩
    rw [(halves_Sub hd x y).1, (halves_Sub hd x y).2]
    simp only [WordOp64_on_32, list_Seq]
    rw [step_assign _ _ _ _ (Word (n2w 1)) (by rw [word_exp, ho])]
    rw [step_assign _ _ _ _ (Word (~~~(lo y : word α))) (by
      simp [word_exp, set_var, get_var, Aux.lookup_insert, h23, h21, the_words, word_op, xorz, xor_neg])]
    rw [step_carry _ _ _ _ _ (lo x) (~~~lo y) (n2w 1) (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23]) (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23]) (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23])]
    rw [step_assign _ _ _ _ (Word (~~~(hi y : word α))) (by
      simp [word_exp, set_var, get_var, Aux.lookup_insert, h23, h21, the_words, word_op, xorz, xor_neg])]
    rw [eval_carry _ _ _ _ (hi x) (~~~hi y) l.2 (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23]) (by simp [get_var, set_var, Aux.lookup_insert, h11, h13, h21, h23]) (by simp [get_var, set_var, Aux.lookup_insert, l])]
    simp only [set_var]
    rw [Aux.insert_comm _ _ 29 31 _ (by decide), Aux.insert_comm _ _ 29 27 _ (by decide),
        shadow, Aux.insert_comm _ _ 29 33 _ (by decide), Aux.insert_comm _ _ 27 33 _ (by decide),
        Aux.insert_comm _ _ 29 27 _ (by decide), shadow, shadow]
    all_goals rfl

end Aux.M19PartB
