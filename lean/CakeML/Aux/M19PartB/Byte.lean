import CakeML.Aux.M19PartB.Sim

open Classical
noncomputable section
namespace Aux.M19PartB
open HOL data_to_word_memoryProof data_to_word_gcProof data_to_word_assign_commonProof
open data_to_word (adjust_var config shift_length small_int)
open wordSem (word_loc Word evaluate get_var set_var word_exp)
open dataSem (v)
open closLang (WordOp)
open stackLang (NextFree Globals HeapLength)
open sptree (lookup)
open misc (good_dimindex)
open asm (arch_width_bits)
open backendProps (option_le)
open semanticPrimitives (Rval)
variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
variable {c : config} {l1 l2 dest : Nat} {s s2 : dataSem.state γ ffi} {t : wordSem.state α γ ffi}
  {locs : List (Nat × Nat)} {op : closLang.word_op} {xs : List v} {val : v} {k : Nat}

open wordSem (the_words word_op word_sh)
open data_to_word (assign_WordTest assign_WordShiftW8 assign_WordOpW8 lookup_word_op)
open wordLang (ShiftN)
open semanticPrimitivesProps (shift_lookup)
open closSem (opw_lookup)

abbrev byte (x : word (Fin 8)) : word α := n2w (2 * w2n x)

theorem small_pos (i : Nat) : (Smallnum (int_of_num i) : word α) = n2w (2*i) := by
  rw [Smallnum, if_neg (by unfold int_of_num; omega)]
  change n2w (Num ((2 : Nat) * (i : Int))) = _
  rw [← Int.natCast_mul, Aux.M12PartD.Num_ofNat]

theorem byte_bound (x : word (Fin 8)) : w2n x < 256 := by
  simpa only [w2n, Aux.dimindex_8] using x.isLt

theorem fits (hg : good_dimindex α) {n : Nat} (hn : n < 256) :
    small_int (dimindex α) (int_of_num n) := by
  have h : 256 ≤ 2^(dimindex α) / 4 := by rcases hg with h|h <;> rw [h] <;> decide
  unfold small_int int_of_num
  simp only [Int.ofNat_eq_coe]
  omega

theorem get_small {a n : Nat} (hr : state_rel c l1 l2 s t none locs)
    (hv : dataSem.get_var a s.locals = some (v.Number (int_of_num n))) (hn : n < 256) :
    get_var (adjust_var a) t = some (Word (n2w (2*n))) := by
  obtain ⟨_,he⟩ := state_rel_get_var_Number_IMP (δ := Unit) _ _ _ _ _ _ _ _ _
    ⟨hr,hv,fits (get_mem hr).1 hn⟩
  rwa [small_pos] at he

theorem small_result {p : wordLang.prog} (hr : state_rel c l1 l2 s t none locs)
    (ha : after s s2 k) (n : Nat) (hf : small_int (dimindex α) (int_of_num n))
    (he : evaluate (p,t) = (none,set_var (adjust_var dest) (Word (n2w (2*n))) t)) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num n)) p := by
  apply immediate hr ha he
  rw [← small_pos]
  exact IMP_memory_rel_Number _ _ _ _ _ _ _ _ _ _ ⟨(get_mem hr).1,hf,(get_mem hr).2.2.2.2.2⟩

theorem byte_result {e : wordLang.exp} (hr : state_rel c l1 l2 s t none locs)
    (ha : after s s2 k) (x : word (Fin 8)) (he : word_exp t e = some (Word (byte x))) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n x))) (.Assign (adjust_var dest) e) := by
  apply small_result hr ha _ (fits (get_mem hr).1 (byte_bound x))
  rw [evaluate, he]

theorem test_run (test : ast.test) (a b i j l : Nat) (p : Prop)
    (hg : good_dimindex α) (hi : i < 256) (hj : j < 256)
    (h1 : get_var (adjust_var a) t = some (Word (n2w (2*i))))
    (h2 : get_var (adjust_var b) t = some (Word (n2w (2*j))))
    (ht : (test = .Equal ∧ p = (i = j)) ∨ (test = .Compare .Lt ∧ p = (i < j)) ∨
      (test = .Compare .Leq ∧ p = (i ≤ j))) :
    evaluate ((assign_WordTest l dest test a b).1,t) =
      (none,set_var (adjust_var dest) (Word (if p then n2w 2 else n2w 0)) t) := by
  have hb : 512 ≤ 2^dimindex α := by rcases hg with h|h <;> rw [h] <;> decide
  have hv (x : Nat) (hx : x < 256) : w2n (n2w (2*x) : word α) = 2*x :=
    Nat.mod_eq_of_lt (by omega)
  have he : ((n2w (2*i) : word α) = n2w (2*j)) = (i = j) := by
    apply propext
    constructor
    · intro e
      have eq := congrArg (w2n (α := α)) e
      rw [hv i hi, hv j hj] at eq
      omega
    · rintro rfl; rfl
  have hl : word_lo (n2w (2*i) : word α) (n2w (2*j)) = (i < j) := by
    rw [word_lo,hv i hi,hv j hj]; apply propext; omega
  have hn : (¬word_lo (n2w (2*j) : word α) (n2w (2*i))) = (i ≤ j) := by
    rw [word_lo,hv i hi,hv j hj]; apply propext; omega
  have hz : (i2w 0 : word α) = n2w 0 := imm 0
  have ht' : (i2w 2 : word α) = n2w 2 := imm 2
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [assign_WordTest, evaluate, wordSem.get_var_imm, h1, h2, wordSem.word_cmp, he, hl, hn,
      word_exp, hz, ht'] <;> split <;> rfl

theorem test_result (test : ast.test) (a b i j l : Nat)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 k) (hi : i < 256) (hj : j < 256)
    (h1 : dataSem.get_var a s.locals = some (v.Number (int_of_num i)))
    (h2 : dataSem.get_var b s.locals = some (v.Number (int_of_num j)))
    (ht : (test = .Equal ∧ val = dataSem.Boolv (i = j)) ∨ (test = .Compare .Lt ∧ val = dataSem.Boolv (i < j)) ∨
      (test = .Compare .Leq ∧ val = dataSem.Boolv (i ≤ j))) :
    result c l1 l2 s2 t locs dest val (assign_WordTest l dest test a b).1 := by
  have hg := (get_mem hr).1
  have aux (p : Prop) (hp : (test = .Equal ∧ p = (i = j)) ∨ (test = .Compare .Lt ∧ p = (i < j)) ∨
      (test = .Compare .Leq ∧ p = (i ≤ j))) :
      result c l1 l2 s2 t locs dest (dataSem.Boolv p) (assign_WordTest l dest test a b).1 := by
    apply immediate hr ha (test_run test a b i j l p hg hi hj (get_small hr h1 hi) (get_small hr h2 hj) hp)
    exact memory_rel_Boolv _ _ _ _ _ _ _ _ _ _ _
      ⟨(get_mem hr).2.2.2.2.2,hg,fun h => by rw [if_pos h],fun h => by rw [if_neg h]⟩
  rcases ht with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
  · exact aux _ (.inl ⟨h,rfl⟩)
  · exact aux _ (.inr (.inl ⟨h,rfl⟩))
  · exact aux _ (.inr (.inr ⟨h,rfl⟩))

theorem byte_bit (x : word (Fin 8)) (i : Nat) :
    (byte x : word α).getLsbD i =
    (decide (i < dimindex α) && !decide (i < 1) && x.getLsbD (i-1)) := by
  have h : (byte x : word α) = word_lsl (w2w x) 1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [byte, word_lsl, w2w, n2w, w2n, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.pow_one]
    rw [Nat.mul_comm 2, Nat.mod_mul_mod]
  rw [h, word_lsl, BitVec.getLsbD_shiftLeft]
  simp only [w2w, n2w, w2n, BitVec.getLsbD_ofNat, BitVec.testBit_toNat]
  grind

theorem eval_shift {e : wordLang.exp} {x : word α} (sh : ast.shift) (n : Nat)
    (h : word_exp t e = some (Word x)) (hn : n < dimindex α) :
    word_exp t (ShiftN sh e n) = some (Word (shift_lookup sh x n)) := by
  rw [ShiftN, word_exp, h, word_exp]
  simp only [word_sh, shift_imm _ hn, Nat.not_le.mpr hn, and_false, if_false, Option.map_some]
  cases sh <;> rfl

theorem eval_var {x : word α} {a : Nat} (h : get_var a t = some (Word x)) :
    word_exp t (.Var a) = some (Word x) := by rw [word_exp, h]

theorem eval_bin {x y : word α} {e f : wordLang.exp} (o : backend_common.opw)
    (h1 : word_exp t e = some (Word x)) (h2 : word_exp t f = some (Word y)) :
    word_exp t (.Op (match lookup_word_op o with | .Bitwise b => b | .Carried b => b) [e,f]) =
      some (Word (opw_lookup o x y)) := by
  have hz (a : word α) : word_add a (n2w 0) = a := BitVec.add_zero a
  have hx (a : word α) : word_xor a (n2w 0) = a := BitVec.xor_zero
  have ho (a : word α) : word_or a (n2w 0) = a := BitVec.or_zero
  cases o <;> simp only [lookup_word_op, word_exp, List.map_cons, List.map_nil, h1, h2, the_words,
    word_op, List.foldr_cons, List.foldr_nil, and_mask, hz, hx, ho, Option.map_some, opw_lookup]
  all_goals rfl

def truncate9 (x : word α) := word_lsr (word_lsl x (dimindex α - 9)) (dimindex α - 9)

theorem trunc_val (hg : good_dimindex α) (x : word α) :
    (truncate9 x).toNat = x.toNat % 512 := by
  simp only [truncate9, word_lsr, word_lsl, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rcases hg with h|h <;> simp only [h] <;> omega

theorem byte_op (hg : good_dimindex α) (x y : word (Fin 8)) (o : backend_common.opw) :
    (match lookup_word_op o with
     | .Bitwise _ => opw_lookup o (byte x : word α) (byte y)
     | .Carried _ => truncate9 (opw_lookup o (byte x : word α) (byte y))) =
    byte (opw_lookup o x y) := by
  have hx := byte_bound x
  have hy := byte_bound y
  unfold w2n at hx hy
  cases o
  all_goals first
    | (simp only [lookup_word_op, opw_lookup, word_add, word_sub]
       apply BitVec.eq_of_toNat_eq
       rw [trunc_val hg]
       simp only [byte, n2w, w2n, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, Aux.dimindex_8]
       rcases hg with h|h <;> simp only [h] <;> omega)
    | (apply BitVec.eq_of_getLsbD_eq
       intro i h
       simp only [lookup_word_op, opw_lookup, word_and, word_or, word_xor, BitVec.getLsbD_and,
         BitVec.getLsbD_or, BitVec.getLsbD_xor, byte_bit]
       grind)

theorem op8_run (c : config) (l a b : Nat) (x y : word (Fin 8)) (o : backend_common.opw)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 k)
    (hg : good_dimindex α) (hw : arch_width_bits c.arch_width = dimindex α)
    (h1 : get_var (adjust_var a) t = some (Word (byte x)))
    (h2 : get_var (adjust_var b) t = some (Word (byte y))) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n (opw_lookup o x y))))
      (assign_WordOpW8 o c 0 l dest none a b).1 :=
  by
    have h := eval_bin o (eval_var h1) (eval_var h2)
    have hn : dimindex α - 9 < dimindex α := by unfold good_dimindex at hg; omega
    apply byte_result hr ha
    rw [← byte_op hg x y o]
    simp only [assign_WordOpW8, hw]
    cases o
    all_goals first | exact h | exact eval_shift .Lsr _ (eval_shift .Lsl _ h hn) hn

def shifted (sh : ast.shift) (n : Nat) (x : word α) : word α :=
  let d := dimindex α
  match sh with
  | .Lsl => word_lsr (word_lsl x (d - 9 + min n 8)) (d-9)
  | .Lsr => word_lsl (word_lsr x (min n 8 + 1)) 1
  | .Asr => word_lsl (word_lsr (word_asr (word_lsl x (d-9)) (min n 8)) (d-8)) 1
  | .Ror => word_or (word_lsl (word_lsr x (n%8+1)) 1)
      (word_lsr (word_lsl x (d-1-n%8)) (d-9))

theorem byte_shift (hg : good_dimindex α) (w : word (Fin 8)) (sh : ast.shift) (n : Nat) :
    shifted sh n (byte w : word α) = byte (shift_lookup sh w n) := by
  have outside (j : Nat) (hj : 8 ≤ j) : w.getLsbD j = false :=
    BitVec.getLsbD_of_ge w j (by rw [Aux.dimindex_8]; omega)
  have hd : 32 ≤ dimindex α := by unfold good_dimindex at hg; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  cases sh
  all_goals
    simp only [shifted, shift_lookup, word_lsl, word_lsr, word_asr, word_ror, word_or, byte_bit,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_rotateRight, BitVec.msb_eq_getLsbD_last, Aux.dimindex_8]
    grind

theorem shift8_run (c : config) (l a n : Nat) (x : word (Fin 8)) (sh : ast.shift)
    (hr : state_rel c l1 l2 s t none locs) (ha : after s s2 k)
    (h1 : get_var (adjust_var a) t = some (Word (byte x))) :
    result c l1 l2 s2 t locs dest (v.Number (int_of_num (w2n (shift_lookup sh x n))))
      (assign_WordShiftW8 sh n c 0 l dest none a).1 := by
  obtain ⟨hg,_,hw,_⟩ := get_mem hr
  have hd : 32 ≤ dimindex α := by unfold good_dimindex at hg; omega
  have hv := eval_var h1
  apply byte_result hr ha
  rw [← byte_shift hg x sh n]
  simp only [assign_WordShiftW8, hw]
  cases sh
  case Lsl =>
    exact eval_shift .Lsr _ (eval_shift .Lsl _ hv (by omega)) (by omega)
  case Lsr =>
    exact eval_shift .Lsl _ (eval_shift .Lsr _ hv (by omega)) (by omega)
  case Asr =>
    exact eval_shift .Lsl _ (eval_shift .Lsr _ (eval_shift .Asr _
      (eval_shift .Lsl _ hv (by omega)) (by omega)) (by omega)) (by omega)
  case Ror =>
    have h (sh : ast.shift) (m : Nat) :
        word_exp t (data_to_word.ShiftVar (dimindex α) sh (adjust_var a) m) =
        some (Word (shift_lookup sh (byte x) m)) := by
      rw [word_exp_set_var_ShiftVar_lemma]
      unfold get_var at h1
      rw [h1]
      cases sh <;> rfl
    exact eval_bin .Orw (eval_shift .Lsl _ (h .Lsr (n%8+1)) (by omega))
      (eval_shift .Lsr _ (h .Lsl (dimindex α-1-n%8)) (by omega))

end Aux.M19PartB
