import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Proofs.DataToWordMemoryProof
import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.Semantics.WordProps
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.Proofs.WordBignumProof
import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Compiler.Backend.Proofs.WordGcFunctions
import CakeML.Compiler.Backend.Proofs.WordSimpProof
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.DataToWordAssignCommonProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.Semantics.ClosSem
import CakeML.Compiler.Backend.DataLang
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.FpSem
import CakeML.Misc.Misc
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Compiler.Backend.StackLang

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace Aux.M19PartB
open HOL wordSem data_to_word_memoryProof data_to_word_gcProof data_to_word_assign_commonProof
open data_to_word (adjust_var config shift_length WriteWord64 WriteWord64_on_32 list_Seq)
open stackLang (NextFree CurrHeap)
open sptree (lookup)
open misc (good_dimindex)
open asm (arch_width_bits arch_bytes arch_shift)

variable {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi]
theorem imm (k : Nat) : (i2w (Int.ofNat k) : word α) = n2w k := by
  change i2w (k : Int) = _
  rw [i2w, if_neg (by omega), Aux.M12PartD.Num_ofNat]

theorem shift_imm (k : Nat) (hk : k < dimindex α) :
    w2n (i2w (Int.ofNat k) : word α) = k := by
  rw [imm, w2n, n2w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hk Nat.lt_two_pow_self)]

theorem next_heap (t : state α γ ffi) (x : word_loc α) :
    FLOOKUP (FUPDATE t.store (NextFree, x)) CurrHeap = FLOOKUP t.store CurrHeap := by
  simp [FLOOKUP, Aux.look_FUPDATE]

theorem ptr_shift (c : config) (hw : arch_width_bits c.arch_width = dimindex α) :
    arch_shift c.arch_width = backend_common.word_shift (dimindex α) := by
  rw [← hw]
  cases c.arch_width <;> rfl

theorem other_addr (a : word α) (k : Nat) (h : 0 < k) (hk : k < dimword α) :
    a ≠ word_add a (n2w k) := by
  intro eq
  have z : (n2w 0 : word α) = n2w k := by
    have he := congrArg (fun z => z - a) eq
    simpa only [word_add, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.sub_self] using he
  unfold dimword at hk
  have hz := congrArg BitVec.toNat z
  simp only [n2w, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt hk] at hz
  simp at hz
  omega

theorem update_comm (a b : word α) (x y : word_loc α) (m : word α → word_loc α) (hne : a ≠ b) :
    UPDATE a x (UPDATE b y m) = UPDATE b y (UPDATE a x m) := by
  funext z
  unfold UPDATE
  split <;> split <;> grind

theorem plus_two (a : word α) :
    word_add (word_add a bytes_in_word) bytes_in_word =
      word_add a (word_mul bytes_in_word (n2w 2)) := by
  rw [word_add, word_add, BitVec.add_assoc]
  congr 1
  unfold word_mul bytes_in_word n2w
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_two]

theorem write_locals (sl : spt dataSem.v) (ls : spt (word_loc α)) (dest : Nat) (x y z : word_loc α)
    (hl : ∀ n, IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) ls)) :
    let l := sptree.insert (adjust_var dest) x (sptree.insert 3 y (sptree.insert 1 z ls))
    (∀ n, IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) l)) ∧
    IS_SOME (lookup (adjust_var dest) l) ∧ lookup 0 l = lookup 0 ls := by
  dsimp only
  refine ⟨?_, by rw [Aux.lookup_insert_same]; trivial, ?_⟩
  · intro n hn
    simp only [Aux.lookup_insert]
    split
    · trivial
    · have h1 : adjust_var n ≠ 1 := by unfold adjust_var; omega
      have h3 : adjust_var n ≠ 3 := by unfold adjust_var; omega
      simpa [h1, h3, Ne.symm h1, Ne.symm h3] using hl n hn
  · simp [Aux.lookup_insert, adjust_var]

theorem step_assign (s : state α γ ffi) (r : Nat) (e : wordLang.exp) (q : wordLang.prog) (x : word_loc α)
    (h : word_exp s e = some x) :
    evaluate (.Seq (.Assign r e) q, s) = evaluate (q, set_var r x s) := by
  rw [evaluate, evaluate, h]
  simp only [wordSem.fix_clock, set_var, Nat.min_self, ↓reduceIte]

theorem step_store (s : state α γ ffi) (r : Nat) (e : wordLang.exp) (q : wordLang.prog)
    (a : word α) (x : word_loc α)
    (h : word_exp s e = some (Word a)) (v : get_var r s = some x) (d : s.mdomain a) :
    evaluate (.Seq (.Store e r) q, s) = evaluate (q, {s with memory := UPDATE a x s.memory}) := by
  rw [evaluate, evaluate, h, v]
  simp only [mem_store, d, wordSem.fix_clock, Nat.min_self, ↓reduceIte]

theorem step_next (s : state α γ ffi) (e : wordLang.exp) (q : wordLang.prog) (x : word_loc α)
    (h : word_exp s e = some x) :
    evaluate (.Seq (.Set NextFree e) q, s) = evaluate (q, set_store NextFree x s) := by
  rw [evaluate, evaluate, h]
  simp [wordSem.fix_clock, set_store]

theorem write1 (c : config) (t : state α γ ffi) (src dest header : Nat)
    (a curr w : word α) (m : word α → word_loc α)
    (hw : arch_width_bits c.arch_width = dimindex α)
    (hs : shift_length c < dimindex α)
    (hn : FLOOKUP t.store NextFree = some (Word a))
    (hc : FLOOKUP t.store CurrHeap = some (Word curr))
    (hv : get_var src t = some (Word w)) (hne : src ≠ 1)
    
    (hm : store_list a [Word (n2w header), Word w] t.memory t.mdomain = some m) :
    evaluate (WriteWord64 c header dest src, t) =
      (none, {t with
        locals := sptree.insert (adjust_var dest) (make_ptr c (word_sub a curr) (n2w 0 : word α) (1 : Nat))
          (sptree.insert 3 (Word (n2w header)) (sptree.insert 1 (Word a) t.locals))
        store := FUPDATE t.store (NextFree, Word (word_add a (word_mul bytes_in_word (n2w 2))))
        memory := m}) := by
  have hd : good_dimindex α := by
    unfold good_dimindex
    rw [← hw]
    cases c.arch_width <;> simp [arch_width_bits]
  have h1 : a ≠ word_add a bytes_in_word := by
    apply other_addr <;> unfold good_dimindex at hd <;> rcases hd with h|h <;> simp [dimword,h]
  
  simp only [store_list, IN] at hm
  split at hm <;> try contradiction
  rename_i ha
  split at hm <;> try contradiction
  rename_i hb
  
  cases hm
  rw [← update_comm _ _ _ _ _ h1] 
  have hz (z : word α) : word_add z (n2w 0) = z := BitVec.add_zero z
  have ho (z : word α) : word_or z (n2w 0) = z := BitVec.or_zero
  have hc' (x : word_loc α) : FLOOKUP (FUPDATE t.store (NextFree,x)) CurrHeap = some (Word curr) :=
    (next_heap t x).trans hc
  have hs' : shift_length c - arch_shift c.arch_width < dimindex α := by omega
  have hsh := shift_imm _ hs' (α := α)
  have hsh' : w2n (n2w (shift_length c - arch_shift c.arch_width) : word α) =
      shift_length c - arch_shift c.arch_width := by rw [← imm]; exact hsh
  have hscl (k : Nat) : (n2w (k * arch_bytes c.arch_width) : word α) =
      word_mul bytes_in_word (n2w k) := by rw [arch_bytes_scaled_word c k hw, word_mul, BitVec.mul_comm]
  have hone : (i2w 1 : word α) = n2w 1 := imm 1
  unfold get_var at hv
  
  simp only [WriteWord64, list_Seq]
  rw [step_assign _ _ _ _ (Word a) (by simp only [word_exp, get_store, hn])]
  rw [step_store _ _ _ _ (word_add a bytes_in_word) (Word w)
    (by simp only [word_exp, get_var, set_var, Aux.lookup_insert_same, List.map_cons,
      List.map_nil, imm, arch_bytes_word c hw, the_words, word_op, List.foldr_cons, List.foldr_nil,
      hz, Option.map_some])
    (by simp only [get_var, set_var, Aux.lookup_insert, hne, Ne.symm hne, ↓reduceIte, hv]) (by exact hb)]
  
  rw [step_assign _ _ _ _ (Word (n2w header)) (by simp only [word_exp, imm])]
  rw [step_store _ _ _ _ a (Word (n2w header))
    (by simp [word_exp, get_var, set_var, Aux.lookup_insert])
    (by simp [get_var, set_var, Aux.lookup_insert]) (by exact ha)]
  rw [step_next _ _ _ (Word (word_add a (word_mul bytes_in_word (n2w 2))))
    (by simp only [word_exp, get_var, set_var, Aux.lookup_insert, List.map_cons,
      List.map_nil, imm, hscl, the_words, word_op, List.foldr_cons, List.foldr_nil,
      hz, Option.map_some, show (1 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 1 by decide, ↓reduceIte])]
  rw [evaluate]
  simp only [word_exp, get_store, get_var, set_var, set_store, Aux.lookup_insert, List.map_cons,
    List.map_nil, imm, hone, the_words, word_op, List.foldr_cons, List.foldr_nil, ho, Option.map_some,
    hc', wordLang.ShiftN, word_sh, hsh', Nat.not_le.mpr hs', and_false,
    show (1 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 1 by decide, ↓reduceIte]
  rw [ptr_shift c hw]
  rfl

theorem write2 (c : config) (t : state α γ ffi) (src src2 dest header : Nat)
    (a curr w w2 : word α) (m : word α → word_loc α)
    (hw : arch_width_bits c.arch_width = dimindex α)
    (hs : shift_length c < dimindex α)
    (hn : FLOOKUP t.store NextFree = some (Word a))
    (hc : FLOOKUP t.store CurrHeap = some (Word curr))
    (hv : get_var src t = some (Word w)) (hne : src ≠ 1)
    (hv2 : get_var src2 t = some (Word w2)) (hne2 : src2 ≠ 1)
    (hm : store_list a [Word (n2w header), Word w, Word w2] t.memory t.mdomain = some m) :
    evaluate (WriteWord64_on_32 c header dest src2 src, t) =
      (none, {t with
        locals := sptree.insert (adjust_var dest) (make_ptr c (word_sub a curr) (n2w 0 : word α) (2 : Nat))
          (sptree.insert 3 (Word (n2w header)) (sptree.insert 1 (Word a) t.locals))
        store := FUPDATE t.store (NextFree, Word (word_add a (word_mul bytes_in_word (n2w 3))))
        memory := m}) := by
  have hd : good_dimindex α := by
    unfold good_dimindex
    rw [← hw]
    cases c.arch_width <;> simp [arch_width_bits]
  have h1 : a ≠ word_add a bytes_in_word := by
    apply other_addr <;> unfold good_dimindex at hd <;> rcases hd with h|h <;> simp [dimword,h]
  have h2 : a ≠ word_add (word_add a bytes_in_word) bytes_in_word := by
    rw [plus_two, word_mul, bytes_in_word, n2w, n2w, ← BitVec.ofNat_mul]
    apply other_addr <;> unfold good_dimindex at hd <;> rcases hd with h|h <;> simp [dimword,h]
  simp only [store_list, IN] at hm
  split at hm <;> try contradiction
  rename_i ha
  split at hm <;> try contradiction
  rename_i hb
  split at hm <;> try contradiction
  rename_i hd2
  cases hm
  rw [← update_comm _ _ _ _ _ h1] 
  rw [← update_comm _ _ _ _ _ h2]
  have hz (z : word α) : word_add z (n2w 0) = z := BitVec.add_zero z
  have ho (z : word α) : word_or z (n2w 0) = z := BitVec.or_zero
  have hc' (x : word_loc α) : FLOOKUP (FUPDATE t.store (NextFree,x)) CurrHeap = some (Word curr) :=
    (next_heap t x).trans hc
  have hs' : shift_length c - arch_shift c.arch_width < dimindex α := by omega
  have hsh := shift_imm _ hs' (α := α)
  have hsh' : w2n (n2w (shift_length c - arch_shift c.arch_width) : word α) =
      shift_length c - arch_shift c.arch_width := by rw [← imm]; exact hsh
  have hscl (k : Nat) : (n2w (k * arch_bytes c.arch_width) : word α) =
      word_mul bytes_in_word (n2w k) := by rw [arch_bytes_scaled_word c k hw, word_mul, BitVec.mul_comm]
  have hone : (i2w 1 : word α) = n2w 1 := imm 1
  unfold get_var at hv hv2
  rw [plus_two] at hd2 ⊢
  simp only [WriteWord64_on_32, list_Seq]
  rw [step_assign _ _ _ _ (Word a) (by simp only [word_exp, get_store, hn])]
  rw [step_store _ _ _ _ (word_add a bytes_in_word) (Word w)
    (by simp only [word_exp, get_var, set_var, Aux.lookup_insert_same, List.map_cons,
      List.map_nil, imm, arch_bytes_word c hw, the_words, word_op, List.foldr_cons, List.foldr_nil,
      hz, Option.map_some])
    (by simp only [get_var, set_var, Aux.lookup_insert, hne, Ne.symm hne, ↓reduceIte, hv]) (by exact hb)]
  rw [step_store _ _ _ _ (word_add a (word_mul bytes_in_word (n2w 2))) (Word w2)
    (by simp only [word_exp, get_var, set_var, Aux.lookup_insert_same, List.map_cons,
      List.map_nil, imm, hscl, the_words, word_op, List.foldr_cons, List.foldr_nil,
      hz, Option.map_some])
    (by simp only [get_var, set_var, Aux.lookup_insert, hne2, Ne.symm hne2, ↓reduceIte, hv2]) (by exact hd2)]
  rw [step_assign _ _ _ _ (Word (n2w header)) (by simp only [word_exp, imm])]
  rw [step_store _ _ _ _ a (Word (n2w header))
    (by simp [word_exp, get_var, set_var, Aux.lookup_insert])
    (by simp [get_var, set_var, Aux.lookup_insert]) (by exact ha)]
  rw [step_next _ _ _ (Word (word_add a (word_mul bytes_in_word (n2w 3))))
    (by simp only [word_exp, get_var, set_var, Aux.lookup_insert, List.map_cons,
      List.map_nil, imm, hscl, the_words, word_op, List.foldr_cons, List.foldr_nil,
      hz, Option.map_some, show (1 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 1 by decide, ↓reduceIte])]
  rw [evaluate]
  simp only [word_exp, get_store, get_var, set_var, set_store, Aux.lookup_insert, List.map_cons,
    List.map_nil, imm, hone, the_words, word_op, List.foldr_cons, List.foldr_nil, ho, Option.map_some,
    hc', wordLang.ShiftN, word_sh, hsh', Nat.not_le.mpr hs', and_false,
    show (1 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 1 by decide, ↓reduceIte]
  rw [ptr_shift c hw]
  rfl

theorem digits_one (w : word α) (hn : w ≠ n2w 0) :
    (n2mw (w2n w) : List (word α)) = [w] := by
  have h : w2n w < dimword α := w.isLt
  have hz : w2n w ≠ 0 := by
    intro he
    apply hn
    rw [← he]
    simp [w2n, n2w]
  rw [n2mw, if_neg hz, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h,
    n2mw, if_pos rfl]
  simp [n2w, w2n]

theorem digits_two (w1 w2 : word α) (hn : w2 ≠ n2w 0) :
    (n2mw (w2n w2 * dimword α + w2n w1) : List (word α)) = [w1,w2] := by
  have h : w2n w1 < dimword α := w1.isLt
  have hp := Nat.zero_lt_of_lt h
  have hz : w2n w2 ≠ 0 := by
    intro he
    apply hn
    rw [← he]
    simp [w2n, n2w]
  have hn' := Nat.mul_pos (Nat.pos_of_ne_zero hz) hp
  rw [Nat.add_comm, Nat.mul_comm, n2mw, if_neg (by rw [Nat.mul_comm]; omega),
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, digits_one w2 hn]
  simp [n2w, w2n]

theorem three (hd : good_dimindex α) :
    w2n (word_or (word_lsl (b2w False) 2) (n2w 3) : word α) = 3 := by
  simp only [w2n, word_or, word_lsl, b2w, if_false, n2w, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  rcases hd with h|h <;> rw [h] <;> decide

theorem big_one (w : word α) (hn : ¬ data_to_word.small_int (dimindex α) (int_of_num (w2n w)))
    (hd : good_dimindex α) : w ≠ n2w 0 := by
  rintro rfl
  apply hn
  simp only [data_to_word.small_int, int_of_num, w2n, n2w, BitVec.toNat_ofNat, Nat.zero_mod]
  rcases hd with h|h <;> rw [h] <;> decide

theorem big_two (w1 w2 : word α) (hn : w2 ≠ n2w 0) (hd : dimindex α = 32) :
    ¬ data_to_word.small_int (dimindex α) (int_of_num (w2n w2 * dimword α + w2n w1)) := by
  have hz : w2n w2 ≠ 0 := by
    intro he
    apply hn
    rw [← he]
    simp [w2n, n2w]
  unfold data_to_word.small_int int_of_num dimword
  rw [hd]
  change ¬ (-1073741824 ≤ _ ∧ _ < 1073741824)
  omega

theorem extract_all (w : word α) (h : dimindex α = 64) :
    (word_extract 63 0 (w2w w : word (Fin 64)) : word α) = w := by
  have hw : w.toNat < 2^64 := by simpa only [h] using w.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [word_extract, word_bits, BITS, w2w, n2w, w2n, BitVec.toNat_ofNat, Aux.dimindex_64, h]
  omega

theorem install (c : config) (be : Prop) (ts : Nat) (refs : spt (bvlSem.ref dataSem.v))
    (sp : Nat) (t : state α γ ffi) (sl : spt dataSem.v) (vars : List (dataSem.v × word_loc α))
    (dest : Nat) (prog : wordLang.prog) (v : dataSem.v) (m : word α → word_loc α)
    (nf x y z : word_loc α)
    (he : evaluate (prog,t) = (none,{t with locals := sptree.insert (adjust_var dest) x (sptree.insert 3 y (sptree.insert 1 z t.locals)), store := FUPDATE t.store (NextFree,nf), memory := m}))
    (hm : memory_rel c be ts refs sp (FUPDATE t.store (NextFree,nf)) m t.mdomain
      ((v,x) :: (join_env_locals sl t.locals ++ vars)))
    (hl : ∀ n, IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) t.locals)) {β : Type} [Nonempty β] :
    ∃ nf' m' locals', ∃ _ : β, evaluate (prog,t) =
      (none,{t with locals := locals', store := FUPDATE t.store (NextFree,nf'), memory := m'}) ∧
      memory_rel c be ts refs sp (FUPDATE t.store (NextFree,nf')) m' t.mdomain
        (join_env_locals (sptree.insert dest v sl) locals' ++ vars) ∧
      (∀ n, IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) locals')) ∧
      IS_SOME (lookup (adjust_var dest) locals') ∧ lookup 0 locals' = lookup 0 t.locals := by
  refine ⟨nf, m, _, Classical.ofNonempty, he, ?_, write_locals sl t.locals dest x y z hl⟩
  rw [join_env_locals_insert_dest_odd 3 _ _ _ _ _ (by simp [ODD]),
      join_env_locals_insert_dest_odd 1 _ _ _ _ _ (by simp [ODD])]
  exact memory_rel_insert _ _ _ _ _ _ _ _ v x sl t.locals vars dest hm

end Aux.M19PartB
