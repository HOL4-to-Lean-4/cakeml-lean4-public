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
import CakeML.Aux.M19PartB.FromInt
import CakeML.Aux.M19PartB.ToInt
import CakeML.Aux.M19PartB.Operators
import CakeML.Aux.M19PartB.Byte
import CakeML.Aux.M19PartB.Op
import CakeML.Aux.M19PartB.Shift
import CakeML.Aux.M19PartB.Write
import CakeML.Aux.M19PartC.Basic
import CakeML.Aux.M19PartC.Eval
import CakeML.Aux.M19PartC.Assign
import CakeML.Aux.M19PartC.Fp

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_assign_wordProof
open HOL
open asm (Imm Lower arch_width arch_width_bits binop cmp reg_imm)
open ast (Asr Ror W64 W8 shift test word_size)
open backendProps (option_le)
open backend_common (opw)
open bvlSem (ref)
open closLang (FP_bop FP_cmp FP_top FP_uop WordFromInt WordFromWord WordOp WordOpw WordShift WordShiftVar WordTest WordToInt op word_op)
open closSem (opw_lookup)
open dataLang (op_requires_names)
open dataSem (consume_space cut_state_opt do_app get_vars v)
open data_to_word (LoadBignum LoadWord64 None ShiftVar ShiftW8 WordOp64_on_32 WordShift64_on_32 WordShiftVar64 WordShiftVar64_on_32 WriteWord32_on_32 WriteWord64 WriteWord64_on_32 adjust_var assign config encode_header gc_kind list_Seq shift_length small_int word64_tag)
open data_to_word_gcProof (adjust_set join_env_locals state_rel)
open data_to_word_memoryProof (Smallnum memory_rel)
open ffi (ffi_state)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open misc (good_dimindex)
open multiword (mw2n)
open semanticPrimitives (Rval)
open semanticPrimitivesProps (shift_lookup)
open sptree (insert inter lookup)
open stackLang (NextFree store_name)
open wordLang (Assign Const If Move Op Skip Var exp prog)
open wordSem (NotEnoughSpace Word evaluate get_var set_vars word_exp word_loc)

/- HOL4: memory_rel c be ts refs sp t.store t.memory t.mdomain ((Word64 w,v)::vars) ∧ shift_length c < dimindex (:α) ∧
  dimindex (:α) = 64 ∧ get_var src t = SOME v ⇒
  evaluate (LoadWord64 c dest src,t) = (NONE,set_var dest (Word (w2w w)) t) -/
theorem evaluate_LoadWord64 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (t : wordSem.state α γ ffi) (w : word (Fin 64)) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (src : Nat) (dest : Nat) :
    memory_rel c be ts refs sp (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
          ((dataSem.v.Word64 w, v) :: vars) ∧
        shift_length c < dimindex α ∧ dimindex α = 64 ∧ get_var src t = some v →
      evaluate (LoadWord64 c dest src, t) = (none, wordSem.set_var dest (Word (w2w w)) t) := by
  rintro ⟨hm, hs, hd, hv⟩
  have hg : good_dimindex α := Or.inr hd
  obtain ⟨ptr, addr, head, rfl, hr, _, _, _, _, _, hdm, he⟩ :=
    data_to_word_memoryProof.memory_rel_Word64_IMP _ _ _ _ _ _ _ _ _ _ _ ⟨hm, hg⟩
  rw [if_neg (by omega)] at he
  have heq : (word_extract 63 0 w : word α) = w2w w := by
    have hw : w.toNat < 2^64 := by simpa only [Aux.dimindex_64] using w.isLt
    simp [word_extract, word_bits, BITS, w2w, n2w, w2n, Aux.dimindex_64, Nat.mod_eq_of_lt hw]
  have hw := data_to_word_assign_commonProof.memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have ha := data_to_word_assign_commonProof.get_real_addr_lemma c src t _ _ ⟨hs, hg, hw, hv, hr⟩
  have hb := data_to_word_assign_commonProof.arch_bytes_word c hw
  have hi (k : Nat) : (i2w (Int.ofNat k) : word α) = n2w k := by
    change i2w (k : Int) = _
    rw [i2w, if_neg (by omega), Aux.M12PartD.Num_ofNat]
  have hz (z : word α) : word_add z (n2w 0) = z := BitVec.add_zero z
  unfold IN at hdm
  unfold LoadWord64
  rw [evaluate]
  simp only [word_exp, List.map_cons, List.map_nil, ha, hi, hb, wordSem.the_words, wordSem.word_op,
    List.foldr_cons, List.foldr_nil, hz, Option.map_some, wordSem.mem_load, if_pos hdm, he.1, heq]

/- HOL4: memory_rel c be ts refs sp t.store t.memory t.mdomain (join_env_locals sl t.locals ++ vars) ∧
  get_var src t = SOME (Word w) ∧ shift_length c < dimindex (:α) ∧ src ≠ 1 ∧ 1 < sp ∧ dimindex (:α) = 64 ∧
  encode_header c word64_tag 1 = SOME header ∧ (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) t.locals)) ⇒
  ∃nf m' locals' v.
    evaluate (WriteWord64 c header dest src,t) =
    (NONE,t with <|store := t.store⟨NextFree ↦ nf⟩; memory := m'; locals := locals'|>) ∧
    memory_rel c be ts refs (sp − 2) t.store⟨NextFree ↦ nf⟩ m' t.mdomain
      (join_env_locals (insert dest (Word64 (w2w w)) sl) locals' ++ vars) ∧
    (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) locals')) ∧ IS_SOME (lookup (adjust_var dest) locals') ∧
    lookup 0 locals' = lookup 0 t.locals -/
theorem evaluate_WriteWord64 {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (t : wordSem.state α γ ffi) (sl : spt v) (vars : List (v × word_loc α)) (src : Nat) (w : word α) (header : Nat) (dest : Nat) :
    (memory_rel c be ts refs sp (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
          (APPEND (join_env_locals sl (wordSem.state.locals t)) vars) ∧
        get_var src t = some (Word w) ∧
          shift_length c < dimindex α ∧
            ¬src = (1 : Nat) ∧
              (1 : Nat) < sp ∧
                dimindex α = (64 : Nat) ∧
                  encode_header c word64_tag (1 : Nat) = some header ∧
                    ∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) (wordSem.state.locals t))) →
      ∃ (nf : word_loc α),
        ∃ (m' : word α → word_loc α),
          ∃ (locals' : spt (word_loc α)),
            ∃ (v : β),
              evaluate (WriteWord64 c header dest src, t) =
                  (none,
                    { t with locals := locals', store := FUPDATE (wordSem.state.store t) (NextFree, nf), memory := m' }) ∧
                memory_rel c be ts refs (sp - ((2 : Nat) : Nat)) (FUPDATE (wordSem.state.store t) (NextFree, nf)) m'
                    (wordSem.state.mdomain t)
                    (APPEND (join_env_locals (sptree.insert dest (dataSem.v.Word64 (w2w w)) sl) locals') vars) ∧
                  (∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) locals')) ∧
                    IS_SOME (lookup (adjust_var dest) locals') ∧
                      lookup (0 : Nat) locals' = lookup (0 : Nat) (wordSem.state.locals t) := by
  rintro ⟨hm, hv, hs, hne, hsp, hd, hh, hl⟩
  have hw := data_to_word_assign_commonProof.memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have hg : good_dimindex α := Or.inr hd
  obtain ⟨a, curr, m, ha, hc, hslist, hmem⟩ :=
    data_to_word_memoryProof.memory_rel_Word64_alt c be ts refs sp _ _ _ [] _ (w2w w) [Word w] header
      ⟨hm, hg, by
        rw [data_to_word_memoryProof.Word64Rep, if_neg (by omega), Aux.M19PartB.extract_all w hd]
        all_goals rfl, hsp, hh⟩
  have he := Aux.M19PartB.write1 c t src dest header a curr _ m hw hs ha hc hv hne hslist
  exact Aux.M19PartB.install c be ts refs _ t sl vars dest _ _ m _ _ _ _ he hmem hl

/- HOL4: memory_rel c be ts refs sp t.store t.memory t.mdomain (join_env_locals sl t.locals ++ vars) ∧
  get_var src1 t = SOME (Word ((31 >< 0) w)) ∧ get_var src2 t = SOME (Word ((63 >< 32) w)) ∧
  shift_length c < dimindex (:α) ∧ src1 ≠ 1 ∧ src2 ≠ 1 ∧ 2 < sp ∧ dimindex (:α) = 32 ∧
  encode_header c word64_tag 2 = SOME header ∧ (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) t.locals)) ⇒
  ∃nf m' locals' v.
    evaluate (WriteWord64_on_32 c header dest src1 src2,t) =
    (NONE,t with <|store := t.store⟨NextFree ↦ nf⟩; memory := m'; locals := locals'|>) ∧
    memory_rel c be ts refs (sp − 3) t.store⟨NextFree ↦ nf⟩ m' t.mdomain
      (join_env_locals (insert dest (Word64 w) sl) locals' ++ vars) ∧
    (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) locals')) ∧ IS_SOME (lookup (adjust_var dest) locals') ∧
    lookup 0 locals' = lookup 0 t.locals -/
theorem evaluate_WriteWord64_on_32 {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (t : wordSem.state α γ ffi) (sl : spt v) (vars : List (v × word_loc α)) (src1 : Nat) (w : word (Fin (64 : Nat))) (src2 : Nat) (header : Nat) (dest : Nat) :
    (memory_rel c be ts refs sp (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
          (APPEND (join_env_locals sl (wordSem.state.locals t)) vars) ∧
        get_var src1 t = some (Word (word_extract (31 : Nat) (0 : Nat) w)) ∧
          get_var src2 t = some (Word (word_extract (63 : Nat) (32 : Nat) w)) ∧
            shift_length c < dimindex α ∧
              ¬src1 = (1 : Nat) ∧
                ¬src2 = (1 : Nat) ∧
                  (2 : Nat) < sp ∧
                    dimindex α = (32 : Nat) ∧
                      encode_header c word64_tag (2 : Nat) = some header ∧
                        ∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) (wordSem.state.locals t))) →
      ∃ (nf : word_loc α),
        ∃ (m' : word α → word_loc α),
          ∃ (locals' : spt (word_loc α)),
            ∃ (v : β),
              evaluate (WriteWord64_on_32 c header dest src1 src2, t) =
                  (none,
                    { t with locals := locals', store := FUPDATE (wordSem.state.store t) (NextFree, nf), memory := m' }) ∧
                memory_rel c be ts refs (sp - ((3 : Nat) : Nat)) (FUPDATE (wordSem.state.store t) (NextFree, nf)) m'
                    (wordSem.state.mdomain t)
                    (APPEND (join_env_locals (sptree.insert dest (dataSem.v.Word64 w) sl) locals') vars) ∧
                  (∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) locals')) ∧
                    IS_SOME (lookup (adjust_var dest) locals') ∧
                      lookup (0 : Nat) locals' = lookup (0 : Nat) (wordSem.state.locals t) := by
  rintro ⟨hm, hv, hv2, hs, hne, hne2, hsp, hd, hh, hl⟩
  have hw := data_to_word_assign_commonProof.memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have hg : good_dimindex α := Or.inl hd
  obtain ⟨a, curr, m, ha, hc, hslist, hmem⟩ :=
    data_to_word_memoryProof.memory_rel_Word64_alt c be ts refs sp _ _ _ [] _ w [Word (word_extract 63 32 w), Word (word_extract 31 0 w)] header
      ⟨hm, hg, by
        rw [data_to_word_memoryProof.Word64Rep, if_pos (by omega)]
        all_goals rfl, hsp, hh⟩
  have he := Aux.M19PartB.write2 c t src2 src1 dest header a curr _ _ m hw hs ha hc hv2 hne2 hv hne hslist
  exact Aux.M19PartB.install c be ts refs _ t sl vars dest _ _ m _ _ _ _ he hmem hl

/- HOL4: Num (ABS (&n)) = n ∧ Num (ABS (-&n)) = n -/
theorem Num_ABS_AND (n : Nat) : Num (ABS (int_of_num n)) = n ∧ Num (ABS (-int_of_num n)) = n := by
  have h : ABS (int_of_num n) = (n : Int) := by unfold ABS int_of_num; split <;> omega
  have g : ABS (-int_of_num n) = (n : Int) := by unfold ABS int_of_num; split <;> omega
  rw [h, g]
  exact ⟨Aux.M12PartD.Num_ofNat n, Aux.M12PartD.Num_ofNat n⟩

/- HOL4: memory_rel c be ts refs sp t.store t.memory t.mdomain (join_env_locals sl t.locals ++ vars) ∧
  get_var src1 t = SOME (Word w1) ∧ get_var src2 t = SOME (Word w2) ∧ shift_length c < dimindex (:α) ∧ w2 ≠ 0w ∧
  src1 ≠ 1 ∧ src2 ≠ 1 ∧ 2 < sp ∧ dimindex (:α) = 32 ∧ encode_header c 3 2 = SOME header ∧
  (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) t.locals)) ⇒
  ∃nf m' locals' v.
    evaluate (WriteWord64_on_32 c header dest src2 src1,t) =
    (NONE,t with <|store := t.store⟨NextFree ↦ nf⟩; memory := m'; locals := locals'|>) ∧
    memory_rel c be ts refs (sp − 3) t.store⟨NextFree ↦ nf⟩ m' t.mdomain
      (join_env_locals (insert dest (Number (&(w2n w2 * dimword (:α) + w2n w1))) sl) locals' ++ vars) ∧
    (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) locals')) ∧ IS_SOME (lookup (adjust_var dest) locals') ∧
    lookup 0 locals' = lookup 0 t.locals -/
theorem evaluate_WriteWord64_on_32_num {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (t : wordSem.state α γ ffi) (sl : spt v) (vars : List (v × word_loc α)) (src1 : Nat) (w1 : word α) (src2 : Nat) (w2 : word α) (header : Nat) (dest : Nat) :
    (memory_rel c be ts refs sp (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
          (APPEND (join_env_locals sl (wordSem.state.locals t)) vars) ∧
        get_var src1 t = some (Word w1) ∧
          get_var src2 t = some (Word w2) ∧
            shift_length c < dimindex α ∧
              ¬w2 = n2w (0 : Nat) ∧
                ¬src1 = (1 : Nat) ∧
                  ¬src2 = (1 : Nat) ∧
                    (2 : Nat) < sp ∧
                      dimindex α = (32 : Nat) ∧
                        encode_header c (3 : Nat) (2 : Nat) = some header ∧
                          ∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) (wordSem.state.locals t))) →
      ∃ (nf : word_loc α),
        ∃ (m' : word α → word_loc α),
          ∃ (locals' : spt (word_loc α)),
            ∃ (v : β),
              evaluate (WriteWord64_on_32 c header dest src2 src1, t) =
                  (none,
                    { t with locals := locals', store := FUPDATE (wordSem.state.store t) (NextFree, nf), memory := m' }) ∧
                memory_rel c be ts refs (sp - ((3 : Nat) : Nat)) (FUPDATE (wordSem.state.store t) (NextFree, nf)) m'
                    (wordSem.state.mdomain t)
                    (APPEND
                      (join_env_locals
                        (sptree.insert dest (dataSem.v.Number (int_of_num (w2n w2 * dimword α + w2n w1))) sl) locals')
                      vars) ∧
                  (∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) locals')) ∧
                    IS_SOME (lookup (adjust_var dest) locals') ∧
                      lookup (0 : Nat) locals' = lookup (0 : Nat) (wordSem.state.locals t) := by
  rintro ⟨hm, hv, hv2, hs, hn, hne, hne2, hsp, hd, hh, hl⟩
  have hw := data_to_word_assign_commonProof.memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have hg : good_dimindex α := Or.inl hd
  have hbig := Aux.M19PartB.big_two w1 w2 hn hd
  have digits := Aux.M19PartB.digits_two w1 w2 hn
  obtain ⟨a, curr, m, ha, hc, hslist, hmem⟩ :=
    data_to_word_memoryProof.IMP_memory_rel_bignum_alt c be ts refs sp _ _ _ [] _
      (int_of_num (w2n w2 * dimword α + w2n w1)) [w1, w2] False header
      ⟨hm, hg, hbig, by
        simp only [data_to_word_memoryProof.Bignum, i2mw, int_of_num, Int.natAbs_natCast, digits,
          show ¬ ((w2n w2 * dimword α + w2n w1 : Nat) : Int) < 0 by omega, eq_false]
        all_goals rfl, hsp, by rw [Aux.M19PartB.three hg]; exact hh⟩
  have he := Aux.M19PartB.write2 c t src1 src2 dest header a curr _ _ m hw hs ha hc hv hne hv2 hne2 hslist
  exact Aux.M19PartB.install c be ts refs _ t sl vars dest _ _ m _ _ _ _ he hmem hl

/- HOL4: memory_rel c be ts refs sp t.store t.memory t.mdomain (join_env_locals sl t.locals ++ vars) ∧
  get_var src t = SOME (Word w) ∧ shift_length c < dimindex (:α) ∧ src ≠ 1 ∧ 1 < sp ∧ dimindex (:α) = 32 ∧
  encode_header c 3 1 = SOME header ∧ ¬small_int (dimindex (:α)) (&w2n w) ∧
  (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) t.locals)) ⇒
  ∃nf m' locals' v.
    evaluate (WriteWord32_on_32 c header dest src,t) =
    (NONE,t with <|store := t.store⟨NextFree ↦ nf⟩; memory := m'; locals := locals'|>) ∧
    memory_rel c be ts refs (sp − 2) t.store⟨NextFree ↦ nf⟩ m' t.mdomain
      (join_env_locals (insert dest (Number (&w2n w)) sl) locals' ++ vars) ∧
    (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) locals')) ∧ IS_SOME (lookup (adjust_var dest) locals') ∧
    lookup 0 locals' = lookup 0 t.locals -/
theorem evaluate_WriteWord32_bignum {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (t : wordSem.state α γ ffi) (sl : spt v) (vars : List (v × word_loc α)) (src : Nat) (w : word α) (header : Nat) (dest : Nat) :
    (memory_rel c be ts refs sp (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
          (APPEND (join_env_locals sl (wordSem.state.locals t)) vars) ∧
        get_var src t = some (Word w) ∧
          shift_length c < dimindex α ∧
            ¬src = (1 : Nat) ∧
              (1 : Nat) < sp ∧
                dimindex α = (32 : Nat) ∧
                  encode_header c (3 : Nat) (1 : Nat) = some header ∧
                    ¬small_int (dimindex α) (int_of_num (w2n w)) ∧
                      ∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) (wordSem.state.locals t))) →
      ∃ (nf : word_loc α),
        ∃ (m' : word α → word_loc α),
          ∃ (locals' : spt (word_loc α)),
            ∃ (v : β),
              evaluate (WriteWord32_on_32 c header dest src, t) =
                  (none,
                    { t with locals := locals', store := FUPDATE (wordSem.state.store t) (NextFree, nf), memory := m' }) ∧
                memory_rel c be ts refs (sp - ((2 : Nat) : Nat)) (FUPDATE (wordSem.state.store t) (NextFree, nf)) m'
                    (wordSem.state.mdomain t)
                    (APPEND (join_env_locals (sptree.insert dest (dataSem.v.Number (int_of_num (w2n w))) sl) locals')
                      vars) ∧
                  (∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) locals')) ∧
                    IS_SOME (lookup (adjust_var dest) locals') ∧
                      lookup (0 : Nat) locals' = lookup (0 : Nat) (wordSem.state.locals t) := by
  rintro ⟨hm, hv, hs, hne, hsp, hd, hh, hbig, hl⟩
  have hw := data_to_word_assign_commonProof.memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have hg : good_dimindex α := Or.inl hd
  have hn := Aux.M19PartB.big_one w hbig hg
  have digits := Aux.M19PartB.digits_one w hn
  obtain ⟨a, curr, m, ha, hc, hslist, hmem⟩ :=
    data_to_word_memoryProof.IMP_memory_rel_bignum_alt c be ts refs sp _ _ _ [] _
      (int_of_num (w2n w)) [w] False header
      ⟨hm, hg, hbig, by
        simp only [data_to_word_memoryProof.Bignum, i2mw, int_of_num, Int.natAbs_natCast, digits,
          show ¬ ((w2n w : Nat) : Int) < 0 by omega, eq_false]
        all_goals rfl, hsp, by rw [Aux.M19PartB.three hg]; exact hh⟩
  have he := Aux.M19PartB.write1 c t src dest header a curr _ m hw hs ha hc hv hne hslist
  exact Aux.M19PartB.install c be ts refs _ t sl vars dest _ _ m _ _ _ _ he hmem hl

/- HOL4: memory_rel c be ts refs sp t.store t.memory t.mdomain (join_env_locals sl t.locals ++ vars) ∧
  get_var src t = SOME (Word w) ∧ shift_length c < dimindex (:α) ∧ src ≠ 1 ∧ 1 < sp ∧ dimindex (:α) = 64 ∧
  encode_header c 3 1 = SOME header ∧ ¬small_int (dimindex (:α)) (&w2n w) ∧
  (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) t.locals)) ⇒
  ∃nf m' locals' v.
    evaluate (WriteWord64 c header dest src,t) =
    (NONE,t with <|store := t.store⟨NextFree ↦ nf⟩; memory := m'; locals := locals'|>) ∧
    memory_rel c be ts refs (sp − 2) t.store⟨NextFree ↦ nf⟩ m' t.mdomain
      (join_env_locals (insert dest (Number (&w2n w)) sl) locals' ++ vars) ∧
    (∀n. IS_SOME (lookup n sl) ⇒ IS_SOME (lookup (adjust_var n) locals')) ∧ IS_SOME (lookup (adjust_var dest) locals') ∧
    lookup 0 locals' = lookup 0 t.locals -/
theorem evaluate_WriteWord64_bignum {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (t : wordSem.state α γ ffi) (sl : spt v) (vars : List (v × word_loc α)) (src : Nat) (w : word α) (header : Nat) (dest : Nat) :
    (memory_rel c be ts refs sp (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
          (APPEND (join_env_locals sl (wordSem.state.locals t)) vars) ∧
        get_var src t = some (Word w) ∧
          shift_length c < dimindex α ∧
            ¬src = (1 : Nat) ∧
              (1 : Nat) < sp ∧
                dimindex α = (64 : Nat) ∧
                  encode_header c (3 : Nat) (1 : Nat) = some header ∧
                    ¬small_int (dimindex α) (int_of_num (w2n w)) ∧
                      ∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) (wordSem.state.locals t))) →
      ∃ (nf : word_loc α),
        ∃ (m' : word α → word_loc α),
          ∃ (locals' : spt (word_loc α)),
            ∃ (v : β),
              evaluate (WriteWord64 c header dest src, t) =
                  (none,
                    { t with locals := locals', store := FUPDATE (wordSem.state.store t) (NextFree, nf), memory := m' }) ∧
                memory_rel c be ts refs (sp - ((2 : Nat) : Nat)) (FUPDATE (wordSem.state.store t) (NextFree, nf)) m'
                    (wordSem.state.mdomain t)
                    (APPEND (join_env_locals (sptree.insert dest (dataSem.v.Number (int_of_num (w2n w))) sl) locals')
                      vars) ∧
                  (∀ (n : Nat), IS_SOME (lookup n sl) → IS_SOME (lookup (adjust_var n) locals')) ∧
                    IS_SOME (lookup (adjust_var dest) locals') ∧
                      lookup (0 : Nat) locals' = lookup (0 : Nat) (wordSem.state.locals t) := by
  rintro ⟨hm, hv, hs, hne, hsp, hd, hh, hbig, hl⟩
  have hw := data_to_word_assign_commonProof.memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have hg : good_dimindex α := Or.inr hd
  have hn := Aux.M19PartB.big_one w hbig hg
  have digits := Aux.M19PartB.digits_one w hn
  obtain ⟨a, curr, m, ha, hc, hslist, hmem⟩ :=
    data_to_word_memoryProof.IMP_memory_rel_bignum_alt c be ts refs sp _ _ _ [] _
      (int_of_num (w2n w)) [w] False header
      ⟨hm, hg, hbig, by
        simp only [data_to_word_memoryProof.Bignum, i2mw, int_of_num, Int.natAbs_natCast, digits,
          show ¬ ((w2n w : Nat) : Int) < 0 by omega, eq_false]
        all_goals rfl, hsp, by rw [Aux.M19PartB.three hg]; exact hh⟩
  have he := Aux.M19PartB.write1 c t src dest header a curr _ m hw hs ha hc hv hne hslist
  exact Aux.M19PartB.install c be ts refs _ t sl vars dest _ _ m _ _ _ _ he hmem hl

/- HOL4: memory_rel c be ts refs sp t.store t.memory t.mdomain ((Number i,v)::vars) ∧ ¬small_int (dimindex (:α)) i ∧
  good_dimindex (:α) ∧ shift_length c < dimindex (:α) ∧ get_var src t = SOME v ∧ header ≠ w1 ⇒
  ∃h junk.
    evaluate (LoadBignum c header w1 src,t) =
    (NONE,set_vars [w1; header; w1] [Word (n2w (Num (ABS i))); Word h; junk] t) ∧ (16w && h = 0w ⇔ 0 ≤ i) -/
theorem evaluate_LoadBignum {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (c : config) (be : Prop) (ts : Nat) (refs : spt (ref v)) (sp : Nat) (t : wordSem.state α γ ffi) (i : Int) (v : word_loc α) (vars : List (dataSem.v × word_loc α)) (src : Nat) (header : Nat) (w1 : Nat) :
    memory_rel c be ts refs sp (wordSem.state.store t) (wordSem.state.memory t) (wordSem.state.mdomain t)
          ((dataSem.v.Number i, v) :: vars) ∧
        ¬small_int (dimindex α) i ∧
          good_dimindex α ∧ shift_length c < dimindex α ∧ get_var src t = some v ∧ ¬header = w1 →
      ∃ h junk,
        evaluate (LoadBignum c header w1 src, t) =
            (none, set_vars [w1, header, w1] [Word (n2w (Num (ABS i))), Word h, junk] t) ∧
          (word_and (n2w 16) h = n2w 0) = (int_of_num 0 ≤ i) := by
  rintro ⟨hm, hn, hg, hs, hv, hne⟩
  obtain ⟨ptr, head, addr, _, rfl, _, hr, hd, hh, _, hdm, he, sign⟩ :=
    data_to_word_memoryProof.memory_rel_Number_bignum_IMP (β := Unit) _ _ _ _ _ _ _ _ _ _ _ ⟨hm, hn, hg⟩
  have hw := data_to_word_assign_commonProof.memory_rel_arch_width _ _ _ _ _ _ _ _ _ hm
  have ha := data_to_word_assign_commonProof.get_real_addr_lemma c src t _ _ ⟨hs, hg, hw, hv, hr⟩
  have hb := data_to_word_assign_commonProof.arch_bytes_word c hw
  have hi (k : Nat) : (i2w (Int.ofNat k) : word α) = n2w k := by
    change i2w (k : Int) = _
    rw [i2w, if_neg (by omega), Aux.M12PartD.Num_ofNat]
  have hz (z : word α) : word_add z (n2w 0) = z := BitVec.add_zero z
  refine ⟨head, Word addr, ?_, by rw [word_and, BitVec.and_comm]; exact sign⟩
  unfold IN at hd hdm
  unfold LoadBignum
  simp only [list_Seq, evaluate, word_exp, List.map_cons, List.map_nil, ha, hi, hb, wordSem.the_words,
    wordSem.word_op, List.foldr_cons, List.foldr_nil, hz, Option.map_some, wordSem.mem_load, if_pos hd,
    if_pos hdm, he, hh, wordSem.fix_clock, Nat.min_self, wordSem.set_var, wordSem.set_vars,
    sptree.alist_insert, get_var, Aux.lookup_insert, Ne.symm hne, hne, ↓reduceIte]

/- HOL4: consume_space a x = SOME s ⇒ x.stack_max = s.stack_max -/
theorem consume_space_stack_max {α β : Type} [Nonempty α] [Nonempty β] (a : Nat) (x : dataSem.state α β) (s : dataSem.state α β) :
    consume_space a x = some s → dataSem.state.stack_max x = dataSem.state.stack_max s := by
  unfold consume_space
  split
  · simp
  · intro h
    cases h
    rfl

/- HOL4: good_dimindex (:α) ∧ arch_width_bits c.arch_width = dimindex (:α) ∧ c.len_size + 9 < dimindex (:α) ∧ 1 < c.len_size ∧ n ≤ 2 ⇒
  encode_header c word64_tag n ≠ NONE -/
theorem encode_header_word64_tag_NOT_NONE {α : Type} [Nonempty α] (c : config) (n : Nat) :
    good_dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
          data_to_word.recordtype.config.seldef.len_size c + 9 < dimindex α ∧
            1 < data_to_word.recordtype.config.seldef.len_size c ∧ n ≤ 2 →
      ¬encode_header c word64_tag n = none := by
  rintro ⟨_, hw, hb, hl, hn⟩
  unfold data_to_word.recordtype.config.seldef.len_size at hb hl
  unfold encode_header word64_tag
  rw [hw]
  rw [if_pos]
  · simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le (show 11 < 2^4 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    · have h : 2^8 ≤ 2^dimindex α := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h : 2^2 ≤ 2^(dimindex α - 4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ _ from hl)
      omega

/- HOL4: (∃b. op = WordOp (WordFromWord b)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordFromWord {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ b, op = WordOp (WordFromWord b)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨b,rfl⟩ ⟨hr, hn, hc, hv, _, hd⟩
  obtain ⟨rfl,happ,hsp,ha,hsafe⟩ := Aux.M19PartB.prepare hn hc hd (k := if b then 0 else 3) rfl
  rcases Aux.M19PartB.inv_word happ with ⟨w,hb,rfl,rfl⟩ | ⟨w,hb,rfl,rfl⟩
  · obtain ⟨a,rfl,h1⟩ := Aux.M19PartB.one_arg (s := s) hv
    rw [if_pos hb] at ha
    exact Aux.M19PartB.to_byte l a w hb hr ha h1
  · obtain ⟨a,rfl,h1⟩ := Aux.M19PartB.one_arg (s := s) hv
    rw [if_neg hb] at ha hsp
    exact Aux.M19PartB.from_byte l a w hb hr ha hsp hsafe h1

/- HOL4: op = WordOp WordToInt ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordToInt {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = WordOp WordToInt →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro rfl ⟨hr, hn, hc, hv, _, hd⟩
  obtain ⟨rfl,happ,hsp,ha,hsafe⟩ := Aux.M19PartB.prepare hn hc hd (k := 3) rfl
  obtain ⟨w,rfl,rfl⟩ := Aux.M19PartB.inv_to happ
  obtain ⟨a,rfl,h1⟩ := Aux.M19PartB.one_arg (s := s) hv
  exact Aux.M19PartB.to_int l a w hr ha hsp hsafe h1

/- HOL4: LENGTH (n2mw n) = 1 ⇔ n ≠ 0 ∧ n < dimword (:α) -/
theorem LENGTH_n2mw_1 {α : Type} [Nonempty α] (n : Nat) :
    (LENGTH (n2mw n : List (word α)) = 1) = (¬n = 0 ∧ n < dimword α) := by
  have hp : 0 < dimword α := Nat.two_pow_pos _
  rw [n2mw]
  split
  · simp_all [LENGTH]
  · simp_all [LENGTH, Aux.M12PartD.g_n2mw_nil, Nat.div_eq_zero_iff_lt hp]

/- HOL4: kk < B * B ∧ 0 < B ⇒ B * (kk DIV B) ≤ B * B − B -/
theorem WordFromInt_DIV_LEMMA (kk : Nat) (B : Nat) : kk < B * B ∧ 0 < B → B * (kk / B) ≤ B * B - B := by
  rintro ⟨h, hb⟩
  have hq := (Nat.div_lt_iff_lt_mul hb).mpr h
  simpa [Nat.mul_sub] using Nat.mul_le_mul_left B (show kk / B ≤ B - 1 by omega)

/- HOL4: (∀n. n < 32 ⇒ P n) ⇔
  P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ P 10 ∧ P 11 ∧ P 12 ∧ P 13 ∧ P 14 ∧ P 15 ∧ P 16 ∧ P 17 ∧ P 18 ∧ P 19 ∧ P 20 ∧ P 21 ∧ P 22 ∧ P 23 ∧
  P 24 ∧ P 25 ∧ P 26 ∧ P 27 ∧ P 28 ∧ P 29 ∧ P 30 ∧ P 31 -/
theorem explode_less_32 (P : Nat → Prop) :
    (∀ (n : Nat), n < 32 → P n) =
      (P 0 ∧
        P 1 ∧
          P 2 ∧
            P 3 ∧
              P 4 ∧
                P 5 ∧
                  P 6 ∧
                    P 7 ∧
                      P 8 ∧
                        P 9 ∧
                          P 10 ∧
                            P 11 ∧
                              P 12 ∧
                                P 13 ∧
                                  P 14 ∧
                                    P 15 ∧
                                      P 16 ∧
                                        P 17 ∧
                                          P 18 ∧
                                            P 19 ∧
                                              P 20 ∧
                                                P 21 ∧
                                                  P 22 ∧ P 23 ∧ P 24 ∧ P 25 ∧ P 26 ∧ P 27 ∧ P 28 ∧ P 29 ∧ P 30 ∧ P 31) := by
  apply propext
  constructor
  · intro h
    repeat' first | constructor | exact h _ (by decide)
  · intro h n hn
    have he : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩ := h
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/- HOL4: ∀k n. n < 2 ** k ⇒ ¬BIT k n -/
theorem LESS_IMP_NOT_BIT (k : Nat) (n : Nat) : n < 2 ^ k → ¬BIT k n := by
  intro h
  simp [BIT, Nat.div_eq_of_lt h]

/- HOL4: Smallnum i = if i < 0 then (0w − n2w (Num (-i))) ≪ 1 else n2w (Num i) ≪ 1 -/
theorem Smallnum_alt {α : Type} [Nonempty α] (i : Int) :
    (Smallnum i : word α) =
      if i < int_of_num 0 then word_lsl (word_sub (n2w 0) (n2w (Num (-i)))) 1 else word_lsl (n2w (Num i)) 1 := by
  have mul (j : Int) (hj : 0 ≤ j) :
      Num (int_of_num 2 * j) = 2 * Num j := by
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    change Num ((2 : Nat) * (u : Int)) = _
    rw [← Int.natCast_mul, Aux.M12PartD.Num_ofNat, Aux.M12PartD.Num_ofNat]
  have hp : BitVec.twoPow (dimindex α) 1 = BitVec.ofNat (dimindex α) 2 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.twoPow, Nat.shiftLeft_eq]
  unfold Smallnum int_of_num
  split
  · rename_i h
    rw [Int.natCast_zero, Int.zero_sub, mul _ (by omega), Nat.mul_comm]
    simp only [word_lsl, word_sub, n2w, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, hp, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_mul]
    all_goals rfl
  · rename_i h
    rw [mul _ (by omega), Nat.mul_comm]
    simp only [word_lsl, n2w, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, hp, BitVec.sub_eq_add_neg, BitVec.zero_add, BitVec.neg_mul]
    all_goals rfl

/- HOL4: BIT n (2 ** k − i) ⇔ if n < k ∧ i < 2 ** k ∧ i ≠ 0 then BIT n (2 ** (MAX n i + 1) − i) else BIT n (2 ** k − i) -/
theorem BIT_lemma (n : Nat) (k : Nat) (i : Nat) :
    BIT n (2 ^ k - i) = if n < k ∧ i < 2 ^ k ∧ ¬i = 0 then BIT n (2 ^ (MAX n i + 1) - i) else BIT n (2 ^ k - i) := by
  split
  · rename_i h
    have aux (d : Nat) (hd : n < d) (hi : i ≤ 2 ^ d) :
        BIT n (2 ^ d - i) = BIT n ((i * (2 ^ n * 2)) - i) := by
      have dv : 2^n * 2 ∣ 2^d := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow _ hd
      have hp : 0 < 2 ^ n * 2 := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
      have ge : i ≤ i * (2^n * 2) := Nat.le_mul_of_pos_right _ hp
      have eq : (2^d - i) % (2^n * 2) = (i * (2^n * 2) - i) % (2^n * 2) := by
        rw [← Nat.add_mul_mod_self_left (2^d - i) (2^n * 2) i]
        rw [show 2^d - i + (2^n * 2) * i = i * (2^n * 2) - i + 2^d by rw [Nat.mul_comm _ i]; omega]
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, Nat.add_zero, Nat.mod_mod]
      unfold BIT
      rw [← Nat.mod_mul_left_div_self, ← Nat.mod_mul_left_div_self (i * _ - i), Nat.mul_comm 2 (2^n), eq]
    rw [aux k h.1 (Nat.le_of_lt h.2.1), aux (MAX n i + 1) (by unfold MAX; split <;> omega)
      (Nat.le_trans (m := MAX n i + 1) (by unfold MAX; split <;> omega) (Nat.le_of_lt (Nat.lt_two_pow_self)))]
  · rfl

/- HOL4: BIT m (2 ** k − n) ⇔ if n ≠ 0 ∧ n ≤ 2 ** m ∧ m < k then T else BIT m (2 ** k − n) -/
theorem BIT_Lemma2 (m : Nat) (k : Nat) (n : Nat) :
    BIT m (2 ^ k - n) = if ¬n = 0 ∧ n ≤ 2 ^ m ∧ m < k then True else BIT m (2 ^ k - n) := by
  split
  · rename_i h
    obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 (show m+1 ≤ k from h.2.2)
    rw [Nat.pow_succ] at hd
    have hp := Nat.two_pow_pos k
    cases d with
    | zero => simp_all
    | succ d =>
      rw [hd, Nat.mul_succ, Nat.mul_assoc, show 2^m * (2*d) + 2^m * 2 - n =
        (2^m - n) + 2^m * (2*d + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.mul_two]; omega]
      simp [BIT, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
        Nat.div_eq_of_lt (show 2^m - n < 2^m by omega)]
  · rfl

/- HOL4: op = WordOp WordFromInt ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordFromInt {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    op = WordOp WordFromInt →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro rfl ⟨hr, hn, hc, hv, _, hd⟩
  obtain ⟨rfl,happ,hsp,ha,hsafe⟩ := Aux.M19PartB.prepare hn hc hd (k := 3) rfl
  obtain ⟨w,rfl,rfl⟩ := Aux.M19PartB.inv_from happ
  obtain ⟨a,rfl,h1⟩ := Aux.M19PartB.one_arg (s := s) hv
  exact Aux.M19PartB.from_int l a w hr ha hsp hsafe h1

/- HOL4: (∃ws test. op = WordOp (WordTest ws test)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordTest {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ ws test, op = WordOp (WordTest ws test)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨sz,test,rfl⟩ ⟨hr, hn, hc, hv, _, hd⟩
  obtain ⟨rfl, happ, hsp, ha, hsafe⟩ := Aux.M19PartB.prepare hn hc hd (k := 0) (by simp [data_space.op_space_req])
  obtain ⟨i,j,hi,hj,rfl,ht⟩ := Aux.M19PartB.inv_test happ
  obtain ⟨a, b, rfl, h1, h2⟩ := Aux.M19PartB.two_args (s := s) hv
  exact Aux.M19PartB.test_result test a b i j l hr ha hi hj h1 h2 ht

/- HOL4: word_exp (set_var v (Word w) t) (ShiftVar (dimindex (:α)) sow v n) =
  OPTION_MAP Word (case sow of Lsl => SOME (w ≪ n) | Lsr => SOME (w ⋙ n) | Asr => SOME (w ≫ n) | Ror => SOME (w ⇄ n)) -/
theorem word_exp_set_var_ShiftVar {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (v : Nat) (w : word α) (t : wordSem.state α β γ) (sow : shift) (n : Nat) :
    word_exp (wordSem.set_var v (Word w) t) (ShiftVar (dimindex α) sow v n) =
      OPTION_MAP Word
        (match sow with
        | .Lsl => some (word_lsl w n)
        | .Lsr => some (word_lsr w n)
        | .Asr => some (word_asr w n)
        | .Ror => some (word_ror w n)) := by
  rw [data_to_word_assign_commonProof.word_exp_set_var_ShiftVar_lemma]
  simp only [wordSem.set_var, Aux.lookup_insert_same]
  cases sow <;> rfl

/- HOL4: (∃opw. op = WordOp (WordOpw W8 opw)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordOpW8 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ opw, op = WordOp (WordOpw W8 opw)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨o,rfl⟩ ⟨hr, hn, hc, hv, _, hd⟩
  obtain ⟨rfl, happ, hsp, ha, hsafe⟩ := Aux.M19PartB.prepare hn hc hd (k := 0) (by simp [data_space.op_space_req])
  obtain ⟨u, w, rfl, rfl⟩ := Aux.M19PartB.inv_op8 happ
  obtain ⟨a, b, rfl, h1, h2⟩ := Aux.M19PartB.two_args (s := s) hv
  obtain ⟨hg,_,hw,_⟩ := Aux.M19PartB.get_mem hr
  exact Aux.M19PartB.op8_run c l a b u w o hr ha hg hw
    (Aux.M19PartB.get_small hr h1 (Aux.M19PartB.byte_bound u))
    (Aux.M19PartB.get_small hr h2 (Aux.M19PartB.byte_bound w))

/- HOL4: mw2n [w1; w2] = n ⇒ w2 = n2w (n DIV dimword (:α)) ∧ w1 = n2w n -/
theorem mw2n_2_IMP {α : Type} [Nonempty α] (w1 : word α) (w2 : word α) (n : Nat) :
    mw2n [w1, w2] = n → w2 = n2w (n / dimword α) ∧ w1 = n2w n := by
  rintro rfl
  have h : w2n w1 < dimword α := w1.isLt
  simp only [mw2n, Nat.mul_zero, Nat.add_zero, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h),
    Nat.div_eq_of_lt h, Nat.zero_add]
  constructor
  · simp [n2w, w2n]
  · apply BitVec.eq_of_toNat_eq
    simp [n2w, w2n, dimword]

/- HOL4: Abbrev (x2 = (63 >< 32) (n2w n)) ∧ Abbrev (x1 = (31 >< 0) (n2w n)) ∧ n < dimword (:64) ∧ dimindex (:α) = 32 ⇒
  mw2n [x1; x2] = n -/
theorem IMP_mw2n_2 {α : Type} [Nonempty α] (x2 : word α) (n : Nat) (x1 : word α) :
    Abbrev (x2 = word_extract 63 32 (n2w n : word (Fin 64))) ∧
        Abbrev (x1 = word_extract 31 0 (n2w n : word (Fin 64))) ∧ n < dimword (Fin 64) ∧ dimindex α = 32 →
      mw2n [x1, x2] = n := by
  unfold Abbrev
  rintro ⟨rfl, rfl, hn, hd⟩
  unfold dimword at hn
  simp only [mw2n, word_extract, word_bits, w2w, w2n, n2w, BitVec.toNat_ofNat, BITS,
    dimword, hd, Aux.dimindex_64, Nat.add_zero, Nat.mul_zero, Nat.div_one, Nat.mod_mod]
  rw [Aux.dimindex_64] at hn
  omega

/- HOL4: ∀l. dimindex (:α) = 32 ⇒
      ∃w27 w29.
        evaluate
          (WordOp64_on_32 opw,
           t with
           locals :=
             insert 23 (Word ((31 >< 0) c''))
               (insert 21 (Word ((63 >< 32) c'')) (insert 13 (Word ((31 >< 0) c')) (insert 11 (Word ((63 >< 32) c')) l)))) =
        (NONE,
         t with
         locals :=
           insert 31 (Word ((63 >< 32) (opw_lookup opw c' c'')))
             (insert 33 (Word ((31 >< 0) (opw_lookup opw c' c'')))
                (insert 27 w27
                   (insert 29 w29
                      (insert 23 (Word ((31 >< 0) c''))
                         (insert 21 (Word ((63 >< 32) c''))
                            (insert 13 (Word ((31 >< 0) c')) (insert 11 (Word ((63 >< 32) c')) l)))))))) -/
theorem evaluate_WordOp64_on_32 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (opw : backend_common.opw) (c'' : word (Fin 64)) (c' : word (Fin 64)) (t : wordSem.state α γ ffi) (l : spt (word_loc α)) :
    dimindex α = 32 →
      ∃ w27 w29,
        evaluate
            (WordOp64_on_32 opw,
              { t with
                locals :=
                  sptree.insert 23 (Word (word_extract 31 0 c''))
                    (sptree.insert 21 (Word (word_extract 63 32 c''))
                      (sptree.insert 13 (Word (word_extract 31 0 c'))
                        (sptree.insert 11 (Word (word_extract 63 32 c')) l))) }) =
          (none,
            { t with
              locals :=
                sptree.insert 31 (Word (word_extract 63 32 (opw_lookup opw c' c'')))
                  (sptree.insert 33 (Word (word_extract 31 0 (opw_lookup opw c' c'')))
                    (sptree.insert 27 w27
                      (sptree.insert 29 w29
                        (sptree.insert 23 (Word (word_extract 31 0 c''))
                          (sptree.insert 21 (Word (word_extract 63 32 c''))
                            (sptree.insert 13 (Word (word_extract 31 0 c'))
                              (sptree.insert 11 (Word (word_extract 63 32 c')) l))))))) }) := by
  intro hd
  apply Aux.M19PartB.run_op
    { t with
      locals := sptree.insert 23 (Word (word_extract 31 0 c''))
        (sptree.insert 21 (Word (word_extract 63 32 c''))
          (sptree.insert 13 (Word (word_extract 31 0 c'))
            (sptree.insert 11 (Word (word_extract 63 32 c')) l))) }
    c' c'' opw hd <;> simp [Aux.lookup_insert, Aux.M19PartB.lo, Aux.M19PartB.hi]

/- HOL4: arch_width_bits c.arch_width = dimindex (:α) ∧ dimindex (:α) = 32 ∧ 1 < c.len_size ∧ 3 < 30 − c.len_size ⇒
  encode_header c word64_tag 2 ≠ NONE -/
theorem IMP_encode_header_NOT_NONE {α : Type} [Nonempty α] (c : config) :
    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) = dimindex α ∧
        dimindex α = 32 ∧
          1 < data_to_word.recordtype.config.seldef.len_size c ∧
            3 < 30 - data_to_word.recordtype.config.seldef.len_size c →
      ¬encode_header c word64_tag 2 = none := by
  rintro ⟨hw, hd, hl, hb⟩
  unfold data_to_word.recordtype.config.seldef.len_size at hb hl
  unfold encode_header word64_tag
  rw [hw]
  rw [if_pos]
  · simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le (show 11 < 2^4 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    · have h : 2^8 ≤ 2^dimindex α := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h : 2^2 ≤ 2^(dimindex α - 4) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ _ from hl)
      omega

/- HOL4: (∃opw. op = WordOp (WordOpw W64 opw)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordOpW64 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ opw, op = WordOp (WordOpw W64 opw)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨o,rfl⟩ ⟨hr, hn, hc, hv, _, hd⟩
  obtain ⟨rfl, happ, hsp, ha, hsafe⟩ := Aux.M19PartB.prepare hn hc hd (k := 3) (by simp [data_space.op_space_req])
  obtain ⟨u,w,rfl,rfl⟩ := Aux.M19PartB.inv_op64 happ
  obtain ⟨a, b, rfl, h1, h2⟩ := Aux.M19PartB.two_args (s := s) hv
  exact Aux.M19PartB.op_box o l a b u w hr ha hsp hsafe h1 h2

/- HOL4: (∃sh n. op = WordOp (WordShift W8 sh n)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordShiftW8 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ sh n, op = WordOp (WordShift W8 sh n)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨sh,m,rfl⟩ ⟨hr, hn, hc, hv, _, hd⟩
  obtain ⟨rfl, happ, hsp, ha, hsafe⟩ := Aux.M19PartB.prepare hn hc hd (k := 0) (by simp [data_space.op_space_req])
  obtain ⟨w, rfl, rfl⟩ := Aux.M19PartB.inv_shift happ
  obtain ⟨a, rfl, h1⟩ := Aux.M19PartB.one_arg (s := s) hv
  exact Aux.M19PartB.shift8_run c l a m w sh hr ha
    (Aux.M19PartB.get_small hr h1 (Aux.M19PartB.byte_bound w))

/- HOL4: ∀l. dimindex (:α) = 32 ⇒
      evaluate
        (WordShift64_on_32 sh n,t with locals := insert 13 (Word ((31 >< 0) c')) (insert 11 (Word ((63 >< 32) c')) l)) =
      (NONE,
       t with
       locals :=
         insert 31 (Word ((63 >< 32) (shift_lookup sh c' n)))
           (insert 33 (Word ((31 >< 0) (shift_lookup sh c' n)))
              (insert 13 (Word ((31 >< 0) c')) (insert 11 (Word ((63 >< 32) c')) l)))) -/
theorem evaluate_WordShift64_on_32 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (sh : shift) (n : Nat) (c' : word (Fin 64)) (t : wordSem.state α γ ffi) (l : spt (word_loc α)) :
    dimindex α = 32 →
      evaluate
          (WordShift64_on_32 sh n,
            { t with
              locals :=
                sptree.insert 13 (Word (word_extract 31 0 c')) (sptree.insert 11 (Word (word_extract 63 32 c')) l) }) =
        (none,
          { t with
            locals :=
              sptree.insert 31 (Word (word_extract 63 32 (shift_lookup sh c' n)))
                (sptree.insert 33 (Word (word_extract 31 0 (shift_lookup sh c' n)))
                  (sptree.insert 13 (Word (word_extract 31 0 c')) (sptree.insert 11 (Word (word_extract 63 32 c')) l))) }) := by
  intro hd
  exact Aux.M19PartB.run_shift
    { t with locals := sptree.insert 13 (Word (word_extract 31 0 c')) (sptree.insert 11 (Word (word_extract 63 32 c')) l) }
    c' sh n hd (by simp [Aux.lookup_insert, Aux.M19PartB.hi]) (by simp [Aux.lookup_insert, Aux.M19PartB.lo])

/- HOL4: (∃sh n. op = WordOp (WordShift W64 sh n)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordShiftW64 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ sh n, op = WordOp (WordShift W64 sh n)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨sh, m, rfl⟩ ⟨h,hn,hx,hg,_,ha⟩
  obtain ⟨hnone,heq⟩ := Aux.M19PartC.names hn hx
  subst names_opt x
  obtain ⟨hv,post,hs⟩ := Aux.M19PartC.prep (k := 3) rfl ha
  obtain ⟨a,rfl,rfl⟩ := Aux.M19PartC.inv_assign_WordShiftW64 sh m hv
  obtain ⟨i,rest0,rfl,ha,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  have hn := Aux.M19PartC.getNil (s := s) hg
  subst rest0
  change Aux.M19PartC.Done c l1 l2 s2 t locs dest (.Word64 (shift_lookup sh a m)) (evaluate ((data_to_word.assign_WordShiftW64 sh m c n l dest none i).1, t))
  have hw := Aux.M19PartC.width h
  have gd := Aux.M19PartC.good h
  rcases gd with d32|d64
  · cases hh : encode_header c word64_tag 2 with
    | none =>
      simp only [data_to_word.assign_WordShiftW64, hw, d32, if_pos (by decide : 32 < 64), hh]
      apply Aux.M19PartC.give h post
      intro safe
      have hl : 1 < c.len_size := by
        rw [← (Aux.M19PartC.limits h).1]
        exact hs safe
      obtain ⟨_,hx⟩ := Aux.M19PartC.header2 h d32 hl
      rw [hh] at hx
      contradiction
    | some header =>
      simp only [data_to_word.assign_WordShiftW64, hw, d32, if_pos (by decide : 32 < 64),
        hh, Nat.reduceEqDiff, ↓reduceIte, list_Seq]
      obtain ⟨x₁,e₁⟩ := Aux.M19PartC.read32 15 11 13 h ha d32 (by decide)
      erw [e₁]
      let u₁ := wordSem.set_var 13 (Word (word_extract 31 0 a)) (wordSem.set_var 11
        (Word (word_extract 63 32 a)) (wordSem.set_var 15 (Word x₁) t))
      have h₁ : state_rel c l1 l2 s u₁ none locs := by
        unfold u₁
        repeat' apply Aux.M19PartC.keep _ _ (by decide)
        exact h
      have ev := evaluate_WordShift64_on_32 sh m a t (sptree.insert 15 (Word x₁) t.locals) d32
      erw [Aux.M19PartC.evalS ev]
      let z := shift_lookup sh a m
      have h₃ := Aux.M19PartC.keep (i := 31) (Word (word_extract 63 32 z))
        (Aux.M19PartC.keep (i := 33) (Word (word_extract 31 0 z)) h₁ (by decide)) (by decide)
      exact Aux.M19PartC.finish32 h₃ post d32 hh
        (fun t' w => evaluate_WriteWord64_on_32 (β := Unit) c t'.be (THE s.tstamps)
        s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 33 w 31 header dest) (by decide) (by decide)
        (by simp [wordSem.set_var,get_var,Aux.lookup_insert]) (Aux.lookup_insert_same _ _ _)
  · obtain ⟨header,hh⟩ := Aux.M19PartC.header1 h d64
    simp only [data_to_word.assign_WordShiftW64, hw, d64, if_neg (by decide : ¬64 < 64),
      hh, Nat.reduceEqDiff, ↓reduceIte, list_Seq]
    rw [Aux.M19PartC.read64 3 h ha d64]
    let u₁ := wordSem.set_var 3 (Word (w2w a)) t
    have h₁ : state_rel c l1 l2 s u₁ none locs := Aux.M19PartC.keep _ h (by decide)
    have ev : word_exp u₁ (ShiftVar 64 sh 3 m) = some (Word (w2w (shift_lookup sh a m))) := by
      have hv := word_exp_set_var_ShiftVar 3 (w2w a) t sh m
      simp only [d64] at hv
      rw [Aux.M19PartC.castShift sh a m d64]
      cases sh <;> exact hv
    rw [Aux.M19PartC.evalSeqA ev]
    exact Aux.M19PartC.finish64 (Aux.M19PartC.keep (i := 3) (Word (w2w (shift_lookup sh a m))) h₁ (by decide)) post d64 hh
      (fun t' w => evaluate_WriteWord64 (β := Unit) c t'.be (THE s.tstamps)
        s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 3 w header dest) (by decide) (Aux.lookup_insert_same _ _ _)

/- HOL4: good_dimindex (:α) ⇒ Smallnum (&w2n w) = w2w w ≪ 1 -/
theorem Smallnum_w2n_word8 {α : Type} [Nonempty α] (w : word (Fin 8)) :
    good_dimindex α → (Smallnum (int_of_num (w2n w)) : word α) = word_lsl (w2w w) 1 := by
  intro h
  rw [Smallnum, if_neg (by unfold int_of_num; omega)]
  rw [show int_of_num 2 * int_of_num (w2n w) = ((2 * w2n w : Nat) : Int) by simp [int_of_num],
    Aux.M19PartC.num_nat]
  have hb := w.isLt
  simp only [Aux.M19PartC.d8] at hb
  apply BitVec.eq_of_toNat_eq
  rcases h with h|h <;> simp only [word_lsl, w2w, n2w, w2n, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, h] <;> omega

/- HOL4: w ≪ MIN n 8 = w ≪ n ∧ w ⋙ MIN n 8 = w ⋙ n ∧ w ≫ MIN n 8 = w ≫ n ∧ w ⇄ (n MOD 8) = w ⇄ n -/
theorem word8_shift_MIN (w : word (Fin 8)) (n : Nat) :
    word_lsl w (MIN n 8) = word_lsl w n ∧
      word_lsr w (MIN n 8) = word_lsr w n ∧ word_asr w (MIN n 8) = word_asr w n ∧ word_ror w (n % 8) = word_ror w n := by
  have hr := Aux.M19PartC.rorMod w n
  simp only [Aux.M19PartC.d8] at hr
  refine ⟨?_, ?_, ?_, hr⟩ <;> unfold MIN <;> split
  all_goals try rfl
  · exact (Aux.M19PartC.satL w (by rw [Aux.M19PartC.d8]; decide)).trans
      (Aux.M19PartC.satL w (by rw [Aux.M19PartC.d8]; omega)).symm
  · exact (Aux.M19PartC.satR w (by rw [Aux.M19PartC.d8]; decide)).trans
      (Aux.M19PartC.satR w (by rw [Aux.M19PartC.d8]; omega)).symm
  · exact Aux.M19PartC.asrSat w _ _ (by rw [Aux.M19PartC.d8]; decide) (by omega)

/- HOL4: c ≫ MIN n 63 = c ≫ n ∧ c ⇄ (n MOD 64) = c ⇄ n -/
theorem word64_shift_sat (c : word (Fin 64)) (n : Nat) :
    word_asr c (MIN n 63) = word_asr c n ∧ word_ror c (n % 64) = word_ror c n := by
  have hr := Aux.M19PartC.rorMod c n
  simp only [Aux.M19PartC.d64] at hr
  refine ⟨?_, hr⟩
  unfold MIN
  split
  · rfl
  · exact Aux.M19PartC.asrSat c _ _ (by rw [Aux.M19PartC.d64]; decide) (by omega)

/- HOL4: dimindex (:α) = 32 ⇒ w2n ((31 >< 0) n) = w2n n MOD 2 ** 32 ∧ ((63 >< 32) n = 0w ⇔ w2n n < 2 ** 32) -/
theorem word64_halves_w2n {α : Type} [Nonempty α] (n : word (Fin 64)) :
    dimindex α = 32 →
      w2n (word_extract 31 0 n : word α) = w2n n % (2 : Nat) ^ (32 : Nat) ∧
        ((word_extract 63 32 n : word α) = n2w 0) = (w2n n < (2 : Nat) ^ (32 : Nat)) := by
  intro h
  have hb := n.isLt
  simp only [Aux.M19PartC.d64] at hb
  simp only [word_extract, word_bits, w2w, w2n, n2w, BitVec.toNat_ofNat,
    BITS, h, Aux.M19PartC.d64, ← BitVec.toNat_inj]
  constructor
  · omega
  · apply propext; omega

/- HOL4: good_dimindex (:α) ∧ lookup v t.locals = SOME (Word (w2w w ≪ 1)) ∧ lookup r t.locals = SOME (Word (n2w k)) ∧
  (if sh = Ror then k < 8 else k ≤ 8) ⇒
  word_exp t (ShiftW8 (dimindex (:α)) sh (Var v) (Var r)) = SOME (Word (w2w (shift_lookup sh w k) ≪ 1)) -/
theorem word_exp_ShiftW8 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (v : Nat) (t : wordSem.state α γ ffi) (w : word (Fin 8)) (r : Nat) (k : Nat) (sh : shift) :
    (good_dimindex α ∧
        lookup v (wordSem.state.locals t) = some (Word (word_lsl (w2w w) 1)) ∧
          lookup r (wordSem.state.locals t) = some (Word (n2w k)) ∧ if sh = Ror then k < 8 else k ≤ 8) →
      word_exp t (ShiftW8 (dimindex α) sh (Var v) (Var r)) = some (Word (word_lsl (w2w (shift_lookup sh w k)) 1)) := by
  rintro ⟨hd,hv,hr,hk⟩
  have hm : 32 ≤ dimindex α ∧ dimindex α ≤ 64 := by rcases hd with hd|hd <;> omega
  have hb : 64 < 2^dimindex α := by rcases hd with hd|hd <;> rw [hd] <;> decide
  have h8 := Aux.M19PartC.d8
  have yes : ∀ {x y : Nat}, x < y → decide (x < y) = true := fun h => decide_eq_true h
  have no : ∀ {x y : Nat}, y ≤ x → decide (x < y) = false := fun h => decide_eq_false (Nat.not_lt.mpr h)
  have yesle : ∀ {x y : Nat}, x ≤ y → decide (x ≤ y) = true := fun h => decide_eq_true h
  have nole : ∀ {x y : Nat}, y < x → decide (x ≤ y) = false := fun h => decide_eq_false (Nat.not_le.mpr h)
  cases sh <;> simp only [reduceCtorEq, ↓reduceIte] at hk
  all_goals
    simp (disch := omega) only [ShiftW8, wordLang.ShiftN, word_exp, get_var, hv, hr, List.map,
      wordSem.the_words, Aux.M19PartC.wordSub, Aux.M19PartC.wordOr, Option.map, show (8 : Int) = Int.ofNat 8 from rfl,
      Aux.M19PartC.numI, Aux.M19PartC.numSub, Aux.M19PartC.numW, Aux.M19PartC.shOk, shift_lookup]
    apply congrArg some
    apply congrArg Word
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [word_lsl, word_lsr, word_asr, word_ror, word_or, Aux.M19PartC.bitsCast,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_rotateRight, h8]
  all_goals
    by_cases e : i < 1 <;> by_cases f : i < 9 <;> try omega
    all_goals
      try simp (disch := omega) only [yes, no, yesle, nole, Bool.and_false, BitVec.getLsbD_of_ge,
        Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.or_false,
        Bool.false_or, cond_true, cond_false, if_pos, if_neg, Nat.mod_eq_of_lt]
      try (congr 1 <;> omega)
  all_goals
    by_cases a : i ≤ k <;> by_cases b : i+k ≤ 8 <;> try omega
    all_goals
      try simp (disch := omega) only [yes, no, nole, Bool.and_false, BitVec.getLsbD_of_ge,
        Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.or_false,
        Bool.false_or, cond_true, cond_false, if_pos, if_neg, Nat.mod_eq_of_lt]
      try (congr 1 <;> omega)

/- HOL4: dimindex (:α) = 32 ∧ k < 32 ⇒
  (let
     hi = (63 >< 32) c;
     lo = (31 >< 0) c
   in
     (31 >< 0) (c ≪ k) = lo ≪ k ∧ (63 >< 32) (c ≪ k) = hi ≪ k ‖ lo ⋙ 1 ⋙ (31 − k) ∧
     (31 >< 0) (c ⋙ k) = lo ⋙ k ‖ hi ≪ 1 ≪ (31 − k) ∧ (63 >< 32) (c ⋙ k) = hi ⋙ k ∧
     (31 >< 0) (c ≫ k) = lo ⋙ k ‖ hi ≪ 1 ≪ (31 − k) ∧ (63 >< 32) (c ≫ k) = hi ≫ k ∧
     (31 >< 0) (c ⇄ k) = lo ⋙ k ‖ hi ≪ 1 ≪ (31 − k) ∧ (63 >< 32) (c ⇄ k) = hi ⋙ k ‖ lo ≪ 1 ≪ (31 − k)) -/
theorem shift64_on_32 {α : Type} [Nonempty α] (k : Nat) (c : word (Fin 64)) :
    dimindex α = 32 ∧ k < 32 →
      let hi := (word_extract 63 32 c : word α);
      let lo := (word_extract 31 0 c : word α);
      word_extract 31 0 (word_lsl c k) = word_lsl lo k ∧
        word_extract 63 32 (word_lsl c k) = word_or (word_lsl hi k) (word_lsr (word_lsr lo 1) ((31 : Nat) - k)) ∧
          word_extract 31 0 (word_lsr c k) = word_or (word_lsr lo k) (word_lsl (word_lsl hi 1) ((31 : Nat) - k)) ∧
            word_extract 63 32 (word_lsr c k) = word_lsr hi k ∧
              word_extract 31 0 (word_asr c k) = word_or (word_lsr lo k) (word_lsl (word_lsl hi 1) ((31 : Nat) - k)) ∧
                word_extract 63 32 (word_asr c k) = word_asr hi k ∧
                  word_extract 31 0 (word_ror c k) = word_or (word_lsr lo k) (word_lsl (word_lsl hi 1) ((31 : Nat) - k)) ∧
                    word_extract 63 32 (word_ror c k) =
                      word_or (word_lsr hi k) (word_lsl (word_lsl lo 1) ((31 : Nat) - k)) := by
  rintro ⟨d,hk⟩
  dsimp only
  have hd := Aux.M19PartC.d64
  have yes : ∀ {x y : Nat}, x < y → decide (x < y) = true := fun h => decide_eq_true h
  have no : ∀ {x y : Nat}, y ≤ x → decide (x < y) = false := fun h => decide_eq_false (Nat.not_lt.mpr h)
  have nole : ∀ {x y : Nat}, y < x → decide (x ≤ y) = false := fun h => decide_eq_false (Nat.not_le.mpr h)
  repeat' apply And.intro
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [d] at hi
    simp only [word_lsl, word_lsr, word_asr, word_ror, word_or,
      Aux.M19PartC.bitsExt, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_rotateRight, hd, d, Nat.mod_eq_of_lt (by omega : k < 64)]
  all_goals
    by_cases e : i < k <;> by_cases f : k + i < 32 <;>
      simp (disch := omega) only [yes, no, nole, Bool.and_false, BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or, cond_true, cond_false, ite_true, ite_false, if_pos, if_neg, Nat.add_zero] <;> try (congr 1 <;> omega)

/- HOL4: dimindex (:α) = 64 ⇒ w2w (shift_lookup sh c k) = shift_lookup sh (w2w c) k -/
theorem w2w_shift_lookup {α : Type} [Nonempty α] (sh : shift) (c : word (Fin 64)) (k : Nat) :
    dimindex α = 64 → (w2w (shift_lookup sh c k) : word α) = shift_lookup sh (w2w c) k := by
  intro h
  have he := h.trans Aux.M19PartC.d64.symm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases sh <;> simp only [shift_lookup, word_lsl, word_lsr, word_asr, word_ror,
    Aux.M19PartC.castSame he, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_rotateRight, he]

/- HOL4: insert k (Word x) l = insert k (Word y) l ⇔ x = y -/
theorem insert_Word_eq {α : Type} [Nonempty α] (k : Nat) (x : word α) (l : spt (word_loc α)) (y : word α) :
    (sptree.insert k (Word x) l = sptree.insert k (Word y) l) = (x = y) := by
  apply propext
  constructor
  · intro h
    have he := congrArg (lookup k) h
    simpa [Aux.lookup_insert] using he
  · rintro rfl
    rfl

/- HOL4: dimindex (:α) = 64 ∧ lookup 3 t.locals = SOME (Word c) ∧ lookup 5 t.locals = SOME (Word n) ⇒
  evaluate (WordShiftVar64 sh,t) = (NONE,set_var 3 (Word (shift_lookup sh c (w2n n))) t) -/
theorem evaluate_WordShiftVar64 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (t : wordSem.state α γ ffi) (c : word α) (n : word α) (sh : shift) :
    dimindex α = 64 ∧
        lookup 3 (wordSem.state.locals t) = some (Word c) ∧ lookup 5 (wordSem.state.locals t) = some (Word n) →
      evaluate (WordShiftVar64 sh, t) = (none, wordSem.set_var 3 (Word (shift_lookup sh c (w2n n))) t) := by
  rintro ⟨hd, hc, hn⟩
  have hb : 64 < 2^dimindex α := by rw [hd]; decide
  cases sh
  case Ror =>
    rw [WordShiftVar64]
    apply Aux.M19PartC.evalA
    have hm : word_and (n2w 63) n = n2w (w2n n % 64) := Aux.M19PartC.mask n 6 (by omega)
    have hs : w2n n % 64 < dimindex α := by omega
    have hr := Aux.M19PartC.rorMod c (w2n n)
    simp only [hd] at hr
    simp only [word_exp, get_var, hc, hn, List.map, wordSem.the_words, show (63 : Int) = Int.ofNat 63 from rfl, Aux.M19PartC.numI, Aux.M19PartC.wordAnd,
      hm, Option.map, Aux.M19PartC.numW (by omega : w2n n % 64 < 2^dimindex α), Aux.M19PartC.shOk _ _ hs,
      shift_lookup, word_ror, hr]
  all_goals
    rw [WordShiftVar64, show (64 : Int) = Int.ofNat 64 from rfl, Aux.M19PartC.evalIf hn hb]
    any_goals exact fun h => nomatch h
    by_cases hh : w2n n < 64
    · rw [if_pos hh]; exact Aux.M19PartC.evalSh _ hc hn (by omega)
    rw [if_neg hh]
  · simp only [reduceCtorEq, ↓reduceIte, shift_lookup, word_lsl, Aux.M19PartC.satL c (by omega : dimindex α ≤ w2n n)]
    exact Aux.M19PartC.evalC _ 0 _
  · simp only [reduceCtorEq, ↓reduceIte, shift_lookup, word_lsr, Aux.M19PartC.satR c (by omega : dimindex α ≤ w2n n)]
    exact Aux.M19PartC.evalC _ 0 _
  · simp only [↓reduceIte, wordLang.ShiftN]
    apply Aux.M19PartC.evalA
    simp only [word_exp, get_var, hc, Aux.M19PartC.numI, Aux.M19PartC.numW (by omega : 63 < 2^dimindex α),
      Aux.M19PartC.shOk _ _ (by omega : 63 < dimindex α), Option.map, shift_lookup, word_asr,
      Aux.M19PartC.asrSat c (w2n n) 63 (by omega) (by omega)]

/- HOL4: dimindex (:α) = 32 ⇒ 63w && (31 >< 0) n = n2w (w2n n MOD 64) -/
theorem lo_and_63 {α : Type} [Nonempty α] (n : word (Fin 64)) :
    dimindex α = 32 → (word_and (n2w 63) (word_extract 31 0 n) : word α) = n2w (w2n n % (64 : Nat)) := by
  intro h
  have hm := Aux.M19PartC.mask (word_extract 31 0 n : word α) 6 (by omega)
  rw [(word64_halves_w2n n h).1] at hm
  exact hm.trans (congrArg n2w (by omega))

/- HOL4: dimindex (:α) = 32 ∧ lookup 11 t.locals = SOME (Word ((63 >< 32) c)) ∧ lookup 13 t.locals = SOME (Word ((31 >< 0) c)) ∧
  lookup 21 t.locals = SOME (Word ((63 >< 32) n)) ∧ lookup 23 t.locals = SOME (Word ((31 >< 0) n)) ⇒
  ∃c1 k l.
    evaluate
      (if sh = Ror then Assign 23 (Op And [Var 23; Const 63])
       else
         Seq (If Equal 21 (Imm 0) Skip (Assign 23 (Const 64)))
           (If Lower 23 (Imm 64) Skip (list_Seq ((if sh = Asr then [] else [Assign 11 FALSE_CONST; Assign 13 FALSE_CONST]) ++ [Assign 23 (Const 63)]))),t) =
    (NONE,t with locals := l) ∧ k < 64 ∧ shift_lookup sh c1 k = shift_lookup sh c (w2n n) ∧ lookup 11 l = SOME (Word ((63 >< 32) c1)) ∧
    lookup 13 l = SOME (Word ((31 >< 0) c1)) ∧ lookup 23 l = SOME (Word (n2w k)) ∧ ∀v. EVEN v ⇒ lookup v l = lookup v t.locals -/
theorem evaluate_WordShiftVar64_on_32_count {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (t : wordSem.state α γ ffi) (c : word (Fin 64)) (n : word (Fin 64)) (sh : shift) :
    dimindex α = 32 ∧
        lookup 11 (wordSem.state.locals t) = some (Word (word_extract 63 32 c)) ∧
          lookup 13 (wordSem.state.locals t) = some (Word (word_extract 31 0 c)) ∧
            lookup 21 (wordSem.state.locals t) = some (Word (word_extract 63 32 n)) ∧
              lookup 23 (wordSem.state.locals t) = some (Word (word_extract 31 0 n)) →
      ∃ c1 k l,
        evaluate
              (if sh = Ror then Assign 23 (Op asm.And [Var 23, Const (int_of_num 63)])
                else
                  wordLang.Seq (If asm.Equal 21 (Imm (int_of_num 0)) Skip (Assign 23 (Const (int_of_num 64))))
                    (If Lower 23 (Imm (int_of_num 64)) Skip
                      (list_Seq
                        (APPEND
                          (if sh = Asr then [] else [Assign 11 (Const (int_of_num 0)), Assign 13 (Const (int_of_num 0))])
                          [Assign 23 (Const (int_of_num 63))]))),
                t) =
            (none, { t with locals := l }) ∧
          k < 64 ∧
            shift_lookup sh c1 k = shift_lookup sh c (w2n n) ∧
              lookup 11 l = some (Word (word_extract 63 32 c1)) ∧
                lookup 13 l = some (Word (word_extract 31 0 c1)) ∧
                  lookup 23 l = some (Word (n2w k)) ∧ ∀ (v : Nat), EVEN v → lookup v l = lookup v (wordSem.state.locals t) := by
  rintro ⟨hd, h11, h13, h21, h23⟩
  have hb : 64 < 2^dimindex α := by rw [hd]; decide
  obtain ⟨lo, hi⟩ := word64_halves_w2n n hd
  by_cases e : sh = Ror
  · rw [if_pos e]
    refine ⟨c, w2n n % 64, sptree.insert 23 (Word (n2w (w2n n % 64))) t.locals,
      ?_, by omega, ?_, ?_, ?_, Aux.lookup_insert_same _ _ _, ?_⟩
    · have h := Aux.M19PartC.evalMask h23 6 (by omega)
      rw [lo, show w2n n % 2^32 % 2^6 = w2n n % 64 by omega] at h
      exact h
    · subst sh; exact (word64_shift_sat c _).2
    · simp [Aux.lookup_insert, h11]
    · simp [Aux.lookup_insert, h13]
    · intro i he
      rw [Aux.EVEN_iff] at he
      exact Aux.lookup_insert_ne _ _ _ _ (by omega)
  rw [if_neg e]
  let p := If asm.Equal 21 (Imm (int_of_num 0)) Skip (Assign 23 (Const (int_of_num 64)))
  have phase : ∃ l k, evaluate (p,t) = (none, {t with locals := l}) ∧
      (k < 64 ↔ w2n n < 64) ∧ (k < 64 → k = w2n n) ∧
      lookup 11 l = some (Word (word_extract 63 32 c)) ∧
      lookup 13 l = some (Word (word_extract 31 0 c)) ∧ lookup 23 l = some (Word (n2w k)) ∧
      k < 2^dimindex α ∧ ∀ i, EVEN i → lookup i l = lookup i t.locals := by
    unfold p
    erw [Aux.M19PartC.evalEq h21]
    simp only [hi]
    split
    · refine ⟨t.locals, w2n n, Aux.M19PartC.evalSkip _, Iff.rfl, fun _ => rfl, h11, h13, ?_,
        by rw [hd]; omega, fun _ _ => rfl⟩
      rw [h23]
      have hw : word_extract 31 0 n = (n2w (w2n n) : word α) := by
        apply BitVec.eq_of_toNat_eq
        exact lo.trans (by simp only [n2w, BitVec.toNat_ofNat, hd])
      rw [hw]
    · refine ⟨sptree.insert 23 (Word (n2w 64)) t.locals, 64, Aux.M19PartC.evalC _ _ _, by omega,
        by omega, ?_, ?_, Aux.lookup_insert_same _ _ _, hb, ?_⟩
      · simp [Aux.lookup_insert, h11]
      · simp [Aux.lookup_insert, h13]
      · intro i he
        rw [Aux.EVEN_iff] at he
        exact Aux.lookup_insert_ne _ _ _ _ (by omega)
  obtain ⟨l,k,hp,hk,hkn,ha,hb',hc,hd',he⟩ := phase
  rw [Aux.M19PartC.evalS hp]
  let u := {t with locals := l}
  erw [Aux.M19PartC.evalIf (t := u) (k := 64) hc hb, Aux.M19PartC.numW hd']
  split
  · rename_i h
    exact ⟨c,k,l,Aux.M19PartC.evalSkip _,h,by rw [hkn h],ha,hb',hc,he⟩
  have hn : 64 ≤ w2n n := by omega
  by_cases hs : sh = Asr
  · subst sh
    refine ⟨c,63,sptree.insert 23 (Word (n2w 63)) l, ?_, by decide, ?_, ?_, ?_,
      Aux.lookup_insert_same _ _ _, ?_⟩
    · simp only [↓reduceIte, APPEND, List.nil_append, list_Seq]
      exact Aux.M19PartC.evalC _ _ _
    · have h := (word64_shift_sat c (w2n n)).1
      rw [MIN, if_neg (by omega)] at h
      exact h
    · simp [Aux.lookup_insert, ha]
    · simp [Aux.lookup_insert, hb']
    · intro i h
      rw [← he i h, Aux.lookup_insert, if_neg (by rw [Aux.EVEN_iff] at h; omega)]
  let z := (n2w 0 : word α)
  let l' := sptree.insert 13 (Word z) (sptree.insert 11 (Word z) l)
  refine ⟨n2w 0,63,sptree.insert 23 (Word (n2w 63)) l', ?_, by decide, ?_, ?_, ?_,
    Aux.lookup_insert_same _ _ _, ?_⟩
  · simp only [if_neg hs, APPEND, List.cons_append, List.nil_append, list_Seq]
    erw [Aux.M19PartC.evalS (Aux.M19PartC.evalC 11 0 u), Aux.M19PartC.evalS (Aux.M19PartC.evalC 13 0 (wordSem.set_var 11 (Word z) u))]
    exact Aux.M19PartC.evalC _ _ _
  · have d := Aux.M19PartC.d64
    cases sh <;> try contradiction
    · simp only [shift_lookup, word_lsl, Aux.M19PartC.satL c (by omega : dimindex (Fin 64) ≤ w2n n)]
      simp [word_lsl, n2w]
    · simp only [shift_lookup, word_lsr, Aux.M19PartC.satR c (by omega : dimindex (Fin 64) ≤ w2n n)]
      simp [word_lsr, n2w]
  · simp [l', Aux.lookup_insert, z, word_extract, word_bits, w2w, n2w, w2n, BITS]
  · simp [l', Aux.lookup_insert, z, word_extract, word_bits, w2w, n2w, w2n, BITS]
  · intro i h
    rw [← he i h]
    rw [Aux.EVEN_iff] at h
    simp (disch := omega) only [l', Aux.lookup_insert, if_neg]

/- HOL4: dimindex (:α) = 32 ∧ k < 64 ∧ lookup 11 t.locals = SOME (Word ((63 >< 32) c)) ∧ lookup 13 t.locals = SOME (Word ((31 >< 0) c)) ∧
  lookup 23 t.locals = SOME (Word (n2w k)) ⇒
  ∃c1 k1 l.
    evaluate (If Lower 23 (Imm 32) Skip (list_Seq [WordShift64_on_32 sh 32; Move0 [(11,31); (13,33)]; Assign 23 (Op Sub [Var 23; Const 32])]),t) =
    (NONE,t with locals := l) ∧ k1 < 32 ∧ shift_lookup sh c1 k1 = shift_lookup sh c k ∧ lookup 11 l = SOME (Word ((63 >< 32) c1)) ∧
    lookup 13 l = SOME (Word ((31 >< 0) c1)) ∧ lookup 23 l = SOME (Word (n2w k1)) ∧ ∀v. EVEN v ⇒ lookup v l = lookup v t.locals -/
theorem evaluate_WordShiftVar64_on_32_step {ffi γ α : Type} [Nonempty ffi] [Nonempty γ] [Nonempty α] (k : Nat) (t : wordSem.state α γ ffi) (c : word (Fin 64)) (sh : shift) :
    dimindex α = 32 ∧
        k < 64 ∧
          lookup 11 (wordSem.state.locals t) = some (Word (word_extract 63 32 c)) ∧
            lookup 13 (wordSem.state.locals t) = some (Word (word_extract 31 0 c)) ∧
              lookup 23 (wordSem.state.locals t) = some (Word (n2w k)) →
      ∃ c1 k1 l,
        evaluate
              (If Lower 23 (Imm (int_of_num 32)) Skip
                  (list_Seq
                    [WordShift64_on_32 sh 32, Move 0 [(11, 31), (13, 33)],
                      Assign 23 (Op asm.Sub [Var 23, Const (int_of_num 32)])]),
                t) =
            (none, { t with locals := l }) ∧
          k1 < 32 ∧
            shift_lookup sh c1 k1 = shift_lookup sh c k ∧
              lookup 11 l = some (Word (word_extract 63 32 c1)) ∧
                lookup 13 l = some (Word (word_extract 31 0 c1)) ∧
                  lookup 23 l = some (Word (n2w k1)) ∧
                    ∀ (v : Nat), EVEN v → lookup v l = lookup v (wordSem.state.locals t) := by
  rintro ⟨hd, hk, h11, h13, h23⟩
  have hb : 64 < 2^dimindex α := by rw [hd]; decide
  erw [Aux.M19PartC.evalIf (k := 32) h23 (by omega), Aux.M19PartC.numW (by omega : k < 2^dimindex α)]
  split
  · exact ⟨c, k, t.locals, Aux.M19PartC.evalSkip _, by omega, rfl, h11, h13, h23, fun _ _ => rfl⟩
  let z := shift_lookup sh c 32
  let l := sptree.insert 31 (Word (word_extract 63 32 z))
    (sptree.insert 33 (Word (word_extract 31 0 z)) t.locals)
  have he : evaluate (WordShift64_on_32 sh 32,t) = (none,{t with locals := l}) := by
    have h := evaluate_WordShift64_on_32 sh 32 c t t.locals hd
    rw [data_to_word_assign_commonProof.lookup_IMP_insert_EQ _ _ _ h11,
      data_to_word_assign_commonProof.lookup_IMP_insert_EQ _ _ _ h13] at h
    exact h
  let l' := sptree.insert 11 (Word (word_extract 63 32 z))
    (sptree.insert 13 (Word (word_extract 31 0 z)) l)
  have hm : evaluate (Move 0 [(11,31),(13,33)],{t with locals := l}) =
      (none, {t with locals := l'}) := by
    rw [evaluate]
    simp [l', l, ALL_DISTINCT, wordSem.get_vars, get_var, Aux.lookup_insert, set_vars, sptree.alist_insert]
  simp only [list_Seq]
  rw [Aux.M19PartC.evalS he, Aux.M19PartC.evalS hm]
  refine ⟨z, k-32, sptree.insert 23 (Word (n2w (k-32))) l', ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · apply Aux.M19PartC.evalA
    simp only [word_exp, get_var, l', l, Aux.lookup_insert, h23, Aux.M19PartC.numI, wordSem.the_words,
      Aux.M19PartC.wordSub, Aux.M19PartC.numSub (by omega : 32 ≤ k), show int_of_num 32 = Int.ofNat 32 from rfl, List.map, Option.map, Nat.reduceEqDiff, ↓reduceIte]
  · unfold z
    rw [Aux.M19PartC.shiftAdd, Nat.add_sub_of_le (by omega)]
  · simp [l', Aux.lookup_insert]
  · simp [l', Aux.lookup_insert]
  · exact Aux.lookup_insert_same _ _ _
  · intro i hi
    rw [Aux.EVEN_iff] at hi
    simp only [l', l, Aux.lookup_insert]
    simp (disch := omega) only [if_neg]

/- HOL4: dimindex (:α) = 32 ∧ lookup 11 t.locals = SOME (Word ((63 >< 32) c)) ∧
  lookup 13 t.locals = SOME (Word ((31 >< 0) c)) ∧ lookup 21 t.locals = SOME (Word ((63 >< 32) n)) ∧
  lookup 23 t.locals = SOME (Word ((31 >< 0) n)) ⇒
  ∃l. evaluate (WordShiftVar64_on_32 sh,t) = (NONE,t with locals := l) ∧
      lookup 31 l = SOME (Word ((63 >< 32) (shift_lookup sh c (w2n n)))) ∧
      lookup 33 l = SOME (Word ((31 >< 0) (shift_lookup sh c (w2n n)))) ∧ ∀v. EVEN v ⇒ lookup v l = lookup v t.locals -/
theorem evaluate_WordShiftVar64_on_32 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (t : wordSem.state α γ ffi) (c : word (Fin 64)) (n : word (Fin 64)) (sh : shift) :
    dimindex α = 32 ∧
        lookup 11 (wordSem.state.locals t) = some (Word (word_extract 63 32 c)) ∧
          lookup 13 (wordSem.state.locals t) = some (Word (word_extract 31 0 c)) ∧
            lookup 21 (wordSem.state.locals t) = some (Word (word_extract 63 32 n)) ∧
              lookup 23 (wordSem.state.locals t) = some (Word (word_extract 31 0 n)) →
      ∃ l,
        evaluate (WordShiftVar64_on_32 sh, t) = (none, { t with locals := l }) ∧
          lookup 31 l = some (Word (word_extract 63 32 (shift_lookup sh c (w2n n)))) ∧
            lookup 33 l = some (Word (word_extract 31 0 (shift_lookup sh c (w2n n)))) ∧
              ∀ (v : Nat), EVEN v → lookup v l = lookup v (wordSem.state.locals t) := by
  rintro ⟨hd,h11,h13,h21,h23⟩
  obtain ⟨c₁,k,l,he,hk,hs,ha,hb,hc,hd₁⟩ := evaluate_WordShiftVar64_on_32_count t c n sh
    ⟨hd,h11,h13,h21,h23⟩
  obtain ⟨z,j,m,he',hj,hs',hu,hv,hw,hd₂⟩ := evaluate_WordShiftVar64_on_32_step k
    {t with locals := l} c₁ sh ⟨hd,hk,ha,hb,hc⟩
  unfold WordShiftVar64_on_32
  rw [list_Seq]
  erw [Aux.M19PartC.evalS he, list_Seq, Aux.M19PartC.evalS he']
  rw [← hs, ← hs']
  clear he he' hs hs' ha hb hc h11 h13 h21 h23 hk c₁ k
  let low := (word_extract 31 0 (shift_lookup sh z j) : word α)
  let high := (word_extract 63 32 (shift_lookup sh z j) : word α)
  let l' := sptree.insert 33 (Word low) m
  let s := {t with locals := m}
  refine ⟨sptree.insert 31 (Word high) l', ?_, Aux.lookup_insert_same _ _ _, ?_, ?_⟩
  · clear hd₁ hd₂
    obtain ⟨sl,sh',rl,rh,al,ah,ol,oh⟩ := shift64_on_32 j z ⟨hd,hj⟩
    have hbnd : 32 < 2^dimindex α := by rw [hd]; decide
    rw [list_Seq, list_Seq]
    have hlow : evaluate (Assign 33 (if sh = ast.Lsl then wordLang.Shift ast.Lsl (Var 13) (Var 23)
        else Op asm.Or [wordLang.Shift ast.Lsr (Var 13) (Var 23),
          wordLang.Shift ast.Lsl (wordLang.ShiftN ast.Lsl (Var 11) 1) (Op asm.Sub [Const 31, Var 23])]),s)
        = (none,{s with locals := l'}) := by
      apply Aux.M19PartC.evalA
      cases sh <;> simp only [low, s, ↓reduceIte, reduceCtorEq, wordLang.ShiftN, word_exp, get_var,
        hu, hv, hw, List.map, wordSem.the_words, Aux.M19PartC.wordSub, Aux.M19PartC.wordOr, Option.map,
        show (31 : Int) = Int.ofNat 31 from rfl, Aux.M19PartC.numI, Aux.M19PartC.numSub (by omega : j ≤ 31),
        Aux.M19PartC.numW (by omega : j < 2^dimindex α), Aux.M19PartC.numW (by omega : 1 < 2^dimindex α),
        Aux.M19PartC.numW (by omega : 31-j < 2^dimindex α), Aux.M19PartC.shOk _ _ (by omega : j < dimindex α),
        Aux.M19PartC.shOk _ _ (by omega : 1 < dimindex α), Aux.M19PartC.shOk _ _ (by omega : 31-j < dimindex α),
        shift_lookup, sl, rl, al, ol]
    erw [Aux.M19PartC.evalS hlow]
    apply Aux.M19PartC.evalA
    cases sh <;> simp only [high, s, l', Aux.lookup_insert, Nat.reduceEqDiff, ↓reduceIte,
      wordLang.ShiftN, word_exp, get_var, hu, hv, hw, List.map, wordSem.the_words,
      Aux.M19PartC.wordSub, Aux.M19PartC.wordOr, Option.map, show (31 : Int) = Int.ofNat 31 from rfl,
      Aux.M19PartC.numI, Aux.M19PartC.numSub (by omega : j ≤ 31), Aux.M19PartC.numW (by omega : j < 2^dimindex α),
      Aux.M19PartC.numW (by omega : 1 < 2^dimindex α), Aux.M19PartC.numW (by omega : 31-j < 2^dimindex α),
      Aux.M19PartC.shOk _ _ (by omega : j < dimindex α), Aux.M19PartC.shOk _ _ (by omega : 1 < dimindex α),
      Aux.M19PartC.shOk _ _ (by omega : 31-j < dimindex α), shift_lookup, sh', rh, ah, oh]
  · simp [l', low, Aux.lookup_insert]
  · intro i h
    have h' := (Aux.EVEN_iff _).mp h
    rw [← hd₁ i h, ← hd₂ i h]
    simp (disch := omega) only [l', Aux.lookup_insert, if_neg]

/- HOL4: good_dimindex (:α) ∧ k < 256 ⇒
  evaluate
    (if sh = Ror then Assign 1 (Op And [Var 1; Const 7]) else If Lower 1 (Imm 8) Skip (Assign 1 (Const 8)),
     t with locals := insert 1 (Word (n2w k)) l) =
  (NONE,t with locals := insert 1 (Word (n2w (if sh = Ror then k MOD 8 else MIN k 8))) l) -/
theorem evaluate_clamp_W8 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (k : Nat) (sh : shift) (l : spt (word_loc α)) (t : wordSem.state α γ ffi) :
    good_dimindex α ∧ k < 256 →
      evaluate
          (if sh = Ror then Assign 1 (Op asm.And [Var 1, Const (int_of_num 7)])
            else If Lower 1 (Imm (int_of_num 8)) Skip (Assign 1 (Const (int_of_num 8))),
            { t with locals := sptree.insert 1 (Word (n2w k)) l }) =
        (none, { t with locals := sptree.insert 1 (Word (n2w (if sh = Ror then k % 8 else MIN k 8))) l }) := by
  rintro ⟨hd, hk⟩
  have hb : 256 < 2^dimindex α := by rcases hd with hd|hd <;> rw [hd] <;> decide
  have hl := Aux.lookup_insert_same (Word (n2w k : word α)) 1 l
  by_cases e : sh = Ror
  · rw [if_pos e, if_pos e]
    have h := Aux.M19PartC.evalMask (t := {t with locals := sptree.insert 1 (Word (n2w k)) l})
      hl 3 (by rcases hd with hd|hd <;> omega)
    rw [Aux.M19PartC.numW (by omega : k < 2^dimindex α)] at h
    simpa only [wordSem.set_var, Aux.M13PartK.insert_insert] using h
  · erw [if_neg e, if_neg e, Aux.M19PartC.evalIf (k := 8)
      (t := {t with locals := sptree.insert 1 (Word (n2w k)) l}) hl (by omega),
      Aux.M19PartC.numW (by omega : k < 2^dimindex α), MIN]
    split
    · exact Aux.M19PartC.evalSkip _
    · erw [Aux.M19PartC.evalC _ 8]
      simp only [wordSem.set_var, Aux.M13PartK.insert_insert]

/- HOL4: (∃sh. op = WordOp (WordShiftVar W8 sh)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordShiftVarW8 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ sh, op = WordOp (WordShiftVar W8 sh)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨sh, rfl⟩ ⟨h,hn,hx,hg,_,ha⟩
  obtain ⟨hnone,heq⟩ := Aux.M19PartC.names hn hx
  subst names_opt x
  obtain ⟨hv,post,hs⟩ := Aux.M19PartC.prep (k := 0) rfl ha
  obtain ⟨a,b,rfl,rfl⟩ := Aux.M19PartC.inv_assign_WordShiftVarW8 sh hv
  obtain ⟨i,rest0,rfl,ha,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  obtain ⟨j,rest1,rfl,hb,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  have hn := Aux.M19PartC.getNil (s := s) hg
  subst rest1
  change Aux.M19PartC.Done c l1 l2 s2 t locs dest (.Number (int_of_num (w2n (shift_lookup sh a (w2n b))))) (evaluate ((data_to_word.assign_WordShiftVarW8 sh c n l dest none i j).1, t))
  have hw := Aux.M19PartC.width h
  have gd := Aux.M19PartC.good h
  have va := Aux.M19PartC.byteLoad h ha
  have vb := Aux.M19PartC.byteLoad h hb
  rw [Smallnum_w2n_word8 a gd] at va
  rw [Smallnum_w2n_word8 b gd] at vb
  have hbnd := b.isLt
  simp only [Aux.M19PartC.d8] at hbnd
  have h1 : 1 < dimindex α := by rcases gd with h|h <;> omega
  have h2 : 1 < 2^dimindex α := by rcases gd with h|h <;> rw [h] <;> decide
  have e : word_exp t (wordLang.ShiftN ast.Lsr (Var (adjust_var j)) 1) = some (Word (n2w (w2n b))) := by
    simp only [wordLang.ShiftN, word_exp, get_var, vb, Aux.M19PartC.numI, Aux.M19PartC.numW h2, Aux.M19PartC.shOk _ _ h1,
      shift_lookup, Aux.M19PartC.byteDown gd, Option.map]
  let k := if sh = Ror then w2n b % 8 else MIN (w2n b) 8
  let u := wordSem.set_var 1 (Word (n2w k)) t
  have hu : state_rel c l1 l2 s u none locs := Aux.M19PartC.keep _ h (by decide)
  have vai : lookup (adjust_var i) u.locals = some (Word (word_lsl (w2w a) 1)) := by
    simp only [u, wordSem.set_var, Aux.lookup_insert, if_neg (by unfold adjust_var; omega : adjust_var i ≠ 1),va]
  have hk : (if sh = Ror then k < 8 else k ≤ 8) := by
    unfold k MIN
    by_cases hsh : sh = Ror <;> simp only [hsh, ↓reduceIte] <;> first | omega | (split <;> omega)
  have ew := word_exp_ShiftW8 (adjust_var i) u a 1 k sh ⟨gd,vai,Aux.lookup_insert_same _ _ _,hk⟩
  have eq : shift_lookup sh a k = shift_lookup sh a (w2n b) := by
    obtain ⟨e₁,e₂,e₃,e₄⟩ := word8_shift_MIN a (w2n b)
    cases sh <;> simp [k, shift_lookup,e₁,e₂,e₃,e₄]
  rw [eq, ← Smallnum_w2n_word8 _ gd] at ew
  simp only [data_to_word.assign_WordShiftVarW8,list_Seq,hw]
  rw [Aux.M19PartC.evalSeqA e]
  erw [Aux.M19PartC.evalS (evaluate_clamp_W8 (w2n b) sh t.locals t ⟨gd,hbnd⟩), Aux.M19PartC.evalA ew]
  exact Aux.M19PartC.done (Aux.M19PartC.bytePut _ hu post)

/- HOL4: (∀v. EVEN v ⇒ lookup v l = lookup v l') ⇒ inter l (adjust_set x) = inter l' (adjust_set x) -/
theorem inter_adjust_set_EVEN {β α : Type} [Nonempty β] [Nonempty α] (l : spt α) (l' : spt α) (x : spt β) :
    (∀ (v : Nat), EVEN v → lookup v l = lookup v l') → inter l (adjust_set x) = inter l' (adjust_set x) := by
  intro h
  exact Aux.M12PartC.inter_congr fun k hk => h k (data_to_word_gcProof.domain_adjust_set_EVEN k x hk)

/- HOL4: (∃sh. op = WordOp (WordShiftVar W64 sh)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordShiftVarW64 {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ sh, op = WordOp (WordShiftVar W64 sh)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨sh, rfl⟩ ⟨h,hn,hx,hg,_,ha⟩
  obtain ⟨hnone,heq⟩ := Aux.M19PartC.names hn hx
  subst names_opt x
  obtain ⟨hv,post,hs⟩ := Aux.M19PartC.prep (k := 3) rfl ha
  obtain ⟨a,b,rfl,rfl⟩ := Aux.M19PartC.inv_assign_WordShiftVarW64 sh hv
  obtain ⟨i,rest0,rfl,ha,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  obtain ⟨j,rest1,rfl,hb,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  have hn := Aux.M19PartC.getNil (s := s) hg
  subst rest1
  change Aux.M19PartC.Done c l1 l2 s2 t locs dest (.Word64 (shift_lookup sh a (w2n b))) (evaluate ((data_to_word.assign_WordShiftVarW64 sh c n l dest none i j).1, t))
  have hw := Aux.M19PartC.width h
  have gd := Aux.M19PartC.good h
  rcases gd with d32|d64
  · cases hh : encode_header c word64_tag 2 with
    | none =>
      simp only [data_to_word.assign_WordShiftVarW64, hw, d32, if_pos (by decide : 32 < 64), hh]
      apply Aux.M19PartC.give h post
      intro safe
      have hl : 1 < c.len_size := by
        rw [← (Aux.M19PartC.limits h).1]
        exact hs safe
      obtain ⟨_,hx⟩ := Aux.M19PartC.header2 h d32 hl
      rw [hh] at hx
      contradiction
    | some header =>
      simp only [data_to_word.assign_WordShiftVarW64, hw, d32, if_pos (by decide : 32 < 64),
        hh, Nat.reduceEqDiff, ↓reduceIte, list_Seq]
      obtain ⟨x₁,e₁⟩ := Aux.M19PartC.read32 15 11 13 h ha d32 (by decide)
      erw [e₁]
      let u₁ := wordSem.set_var 13 (Word (word_extract 31 0 a)) (wordSem.set_var 11
        (Word (word_extract 63 32 a)) (wordSem.set_var 15 (Word x₁) t))
      have h₁ : state_rel c l1 l2 s u₁ none locs := by
        unfold u₁
        repeat' apply Aux.M19PartC.keep _ _ (by decide)
        exact h
      obtain ⟨x₂,e₂⟩ := Aux.M19PartC.read32 17 21 23 h₁ hb d32 (by decide)
      erw [e₂]
      let u₂ := wordSem.set_var 23 (Word (word_extract 31 0 b)) (wordSem.set_var 21
        (Word (word_extract 63 32 b)) (wordSem.set_var 17 (Word x₂) u₁))
      obtain ⟨l',ev,hi,lo,he⟩ := evaluate_WordShiftVar64_on_32 u₂ a b sh
        ⟨d32,by simp [u₂,u₁,wordSem.set_var,Aux.lookup_insert],
          by simp [u₂,u₁,wordSem.set_var,Aux.lookup_insert],
          by simp [u₂,wordSem.set_var,Aux.lookup_insert],Aux.lookup_insert_same _ _ _⟩
      erw [Aux.M19PartC.evalS ev]
      have h₂ : state_rel c l1 l2 s u₂ none locs := by
        unfold u₂
        repeat' apply Aux.M19PartC.keep _ _ (by decide)
        exact h
      have h₃ := Aux.M19PartC.same h₂ he u₂.fp_regs
      exact Aux.M19PartC.finish32 h₃ post d32 hh
        (fun t' w => evaluate_WriteWord64_on_32 (β := Unit) c t'.be (THE s.tstamps)
        s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 33 w 31 header dest) (by decide) (by decide)
        lo hi
  · obtain ⟨header,hh⟩ := Aux.M19PartC.header1 h d64
    simp only [data_to_word.assign_WordShiftVarW64, hw, d64, if_neg (by decide : ¬64 < 64),
      hh, Nat.reduceEqDiff, ↓reduceIte, list_Seq]
    rw [Aux.M19PartC.read64 3 h ha d64]
    let u₁ := wordSem.set_var 3 (Word (w2w a)) t
    have h₁ : state_rel c l1 l2 s u₁ none locs := Aux.M19PartC.keep _ h (by decide)
    rw [Aux.M19PartC.read64 5 h₁ hb d64]
    let u₂ := wordSem.set_var 5 (Word (w2w b)) u₁
    have h₂ : state_rel c l1 l2 s u₂ none locs := Aux.M19PartC.keep _ h₁ (by decide)
    have ev := evaluate_WordShiftVar64 u₂ (w2w a) (w2w b) sh
      ⟨d64,by simp [u₂,u₁,wordSem.set_var,Aux.lookup_insert],Aux.lookup_insert_same _ _ _⟩
    have eq : w2n (w2w b : word α) = w2n b := by
      have ht := b.isLt
      simp only [Aux.M19PartC.d64] at ht
      simp only [w2w,w2n,n2w,BitVec.toNat_ofNat,d64,Nat.mod_eq_of_lt ht]
    rw [eq, ← Aux.M19PartC.castShift sh a _ d64] at ev
    erw [Aux.M19PartC.evalS ev]
    exact Aux.M19PartC.finish64 (Aux.M19PartC.keep (i := 3) (Word (w2w (shift_lookup sh a (w2n b)))) h₂ (by decide)) post d64 hh
      (fun t' w => evaluate_WriteWord64 (β := Unit) c t'.be (THE s.tstamps)
        s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 3 w header dest) (by decide) (Aux.lookup_insert_same _ _ _)

/- HOL4: dimindex (:α) = 64 ⇒ w2w ((63 >< 0) w) = w -/
theorem w2w_select_id {α : Type} [Nonempty α] (w : word (Fin 64)) :
    dimindex α = 64 → w2w (word_extract 63 0 w : word α) = w := by
  intro h
  apply BitVec.eq_of_toNat_eq
  simp only [word_extract, word_bits, w2w, w2n, n2w, BitVec.toNat_ofNat,
    BITS, h, Aux.M19PartC.d64]
  have hb := w.isLt
  simp only [Aux.M19PartC.d64] at hb
  omega

/- HOL4: dimindex (:α) = 32 ⇒ (63 >< 32) w @@ (31 >< 0) w = w -/
theorem extract_append_id {α : Type} [Nonempty α] (w : word (Fin 64)) :
    dimindex α = 32 →
      w2w
          (word_or (word_lsl (w2w (word_extract 63 32 w : word α)) (dimindex α)) (w2w (word_extract 31 0 w : word α)) :
            word (α ⊕ α)) =
        w := by
  intro h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Aux.M19PartC.d64] at hi
  simp only [Aux.M19PartC.bitsCast, word_or, word_lsl, Aux.M19PartC.bitsExt,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Aux.M19PartC.sum32 h, h, Aux.M19PartC.d64]
  by_cases e : i < 32
  · simp [e, hi]
  · simp [e, hi, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
      Nat.sub_add_cancel (by omega : 32 ≤ i)]

/- HOL4: ∀w. w = 0w ∨ w = 1w -/
theorem word1_cases (w : word (Fin 1)) : w = n2w 0 ∨ w = n2w 1 := by
  have hb := w.isLt
  simp only [Aux.M19PartC.d1] at hb
  rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with he | he
  · left; apply BitVec.eq_of_toNat_eq; simp [he, n2w]
  · right; apply BitVec.eq_of_toNat_eq; simp [he, n2w, Aux.M19PartC.d1]

/- HOL4: ∀w. dimindex (:α) = 64 ⇒ w2w (w2w w) = w -/
theorem w2w_w2w_64 {α : Type} [Nonempty α] (w : word (Fin 64)) : dimindex α = 64 → w2w (w2w w : word α) = w := by
  intro h
  apply BitVec.eq_of_toNat_eq
  have hb := w.isLt
  simp only [Aux.M19PartC.d64] at hb
  simp only [w2w, n2w, w2n, BitVec.toNat_ofNat, h, Aux.M19PartC.d64]
  omega

/- HOL4: (fp64_greaterThan a b ⇔ fp64_lessThan b a) ∧ (fp64_greaterEqual a b ⇔ fp64_lessEqual b a) -/
theorem fp_greater (a : word (Fin 64)) (b : word (Fin 64)) :
    fp64_greaterThan a b = fp64_lessThan b a ∧ fp64_greaterEqual a b = fp64_lessEqual b a := by
  unfold fp64_greaterThan fp64_lessThan fp64_greaterEqual fp64_lessEqual
  generalize fp64_to_float a = x
  generalize fp64_to_float b = y
  unfold float_greater_than float_less_than float_greater_equal float_less_equal float_compare
  cases float_value_of x <;> cases float_value_of y <;> try simp
  all_goals
    first
    | rename_i r s
      rcases Aux.M19PartC.realTri r s with h | rfl | h
      · simp [h, Aux.M19PartC.realAsymm h, show s ≠ r from fun e => Aux.M19PartC.realIrrefl r (e ▸ h)]
      · simp [Aux.M19PartC.realIrrefl]
      · simp [h, Aux.M19PartC.realAsymm h, show r ≠ s from fun e => Aux.M19PartC.realIrrefl s (e ▸ h)]
    | rcases word1_cases x.Sign with hx | hx <;> rcases word1_cases y.Sign with hy | hy <;>
        simp [hx, hy, n2w, ← BitVec.toNat_inj, Aux.M19PartC.d1]

/- HOL4: (∃fpc. op = WordOp (FP_cmp fpc)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_FP_cmp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ fpc, op = WordOp (FP_cmp fpc)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨f, rfl⟩ ⟨h,hn,hx,hg,_,ha⟩
  obtain ⟨hnone,heq⟩ := Aux.M19PartC.names hn hx
  subst names_opt x
  obtain ⟨hv,post,hs⟩ := Aux.M19PartC.prep (k := 0) rfl ha
  obtain ⟨a,b,rfl,rfl⟩ := Aux.M19PartC.inv_assign_FP_cmp f hv
  obtain ⟨i,rest0,rfl,ha,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  obtain ⟨j,rest1,rfl,hb,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  have hn := Aux.M19PartC.getNil (s := s) hg
  subst rest1
  change Aux.M19PartC.Done c l1 l2 s2 t locs dest (dataSem.Boolv (fpSem.fp_cmp_comp f a b)) (evaluate ((data_to_word.assign_FP_cmp f c n l dest none i j).1, t))
  have hw := Aux.M19PartC.width h
  have gd := Aux.M19PartC.good h
  obtain ⟨hlen,harch,hops,htern⟩ := Aux.M19PartC.limits h
  by_cases hf : ¬ c.has_fp_ops
  · simp only [data_to_word.assign_FP_cmp,if_pos hf]
    apply Aux.M19PartC.give h post
    intro safe
    have hl := hs safe
    apply hf
    rw [← hops]
    exact hl
  simp only [data_to_word.assign_FP_cmp, if_neg hf]
  rcases gd with h32|h64
  · simp only [hw,if_neg (by omega : dimindex α ≠ 64)]
    obtain ⟨u,hu,ga,gb,he⟩ := Aux.M19PartC.inputs2_32 h ha hb h32 (fun a => extract_append_id a h32)
    simp only [list_Seq]
    erw [he]
    rw [Aux.M19PartC.fpThen (Aux.M19PartC.compareInst f ga gb (fp_greater a b))]
    exact Aux.M19PartC.retCmp (fpSem.fp_cmp_comp f a b) hu post
  · simp only [hw,if_pos h64]
    obtain ⟨u,hu,ga,gb,he⟩ := Aux.M19PartC.inputs2_64 h ha hb h64
    simp only [list_Seq]
    erw [he]
    rw [Aux.M19PartC.fpThen (Aux.M19PartC.compareInst f ga gb (fp_greater a b))]
    exact Aux.M19PartC.retCmp (fpSem.fp_cmp_comp f a b) hu post

/- HOL4: (∃fpt. op = WordOp (FP_top fpt)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_FP_top {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ fpt, op = WordOp (FP_top fpt)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨f, rfl⟩ ⟨h,hn,hx,hg,_,ha⟩
  obtain ⟨hnone,heq⟩ := Aux.M19PartC.names hn hx
  subst names_opt x
  obtain ⟨hv,post,hs⟩ := Aux.M19PartC.prep (k := 3) rfl ha
  obtain ⟨a,b,d,rfl,rfl⟩ := Aux.M19PartC.inv_assign_FP_top f hv
  obtain ⟨i,rest0,rfl,ha,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  obtain ⟨j,rest1,rfl,hb,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  obtain ⟨o,rest2,rfl,hd,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  have hn := Aux.M19PartC.getNil (s := s) hg
  subst rest2
  change Aux.M19PartC.Done c l1 l2 s2 t locs dest (.Word64 (fpSem.fp_top_comp f a b d)) (evaluate ((data_to_word.assign_FP_top f c n l dest none i j o).1, t))
  have hw := Aux.M19PartC.width h
  have gd := Aux.M19PartC.good h
  obtain ⟨hlen,harch,hops,htern⟩ := Aux.M19PartC.limits h
  by_cases hf : ¬ c.has_fp_ops ∨ ¬ c.has_fp_tern
  · simp only [data_to_word.assign_FP_top,if_pos hf]
    apply Aux.M19PartC.give h post
    intro safe
    have hl := hs safe
    rcases hf with e|e
    · exact e (hops ▸ hl.1)
    · exact e (htern ▸ hl.2.1)
  simp only [data_to_word.assign_FP_top, if_neg hf]
  rcases gd with h32|h64
  · simp only [hw,if_neg (by omega : dimindex α ≠ 64)]
    cases hh : encode_header c word64_tag 2 with
    | none =>
      apply Aux.M19PartC.give h post
      intro safe
      have hl : 1 < c.len_size := by
        rw [← hlen]
        rcases (hs safe).2.2 with ha|ha
        · rw [harch] at ha; omega
        · exact ha
      obtain ⟨_,hx⟩ := Aux.M19PartC.header2 h h32 hl
      rw [hh] at hx
      contradiction
    | some header =>
      obtain ⟨u,hu,ga,gb,gd,he⟩ := Aux.M19PartC.inputs3_32 h ha hb hd h32 (fun a => extract_append_id a h32)
      simp only [list_Seq]
      erw [he]
      rw [Aux.M19PartC.fpThen (Aux.M19PartC.ternary f ga gb gd)]
      exact Aux.M19PartC.ret32 (Aux.M19PartC.fpKeep 0 (fpSem.fp_top_comp f a b d) hu) post h32 hh
        (fun t' w => evaluate_WriteWord64_on_32 (β := Unit) c t'.be (THE s.tstamps)
              s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 5 w 3 header dest) Aux.M19PartC.fpSet
  · simp only [hw,if_pos h64]
    obtain ⟨header,hh⟩ := Aux.M19PartC.header1 h h64
    rw [hh]
    obtain ⟨u,hu,ga,gb,gd,he⟩ := Aux.M19PartC.inputs3_64 h ha hb hd h64
    simp only [list_Seq]
    erw [he]
    rw [Aux.M19PartC.fpThen (Aux.M19PartC.ternary f ga gb gd)]
    exact Aux.M19PartC.ret64 (Aux.M19PartC.fpKeep 0 (fpSem.fp_top_comp f a b d) hu) post h64 hh
      (fun t' w => evaluate_WriteWord64 (β := Unit) c t'.be (THE s.tstamps)
            s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 3 w header dest) Aux.M19PartC.fpSet

/- HOL4: (∃fpb. op = WordOp (FP_bop fpb)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_FP_bop {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ fpb, op = WordOp (FP_bop fpb)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨f, rfl⟩ ⟨h,hn,hx,hg,_,ha⟩
  obtain ⟨hnone,heq⟩ := Aux.M19PartC.names hn hx
  subst names_opt x
  obtain ⟨hv,post,hs⟩ := Aux.M19PartC.prep (k := 3) rfl ha
  obtain ⟨a,b,rfl,rfl⟩ := Aux.M19PartC.inv_assign_FP_bop f hv
  obtain ⟨i,rest0,rfl,ha,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  obtain ⟨j,rest1,rfl,hb,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  have hn := Aux.M19PartC.getNil (s := s) hg
  subst rest1
  change Aux.M19PartC.Done c l1 l2 s2 t locs dest (.Word64 (fpSem.fp_bop_comp f a b)) (evaluate ((data_to_word.assign_FP_bop f c n l dest none i j).1, t))
  have hw := Aux.M19PartC.width h
  have gd := Aux.M19PartC.good h
  obtain ⟨hlen,harch,hops,htern⟩ := Aux.M19PartC.limits h
  by_cases hf : ¬ c.has_fp_ops
  · simp only [data_to_word.assign_FP_bop,if_pos hf]
    apply Aux.M19PartC.give h post
    intro safe
    have hl := hs safe
    apply hf
    rw [← hops]
    exact hl.1
  simp only [data_to_word.assign_FP_bop, if_neg hf]
  rcases gd with h32|h64
  · simp only [hw,if_neg (by omega : dimindex α ≠ 64)]
    cases hh : encode_header c word64_tag 2 with
    | none =>
      apply Aux.M19PartC.give h post
      intro safe
      have hl : 1 < c.len_size := by
        rw [← hlen]
        rcases (hs safe).2 with ha|ha
        · rw [harch] at ha; omega
        · exact ha
      obtain ⟨_,hx⟩ := Aux.M19PartC.header2 h h32 hl
      rw [hh] at hx
      contradiction
    | some header =>
      obtain ⟨u,hu,ga,gb,he⟩ := Aux.M19PartC.inputs2_32 h ha hb h32 (fun a => extract_append_id a h32)
      simp only [list_Seq]
      erw [he]
      rw [Aux.M19PartC.fpThen (Aux.M19PartC.binary f ga gb)]
      exact Aux.M19PartC.ret32 (Aux.M19PartC.fpKeep 0 (fpSem.fp_bop_comp f a b) hu) post h32 hh
        (fun t' w => evaluate_WriteWord64_on_32 (β := Unit) c t'.be (THE s.tstamps)
              s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 5 w 3 header dest) Aux.M19PartC.fpSet
  · simp only [hw,if_pos h64]
    obtain ⟨header,hh⟩ := Aux.M19PartC.header1 h h64
    rw [hh]
    obtain ⟨u,hu,ga,gb,he⟩ := Aux.M19PartC.inputs2_64 h ha hb h64
    simp only [list_Seq]
    erw [he]
    rw [Aux.M19PartC.fpThen (Aux.M19PartC.binary f ga gb)]
    exact Aux.M19PartC.ret64 (Aux.M19PartC.fpKeep 0 (fpSem.fp_bop_comp f a b) hu) post h64 hh
      (fun t' w => evaluate_WriteWord64 (β := Unit) c t'.be (THE s.tstamps)
            s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 3 w header dest) Aux.M19PartC.fpSet

/- HOL4: (∃fpu. op = WordOp (FP_uop fpu)) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_FP_uop {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ fpu, op = WordOp (FP_uop fpu)) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨f, rfl⟩ ⟨h,hn,hx,hg,_,ha⟩
  obtain ⟨hnone,heq⟩ := Aux.M19PartC.names hn hx
  subst names_opt x
  obtain ⟨hv,post,hs⟩ := Aux.M19PartC.prep (k := 3) rfl ha
  obtain ⟨a,rfl,rfl⟩ := Aux.M19PartC.inv_assign_FP_uop f hv
  obtain ⟨i,rest0,rfl,ha,hg⟩ := Aux.M19PartC.getCons (s := s) hg
  have hn := Aux.M19PartC.getNil (s := s) hg
  subst rest0
  change Aux.M19PartC.Done c l1 l2 s2 t locs dest (.Word64 (fpSem.fp_uop_comp f a)) (evaluate ((data_to_word.assign_FP_uop f c n l dest none i).1, t))
  have hw := Aux.M19PartC.width h
  have gd := Aux.M19PartC.good h
  obtain ⟨hlen,harch,hops,htern⟩ := Aux.M19PartC.limits h
  by_cases hf : ¬ c.has_fp_ops
  · simp only [data_to_word.assign_FP_uop,if_pos hf]
    apply Aux.M19PartC.give h post
    intro safe
    have hl := hs safe
    apply hf
    rw [← hops]
    exact hl.1
  simp only [data_to_word.assign_FP_uop, if_neg hf]
  rcases gd with h32|h64
  · simp only [hw,if_neg (by omega : dimindex α ≠ 64)]
    cases hh : encode_header c word64_tag 2 with
    | none =>
      apply Aux.M19PartC.give h post
      intro safe
      have hl : 1 < c.len_size := by
        rw [← hlen]
        rcases (hs safe).2 with ha|ha
        · rw [harch] at ha; omega
        · exact ha
      obtain ⟨_,hx⟩ := Aux.M19PartC.header2 h h32 hl
      rw [hh] at hx
      contradiction
    | some header =>
      obtain ⟨u,hu,ga,he⟩ := Aux.M19PartC.inputs1_32 h ha h32 (fun a => extract_append_id a h32)
      simp only [list_Seq]
      erw [he]
      rw [Aux.M19PartC.fpThen (Aux.M19PartC.unary f ga)]
      exact Aux.M19PartC.ret32 (Aux.M19PartC.fpKeep 1 (fpSem.fp_uop_comp f a) hu) post h32 hh
        (fun t' w => evaluate_WriteWord64_on_32 (β := Unit) c t'.be (THE s.tstamps)
              s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 5 w 3 header dest) Aux.M19PartC.fpSet
  · simp only [hw,if_pos h64]
    obtain ⟨header,hh⟩ := Aux.M19PartC.header1 h h64
    rw [hh]
    obtain ⟨u,hu,ga,he⟩ := Aux.M19PartC.inputs1_64 h ha h64
    simp only [list_Seq]
    erw [he]
    rw [Aux.M19PartC.fpThen (Aux.M19PartC.unary f ga)]
    exact Aux.M19PartC.ret64 (Aux.M19PartC.fpKeep 1 (fpSem.fp_uop_comp f a) hu) post h64 hh
      (fun t' w => evaluate_WriteWord64 (β := Unit) c t'.be (THE s.tstamps)
            s.refs s.space t' s.locals (Aux.M19PartC.Env s t') 3 w header dest) Aux.M19PartC.fpSet

/- HOL4: (b1 ⇒ x) ∧ (b2 ⇒ x) ⇒ b1 ∨ b2 ⇒ x -/
theorem join_lemma (b1 : Prop) (x : Prop) (b2 : Prop) : (b1 → x) ∧ (b2 → x) → b1 ∨ b2 → x := by
  exact fun h o => o.elim h.1 h.2

/- HOL4: (∃fpb. op = WordOp (FP_bop fpb)) ∨ (∃fpc. op = WordOp (FP_cmp fpc)) ∨ (∃fpt. op = WordOp (FP_top fpt)) ∨ (∃fpu. op = WordOp (FP_uop fpu)) ∨
  op = WordOp WordFromInt ∨ (∃b. op = WordOp (WordFromWord b)) ∨ (∃opw. op = WordOp (WordOpw W64 opw)) ∨ (∃opw. op = WordOp (WordOpw W8 opw)) ∨
  (∃sh. op = WordOp (WordShiftVar W64 sh)) ∨ (∃sh. op = WordOp (WordShiftVar W8 sh)) ∨ (∃sh n. op = WordOp (WordShift W64 sh n)) ∨
  (∃sh n. op = WordOp (WordShift W8 sh n)) ∨ (∃ws test. op = WordOp (WordTest ws test)) ∨ op = WordOp WordToInt ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧ get_vars args s.locals = SOME vals ∧
  t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒ r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem imp_assign {α ffi γ : Type} [Nonempty α] [Nonempty ffi] [Nonempty γ] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ fpb, op = WordOp (FP_bop fpb)) ∨
        (∃ fpc, op = WordOp (FP_cmp fpc)) ∨
          (∃ fpt, op = WordOp (FP_top fpt)) ∨
            (∃ fpu, op = WordOp (FP_uop fpu)) ∨
              op = WordOp WordFromInt ∨
                (∃ b, op = WordOp (WordFromWord b)) ∨
                  (∃ opw, op = WordOp (WordOpw W64 opw)) ∨
                    (∃ opw, op = WordOp (WordOpw W8 opw)) ∨
                      (∃ sh, op = WordOp (WordShiftVar W64 sh)) ∨
                        (∃ sh, op = WordOp (WordShiftVar W8 sh)) ∨
                          (∃ sh n, op = WordOp (WordShift W64 sh n)) ∨
                            (∃ sh n, op = WordOp (WordShift W8 sh n)) ∨
                              (∃ ws test, op = WordOp (WordTest ws test)) ∨ op = WordOp WordToInt →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · exact assign_FP_bop op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_FP_cmp op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_FP_top op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_FP_uop op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordFromInt op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordFromWord op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordOpW64 op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordOpW8 op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordShiftVarW64 op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordShiftVarW8 op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordShiftW64 op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordShiftW8 op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordTest op c l1 l2 s t locs names_opt x args vals v s2 n l dest h
  · exact assign_WordToInt op c l1 l2 s t locs names_opt x args vals v s2 n l dest h

/- HOL4: (∃w. op = WordOp w) ⇒
  state_rel c l1 l2 s t NONE locs ∧ (op_requires_names op ⇎ names_opt = NONE) ∧ cut_state_opt names_opt s = SOME x ∧
  get_vars args s.locals = SOME vals ∧ t.termdep > 1 ∧ do_app op vals x = Rval (v,s2) ⇒
  ∃q r.
    evaluate (FST (assign c n l dest op args names_opt),t) = (q,r) ∧
    (q = SOME NotEnoughSpace ⇒
     r.ffi = t.ffi ∧ option_le r.stack_max s2.stack_max ∧ (c.gc_kind ≠ None ⇒ ¬s2.safe_for_space)) ∧
    (q ≠ SOME NotEnoughSpace ⇒ state_rel c l1 l2 (set_var dest v s2) r NONE locs ∧ q = NONE) -/
theorem assign_WordOp {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (op : closLang.op) (c : config) (l1 : Nat) (l2 : Nat) (s : dataSem.state γ ffi) (t : wordSem.state α γ ffi) (locs : List (Nat × Nat)) (names_opt : Option (spt Unit)) (x : dataSem.state γ ffi) (args : List Nat) (vals : List v) (v : dataSem.v) (s2 : dataSem.state γ ffi) (n : Nat) (l : Nat) (dest : Nat) :
    (∃ w, op = WordOp w) →
      state_rel c l1 l2 s t none locs ∧
          ¬op_requires_names op = (names_opt = none) ∧
            cut_state_opt names_opt s = some x ∧
              get_vars args (dataSem.state.locals s) = some vals ∧
                wordSem.state.termdep t > 1 ∧ do_app op vals x = Rval (v, s2) →
        ∃ q r,
          evaluate (Prod.fst (assign c n l dest op args names_opt), t) = (q, r) ∧
            (q = some NotEnoughSpace →
                wordSem.state.ffi r = wordSem.state.ffi t ∧
                  option_le (wordSem.state.stack_max r) (dataSem.state.stack_max s2) ∧
                    (¬data_to_word.recordtype.config.seldef.gc_kind c = None → ¬dataSem.state.safe_for_space s2)) ∧
              (¬q = some NotEnoughSpace → state_rel c l1 l2 (dataSem.set_var dest v s2) r none locs ∧ q = none) := by
  rintro ⟨w, rfl⟩
  apply imp_assign (WordOp w) c l1 l2 s t locs names_opt x args vals v s2 n l dest
  cases w <;> simp
  all_goals try exact ⟨_, Iff.rfl⟩
  all_goals exact (show ∀ sz : word_size, sz = W64 ∨ sz = W8 by intro sz; cases sz <;> simp) _

end data_to_word_assign_wordProof
