import CakeML.Prelude.M19Library
import CakeML.Compiler.Backend.Proofs.DataToWordSyntaxProofDefs
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.WordConvs
import CakeML.Compiler.Backend.Proofs.WordConvsProof
import CakeML.Compiler.Backend.Proofs.WordToWordProof
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.WordBignum
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosLang
import CakeML.Misc.Misc

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace data_to_word_syntaxProof
open HOL
open asm (ARMv7 ARMv8 Ag32 Arith IDiv MIPS RISC_V arch_width arch_width_bits arch_wordsize architecture arith asm_config inst int_offset_ok x86_64)
open ast (shift word_size)
open backend_common (data_num_stubs metadata opw)
open closLang (BlockOp Build WordOp WordOpw WordShift assign_get_code_label block_op const_part op word_op)
open data_to_word (MemEqList SmallDivMod SmallnumDivCall StoreAnyConsts StoreEach WordOp64_on_32 WordShift64_on_32 adjust_var assign comp compile_part const_parts_to_words list_Seq max_heap_limit stubs stubs_md)
open misc (good_dimindex)
open wordConvs (every_inst extract_labels flat_exp_conventions full_inst_ok_less good_handlers inst_ok_less labels_rel no_share_inst post_alloc_conventions two_reg_inst)

/- HOL4: adjust_var n ≠ 0 ∧ adjust_var n ≠ 1 ∧ adjust_var n ≠ 3 ∧ adjust_var n ≠ 5 ∧ adjust_var n ≠ 7 ∧ adjust_var n ≠ 9 ∧ adjust_var n ≠ 11 ∧ adjust_var n ≠ 13 -/
theorem adjust_var_NEQ (n : Nat) :
    ¬adjust_var n = 0 ∧
      ¬adjust_var n = 1 ∧
        ¬adjust_var n = 3 ∧
          ¬adjust_var n = 5 ∧ ¬adjust_var n = 7 ∧ ¬adjust_var n = 9 ∧ ¬adjust_var n = 11 ∧ ¬adjust_var n = 13 := by
  unfold adjust_var
  omega

/- HOL4: extract_labels (SmallDivMod is_mod v1 v2) = [] -/
theorem extract_labels_SmallDivMod (is_mod : Prop) (v1 : Nat) (v2 : Nat) :
    extract_labels (SmallDivMod is_mod v1 v2) = [] := by
  by_cases h : is_mod <;> simp [SmallDivMod, list_Seq, h, extract_labels]

/- HOL4: no_share_inst (SmallDivMod is_mod v1 v2) -/
theorem no_share_inst_SmallDivMod (is_mod : Prop) (v1 : Nat) (v2 : Nat) :
    no_share_inst (SmallDivMod is_mod v1 v2) := by
  by_cases h : is_mod <;> simp [SmallDivMod, list_Seq, h, no_share_inst, wordConvs.not_created_subprogs]

/- HOL4: ∀a x. extract_labels (MemEqList c a x) = [] -/
theorem extract_labels_MemEqList (c : data_to_word.config) (a : Int) (x : List Int) :
    extract_labels (MemEqList c a x) = [] := by
  induction x generalizing a <;> simp [MemEqList, extract_labels, *]

/- HOL4: ∀xs a d. extract_labels (StoreEach c a xs d) = [] -/
theorem extract_labels_StoreEach (c : data_to_word.config) (xs : List Nat) (a : Nat) (d : Nat) :
    extract_labels (StoreEach c a xs d) = [] := by
  induction xs generalizing d <;> simp [StoreEach, extract_labels, *]

/- HOL4: ∀r1 r2 r3 ws w. extract_labels (StoreAnyConsts r1 r2 r3 ws w) = [] -/
theorem extract_labels_StoreAnyConsts (r1 : Nat) (r2 : Nat) (r3 : Nat) (ws : List (Prop × Int)) (w : Prop × Int) :
    extract_labels (StoreAnyConsts r1 r2 r3 ws w) = [] := by
  cases ws <;> simp [StoreAnyConsts, extract_labels]

/- HOL4: extract_labels (WordOp64_on_32 f) = [] -/
theorem extract_labels_WordOp64_on_32 (f : opw) : extract_labels (WordOp64_on_32 f) = [] := by
  cases f <;> rfl

/- HOL4: extract_labels (WordShift64_on_32 f g) = [] -/
theorem extract_labels_WordShift64_on_32 (f : shift) (g : Nat) : extract_labels (WordShift64_on_32 f g) = [] := by
  cases f <;> simp [WordShift64_on_32] <;> split <;> rfl

/- HOL4: assign a b c d (WordOp (WordOpw e f)) g h = (i,j) ⇒ extract_labels i = [] ∧ c ≤ j -/
theorem extract_labels_assignWordOp (a : data_to_word.config) (b : Nat) (c : Nat) (d : Nat) (e : word_size) (f : opw) (g : List Nat) (h : Option (spt Unit)) (i : wordLang.prog) (j : Nat) :
    assign a b c d (WordOp (WordOpw e f)) g h = (i, j) → extract_labels i = [] ∧ c ≤ j := by
  intro he
  cases e <;> simp only [assign, data_to_word.arg2, data_to_word.assign_WordOpW8,
    data_to_word.assign_WordOpW64] at he
  all_goals
    repeat' split at he
    all_goals rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    all_goals simp [list_Seq, extract_labels, data_to_word.GiveUp,
      data_to_word.WriteWord64, data_to_word.WriteWord64_on_32,
      extract_labels_WordOp64_on_32]

/- HOL4: assign a b c d (WordOp (WordShift e f k)) g h = (i,j) ⇒ extract_labels i = [] ∧ c ≤ j -/
theorem extract_labels_assignWordShift (a : data_to_word.config) (b : Nat) (c : Nat) (d : Nat) (e : word_size) (f : shift) (k : Nat) (g : List Nat) (h : Option (spt Unit)) (i : wordLang.prog) (j : Nat) :
    assign a b c d (WordOp (WordShift e f k)) g h = (i, j) → extract_labels i = [] ∧ c ≤ j := by
  intro he
  cases e <;> simp only [assign, data_to_word.arg1, data_to_word.assign_WordShiftW8,
    data_to_word.assign_WordShiftW64] at he
  all_goals
    repeat' split at he
    all_goals rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    all_goals simp [list_Seq, extract_labels, data_to_word.GiveUp, data_to_word.LoadWord64,
      data_to_word.WriteWord64, data_to_word.WriteWord64_on_32,
      extract_labels_WordShift64_on_32]

/- HOL4: extract_labels (SmallnumDivCall is_mod secn l dest names v1 v2) = [(secn,l)] -/
theorem extract_labels_SmallnumDivCall (is_mod : Prop) (secn : Nat) (l : Nat) (dest : Nat) (names : Option (spt Unit)) (v1 : Nat) (v2 : Nat) :
    extract_labels (SmallnumDivCall is_mod secn l dest names v1 v2) = [(secn, l)] := by
  rfl

end data_to_word_syntaxProof

namespace Aux.M19PartA
open HOL data_to_word wordConvs data_to_word_syntaxProof

set_option maxHeartbeats 2000000 in
theorem stubNames (c : config) : MAP Prod.fst (stubs c) = stubs_fst := by
  unfold stubs
  rw [word_bignum.generated_bignum_stubs_eq]
  rfl

theorem every_iff {α : Type} {P : α → Prop} {xs : List α} :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp [EVERY, *]

theorem distinct_iff {α : Type} {xs : List α} : ALL_DISTINCT xs ↔ xs.Nodup := by
  induction xs <;> simp [ALL_DISTINCT, *]

-- The instruction checks only need these consequences of the target hypotheses.
def Supports (c : config) (ac : asm.asm_config) : Prop :=
  asm.arch_width_bits c.arch_width = asm.isa_bits ac ∧
  (c.has_longdiv → ac.ISA = .x86_64) ∧
  (c.has_div → ac.ISA = .ARMv8 ∨ ac.ISA = .MIPS ∨ ac.ISA = .RISC_V) ∧
  (c.has_imul → ac.ISA = .x86_64 ∨ ac.ISA = .ARMv7 ∨ ac.ISA = .ARMv8 ∨ ac.ISA = .MIPS ∨ ac.ISA = .RISC_V) ∧
  (c.has_idiv → ac.ISA = .x86_64 ∨ ac.ISA = .ARMv8 ∨ ac.ISA = .MIPS ∨ ac.ISA = .RISC_V) ∧
  (c.has_fp_ops → 1 < ac.fp_reg_count) ∧
  (c.has_fp_tern → 2 < ac.fp_reg_count ∧ ac.ISA = .ARMv7) ∧
  ∀ w : Int, -8 ≤ w ∧ w ≤ 8 → asm.byte_offset_ok ac w

def LabelOK (n : Nat) (p : wordLang.prog) : Prop :=
  EVERY (fun (a,b) => a = n ∧ ¬b = 0 ∧ ¬b = 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p)

def StubOK (c : config) (t : Nat × Nat × wordLang.prog) : Prop :=
  LabelOK t.1 t.2.2 ∧ no_share_inst t.2.2 ∧ good_handlers t.1 t.2.2 ∧
  SUBSET (get_code_labels t.2.2) (LIST_TO_SET stubs_fst) ∧
  ∀ ac, Supports c ac → every_inst (inst_ok_less ac) t.2.2

theorem subUnion (s t u : HOL.set Nat) :
    SUBSET (UNION s t) u ↔ SUBSET s u ∧ SUBSET t u := by
  exact ⟨fun h => ⟨fun x h' => h x (.inl h'), fun x h' => h x (.inr h')⟩,
    fun h x h' => Or.elim h' (h.1 x) (h.2 x)⟩

theorem subEmpty (s : HOL.set Nat) : SUBSET EMPTY s := fun _ h => False.elim h

theorem subSingle (a : Nat) (s : HOL.set Nat) : SUBSET (INSERT a EMPTY) s ↔ s a := by
  simp [SUBSET, INSERT, EMPTY]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
-- Keeping xs abstract prevents reduction of the generator during list assembly.
theorem bigOK (c : config) (bits : Nat) (xs : List (Nat × Nat × wordLang.prog))
    (h : xs = word_bignum.generated_bignum_stubs bits Bignum_location) :
    EVERY (StubOK c) xs := by
  rw [h, word_bignum.generated_bignum_stubs_eq]
  simp only [EVERY, StubOK, LabelOK, extract_labels, List.nil_append, List.append_nil,
    List.cons_append, ALL_DISTINCT, no_share_inst, not_created_subprogs, good_handlers,
    get_code_labels, subUnion, subEmpty, subSingle, every_inst, inst_ok_less, and_true, true_and]
  simp [LIST_TO_SET]
  repeat' first | constructor | decide | intro

set_option maxHeartbeats 4000000 in
theorem stubGroup0 (c : config) :
    StubOK c (FromList1_location, 6, FromList1_code c) ∧
    StubOK c (RefArray_location, 3, RefArray_code c) ∧
    StubOK c (Replicate_location, 5, Replicate_code c) ∧
    StubOK c (Add_location, 3, Add_code) ∧
    StubOK c (Sub_location, 3, Sub_code) ∧
    StubOK c (Mul_location, 3, Mul_code) ∧
    StubOK c (Div_location, 3, Div_code) ∧
    StubOK c (Mod_location, 3, Mod_code) ∧
    StubOK c (Compare1_location, 4, Compare1_code c) ∧
    StubOK c (Compare_location, 3, Compare_code c) ∧
    StubOK c (Equal1_location, 4, Equal1_code c) ∧
    StubOK c (Install_location, 3, Install_code c) ∧
    StubOK c (InstallData_location, 4, InstallData_code c) ∧
    StubOK c (AppendMainLoop_location, 6, AppendMainLoop_code c) ∧
    StubOK c (AppendLenLoop_location, 3, AppendLenLoop_code c) ∧
    StubOK c (XorLoop_location, 4, XorLoop_code c) ∧
    StubOK c (StringCmpLoop_location, 6, StringCmpLoop_code c) ∧
    StubOK c (MemCopy_location, 5, MemCopy_code c) ∧
    StubOK c (ByteCopy_location, 6, ByteCopy_code c) ∧
    StubOK c (ByteCopyNew_location, 4, ByteCopyNew_code c) ∧
    StubOK c (WordCopy_location, 5, WordCopy_code c) ∧
    StubOK c (WordCopyLoop_location, 5, WordCopyLoop_code c) ∧
    StubOK c (WordCopyAdd_location, 5, WordCopyAdd_code c) ∧
    StubOK c (WordCopySub_location, 5, WordCopySub_code c) ∧
    StubOK c (ByteCopyLoop_location, 8, ByteCopyLoop_code c) := by
  by_cases hf : c.call_empty_ffi
  all_goals simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle, LIST_TO_SET,
    every_inst, inst_ok_less, list_Seq, GiveUp, BignumHalt, asm.arch_width_bits, asm.arch_bytes,
    show List.range 6 = [0,1,2,3,4,5] by rfl,
    FromList1_code, RefArray_code, Replicate_code, Add_code, Sub_code, Mul_code, Div_code, Mod_code, Compare1_code, Compare_code, Equal1_code, Install_code, InstallData_code, AppendMainLoop_code, AppendLenLoop_code, XorLoop_code, StringCmpLoop_code, MemCopy_code, ByteCopy_code, ByteCopyNew_code, WordCopy_code, WordCopyLoop_code, WordCopyAdd_code, WordCopySub_code, ByteCopyLoop_code, AllocVar, ByteCopyNewInit_code, ByteCopyWords_code, ByteCopyShiftWords_code, SilentFFI, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

set_option maxHeartbeats 4000000 in
theorem stubGroup1 (c : config) :
    StubOK c (FromList_location, 4, FromList_code c) ∧
    StubOK c (AnyArith_location, 4, AnyArith_code c) := by
  by_cases hf : c.call_empty_ffi
  all_goals simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle, LIST_TO_SET,
    every_inst, list_Seq, GiveUp, BignumHalt, asm.arch_width_bits, asm.arch_bytes,
    FromList_code, AnyArith_code, AllocVar, Make_ptr_bits_code, AddNumSize, AnyHeader, SilentFFI, Maxout_bits_code, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

set_option maxHeartbeats 4000000 in
theorem stubGroup2 (c : config) :
    StubOK c (RefByte_location, 4, RefByte_code c) := by
  by_cases hf : c.call_empty_ffi <;> cases hw : c.arch_width
  all_goals simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle, LIST_TO_SET,
    every_inst, inst_ok_less, list_Seq, GiveUp, BignumHalt, asm.arch_width_bits, asm.arch_bytes,
    RefByte_code, AllocVar, MakeBytes, WriteLastBytes, SilentFFI, WriteLastByte_aux, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

set_option maxHeartbeats 4000000 in
theorem stubGroup3 (c : config) :
    StubOK c (Equal_location, 3, Equal_code c) := by
  cases hw : c.arch_width
  all_goals simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle, LIST_TO_SET,
    every_inst, inst_ok_less, list_Seq, asm.arch_width_bits, asm.arch_bytes,
    Equal_code, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

set_option maxHeartbeats 4000000 in
theorem stubGroup4 (c : config) :
    StubOK c (LongDiv1_location, 7, LongDiv1_code c) ∧
    StubOK c (LongDiv_location, 4, LongDiv_code c) := by
  by_cases hl : c.has_longdiv
  all_goals simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle, LIST_TO_SET,
    every_inst, inst_ok_less, list_Seq, asm.arch_width_bits,
    LongDiv1_code, LongDiv_code, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

set_option maxHeartbeats 4000000 in
theorem stubGroup5 (c : config) :
    StubOK c (ByteCopyAlign_location, 5, ByteCopyAlign_code c) ∧
    StubOK c (ByteCopyAdd_location, 5, ByteCopyAdd_code) ∧
    StubOK c (ByteCopySub_location, 5, ByteCopySub_code) := by
  simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle, LIST_TO_SET,
    every_inst, inst_ok_less, list_Seq, asm.arch_width_bits, asm.arch_bytes,
    ByteCopyAlign_code, ByteCopyAdd_code, ByteCopySub_code, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

set_option maxHeartbeats 4000000 in
theorem stubGroup6 (c : config) :
    StubOK c (Append_location, 3, Append_code c) := by
  cases he : encode_header c 0 2
  all_goals simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle, LIST_TO_SET,
    every_inst, list_Seq,
    Append_code, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

theorem divLoop (bits k n : Nat) (P : asm.inst → Prop) :
    extract_labels (SmallnumDivLoop bits k) = [] ∧
    no_share_inst (SmallnumDivLoop bits k) ∧ good_handlers n (SmallnumDivLoop bits k) ∧
    get_code_labels (SmallnumDivLoop bits k) = EMPTY ∧ every_inst P (SmallnumDivLoop bits k) := by
  have eu : UNION (EMPTY : HOL.set Nat) EMPTY = EMPTY := by funext x; simp [UNION, EMPTY]
  unfold no_share_inst
  induction k with
  | zero => simp [SmallnumDivLoop, extract_labels, not_created_subprogs, good_handlers, get_code_labels, every_inst]
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    simp [SmallnumDivLoop, list_Seq, extract_labels, not_created_subprogs, good_handlers,
      get_code_labels, every_inst, eu, h1, h2, h3, h4, h5]

set_option maxHeartbeats 4000000 in
theorem stubGroup7 (c : config) :
    StubOK c (SmallnumDivMod_location, 3, SmallnumDivMod_code c) := by
  have hdloop := divLoop (asm.arch_width_bits c.arch_width) (asm.arch_width_bits c.arch_width) SmallnumDivMod_location
  have ⟨hl1, hl2, hl3, hl4, _⟩ := hdloop (fun _ => True)
  have hl5 := fun P => (hdloop P).2.2.2.2
  unfold no_share_inst at hl2
  by_cases hi : c.has_idiv <;> by_cases hd : c.has_div <;> by_cases hl : c.has_longdiv
  all_goals simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty,
    every_inst, inst_ok_less, list_Seq,
    SmallnumDivMod_code, SmallnumDivMod, SmallnumUnsignedDiv, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

set_option maxHeartbeats 4000000 in
theorem stubGroup8 (c : config) :
    StubOK c (ScanEq_location, 5, ScanEq_code c) ∧
    StubOK c (ScanNeq_location, 5, ScanNeq_code c) := by
  cases hw : c.arch_width
  all_goals simp [StubOK, LabelOK, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
    not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty,
    every_inst, inst_ok_less, list_Seq, asm.arch_bytes,
    ScanEq_code, ScanNeq_code, ScanByte_code, ScanByte_step, ScanByte_tail_code, ScanByte_bulk, ScanByte_word_body, *]
  all_goals
    repeat' first
      | decide
      | (intro ac h; rcases h with ⟨_, hlong, hdiv, _, _, _, _, hb⟩)
      | (apply hb; omega)
      | (apply hlong; assumption)
      | (apply hdiv; assumption)
      | apply And.intro

def front (c : config) : List (Nat × Nat × wordLang.prog) :=
  [(FromList_location, 4, FromList_code c),
   (FromList1_location, 6, FromList1_code c),
   (RefByte_location, 4, RefByte_code c),
   (RefArray_location, 3, RefArray_code c),
   (Replicate_location, 5, Replicate_code c),
   (AnyArith_location, 4, AnyArith_code c),
   (Add_location, 3, Add_code),
   (Sub_location, 3, Sub_code),
   (Mul_location, 3, Mul_code),
   (Div_location, 3, Div_code),
   (Mod_location, 3, Mod_code),
   (Compare1_location, 4, Compare1_code c),
   (Compare_location, 3, Compare_code c),
   (Equal1_location, 4, Equal1_code c),
   (Equal_location, 3, Equal_code c),
   (LongDiv1_location, 7, LongDiv1_code c),
   (LongDiv_location, 4, LongDiv_code c),
   (Install_location, 3, Install_code c),
   (ByteCopyAlign_location, 5, ByteCopyAlign_code c),
   (InstallData_location, 4, InstallData_code c),
   (Append_location, 3, Append_code c),
   (AppendMainLoop_location, 6, AppendMainLoop_code c),
   (AppendLenLoop_location, 3, AppendLenLoop_code c),
   (XorLoop_location, 4, XorLoop_code c),
   (SmallnumDivMod_location, 3, SmallnumDivMod_code c),
   (StringCmpLoop_location, 6, StringCmpLoop_code c),
   (ScanEq_location, 5, ScanEq_code c),
   (ScanNeq_location, 5, ScanNeq_code c),
   (MemCopy_location, 5, MemCopy_code c),
   (ByteCopy_location, 6, ByteCopy_code c),
   (ByteCopyAdd_location, 5, ByteCopyAdd_code),
   (ByteCopySub_location, 5, ByteCopySub_code),
   (ByteCopyNew_location, 4, ByteCopyNew_code c),
   (WordCopy_location, 5, WordCopy_code c),
   (WordCopyLoop_location, 5, WordCopyLoop_code c),
   (WordCopyAdd_location, 5, WordCopyAdd_code c),
   (WordCopySub_location, 5, WordCopySub_code c),
   (ByteCopyLoop_location, 8, ByteCopyLoop_code c)]

theorem everyAppend {α : Type} {xs ys : List α} {P : α → Prop}
    (h : EVERY P xs) (k : EVERY P ys) : EVERY P (xs ++ ys) := by
  simp only [every_iff, List.mem_append] at *
  exact fun x hx => hx.elim (h x) (k x)

set_option maxHeartbeats 500000 in
theorem frontOK (c : config) : EVERY (StubOK c) (front c) := by
  obtain ⟨h1, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h17, h19, h21, h22, h23, h25, h28, h29, h32, h33, h34, h35, h36, h37⟩ := stubGroup0 c
  obtain ⟨h0, h5⟩ := stubGroup1 c
  have h2 := stubGroup2 c
  have h14 := stubGroup3 c
  obtain ⟨h15, h16⟩ := stubGroup4 c
  obtain ⟨h18, h30, h31⟩ := stubGroup5 c
  have h20 := stubGroup6 c
  have h24 := stubGroup7 c
  obtain ⟨h26, h27⟩ := stubGroup8 c
  simp only [front, EVERY]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
    h33, h34, h35, h36, h37, trivial⟩

theorem stubs_split (c : config) :
    stubs c = front c ++ word_bignum.generated_bignum_stubs (asm.arch_width_bits c.arch_width) Bignum_location := by
  unfold stubs front
  rfl

theorem allStubs (c : config) : EVERY (StubOK c) (stubs c) := by
  rw [stubs_split]
  generalize h : word_bignum.generated_bignum_stubs (asm.arch_width_bits c.arch_width) Bignum_location = xs
  exact everyAppend (frontOK c) (bigOK c (asm.arch_width_bits c.arch_width) xs h.symm)

theorem mdOK (c : config) {t : Nat × Nat × wordLang.prog × backend_common.metadata}
    (ht : t ∈ stubs_md c) : StubOK c (t.1, t.2.1, t.2.2.1) := by
  obtain ⟨⟨n,a,p⟩, h, rfl⟩ := List.mem_map.mp ht
  exact every_iff.mp (allStubs c) _ h

theorem mdNames (c : config) : (stubs_md c).map Prod.fst = stubs_fst := by
  rw [← stubNames c]
  simp [stubs_md, Function.comp_def, MAP]

def InRange (n l k : Nat) (xs : List (Nat × Nat)) : Prop :=
  l ≤ k ∧ EVERY (fun (a,b) => a = n ∧ l ≤ b ∧ b < k) xs ∧ ALL_DISTINCT xs

-- Track fresh return labels separately from references to functions in S or the stubs.
def Valid (c : config) (n l : Nat) (S : HOL.set Nat) (r : wordLang.prog × Nat) : Prop :=
  InRange n l r.2 (extract_labels r.1) ∧ no_share_inst r.1 ∧ good_handlers n r.1 ∧
  SUBSET (get_code_labels r.1) (UNION S (LIST_TO_SET stubs_fst)) ∧
  ∀ ac, Supports c ac → every_inst (inst_ok_less ac) r.1

theorem emptyUnion : UNION (EMPTY : HOL.set Nat) EMPTY = EMPTY := by funext x; simp [UNION, EMPTY]

theorem storeProps (c : config) (n v off : Nat) (ls : List Nat) (P : asm.inst → Prop) :
    no_share_inst (StoreEach c v ls off) ∧ good_handlers n (StoreEach c v ls off) ∧
    get_code_labels (StoreEach c v ls off) = EMPTY ∧ every_inst P (StoreEach c v ls off) := by
  unfold no_share_inst
  induction ls generalizing off with
  | nil => simp [StoreEach, not_created_subprogs, good_handlers, get_code_labels, every_inst]
  | cons x xs ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (off + asm.arch_bytes c.arch_width)
    simp [StoreEach, not_created_subprogs, good_handlers, get_code_labels, every_inst, emptyUnion, *]

theorem memProps (c : config) (n : Nat) (a : Int) (ls : List Int) (P : asm.inst → Prop) :
    no_share_inst (MemEqList c a ls) ∧ good_handlers n (MemEqList c a ls) ∧
    get_code_labels (MemEqList c a ls) = EMPTY ∧ every_inst P (MemEqList c a ls) := by
  unfold no_share_inst
  induction ls generalizing a with
  | nil => simp [MemEqList, not_created_subprogs, good_handlers, get_code_labels, every_inst]
  | cons x xs ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (a + Int.ofNat (asm.arch_bytes c.arch_width))
    simp [MemEqList, not_created_subprogs, good_handlers, get_code_labels, every_inst, emptyUnion, *]

theorem validSkip (c : config) (n l : Nat) (S : HOL.set Nat) : Valid c n l S (.Skip,l) := by
  simp [Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst, not_created_subprogs,
    good_handlers, get_code_labels, subEmpty, every_inst]

theorem validArg1 (c : config) (n l : Nat) (S : HOL.set Nat) (xs : List Nat)
    (f : Nat → wordLang.prog × Nat) (h : ∀ a, Valid c n l S (f a)) :
    Valid c n l S (arg1 xs f (.Skip,l)) := by
  unfold arg1
  split <;> first | apply h | apply validSkip

theorem validArg2 (c : config) (n l : Nat) (S : HOL.set Nat) (xs : List Nat)
    (f : Nat → Nat → wordLang.prog × Nat) (h : ∀ a b, Valid c n l S (f a b)) :
    Valid c n l S (arg2 xs f (.Skip,l)) := by
  unfold arg2
  split <;> first | apply h | apply validSkip

theorem validArg3 (c : config) (n l : Nat) (S : HOL.set Nat) (xs : List Nat)
    (f : Nat → Nat → Nat → wordLang.prog × Nat) (h : ∀ a b d, Valid c n l S (f a b d)) :
    Valid c n l S (arg3 xs f (.Skip,l)) := by
  unfold arg3
  split <;> first | apply h | apply validSkip

theorem validArg4 (c : config) (n l : Nat) (S : HOL.set Nat) (xs : List Nat)
    (f : Nat → Nat → Nat → Nat → wordLang.prog × Nat) (h : ∀ a b d e, Valid c n l S (f a b d e)) :
    Valid c n l S (arg4 xs f (.Skip,l)) := by
  unfold arg4
  split <;> first | apply h | apply validSkip

theorem inTarget (S : HOL.set Nat) (x : Nat) :
    UNION S (LIST_TO_SET stubs_fst) x ↔ S x ∨ x ∈ stubs_fst := Iff.rfl

theorem byte_arch (c : config) (ac : asm.asm_config) (h : Supports c ac) :
    asm.byte_offset_ok ac (Int.ofNat (asm.arch_bytes c.arch_width)) := by
  apply h.2.2.2.2.2.2.2
  cases c.arch_width <;> decide

theorem validGlob (c : config) (n l d : Nat) (vs : List Nat) (ns : Option HOL.num_set)
    (op : closLang.glob_op) :
    Valid c n l EMPTY (assign c n l d (.GlobOp op) vs ns) := by
  cases op <;> simp only [assign]
  all_goals try apply validArg1; intro
  all_goals simp [assign_SetGlobalsPtr, assign_Global, assign_SetGlobal, Valid, InRange,
    EVERY, ALL_DISTINCT, extract_labels, no_share_inst, not_created_subprogs,
    good_handlers, get_code_labels, subUnion, subEmpty, every_inst]

theorem validThunk (c : config) (n l d : Nat) (vs : List Nat) (ns : Option HOL.num_set)
    (op : ast.thunk_op) :
    Valid c n l EMPTY (assign c n l d (.ThunkOp op) vs ns) := by
  cases op <;> simp only [assign]
  all_goals try first | apply validArg1 | apply validArg2
  all_goals intros
  all_goals try apply validSkip
  all_goals simp only [assign_AllocThunk, assign_UpdateThunk]
  all_goals
    repeat' split
    all_goals simp [Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, every_inst,
      list_Seq, StoreEach, GiveUp]

set_option maxHeartbeats 2000000 in
theorem validSmall (c : config) (n l d : Nat) (ns : Option HOL.num_set) (a b : Nat)
    (op : backend_common.smallnum_op) :
    Valid c n l EMPTY (assign_Smallnum c n op l d ns a b) := by
  cases op
  case SmallMult => by_cases h : c.has_imul <;>
    simp [assign_Smallnum, SmallnumMul, Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty,
      every_inst, inst_ok_less, list_Seq, adjust_var, h]
    <;> (repeat' first | apply And.intro | (intro ac hs; exact hs.2.2.2.1 h) | omega)
  all_goals by_cases h : c.has_idiv
  all_goals simp [assign_Smallnum, SmallnumCompare, SetBool, SmallnumDiv,
    SmallDivMod, SmallnumDivCall, Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle,
      inTarget, every_inst, inst_ok_less, list_Seq, adjust_var, h]
  all_goals
    repeat' first
      | apply And.intro
      | (apply Or.inr; decide)
      | (intro ac h; rcases h with ⟨hw, hl, hd, hm, hi, hf, ht, hb⟩)
      | (apply hm; assumption)
      | (apply hd; assumption)
      | (apply hi; assumption)
      | (apply hl; assumption)
      | omega

set_option maxHeartbeats 3000000 in
theorem validInt (c : config) (n l d : Nat) (vs : List Nat) (ns : Option HOL.num_set)
    (op : closLang.int_op) :
    Valid c n l EMPTY (assign c n l d (.IntOp op) vs ns) := by
  cases op <;> simp only [assign]
  case Smallnum =>
    split <;> first | apply validSmall | apply validSkip
  all_goals
    first | apply validSkip | apply validArg1 | apply validArg2 | skip
    all_goals intros
  all_goals
    simp only [assign_IsSmallnum, assign_Add, assign_Sub, assign_Mult,
      assign_Div, assign_Mod, assign_Less, assign_LessEq]
    repeat' split
    all_goals simp [Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle,
      inTarget, every_inst, inst_ok_less, list_Seq, adjust_var, SmallnumDivCall, SmallDivMod, *]
  all_goals
    repeat' first
      | apply And.intro
      | (apply Or.inr; decide)
      | (intro ac h; rcases h with ⟨hw, hl, hd, hm, hi, hf, ht, hb⟩)
      | (apply hm; assumption)
      | (apply hd; assumption)
      | (apply hi; assumption)
      | (apply hl; solve_by_elim [Or.resolve_left])
      | omega

set_option maxHeartbeats 5000000 in
theorem validBlock (c : config) (n l d : Nat) (vs : List Nat) (ns : Option HOL.num_set)
    (op : closLang.block_op) :
    Valid c n l EMPTY (assign c n l d (.BlockOp op) vs ns) := by
  have hs := fun v off ls => storeProps c n v off ls (fun _ => True)
  have hs1 := fun v off ls => (hs v off ls).1
  unfold no_share_inst at hs1
  have hs2 := fun v off ls => (hs v off ls).2.1
  have hs3 := fun v off ls => (hs v off ls).2.2.1
  have hs4 := fun v off ls P => (storeProps c n v off ls P).2.2.2
  have hmem := fun a ls => memProps c n a ls (fun _ => True)
  have hmem1 := fun a ls => (hmem a ls).1
  unfold no_share_inst at hmem1
  have hmem2 := fun a ls => (hmem a ls).2.1
  have hmem3 := fun a ls => (hmem a ls).2.2.1
  have hmem4 := fun a ls P => (memProps c n a ls P).2.2.2
  cases op <;> simp only [assign]
  all_goals
    first | apply validSkip | apply validArg1 | apply validArg2 | apply validArg3 | apply validArg4 | skip
    all_goals intros
  all_goals
    simp only [assign_Cons, assign_ElemAt, assign_TagLenEq, assign_LenEq, assign_TagEq,
      assign_LengthBlock, assign_BoolTest, assign_BoolNot, assign_BoundsCheckBlock,
      assign_ConsExtend, assign_FromList, assign_ListAppend, assign_Build, assign_Equal,
      assign_PolyCompare, assign_PtrEq, assign_EqualConst, StoreAnyConsts,
      AllocVar, SilentFFI]
    repeat' split
    all_goals simp [Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle,
      inTarget, every_inst, list_Seq, GiveUp, BignumHalt, Make_ptr_bits_code, Maxout_bits_code,
      extract_labels_StoreEach, extract_labels_MemEqList, *]
  all_goals
    repeat' first | apply And.intro | (apply Or.inr; decide) | apply byte_arch

set_option maxHeartbeats 5000000 in
theorem validMem (c : config) (n l d : Nat) (vs : List Nat) (ns : Option HOL.num_set)
    (op : closLang.mem_op) :
    Valid c n l EMPTY (assign c n l d (.MemOp op) vs ns) := by
  have hs := fun v off ls => storeProps c n v off ls (fun _ => True)
  have hs1 := fun v off ls => (hs v off ls).1
  unfold no_share_inst at hs1
  have hs2 := fun v off ls => (hs v off ls).2.1
  have hs3 := fun v off ls => (hs v off ls).2.2.1
  have hs4 := fun v off ls P => (storeProps c n v off ls P).2.2.2
  have hbyte := byte_arch c
  cases op <;> simp only [assign]
  all_goals
    first | apply validSkip | apply validArg1 | apply validArg2 | apply validArg3 | apply validArg4 | skip
    all_goals intros
  all_goals
    simp only [assign_Ref, assign_Update, assign_El, assign_Length, assign_LengthByte, assign_RefByte,
      assign_RefArray, assign_ScanByte, assign_DerefByte, assign_UpdateByte, assign_DerefBit,
      assign_UpdateBit, assign_MutCons, assign_Cons, assign_XorByte, assign_ConfigGC,
      assign_StringCmp, assign_CopyWord, assign_CopyByte, assign_FinaliseCons,
      assign_BoundsCheckByte, assign_BoundsCheckBit, assign_BoundsCheckArray, AssignCmp, SetBool,
      AllocVar, SilentFFI]
    repeat' split
    all_goals simp [Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle,
      inTarget, every_inst, inst_ok_less, list_Seq, GiveUp, BignumHalt, Make_ptr_bits_code, Maxout_bits_code,
      extract_labels_StoreEach, *]
  all_goals
    repeat' first | apply And.intro | (apply Or.inr; decide) | apply byte_arch

set_option maxHeartbeats 5000000 in
theorem validWord (c : config) (n l d : Nat) (vs : List Nat) (ns : Option HOL.num_set)
    (op : closLang.word_op) :
    Valid c n l EMPTY (assign c n l d (.WordOp op) vs ns) := by
  cases op
  case' WordOpw sz w => cases sz <;> cases w
  case' WordShift sz sh k => cases sz <;> cases sh
  case' WordShiftVar sz sh => cases sz <;> cases sh
  case' FP_cmp f => cases f
  case' FP_top f => cases f
  case' FP_uop f => cases f
  case' FP_bop f => cases f
  all_goals simp only [assign]
  all_goals
    first | apply validSkip | apply validArg1 | apply validArg2 | apply validArg3 | apply validArg4 | skip
    all_goals intros
  all_goals
    simp [assign_WordTest, assign_WordOpW8, assign_WordOpW64, assign_WordShiftW8,
      assign_WordShiftW64, assign_WordShiftVarW8, assign_WordShiftVarW64, assign_WordFromWord,
      assign_WordFromInt, assign_WordToInt, assign_FP_cmp, assign_FP_top, assign_FP_uop,
      assign_FP_bop, WordShiftVar64, WordShiftVar64_on_32, WordOp64_on_32, WordShift64_on_32]
    repeat' first | contradiction | split
    all_goals simp [Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty,
      every_inst, inst_ok_less, list_Seq, GiveUp, asm.fp_reg_ok, fp_cmp_inst, fp_top_inst, fp_bop_inst, fp_uop_inst,
      LoadWord64, LoadBignum, WriteWord64, WriteWord64_on_32, WriteWord32_on_32, *]
  all_goals try contradiction
  all_goals
    intro ac h
    obtain ⟨hw, _, _, _, _, hf, ht, _⟩ := h
    try simp only [not_or, not_not] at *
    try specialize hf (by first | assumption | exact And.left (by assumption : c.has_fp_ops ∧ c.has_fp_tern))
    try specialize ht (by exact And.right (by assumption : c.has_fp_ops ∧ c.has_fp_tern))
    repeat' first
      | exact Nat.lt_trans (by decide : 0 < 1) hf
      | exact hf
      | exact ht.1
      | exact ht.2
      | omega
      | apply And.intro

theorem validAssign (c : config) (n l d : Nat) (op : closLang.op) (vs : List Nat) (ns : Option HOL.num_set) :
    Valid c n l (closLang.assign_get_code_label op) (assign c n l d op vs ns) := by
  cases op
  case IntOp => apply validInt
  case MemOp => apply validMem
  case GlobOp => apply validGlob
  case WordOp => apply validWord
  case ThunkOp => apply validThunk
  case BlockOp => apply validBlock
  all_goals simp only [assign, closLang.assign_get_code_label]
  all_goals
    first | apply validSkip | apply validArg1 | apply validArg2 | apply validArg3 | apply validArg4 | skip
    all_goals intros
  all_goals
    try simp only [assign_FFI, assign_Install]
    repeat' split
    all_goals simp [Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle,
      inTarget, every_inst, list_Seq, GiveUp, BignumHalt, INSERT]
  all_goals first | (apply Or.inr; decide) | (intro x hx; exact Or.inl hx)

theorem rangeAppend {n l m k : Nat} {xs ys : List (Nat × Nat)}
    (a : InRange n l m xs) (b : InRange n m k ys) : InRange n l k (xs ++ ys) := by
  simp only [InRange, every_iff, distinct_iff, List.nodup_append] at *
  refine ⟨Nat.le_trans a.1 b.1, ?_, a.2.2, b.2.2, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h, h', h''⟩ := a.2.1 x hx
      exact ⟨h, h', Nat.lt_of_lt_of_le h'' b.1⟩
    · obtain ⟨h, h', h''⟩ := b.2.1 x hx
      exact ⟨h, Nat.le_trans a.1 h', h''⟩
  · intro x hx y hy e
    subst y
    exact Nat.not_lt_of_le (b.2.1 x hy).2.1 (a.2.1 x hx).2.2

theorem callsRange (n l : Nat) : InRange n l (l+2) [(n,l), (n,l+1)] := by
  simp [InRange, EVERY, ALL_DISTINCT]

theorem validSeq {c : config} {n l : Nat} {S T : HOL.set Nat} {p q : wordLang.prog × Nat}
    (a : Valid c n l S p) (b : Valid c n p.2 T q) :
    Valid c n l (UNION S T) (.Seq p.1 q.1, q.2) := by
  refine ⟨rangeAppend a.1 b.1, ⟨a.2.1, b.2.1⟩, ⟨a.2.2.1, b.2.2.1⟩, ?_,
    fun ac h => ⟨a.2.2.2.2 ac h, b.2.2.2.2 ac h⟩⟩
  intro x hx
  rcases show get_code_labels p.1 x ∨ get_code_labels q.1 x from hx with hx | hx
  · exact (a.2.2.2.1 x hx).imp Or.inl id
  · exact (b.2.2.2.1 x hx).imp Or.inr id
theorem validComp (c : config) (n l : Nat) (p : dataLang.prog) :
    Valid c n l (dataProps.get_code_labels p) (comp c n l p) := by
  induction l, p using comp.induct c n
  case case6 l p q wp m hp wq k hq a b =>
    rw [hp] at a
    rw [hq] at b
    simp only [comp, hp, hq, dataProps.get_code_labels]
    exact validSeq a b
  case case7 l v p q wp m hp wq k hq a b =>
    rw [hp] at a
    rw [hq] at b
    simp only [comp, hp, hq, dataProps.get_code_labels]
    exact validSeq a b
  case case8 l k ns =>
    by_cases hf : c.call_empty_ffi <;> simp [comp, SilentFFI, hf, Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty,
      every_inst, list_Seq]
  case case9 => rw [comp, dataProps.get_code_labels]; apply validAssign
  case case10 l r loc v =>
    cases r <;> simp only [comp, force_thunk] <;> split <;>
      simp [dataProps.get_code_labels, Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subUnion, subEmpty, subSingle,
      inTarget, every_inst, list_Seq, GiveUp, INSERT]
  case case11 l t args handler =>
    cases handler <;> cases t <;> simp [comp, dataProps.get_code_labels, Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels,
      every_inst, UNION, INSERT, SUBSET, EMPTY]
  case case12 l t args ns rnames =>
    cases t <;> simp [comp, dataProps.get_code_labels, Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels,
      every_inst, UNION, INSERT, SUBSET, EMPTY]
  case case13 l t args ns rnames v hp wp k he ih =>
    rw [he] at ih
    obtain ⟨hr, hs, hg, hc, hi⟩ := ih
    have hr' := rangeAppend (callsRange n l) hr
    unfold no_share_inst at hs
    cases t <;> simp [comp, he, dataProps.get_code_labels, Valid, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, every_inst,
      UNION, INSERT, EMPTY, SUBSET] at hr' hs hg hc hi ⊢
    all_goals first | assumption | grind
  all_goals simp [comp, Valid, InRange, EVERY, ALL_DISTINCT, extract_labels, no_share_inst,
      not_created_subprogs, good_handlers, get_code_labels, subEmpty,
      every_inst]

theorem compLabels (c : config) (n : Nat) (p : dataLang.prog) :
    LabelOK n (comp c n 2 p).1 := by
  obtain ⟨_, h, hd⟩ := (validComp c n 2 p).1
  refine ⟨every_iff.mpr ?_, hd⟩
  intro x hx
  obtain ⟨ha, hb, _⟩ := every_iff.mp h x hx
  exact ⟨ha, by omega, by omega⟩

def inputs (s c : config) (ps : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :=
  stubs_md s ++ ps.map (compile_part c)

def withFP (c : config) (ac : asm.asm_config) : config :=
  { c with has_fp_ops := 1 < ac.fp_reg_count, has_fp_tern := ac.ISA = .ARMv7 ∧ 2 < ac.fp_reg_count }

theorem inputNames (s c : config) (ps : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :
    (inputs s c ps).map Prod.fst = (stubs_md s).map Prod.fst ++ ps.map Prod.fst := by
  simp only [inputs, List.map_append, List.map_map]
  rfl

theorem inputShare (s c : config) (ps : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :
    ∀ t ∈ inputs s c ps, no_share_inst t.2.2.1 := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact (mdOK s h).2.1
  · obtain ⟨⟨n,a,p,m⟩, _, rfl⟩ := List.mem_map.mp h
    exact (validComp c n 2 p).2.1

theorem inputInst (c : config) (ac : asm.asm_config) (h : Supports c ac)
    (ps : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :
    ∀ t ∈ inputs c c ps, every_inst (inst_ok_less ac) t.2.2.1 := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact (mdOK c ht).2.2.2.2 ac h
  · obtain ⟨⟨n,a,p,m⟩, _, rfl⟩ := List.mem_map.mp ht
    exact (validComp c n 2 p).2.2.2.2 ac h

theorem inputHandlers (c : config) (ps : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :
    EVERY (fun t => good_handlers t.1 t.2.2.1) (inputs c c ps) := by
  apply every_iff.mpr
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact (mdOK c h).2.2.1
  · obtain ⟨⟨n,a,p,m⟩, _, rfl⟩ := List.mem_map.mp h
    exact (validComp c n 2 p).2.2.1

theorem inputLabels (c : config) (ps : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :
    EVERY (fun t => LabelOK t.1 t.2.2.1) (inputs c c ps) := by
  apply every_iff.mpr
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact (mdOK c h).1
  · obtain ⟨⟨n,a,p,m⟩, _, rfl⟩ := List.mem_map.mp h
    exact compLabels c n p

theorem preserveLabels {α : Type} (ps qs : List (Nat × Nat × wordLang.prog × α))
    (hn : qs.map Prod.fst = ps.map Prod.fst)
    (hr : LIST_REL labels_rel (ps.map (fun t => extract_labels t.2.2.1))
      (qs.map (fun t => extract_labels t.2.2.1)))
    (hp : EVERY (fun t => LabelOK t.1 t.2.2.1) ps) :
    EVERY (fun t => LabelOK t.1 t.2.2.1) qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all [EVERY]
  | cons x xs ih =>
    cases qs with
    | nil => trivial
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, LIST_REL, EVERY] at *
      refine ⟨?_, ih ys hn.2 hr.2 hp.2⟩
      refine ⟨every_iff.mpr ?_, hr.1.1 hp.1.2⟩
      intro z hz
      rw [hn.1]
      exact every_iff.mp hp.1.1 z (hr.1.2 z hz)

theorem compiledNames (s c : config) (wc : word_to_word.config) (ac : asm.asm_config)
    (ps : List (Nat × Nat × dataLang.prog × backend_common.metadata)) :
    (word_to_word.compile wc ac (inputs s c ps)).2.map Prod.fst =
      (stubs_md s).map Prod.fst ++ ps.map Prod.fst := by
  have h := word_to_wordProof.compile_to_word_conventions (α := Nat) wc ac (inputs s c ps)
    (fun t ht => .inl (inputShare s c ps t ht))
  exact h.1.trans (inputNames s c ps)

theorem partCode {α : Type} (c : config) (ps : List (Nat × Nat × dataLang.prog × α))
    (elabs : HOL.set Nat) (h : dataProps.good_code_labels ps elabs)
    (t : Nat × Nat × wordLang.prog × α) (ht : t ∈ ps.map (compile_part c)) (x : Nat)
    (hx : get_code_labels t.2.2.1 x) :
    x ∈ stubs_fst ∨ x ∈ (ps.map (compile_part c)).map Prod.fst ∨ elabs x := by
  obtain ⟨⟨n,a,p,m⟩, hmem, rfl⟩ := List.mem_map.mp ht
  rcases (validComp c n 2 p).2.2.2.1 x hx with hp | hs
  · have hx' := h x ⟨dataProps.get_code_labels p, List.mem_map.mpr ⟨(n,a,p,m), hmem, rfl⟩, hp⟩
    rcases hx' with hname | he
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hname
      exact .inr (.inl (List.mem_map.mpr ⟨compile_part c q, List.mem_map_of_mem hq, rfl⟩))
    · exact .inr (.inr he)
  · exact .inl hs

theorem inputCode (c : config) (ps : List (Nat × Nat × dataLang.prog × backend_common.metadata))
    (elabs : HOL.set Nat) (h : dataProps.good_code_labels ps elabs) :
    good_code_labels (inputs c c ps) elabs := by
  refine ⟨inputHandlers c ps, ?_⟩
  rintro x ⟨s, hs, hx⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  change x ∈ (inputs c c ps).map Prod.fst ∨ elabs x
  rw [inputs, List.map_append, mdNames, List.mem_append]
  rcases List.mem_append.mp ht with ht | ht
  · exact .inl (.inl ((mdOK c ht).2.2.2.1 x hx))
  · rcases partCode c ps elabs h t ht x hx with h' | h' | h'
    · exact .inl (.inl h')
    · exact .inl (.inr h')
    · exact .inr h'

end Aux.M19PartA

namespace data_to_word_syntaxProof
open HOL
open asm (ARMv7 ARMv8 Ag32 Arith IDiv MIPS RISC_V arch_width arch_width_bits arch_wordsize architecture arith asm_config inst int_offset_ok x86_64)
open ast (shift word_size)
open backend_common (data_num_stubs metadata opw)
open closLang (BlockOp Build WordOp WordOpw WordShift assign_get_code_label block_op const_part op word_op)
open data_to_word (MemEqList SmallDivMod SmallnumDivCall StoreAnyConsts StoreEach WordOp64_on_32 WordShift64_on_32 adjust_var assign comp compile_part const_parts_to_words list_Seq max_heap_limit stubs stubs_md)
open misc (good_dimindex)
open wordConvs (every_inst extract_labels flat_exp_conventions full_inst_ok_less good_handlers inst_ok_less labels_rel no_share_inst post_alloc_conventions two_reg_inst)
open Aux.M19PartA

/- HOL4: ∀c n l p.
    l ≠ 0 ⇒
    (let
       (cp,l') = comp c n l p
     in
       l ≤ l' ∧ EVERY (λ(l1,l2). l1 = n ∧ l ≤ l2 ∧ l2 < l') (extract_labels cp) ∧ ALL_DISTINCT (extract_labels cp)) -/
theorem data_to_word_lab_pres_lem (c : data_to_word.config) (n : Nat) (l : Nat) (p : dataLang.prog) :
    ¬l = 0 →
      let (cp, l') := comp c n l p;
      l ≤ l' ∧ EVERY (fun (l1, l2) => l1 = n ∧ l ≤ l2 ∧ l2 < l') (extract_labels cp) ∧ ALL_DISTINCT (extract_labels cp) := by
  intro _
  exact (validComp c n l p).1

/- HOL4: labels_rel [] ls ⇒ ls = [] -/
theorem labels_rel_emp {α : Type} [Nonempty α] (ls : List α) : labels_rel [] ls → ls = [] := by
  intro h
  cases ls with
  | nil => rfl
  | cons x xs => exact absurd (h.2 x (List.mem_cons_self ..)) (List.not_mem_nil)

/- HOL4: EVERY (λ(n,m,p,md). EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p))
    (stubs_md data_conf) -/
theorem stub_labels (data_conf : data_to_word.config) :
    EVERY
      (fun (n, (_, (p, _))) =>
        EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p))
      (stubs_md data_conf) := by
  apply every_iff.mpr
  rintro ⟨n, a, p, m⟩ ht
  exact (mdOK data_conf ht).1

/- HOL4: stubs (data_conf with has_fp_ops := b) = stubs data_conf -/
theorem stubs_with_has_fp_ops (b : Prop) (data_conf : data_to_word.config) :
    stubs (data_to_word.recordtype.config.seldef.has_fp_ops_fupd (K b) data_conf) = stubs data_conf := by
  rfl

/- HOL4: stubs (data_conf with has_fp_tern := b) = stubs data_conf -/
theorem stubs_with_has_fp_tern (b : Prop) (data_conf : data_to_word.config) :
    stubs (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (K b) data_conf) = stubs data_conf := by
  rfl

/- HOL4: stubs_md (data_conf with has_fp_ops := b) = stubs_md data_conf -/
theorem stubs_md_with_has_fp_ops (b : Prop) (data_conf : data_to_word.config) :
    stubs_md (data_to_word.recordtype.config.seldef.has_fp_ops_fupd (K b) data_conf) = stubs_md data_conf := by
  simp only [stubs_md, stubs_with_has_fp_ops]

/- HOL4: stubs_md (data_conf with has_fp_tern := b) = stubs_md data_conf -/
theorem stubs_md_with_has_fp_tern (b : Prop) (data_conf : data_to_word.config) :
    stubs_md (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (K b) data_conf) = stubs_md data_conf := by
  simp only [stubs_md, stubs_with_has_fp_tern]

/- HOL4: ∀xs. no_share_inst (list_Seq xs) ⇔ EVERY no_share_inst xs -/
theorem list_Seq_no_share_inst (xs : List wordLang.prog) :
    no_share_inst (list_Seq xs) = EVERY no_share_inst xs := by
  unfold no_share_inst
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs <;> simp [list_Seq, EVERY, wordConvs.not_created_subprogs] at * <;> exact fun _ => ih

/- HOL4: ∀v xs offset. no_share_inst (StoreEach c v xs offset) -/
theorem StoreEach_no_share_inst (c : data_to_word.config) (v : Nat) (xs : List Nat) (offset : Nat) :
    no_share_inst (StoreEach c v xs offset) := by
  unfold no_share_inst
  induction xs generalizing offset <;> simp [StoreEach, wordConvs.not_created_subprogs, *]

/- HOL4: ∀a xs. no_share_inst (MemEqList c a xs) -/
theorem MemEqList_no_share_inst (c : data_to_word.config) (a : Int) (xs : List Int) :
    no_share_inst (MemEqList c a xs) := by
  unfold no_share_inst
  induction xs generalizing a <;> simp [MemEqList, wordConvs.not_created_subprogs, *]

/- HOL4: ∀r1 r2 r3 vs v. no_share_inst (StoreAnyConsts r1 r2 r3 vs v) -/
theorem StoreAnyConsts_no_share_inst (r1 : Nat) (r2 : Nat) (r3 : Nat) (vs : List (Prop × Int)) (v : Prop × Int) :
    no_share_inst (StoreAnyConsts r1 r2 r3 vs v) := by
  cases vs <;> simp [no_share_inst, StoreAnyConsts, wordConvs.not_created_subprogs]

/- HOL4: EVERY (λx. no_share_inst (FST (SND (SND x)))) (stubs_md data_conf) -/
theorem stubs_no_share_inst (data_conf : data_to_word.config) :
    EVERY (fun x => no_share_inst (Prod.fst (Prod.snd (Prod.snd x)))) (stubs_md data_conf) := by
  exact every_iff.mpr fun t ht => (mdOK data_conf ht).2.1

/- HOL4: ∀c secn l prog prog' l'. comp c secn l prog = (prog',l') ⇒ no_share_inst prog' -/
theorem comp_no_share_inst (c : data_to_word.config) (secn : Nat) (l : Nat) (prog : dataLang.prog) (prog' : wordLang.prog) (l' : Nat) :
    comp c secn l prog = (prog', l') → no_share_inst prog' := by
  intro h
  have hv := validComp c secn l prog
  rw [h] at hv
  exact hv.2.1

/- HOL4: ∀xs ys. MAP FST (ZIP (xs,ys)) = TAKE (LENGTH ys) xs -/
theorem MAP_FST_ZIP {β α : Type} [Nonempty β] [Nonempty α] (xs : List α) (ys : List β) :
    MAP Prod.fst (ZIP (xs, ys)) = TAKE (LENGTH ys) xs := by
  induction xs generalizing ys <;> cases ys <;> simp [MAP, ZIP, TAKE, LENGTH, *]

/- HOL4: compile data_conf word_conf asm_conf prog = (xx,prog') ⇒ EVERY (λ(n,m,pp,md). no_share_inst pp) prog' -/
theorem compile_no_share_inst (data_conf : data_to_word.config) (word_conf : word_to_word.config) (asm_conf : asm_config) (prog : List (Nat × Nat × dataLang.prog × metadata)) (xx : List (Option (spt Nat))) (prog' : List (Nat × Nat × wordLang.prog × metadata)) :
    data_to_word.compile data_conf word_conf asm_conf prog = (xx, prog') →
      EVERY (fun (_, (_, (pp, _))) => no_share_inst pp) prog' := by
  intro h
  let c := withFP data_conf asm_conf
  have he : (word_to_word.compile word_conf asm_conf (inputs c c prog)).2 = prog' :=
    congrArg Prod.snd h
  rw [← he]
  apply every_iff.mpr
  intro t ht
  unfold word_to_word.compile at ht
  obtain ⟨⟨q, opt⟩, hq, rfl⟩ := List.mem_map.mp ht
  exact word_to_wordProof.full_compile_single_no_share_inst (q, opt) _ _ _ _ _
    (inputShare c c prog q (List.of_mem_zip hq).1)

/- HOL4: let
    (c,p) = compile data_conf word_conf asm_conf prog
  in
    MAP FST p = MAP FST (stubs_md data_conf) ++ MAP FST prog ∧
    EVERY
      (λ(n,m,p,md). (let labs = extract_labels p in EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧ ALL_DISTINCT labs))
      p -/
theorem data_to_word_compile_lab_pres (data_conf : data_to_word.config) (prog : List (Nat × Nat × dataLang.prog × metadata)) (word_conf : word_to_word.config) (asm_conf : asm_config) :
    let (_, p) := data_to_word.compile data_conf word_conf asm_conf prog;
    MAP Prod.fst p = APPEND (MAP Prod.fst (stubs_md data_conf)) (MAP Prod.fst prog) ∧
      EVERY
        (fun (n, (_, (p, _))) =>
          let labs := extract_labels p;
          EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) labs ∧ ALL_DISTINCT labs)
        p := by
  let c := withFP data_conf asm_conf
  have h := word_to_wordProof.compile_to_word_conventions (α := Nat) word_conf asm_conf (inputs c c prog)
    (fun t ht => .inl (inputShare c c prog t ht))
  constructor
  · have e := compiledNames c c word_conf asm_conf prog
    rw [mdNames c, ← mdNames data_conf] at e
    exact e
  · exact preserveLabels _ _ h.1 h.2.1 (inputLabels c prog)

/- HOL4: ∀a ls off. every_inst (inst_ok_less ac) (StoreEach c a ls off) -/
theorem StoreEach_no_inst (ac : asm_config) (c : data_to_word.config) (a : Nat) (ls : List Nat) (off : Nat) :
    every_inst (inst_ok_less ac) (StoreEach c a ls off) := by
  induction ls generalizing off <;> simp [StoreEach, every_inst, *]

/- HOL4: ∀a x. every_inst (inst_ok_less ac) (MemEqList c a x) -/
theorem MemEqList_no_inst (ac : asm_config) (c : data_to_word.config) (a : Int) (x : List Int) :
    every_inst (inst_ok_less ac) (MemEqList c a x) := by
  induction x generalizing a <;> simp [MemEqList, every_inst, *]

/- HOL4: ∀r1 r2 r3 ws w. every_inst (inst_ok_less ac) (StoreAnyConsts r1 r2 r3 ws w) -/
theorem StoreAnyConsts_no_inst (ac : asm_config) (r1 : Nat) (r2 : Nat) (r3 : Nat) (ws : List (Prop × Int)) (w : Prop × Int) :
    every_inst (inst_ok_less ac) (StoreAnyConsts r1 r2 r3 ws w) := by
  cases ws <;> simp [StoreAnyConsts, every_inst]

/- HOL4: every_inst P (SmallDivMod is_mod v1 v2) ⇔ P (Arith (IDiv 1 3 (adjust_var v1) (adjust_var v2))) -/
theorem every_inst_SmallDivMod (P : inst → Prop) (is_mod : Prop) (v1 : Nat) (v2 : Nat) :
    every_inst P (SmallDivMod is_mod v1 v2) = P (Arith (IDiv 1 3 (adjust_var v1) (adjust_var v2))) := by
  by_cases h : is_mod <;> simp [SmallDivMod, list_Seq, h, every_inst]

/- HOL4: isa_bits ac = dimindex (:α) ∧ arch_width_bits a.arch_width = isa_bits ac ∧ (a.has_longdiv ⇒ ac.ISA = x86_64) ∧ (a.has_div ⇒ ac.ISA ∈ {ARMv8; MIPS; RISC_V}) ∧
  (a.has_imul ⇒ ac.ISA ∈ {x86_64; ARMv7; ARMv8; MIPS; RISC_V}) ∧ (a.has_idiv ⇒ ac.ISA ∈ {x86_64; ARMv8; MIPS; RISC_V}) ∧ (a.has_fp_ops ⇒ 1 < ac.fp_reg_count) ∧
  (a.has_fp_tern ⇒ 2 < ac.fp_reg_count ∧ ac.ISA = ARMv7) ∧ addr_offset_ok ac 0 ∧ (∀w. -... ≤ w ∧ w ≤ 8 ⇒ byte_offset_ok ac w) ⇒
  every_inst (inst_ok_less ac) (FST (assign a b c d e f g)) -/
theorem assign_no_inst {α : Type} [Nonempty α] (ac : asm_config) (a : data_to_word.config) (b : Nat) (c : Nat) (d : Nat) (e : op) (f : List Nat) (g : Option (spt Unit)) :
    (arch_width_bits (arch_wordsize (asm_config.ISA ac)) = dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width a) =
            arch_width_bits (arch_wordsize (asm_config.ISA ac)) ∧
          (data_to_word.recordtype.config.seldef.has_longdiv a → asm_config.ISA ac = x86_64) ∧
            (data_to_word.recordtype.config.seldef.has_div a →
                IN (asm_config.ISA ac) (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY)))) ∧
              (data_to_word.recordtype.config.seldef.has_imul a →
                  IN (asm_config.ISA ac)
                    (INSERT x86_64 (INSERT ARMv7 (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY)))))) ∧
                (data_to_word.recordtype.config.seldef.has_idiv a →
                    IN (asm_config.ISA ac) (INSERT x86_64 (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY))))) ∧
                  (data_to_word.recordtype.config.seldef.has_fp_ops a → 1 < asm_config.fp_reg_count ac) ∧
                    (data_to_word.recordtype.config.seldef.has_fp_tern a →
                        2 < asm_config.fp_reg_count ac ∧ asm_config.ISA ac = ARMv7) ∧
                      int_offset_ok (asm_config.addr_offset ac) (int_of_num 0) ∧
                        ∀ (w : Int), -int_of_num 8 ≤ w ∧ w ≤ int_of_num 8 → int_offset_ok (asm_config.byte_offset ac) w) →
      every_inst (inst_ok_less ac) (Prod.fst (assign a b c d e f g)) := by
  rintro ⟨_, hw, hl, hd, hm, hi, hf, ht, _, hb⟩
  apply (validAssign a b c d e f g).2.2.2.2 ac
  simp only [IN, INSERT, EMPTY, or_false] at hd hm hi
  exact ⟨hw, hl, hd, hm, hi, hf, ht, hb⟩

/- HOL4: ∀c n m p.
    isa_bits ac = dimindex (:α) ∧ arch_width_bits c.arch_width = isa_bits ac ∧
    ((c.has_longdiv ⇒ ac.ISA = x86_64) ∧ (c.has_div ⇒ ac.ISA ∈ {ARMv8; MIPS; RISC_V}) ∧
     (c.has_imul ⇒ ac.ISA ∈ {x86_64; ARMv7; ARMv8; MIPS; RISC_V}) ∧
     (c.has_idiv ⇒ ac.ISA ∈ {x86_64; ARMv8; MIPS; RISC_V}) ∧ (c.has_fp_ops ⇒ 1 < ac.fp_reg_count) ∧
     (c.has_fp_tern ⇒ 2 < ac.fp_reg_count ∧ ac.ISA = ARMv7)) ∧ addr_offset_ok ac 0 ∧
    (∀w. -8 ≤ w ∧ w ≤ 8 ⇒ byte_offset_ok ac w) ⇒
    every_inst (inst_ok_less ac) (FST (comp c n m p)) -/
theorem comp_no_inst {α : Type} [Nonempty α] (ac : asm_config) (c : data_to_word.config) (n : Nat) (m : Nat) (p : dataLang.prog) :
    (arch_width_bits (arch_wordsize (asm_config.ISA ac)) = dimindex α ∧
        arch_width_bits (data_to_word.recordtype.config.seldef.arch_width c) =
            arch_width_bits (arch_wordsize (asm_config.ISA ac)) ∧
          ((data_to_word.recordtype.config.seldef.has_longdiv c → asm_config.ISA ac = x86_64) ∧
              (data_to_word.recordtype.config.seldef.has_div c →
                  IN (asm_config.ISA ac) (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY)))) ∧
                (data_to_word.recordtype.config.seldef.has_imul c →
                    IN (asm_config.ISA ac)
                      (INSERT x86_64 (INSERT ARMv7 (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY)))))) ∧
                  (data_to_word.recordtype.config.seldef.has_idiv c →
                      IN (asm_config.ISA ac) (INSERT x86_64 (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY))))) ∧
                    (data_to_word.recordtype.config.seldef.has_fp_ops c → 1 < asm_config.fp_reg_count ac) ∧
                      (data_to_word.recordtype.config.seldef.has_fp_tern c →
                        2 < asm_config.fp_reg_count ac ∧ asm_config.ISA ac = ARMv7)) ∧
            int_offset_ok (asm_config.addr_offset ac) (int_of_num 0) ∧
              ∀ (w : Int), -int_of_num 8 ≤ w ∧ w ≤ int_of_num 8 → int_offset_ok (asm_config.byte_offset ac) w) →
      every_inst (inst_ok_less ac) (Prod.fst (comp c n m p)) := by
  rintro ⟨_, hw, ⟨hl, hd, hm, hi, hf, ht⟩, _, hb⟩
  apply (validComp c n m p).2.2.2.2 ac
  simp only [IN, INSERT, EMPTY, or_false] at hd hm hi
  exact ⟨hw, hl, hd, hm, hi, hf, ht, hb⟩

/- HOL4: w = -3 ∨ w = -2 ∨ w = -1 ∨ w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ⇒ -8 ≤ w ∧ w ≤ 8 -/
theorem bounds_lem (w : Int) :
    w = -int_of_num 3 ∨
        w = -int_of_num 2 ∨
          w = -int_of_num 1 ∨
            w = int_of_num 0 ∨
              w = int_of_num 1 ∨
                w = int_of_num 2 ∨
                  w = int_of_num 3 ∨ w = int_of_num 4 ∨ w = int_of_num 5 ∨ w = int_of_num 6 ∨ w = int_of_num 7 →
      -int_of_num 8 ≤ w ∧ w ≤ int_of_num 8 := by
  unfold int_of_num
  omega

/- HOL4: good_dimindex (:α) ⇒
  (let
     (c,p) = compile data_conf wc ac prog
   in
     EVERY
       (λ(n,m,prog,md).
          flat_exp_conventions prog ∧
          post_alloc_conventions (isa_bits ac) (ac.reg_count − (5 + LENGTH ac.avoid_regs)) prog ∧
          (isa_bits ac = dimindex (:α) ∧ arch_width_bits data_conf.arch_width = isa_bits ac ∧
           (data_conf.has_longdiv ⇒ ac.ISA = x86_64) ∧ (data_conf.has_div ⇒ ac.ISA ∈ {ARMv8; MIPS; RISC_V}) ∧
           (data_conf.has_imul ⇒ ac.ISA ∈ {x86_64; ARMv7; ARMv8; MIPS; RISC_V}) ∧
           (data_conf.has_idiv ⇒ ac.ISA ∈ {x86_64; ARMv8; MIPS; RISC_V}) ∧ addr_offset_ok ac 0 ∧ hw_offset_ok ac 0 ∧
           (∀w. -8 ≤ w ∧ w ≤ 8 ⇒ byte_offset_ok ac w) ⇒
           full_inst_ok_less ac prog) ∧ (ac.two_reg_arith ⇒ every_inst two_reg_inst prog) ∧
          (no_share_inst prog ∨ ac.ISA ≠ Ag32)) p) -/
theorem data_to_word_compile_conventions {α : Type} [Nonempty α] (ac : asm_config) (data_conf : data_to_word.config) (wc : word_to_word.config) (prog : List (Nat × Nat × dataLang.prog × metadata)) :
    good_dimindex α →
      let (_, p) := data_to_word.compile data_conf wc ac prog;
      EVERY
        (fun (_, (_, (prog, _))) =>
          flat_exp_conventions prog ∧
            post_alloc_conventions (arch_width_bits (arch_wordsize (asm_config.ISA ac)))
                (asm_config.reg_count ac - (5 + LENGTH (asm_config.avoid_regs ac))) prog ∧
              ((arch_width_bits (arch_wordsize (asm_config.ISA ac)) = dimindex α ∧
                    arch_width_bits (data_to_word.recordtype.config.seldef.arch_width data_conf) =
                        arch_width_bits (arch_wordsize (asm_config.ISA ac)) ∧
                      (data_to_word.recordtype.config.seldef.has_longdiv data_conf → asm_config.ISA ac = x86_64) ∧
                        (data_to_word.recordtype.config.seldef.has_div data_conf →
                            IN (asm_config.ISA ac) (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY)))) ∧
                          (data_to_word.recordtype.config.seldef.has_imul data_conf →
                              IN (asm_config.ISA ac)
                                (INSERT x86_64 (INSERT ARMv7 (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY)))))) ∧
                            (data_to_word.recordtype.config.seldef.has_idiv data_conf →
                                IN (asm_config.ISA ac)
                                  (INSERT x86_64 (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY))))) ∧
                              int_offset_ok (asm_config.addr_offset ac) (int_of_num 0) ∧
                                int_offset_ok (asm_config.hw_offset ac) (int_of_num 0) ∧
                                  ∀ (w : Int),
                                    -int_of_num 8 ≤ w ∧ w ≤ int_of_num 8 → int_offset_ok (asm_config.byte_offset ac) w) →
                  full_inst_ok_less ac prog) ∧
                (asm_config.two_reg_arith ac → every_inst two_reg_inst prog) ∧
                  (no_share_inst prog ∨ ¬asm_config.ISA ac = Ag32))
        p := by
  intro _
  let c := withFP data_conf ac
  have h := word_to_wordProof.compile_to_word_conventions (α := α) wc ac (inputs c c prog)
    (fun t ht => .inl (inputShare c c prog t ht))
  apply every_iff.mpr
  rintro ⟨n, a, p, m⟩ ht
  obtain ⟨hf, hp, hi, hr, hs⟩ := h.2.2 (n, a, p, m) ht
  refine ⟨hf, hp, ?_, hr, hs⟩
  rintro ⟨ha, hw, hl, hd, hm, hid, had, hhw, hb⟩
  simp only [IN, INSERT, EMPTY, or_false] at hd hm hid
  have hc : Supports c ac :=
    ⟨hw, hl, hd, hm, hid, fun h => h, fun h => ⟨h.2, h.1⟩, hb⟩
  exact hi ⟨ha, inputInst c ac hc prog, had, hhw, hb 0 (by decide)⟩

/- HOL4: compile c1 c2 (stubs_md c.data_conf ++ MAP (compile_part c3) prog) = (col,p) ⇒
  MAP FST p = MAP FST (stubs_md c.data_conf) ++ MAP FST prog -/
theorem data_to_word_names (c1 : word_to_word.config) (c2 : asm_config) (c : backend.config) (c3 : data_to_word.config) (prog : List (Nat × Nat × dataLang.prog × metadata)) (col : List (Option (spt Nat))) (p : List (Nat × Nat × wordLang.prog × metadata)) :
    word_to_word.compile c1 c2 (APPEND (stubs_md (backend.config.data_conf c)) (MAP (fun x => compile_part c3 x) prog)) =
        (col, p) →
      MAP Prod.fst p = APPEND (MAP Prod.fst (stubs_md (backend.config.data_conf c))) (MAP Prod.fst prog) := by
  intro h
  have he : (word_to_word.compile c1 c2 (inputs c.data_conf c3 prog)).2 = p := congrArg Prod.snd h
  rw [← he]
  exact compiledNames c.data_conf c3 c1 c2 prog

/- HOL4: ALL_DISTINCT (MAP FST (stubs c)) -/
theorem ALL_DISTINCT_MAP_FST_stubs (c : data_to_word.config) : ALL_DISTINCT (MAP Prod.fst (stubs c)) := by
  rw [stubNames, distinct_iff]
  decide

/- HOL4: MEM n (MAP FST (stubs c)) ⇒ n < data_num_stubs -/
theorem MAP_FST_stubs_bound (n : Nat) (c : data_to_word.config) :
    MEM n (MAP Prod.fst (stubs c)) → n < data_num_stubs := by
  rw [stubNames]
  have h : ∀ x ∈ stubs_fst, x < data_num_stubs := by
    simp [stubs_fst]
    decide
  exact h n

/- HOL4: max_heap_limit (dimindex (:α)) (conf with has_fp_ops := b) = max_heap_limit (dimindex (:α)) conf -/
theorem max_heap_limit_has_fp_ops {α : Type} [Nonempty α] (b : Prop) (conf : data_to_word.config) :
    max_heap_limit (dimindex α) (data_to_word.recordtype.config.seldef.has_fp_ops_fupd (K b) conf) =
      max_heap_limit (dimindex α) conf := by
  rfl

/- HOL4: FST (compile_part a b) = FST b -/
theorem FST_compile_part {α : Type} [Nonempty α] (a : data_to_word.config) (b : Nat × Nat × dataLang.prog × α) :
    Prod.fst (compile_part a b) = Prod.fst b := by
  rfl

/- HOL4: ∀ls off. word_get_code_labels (StoreEach c v ls off) = ∅ -/
theorem word_get_code_labels_StoreEach (c : data_to_word.config) (v : Nat) (ls : List Nat) (off : Nat) :
    wordConvs.get_code_labels (StoreEach c v ls off) = EMPTY := by
  induction ls generalizing off <;> simp [StoreEach, wordConvs.get_code_labels, emptyUnion, *]

/- HOL4: ∀x b. word_get_code_labels (MemEqList c b x) = ∅ -/
theorem word_get_code_labels_MemEqList (c : data_to_word.config) (x : List Int) (b : Int) :
    wordConvs.get_code_labels (MemEqList c b x) = EMPTY := by
  induction x generalizing b <;> simp [MemEqList, wordConvs.get_code_labels, emptyUnion, *]

/- HOL4: const_parts_to_words c ps = SOME (w,ws) ⇒ word_get_code_labels (StoreAnyConsts r1 r2 r3 ws w) = ∅ -/
theorem word_get_code_labels_StoreAnyConsts (c : data_to_word.config) (ps : List const_part) (w : Prop × Int) (ws : List (Prop × Int)) (r1 : Nat) (r2 : Nat) (r3 : Nat) :
    const_parts_to_words c ps = some (w, ws) → wordConvs.get_code_labels (StoreAnyConsts r1 r2 r3 ws w) = EMPTY := by
  intro _
  cases ws <;> simp [StoreAnyConsts, wordConvs.get_code_labels, emptyUnion]

/- HOL4: const_parts_to_words c bs = SOME (q,r) ⇒
  word_get_code_labels (StoreAnyConsts (adjust_var w) 1 3 r q) ⊆ assign_get_code_label (BlockOp (Build bs)) -/
theorem const_parts_to_words_labels (c : data_to_word.config) (bs : List const_part) (q : Prop × Int) (r : List (Prop × Int)) (w : Nat) :
    const_parts_to_words c bs = some (q, r) →
      SUBSET (wordConvs.get_code_labels (StoreAnyConsts (adjust_var w) 1 3 r q))
        (assign_get_code_label (BlockOp (Build bs))) := by
  intro h
  rw [word_get_code_labels_StoreAnyConsts _ _ _ _ _ _ _ h]
  exact fun _ h => False.elim h

/- HOL4: ∀x. assign c secn v w x y z = (res1,res2) ⇒ word_get_code_labels res1 ⊆ assign_get_code_label x ∪ set (MAP FST (stubs c)) -/
theorem word_get_code_labels_assign (c : data_to_word.config) (secn : Nat) (v : Nat) (w : Nat) (y : List Nat) (z : Option (spt Unit)) (res1 : wordLang.prog) (res2 : Nat) (x : op) :
    assign c secn v w x y z = (res1, res2) →
      SUBSET (wordConvs.get_code_labels res1) (UNION (assign_get_code_label x) (LIST_TO_SET (MAP Prod.fst (stubs c)))) := by
  intro h
  have hv := validAssign c secn v w x y z
  rw [h] at hv
  rw [stubNames]
  exact hv.2.2.2.1

/- HOL4: ∀c secn l p. word_get_code_labels (FST (comp c secn l p)) ⊆ data_get_code_labels p ∪ set (MAP FST (stubs c)) -/
theorem data_to_word_comp_code_labels (c : data_to_word.config) (secn : Nat) (l : Nat) (p : dataLang.prog) :
    SUBSET (wordConvs.get_code_labels (Prod.fst (comp c secn l p)))
      (UNION (dataProps.get_code_labels p) (LIST_TO_SET (MAP Prod.fst (stubs c)))) := by
  rw [stubNames]
  exact (validComp c secn l p).2.2.2.1

/- HOL4: ∀ls off. word_good_handlers secn (StoreEach c v ls off) -/
theorem word_good_handlers_StoreEach (secn : Nat) (c : data_to_word.config) (v : Nat) (ls : List Nat) (off : Nat) :
    good_handlers secn (StoreEach c v ls off) := by
  induction ls generalizing off <;> simp [StoreEach, good_handlers, *]

/- HOL4: ∀x b. word_good_handlers secn (MemEqList c b x) -/
theorem word_good_handlers_MemEqList (secn : Nat) (c : data_to_word.config) (x : List Int) (b : Int) :
    good_handlers secn (MemEqList c b x) := by
  induction x generalizing b <;> simp [MemEqList, good_handlers, *]

/- HOL4: ∀r1 r2 r3 ws w. word_good_handlers secn (StoreAnyConsts r1 r2 r3 ws w) -/
theorem word_good_handlers_StoreAnyConsts (secn : Nat) (r1 : Nat) (r2 : Nat) (r3 : Nat) (ws : List (Prop × Int)) (w : Prop × Int) :
    good_handlers secn (StoreAnyConsts r1 r2 r3 ws w) := by
  cases ws <;> simp [StoreAnyConsts, good_handlers]

/- HOL4: ∀x. assign c secn v w x y z = (res1,res2) ⇒ word_good_handlers secn res1 -/
theorem word_good_handlers_assign (c : data_to_word.config) (secn : Nat) (v : Nat) (w : Nat) (y : List Nat) (z : Option (spt Unit)) (res1 : wordLang.prog) (res2 : Nat) (x : op) :
    assign c secn v w x y z = (res1, res2) → good_handlers secn res1 := by
  intro h
  have hv := validAssign c secn v w x y z
  rw [h] at hv
  exact hv.2.2.1

/- HOL4: ∀c secn l p. word_good_handlers secn (FST (comp c secn l p)) -/
theorem data_to_word_comp_good_handlers (c : data_to_word.config) (secn : Nat) (l : Nat) (p : dataLang.prog) :
    good_handlers secn (Prod.fst (comp c secn l p)) := by
  exact (validComp c secn l p).2.2.1

/- HOL4: BIGUNION (set (MAP (λ(n,m,pp,md). word_get_code_labels pp) (stubs_md dc))) ⊆ set (MAP FST (stubs_md dc)) -/
theorem stubs_labels (dc : data_to_word.config) :
    SUBSET (BIGUNION (LIST_TO_SET (MAP (fun (_, (_, (pp, _))) => wordConvs.get_code_labels pp) (stubs_md dc))))
      (LIST_TO_SET (MAP Prod.fst (stubs_md dc))) := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨⟨n, a, p, m⟩, ht, rfl⟩ := List.mem_map.mp hs
  rw [show MAP Prod.fst (stubs_md dc) = stubs_fst from mdNames dc]
  exact (mdOK dc ht).2.2.2.1 x hx

/- HOL4: EVERY (λ(n,m,pp,md). word_good_handlers n pp) (stubs_md dc) -/
theorem stubs_good_handlers (dc : data_to_word.config) :
    EVERY (fun (n, (_, (pp, _))) => good_handlers n pp) (stubs_md dc) := by
  apply every_iff.mpr
  rintro ⟨n, a, p, m⟩ ht
  exact (mdOK dc ht).2.2.1

/- HOL4: compile data_conf word_conf asm_conf prog = (xx,prog') ∧ data_good_code_labels prog elabs ⇒
  word_good_code_labels prog' elabs -/
theorem data_to_word_good_code_labels (data_conf : data_to_word.config) (word_conf : word_to_word.config) (asm_conf : asm_config) (prog : List (Nat × Nat × dataLang.prog × metadata)) (xx : List (Option (spt Nat))) (prog' : List (Nat × Nat × wordLang.prog × metadata)) (elabs : Nat → Prop) :
    data_to_word.compile data_conf word_conf asm_conf prog = (xx, prog') ∧ dataProps.good_code_labels prog elabs →
      wordConvs.good_code_labels prog' elabs := by
  rintro ⟨h, hp⟩
  let c := withFP data_conf asm_conf
  have he : (word_to_word.compile word_conf asm_conf (inputs c c prog)).2 = prog' :=
    congrArg Prod.snd h
  rw [← he]
  exact wordConvsProof.word_good_code_labels_word_to_word _ _ word_conf asm_conf
    (inputCode c prog elabs hp)

/- HOL4: MAP FST (stubs c) = stubs_fst -/
theorem stubs_fst_eq (c : data_to_word.config) : MAP Prod.fst (stubs c) = stubs_fst := by
  exact stubNames c

/- HOL4: set stubs_fst ⊆ elabs ∧ data_good_code_labels progs elabs ⇒ word_good_code_labels (MAP (compile_part dc) progs) elabs -/
theorem data_to_word_good_code_labels_incr {α : Type} [Nonempty α] (elabs : Nat → Prop) (progs : List (Nat × Nat × dataLang.prog × α)) (dc : data_to_word.config) :
    SUBSET (LIST_TO_SET stubs_fst) elabs ∧ dataProps.good_code_labels progs elabs →
      wordConvs.good_code_labels (MAP (fun x => compile_part dc x) progs) elabs := by
  rintro ⟨hs, hp⟩
  constructor
  · apply every_iff.mpr
    intro t ht
    obtain ⟨⟨n,a,p,m⟩, _, rfl⟩ := List.mem_map.mp ht
    exact (validComp dc n 2 p).2.2.1
  · rintro x ⟨s, hmem, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    rcases partCode dc progs elabs hp t ht x hx with h | h
    · exact .inr (hs x h)
    · exact h

/- HOL4: compile data_conf word_conf asm_conf prog = (xx,prog') ⇒ EVERY (λ(n,m,pp,md). word_good_handlers n pp) prog' -/
theorem data_to_word_good_handlers (data_conf : data_to_word.config) (word_conf : word_to_word.config) (asm_conf : asm_config) (prog : List (Nat × Nat × dataLang.prog × metadata)) (xx : List (Option (spt Nat))) (prog' : List (Nat × Nat × wordLang.prog × metadata)) :
    data_to_word.compile data_conf word_conf asm_conf prog = (xx, prog') →
      EVERY (fun (n, (_, (pp, _))) => good_handlers n pp) prog' := by
  intro h
  let c := withFP data_conf asm_conf
  have he : (word_to_word.compile word_conf asm_conf (inputs c c prog)).2 = prog' :=
    congrArg Prod.snd h
  rw [← he]
  exact wordConvsProof.word_good_handlers_word_to_word _ word_conf asm_conf (inputHandlers c prog)

/- HOL4: EVERY (λ(n,m,pp,md). word_good_handlers n pp) (MAP (compile_part dc) progs) -/
theorem data_to_word_good_handlers_incr {α : Type} [Nonempty α] (dc : data_to_word.config) (progs : List (Nat × Nat × dataLang.prog × α)) :
    EVERY (fun (n, (_, (pp, _))) => good_handlers n pp) (MAP (fun x => compile_part dc x) progs) := by
  apply every_iff.mpr
  intro t ht
  obtain ⟨⟨n,a,p,m⟩, _, rfl⟩ := List.mem_map.mp ht
  exact (validComp dc n 2 p).2.2.1

end data_to_word_syntaxProof
