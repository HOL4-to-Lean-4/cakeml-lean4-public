import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Compiler.Backend.PresLang
import CakeML.Compiler.Backend.Serialiser.BackendEncDec
import CakeML.Compiler.Backend.Serialiser.NumListEncDec
import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.CvTranslator.CvNested
import CakeML.CvTranslator.Generated.CvLess
import CakeML.CvTranslator.Generated.CvPrim
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.BackendRecordSizes
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CardinalSets
import CakeML.Prelude.CollectionOverloads
import CakeML.Prelude.Core
import CakeML.Prelude.Cv
import CakeML.Prelude.CvInference
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.M21Library
import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.Sptree
import CakeML.Prelude.String
import CakeML.Prelude.Toto
import CakeML.Prelude.Transfer
import CakeML.Prelude.Translator
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.WordDivision
import CakeML.Prelude.WordHexString
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.FpSem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.CvTranslator.BitsBitwise
import CakeML.Compiler.Bootstrap.Translation.Generated.ErrorLogMonad
import CakeML.Compiler.Bootstrap.Translation.Generated.RichList
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg1
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.DecodeProg3
import CakeML.Compiler.Bootstrap.Translation.Proofs.DecodeProgThms
import CakeML.Compiler.Bootstrap.Translation.Proofs.HolBaseProgThms
import CakeML.Translator.CodeProofTac
/-! 24 theorems of `decodeProg` proved directly from the code. HOL4's proofs could not be replayed for them: they are about HOL4's own copy of `num_tree_dec`, which the library defines in another way. `num_tree_dec'` calls itself, so its proof is an induction on the length of the list; the other 22 theorems follow from it with `code_proof`. -/
/-! ## A function that calls itself, with two arguments -/
namespace Aux.CodeProof
open HOL ast semanticPrimitives ml_translator ml_prog «namespace» evaluate mlstring
open Lean Elab Tactic Meta in
/-- `a = b` by computation in the kernel alone -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (ty, a, _) := t.eq? | throwError "not an equation"
  g.assign (mkApp2 (.const ``Eq.refl [1]) ty a)
/-- the value of a recursive function of two arguments has the relation `S b` on its second argument, if its body has it with the function itself among the variables -/
theorem recArrow {α β γ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {f : α → β → γ} (S : β → Prop) {E : sem_env v} {f0 x y : mlstring} {body : exp}
    (g : ∀ a va, A a va → ∀ b vb, S b → B b vb → Eval (EV [(y, vb), (x, va), (f0, Recclosure E [(f0, x, Fun y body)] f0)] E) body (C (f a b))) :
    Arrow A (Arrow (fun b w => S b ∧ B b w) C) f (Recclosure E [(f0, x, Fun y body)] f0) := by
  intro a va ha rs po
  have h : Eval (EV [(x, va), (f0, Recclosure E [(f0, x, Fun y body)] f0)] E) (Fun y body) (Arrow (fun b w => S b ∧ B b w) C (f a)) :=
    fn fun b vb hb => g a va ha b vb hb.1 hb.2
  obtain ⟨u, more, po', hu, hp⟩ := h rs po
  refine ⟨_, Fun y body, more, po', u, ?_, hu, hp⟩
  simp only [do_opapp, find_recfun, MAP, build_rec_env, FOLDR]
  simp only [EV, alist_to_ns, nsBind]
  cases E with | mk a b => cases a; simp [nsAppend, ALL_DISTINCT]
theorem recWf {α β γ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {f : α → β → γ} (m : β → Nat) {E : sem_env v} {f0 x y : mlstring} {body : exp}
    (g : ∀ b, Arrow A (Arrow (fun c w => m c < m b ∧ B c w) C) f (Recclosure E [(f0, x, Fun y body)] f0) →
      ∀ vb, B b vb → ∀ a va, A a va → Eval (EV [(y, vb), (x, va), (f0, Recclosure E [(f0, x, Fun y body)] f0)] E) body (C (f a b))) :
    Arrow A (Arrow B C) f (Recclosure E [(f0, x, Fun y body)] f0) := by
  have all : ∀ n b, m b ≤ n → ∀ vb, B b vb → ∀ a va, A a va → Eval (EV [(y, vb), (x, va), (f0, Recclosure E [(f0, x, Fun y body)] f0)] E) body (C (f a b)) := by
    intro n
    induction n with
    | zero => intro b hb; exact g b (recArrow (fun c => m c < m b) fun _ _ _ c _ h => absurd h (by omega))
    | succ n ih => intro b hb; exact g b (recArrow (fun c => m c < m b) fun a va ha c vc h hc => ih c (by omega) vc hc a va ha)
  have := recArrow (A := A) (B := B) (C := C) (f := f) (E := E) (f0 := f0) (x := x) (y := y) (body := body) (fun _ => True) fun a va ha b vb _ hb => all _ b (Nat.le_refl _) vb hb a va ha
  simpa only [true_and] using this
theorem pairE {α β : Type} {A : α → v → Prop} {B : β → v → Prop} {a : α} {b : β} {L E e d} (h : Eval (EV L E) e (A a)) (g : Eval (EV L E) d (B b)) :
    Eval (EV L E) (Con none [e, d]) (PAIR_TYPE A B (a, b)) := tup (Args.cons h (Args.cons g (Args.nil fun w hw u hu => ⟨u, w, rfl, hu, hw⟩)))
theorem nilE {α : Type} {A : α → v → Prop} {L E} (k : look E.c (.Short (implode (lit "[]"))) = some (0, TypeStamp (implode (lit "[]")) 1 0)) :
    Eval (EV L E) (Con (some (.Short (implode (lit "[]")))) []) (LIST_TYPE A []) := con k (Args.nil rfl)
theorem consE {α : Type} {A : α → v → Prop} {a : α} {l : List α} {L E e d} (k : look E.c (.Short (implode (lit "::"))) = some (2, TypeStamp (implode (lit "::")) 1 1))
    (h : Eval (EV L E) e (A a)) (g : Eval (EV L E) d (LIST_TYPE A l)) : Eval (EV L E) (Con (some (.Short (implode (lit "::")))) [e, d]) (LIST_TYPE A (a :: l)) :=
  con k (Args.cons h (Args.cons g (Args.nil fun w hw u hu => ⟨u, w, rfl, hu, hw⟩)))
abbrev treeT : Tbl := [(.Short (implode (lit "[]")), 0, implode (lit "[]"), 1, 0), (.Short (implode (lit "::")), 2, implode (lit "::"), 1, 1)]
end Aux.CodeProof
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warn.sorry false
open Classical
namespace decodeProg
open HOL
open AstProg (ARITH_TYPE DIV_ROUND_TYPE LIT_TYPE OPB_TYPE OP_TYPE PRIM_TYPE_TYPE SHIFT_TYPE TEST_TYPE THUNK_MODE_TYPE THUNK_OP_TYPE WORD_SIZE_TYPE)
open asm (arch_width)
open ast (arith div_round opb prim_type shift test thunk_mode thunk_op word_size)
open backend_common (opw smallnum_op tra)
open backend_enc_dec (asm_arch_width_dec asm_arch_width_dec' ast_arith_dec' ast_div_round_dec' ast_lit_dec' ast_op_dec' ast_opb_dec' ast_prim_type_dec' ast_shift_dec' ast_test_dec' ast_thunk_mode_dec' ast_thunk_op_dec' ast_word_size_dec' backend_common_opw_dec' backend_common_smallnum_op_dec' backend_common_tra_dec' backend_config_dec bvi_exp_dec bvi_exp_dec' bvl_exp_dec bvl_exp_dec' bvl_to_bvi_config_dec closLang_block_op_dec' closLang_const_dec closLang_const_dec' closLang_const_part_dec' closLang_exp_dec closLang_exp_dec' closLang_glob_op_dec' closLang_int_op_dec' closLang_mem_op_dec' closLang_op_dec' closLang_word_op_dec' clos_known_config_dec clos_known_val_approx_dec clos_known_val_approx_dec' clos_to_bvl_config_dec data_to_word_config_dec data_to_word_gc_kind_dec data_to_word_gc_kind_dec' decode_backend_config ffi_ffiname_dec ffi_ffiname_dec' ffi_shmem_op_dec' flat_pattern_config_dec fpSem_fp_bop_dec' fpSem_fp_cmp_dec' fpSem_fp_top_dec' fpSem_fp_uop_dec' lab_to_target_config_dec lab_to_target_shmem_info_num_dec mlstring_dec' presLang_tap_config_dec presLang_tap_config_dec' source_to_flat_config_dec source_to_flat_environment_dec source_to_flat_environment_store_dec source_to_flat_glob_info_dec' source_to_flat_next_indices_dec source_to_flat_var_name_dec source_to_flat_var_name_dec' stack_to_lab_config_dec word8_dec' word_to_stack_config_dec word_to_word_config_dec)
open closLang (block_op const const_part glob_op int_op mem_op word_op)
open clos_known (val_approx)
open data_to_word (gc_kind)
open explorerProg (BACKEND_COMMON_OPW_TYPE BACKEND_COMMON_SMALLNUM_OP_TYPE BACKEND_COMMON_TRA_TYPE BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_BLOCK_OP_TYPE CLOSLANG_CONST_PART_TYPE CLOSLANG_CONST_TYPE CLOSLANG_EXP_TYPE CLOSLANG_GLOB_OP_TYPE CLOSLANG_INT_OP_TYPE CLOSLANG_MEM_OP_TYPE CLOSLANG_OP_TYPE CLOSLANG_WORD_OP_TYPE FPSEM_FP_BOP_TYPE FPSEM_FP_CMP_TYPE FPSEM_FP_TOP_TYPE FPSEM_FP_UOP_TYPE)
open ffi (ffiname shmem_op)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open from_labProg (ASM_ARCH_WIDTH_TYPE BACKEND_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_VAL_APPROX_TYPE CLOS_TO_BVL_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_GC_KIND_TYPE FFI_FFINAME_TYPE FFI_SHMEM_OP_TYPE FLAT_PATTERN_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE NAMESPACE_NAMESPACE_TYPE PRESLANG_TAP_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_GLOB_INFO_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE STACK_TO_LAB_CONFIG_TYPE WORD_TO_STACK_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open lab_to_target (shmem_info_num)
open ml_translator (Arrow BOOL CHAR INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE WORD)
open mlstring (mlstring)
open num_list_enc_dec (bool_dec char_dec chars_to_nums chars_to_nums_acc dec_next int_dec list_dec mlstring_dec namespace_dec namespace_dec' namespace_dec'_list num_dec option_dec prod_dec safe_chr safe_chr_list spt_dec spt_dec' spt_dec'' string_dec sum_dec take_pad unit_dec word_dec)
open num_tree_enc_dec (bool_dec' chr_dec' int_dec' list_chr_dec' nth num_dec' num_tree num_tree_dec num_tree_dec' option_dec' pair_dec' word64_dec')
open presLang (tap_config)
open semanticPrimitives (v)
open source_to_flat (environment environment_store glob_info next_indices var_name)
open std_prelude (OPTION_TYPE SUM_TYPE)



set_option autoImplicit false
open inferProg (inferProg_env_104)
open Aux.CodeProof ast semanticPrimitives ml_translator ml_prog «namespace» mlstring

theorem tree_c1_a : look (merge_env decodeProg_env_17 (merge_env inferProg_env_104 init_env)).c (.Short (implode (lit "[]"))) = some (0, TypeStamp (implode (lit "[]")) 1 0) := by kernel_rfl
theorem tree_c2_a : look (merge_env decodeProg_env_17 (merge_env inferProg_env_104 init_env)).c (.Short (implode (lit "::"))) = some (2, TypeStamp (implode (lit "::")) 1 1) := by kernel_rfl
theorem tree_c3_a : look (merge_env decodeProg_env_17 (merge_env inferProg_env_104 init_env)).c (.Short (implode (lit "Tree"))) = some (2, TypeStamp (implode (lit "Tree")) 182 0) := by kernel_rfl

theorem tree_c1_b : look (merge_env decodeProg_env_36 (merge_env inferProg_env_104 init_env)).c (.Short (implode (lit "[]"))) = some (0, TypeStamp (implode (lit "[]")) 1 0) := by kernel_rfl
theorem tree_c2_b : look (merge_env decodeProg_env_36 (merge_env inferProg_env_104 init_env)).c (.Short (implode (lit "::"))) = some (2, TypeStamp (implode (lit "::")) 1 1) := by kernel_rfl
theorem tree_c3_b : look (merge_env decodeProg_env_36 (merge_env inferProg_env_104 init_env)).c (.Short (implode (lit "Tree"))) = some (2, TypeStamp (implode (lit "Tree")) 182 0) := by kernel_rfl

theorem num_tree_dec'_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM))) num_tree_dec' num_tree_dec'_v := by
  have ok : Ok (merge_env decodeProg_env_17 (merge_env inferProg_env_104 init_env)).c treeT := ⟨tree_c1_a, tree_c2_a, trivial⟩
  refine recWf (m := List.length) ?_
  intro ns ih vb hb c va ha
  rw [num_tree_enc_dec.num_tree_dec'_def]
  refine ite (p := c = 0) (Eval_NUM_EQ _ _ _ _ _ (loc rfl ha) (num 0)) (fun h => ?_) (fun h => ?_)
  · rw [if_pos h]; exact pairE (nilE tree_c1_a) (loc rfl hb)
  · rw [if_neg h]
    refine matV treeT ok rfl (w := vb) rfl ?_
    match ns, hb with
    | [], hb => cases hb; exact row rfl rfl (pairE (nilE tree_c1_a) (loc rfl rfl))
    | t :: v1, hb =>
      have hb0 := hb
      obtain ⟨wt, wr, rfl, ht, hr⟩ := hb
      refine row rfl rfl ?_
      refine matV treeT ok rfl (w := wr) rfl ?_
      match v1, hr with
      | [], hr => cases hr; exact row rfl rfl (pairE (nilE tree_c1_a) (loc rfl hb0))
      | v2 :: v3, hr =>
        obtain ⟨w2, w3, rfl, h2, h3⟩ := hr
        refine row rfl rfl ?_
        have len := num_tree_enc_dec.dec_ok_num_tree_dec' v2 v3
        dsimp only
        refine letE (A := fun x w => x = num_tree_dec' v2 v3 ∧ PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM) x w) (s := num_tree_dec' v2 v3)
          (F := fun x => PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM) (num_tree.Tree t x.1 :: (num_tree_dec' (c - 1) x.2).1, (num_tree_dec' (c - 1) x.2).2))
          (castP (app (app (loc rfl ih) (loc rfl h2)) (loc rfl ⟨by simp only [List.length_cons]; omega, h3⟩)) (by simp)) ?_
        rintro x w ⟨hx, hw⟩
        obtain ⟨wa, wb, rfl, hwa, hwb⟩ := hw
        refine matV treeT ok rfl (w := .Conv none [wa, wb]) rfl (row rfl rfl ?_)
        have len2 : x.2.length < (t :: v2 :: v3).length := by
          rw [hx]; have := len; simp only [HOL.LENGTH, List.length_cons] at *; omega
        refine letE (A := PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM)) (s := num_tree_dec' (c - 1) x.2)
          (F := fun y => PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM) (num_tree.Tree t x.1 :: y.1, y.2))
          (app (app (loc rfl ih) (Eval_NUM_SUB_check' _ _ _ _ _ (loc rfl ha) (num 1))) (loc rfl ⟨len2, hwb⟩)) ?_
        rintro y w ⟨wc, wd, rfl, hwc, hwd⟩
        refine matV treeT ok rfl (w := .Conv none [wc, wd]) rfl (row rfl rfl ?_)
        exact pairE (consE tree_c2_a (con tree_c3_a (Args.cons (loc rfl ht) (Args.cons (loc rfl hwa) (Args.nil fun w hw u hu => by rw [NUM_TREE_ENC_DEC_NUM_TREE_TYPE]; exact ⟨u, w, rfl, hu, hw⟩)))) (loc rfl hwc)) (loc rfl hwd)

theorem num_tree_dec'_1_v_thm :
    Arrow NUM (Arrow (LIST_TYPE NUM) (PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM))) num_tree_dec' num_tree_dec'_1_v := by
  have ok : Ok (merge_env decodeProg_env_36 (merge_env inferProg_env_104 init_env)).c treeT := ⟨tree_c1_b, tree_c2_b, trivial⟩
  refine recWf (m := List.length) ?_
  intro ns ih vb hb c va ha
  rw [num_tree_enc_dec.num_tree_dec'_def]
  refine ite (p := c = 0) (Eval_NUM_EQ _ _ _ _ _ (loc rfl ha) (num 0)) (fun h => ?_) (fun h => ?_)
  · rw [if_pos h]; exact pairE (nilE tree_c1_b) (loc rfl hb)
  · rw [if_neg h]
    refine matV treeT ok rfl (w := vb) rfl ?_
    match ns, hb with
    | [], hb => cases hb; exact row rfl rfl (pairE (nilE tree_c1_b) (loc rfl rfl))
    | t :: v1, hb =>
      have hb0 := hb
      obtain ⟨wt, wr, rfl, ht, hr⟩ := hb
      refine row rfl rfl ?_
      refine matV treeT ok rfl (w := wr) rfl ?_
      match v1, hr with
      | [], hr => cases hr; exact row rfl rfl (pairE (nilE tree_c1_b) (loc rfl hb0))
      | v2 :: v3, hr =>
        obtain ⟨w2, w3, rfl, h2, h3⟩ := hr
        refine row rfl rfl ?_
        have len := num_tree_enc_dec.dec_ok_num_tree_dec' v2 v3
        dsimp only
        refine letE (A := fun x w => x = num_tree_dec' v2 v3 ∧ PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM) x w) (s := num_tree_dec' v2 v3)
          (F := fun x => PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM) (num_tree.Tree t x.1 :: (num_tree_dec' (c - 1) x.2).1, (num_tree_dec' (c - 1) x.2).2))
          (castP (app (app (loc rfl ih) (loc rfl h2)) (loc rfl ⟨by simp only [List.length_cons]; omega, h3⟩)) (by simp)) ?_
        rintro x w ⟨hx, hw⟩
        obtain ⟨wa, wb, rfl, hwa, hwb⟩ := hw
        refine matV treeT ok rfl (w := .Conv none [wa, wb]) rfl (row rfl rfl ?_)
        have len2 : x.2.length < (t :: v2 :: v3).length := by
          rw [hx]; have := len; simp only [HOL.LENGTH, List.length_cons] at *; omega
        refine letE (A := PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM)) (s := num_tree_dec' (c - 1) x.2)
          (F := fun y => PAIR_TYPE (LIST_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE) (LIST_TYPE NUM) (num_tree.Tree t x.1 :: y.1, y.2))
          (app (app (loc rfl ih) (Eval_NUM_SUB_check' _ _ _ _ _ (loc rfl ha) (num 1))) (loc rfl ⟨len2, hwb⟩)) ?_
        rintro y w ⟨wc, wd, rfl, hwc, hwd⟩
        refine matV treeT ok rfl (w := .Conv none [wc, wd]) rfl (row rfl rfl ?_)
        exact pairE (consE tree_c2_b (con tree_c3_b (Args.cons (loc rfl ht) (Args.cons (loc rfl hwa) (Args.nil fun w hw u hu => by rw [NUM_TREE_ENC_DEC_NUM_TREE_TYPE]; exact ⟨u, w, rfl, hu, hw⟩)))) (loc rfl hwc)) (loc rfl hwd)
end decodeProg
open Aux.CodeProof
code_rel mlstring.mlstring ml_translator.STRING_TYPE
code_rel List ml_translator.LIST_TYPE
code_rel Prod ml_translator.PAIR_TYPE
code_rel Sum std_prelude.SUM_TYPE
code_rel Option std_prelude.OPTION_TYPE
code_rel Nat ml_translator.NUM
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option warn.sorry false
open Classical
namespace decodeProg
open HOL
open AstProg (ARITH_TYPE DIV_ROUND_TYPE LIT_TYPE OPB_TYPE OP_TYPE PRIM_TYPE_TYPE SHIFT_TYPE TEST_TYPE THUNK_MODE_TYPE THUNK_OP_TYPE WORD_SIZE_TYPE)
open asm (arch_width)
open ast (arith div_round opb prim_type shift test thunk_mode thunk_op word_size)
open backend_common (opw smallnum_op tra)
open backend_enc_dec (asm_arch_width_dec asm_arch_width_dec' ast_arith_dec' ast_div_round_dec' ast_lit_dec' ast_op_dec' ast_opb_dec' ast_prim_type_dec' ast_shift_dec' ast_test_dec' ast_thunk_mode_dec' ast_thunk_op_dec' ast_word_size_dec' backend_common_opw_dec' backend_common_smallnum_op_dec' backend_common_tra_dec' backend_config_dec bvi_exp_dec bvi_exp_dec' bvl_exp_dec bvl_exp_dec' bvl_to_bvi_config_dec closLang_block_op_dec' closLang_const_dec closLang_const_dec' closLang_const_part_dec' closLang_exp_dec closLang_exp_dec' closLang_glob_op_dec' closLang_int_op_dec' closLang_mem_op_dec' closLang_op_dec' closLang_word_op_dec' clos_known_config_dec clos_known_val_approx_dec clos_known_val_approx_dec' clos_to_bvl_config_dec data_to_word_config_dec data_to_word_gc_kind_dec data_to_word_gc_kind_dec' decode_backend_config ffi_ffiname_dec ffi_ffiname_dec' ffi_shmem_op_dec' flat_pattern_config_dec fpSem_fp_bop_dec' fpSem_fp_cmp_dec' fpSem_fp_top_dec' fpSem_fp_uop_dec' lab_to_target_config_dec lab_to_target_shmem_info_num_dec mlstring_dec' presLang_tap_config_dec presLang_tap_config_dec' source_to_flat_config_dec source_to_flat_environment_dec source_to_flat_environment_store_dec source_to_flat_glob_info_dec' source_to_flat_next_indices_dec source_to_flat_var_name_dec source_to_flat_var_name_dec' stack_to_lab_config_dec word8_dec' word_to_stack_config_dec word_to_word_config_dec)
open closLang (block_op const const_part glob_op int_op mem_op word_op)
open clos_known (val_approx)
open data_to_word (gc_kind)
open explorerProg (BACKEND_COMMON_OPW_TYPE BACKEND_COMMON_SMALLNUM_OP_TYPE BACKEND_COMMON_TRA_TYPE BVI_EXP_TYPE BVL_EXP_TYPE CLOSLANG_BLOCK_OP_TYPE CLOSLANG_CONST_PART_TYPE CLOSLANG_CONST_TYPE CLOSLANG_EXP_TYPE CLOSLANG_GLOB_OP_TYPE CLOSLANG_INT_OP_TYPE CLOSLANG_MEM_OP_TYPE CLOSLANG_OP_TYPE CLOSLANG_WORD_OP_TYPE FPSEM_FP_BOP_TYPE FPSEM_FP_CMP_TYPE FPSEM_FP_TOP_TYPE FPSEM_FP_UOP_TYPE)
open ffi (ffiname shmem_op)
open fpSem (fp_bop fp_cmp_t fp_top fp_uop)
open from_labProg (ASM_ARCH_WIDTH_TYPE BACKEND_CONFIG_TYPE BVL_TO_BVI_CONFIG_TYPE CLOS_KNOWN_CONFIG_TYPE CLOS_KNOWN_VAL_APPROX_TYPE CLOS_TO_BVL_CONFIG_TYPE DATA_TO_WORD_CONFIG_TYPE DATA_TO_WORD_GC_KIND_TYPE FFI_FFINAME_TYPE FFI_SHMEM_OP_TYPE FLAT_PATTERN_CONFIG_TYPE LAB_TO_TARGET_CONFIG_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE NAMESPACE_NAMESPACE_TYPE PRESLANG_TAP_CONFIG_TYPE SOURCE_TO_FLAT_CONFIG_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE SOURCE_TO_FLAT_GLOB_INFO_TYPE SOURCE_TO_FLAT_NEXT_INDICES_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE STACK_TO_LAB_CONFIG_TYPE WORD_TO_STACK_CONFIG_TYPE WORD_TO_WORD_CONFIG_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open lab_to_target (shmem_info_num)
open ml_translator (Arrow BOOL CHAR INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE WORD)
open mlstring (mlstring)
open num_list_enc_dec (bool_dec char_dec chars_to_nums chars_to_nums_acc dec_next int_dec list_dec mlstring_dec namespace_dec namespace_dec' namespace_dec'_list num_dec option_dec prod_dec safe_chr safe_chr_list spt_dec spt_dec' spt_dec'' string_dec sum_dec take_pad unit_dec word_dec)
open num_tree_enc_dec (bool_dec' chr_dec' int_dec' list_chr_dec' nth num_dec' num_tree num_tree_dec num_tree_dec' option_dec' pair_dec' word64_dec')
open presLang (tap_config)
open semanticPrimitives (v)
open source_to_flat (environment environment_store glob_info next_indices var_name)
open std_prelude (OPTION_TYPE SUM_TYPE)


macro "code_side" : tactic => `(tactic| all_goals first
  | infer_instance | exact ⟨[]⟩ | exact ⟨Classical.choice inferInstance⟩ | assumption | exact ⟨by assumption⟩ | exact ⟨default⟩ | trace_state)
/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE (LIST_TYPE NUM)) num_tree_dec num_tree_dec_v -/
theorem num_tree_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE (LIST_TYPE NUM)) num_tree_dec num_tree_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE CLOSLANG_CONST_TYPE (LIST_TYPE NUM)) closLang_const_dec closlang_const_dec_v -/
theorem closlang_const_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE CLOSLANG_CONST_TYPE (LIST_TYPE NUM)) closLang_const_dec closlang_const_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE (LIST_TYPE NUM)) num_tree_dec num_tree_dec_1_v -/
theorem num_tree_dec_1_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE NUM_TREE_ENC_DEC_NUM_TREE_TYPE (LIST_TYPE NUM)) num_tree_dec num_tree_dec_1_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE (LIST_TYPE NUM)) source_to_flat_var_name_dec
    source_to_flat_var_name_dec_v -/
theorem source_to_flat_var_name_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE (LIST_TYPE NUM)) source_to_flat_var_name_dec
      source_to_flat_var_name_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE (LIST_TYPE NUM)) source_to_flat_environment_dec
    source_to_flat_environment_dec_v -/
theorem source_to_flat_environment_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE (LIST_TYPE NUM)) source_to_flat_environment_dec
      source_to_flat_environment_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE (LIST_TYPE NUM))
    source_to_flat_environment_store_dec source_to_flat_environment_store_dec_v -/
theorem source_to_flat_environment_store_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE (LIST_TYPE NUM))
      source_to_flat_environment_store_dec source_to_flat_environment_store_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE NUM)) source_to_flat_config_dec
    source_to_flat_config_dec_v -/
theorem source_to_flat_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE SOURCE_TO_FLAT_CONFIG_TYPE (LIST_TYPE NUM)) source_to_flat_config_dec
      source_to_flat_config_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE ASM_ARCH_WIDTH_TYPE (LIST_TYPE NUM)) asm_arch_width_dec asm_arch_width_dec_v -/
theorem asm_arch_width_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE ASM_ARCH_WIDTH_TYPE (LIST_TYPE NUM)) asm_arch_width_dec asm_arch_width_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE DATA_TO_WORD_GC_KIND_TYPE (LIST_TYPE NUM)) data_to_word_gc_kind_dec
    data_to_word_gc_kind_dec_v -/
theorem data_to_word_gc_kind_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE DATA_TO_WORD_GC_KIND_TYPE (LIST_TYPE NUM)) data_to_word_gc_kind_dec
      data_to_word_gc_kind_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE DATA_TO_WORD_CONFIG_TYPE (LIST_TYPE NUM)) data_to_word_config_dec
    data_to_word_config_dec_v -/
theorem data_to_word_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE DATA_TO_WORD_CONFIG_TYPE (LIST_TYPE NUM)) data_to_word_config_dec
      data_to_word_config_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE PRESLANG_TAP_CONFIG_TYPE (LIST_TYPE NUM)) presLang_tap_config_dec
    preslang_tap_config_dec_v -/
theorem preslang_tap_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE PRESLANG_TAP_CONFIG_TYPE (LIST_TYPE NUM)) presLang_tap_config_dec
      preslang_tap_config_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE BVL_EXP_TYPE (LIST_TYPE NUM)) bvl_exp_dec bvl_exp_dec_v -/
theorem bvl_exp_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE BVL_EXP_TYPE (LIST_TYPE NUM)) bvl_exp_dec bvl_exp_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE BVI_EXP_TYPE (LIST_TYPE NUM)) bvi_exp_dec bvi_exp_dec_v -/
theorem bvi_exp_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE BVI_EXP_TYPE (LIST_TYPE NUM)) bvi_exp_dec bvi_exp_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE BVL_TO_BVI_CONFIG_TYPE (LIST_TYPE NUM)) bvl_to_bvi_config_dec bvl_to_bvi_config_dec_v -/
theorem bvl_to_bvi_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE BVL_TO_BVI_CONFIG_TYPE (LIST_TYPE NUM)) bvl_to_bvi_config_dec bvl_to_bvi_config_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE CLOS_KNOWN_VAL_APPROX_TYPE (LIST_TYPE NUM)) clos_known_val_approx_dec
    clos_known_val_approx_dec_v -/
theorem clos_known_val_approx_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE CLOS_KNOWN_VAL_APPROX_TYPE (LIST_TYPE NUM)) clos_known_val_approx_dec
      clos_known_val_approx_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE CLOS_KNOWN_CONFIG_TYPE (LIST_TYPE NUM)) clos_known_config_dec clos_known_config_dec_v -/
theorem clos_known_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE CLOS_KNOWN_CONFIG_TYPE (LIST_TYPE NUM)) clos_known_config_dec clos_known_config_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE CLOSLANG_EXP_TYPE (LIST_TYPE NUM)) closLang_exp_dec closlang_exp_dec_v -/
theorem closlang_exp_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE CLOSLANG_EXP_TYPE (LIST_TYPE NUM)) closLang_exp_dec closlang_exp_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE CLOS_TO_BVL_CONFIG_TYPE (LIST_TYPE NUM)) clos_to_bvl_config_dec clos_to_bvl_config_dec_v -/
theorem clos_to_bvl_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE CLOS_TO_BVL_CONFIG_TYPE (LIST_TYPE NUM)) clos_to_bvl_config_dec
      clos_to_bvl_config_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE FFI_FFINAME_TYPE (LIST_TYPE NUM)) ffi_ffiname_dec ffi_ffiname_dec_v -/
theorem ffi_ffiname_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE FFI_FFINAME_TYPE (LIST_TYPE NUM)) ffi_ffiname_dec ffi_ffiname_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE LAB_TO_TARGET_CONFIG_TYPE (LIST_TYPE NUM)) lab_to_target_config_dec
    lab_to_target_config_dec_v -/
theorem lab_to_target_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE LAB_TO_TARGET_CONFIG_TYPE (LIST_TYPE NUM)) lab_to_target_config_dec
      lab_to_target_config_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE NUM --> PAIR_TYPE BACKEND_CONFIG_TYPE (LIST_TYPE NUM)) backend_config_dec backend_config_dec_v -/
theorem backend_config_dec_v_thm :
    Arrow (LIST_TYPE NUM) (PAIR_TYPE BACKEND_CONFIG_TYPE (LIST_TYPE NUM)) backend_config_dec backend_config_dec_v := by
  code_proof; code_side

/- HOL4: (LIST_TYPE CHAR --> BACKEND_CONFIG_TYPE) decode_backend_config decode_backend_config_v -/
theorem decode_backend_config_v_thm :
    Arrow (LIST_TYPE CHAR) BACKEND_CONFIG_TYPE decode_backend_config decode_backend_config_v := by
  code_proof; code_side

end decodeProg
