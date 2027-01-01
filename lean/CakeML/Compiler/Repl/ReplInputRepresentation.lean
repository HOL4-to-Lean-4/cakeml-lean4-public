import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplInputRepresentationDefs
import CakeML.Compiler.Repl.AstCanonical
import CakeML.Translator.TypeRepCanonical
import CakeML.Translator.TypeRepPreludeCanonical
import CakeML.Compiler.Repl.ReplInputInit
import CakeML.Compiler.Repl.ReplInputInvariant
import CakeML.Compiler.Repl.ReplInputMetadata
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Compiler.Repl.ReplTypes
import CakeML.Compiler.Repl.EvaluateSkip
import CakeML.Translator.MlProg
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Basis.AstProg
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Inference.Infer
import CakeML.Basis.Pure.Mlstring
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_inputRepresentation
set_option autoImplicit false
open HOL
open AstProg (ARITH_TYPE AST_T_TYPE DEC_TYPE DIV_ROUND_TYPE EXP_TYPE ID_TYPE LIT_TYPE LOCS_TYPE LOP_TYPE OPB_TYPE OP_TYPE PAT_TYPE PRIM_TYPE_TYPE SHAPE_ASSERT_TYPE SHIFT_TYPE TEST_TYPE THUNK_MODE_TYPE THUNK_OP_TYPE WORD_SIZE_TYPE)
open ast (arith ast_t dec div_round exp locs lop op opb pat prim_type shape_assert shift test thunk_mode thunk_op word_size)
open astCanonical (ast_canonical_family_context ast_canonical_primitive_types ast_canonical_representation_stamps ast_canonical_signature ast_canonical_tenvT ast_canonical_type_names)
open evaluate_skip (stamp_rel v_rel)
open ffi (ffi_state)
open infer (inf_env)
open ml_prog (init_env)
open ml_translator (LIST_TYPE STRING_TYPE)
open mlstring (implode mlstring)
open repl_init_types (repl_dec_type_id repl_input_type repl_prog_env repl_prog_types repl_sum_type_id)
open repl_inputInit (input_repl_decl_env input_repl_state)
open repl_inputInvariant (catalogue_matches catalogue_stamps input_stamp_fix trusted_input_value)
open repl_inputMetadata (repl_input_catalogue repl_input_slots repl_option_type_id)
open repl_types (check_ref_types repl_types simple_type)
open semanticPrimitives (Refv TypeStamp extend_dec_env sem_env stamp state store_assign store_lookup store_v v)
open std_prelude (SUM_TYPE)
open typeRepCanonical (instantiated_datatype_signature type_rep_complete)
open typeRepPreludeCanonical (option_rep_signature sum_rep_signature)
open typeSoundInvariants (ctMap_has_lists ctMap_ok datatype_signature store_t type_v)
open typeSystem (Tapp Tlist Tstring Tvar prim_type_nums t)

/- HOL4: (¬MEM (repl_ast_canonical_id «lit») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «lit») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «lit»)) ∧
  (¬MEM (repl_ast_canonical_id «id») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «id») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «id»)) ∧
  (¬MEM (repl_ast_canonical_id «ast_t») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «ast_t») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «ast_t»)) ∧
  (¬MEM (repl_ast_canonical_id «pat») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «pat») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «pat»)) ∧
  (¬MEM (repl_ast_canonical_id «lop») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «lop») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «lop»)) ∧
  (¬MEM (repl_ast_canonical_id «shift») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «shift») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «shift»)) ∧
  (¬MEM (repl_ast_canonical_id «word_size») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «word_size») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «word_size»)) ∧
  (¬MEM (repl_ast_canonical_id «prim_type») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «prim_type») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «prim_type»)) ∧
  (¬MEM (repl_ast_canonical_id «div_round») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «div_round») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «div_round»)) ∧
  (¬MEM (repl_ast_canonical_id «arith») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «arith») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «arith»)) ∧
  (¬MEM (repl_ast_canonical_id «opb») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «opb») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «opb»)) ∧
  (¬MEM (repl_ast_canonical_id «test») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «test») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «test»)) ∧
  (¬MEM (repl_ast_canonical_id «thunk_mode») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «thunk_mode») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «thunk_mode»)) ∧
  (¬MEM (repl_ast_canonical_id «thunk_op») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «thunk_op») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «thunk_op»)) ∧
  (¬MEM (repl_ast_canonical_id «op») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «op») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «op»)) ∧
  (¬MEM (repl_ast_canonical_id «locs») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «locs») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «locs»)) ∧
  (¬MEM (repl_ast_canonical_id «shape_assert») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «shape_assert») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «shape_assert»)) ∧
  (¬MEM (repl_ast_canonical_id «exp») prim_type_nums ∧
   FLOOKUP repl_input_catalogue (repl_ast_canonical_id «exp») =
   SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «exp»)) ∧
  ¬MEM (repl_ast_canonical_id «dec») prim_type_nums ∧
  FLOOKUP repl_input_catalogue (repl_ast_canonical_id «dec») =
  SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) «dec») -/
theorem repl_ast_canonical_catalogue_entries :
    (¬IN (repl_ast_canonical_id (implode (lit "lit"))) (LIST_TO_SET prim_type_nums) ∧
        FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "lit"))) =
          some
            (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
              (implode (lit "lit")))) ∧
      (¬IN (repl_ast_canonical_id (implode (lit "id"))) (LIST_TO_SET prim_type_nums) ∧
          FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "id"))) =
            some
              (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                (implode (lit "id")))) ∧
        (¬IN (repl_ast_canonical_id (implode (lit "ast_t"))) (LIST_TO_SET prim_type_nums) ∧
            FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "ast_t"))) =
              some
                (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                  (implode (lit "ast_t")))) ∧
          (¬IN (repl_ast_canonical_id (implode (lit "pat"))) (LIST_TO_SET prim_type_nums) ∧
              FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "pat"))) =
                some
                  (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                    (implode (lit "pat")))) ∧
            (¬IN (repl_ast_canonical_id (implode (lit "lop"))) (LIST_TO_SET prim_type_nums) ∧
                FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "lop"))) =
                  some
                    (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                      (implode (lit "lop")))) ∧
              (¬IN (repl_ast_canonical_id (implode (lit "shift"))) (LIST_TO_SET prim_type_nums) ∧
                  FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "shift"))) =
                    some
                      (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                        (implode (lit "shift")))) ∧
                (¬IN (repl_ast_canonical_id (implode (lit "word_size"))) (LIST_TO_SET prim_type_nums) ∧
                    FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "word_size"))) =
                      some
                        (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                          (implode (lit "word_size")))) ∧
                  (¬IN (repl_ast_canonical_id (implode (lit "prim_type"))) (LIST_TO_SET prim_type_nums) ∧
                      FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "prim_type"))) =
                        some
                          (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                            (implode (lit "prim_type")))) ∧
                    (¬IN (repl_ast_canonical_id (implode (lit "div_round"))) (LIST_TO_SET prim_type_nums) ∧
                        FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "div_round"))) =
                          some
                            (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                              (implode (lit "div_round")))) ∧
                      (¬IN (repl_ast_canonical_id (implode (lit "arith"))) (LIST_TO_SET prim_type_nums) ∧
                          FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "arith"))) =
                            some
                              (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                (implode (lit "arith")))) ∧
                        (¬IN (repl_ast_canonical_id (implode (lit "opb"))) (LIST_TO_SET prim_type_nums) ∧
                            FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "opb"))) =
                              some
                                (ast_canonical_signature
                                  (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                  (implode (lit "opb")))) ∧
                          (¬IN (repl_ast_canonical_id (implode (lit "test"))) (LIST_TO_SET prim_type_nums) ∧
                              FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "test"))) =
                                some
                                  (ast_canonical_signature
                                    (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                    (implode (lit "test")))) ∧
                            (¬IN (repl_ast_canonical_id (implode (lit "thunk_mode"))) (LIST_TO_SET prim_type_nums) ∧
                                FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "thunk_mode"))) =
                                  some
                                    (ast_canonical_signature
                                      (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                      (implode (lit "thunk_mode")))) ∧
                              (¬IN (repl_ast_canonical_id (implode (lit "thunk_op"))) (LIST_TO_SET prim_type_nums) ∧
                                  FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "thunk_op"))) =
                                    some
                                      (ast_canonical_signature
                                        (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                        (implode (lit "thunk_op")))) ∧
                                (¬IN (repl_ast_canonical_id (implode (lit "op"))) (LIST_TO_SET prim_type_nums) ∧
                                    FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "op"))) =
                                      some
                                        (ast_canonical_signature
                                          (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                          (implode (lit "op")))) ∧
                                  (¬IN (repl_ast_canonical_id (implode (lit "locs"))) (LIST_TO_SET prim_type_nums) ∧
                                      FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "locs"))) =
                                        some
                                          (ast_canonical_signature
                                            (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                            (implode (lit "locs")))) ∧
                                    (¬IN (repl_ast_canonical_id (implode (lit "shape_assert")))
                                            (LIST_TO_SET prim_type_nums) ∧
                                        FLOOKUP repl_input_catalogue
                                            (repl_ast_canonical_id (implode (lit "shape_assert"))) =
                                          some
                                            (ast_canonical_signature
                                              (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                              (implode (lit "shape_assert")))) ∧
                                      (¬IN (repl_ast_canonical_id (implode (lit "exp"))) (LIST_TO_SET prim_type_nums) ∧
                                          FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "exp"))) =
                                            some
                                              (ast_canonical_signature
                                                (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                                (implode (lit "exp")))) ∧
                                        ¬IN (repl_ast_canonical_id (implode (lit "dec"))) (LIST_TO_SET prim_type_nums) ∧
                                          FLOOKUP repl_input_catalogue (repl_ast_canonical_id (implode (lit "dec"))) =
                                            some
                                              (ast_canonical_signature
                                                (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
                                                (implode (lit "dec"))) := by
  replayed

/- HOL4: ast_canonical_primitive_types (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) ∧
  nsLookup (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) (Short «list») =
  SOME ([«'a»],Tlist (Tvar «'a»)) ∧
  nsLookup (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) (Short «option») =
  SOME ([«'a»],Tapp [Tvar «'a»] repl_option_type_id) ∧ ¬MEM repl_option_type_id prim_type_nums ∧
  ¬MEM repl_sum_type_id prim_type_nums -/
theorem repl_ast_canonical_namespace :
    ast_canonical_primitive_types (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) ∧
      «namespace».nsLookup (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
            («namespace».Short (implode (lit "list"))) =
          some ([implode (lit "'a")], Tlist (Tvar (implode (lit "'a")))) ∧
        «namespace».nsLookup (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id)
              («namespace».Short (implode (lit "option"))) =
            some ([implode (lit "'a")], Tapp [Tvar (implode (lit "'a"))] repl_option_type_id) ∧
          ¬MEM repl_option_type_id prim_type_nums ∧ ¬MEM repl_sum_type_id prim_type_nums := by
  replayed

/- HOL4: FLOOKUP repl_input_catalogue repl_option_type_id = SOME {(«None»,2,0,[«'a»],[]); («Some»,2,1,[«'a»],[Tvar «'a»])} ∧
  FLOOKUP repl_input_catalogue repl_sum_type_id =
  SOME {(«Inl»,4,0,[«'a»; «'b»],[Tvar «'a»]); («Inr»,4,1,[«'a»; «'b»],[Tvar «'b»])} -/
theorem repl_input_container_catalogue_lookups :
    FLOOKUP repl_input_catalogue repl_option_type_id =
        some
          (INSERT (implode (lit "None"), 2, 0, [implode (lit "'a")], [])
            (INSERT (implode (lit "Some"), 2, 1, [implode (lit "'a")], [Tvar (implode (lit "'a"))]) EMPTY)) ∧
      FLOOKUP repl_input_catalogue repl_sum_type_id =
        some
          (INSERT (implode (lit "Inl"), 4, 0, [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))])
            (INSERT (implode (lit "Inr"), 4, 1, [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))])
              EMPTY)) := by
  replayed

/- HOL4: MEM registered_name ast_canonical_type_names ⇒
  ¬MEM (repl_ast_canonical_id registered_name) prim_type_nums ∧
  FLOOKUP repl_input_catalogue (repl_ast_canonical_id registered_name) =
  SOME (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) registered_name) -/
theorem repl_ast_canonical_catalogue_entry (registered_name : mlstring) :
    MEM registered_name ast_canonical_type_names →
      ¬MEM (repl_ast_canonical_id registered_name) prim_type_nums ∧
        FLOOKUP repl_input_catalogue (repl_ast_canonical_id registered_name) =
          some
            (ast_canonical_signature (ast_canonical_tenvT repl_ast_canonical_base repl_ast_canonical_id) registered_name) := by
  replayed

/- HOL4: datatype_signature ctMap repl_option_type_id = {(«None»,2,0,[«'a»],[]); («Some»,2,1,[«'a»],[Tvar «'a»])} ⇒
  instantiated_datatype_signature [element_ty] ctMap repl_option_type_id = option_rep_signature element_ty -/
theorem repl_input_option_signature (ctMap : fmap stamp (List mlstring × List t × Nat)) (element_ty : t) :
    datatype_signature ctMap repl_option_type_id =
        INSERT (implode (lit "None"), 2, 0, [implode (lit "'a")], [])
          (INSERT (implode (lit "Some"), 2, 1, [implode (lit "'a")], [Tvar (implode (lit "'a"))]) EMPTY) →
      instantiated_datatype_signature [element_ty] ctMap repl_option_type_id = option_rep_signature element_ty := by
  replayed

/- HOL4: datatype_signature ctMap repl_sum_type_id =
  {(«Inl»,4,0,[«'a»; «'b»],[Tvar «'a»]); («Inr»,4,1,[«'a»; «'b»],[Tvar «'b»])} ⇒
  instantiated_datatype_signature [left_ty; right_ty] ctMap repl_sum_type_id = sum_rep_signature left_ty right_ty -/
theorem repl_input_sum_signature (ctMap : fmap stamp (List mlstring × List t × Nat)) (left_ty : t) (right_ty : t) :
    datatype_signature ctMap repl_sum_type_id =
        INSERT (implode (lit "Inl"), 4, 0, [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))])
          (INSERT (implode (lit "Inr"), 4, 1, [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'b"))])
            EMPTY) →
      instantiated_datatype_signature [left_ty, right_ty] ctMap repl_sum_type_id = sum_rep_signature left_ty right_ty := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap ⇒
  ast_canonical_family_context repl_ast_canonical_base repl_ast_canonical_id repl_option_type_id ctMap -/
theorem repl_ast_canonical_context (ctMap : fmap stamp (List mlstring × List t × Nat)) :
    ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap →
      ast_canonical_family_context repl_ast_canonical_base repl_ast_canonical_id repl_option_type_id ctMap := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «lit»)) LIT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [Tstring; Tstring] (repl_ast_canonical_id «id»))
    (ID_TYPE STRING_TYPE STRING_TYPE) ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «ast_t»)) AST_T_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «pat»)) PAT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «lop»)) LOP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «shift»)) SHIFT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «word_size»)) WORD_SIZE_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «prim_type»)) PRIM_TYPE_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «div_round»)) DIV_ROUND_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «arith»)) ARITH_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «opb»)) OPB_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «test»)) TEST_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «thunk_mode»)) THUNK_MODE_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «thunk_op»)) THUNK_OP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «op»)) OP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «locs»)) LOCS_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «shape_assert»)) SHAPE_ASSERT_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «exp»)) EXP_TYPE ∧
  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id «dec»)) DEC_TYPE -/
theorem repl_ast_canonical_family_complete (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap →
      type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "lit")))) LIT_TYPE ∧
        type_rep_complete tvs ctMap tenvS (Tapp [Tstring, Tstring] (repl_ast_canonical_id (implode (lit "id"))))
            (ID_TYPE STRING_TYPE STRING_TYPE) ∧
          type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "ast_t")))) AST_T_TYPE ∧
            type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "pat")))) PAT_TYPE ∧
              type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "lop")))) LOP_TYPE ∧
                type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "shift")))) SHIFT_TYPE ∧
                  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "word_size"))))
                      WORD_SIZE_TYPE ∧
                    type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "prim_type"))))
                        PRIM_TYPE_TYPE ∧
                      type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "div_round"))))
                          DIV_ROUND_TYPE ∧
                        type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "arith"))))
                            ARITH_TYPE ∧
                          type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "opb"))))
                              OPB_TYPE ∧
                            type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "test"))))
                                TEST_TYPE ∧
                              type_rep_complete tvs ctMap tenvS
                                  (Tapp [] (repl_ast_canonical_id (implode (lit "thunk_mode")))) THUNK_MODE_TYPE ∧
                                type_rep_complete tvs ctMap tenvS
                                    (Tapp [] (repl_ast_canonical_id (implode (lit "thunk_op")))) THUNK_OP_TYPE ∧
                                  type_rep_complete tvs ctMap tenvS (Tapp [] (repl_ast_canonical_id (implode (lit "op"))))
                                      OP_TYPE ∧
                                    type_rep_complete tvs ctMap tenvS
                                        (Tapp [] (repl_ast_canonical_id (implode (lit "locs")))) LOCS_TYPE ∧
                                      type_rep_complete tvs ctMap tenvS
                                          (Tapp [] (repl_ast_canonical_id (implode (lit "shape_assert"))))
                                          SHAPE_ASSERT_TYPE ∧
                                        type_rep_complete tvs ctMap tenvS
                                            (Tapp [] (repl_ast_canonical_id (implode (lit "exp")))) EXP_TYPE ∧
                                          type_rep_complete tvs ctMap tenvS
                                            (Tapp [] (repl_ast_canonical_id (implode (lit "dec")))) DEC_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap ⇒
  type_rep_complete tvs ctMap tenvS (Tapp [] (THE (SOME repl_dec_type_id))) DEC_TYPE -/
theorem repl_ast_canonical_dec_complete (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap →
      type_rep_complete tvs ctMap tenvS (Tapp [] (THE (some repl_dec_type_id))) DEC_TYPE := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap ⇒
  type_rep_complete tvs ctMap tenvS (Tlist (Tapp [] repl_dec_type_id)) (LIST_TYPE DEC_TYPE) -/
theorem repl_input_dec_list_complete (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap →
      type_rep_complete tvs ctMap tenvS (Tlist (Tapp [] repl_dec_type_id)) (LIST_TYPE DEC_TYPE) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap ⇒
  type_rep_complete tvs ctMap tenvS repl_input_type (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) -/
theorem repl_input_sum_complete (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) :
    ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap →
      type_rep_complete tvs ctMap tenvS repl_input_type (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) := by
  replayed

/- HOL4: ctMap_ok ctMap ∧ ctMap_has_lists ctMap ∧ catalogue_matches repl_input_catalogue ctMap ∧
  type_v tvs ctMap tenvS value repl_input_type ⇒
  ∃result. SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) result value -/
theorem repl_input_value_canonical (ctMap : fmap stamp (List mlstring × List t × Nat)) (tvs : Nat) (tenvS : fmap Nat store_t) (value : v) :
    ctMap_ok ctMap ∧
        ctMap_has_lists ctMap ∧
          catalogue_matches repl_input_catalogue ctMap ∧ type_v tvs ctMap tenvS value repl_input_type →
      ∃ result, SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) result value := by
  replayed

/- HOL4: ∃signature.
    FLOOKUP repl_input_catalogue repl_sum_type_id = SOME signature ∧ («Inl»,4,0,[«'a»; «'b»],[Tvar «'a»]) ∈ signature -/
theorem repl_source_signature_member :
    ∃ signature,
      FLOOKUP repl_input_catalogue repl_sum_type_id = some signature ∧
        IN (implode (lit "Inl"), 4, 0, [implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))]) signature := by
  replayed

/- HOL4: catalogue_matches repl_input_catalogue ctMap ⇒
  FLOOKUP ctMap (TypeStamp «Inl» 4 0) = SOME ([«'a»; «'b»],[Tvar «'a»],repl_sum_type_id) -/
theorem repl_source_constructor_typing (ctMap : fmap stamp (List mlstring × List t × Nat)) :
    catalogue_matches repl_input_catalogue ctMap →
      FLOOKUP ctMap (TypeStamp (implode (lit "Inl")) 4 0) =
        some ([implode (lit "'a"), implode (lit "'b")], [Tvar (implode (lit "'a"))], repl_sum_type_id) := by
  replayed

/- HOL4: TypeStamp «Inl» 4 0 ∈ catalogue_stamps repl_input_catalogue -/
theorem repl_source_stamp_protected :
    IN (TypeStamp (implode (lit "Inl")) 4 0) (catalogue_stamps repl_input_catalogue) := by
  replayed

/- HOL4: catalogue_matches repl_input_catalogue ctMap ⇒ type_v 0 ctMap tenvS (repl_source_value text) repl_input_type -/
theorem repl_source_value_type (ctMap : fmap stamp (List mlstring × List t × Nat)) (tenvS : fmap Nat store_t) (text : mlstring) :
    catalogue_matches repl_input_catalogue ctMap → type_v 0 ctMap tenvS (repl_source_value text) repl_input_type := by
  replayed

/- HOL4: input_stamp_fix repl_input_catalogue ft ⇒ v_rel fr ft fe (repl_source_value text) (repl_source_value text) -/
theorem repl_source_value_self (ft : fmap Nat Nat) (fr : fmap Nat Nat) (fe : fmap Nat Nat) (text : mlstring) :
    input_stamp_fix repl_input_catalogue ft → v_rel fr ft fe (repl_source_value text) (repl_source_value text) := by
  replayed

/- HOL4: trusted_input_value repl_input_catalogue repl_input_type (repl_source_value text) -/
theorem repl_source_value_trusted (text : mlstring) :
    trusted_input_value repl_input_catalogue repl_input_type (repl_source_value text) := by
  replayed

/- HOL4: EVERY (check_ref_types (FST repl_prog_types) repl_prog_env) repl_rs -/
theorem repl_rs_thm : EVERY (check_ref_types (Prod.fst repl_prog_types) repl_prog_env) repl_rs := by
  replayed

/- HOL4: FLOOKUP repl_input_slots repl_input_location = SOME repl_input_type -/
theorem repl_input_location_type : FLOOKUP repl_input_slots repl_input_location = some repl_input_type := by
  replayed

/- HOL4: input_repl_decl_env +++ init_env = repl_prog_env -/
theorem repl_input_initial_environment : extend_dec_env input_repl_decl_env init_env = repl_prog_env := by
  replayed

/- HOL4: ∀b ffi.
    repl_types repl_input_catalogue repl_input_slots b (ffi,repl_rs)
      (repl_prog_types,input_repl_state ffi,repl_prog_env) -/
theorem repl_input_initial_reachable {ffiT : Type} [Nonempty ffiT] (b : Prop) (ffi : ffi_state ffiT) :
    repl_types repl_input_catalogue repl_input_slots b (ffi, repl_rs)
      (repl_prog_types, input_repl_state ffi, repl_prog_env) := by
  replayed

/- HOL4: repl_types repl_input_catalogue repl_input_slots b (ffi,rs) (input_types,st,env) ∧
  store_assign repl_input_location (Refv (repl_source_value text)) st.refs = SOME new_store ⇒
  repl_types repl_input_catalogue repl_input_slots b (ffi,rs) (input_types,st with refs := new_store,env) -/
theorem repl_input_source_assign {α : Type} [Nonempty α] (b : Prop) (ffi : ffi_state α) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (input_types : inf_env × Nat) (st : state α) (env : sem_env v) (text : mlstring) (new_store : List (store_v v)) :
    repl_types repl_input_catalogue repl_input_slots b (ffi, rs) (input_types, st, env) ∧
        store_assign repl_input_location (Refv (repl_source_value text)) (state.refs st) = some new_store →
      repl_types repl_input_catalogue repl_input_slots b (ffi, rs) (input_types, { st with refs := new_store }, env) := by
  replayed

/- HOL4: set ast_canonical_representation_stamps ⊆ catalogue_stamps repl_input_catalogue -/
theorem repl_input_representation_stamps_protected :
    SUBSET (LIST_TO_SET ast_canonical_representation_stamps) (catalogue_stamps repl_input_catalogue) := by
  replayed

/- HOL4: input_stamp_fix repl_input_catalogue ft ⇒
  ∀stamp. MEM stamp ast_canonical_representation_stamps ⇒ stamp_rel ft fe stamp stamp -/
theorem repl_input_representation_stamp_self (ft : fmap Nat Nat) (fe : fmap Nat Nat) :
    input_stamp_fix repl_input_catalogue ft →
      ∀ (stamp : stamp), MEM stamp ast_canonical_representation_stamps → stamp_rel ft fe stamp stamp := by
  replayed

/- HOL4: input_stamp_fix repl_input_catalogue ft ∧ LIST_TYPE DEC_TYPE decs value ⇒ v_rel fr ft fe value value -/
theorem repl_input_dec_list_self (ft : fmap Nat Nat) (decs : List dec) (value : v) (fr : fmap Nat Nat) (fe : fmap Nat Nat) :
    input_stamp_fix repl_input_catalogue ft ∧ LIST_TYPE DEC_TYPE decs value → v_rel fr ft fe value value := by
  replayed

/- HOL4: input_stamp_fix repl_input_catalogue ft ∧ SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input value ⇒
  v_rel fr ft fe value value -/
theorem repl_input_value_self (ft : fmap Nat Nat) (input : mlstring ⊕ List dec) (value : v) (fr : fmap Nat Nat) (fe : fmap Nat Nat) :
    input_stamp_fix repl_input_catalogue ft ∧ SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input value →
      v_rel fr ft fe value value := by
  replayed

/- HOL4: input_stamp_fix repl_input_catalogue ft ∧ SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input value ∧
  v_rel fr ft fe value physical_value ⇒
  physical_value = value ∧ SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input physical_value -/
theorem repl_input_value_transport (ft : fmap Nat Nat) (input : mlstring ⊕ List dec) (value : v) (fr : fmap Nat Nat) (fe : fmap Nat Nat) (physical_value : v) :
    input_stamp_fix repl_input_catalogue ft ∧
        SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input value ∧ v_rel fr ft fe value physical_value →
      physical_value = value ∧ SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input physical_value := by
  replayed

/- HOL4: repl_types repl_input_catalogue repl_input_slots T (ffi,rs) (input_types,physical,physical_env) ⇒
  ∃input value.
    store_lookup repl_input_location physical.refs = SOME (Refv value) ∧
    SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input value -/
theorem repl_input_read {α : Type} [Nonempty α] (ffi : ffi_state α) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (input_types : inf_env × Nat) (physical : state α) (physical_env : sem_env v) :
    repl_types repl_input_catalogue repl_input_slots True (ffi, rs) (input_types, physical, physical_env) →
      ∃ input value,
        store_lookup repl_input_location (state.refs physical) = some (Refv value) ∧
          SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input value := by
  replayed

end repl_inputRepresentation
