import CakeML.Compiler.Dafny.Translation.Proofs.ResultMonadProgThms
import CakeML.Compiler.Dafny.SexpToDafny
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyCompiler
import CakeML.Compiler.Dafny.Translation.Generated.SexpToDafnyProg
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
open Aux.CodeProof (unEq unEq')
namespace sexp_to_dafnyProg
open HOL
open SexpProg (SEXP_TYPE)
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open dafny_astProg (DAFNY_AST_BIN_OP_TYPE DAFNY_AST_EXP_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_LIT_TYPE DAFNY_AST_MEMBER_DECL_TYPE DAFNY_AST_PROGRAM_TYPE DAFNY_AST_RHS_EXP_TYPE DAFNY_AST_STATEMENT_TYPE DAFNY_AST_TYPE_TYPE DAFNY_AST_UN_OP_TYPE)
open ml_translator (Arrow BOOL INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE)
open mlsexp (sexp)
open mlstring (mlstring)
open semanticPrimitives (v)
open sexp_to_dafny (bad_con dest0 dest1 dest2 dest3 dest5 dest7 dest9 dest_expr dest_fail map_to_exp split to_bin_op to_bool to_exp to_exp_list to_exp_type_tup to_exp_type_tup_lst to_lhs_exp to_lhs_exp_list to_lhs_rhs_exp_tup to_lhs_rhs_exp_tup_list to_lit to_member_decl to_mlstring to_mlstring_type_tup to_mlstring_type_tup_lst to_program to_rhs_exp to_statement to_type to_un_op)
open std_prelude (SUM_TYPE)

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE STRING_TYPE) to_mlstring to_mlstring_v -/
theorem to_mlstring_v_thm : Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE STRING_TYPE) to_mlstring to_mlstring_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE BOOL) to_bool to_bool_v -/
theorem to_bool_v_thm : Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE BOOL) to_bool to_bool_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE INT) to_int to_int_v -/
theorem to_int_v_thm : Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE INT) sexp_to_dafny.to_int to_int_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE SEXP_TYPE)) dest_expr dest_expr_1_v -/
theorem dest_expr_1_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE SEXP_TYPE)) dest_expr dest_expr_1_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE SEXP_TYPE))) split split_1_v -/
theorem split_1_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (LIST_TYPE SEXP_TYPE))) split split_1_v := by
  code_proof; sexp_side

/- HOL4: (NUM --> LIST_TYPE b --> SUM_TYPE STRING_TYPE a) dest_fail dest_fail_v -/
theorem dest_fail_v_thm {β α : Type} (b : β → v → Prop) (a : α → v → Prop) :
    Arrow NUM (Arrow (LIST_TYPE b) (SUM_TYPE STRING_TYPE a)) dest_fail dest_fail_v := by
  code_proof; sexp_side

/- HOL4: (LIST_TYPE a --> SUM_TYPE STRING_TYPE UNIT_TYPE) dest0 dest0_v -/
theorem dest0_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (SUM_TYPE STRING_TYPE UNIT_TYPE) dest0 dest0_v := by
  code_proof; sexp_side

/- HOL4: (LIST_TYPE a --> b --> (a --> LIST_TYPE a --> b) --> b) list_CASE list_case_v -/
theorem list_case_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow b (Arrow (Arrow a (Arrow (LIST_TYPE a) b)) b)) list_CASE list_case_v := by
  code_proof; sexp_side

/- HOL4: (LIST_TYPE a --> SUM_TYPE STRING_TYPE a) dest1 dest1_v -/
theorem dest1_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (SUM_TYPE STRING_TYPE a) dest1 dest1_v := by
  code_proof; sexp_side

/- HOL4: (LIST_TYPE a --> SUM_TYPE STRING_TYPE (PAIR_TYPE a a)) dest2 dest2_v -/
theorem dest2_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (SUM_TYPE STRING_TYPE (PAIR_TYPE a a)) dest2 dest2_v := by
  code_proof; sexp_side

/- HOL4: (LIST_TYPE a --> SUM_TYPE STRING_TYPE (PAIR_TYPE a (PAIR_TYPE a a))) dest3 dest3_v -/
theorem dest3_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (SUM_TYPE STRING_TYPE (PAIR_TYPE a (PAIR_TYPE a a))) dest3 dest3_v := by
  code_proof; sexp_side

/- HOL4: (LIST_TYPE a --> SUM_TYPE STRING_TYPE (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a a))))) dest5 dest5_v -/
theorem dest5_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (SUM_TYPE STRING_TYPE (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a a))))) dest5 dest5_v := by
  code_proof; sexp_side

/- HOL4: (LIST_TYPE a -->
   SUM_TYPE STRING_TYPE (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a a))))))) dest7
    dest7_v -/
theorem dest7_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a)
      (SUM_TYPE STRING_TYPE (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a a))))))) dest7
      dest7_v := by
  code_proof; sexp_side

/- HOL4: (LIST_TYPE a -->
   SUM_TYPE STRING_TYPE
     (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a a)))))))))
    dest9 dest9_v -/
theorem dest9_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a)
      (SUM_TYPE STRING_TYPE
        (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a (PAIR_TYPE a a)))))))))
      dest9 dest9_v := by
  code_proof; sexp_side

/- HOL4: (STRING_TYPE --> SUM_TYPE STRING_TYPE a) bad_con bad_con_v -/
theorem bad_con_v_thm {α : Type} (a : α → v → Prop) :
    Arrow STRING_TYPE (SUM_TYPE STRING_TYPE a) bad_con bad_con_v := by
  code_proof; sexp_side

theorem to_type_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq SEXP_TYPE x1) (SUM_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) to_type to_type_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; sexp_side


/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) to_type to_type_v -/
theorem to_type_v_thm : Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) to_type to_type_v := by
  exact unEq (fun x1 => ((to_type_v.recur _) x1 (Nat.lt_succ_self _)))

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE)) to_mlstring_type_tup
    to_mlstring_type_tup_v -/
theorem to_mlstring_type_tup_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE)) to_mlstring_type_tup
      to_mlstring_type_tup_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE))) to_mlstring_type_tup_lst
    to_mlstring_type_tup_lst_v -/
theorem to_mlstring_type_tup_lst_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE)))
      to_mlstring_type_tup_lst to_mlstring_type_tup_lst_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_UN_OP_TYPE) to_un_op to_un_op_v -/
theorem to_un_op_v_thm : Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_UN_OP_TYPE) to_un_op to_un_op_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_BIN_OP_TYPE) to_bin_op to_bin_op_v -/
theorem to_bin_op_v_thm : Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_BIN_OP_TYPE) to_bin_op to_bin_op_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_LIT_TYPE) to_lit to_lit_1_v -/
theorem to_lit_1_v_thm : Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_LIT_TYPE) to_lit to_lit_1_v := by
  code_proof; sexp_side

theorem to_exp_1_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq SEXP_TYPE x1) (SUM_TYPE STRING_TYPE DAFNY_AST_EXP_TYPE) to_exp to_exp_1_v) ∧
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE SEXP_TYPE) x1) (SUM_TYPE STRING_TYPE (LIST_TYPE DAFNY_AST_EXP_TYPE)) map_to_exp map_to_exp_v) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x1 hm; code_rec; sexp_side
    · intro x1 hm; code_rec; sexp_side


/- HOL4: (LIST_TYPE SEXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE DAFNY_AST_EXP_TYPE)) map_to_exp map_to_exp_v -/
theorem map_to_exp_v_thm :
    Arrow (LIST_TYPE SEXP_TYPE) (SUM_TYPE STRING_TYPE (LIST_TYPE DAFNY_AST_EXP_TYPE)) map_to_exp map_to_exp_v := by
  exact unEq (fun x1 => ((to_exp_1_v.recur _).2 x1 (Nat.lt_succ_self _)))

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_EXP_TYPE) to_exp to_exp_1_v -/
theorem to_exp_1_v_thm : Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_EXP_TYPE) to_exp to_exp_1_v := by
  exact unEq (fun x1 => ((to_exp_1_v.recur _).1 x1 (Nat.lt_succ_self _)))

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE DAFNY_AST_EXP_TYPE)) to_exp_list to_exp_list_v -/
theorem to_exp_list_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DAFNY_AST_EXP_TYPE)) to_exp_list to_exp_list_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (PAIR_TYPE DAFNY_AST_EXP_TYPE DAFNY_AST_TYPE_TYPE)) to_exp_type_tup
    to_exp_type_tup_v -/
theorem to_exp_type_tup_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (PAIR_TYPE DAFNY_AST_EXP_TYPE DAFNY_AST_TYPE_TYPE)) to_exp_type_tup
      to_exp_type_tup_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE DAFNY_AST_EXP_TYPE DAFNY_AST_TYPE_TYPE)))
    to_exp_type_tup_lst to_exp_type_tup_lst_v -/
theorem to_exp_type_tup_lst_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE DAFNY_AST_EXP_TYPE DAFNY_AST_TYPE_TYPE)))
      to_exp_type_tup_lst to_exp_type_tup_lst_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_LHS_EXP_TYPE) to_lhs_exp to_lhs_exp_v -/
theorem to_lhs_exp_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_LHS_EXP_TYPE) to_lhs_exp to_lhs_exp_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE)) to_lhs_exp_list to_lhs_exp_list_v -/
theorem to_lhs_exp_list_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE)) to_lhs_exp_list to_lhs_exp_list_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_RHS_EXP_TYPE) to_rhs_exp to_rhs_exp_v -/
theorem to_rhs_exp_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_RHS_EXP_TYPE) to_rhs_exp to_rhs_exp_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (PAIR_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_RHS_EXP_TYPE)) to_lhs_rhs_exp_tup
    to_lhs_rhs_exp_tup_v -/
theorem to_lhs_rhs_exp_tup_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (PAIR_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_RHS_EXP_TYPE)) to_lhs_rhs_exp_tup
      to_lhs_rhs_exp_tup_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_RHS_EXP_TYPE)))
    to_lhs_rhs_exp_tup_list to_lhs_rhs_exp_tup_list_v -/
theorem to_lhs_rhs_exp_tup_list_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_RHS_EXP_TYPE)))
      to_lhs_rhs_exp_tup_list to_lhs_rhs_exp_tup_list_v := by
  code_proof; sexp_side

theorem to_statement_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq SEXP_TYPE x1) (SUM_TYPE STRING_TYPE DAFNY_AST_STATEMENT_TYPE) to_statement to_statement_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; sexp_side


/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_STATEMENT_TYPE) to_statement to_statement_v -/
theorem to_statement_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_STATEMENT_TYPE) to_statement to_statement_v := by
  exact unEq (fun x1 => ((to_statement_v.recur _) x1 (Nat.lt_succ_self _)))

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_MEMBER_DECL_TYPE) to_member_decl to_member_decl_v -/
theorem to_member_decl_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_MEMBER_DECL_TYPE) to_member_decl to_member_decl_v := by
  code_proof; sexp_side

/- HOL4: (SEXP_TYPE --> SUM_TYPE STRING_TYPE DAFNY_AST_PROGRAM_TYPE) to_program to_program_v -/
theorem to_program_v_thm :
    Arrow SEXP_TYPE (SUM_TYPE STRING_TYPE DAFNY_AST_PROGRAM_TYPE) to_program to_program_v := by
  code_proof; sexp_side

end sexp_to_dafnyProg
