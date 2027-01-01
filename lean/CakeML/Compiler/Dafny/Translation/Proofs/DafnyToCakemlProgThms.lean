import CakeML.Compiler.Dafny.Translation.Proofs.SexpToDafnyProgThms
import CakeML.Compiler.Dafny.SexpToDafny
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyCompiler
import CakeML.Compiler.Dafny.Translation.Generated.DafnyToCakemlProg
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
open Aux.CodeProof (unEq unEq')
namespace dafny_to_cakemlProg
open HOL
open AstProg (DEC_TYPE EXP_TYPE ID_TYPE PAT_TYPE)
open ast (Apps Funs Seqs dec pat)
open dafny_ast (bin_op lhs_exp member_decl program rhs_exp statement type un_op)
open dafny_astProg (DAFNY_AST_BIN_OP_TYPE DAFNY_AST_EXP_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_LIT_TYPE DAFNY_AST_MEMBER_DECL_TYPE DAFNY_AST_PROGRAM_TYPE DAFNY_AST_RHS_EXP_TYPE DAFNY_AST_STATEMENT_TYPE DAFNY_AST_TYPE_TYPE DAFNY_AST_UN_OP_TYPE)
open dafny_to_cakeml (Pstuple Stuple assign_single cml_alloc_arr cml_apps cml_dec_to_string_body cml_dec_to_string_dlet cml_dec_to_string_name cml_dec_to_string_param cml_fapp cml_fun cml_get_arr_data cml_get_arr_dim cml_int_to_string_body cml_int_to_string_dlet cml_int_to_string_name cml_int_to_string_param cml_lets cml_list cml_nat_to_string_body cml_nat_to_string_dletrec cml_nat_to_string_name cml_nat_to_string_param cml_new_refs cml_read_var cml_tmp_vname cml_tup_case cml_tup_select cml_tup_vname from_bin_op from_exp from_lit from_member_decl from_program from_rhs_exp from_stmt from_un_op gen_arg_names loop_name map_from_exp map_from_exp_tup par_assign set_up_cml_fun set_up_in_refs to_string)
open ml_translator (Arrow LIST_TYPE NUM PAIR_TYPE STRING_TYPE)
open mlstring (mlstring)
open semanticPrimitives (v)
open std_prelude (SUM_TYPE)

theorem cml_list_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE EXP_TYPE) x1) EXP_TYPE cml_list cml_list_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (LIST_TYPE EXP_TYPE --> EXP_TYPE) cml_list cml_list_v -/
theorem cml_list_v_thm : Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE cml_list cml_list_v := by
  exact unEq (fun x1 => ((cml_list_v.recur _) x1 (Nat.lt_succ_self _)))

/- HOL4: STRING_TYPE cml_dec_to_string_name cml_dec_to_string_name_v -/
theorem cml_dec_to_string_name_v_thm : STRING_TYPE cml_dec_to_string_name cml_dec_to_string_name_v := by
  code_value; front_side

/- HOL4: STRING_TYPE cml_dec_to_string_param cml_dec_to_string_param_v -/
theorem cml_dec_to_string_param_v_thm : STRING_TYPE cml_dec_to_string_param cml_dec_to_string_param_v := by
  code_value; front_side

/- HOL4: EXP_TYPE cml_dec_to_string_body cml_dec_to_string_body_v -/
theorem cml_dec_to_string_body_v_thm : EXP_TYPE cml_dec_to_string_body cml_dec_to_string_body_v := by
  code_value; front_side

/- HOL4: DEC_TYPE cml_dec_to_string_dlet cml_dec_to_string_dlet_v -/
theorem cml_dec_to_string_dlet_v_thm : DEC_TYPE cml_dec_to_string_dlet cml_dec_to_string_dlet_v := by
  code_value; front_side

/- HOL4: STRING_TYPE cml_nat_to_string_name cml_nat_to_string_name_v -/
theorem cml_nat_to_string_name_v_thm : STRING_TYPE cml_nat_to_string_name cml_nat_to_string_name_v := by
  code_value; front_side

/- HOL4: STRING_TYPE cml_nat_to_string_param cml_nat_to_string_param_v -/
theorem cml_nat_to_string_param_v_thm : STRING_TYPE cml_nat_to_string_param cml_nat_to_string_param_v := by
  code_value; front_side

/- HOL4: EXP_TYPE cml_nat_to_string_body cml_nat_to_string_body_v -/
theorem cml_nat_to_string_body_v_thm : EXP_TYPE cml_nat_to_string_body cml_nat_to_string_body_v := by
  code_value; front_side

/- HOL4: DEC_TYPE cml_nat_to_string_dletrec cml_nat_to_string_dletrec_v -/
theorem cml_nat_to_string_dletrec_v_thm : DEC_TYPE cml_nat_to_string_dletrec cml_nat_to_string_dletrec_v := by
  code_value; front_side

/- HOL4: STRING_TYPE cml_int_to_string_name cml_int_to_string_name_v -/
theorem cml_int_to_string_name_v_thm : STRING_TYPE cml_int_to_string_name cml_int_to_string_name_v := by
  code_value; front_side

/- HOL4: STRING_TYPE cml_int_to_string_param cml_int_to_string_param_v -/
theorem cml_int_to_string_param_v_thm : STRING_TYPE cml_int_to_string_param cml_int_to_string_param_v := by
  code_value; front_side

/- HOL4: EXP_TYPE cml_int_to_string_body cml_int_to_string_body_v -/
theorem cml_int_to_string_body_v_thm : EXP_TYPE cml_int_to_string_body cml_int_to_string_body_v := by
  code_value; front_side

/- HOL4: DEC_TYPE cml_int_to_string_dlet cml_int_to_string_dlet_v -/
theorem cml_int_to_string_dlet_v_thm : DEC_TYPE cml_int_to_string_dlet cml_int_to_string_dlet_v := by
  code_value; front_side

theorem funs_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE STRING_TYPE) x1) (Arrow (EXP_TYPE) EXP_TYPE) Funs funs_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (LIST_TYPE STRING_TYPE --> EXP_TYPE --> EXP_TYPE) Funs funs_v -/
theorem funs_v_thm : Arrow (LIST_TYPE STRING_TYPE) (Arrow EXP_TYPE EXP_TYPE) Funs funs_v := by
  exact unEq (fun x1 => ((funs_v.recur _) x1 (Nat.lt_succ_self _)))

theorem cml_new_refs_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE STRING_TYPE) x1) (Arrow (EXP_TYPE) EXP_TYPE) cml_new_refs cml_new_refs_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (LIST_TYPE STRING_TYPE --> EXP_TYPE --> EXP_TYPE) cml_new_refs cml_new_refs_v -/
theorem cml_new_refs_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow EXP_TYPE EXP_TYPE) cml_new_refs cml_new_refs_v := by
  exact unEq (fun x1 => ((cml_new_refs_v.recur _) x1 (Nat.lt_succ_self _)))

/- HOL4: (LIST_TYPE STRING_TYPE --> EXP_TYPE --> PAIR_TYPE STRING_TYPE EXP_TYPE) cml_fun cml_fun_v -/
theorem cml_fun_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow EXP_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) cml_fun cml_fun_v := by
  code_proof; front_side

/- HOL4: (NUM --> STRING_TYPE) cml_tup_vname cml_tup_vname_v -/
theorem cml_tup_vname_v_thm : Arrow NUM STRING_TYPE cml_tup_vname cml_tup_vname_v := by
  code_proof; front_side

/- HOL4: (LIST_TYPE EXP_TYPE --> EXP_TYPE) Stuple stuple_v -/
theorem stuple_v_thm : Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE Stuple stuple_v := by
  code_proof; front_side

/- HOL4: (LIST_TYPE PAT_TYPE --> PAT_TYPE) Pstuple pstuple_v -/
theorem pstuple_v_thm : Arrow (LIST_TYPE PAT_TYPE) PAT_TYPE Pstuple pstuple_v := by
  code_proof; front_side

/- HOL4: (NUM --> EXP_TYPE --> EXP_TYPE --> EXP_TYPE) cml_tup_case cml_tup_case_v -/
theorem cml_tup_case_v_thm :
    Arrow NUM (Arrow EXP_TYPE (Arrow EXP_TYPE EXP_TYPE)) cml_tup_case cml_tup_case_v := by
  code_proof; front_side

/- HOL4: (NUM --> EXP_TYPE --> NUM --> EXP_TYPE) cml_tup_select cml_tup_select_v -/
theorem cml_tup_select_v_thm :
    Arrow NUM (Arrow EXP_TYPE (Arrow NUM EXP_TYPE)) cml_tup_select cml_tup_select_v := by
  code_proof; front_side

/- HOL4: (EXP_TYPE --> EXP_TYPE --> EXP_TYPE) cml_alloc_arr cml_alloc_arr_v -/
theorem cml_alloc_arr_v_thm : Arrow EXP_TYPE (Arrow EXP_TYPE EXP_TYPE) cml_alloc_arr cml_alloc_arr_v := by
  code_proof; front_side

/- HOL4: (EXP_TYPE --> EXP_TYPE) cml_get_arr_dim cml_get_arr_dim_v -/
theorem cml_get_arr_dim_v_thm : Arrow EXP_TYPE EXP_TYPE cml_get_arr_dim cml_get_arr_dim_v := by
  code_proof; front_side

/- HOL4: (EXP_TYPE --> EXP_TYPE) cml_get_arr_data cml_get_arr_data_v -/
theorem cml_get_arr_data_v_thm : Arrow EXP_TYPE EXP_TYPE cml_get_arr_data cml_get_arr_data_v := by
  code_proof; front_side

theorem apps_v.recur  (n : Nat) :
    (∀ x2, sizeOf x2 < n → Arrow (EXP_TYPE) (Arrow (ml_translator.Eq (LIST_TYPE EXP_TYPE) x2) EXP_TYPE) Apps apps_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x2 hm; code_rec; front_side


/- HOL4: (EXP_TYPE --> LIST_TYPE EXP_TYPE --> EXP_TYPE) Apps apps_v -/
theorem apps_v_thm : Arrow EXP_TYPE (Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE) Apps apps_v := by
  exact unEq' (fun x2 => ((apps_v.recur _) x2 (Nat.lt_succ_self _))) (fun _ _ h => (unEq h))

/- HOL4: (EXP_TYPE --> LIST_TYPE EXP_TYPE --> EXP_TYPE) cml_apps cml_apps_v -/
theorem cml_apps_v_thm : Arrow EXP_TYPE (Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE) cml_apps cml_apps_v := by
  code_proof; front_side

theorem cml_lets_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE STRING_TYPE) x1) (Arrow (LIST_TYPE EXP_TYPE) (Arrow (EXP_TYPE) (SUM_TYPE STRING_TYPE EXP_TYPE))) cml_lets cml_lets_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (LIST_TYPE STRING_TYPE --> LIST_TYPE EXP_TYPE --> EXP_TYPE --> SUM_TYPE STRING_TYPE EXP_TYPE) cml_lets cml_lets_v -/
theorem cml_lets_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow (LIST_TYPE EXP_TYPE) (Arrow EXP_TYPE (SUM_TYPE STRING_TYPE EXP_TYPE))) cml_lets
      cml_lets_v := by
  exact unEq (fun x1 => ((cml_lets_v.recur _) x1 (Nat.lt_succ_self _)))

theorem mk_id_v.recur {α β : Type} (a : α → v → Prop) (b : β → v → Prop) (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE a) x1) (Arrow (b) (ID_TYPE a b)) «namespace».mk_id mk_id_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (LIST_TYPE a --> b --> ID_TYPE a b) mk_id mk_id_v -/
theorem mk_id_v_thm {α β : Type} (a : α → v → Prop) (b : β → v → Prop) :
    Arrow (LIST_TYPE a) (Arrow b (ID_TYPE a b)) «namespace».mk_id mk_id_v := by
  exact unEq (fun x1 => ((mk_id_v.recur a b _) x1 (Nat.lt_succ_self _)))

/- HOL4: (LIST_TYPE STRING_TYPE --> STRING_TYPE --> LIST_TYPE EXP_TYPE --> EXP_TYPE) cml_fapp cml_fapp_v -/
theorem cml_fapp_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow STRING_TYPE (Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE)) cml_fapp cml_fapp_v := by
  code_proof; front_side

/- HOL4: (STRING_TYPE --> EXP_TYPE) cml_read_var cml_read_var_v -/
theorem cml_read_var_v_thm : Arrow STRING_TYPE EXP_TYPE cml_read_var cml_read_var_v := by
  code_proof; front_side

/- HOL4: (DAFNY_AST_UN_OP_TYPE --> EXP_TYPE --> EXP_TYPE) from_un_op from_un_op_v -/
theorem from_un_op_v_thm : Arrow DAFNY_AST_UN_OP_TYPE (Arrow EXP_TYPE EXP_TYPE) from_un_op from_un_op_v := by
  code_proof; front_side

/- HOL4: (DAFNY_AST_BIN_OP_TYPE --> EXP_TYPE --> EXP_TYPE --> EXP_TYPE) from_bin_op from_bin_op_v -/
theorem from_bin_op_v_thm :
    Arrow DAFNY_AST_BIN_OP_TYPE (Arrow EXP_TYPE (Arrow EXP_TYPE EXP_TYPE)) from_bin_op from_bin_op_v := by
  code_proof; front_side

/- HOL4: (DAFNY_AST_LIT_TYPE --> EXP_TYPE) from_lit from_lit_1_v -/
theorem from_lit_1_v_thm : Arrow DAFNY_AST_LIT_TYPE EXP_TYPE from_lit from_lit_1_v := by
  code_proof; front_side

/- HOL4: (LIST_TYPE a --> LIST_TYPE STRING_TYPE) gen_arg_names gen_arg_names_v -/
theorem gen_arg_names_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE a) (LIST_TYPE STRING_TYPE) gen_arg_names gen_arg_names_v := by
  code_proof; front_side

theorem from_exp_1_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq DAFNY_AST_EXP_TYPE x1) (SUM_TYPE STRING_TYPE EXP_TYPE) from_exp from_exp_1_v) ∧
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE DAFNY_AST_EXP_TYPE) x1) (SUM_TYPE STRING_TYPE (LIST_TYPE EXP_TYPE)) map_from_exp map_from_exp_v) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x1 hm; code_rec; front_side
    · intro x1 hm; code_rec; front_side


/- HOL4: (DAFNY_AST_EXP_TYPE --> SUM_TYPE STRING_TYPE EXP_TYPE) from_exp from_exp_1_v -/
theorem from_exp_1_v_thm : Arrow DAFNY_AST_EXP_TYPE (SUM_TYPE STRING_TYPE EXP_TYPE) from_exp from_exp_1_v := by
  exact unEq (fun x1 => ((from_exp_1_v.recur _).1 x1 (Nat.lt_succ_self _)))

/- HOL4: (LIST_TYPE DAFNY_AST_EXP_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE EXP_TYPE)) map_from_exp map_from_exp_v -/
theorem map_from_exp_v_thm :
    Arrow (LIST_TYPE DAFNY_AST_EXP_TYPE) (SUM_TYPE STRING_TYPE (LIST_TYPE EXP_TYPE)) map_from_exp map_from_exp_v := by
  exact unEq (fun x1 => ((from_exp_1_v.recur _).2 x1 (Nat.lt_succ_self _)))

theorem map_from_exp_tup_v.recur {α : Type} (a : α → v → Prop) (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE DAFNY_AST_EXP_TYPE a)) x1) (SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE EXP_TYPE a))) map_from_exp_tup map_from_exp_tup_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (LIST_TYPE (PAIR_TYPE DAFNY_AST_EXP_TYPE a) --> SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE EXP_TYPE a)))
    map_from_exp_tup map_from_exp_tup_v -/
theorem map_from_exp_tup_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE DAFNY_AST_EXP_TYPE a)) (SUM_TYPE STRING_TYPE (LIST_TYPE (PAIR_TYPE EXP_TYPE a)))
      map_from_exp_tup map_from_exp_tup_v := by
  exact unEq (fun x1 => ((map_from_exp_tup_v.recur a _) x1 (Nat.lt_succ_self _)))

/- HOL4: (DAFNY_AST_RHS_EXP_TYPE --> SUM_TYPE STRING_TYPE EXP_TYPE) from_rhs_exp from_rhs_exp_v -/
theorem from_rhs_exp_v_thm :
    Arrow DAFNY_AST_RHS_EXP_TYPE (SUM_TYPE STRING_TYPE EXP_TYPE) from_rhs_exp from_rhs_exp_v := by
  code_proof; front_side

/- HOL4: (NUM --> STRING_TYPE) cml_tmp_vname cml_tmp_vname_v -/
theorem cml_tmp_vname_v_thm : Arrow NUM STRING_TYPE cml_tmp_vname cml_tmp_vname_v := by
  code_proof; front_side

/- HOL4: (DAFNY_AST_LHS_EXP_TYPE --> EXP_TYPE --> SUM_TYPE STRING_TYPE EXP_TYPE) assign_single assign_single_v -/
theorem assign_single_v_thm :
    Arrow DAFNY_AST_LHS_EXP_TYPE (Arrow EXP_TYPE (SUM_TYPE STRING_TYPE EXP_TYPE)) assign_single assign_single_v := by
  code_proof; front_side

theorem seqs_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE EXP_TYPE) x1) EXP_TYPE Seqs seqs_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (LIST_TYPE EXP_TYPE --> EXP_TYPE) Seqs seqs_v -/
theorem seqs_v_thm : Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE Seqs seqs_v := by
  exact unEq (fun x1 => ((seqs_v.recur _) x1 (Nat.lt_succ_self _)))

/- HOL4: (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE --> LIST_TYPE EXP_TYPE --> SUM_TYPE STRING_TYPE EXP_TYPE) par_assign par_assign_v -/
theorem par_assign_v_thm :
    Arrow (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE) (Arrow (LIST_TYPE EXP_TYPE) (SUM_TYPE STRING_TYPE EXP_TYPE)) par_assign
      par_assign_v := by
  code_proof; front_side

/- HOL4: (EXP_TYPE --> DAFNY_AST_TYPE_TYPE --> SUM_TYPE STRING_TYPE EXP_TYPE) to_string to_string_v -/
theorem to_string_v_thm :
    Arrow EXP_TYPE (Arrow DAFNY_AST_TYPE_TYPE (SUM_TYPE STRING_TYPE EXP_TYPE)) to_string to_string_v := by
  code_proof; front_side

/- HOL4: (NUM --> STRING_TYPE) loop_name loop_name_v -/
theorem loop_name_v_thm : Arrow NUM STRING_TYPE loop_name loop_name_v := by
  code_proof; front_side

theorem from_stmt_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq DAFNY_AST_STATEMENT_TYPE x1) (Arrow (NUM) (SUM_TYPE STRING_TYPE EXP_TYPE)) from_stmt from_stmt_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (DAFNY_AST_STATEMENT_TYPE --> NUM --> SUM_TYPE STRING_TYPE EXP_TYPE) from_stmt from_stmt_v -/
theorem from_stmt_v_thm :
    Arrow DAFNY_AST_STATEMENT_TYPE (Arrow NUM (SUM_TYPE STRING_TYPE EXP_TYPE)) from_stmt from_stmt_v := by
  exact unEq (fun x1 => ((from_stmt_v.recur _) x1 (Nat.lt_succ_self _)))

theorem set_up_in_refs_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE STRING_TYPE) x1) (Arrow (EXP_TYPE) EXP_TYPE) set_up_in_refs set_up_in_refs_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; front_side


/- HOL4: (LIST_TYPE STRING_TYPE --> EXP_TYPE --> EXP_TYPE) set_up_in_refs set_up_in_refs_v -/
theorem set_up_in_refs_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow EXP_TYPE EXP_TYPE) set_up_in_refs set_up_in_refs_v := by
  exact unEq (fun x1 => ((set_up_in_refs_v.recur _) x1 (Nat.lt_succ_self _)))

/- HOL4: (STRING_TYPE --> LIST_TYPE (PAIR_TYPE STRING_TYPE a) --> EXP_TYPE -->
   PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) set_up_cml_fun set_up_cml_fun_v -/
theorem set_up_cml_fun_v_thm {α : Type} (a : α → v → Prop) :
    Arrow STRING_TYPE
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE a))
        (Arrow EXP_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))))
      set_up_cml_fun set_up_cml_fun_v := by
  -- a list over an empty type is empty, and then the relation of its elements doesn't matter
  have H : ∀ {α : Type} [Nonempty α] (a : α → v → Prop), Arrow STRING_TYPE
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE a))
        (Arrow EXP_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))))
      set_up_cml_fun set_up_cml_fun_v := by
    intro α _ a; code_proof; front_side
  by_cases hα : Nonempty α
  · exact H a
  · have hl : ∀ l : List (mlstring × α), l = [] := fun l => by
      cases l with
      | nil => rfl
      | cons x _ => exact absurd ⟨x.2⟩ hα
    have m : ∀ (n : mlstring) (u : v),
        Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE (fun (_ : Unit) (_ : v) => True)))
          (Arrow EXP_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) (set_up_cml_fun n) u →
        Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE a))
          (Arrow EXP_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))) (set_up_cml_fun n) u := by
      intro n u h l
      rw [hl l]
      exact h []
    intro n w hw rs po
    obtain ⟨e, r, more, po', u, h1, h2, h3⟩ := H (fun (_ : Unit) (_ : v) => True) n w hw rs po
    exact ⟨e, r, more, po', u, h1, h2, m n u h3⟩

/- HOL4: (DAFNY_AST_MEMBER_DECL_TYPE --> SUM_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))
    from_member_decl from_member_decl_v -/
theorem from_member_decl_v_thm :
    Arrow DAFNY_AST_MEMBER_DECL_TYPE (SUM_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)))
      from_member_decl from_member_decl_v := by
  code_proof; front_side

/- HOL4: (DAFNY_AST_PROGRAM_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) from_program from_program_v -/
theorem from_program_v_thm :
    Arrow DAFNY_AST_PROGRAM_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) from_program from_program_v := by
  code_proof; front_side

end dafny_to_cakemlProg
