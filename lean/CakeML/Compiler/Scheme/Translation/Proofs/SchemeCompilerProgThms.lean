import CakeML.Compiler.Dafny.Translation.Proofs.FrontCodeRules
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Compiler.Scheme.SchemeParsing
import CakeML.Compiler.Scheme.SchemeCompiler
import CakeML.Compiler.Scheme.Translation.Generated.SchemeCompilerProg7
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
open Aux.CodeProof (unEq unEq')
namespace scheme_compilerProg
open HOL
open AstProg (DEC_TYPE EXP_TYPE)
open ast (dec)
open ml_translator (Arrow BOOL CHAR EqualityType LIST_TYPE NUM PAIR_TYPE PRECONDITION STRING_TYPE)
open mlstring (mlstring)
open scheme_ast (static_scope static_scope_list)
open scheme_compiler (cake_for_err cake_prog_to_string compile main_function)
open scheme_parsing (cons_ast cons_ast_bindings cons_ast_list cons_formals delimits_next end_line lex lexer pair_to_list parse parse_to_ast read_bool read_num read_word token)
open scheme_to_cake (cake_print codegen compile_scheme_prog cons_list cps_transform cps_transform_app cps_transform_letinit cps_transform_seq letinit_ml letpreinit_ml lit_to_ml_val proc_ml refunc_set scheme_basis scheme_basis_app scheme_basis_list scheme_basis_types static_scope_check)
open scheme_values (head)
open std_prelude (OPTION_TYPE SUM_TYPE)

/- HOL4: (LIST_TYPE CHAR --> BOOL) delimits_next delimits_next_v -/
theorem delimits_next_v_thm : Arrow (LIST_TYPE CHAR) BOOL delimits_next delimits_next_v := by
  code_proof; scheme_side

/- HOL4: (LIST_TYPE CHAR --> OPTION_TYPE (PAIR_TYPE BOOL (LIST_TYPE CHAR))) read_bool read_bool_v -/
theorem read_bool_v_thm :
    Arrow (LIST_TYPE CHAR) (OPTION_TYPE (PAIR_TYPE BOOL (LIST_TYPE CHAR))) read_bool read_bool_v := by
  code_proof; scheme_side

theorem read_num_v.recur (n : Nat) :
    (∀ (v7 : char) (v6 : char) (v5 : Nat) (v8 : Nat) (v4 : Nat) (v : List char), sizeOf v < n → PRECONDITION (read_num_side v7 v6 v5 v8 v4 v) → Arrow (ml_translator.Eq CHAR v7) (Arrow (ml_translator.Eq CHAR v6) (Arrow (ml_translator.Eq NUM v5) (Arrow (ml_translator.Eq NUM v8) (Arrow (ml_translator.Eq NUM v4) (Arrow (ml_translator.Eq (LIST_TYPE CHAR) v) (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE CHAR)))))))) read_num read_num_v) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro v7 v6 v5 v8 v4 v hm hs; code_rec; scheme_side
    all_goals first | (intro r; exact read_num_side_le hs r) | (subst_vars; exact read_num_side_step (by assumption) (by assumption) (by assumption))


/- HOL4:  [.]
(Eq CHAR v7 --> Eq CHAR v6 --> Eq NUM v5 --> Eq NUM v8 --> Eq NUM v4 --> Eq (LIST_TYPE CHAR) v -->
   OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE CHAR))) read_num read_num_v -/
theorem read_num_v_thm (v7 : char) (v6 : char) (v5 : Nat) (v8 : Nat) (v4 : Nat) (v : List char) :
    PRECONDITION (read_num_side v7 v6 v5 v8 v4 v) →
      Arrow (ml_translator.Eq CHAR v7)
        (Arrow (ml_translator.Eq CHAR v6)
          (Arrow (ml_translator.Eq NUM v5)
            (Arrow (ml_translator.Eq NUM v8)
              (Arrow (ml_translator.Eq NUM v4)
                (Arrow (ml_translator.Eq (LIST_TYPE CHAR) v) (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE CHAR))))))))
        read_num read_num_v := by
  exact (read_num_v.recur _) v7 v6 v5 v8 v4 v (Nat.lt_succ_self _)

theorem read_word_v.recur (n : Nat) :
    (∀ (v : List char), sizeOf v < n → PRECONDITION (read_word_side v) → Arrow (ml_translator.Eq (LIST_TYPE CHAR) v) (OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))) read_word read_word_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro v hm hs; code_rec; scheme_side


/- HOL4:  [.] (Eq (LIST_TYPE CHAR) v --> OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))) read_word read_word_v -/
theorem read_word_v_thm (v : List char) :
    PRECONDITION (read_word_side v) →
      Arrow (ml_translator.Eq (LIST_TYPE CHAR) v) (OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) (LIST_TYPE CHAR))) read_word
        read_word_v := by
  exact (read_word_v.recur _) v (Nat.lt_succ_self _)

theorem end_line_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE CHAR) x1) (LIST_TYPE CHAR) end_line end_line_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; scheme_side


/- HOL4: (LIST_TYPE CHAR --> LIST_TYPE CHAR) end_line end_line_v -/
theorem end_line_v_thm : Arrow (LIST_TYPE CHAR) (LIST_TYPE CHAR) end_line end_line_v := by
  exact unEq (fun x1 => ((end_line_v.recur _) x1 (Nat.lt_succ_self _)))

theorem lex_v.recur (n : Nat) :
    (∀ (v12 : List char) (v13 : List token), v12.length < n → Arrow (ml_translator.Eq (LIST_TYPE CHAR) v12) (Arrow (ml_translator.Eq (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE) v13) (SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE))) lex lex_v) := by
  induction n with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro v12 v13 hm; code_rec; scheme_side


/- HOL4:  [.]
(Eq (LIST_TYPE CHAR) v12 --> Eq (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE) v13 -->
   SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE)) lex lex_v -/
theorem lex_v_thm (v12 : List char) (v13 : List token) :
    PRECONDITION (lex_side v12 v13) →
      Arrow (ml_translator.Eq (LIST_TYPE CHAR) v12)
        (Arrow (ml_translator.Eq (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE) v13)
          (SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE)))
        lex lex_v := by
  intro _; exact (lex_v.recur _) v12 v13 (Nat.lt_succ_self _)

/- HOL4:  [.] (Eq (LIST_TYPE CHAR) v1 --> SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE)) lexer lexer_v -/
theorem lexer_v_thm (v1 : List char) :
    PRECONDITION (lexer_side v1) →
      Arrow (ml_translator.Eq (LIST_TYPE CHAR) v1) (SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE)) lexer
        lexer_v := by
  intro hs; code_proof eqs; scheme_side

/- HOL4: (SCHEME_VALUES_V_TYPE --> SCHEME_VALUES_V_TYPE) head head_v -/
theorem head_v_thm : Arrow SCHEME_VALUES_V_TYPE SCHEME_VALUES_V_TYPE head head_v := by
  code_proof; scheme_side

/- HOL4: ((a --> BOOL) --> (a --> BOOL) --> a --> BOOL) $UNION union_1_v -/
theorem union_1_v_thm {α : Type} (a : α → semanticPrimitives.v → Prop) :
    Arrow (Arrow a BOOL) (Arrow (Arrow a BOOL) (Arrow a BOOL)) UNION union_1_v := by
  code_proof; scheme_side

/- HOL4: EqualityType a ⇒ (LIST_TYPE a --> a --> BOOL) set list_to_set_v -/
theorem list_to_set_v_thm {α : Type} (a : α → semanticPrimitives.v → Prop) :
    EqualityType a → Arrow (LIST_TYPE a) (Arrow a BOOL) LIST_TO_SET list_to_set_v := by
  intro hs
  rw [setL_eq]
  have r : ∀ (n : Nat) (x1 : List α), sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE a) x1) (Arrow a BOOL) setL list_to_set_v := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih => intro x1 hm; code_rec; scheme_side
  exact unEq (fun x1 => r _ x1 (Nat.lt_succ_self _))

theorem static_scope_v.recur  (n : Nat) :
    (∀ x2, sizeOf x2 < n → Arrow (Arrow STRING_TYPE BOOL) (Arrow (ml_translator.Eq SCHEME_AST_EXP_TYPE x2) BOOL) static_scope static_scope_v) ∧
    (∀ x2, sizeOf x2 < n → Arrow (Arrow STRING_TYPE BOOL) (Arrow (ml_translator.Eq (LIST_TYPE SCHEME_AST_EXP_TYPE) x2) BOOL) static_scope_list static_scope_list_v) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x2 hm; code_rec; scheme_side
    · intro x2 hm; code_rec; scheme_side


/- HOL4: ((STRING_TYPE --> BOOL) --> SCHEME_AST_EXP_TYPE --> BOOL) static_scope static_scope_v -/
theorem static_scope_v_thm :
    Arrow (Arrow STRING_TYPE BOOL) (Arrow SCHEME_AST_EXP_TYPE BOOL) static_scope static_scope_v := by
  exact unEq' (fun x2 => ((static_scope_v.recur _).1 x2 (Nat.lt_succ_self _))) (fun _ _ h => (unEq h))

/- HOL4: ((STRING_TYPE --> BOOL) --> LIST_TYPE SCHEME_AST_EXP_TYPE --> BOOL) static_scope_list static_scope_list_v -/
theorem static_scope_list_v_thm :
    Arrow (Arrow STRING_TYPE BOOL) (Arrow (LIST_TYPE SCHEME_AST_EXP_TYPE) BOOL) static_scope_list static_scope_list_v := by
  exact unEq' (fun x2 => ((static_scope_v.recur _).2 x2 (Nat.lt_succ_self _))) (fun _ _ h => (unEq h))

theorem parse_1_v.recur (n : Nat) :
    (∀ (v0 : List token) (v11 : scheme_values.v) (v : List scheme_values.v), sizeOf v0 < n → PRECONDITION (parse_1_side v0 v11 v) → Arrow (ml_translator.Eq (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE) v0) (Arrow (ml_translator.Eq SCHEME_VALUES_V_TYPE v11) (Arrow (ml_translator.Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v) (SUM_TYPE (LIST_TYPE CHAR) SCHEME_VALUES_V_TYPE))) parse parse_1_v) := by
  induction n with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro v0 v11 v hm hs; code_rec; scheme_side


/- HOL4:  [.]
(Eq (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE) v0 --> Eq SCHEME_VALUES_V_TYPE v11 -->
   Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v --> SUM_TYPE (LIST_TYPE CHAR) SCHEME_VALUES_V_TYPE) parse parse_1_v -/
theorem parse_1_v_thm (v0 : List token) (v11 : scheme_values.v) (v : List scheme_values.v) :
    PRECONDITION (parse_1_side v0 v11 v) →
      Arrow (ml_translator.Eq (LIST_TYPE SCHEME_PARSING_TOKEN_TYPE) v0)
        (Arrow (ml_translator.Eq SCHEME_VALUES_V_TYPE v11)
          (Arrow (ml_translator.Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v) (SUM_TYPE (LIST_TYPE CHAR) SCHEME_VALUES_V_TYPE)))
        parse parse_1_v := by
  exact (parse_1_v.recur _) v0 v11 v (Nat.lt_succ_self _)

theorem pair_to_list_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq SCHEME_VALUES_V_TYPE x1) (OPTION_TYPE (LIST_TYPE SCHEME_VALUES_V_TYPE)) pair_to_list pair_to_list_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; scheme_side


/- HOL4: (SCHEME_VALUES_V_TYPE --> OPTION_TYPE (LIST_TYPE SCHEME_VALUES_V_TYPE)) pair_to_list pair_to_list_v -/
theorem pair_to_list_v_thm :
    Arrow SCHEME_VALUES_V_TYPE (OPTION_TYPE (LIST_TYPE SCHEME_VALUES_V_TYPE)) pair_to_list pair_to_list_v := by
  exact unEq (fun x1 => ((pair_to_list_v.recur _) x1 (Nat.lt_succ_self _)))

theorem cons_formals_v.recur  (n : Nat) :
    (∀ x2, sizeOf x2 < n → Arrow (LIST_TYPE STRING_TYPE) (Arrow (ml_translator.Eq SCHEME_VALUES_V_TYPE x2) (SUM_TYPE (LIST_TYPE CHAR) (PAIR_TYPE (LIST_TYPE STRING_TYPE) (OPTION_TYPE STRING_TYPE)))) cons_formals cons_formals_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x2 hm; code_rec; scheme_side


/- HOL4: (LIST_TYPE STRING_TYPE --> SCHEME_VALUES_V_TYPE -->
   SUM_TYPE (LIST_TYPE CHAR) (PAIR_TYPE (LIST_TYPE STRING_TYPE) (OPTION_TYPE STRING_TYPE))) cons_formals cons_formals_v -/
theorem cons_formals_v_thm :
    Arrow (LIST_TYPE STRING_TYPE)
      (Arrow SCHEME_VALUES_V_TYPE
        (SUM_TYPE (LIST_TYPE CHAR) (PAIR_TYPE (LIST_TYPE STRING_TYPE) (OPTION_TYPE STRING_TYPE))))
      cons_formals cons_formals_v := by
  exact unEq' (fun x2 => ((cons_formals_v.recur _) x2 (Nat.lt_succ_self _))) (fun _ _ h => (unEq h))

theorem cons_ast_v.recur (n : Nat) :
    (∀ (v239 : scheme_values.v), scheme_parsing.Aux.vsize v239 < n → Arrow (ml_translator.Eq SCHEME_VALUES_V_TYPE v239) (SUM_TYPE (LIST_TYPE CHAR) SCHEME_AST_EXP_TYPE) cons_ast cons_ast_v) ∧
    (∀ (v7 : List scheme_values.v), scheme_parsing.Aux.lsize v7 < n → Arrow (ml_translator.Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v7) (SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE SCHEME_AST_EXP_TYPE)) cons_ast_list cons_ast_list_v) ∧
    (∀ (v19 : List scheme_values.v), scheme_parsing.Aux.lsize v19 < n → Arrow (ml_translator.Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v19) (SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE))) cons_ast_bindings cons_ast_bindings_v) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro v239 hm; have h0 : Arrow (ml_translator.Eq SCHEME_VALUES_V_TYPE v239) (SUM_TYPE (LIST_TYPE CHAR) SCHEME_AST_EXP_TYPE) cons_ast_steps cons_ast_v → Arrow (ml_translator.Eq SCHEME_VALUES_V_TYPE v239) (SUM_TYPE (LIST_TYPE CHAR) SCHEME_AST_EXP_TYPE) cons_ast cons_ast_v := cons_ast_steps_eq ▸ id
      apply h0; clear h0; code_rec; scheme_side
      all_goals (intros; eq_side)
    · intro v7 hm; code_rec; scheme_side
    · intro v19 hm; code_rec; scheme_side


/- HOL4:  [.]
(Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v19 -->
   SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE))) cons_ast_bindings
    cons_ast_bindings_v -/
theorem cons_ast_bindings_v_thm (v19 : List scheme_values.v) :
    PRECONDITION (cons_ast_bindings_side v19) →
      Arrow (ml_translator.Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v19)
        (SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE))) cons_ast_bindings
        cons_ast_bindings_v := by
  intro _; exact (cons_ast_v.recur _).2.2 v19 (Nat.lt_succ_self _)

/- HOL4:  [.]
(Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v7 --> SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE SCHEME_AST_EXP_TYPE)) cons_ast_list
    cons_ast_list_v -/
theorem cons_ast_list_v_thm (v7 : List scheme_values.v) :
    PRECONDITION (cons_ast_list_side v7) →
      Arrow (ml_translator.Eq (LIST_TYPE SCHEME_VALUES_V_TYPE) v7)
        (SUM_TYPE (LIST_TYPE CHAR) (LIST_TYPE SCHEME_AST_EXP_TYPE)) cons_ast_list cons_ast_list_v := by
  intro _; exact (cons_ast_v.recur _).2.1 v7 (Nat.lt_succ_self _)

/- HOL4:  [.] (Eq SCHEME_VALUES_V_TYPE v239 --> SUM_TYPE (LIST_TYPE CHAR) SCHEME_AST_EXP_TYPE) cons_ast cons_ast_v -/
theorem cons_ast_v_thm (v239 : scheme_values.v) :
    PRECONDITION (cons_ast_side v239) →
      Arrow (ml_translator.Eq SCHEME_VALUES_V_TYPE v239) (SUM_TYPE (LIST_TYPE CHAR) SCHEME_AST_EXP_TYPE) cons_ast
        cons_ast_v := by
  intro _; exact (cons_ast_v.recur _).1 v239 (Nat.lt_succ_self _)

/- HOL4: (a --> BOOL) ∅ empty_1_v -/
theorem empty_1_v_thm {α : Type} (a : α → semanticPrimitives.v → Prop) : Arrow a BOOL EMPTY empty_1_v := by
  code_proof; scheme_side

/- HOL4: (SCHEME_AST_EXP_TYPE --> SUM_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE) static_scope_check static_scope_check_v -/
theorem static_scope_check_v_thm :
    Arrow SCHEME_AST_EXP_TYPE (SUM_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE) static_scope_check static_scope_check_v := by
  code_proof; scheme_side

/- HOL4:  [.] (Eq (LIST_TYPE CHAR) v5 --> SUM_TYPE (LIST_TYPE CHAR) SCHEME_AST_EXP_TYPE) parse_to_ast parse_to_ast_v -/
theorem parse_to_ast_v_thm (v5 : List char) :
    PRECONDITION (parse_to_ast_side v5) →
      Arrow (ml_translator.Eq (LIST_TYPE CHAR) v5) (SUM_TYPE (LIST_TYPE CHAR) SCHEME_AST_EXP_TYPE) parse_to_ast
        parse_to_ast_v := by
  intro hs; code_proof eqs; scheme_side

/- HOL4: (SCHEME_AST_LIT_TYPE --> EXP_TYPE) lit_to_ml_val lit_to_ml_val_v -/
theorem lit_to_ml_val_v_thm : Arrow SCHEME_AST_LIT_TYPE EXP_TYPE lit_to_ml_val lit_to_ml_val_v := by
  code_proof; scheme_side

/- HOL4: (EXP_TYPE --> LIST_TYPE DEC_TYPE) cake_print cake_print_v -/
theorem cake_print_v_thm : Arrow EXP_TYPE (LIST_TYPE DEC_TYPE) cake_print cake_print_v := by
  code_proof; scheme_side

theorem cons_list_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE EXP_TYPE) x1) EXP_TYPE cons_list cons_list_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; scheme_side


/- HOL4: (LIST_TYPE EXP_TYPE --> EXP_TYPE) cons_list cons_list_v -/
theorem cons_list_v_thm : Arrow (LIST_TYPE EXP_TYPE) EXP_TYPE cons_list cons_list_v := by
  exact unEq (fun x1 => ((cons_list_v.recur _) x1 (Nat.lt_succ_self _)))

theorem proc_ml_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE STRING_TYPE) x1) (Arrow (OPTION_TYPE STRING_TYPE) (Arrow (EXP_TYPE) EXP_TYPE)) proc_ml proc_ml_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; scheme_side


/- HOL4: (LIST_TYPE STRING_TYPE --> OPTION_TYPE STRING_TYPE --> EXP_TYPE --> EXP_TYPE) proc_ml proc_ml_v -/
theorem proc_ml_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow (OPTION_TYPE STRING_TYPE) (Arrow EXP_TYPE EXP_TYPE)) proc_ml proc_ml_v := by
  exact unEq (fun x1 => ((proc_ml_v.recur _) x1 (Nat.lt_succ_self _)))

theorem letpreinit_ml_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE STRING_TYPE) x1) (Arrow (EXP_TYPE) EXP_TYPE) letpreinit_ml letpreinit_ml_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; scheme_side


/- HOL4: (LIST_TYPE STRING_TYPE --> EXP_TYPE --> EXP_TYPE) letpreinit_ml letpreinit_ml_v -/
theorem letpreinit_ml_v_thm :
    Arrow (LIST_TYPE STRING_TYPE) (Arrow EXP_TYPE EXP_TYPE) letpreinit_ml letpreinit_ml_v := by
  exact unEq (fun x1 => ((letpreinit_ml_v.recur _) x1 (Nat.lt_succ_self _)))

/- HOL4: (EXP_TYPE --> STRING_TYPE --> STRING_TYPE --> EXP_TYPE) refunc_set refunc_set_v -/
theorem refunc_set_v_thm :
    Arrow EXP_TYPE (Arrow STRING_TYPE (Arrow STRING_TYPE EXP_TYPE)) refunc_set refunc_set_v := by
  code_proof; scheme_side

theorem letinit_ml_v.recur  (n : Nat) :
    (∀ x1, sizeOf x1 < n → Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) x1) (Arrow (EXP_TYPE) EXP_TYPE) letinit_ml letinit_ml_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x1 hm; code_rec; scheme_side


/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE) --> EXP_TYPE --> EXP_TYPE) letinit_ml letinit_ml_v -/
theorem letinit_ml_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) (Arrow EXP_TYPE EXP_TYPE) letinit_ml letinit_ml_v := by
  exact unEq (fun x1 => ((letinit_ml_v.recur _) x1 (Nat.lt_succ_self _)))

theorem cps_transform_v.recur  (n : Nat) :
    (∀ x1, cpsW x1 < n → Arrow (ml_translator.Eq SCHEME_AST_EXP_TYPE x1) (Arrow (STRING_TYPE) EXP_TYPE) cps_transform cps_transform_v) ∧
    (∀ x3, 2 * sizeOf x3 < n → Arrow (EXP_TYPE) (Arrow (LIST_TYPE EXP_TYPE) (Arrow (ml_translator.Eq (LIST_TYPE SCHEME_AST_EXP_TYPE) x3) (Arrow (STRING_TYPE) EXP_TYPE))) cps_transform_app cps_transform_app_v) ∧
    (∀ x2 x3, 2 * (sizeOf x2 + sizeOf x3) < n → Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE)) (Arrow (ml_translator.Eq (LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE)) x2) (Arrow (ml_translator.Eq SCHEME_AST_EXP_TYPE x3) (Arrow (STRING_TYPE) EXP_TYPE))) cps_transform_letinit cps_transform_letinit_v) ∧
    (∀ x2 x3, 2 * (sizeOf x2 + sizeOf x3) < n → Arrow (STRING_TYPE) (Arrow (ml_translator.Eq (LIST_TYPE SCHEME_AST_EXP_TYPE) x2) (Arrow (ml_translator.Eq SCHEME_AST_EXP_TYPE x3) EXP_TYPE)) cps_transform_seq cps_transform_seq_v) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x1 hm; code_rec; scheme_side
    · intro x3 hm; code_rec; scheme_side
    · intro x2 x3 hm; code_rec; scheme_side
    · intro x2 x3 hm; code_rec; scheme_side


/- HOL4:  [.]
(EXP_TYPE --> LIST_TYPE EXP_TYPE --> LIST_TYPE SCHEME_AST_EXP_TYPE --> STRING_TYPE --> EXP_TYPE) cps_transform_app
    cps_transform_app_v -/
theorem cps_transform_app_v_thm :
    cps_transform_ind →
      Arrow EXP_TYPE (Arrow (LIST_TYPE EXP_TYPE) (Arrow (LIST_TYPE SCHEME_AST_EXP_TYPE) (Arrow STRING_TYPE EXP_TYPE)))
        cps_transform_app cps_transform_app_v := by
  intro _; exact unEq' (fun x3 => ((cps_transform_v.recur _).2.1 x3 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq h))))

/- HOL4:  [.]
(LIST_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE) --> LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE) -->
   SCHEME_AST_EXP_TYPE --> STRING_TYPE --> EXP_TYPE) cps_transform_letinit cps_transform_letinit_v -/
theorem cps_transform_letinit_v_thm :
    cps_transform_ind →
      Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE EXP_TYPE))
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE SCHEME_AST_EXP_TYPE))
          (Arrow SCHEME_AST_EXP_TYPE (Arrow STRING_TYPE EXP_TYPE)))
        cps_transform_letinit cps_transform_letinit_v := by
  intro _; exact unEq' (fun x2 => (unEq' (fun x3 => ((cps_transform_v.recur _).2.2.1 x2 x3 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq h)))))) (fun _ _ h => (unEq h))

/- HOL4:  [.]
(STRING_TYPE --> LIST_TYPE SCHEME_AST_EXP_TYPE --> SCHEME_AST_EXP_TYPE --> EXP_TYPE) cps_transform_seq
    cps_transform_seq_v -/
theorem cps_transform_seq_v_thm :
    cps_transform_ind →
      Arrow STRING_TYPE (Arrow (LIST_TYPE SCHEME_AST_EXP_TYPE) (Arrow SCHEME_AST_EXP_TYPE EXP_TYPE)) cps_transform_seq
        cps_transform_seq_v := by
  intro _; exact unEq' (fun x2 => (unEq' (fun x3 => ((cps_transform_v.recur _).2.2.2 x2 x3 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq h)))))) (fun _ _ h => (unEq h))

/- HOL4:  [.] (SCHEME_AST_EXP_TYPE --> STRING_TYPE --> EXP_TYPE) cps_transform cps_transform_v -/
theorem cps_transform_v_thm :
    cps_transform_ind → Arrow SCHEME_AST_EXP_TYPE (Arrow STRING_TYPE EXP_TYPE) cps_transform cps_transform_v := by
  intro _; exact unEq (fun x1 => ((cps_transform_v.recur _).1 x1 (Nat.lt_succ_self _)))

/- HOL4:  [.] (Eq SCHEME_AST_EXP_TYPE v1 --> EXP_TYPE) compile_scheme_prog compile_scheme_prog_v -/
theorem compile_scheme_prog_v_thm (v1 : scheme_ast.exp) :
    PRECONDITION (compile_scheme_prog_side v1) →
      Arrow (ml_translator.Eq SCHEME_AST_EXP_TYPE v1) EXP_TYPE compile_scheme_prog compile_scheme_prog_v := by
  intro hs; code_proof eqs; scheme_side

/- HOL4: LIST_TYPE DEC_TYPE scheme_basis_types scheme_basis_types_v -/
theorem scheme_basis_types_v_thm : LIST_TYPE DEC_TYPE scheme_basis_types scheme_basis_types_v := by
  code_value; scheme_side

/- HOL4: LIST_TYPE DEC_TYPE scheme_basis scheme_basis_v -/
theorem scheme_basis_v_thm : LIST_TYPE DEC_TYPE scheme_basis scheme_basis_v := by
  code_value; scheme_side

/- HOL4: DEC_TYPE scheme_basis_list scheme_basis_list_v -/
theorem scheme_basis_list_v_thm : DEC_TYPE scheme_basis_list scheme_basis_list_v := by
  code_value; scheme_side

/- HOL4: DEC_TYPE scheme_basis_app scheme_basis_app_v -/
theorem scheme_basis_app_v_thm : DEC_TYPE scheme_basis_app scheme_basis_app_v := by
  code_value; scheme_side

/- HOL4:  [.] (Eq SCHEME_AST_EXP_TYPE v1 --> SUM_TYPE a (LIST_TYPE DEC_TYPE)) codegen codegen_v -/
theorem codegen_v_thm {α : Type} (v1 : scheme_ast.exp) (a : α → semanticPrimitives.v → Prop) :
    PRECONDITION (codegen_side v1) →
      Arrow (ml_translator.Eq SCHEME_AST_EXP_TYPE v1) (SUM_TYPE a (LIST_TYPE DEC_TYPE)) codegen codegen_v := by
  intro hs; code_proof eqs; scheme_side

/- HOL4: (LIST_TYPE DEC_TYPE --> STRING_TYPE) cake_prog_to_string cake_prog_to_string_v -/
theorem cake_prog_to_string_v_thm :
    Arrow (LIST_TYPE DEC_TYPE) STRING_TYPE cake_prog_to_string cake_prog_to_string_v := by
  code_proof; scheme_side

/- HOL4: (STRING_TYPE --> STRING_TYPE) cake_for_err cake_for_err_v -/
theorem cake_for_err_v_thm : Arrow STRING_TYPE STRING_TYPE cake_for_err cake_for_err_v := by
  code_proof; scheme_side

/- HOL4:  [.] (Eq (LIST_TYPE CHAR) v7 --> STRING_TYPE) compile compile_v -/
theorem compile_v_thm (v7 : List char) :
    PRECONDITION (compile_side v7) → Arrow (ml_translator.Eq (LIST_TYPE CHAR) v7) STRING_TYPE compile compile_v := by
  intro hs; code_proof eqs; scheme_side
  all_goals (have q := ‹scheme_to_cake.codegen _ = _›; unfold scheme_to_cake.codegen at q; cases q; rfl)

/- HOL4:  [.] (Eq STRING_TYPE v1 --> STRING_TYPE) main_function main_function_v -/
theorem main_function_v_thm (v1 : mlstring) :
    PRECONDITION (main_function_side v1) →
      Arrow (ml_translator.Eq STRING_TYPE v1) STRING_TYPE main_function main_function_v := by
  intro hs; code_proof eqs; scheme_side

end scheme_compilerProg
