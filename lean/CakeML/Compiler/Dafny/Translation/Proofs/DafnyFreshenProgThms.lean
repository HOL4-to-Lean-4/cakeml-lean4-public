import CakeML.Compiler.Dafny.Translation.Proofs.DafnyToCakemlProgThms
import CakeML.Compiler.Dafny.SexpToDafny
import CakeML.Compiler.Dafny.DafnyToCakeml
import CakeML.Compiler.Dafny.DafnyFreshen
import CakeML.Compiler.Dafny.DafnyRemoveAssert
import CakeML.Compiler.Dafny.DafnyCompiler
import CakeML.Compiler.Dafny.Translation.Generated.DafnyFreshenProg
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
attribute [local irreducible] HOL.lit
open Classical
open Aux.CodeProof (unEq unEq')
namespace dafny_freshenProg
open HOL
open dafny_ast (exp lhs_exp member_decl program rhs_exp statement)
open dafny_astProg (DAFNY_AST_EXP_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_MEMBER_DECL_TYPE DAFNY_AST_PROGRAM_TYPE DAFNY_AST_RHS_EXP_TYPE DAFNY_AST_STATEMENT_TYPE)
open dafny_freshen (add_fresh freshen_exp freshen_exps freshen_lhs_exp freshen_lhs_exps freshen_member freshen_program freshen_rhs_exp freshen_rhs_exps freshen_stmt lookup map_add_fresh)
open ml_translator (Arrow EqualityType LIST_TYPE NUM PAIR_TYPE STRING_TYPE)
open mlstring (mlstring)
open semanticPrimitives (v)

/- HOL4:  [.] (LIST_TYPE (PAIR_TYPE a NUM) --> a --> STRING_TYPE) lookup lookup_1_v -/
theorem lookup_1_v_thm {α : Type} (a : α → v → Prop) :
    EqualityType a → Arrow (LIST_TYPE (PAIR_TYPE a NUM)) (Arrow a STRING_TYPE) lookup lookup_1_v := by
  intro hs; code_proof eqs; front_side

/- HOL4: (LIST_TYPE (PAIR_TYPE a NUM) --> NUM --> a --> PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE a NUM))) add_fresh add_fresh_v -/
theorem add_fresh_v_thm {α : Type} (a : α → v → Prop) :
    Arrow (LIST_TYPE (PAIR_TYPE a NUM)) (Arrow NUM (Arrow a (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE a NUM))))) add_fresh
      add_fresh_v := by
  code_proof; front_side

theorem map_add_fresh_v.recur  (n : Nat) :
    (∀ x3, sizeOf x3 < n → Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (NUM) (Arrow (ml_translator.Eq (LIST_TYPE STRING_TYPE) x3) (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))))) map_add_fresh map_add_fresh_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x3 hm; code_rec; front_side
    all_goals (have q := ‹dafny_freshen.add_fresh _ _ _ = _›; unfold dafny_freshen.add_fresh at q; cases q; first | exact Eq.refl _ | (delta dafny_freshen.map_add_fresh; rfl) | (unfold dafny_freshen.map_add_fresh; with_unfolding_all rfl) | (generalize ‹List mlstring› = l; cases l <;> with_unfolding_all rfl))


/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM --> LIST_TYPE STRING_TYPE -->
   PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))) map_add_fresh map_add_fresh_v -/
theorem map_add_fresh_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
      (Arrow NUM (Arrow (LIST_TYPE STRING_TYPE) (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))))) map_add_fresh
      map_add_fresh_v := by
  exact unEq' (fun x3 => ((map_add_fresh_v.recur _) x3 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq h))))

theorem freshen_exp_v.recur  (n : Nat) :
    (∀ x5, sizeOf x5 < n → Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (NUM) (Arrow (ml_translator.Eq DAFNY_AST_EXP_TYPE x5) (PAIR_TYPE NUM DAFNY_AST_EXP_TYPE))))) freshen_exp freshen_exp_v) ∧
    (∀ x5, sizeOf x5 < n → Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (NUM) (Arrow (ml_translator.Eq (LIST_TYPE DAFNY_AST_EXP_TYPE) x5) (PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_EXP_TYPE)))))) freshen_exps freshen_exps_v) := by
  induction n with
  | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro x5 hm; code_rec; front_side
      all_goals (have q1 := ‹dafny_freshen.add_fresh _ _ _ = _›; have q2 := ‹dafny_freshen.freshen_exp _ _ _ _ _ = _›; unfold dafny_freshen.add_fresh at q1; cases q1; first | rfl | (simp only at q2; simp only [q2]))
    · intro x5 hm; code_rec; front_side


/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM --> DAFNY_AST_EXP_TYPE --> PAIR_TYPE NUM DAFNY_AST_EXP_TYPE)
    freshen_exp freshen_exp_v -/
theorem freshen_exp_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
          (Arrow NUM (Arrow DAFNY_AST_EXP_TYPE (PAIR_TYPE NUM DAFNY_AST_EXP_TYPE)))))
      freshen_exp freshen_exp_v := by
  exact unEq' (fun x5 => ((freshen_exp_v.recur _).1 x5 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq h))))))))

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM --> LIST_TYPE DAFNY_AST_EXP_TYPE -->
   PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_EXP_TYPE)) freshen_exps freshen_exps_v -/
theorem freshen_exps_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
          (Arrow NUM (Arrow (LIST_TYPE DAFNY_AST_EXP_TYPE) (PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_EXP_TYPE))))))
      freshen_exps freshen_exps_v := by
  exact unEq' (fun x5 => ((freshen_exp_v.recur _).2 x5 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq h))))))))

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM --> DAFNY_AST_LHS_EXP_TYPE --> PAIR_TYPE NUM DAFNY_AST_LHS_EXP_TYPE)
    freshen_lhs_exp freshen_lhs_exp_v -/
theorem freshen_lhs_exp_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
          (Arrow NUM (Arrow DAFNY_AST_LHS_EXP_TYPE (PAIR_TYPE NUM DAFNY_AST_LHS_EXP_TYPE)))))
      freshen_lhs_exp freshen_lhs_exp_v := by
  code_proof; front_side

theorem freshen_lhs_exps_v.recur  (n : Nat) :
    (∀ x5, sizeOf x5 < n → Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (NUM) (Arrow (ml_translator.Eq (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE) x5) (PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE)))))) freshen_lhs_exps freshen_lhs_exps_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x5 hm; code_rec; front_side


/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM --> LIST_TYPE DAFNY_AST_LHS_EXP_TYPE -->
   PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE)) freshen_lhs_exps freshen_lhs_exps_v -/
theorem freshen_lhs_exps_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
          (Arrow NUM (Arrow (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE) (PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_LHS_EXP_TYPE))))))
      freshen_lhs_exps freshen_lhs_exps_v := by
  exact unEq' (fun x5 => ((freshen_lhs_exps_v.recur _) x5 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq h))))))))

/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM --> DAFNY_AST_RHS_EXP_TYPE --> PAIR_TYPE NUM DAFNY_AST_RHS_EXP_TYPE)
    freshen_rhs_exp freshen_rhs_exp_v -/
theorem freshen_rhs_exp_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
          (Arrow NUM (Arrow DAFNY_AST_RHS_EXP_TYPE (PAIR_TYPE NUM DAFNY_AST_RHS_EXP_TYPE)))))
      freshen_rhs_exp freshen_rhs_exp_v := by
  code_proof; front_side

theorem freshen_rhs_exps_v.recur  (n : Nat) :
    (∀ x5, sizeOf x5 < n → Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (NUM) (Arrow (ml_translator.Eq (LIST_TYPE DAFNY_AST_RHS_EXP_TYPE) x5) (PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_RHS_EXP_TYPE)))))) freshen_rhs_exps freshen_rhs_exps_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x5 hm; code_rec; front_side


/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM --> LIST_TYPE DAFNY_AST_RHS_EXP_TYPE -->
   PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_RHS_EXP_TYPE)) freshen_rhs_exps freshen_rhs_exps_v -/
theorem freshen_rhs_exps_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
          (Arrow NUM (Arrow (LIST_TYPE DAFNY_AST_RHS_EXP_TYPE) (PAIR_TYPE NUM (LIST_TYPE DAFNY_AST_RHS_EXP_TYPE))))))
      freshen_rhs_exps freshen_rhs_exps_v := by
  exact unEq' (fun x5 => ((freshen_rhs_exps_v.recur _) x5 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq h))))))))

theorem freshen_stmt_v.recur  (n : Nat) :
    (∀ x5, sizeOf x5 < n → Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM)) (Arrow (NUM) (Arrow (ml_translator.Eq DAFNY_AST_STATEMENT_TYPE x5) (PAIR_TYPE NUM DAFNY_AST_STATEMENT_TYPE))))) freshen_stmt freshen_stmt_v) := by
  induction n with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro x5 hm; code_rec; front_side
    all_goals (have q1 := ‹dafny_freshen.add_fresh _ _ _ = _›; have q2 := ‹dafny_freshen.freshen_stmt _ _ _ _ _ = _›; unfold dafny_freshen.add_fresh at q1; cases q1; first | rfl | (simp only at q2; simp only [q2]))


/- HOL4: (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) -->
   LIST_TYPE (PAIR_TYPE STRING_TYPE NUM) --> NUM --> DAFNY_AST_STATEMENT_TYPE --> PAIR_TYPE NUM DAFNY_AST_STATEMENT_TYPE)
    freshen_stmt freshen_stmt_v -/
theorem freshen_stmt_v_thm :
    Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
      (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
        (Arrow (LIST_TYPE (PAIR_TYPE STRING_TYPE NUM))
          (Arrow NUM (Arrow DAFNY_AST_STATEMENT_TYPE (PAIR_TYPE NUM DAFNY_AST_STATEMENT_TYPE)))))
      freshen_stmt freshen_stmt_v := by
  exact unEq' (fun x5 => ((freshen_stmt_v.recur _) x5 (Nat.lt_succ_self _))) (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq' h (fun _ _ h => (unEq h))))))))

/- HOL4: (DAFNY_AST_MEMBER_DECL_TYPE --> DAFNY_AST_MEMBER_DECL_TYPE) freshen_member freshen_member_v -/
theorem freshen_member_v_thm :
    Arrow DAFNY_AST_MEMBER_DECL_TYPE DAFNY_AST_MEMBER_DECL_TYPE freshen_member freshen_member_v := by
  code_proof; front_side

/- HOL4: (DAFNY_AST_PROGRAM_TYPE --> DAFNY_AST_PROGRAM_TYPE) freshen_program freshen_program_v -/
theorem freshen_program_v_thm :
    Arrow DAFNY_AST_PROGRAM_TYPE DAFNY_AST_PROGRAM_TYPE freshen_program freshen_program_v := by
  code_proof; front_side

end dafny_freshenProg
