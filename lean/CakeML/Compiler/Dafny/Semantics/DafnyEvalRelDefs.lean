import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_eval_rel
open HOL
open dafny_ast (bin_op exp lhs_exp rhs_exp statement)
open dafny_evaluate (assign_values evaluate_exp evaluate_rhs_exp evaluate_rhs_exps evaluate_stmt)
open dafny_semanticPrimitives (error_result exp_result sem_env state stmt_result stop value)

/- HOL4: ∀st env e v. eval_exp st env e v ⇔ ∃ck1 ck2. evaluate_exp (st with clock := ck1) env e = (st with clock := ck2,Rval v) -/
def eval_exp (st : state) (env : sem_env) (e : exp) (v : value) : Prop :=
  ∃ ck1 ck2, evaluate_exp { st with clock := ck1 } env e = ({ st with clock := ck2 }, exp_result.Rval v)

/- HOL4: ∀st env e st' v.
    eval_rhs_exp st env e st' v ⇔
    ∃ck1 ck2. evaluate_rhs_exp (st with clock := ck1) env e = (st' with clock := ck2,Rval v) -/
def eval_rhs_exp (st : state) (env : sem_env) (e : rhs_exp) (st' : state) (v : value) : Prop :=
  ∃ ck1 ck2, evaluate_rhs_exp { st with clock := ck1 } env e = ({ st' with clock := ck2 }, exp_result.Rval v)

/- HOL4: ∀st env es st' vs.
    eval_rhs_exps st env es st' vs ⇔
    ∃ck1 ck2. evaluate_rhs_exps (st with clock := ck1) env es = (st' with clock := ck2,Rval vs) -/
def eval_rhs_exps (st : state) (env : sem_env) (es : List rhs_exp) (st' : state) (vs : List value) : Prop :=
  ∃ ck1 ck2, evaluate_rhs_exps { st with clock := ck1 } env es = ({ st' with clock := ck2 }, exp_result.Rval vs)

/- HOL4: ∀st env lhss rhss st'.
    assi_values st env lhss rhss st' ⇔
    ∃ck1 ck2. assign_values (st with clock := ck1) env lhss rhss = (st' with clock := ck2,Rcont) -/
def assi_values (st : state) (env : sem_env) (lhss : List lhs_exp) (rhss : List value) (st' : state) : Prop :=
  ∃ ck1 ck2, assign_values { st with clock := ck1 } env lhss rhss = ({ st' with clock := ck2 }, stmt_result.Rcont)

/- HOL4: ∀st env body st' ret.
    eval_stmt st env body st' ret ⇔
    ∃ck1 ck2. evaluate_stmt (st with clock := ck1) env body = (st' with clock := ck2,ret) ∧ ret ≠ Rstop (Serr Rtimeout) -/
def eval_stmt (st : state) (env : sem_env) (body : statement) (st' : state) (ret : stmt_result) : Prop :=
  ∃ ck1 ck2,
    evaluate_stmt { st with clock := ck1 } env body = ({ st' with clock := ck2 }, ret) ∧
      ¬ret = stmt_result.Rstop (stop.Serr error_result.Rtimeout)

/- HOL4: ∀st env e. eval_true st env e ⇔ eval_exp st env e (BoolV T) -/
def eval_true (st : state) (env : sem_env) (e : exp) : Prop := eval_exp st env e (value.BoolV True)

/- HOL4: ∀e. e ⇔ ∀st env. eval_true st env e -/
def valid (e : exp) : Prop := ∀ (st : state) (env : sem_env), eval_true st env e

/- HOL4: ∀e. CanEval e = dfy_eq e e -/
def CanEval (e : exp) : exp := exp.BinOp bin_op.Eq e e

/- HOL4: ∀e. IsBool e = CanEval (dfy_eq e True) -/
def IsBool (e : exp) : exp := CanEval (exp.BinOp bin_op.Eq e (exp.Lit (dafny_ast.lit.BoolL True)))

/- HOL4: conj [] = True ∧ (∀x. conj [x] = x) ∧ ∀x v3 v2. conj (x::v2::v3) = BinOp And x (conj (v2::v3)) -/
def conj : List exp → exp
  | [] => exp.Lit (dafny_ast.lit.BoolL True)
  | [x] => x
  | x :: v2 :: v3 => exp.BinOp bin_op.And x (conj (v2 :: v3))

end dafny_eval_rel
