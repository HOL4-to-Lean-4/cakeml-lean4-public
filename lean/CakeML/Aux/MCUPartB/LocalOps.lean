/-
  Auxiliary (part B of the saved certificates): one tactic for the operations on the components of the local state.
-/
import CakeML.Aux.MCUPartB.LocalCerts

namespace Aux.MCUPartB
open ast semanticPrimitives mlstring «namespace» array_local_stateProg

/-- use the term `t` if the goal is about the code `e`; other code is rejected without unfolding -/
macro "op_case_cert " e:term:max " => " t:term : tactic =>
  `(tactic| ((with_reducible change ml_monad_translator.EvalM _ _ _ $e _ _); exact $t))

/-- an operation on a component of `STATE_REFS`; the hypotheses are in the context -/
macro "state_op_cert" : tactic => `(tactic| first
  | op_case_cert (ast.App Opderef [ast.Var (Short (mlit "ref1"))]) => refGet at0 (by assumption)
  | op_case_cert (ast.App Opderef [ast.Var (Short (mlit "ref2"))]) => refGet at1 (by assumption)
  | op_case_cert (ast.App Opassign [ast.Var (Short (mlit "ref1")), _]) =>
      refSet (get := state_refs.ref1) (set := fun x s => {s with ref1 := x}) at0
        (fun _ _ => rfl) (fun _ _ => rfl) (by assumption) (by assumption)
  | op_case_cert (ast.App Opassign [ast.Var (Short (mlit "ref2")), _]) =>
      refSet (get := state_refs.ref2) (set := fun x s => {s with ref2 := x}) at1
        (fun _ _ => rfl) (fun _ _ => rfl) (by assumption) (by assumption)
  | op_case_cert (ast.App Opassign [ast.Var (Short (mlit "rarray1")), _]) =>
      rAlloc (get := state_refs.rarray1) (set := fun x s => {s with rarray1 := x}) at2
        (fun _ _ => rfl) (fun _ _ => rfl) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Opassign [ast.Var (Short (mlit "rarray2")), _]) =>
      rAlloc (get := state_refs.rarray2) (set := fun x s => {s with rarray2 := x}) at3
        (fun _ _ => rfl) (fun _ _ => rfl) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Opassign [ast.Var (Short (mlit "rbarray")), _]) =>
      rbAlloc at4 (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Opassign [ast.Var (Short (mlit "rbits")), _]) =>
      rbitAlloc at5 (by intros; rfl) (by intros; rfl) (by assumption) (by assumption)
  | op_case_cert (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "rarray1"))]]) => rLen at2 (by assumption)
  | op_case_cert (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "rarray2"))]]) => rLen at3 (by assumption)
  | op_case_cert (ast.App Alength [ast.Var (Short (mlit "farray1"))]) => fLen at6 (by assumption)
  | op_case_cert (ast.App Alength [ast.Var (Short (mlit "farray2"))]) => fLen at7 (by assumption)
  | op_case_cert (ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbarray"))]]) => rbLen at4 (by assumption)
  | op_case_cert (ast.App Aw8length [ast.Var (Short (mlit "fbarray"))]) => bLen at8 (by assumption)
  | op_case_cert (ast.App (Arith ast.Mul IntT) [_, ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbits"))]]]) =>
      rbitLen at5 (by assumption)
  | op_case_cert (ast.App (Arith ast.Mul IntT) [_, ast.App Aw8length [ast.Var (Short (mlit "fbits"))]]) =>
      bitLen at9 (by assumption)
  | op_case_cert (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], _]) =>
      rSub at2 rfl (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray2"))], _]) =>
      rSub at3 rfl (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Asub [ast.Var (Short (mlit "farray1")), _]) =>
      fSub at6 rfl (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Asub [ast.Var (Short (mlit "farray2")), _]) =>
      fSub at7 rfl (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aw8sub [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], _]) =>
      rbSub at4 rfl (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aw8sub [ast.Var (Short (mlit "fbarray")), _]) =>
      bSub at8 rfl (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aw8subBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], _]) =>
      rbitSub at5 rfl (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aw8subBit [ast.Var (Short (mlit "fbits")), _]) =>
      bitSub at9 rfl (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], _, _]) =>
      rUpd at2 rfl (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray2"))], _, _]) =>
      rUpd at3 rfl (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aupdate [ast.Var (Short (mlit "farray1")), _, _]) =>
      fUpd at6 rfl (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aupdate [ast.Var (Short (mlit "farray2")), _, _]) =>
      fUpd at7 rfl (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aw8update [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], _, _]) =>
      rbUpd at4 rfl (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aw8update [ast.Var (Short (mlit "fbarray")), _, _]) =>
      bUpd at8 rfl (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aw8updateBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], _, _]) =>
      rbitUpd at5 rfl (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption) (by assumption)
  | op_case_cert (ast.App Aw8updateBit [ast.Var (Short (mlit "fbits")), _, _]) =>
      bitUpd at9 rfl (by intros; rfl) (by intros; rfl) (by assumption) (by assumption) (by assumption) (by assumption))

end Aux.MCUPartB
