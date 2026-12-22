import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes
import CakeML.Aux.M6PartD.Refs

noncomputable section
open Classical
namespace monadic_doubleArgProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase
open ml_monad_translator (handle_all)
open ml_monad_translatorBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v (a : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x => Conv (some (TypeStamp (mlit "Some") 2 1)) [a x]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE (a : α → v → Prop) : Option α → v → Prop
  | none, w => w = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x, w => ∃ u, w = Conv (some (TypeStamp (mlit "Some") 2 1)) [u] ∧ a x u
/- HOL4: Datatype:
  state_num_refs = <| the_num_ref : num |>
End -/
structure state_num_refs where
  the_num_ref : Nat
  deriving Nonempty
/- HOL4: get_the_num_ref = (λstate. (M_success state.the_num_ref,state)) -/
def get_the_num_ref : M state_num_refs (Nat) γ := fun s => (M_success s.the_num_ref,s)
/- HOL4: ∀x. set_the_num_ref x = (λstate. (M_success (),state with the_num_ref := x)) -/
def set_the_num_ref (x : Nat) : M state_num_refs Unit γ := fun s => (M_success (),{s with the_num_ref := x})
/- HOL4: ref_init_the_num_ref = 0 -/
def ref_init_the_num_ref : Nat := 0
/- HOL4: NUM ref_init_the_num_ref ref_init_the_num_ref_v -/
def ref_init_the_num_ref_v := NUM_v ref_init_the_num_ref
/- HOL4: ∀po. ref_init_the_num_ref_refs po = [] -/
def ref_init_the_num_ref_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_the_num_refOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_the_num_ref_po -/
def ref_init_the_num_ref_po := (Classical.choice (inferInstance : Nonempty ref_init_the_num_refOracle)).fn
/- HOL4: the_num_ref = Loc T 0 -/
def the_num_ref := Loc True 0
/- HOL4: STATE_NUM_REFS = (λstate. REF_REL NUM the_num_ref state.the_num_ref) -/
def STATE_NUM_REFS (s : state_num_refs) : hprop := REF_REL NUM the_num_ref s.the_num_ref
/- HOL4: ∀x. double x = if x = 0 then 0 else double (x − 1) + 2 -/
def double : Nat → Nat
  | 0 => 0
  | n+1 => double n + 2
/- HOL4: ∀n carry. double_tail_rec_aux n carry = if n = 0 then carry else double_tail_rec_aux (n − 1) (carry + 2) -/
def double_tail_rec_aux : Nat → Nat → Nat
  | 0,c => c
  | n+1,c => double_tail_rec_aux n (c+2)
/- HOL4: ∀x. double_tail_rec x = if x = 0 then 0 else double_tail_rec_aux x 0 -/
def double_tail_rec (n : Nat) := double_tail_rec_aux n 0
/- HOL4: ∀x. double_ref x =
      case x of 0 => st_ex_return 0 | SUC v => st_ex_bind (double_ref v) (λresult. st_ex_return (result + 2)) -/
def double_ref : Nat → M α Nat β
  | 0 => st_ex_return 0
  | n+1 => st_ex_bind (double_ref n) fun r => st_ex_return (r+2)
/- HOL4: monadic_doubleArgProg_env = write «ref_init_the_num_ref» ref_init_the_num_ref_v empty_env -/
def monadic_doubleArgProg_env : sem_env v :=
  write (mlit "ref_init_the_num_ref") ref_init_the_num_ref_v empty_env
/- HOL4: monadic_doubleArgProg_env_0 = write «the_num_ref» the_num_ref monadic_doubleArgProg_env -/
def monadic_doubleArgProg_env_0 : sem_env v :=
  write (mlit "the_num_ref") the_num_ref monadic_doubleArgProg_env
/- HOL4: double_v =
  Recclosure (merge_env monadic_doubleArgProg_env_0 init_env)
    [(«double»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
        (App (Arith Add IntT)
           [App Opapp [Var (Short «double»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]; Lit (IntLit 2)]))]
    «double» -/
def double_v : v :=
  Recclosure (merge_env monadic_doubleArgProg_env_0 init_env) [((mlit "double"),(mlit "v1"), ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.App (ast.Arith ast.Add IntT) [ast.App Opapp [ast.Var (Short (mlit "double")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]], ast.Lit (ast.IntLit 2)]))] (mlit "double")
/- HOL4: monadic_doubleArgProg_env_1 = write «double» double_v monadic_doubleArgProg_env_0 -/
def monadic_doubleArgProg_env_1 : sem_env v :=
  write (mlit "double") double_v monadic_doubleArgProg_env_0
/- HOL4: double_tail_rec_aux_v =
  Recclosure (merge_env monadic_doubleArgProg_env_1 init_env)
    [(«double_tail_rec_aux»,«v2»,
      Fun «v1»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v1»))
           (App Opapp
              [App Opapp [Var (Short «double_tail_rec_aux»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
               App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 2)]])))] «double_tail_rec_aux» -/
def double_tail_rec_aux_v : v :=
  Recclosure (merge_env monadic_doubleArgProg_env_1 init_env) [((mlit "double_tail_rec_aux"),(mlit "v2"), ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1"))) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "double_tail_rec_aux")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2)]])))] (mlit "double_tail_rec_aux")
/- HOL4: monadic_doubleArgProg_env_2 = write «double_tail_rec_aux» double_tail_rec_aux_v monadic_doubleArgProg_env_1 -/
def monadic_doubleArgProg_env_2 : sem_env v :=
  write (mlit "double_tail_rec_aux") double_tail_rec_aux_v monadic_doubleArgProg_env_1
/- HOL4: double_tail_rec_v =
  Closure (merge_env monadic_doubleArgProg_env_2 init_env) «v1»
    (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
       (App Opapp [App Opapp [Var (Short «double_tail_rec_aux»); Var (Short «v1»)]; Lit (IntLit 0)])) -/
def double_tail_rec_v : v :=
  Closure (merge_env monadic_doubleArgProg_env_2 init_env) (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "double_tail_rec_aux")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)]))
/- HOL4: monadic_doubleArgProg_env_3 = write «double_tail_rec» double_tail_rec_v monadic_doubleArgProg_env_2 -/
def monadic_doubleArgProg_env_3 : sem_env v :=
  write (mlit "double_tail_rec") double_tail_rec_v monadic_doubleArgProg_env_2
/- HOL4: monadic_doubleArgProg_env_4 =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) monadic_doubleArgProg_env_3) -/
def monadic_doubleArgProg_env_4 : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) monadic_doubleArgProg_env_3)
/- HOL4: double_ref_v =
  Recclosure (merge_env monadic_doubleArgProg_env_4 init_env)
    [(«double_ref»,«v2»,
      If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Lit (IntLit 0))
        (Let (SOME «v1») (App Opapp [Var (Short «double_ref»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]])
           (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 2)])))] «double_ref» -/
def double_ref_v : v :=
  Recclosure (merge_env monadic_doubleArgProg_env_4 init_env) [((mlit "double_ref"),(mlit "v2"), ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "double_ref")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2)])))] (mlit "double_ref")
/- HOL4: monadic_doubleArgProg_env_5 = write «double_ref» double_ref_v monadic_doubleArgProg_env_4 -/
def monadic_doubleArgProg_env_5 : sem_env v :=
  write (mlit "double_ref") double_ref_v monadic_doubleArgProg_env_4
/- HOL4: ∀ffi po.
    monadic_doubleArgProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 2; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := ref_init_the_num_ref_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def monadic_doubleArgProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 2, next_exn_stamp := 4, ptr_eq_oracle := ref_init_the_num_ref_po x.2}
/- HOL4: ∀ffi po.
    monadic_doubleArgProg_st_0 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_the_num_ref_v]; ffi := ffi; next_type_stamp := 2; next_exn_stamp := 4;
      eval_state := NONE; ptr_eq_oracle := ref_init_the_num_ref_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def monadic_doubleArgProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_ref_v], next_type_stamp := 2, next_exn_stamp := 4, ptr_eq_oracle := ref_init_the_num_ref_po x.2}
/- HOL4: ∀ffi po.
    monadic_doubleArgProg_st_1 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_the_num_ref_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4;
      eval_state := NONE; ptr_eq_oracle := ref_init_the_num_ref_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def monadic_doubleArgProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_ref_v], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := ref_init_the_num_ref_po x.2}

private structure TemporaryCode where
  temp_ref_init_the_num_ref_code : ast.exp
  temp_double_tail_rec_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: monadic_doubleArgProg$@temp____ref_init_the_num_ref_code____ : exp -/
def temp_ref_init_the_num_ref_code : ast.exp := temporaryCode.temp_ref_init_the_num_ref_code
/- HOL4: monadic_doubleArgProg$@temp____double_tail_rec_code____ : exp -/
def temp_double_tail_rec_code : ast.exp := temporaryCode.temp_double_tail_rec_code
/- HOL4: ∀f n. state_num_refs n with the_num_ref updated_by f = state_num_refs (f n) -/
def state_num_refs.the_num_ref_fupd (g : (Nat) → Nat) (s : state_num_refs) : state_num_refs := {s with the_num_ref := g s.the_num_ref}
/- HOL4: ∀a0 f. state_num_refs_CASE (state_num_refs a0) f = f a0 -/
def state_num_refs_CASE {ρ : Type} (z : state_num_refs) (h0 : (Nat) → ρ) : ρ :=
  match z with
  | .mk x0 => h0 x0
/- HOL4: ∀a0. state_num_refs_size (state_num_refs a0) = 1 + a0 -/
/- HOL4: ∀a0. state_num_refs_size (state_num_refs a0) = 1 + a0 -/
def state_num_refs_size : state_num_refs → Nat
  | .mk x0 => 1 + x0
/- HOL4: (∀a. state_num_refs_ABS (state_num_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_num_refs_REP (state_num_refs_ABS r) = r -/
private structure state_num_refsBij where
  abs : ((Nat)) → state_num_refs
  rep : state_num_refs → ((Nat))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_num_refsFrom : ((Nat)) → state_num_refs
  | (x0) => .mk x0
private def state_num_refsTo : state_num_refs → ((Nat))
  | .mk x0 => (x0)
private def state_num_refsChoice : state_num_refsBij  :=
  Classical.choice ⟨⟨state_num_refsFrom, state_num_refsTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. state_num_refs_ABS (state_num_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_num_refs_REP (state_num_refs_ABS r) = r -/
def state_num_refs_ABS := (state_num_refsChoice ).abs
/- HOL4: (∀a. state_num_refs_ABS (state_num_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_num_refs_REP (state_num_refs_ABS r) = r -/
def state_num_refs_REP := (state_num_refsChoice ).rep
/- HOL4: state_num_refs_CONS = state_num_refs_ABS -/
/- HOL4: state_num_refs_CONS = state_num_refs_ABS -/
def state_num_refs_CONS := (state_num_refsChoice ).abs

/- HOL4: NUM x1 xv1 ⇒
  app p double_ref_v [xv1] (STATE_NUM_REFS state)
    (POSTve (λrv. SEP_EXISTS refs' r. STATE_NUM_REFS refs' * &(double_ref x1 state = (M_success r,refs')) * &NUM r rv)
       (λev. SEP_EXISTS refs' e. STATE_NUM_REFS refs' * &(double_ref x1 state = (M_failure e,refs')) * &UNIT_TYPE e ev)) -/
open Aux.M6PartD cfApp cfStore

theorem double_ref_thm (p : ffi_proj φ) (x1 : Nat) (xv1 : v) (state : state_num_refs) :
    NUM x1 xv1 →
    cfApp.app p double_ref_v [xv1] (STATE_NUM_REFS state)
      (POSTve
        (fun rv => SEP_EXISTS fun refs' => SEP_EXISTS fun r =>
          STAR (STATE_NUM_REFS refs')
            (STAR (set_sep.cond (double_ref (β := Unit) x1 state = (M_success r, refs')))
              (set_sep.cond (NUM r rv))))
        (fun ev => SEP_EXISTS fun refs' => SEP_EXISTS fun e =>
          STAR (STATE_NUM_REFS refs')
            (STAR (set_sep.cond (double_ref x1 state = (M_failure e, refs')))
              (set_sep.cond (UNIT_TYPE e ev))))) := by
  intro h
  obtain rfl : xv1 = NUM_v x1 := h
  have answer : double_ref (β := Unit) x1 state = (M_success (x1*2),state) := by
    induction x1 with
    | zero => rfl
    | succ n ih =>
      rw [double_ref,st_ex_bind,ih]
      rw [Nat.succ_mul]
      rfl
  have run : app p double_ref_v [NUM_v x1] (STATE_NUM_REFS state)
      (POSTv fun z => STAR (set_sep.cond (z = NUM_v (x1*2))) (STATE_NUM_REFS state)) := by
    clear answer
    induction x1 with
    | zero =>
      unfold double_ref_v
      apply recOne
      refine ifEval (testZero 0 rfl) ?_ (fun h => (h rfl).elim)
      exact fun _ => resultVal (x := NUM_v 0) rfl fun _ hi => pureStar rfl hi
    | succ n ih =>
      unfold double_ref_v
      apply recOne
      refine ifEval (testZero (n+1) rfl) (fun h => (Nat.succ_ne_zero n h).elim) ?_
      intro _
      refine stepLet (callPure ih rfl (evalPred n rfl)) ?_
      rintro _ rfl
      refine primVal (vs := [NUM_v (n*2),NUM_v 2]) rfl (by simp) ?_
      intro s
      delta do_app
      simp [NUM_v,do_arith,EVERY,check_type,the_Litv_IntLit,Nat.succ_mul]
  refine app_weaken _ _ _ _ _ _ run ?_
  intro r i hi
  cases r <;> try exact False.elim hi.2
  obtain ⟨_,j,hs,⟨rfl,rfl⟩,hj⟩ := hi
  exact ⟨state,x1*2,i,EMPTY,(SPLIT_emp2 _ _).mpr rfl,fromEmp ⟨_,_,hs,rfl,hj⟩,
    pureStar answer ⟨rfl,rfl⟩⟩

end monadic_doubleArgProg
