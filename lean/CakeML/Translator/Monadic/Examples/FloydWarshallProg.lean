import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace floyd_warshallProg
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
  graph = <| adj_mat : (num option) list
           ; dim     : num
           |>
End -/
structure graph where
  adj_mat : List (Option Nat)
  dim : Nat
  deriving Nonempty
/- HOL4: Datatype:
  state_exn = Fail string | Subscript
End -/
inductive state_exn where
  | Fail : string → state_exn
  | Subscript : state_exn
  deriving Nonempty
export state_exn (Fail Subscript)
/- HOL4: ∀e1. raise_Fail e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail (x0 : string) : M graph β state_exn := fun s => (M_failure (Fail x0),s)
/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => f e1 state
       | (M_failure Subscript,state) => (M_failure Subscript,state)) -/
def handle_Fail (x : M graph β state_exn) (f : string → M graph β state_exn) : M graph β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail x0),t) => f x0 t
  | r => r
/- HOL4: raise_Subscript = (λstate. (M_failure Subscript,state)) -/
def raise_Subscript  : M graph β state_exn := fun s => (M_failure (Subscript ),s)
/- HOL4: ∀x f.
    handle_Subscript x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => (M_failure (Fail e1),state)
       | (M_failure Subscript,state) => f state) -/
def handle_Subscript (x : M graph β state_exn) (f : M graph β state_exn) : M graph β state_exn := fun s =>
  match x s with
  | (.M_failure (.Subscript ),t) => f  t
  | r => r
/- HOL4: (∀s. STATE_EXN_v (Fail s) = Conv (SOME (ExnStamp 4)) [LIST_v CHAR_v s]) ∧
  STATE_EXN_v Subscript = Conv (SOME (ExnStamp 3)) [] -/
def STATE_EXN_v : state_exn → v
  | .Fail x0 => Conv (some (ExnStamp 4)) [LIST_v CHAR_v x0]
  | .Subscript  => Conv (some (ExnStamp 3)) []
/- HOL4: (∀x_1_x1_1_ v.
     STATE_EXN_TYPE (Fail x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (ExnStamp 4)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1) ∧
  ∀v. STATE_EXN_TYPE Subscript v ⇔ v = Conv (SOME (ExnStamp 3)) [] -/
def STATE_EXN_TYPE : state_exn → v → Prop
  | .Fail x0,w => ∃ u0, w = Conv (some (ExnStamp 4)) [u0] ∧ LIST_TYPE CHAR x0 u0
  | .Subscript ,w => w = Conv (some (ExnStamp 3)) []
/- HOL4: get_adj_mat = (λstate. (M_success state.adj_mat,state)) -/
def get_adj_mat : M graph (List (Option Nat)) γ := fun s => (M_success s.adj_mat,s)
/- HOL4: ∀x. set_adj_mat x = (λstate. (M_success (),state with adj_mat := x)) -/
def set_adj_mat (x : List (Option Nat)) : M graph Unit γ := fun s => (M_success (),{s with adj_mat := x})
/- HOL4: adj_mat_length = Marray_length (λstate. state.adj_mat) -/
def adj_mat_length : M graph Nat γ := Marray_length graph.adj_mat
/- HOL4: adj_mat_sub = Marray_sub (λstate. state.adj_mat) Subscript -/
def adj_mat_sub : Nat → M graph (Option Nat) state_exn := Marray_sub graph.adj_mat Subscript
/- HOL4: update_adj_mat = Marray_update (λstate. state.adj_mat) (λx state. state with adj_mat := x) Subscript -/
def update_adj_mat := Marray_update graph.adj_mat (fun x (s : graph) => {s with adj_mat := x}) Subscript
/- HOL4: alloc_adj_mat = Marray_alloc (λx state. state with adj_mat := x) -/
def alloc_adj_mat (n : Nat) (x : (Option Nat)) : M graph Unit γ := Marray_alloc (fun x (s : graph) => {s with adj_mat := x}) n x
/- HOL4: rarray_init_adj_mat = [] -/
def rarray_init_adj_mat : List (Option Nat) := []
/- HOL4: rarray_init_adj_mat_v = [] -/
def rarray_init_adj_mat_v : List v := []
/- HOL4: get_dim = (λstate. (M_success state.dim,state)) -/
def get_dim : M graph (Nat) γ := fun s => (M_success s.dim,s)
/- HOL4: ∀x. set_dim x = (λstate. (M_success (),state with dim := x)) -/
def set_dim (x : Nat) : M graph Unit γ := fun s => (M_success (),{s with dim := x})
/- HOL4: ref_init_dim = 0 -/
def ref_init_dim : Nat := 0
/- HOL4: NUM ref_init_dim ref_init_dim_v -/
def ref_init_dim_v := NUM_v ref_init_dim
/- HOL4: ∀po. ref_init_dim_refs po = [] -/
def ref_init_dim_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_dimOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_dim_po -/
def ref_init_dim_po := (Classical.choice (inferInstance : Nonempty ref_init_dimOracle)).fn
/- HOL4: dim = Loc T 0 -/
def dim := Loc True 0
/- HOL4: rarray_init_adj_mat_loc = Loc T 1 -/
def rarray_init_adj_mat_loc := Loc True 1
/- HOL4: rarray_init_adj_mat_ref = Loc T 2 -/
def rarray_init_adj_mat_ref := Loc True 2
/- HOL4: GRAPH = (λstate. REF_REL NUM dim state.dim * RARRAY_REL (OPTION_TYPE NUM) rarray_init_adj_mat_ref state.adj_mat) -/
def GRAPH (s : graph) : hprop := STAR (REF_REL NUM dim s.dim) (RARRAY_REL (OPTION_TYPE NUM) rarray_init_adj_mat_ref s.adj_mat)
/- HOL4: ∀n. mk_graph n = st_ex_bind (set_dim n) (λ(). alloc_adj_mat (n * n) NONE) -/
def mk_graph (n : Nat) : M graph Unit α := st_ex_ignore_bind (set_dim n) (alloc_adj_mat (n*n) none)
/- HOL4: ∀i j. reind i j = st_ex_bind get_dim (λd. st_ex_return (i * d + j)) -/
def reind (i j : Nat) : M graph Nat α := st_ex_bind get_dim fun d => st_ex_return (i*d+j)
/- HOL4: ∀i j w. set_weight i j w = st_ex_bind (reind i j) (λpij. update_adj_mat pij (SOME w)) -/
def set_weight (i j w : Nat) := st_ex_bind (reind i j) fun k => update_adj_mat k (some w)
/- HOL4: ∀i j. get_weight i j = st_ex_bind (reind i j) (λpij. adj_mat_sub pij) -/
def get_weight (i j : Nat) := st_ex_bind (reind i j) adj_mat_sub
/- HOL4: ∀j i a. st_ex_FOR i j a = if i ≥ j then st_ex_return () else st_ex_bind (a i) (λ(). st_ex_FOR (i + 1) j a) -/
def st_ex_FOR (i j : Nat) (a : Nat → M α δ β) : M α Unit β :=
  if i ≥ j then st_ex_return () else st_ex_bind (a i) fun _ => st_ex_FOR (i+1) j a
termination_by j-i
decreasing_by omega
/- HOL4: (∀a. st_ex_FOREACH [] a = st_ex_return ()) ∧
  ∀x xs a. st_ex_FOREACH (x::xs) a = st_ex_bind (a x) (λ(). st_ex_FOREACH xs a) -/
def st_ex_FOREACH : List γ → (γ → M α δ β) → M α Unit β
  | [],_ => st_ex_return ()
  | x::xs,a => st_ex_ignore_bind (a x) (st_ex_FOREACH xs a)
/- HOL4: ∀d. init_diag d = st_ex_FOR 0 d (λi. set_weight i i 0) -/
def init_diag (d : Nat) := st_ex_FOR 0 d fun i => set_weight i i 0
/- HOL4: ∀i k j.
    relax i k j =
    st_ex_bind (get_weight i k)
      (λwik'.
         st_ex_bind (get_weight k j)
           (λwkj'.
              st_ex_bind (get_weight i j)
                (λwij'.
                   case (wik',wkj',wij') of
                     (NONE,v1) => st_ex_return ()
                   | (SOME wik,NONE,v7) => st_ex_return ()
                   | (SOME wik,SOME wkj,NONE) => set_weight i j (wik + wkj)
                   | (SOME wik,SOME wkj,SOME wij) =>
                     if wik + wkj < wij then set_weight i j (wik + wkj) else st_ex_return ()))) -/
def relax (i k j : Nat) := st_ex_bind (get_weight i k) fun a => st_ex_bind (get_weight k j) fun b =>
  st_ex_bind (get_weight i j) fun c => match a,b,c with
    | some x,some y,none => set_weight i j (x+y)
    | some x,some y,some z => if x+y < z then set_weight i j (x+y) else st_ex_return ()
    | _,_,_ => st_ex_return ()
/- HOL4: ∀d. floyd_warshall d = st_ex_FOR 0 d (λk. st_ex_FOR 0 d (λi. st_ex_FOR 0 d (λj. relax i k j))) -/
def floyd_warshall (d : Nat) := st_ex_FOR 0 d fun k => st_ex_FOR 0 d fun i => st_ex_FOR 0 d fun j => relax i k j
/- HOL4: init_g = <|dim := ref_init_dim; adj_mat := rarray_init_adj_mat|> -/
def init_g : graph := ⟨rarray_init_adj_mat,ref_init_dim⟩
/- HOL4: ∀ls.
    init_from_ls ls =
    st_ex_bind get_dim (λd. st_ex_bind (init_diag d) (λ(). st_ex_FOREACH ls (λ(i,j,w). set_weight i j w))) -/
def init_from_ls (xs : List (Nat × Nat × Nat)) := st_ex_bind get_dim fun d => st_ex_ignore_bind (init_diag d) (st_ex_FOREACH xs fun (i,j,w) => set_weight i j w)
/- HOL4: ∀d ls. do_floyd d ls = st_ex_bind (mk_graph d) (λ(). st_ex_bind (init_from_ls ls) (λ(). floyd_warshall d)) -/
def do_floyd (d : Nat) (xs : List (Nat × Nat × Nat)) := st_ex_ignore_bind (mk_graph d) (st_ex_ignore_bind (init_from_ls xs) (floyd_warshall d))
/- HOL4: floyd_warshallProg_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def floyd_warshallProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: floyd_warshallProg_env_0 =
  write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) floyd_warshallProg_env -/
def floyd_warshallProg_env_0 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) floyd_warshallProg_env
/- HOL4: floyd_warshallProg_env_1 = write «ref_init_dim» ref_init_dim_v floyd_warshallProg_env_0 -/
def floyd_warshallProg_env_1 : sem_env v :=
  write (mlit "ref_init_dim") ref_init_dim_v floyd_warshallProg_env_0
/- HOL4: floyd_warshallProg_env_2 = write «dim» dim floyd_warshallProg_env_1 -/
def floyd_warshallProg_env_2 : sem_env v :=
  write (mlit "dim") dim floyd_warshallProg_env_1
/- HOL4: floyd_warshallProg_env_3 = write «adj_mat» rarray_init_adj_mat_ref floyd_warshallProg_env_2 -/
def floyd_warshallProg_env_3 : sem_env v :=
  write (mlit "adj_mat") rarray_init_adj_mat_ref floyd_warshallProg_env_2
/- HOL4: mk_graph_v =
  Closure (merge_env floyd_warshallProg_env_3 init_env) «v2»
    (Let (SOME «v1») (App Opassign [Var (Short «dim»); Var (Short «v2»)])
       (App Opassign
          [Var (Short «adj_mat»);
           App Aalloc [App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v2»)]; Con (SOME (Short «None»)) []]])) -/
def mk_graph_v : v :=
  Closure (merge_env floyd_warshallProg_env_3 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opassign [ast.Var (Short (mlit "dim")), ast.Var (Short (mlit "v2"))]) (ast.App Opassign [ast.Var (Short (mlit "adj_mat")), ast.App Aalloc [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "None"))) []]]))
/- HOL4: floyd_warshallProg_env_4 = write «mk_graph» mk_graph_v floyd_warshallProg_env_3 -/
def floyd_warshallProg_env_4 : sem_env v :=
  write (mlit "mk_graph") mk_graph_v floyd_warshallProg_env_3
/- HOL4: reind_v =
  Closure (merge_env floyd_warshallProg_env_4 init_env) «v2»
    (Fun «v3»
       (Let (SOME «v1») (App Opderef [Var (Short «dim»)])
          (App (Arith Add IntT) [App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v3»)]))) -/
def reind_v : v :=
  Closure (merge_env floyd_warshallProg_env_4 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "dim"))]) (ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Mul IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))])))
/- HOL4: floyd_warshallProg_env_5 = write «reind» reind_v floyd_warshallProg_env_4 -/
def floyd_warshallProg_env_5 : sem_env v :=
  write (mlit "reind") reind_v floyd_warshallProg_env_4
/- HOL4: set_weight_v =
  Closure (merge_env floyd_warshallProg_env_5 init_env) «v2»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «reind»); Var (Short «v2»)]; Var (Short «v3»)])
             (App Aupdate
                [App Opderef [Var (Short «adj_mat»)]; Var (Short «v1»); Con (SOME (Short «Some»)) [Var (Short «v4»)]])))) -/
def set_weight_v : v :=
  Closure (merge_env floyd_warshallProg_env_5 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "reind")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]) (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "adj_mat"))], ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v4"))]]))))
/- HOL4: floyd_warshallProg_env_6 = write «set_weight» set_weight_v floyd_warshallProg_env_5 -/
def floyd_warshallProg_env_6 : sem_env v :=
  write (mlit "set_weight") set_weight_v floyd_warshallProg_env_5
/- HOL4: get_weight_v =
  Closure (merge_env floyd_warshallProg_env_6 init_env) «v2»
    (Fun «v3»
       (Let (SOME «v1») (App Opapp [App Opapp [Var (Short «reind»); Var (Short «v2»)]; Var (Short «v3»)])
          (App Asub [App Opderef [Var (Short «adj_mat»)]; Var (Short «v1»)]))) -/
def get_weight_v : v :=
  Closure (merge_env floyd_warshallProg_env_6 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "reind")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))]) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "adj_mat"))], ast.Var (Short (mlit "v1"))])))
/- HOL4: floyd_warshallProg_env_7 = write «get_weight» get_weight_v floyd_warshallProg_env_6 -/
def floyd_warshallProg_env_7 : sem_env v :=
  write (mlit "get_weight") get_weight_v floyd_warshallProg_env_6
/- HOL4: st_ex_for_v =
  Recclosure (merge_env floyd_warshallProg_env_7 init_env)
    [(«st_ex_for»,«v3»,
      Fun «v4»
        (Fun «v2»
           (If (App (Test (Compare Geq) IntT) [Var (Short «v3»); Var (Short «v4»)]) (Con NONE [])
              (Let (SOME «v1») (App Opapp [Var (Short «v2»); Var (Short «v3»)])
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «st_ex_for»); App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                        Var (Short «v4»)]; Var (Short «v2»)])))))] «st_ex_for» -/
def st_ex_for_v : v :=
  Recclosure (merge_env floyd_warshallProg_env_7 init_env) [((mlit "st_ex_for"),(mlit "v3"), ast.Fun (mlit "v4") (ast.Fun (mlit "v2") (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))]) (ast.Con none []) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_for")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))])))))] (mlit "st_ex_for")
/- HOL4: floyd_warshallProg_env_8 = write «st_ex_for» st_ex_for_v floyd_warshallProg_env_7 -/
def floyd_warshallProg_env_8 : sem_env v :=
  write (mlit "st_ex_for") st_ex_for_v floyd_warshallProg_env_7
/- HOL4: st_ex_foreach_v =
  Recclosure (merge_env floyd_warshallProg_env_8 init_env)
    [(«st_ex_foreach»,«v5»,
      Fun «v4»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Con NONE []);
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
             Let (SOME «v1») (App Opapp [Var (Short «v4»); Var (Short «v3»)])
               (App Opapp [App Opapp [Var (Short «st_ex_foreach»); Var (Short «v2»)]; Var (Short «v4»)]))]))]
    «st_ex_foreach» -/
def st_ex_foreach_v : v :=
  Recclosure (merge_env floyd_warshallProg_env_8 init_env) [((mlit "st_ex_foreach"),(mlit "v5"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Con none []), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_foreach")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))]))]))] (mlit "st_ex_foreach")
/- HOL4: floyd_warshallProg_env_9 = write «st_ex_foreach» st_ex_foreach_v floyd_warshallProg_env_8 -/
def floyd_warshallProg_env_9 : sem_env v :=
  write (mlit "st_ex_foreach") st_ex_foreach_v floyd_warshallProg_env_8
/- HOL4: init_diag_v =
  Closure (merge_env floyd_warshallProg_env_9 init_env) «v2»
    (App Opapp
       [App Opapp [App Opapp [Var (Short «st_ex_for»); Lit (IntLit 0)]; Var (Short «v2»)];
        Fun «v1»
          (App Opapp
             [App Opapp [App Opapp [Var (Short «set_weight»); Var (Short «v1»)]; Var (Short «v1»)]; Lit (IntLit 0)])]) -/
def init_diag_v : v :=
  Closure (merge_env floyd_warshallProg_env_9 init_env) (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_for")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v2"))], ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "set_weight")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)])])
/- HOL4: floyd_warshallProg_env_10 = write «init_diag» init_diag_v floyd_warshallProg_env_9 -/
def floyd_warshallProg_env_10 : sem_env v :=
  write (mlit "init_diag") init_diag_v floyd_warshallProg_env_9
/- HOL4: relax_v =
  Closure (merge_env floyd_warshallProg_env_10 init_env) «v11»
    (Fun «v10»
       (Fun «v9»
          (Let (SOME «v8») (App Opapp [App Opapp [Var (Short «get_weight»); Var (Short «v11»)]; Var (Short «v10»)])
             (Let (SOME «v7») (App Opapp [App Opapp [Var (Short «get_weight»); Var (Short «v10»)]; Var (Short «v9»)])
                (Let (SOME «v6») (App Opapp [App Opapp [Var (Short «get_weight»); Var (Short «v11»)]; Var (Short «v9»)])
                   (Mat (Var (Short «v8»))
                      [(Pcon (SOME (Short «None»)) (MAP Pvar []),Con NONE []);
                       (Pcon (SOME (Short «Some»)) (MAP Pvar [«v5»]),
                        Mat (Con NONE [Var (Short «v7»); Var (Short «v6»)])
                          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                            Mat (Var (Short «v4»))
                              [(Pcon (SOME (Short «None»)) (MAP Pvar []),Con NONE []);
                               (Pcon (SOME (Short «Some»)) (MAP Pvar [«v2»]),
                                Mat (Var (Short «v3»))
                                  [(Pcon (SOME (Short «None»)) (MAP Pvar []),
                                    App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «set_weight»); Var (Short «v11»)]; Var (Short «v9»)];
                                       App (Arith Add IntT) [Var (Short «v5»); Var (Short «v2»)]]);
                                   (Pcon (SOME (Short «Some»)) (MAP Pvar [«v1»]),
                                    If
                                      (App (Test (Compare Lt) IntT)
                                         [App (Arith Add IntT) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «set_weight»); Var (Short «v11»)]; Var (Short «v9»)];
                                          App (Arith Add IntT) [Var (Short «v5»); Var (Short «v2»)]]) (Con NONE []))])])])])))))) -/
def relax_v : v :=
  Closure (merge_env floyd_warshallProg_env_10 init_env) (mlit "v11") (ast.Fun (mlit "v10") (ast.Fun (mlit "v9") (ast.Let (some (mlit "v8")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "get_weight")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v10"))]) (ast.Let (some (mlit "v7")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "get_weight")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v9"))]) (ast.Let (some (mlit "v6")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "get_weight")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v9"))]) (ast.Mat (ast.Var (Short (mlit "v8"))) [(ast.Pcon (some (Short (mlit "None"))) (MAP ast.Pvar []),ast.Con none []), (ast.Pcon (some (Short (mlit "Some"))) (MAP ast.Pvar [(mlit "v5")]), ast.Mat (ast.Con none [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))]) [(ast.Pcon none [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "None"))) (MAP ast.Pvar []),ast.Con none []), (ast.Pcon (some (Short (mlit "Some"))) (MAP ast.Pvar [(mlit "v2")]), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "None"))) (MAP ast.Pvar []), ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "set_weight")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v9"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]]), (ast.Pcon (some (Short (mlit "Some"))) (MAP ast.Pvar [(mlit "v1")]), ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "set_weight")), ast.Var (Short (mlit "v11"))], ast.Var (Short (mlit "v9"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]]) (ast.Con none []))])])])]))))))
/- HOL4: floyd_warshallProg_env_11 = write «relax» relax_v floyd_warshallProg_env_10 -/
def floyd_warshallProg_env_11 : sem_env v :=
  write (mlit "relax") relax_v floyd_warshallProg_env_10
/- HOL4: floyd_warshall_v =
  Closure (merge_env floyd_warshallProg_env_11 init_env) «v4»
    (App Opapp
       [App Opapp [App Opapp [Var (Short «st_ex_for»); Lit (IntLit 0)]; Var (Short «v4»)];
        Fun «v3»
          (App Opapp
             [App Opapp [App Opapp [Var (Short «st_ex_for»); Lit (IntLit 0)]; Var (Short «v4»)];
              Fun «v2»
                (App Opapp
                   [App Opapp [App Opapp [Var (Short «st_ex_for»); Lit (IntLit 0)]; Var (Short «v4»)];
                    Fun «v1»
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «relax»); Var (Short «v2»)]; Var (Short «v3»)];
                          Var (Short «v1»)])])])]) -/
def floyd_warshall_v : v :=
  Closure (merge_env floyd_warshallProg_env_11 init_env) (mlit "v4") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_for")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v4"))], ast.Fun (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_for")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v4"))], ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_for")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v4"))], ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "relax")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))])])])])
/- HOL4: floyd_warshallProg_env_12 = write «floyd_warshall» floyd_warshall_v floyd_warshallProg_env_11 -/
def floyd_warshallProg_env_12 : sem_env v :=
  write (mlit "floyd_warshall") floyd_warshall_v floyd_warshallProg_env_11
/- HOL4: init_from_ls_v =
  Closure (merge_env floyd_warshallProg_env_12 init_env) «v8»
    (Let (SOME «v7») (App Opderef [Var (Short «dim»)])
       (Let (SOME «v6») (App Opapp [Var (Short «init_diag»); Var (Short «v7»)])
          (App Opapp
             [App Opapp [Var (Short «st_ex_foreach»); Var (Short «v8»)];
              Fun «v5»
                (Mat (Var (Short «v5»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         App Opapp
                           [App Opapp [App Opapp [Var (Short «set_weight»); Var (Short «v4»)]; Var (Short «v2»)];
                            Var (Short «v1»)])])])]))) -/
def init_from_ls_v : v :=
  Closure (merge_env floyd_warshallProg_env_12 init_env) (mlit "v8") (ast.Let (some (mlit "v7")) (ast.App Opderef [ast.Var (Short (mlit "dim"))]) (ast.Let (some (mlit "v6")) (ast.App Opapp [ast.Var (Short (mlit "init_diag")), ast.Var (Short (mlit "v7"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "st_ex_foreach")), ast.Var (Short (mlit "v8"))], ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "set_weight")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])])])))
/- HOL4: floyd_warshallProg_env_13 = write «init_from_ls» init_from_ls_v floyd_warshallProg_env_12 -/
def floyd_warshallProg_env_13 : sem_env v :=
  write (mlit "init_from_ls") init_from_ls_v floyd_warshallProg_env_12
/- HOL4: do_floyd_v =
  Closure (merge_env floyd_warshallProg_env_13 init_env) «v3»
    (Fun «v4»
       (Let (SOME «v2») (App Opapp [Var (Short «mk_graph»); Var (Short «v3»)])
          (Let (SOME «v1») (App Opapp [Var (Short «init_from_ls»); Var (Short «v4»)])
             (App Opapp [Var (Short «floyd_warshall»); Var (Short «v3»)])))) -/
def do_floyd_v : v :=
  Closure (merge_env floyd_warshallProg_env_13 init_env) (mlit "v3") (ast.Fun (mlit "v4") (ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "mk_graph")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "init_from_ls")), ast.Var (Short (mlit "v4"))]) (ast.App Opapp [ast.Var (Short (mlit "floyd_warshall")), ast.Var (Short (mlit "v3"))]))))
/- HOL4: floyd_warshallProg_env_14 = write «do_floyd» do_floyd_v floyd_warshallProg_env_13 -/
def floyd_warshallProg_env_14 : sem_env v :=
  write (mlit "do_floyd") do_floyd_v floyd_warshallProg_env_13
/- HOL4: ∀ffi po.
    floyd_warshallProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def floyd_warshallProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    floyd_warshallProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def floyd_warshallProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    floyd_warshallProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := ref_init_dim_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def floyd_warshallProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_dim_po x.2}
/- HOL4: ∀ffi po.
    floyd_warshallProg_st_2 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_dim_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := ref_init_dim_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def floyd_warshallProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_dim_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_dim_po x.2}
/- HOL4: ∀ffi po.
    floyd_warshallProg_st_3 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_dim_v; Varray rarray_init_adj_mat_v; Refv rarray_init_adj_mat_loc]; ffi := ffi;
      next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := ref_init_dim_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def floyd_warshallProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_dim_v, Varray rarray_init_adj_mat_v, Refv rarray_init_adj_mat_loc], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_dim_po x.2}

private structure TemporaryCode where
  temp_set_weight_code : ast.exp
  temp_relax_code : ast.exp
  temp_reind_code : ast.exp
  temp_ref_init_dim_code : ast.exp
  temp_mk_graph_code : ast.exp
  temp_init_from_ls_code : ast.exp
  temp_init_diag_code : ast.exp
  temp_get_weight_code : ast.exp
  temp_floyd_warshall_code : ast.exp
  temp_do_floyd_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: floyd_warshallProg$@temp____set_weight_code____ : exp -/
def temp_set_weight_code : ast.exp := temporaryCode.temp_set_weight_code
/- HOL4: floyd_warshallProg$@temp____relax_code____ : exp -/
def temp_relax_code : ast.exp := temporaryCode.temp_relax_code
/- HOL4: floyd_warshallProg$@temp____reind_code____ : exp -/
def temp_reind_code : ast.exp := temporaryCode.temp_reind_code
/- HOL4: floyd_warshallProg$@temp____ref_init_dim_code____ : exp -/
def temp_ref_init_dim_code : ast.exp := temporaryCode.temp_ref_init_dim_code
/- HOL4: floyd_warshallProg$@temp____mk_graph_code____ : exp -/
def temp_mk_graph_code : ast.exp := temporaryCode.temp_mk_graph_code
/- HOL4: floyd_warshallProg$@temp____init_from_ls_code____ : exp -/
def temp_init_from_ls_code : ast.exp := temporaryCode.temp_init_from_ls_code
/- HOL4: floyd_warshallProg$@temp____init_diag_code____ : exp -/
def temp_init_diag_code : ast.exp := temporaryCode.temp_init_diag_code
/- HOL4: floyd_warshallProg$@temp____get_weight_code____ : exp -/
def temp_get_weight_code : ast.exp := temporaryCode.temp_get_weight_code
/- HOL4: floyd_warshallProg$@temp____floyd_warshall_code____ : exp -/
def temp_floyd_warshall_code : ast.exp := temporaryCode.temp_floyd_warshall_code
/- HOL4: floyd_warshallProg$@temp____do_floyd_code____ : exp -/
def temp_do_floyd_code : ast.exp := temporaryCode.temp_do_floyd_code
/- HOL4: (∀a0 f v. state_exn_CASE (Fail a0) f v = f a0) ∧ ∀f v. state_exn_CASE Subscript f v = v -/
def state_exn_CASE {ρ : Type} (z : state_exn) (h0 : (string) → ρ) (h1 : ρ) : ρ :=
  match z with
  | .Fail x0 => h0 x0
  | .Subscript  => h1 
/- HOL4: (∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0) ∧ state_exn_size Subscript = 0 -/
/- HOL4: (∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0) ∧ state_exn_size Subscript = 0 -/
def state_exn_size : state_exn → Nat
  | .Fail x0 => 1 + list_size char_size x0
  | .Subscript  => 0
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
private structure state_exnBij where
  abs : ((string)) ⊕ Unit → state_exn
  rep : state_exn → ((string)) ⊕ Unit
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_exnFrom : ((string)) ⊕ Unit → state_exn
  | Sum.inl (x0) => .Fail x0
  | Sum.inr (()) => .Subscript 
private def state_exnTo : state_exn → ((string)) ⊕ Unit
  | .Fail x0 => Sum.inl (x0)
  | .Subscript  => Sum.inr (())
private def state_exnChoice : state_exnBij  :=
  Classical.choice ⟨⟨state_exnFrom, state_exnTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
def state_exn_ABS := (state_exnChoice ).abs
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
def state_exn_REP := (state_exnChoice ).rep
/- HOL4: state_exn_CONS = state_exn_ABS -/
/- HOL4: state_exn_CONS = state_exn_ABS -/
def state_exn_CONS := (state_exnChoice ).abs
/- HOL4: ∀f l n. graph l n with adj_mat updated_by f = graph (f l) n -/
def graph.adj_mat_fupd (g : (List (Option Nat)) → List (Option Nat)) (s : graph) : graph := {s with adj_mat := g s.adj_mat}
/- HOL4: ∀f l n. graph l n with dim updated_by f = graph l (f n) -/
def graph.dim_fupd (g : (Nat) → Nat) (s : graph) : graph := {s with dim := g s.dim}
/- HOL4: ∀a0 a1 f. graph_CASE (graph a0 a1) f = f a0 a1 -/
def graph_CASE {ρ : Type} (z : graph) (h0 : (List (Option Nat)) → (Nat) → ρ) : ρ :=
  match z with
  | .mk x0 x1 => h0 x0 x1
/- HOL4: ∀a0 a1. graph_size (graph a0 a1) = 1 + (list_size (option_size (λx. x)) a0 + a1) -/
/- HOL4: ∀a0 a1. graph_size (graph a0 a1) = 1 + (list_size (option_size (λx. x)) a0 + a1) -/
def graph_size : graph → Nat
  | .mk x0 x1 => 1 + (list_size (option_size (fun x => x)) x0 + x1)
/- HOL4: (∀a. graph_ABS (graph_REP a) = a) ∧ ∀r. (λx. T) r ⇔ graph_REP (graph_ABS r) = r -/
private structure graphBij where
  abs : ((List (Option Nat)) × (Nat)) → graph
  rep : graph → ((List (Option Nat)) × (Nat))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def graphFrom : ((List (Option Nat)) × (Nat)) → graph
  | (x0,x1) => .mk x0 x1
private def graphTo : graph → ((List (Option Nat)) × (Nat))
  | .mk x0 x1 => (x0,x1)
private def graphChoice : graphBij  :=
  Classical.choice ⟨⟨graphFrom, graphTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. graph_ABS (graph_REP a) = a) ∧ ∀r. (λx. T) r ⇔ graph_REP (graph_ABS r) = r -/
def graph_ABS := (graphChoice ).abs
/- HOL4: (∀a. graph_ABS (graph_REP a) = a) ∧ ∀r. (λx. T) r ⇔ graph_REP (graph_ABS r) = r -/
def graph_REP := (graphChoice ).rep
/- HOL4: graph_CONS = graph_ABS -/
/- HOL4: graph_CONS = graph_ABS -/
def graph_CONS := (graphChoice ).abs

/- HOL4: ∃res.
    (mk_graph d s = (M_success ():(unit,state_exn) exc,res)) ∧
    d*d = LENGTH res.adj_mat ∧ res.dim = d -/
end floyd_warshallProg

namespace Aux.M6PartD
open HOL ml_monadBase floyd_warshallProg
variable {α β γ : Type}

theorem updLen (a : α) (n : Nat) (xs : List α) : (LUPDATE a n xs).length = xs.length := by
  induction xs generalizing n with
  | nil => simp [LUPDATE]
  | cons x xs ih => cases n <;> simp [LUPDATE, ih]

theorem updateEq (e : β) (x : α) (n : Nat) (ls : List α) :
    Mupdate e x n ls = if n < ls.length then M_success (LUPDATE x n ls) else M_failure e := by
  induction ls generalizing n with
  | nil => simp [Mupdate]
  | cons y ys ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [Mupdate, ih]
      by_cases h : n < ys.length <;> simp [h,LUPDATE]

theorem loopOk (a : Nat → M graph Unit state_exn) (i j : Nat) (s : graph)
    (ha : ∀ k t, k < j → t.dim = s.dim → t.adj_mat.length = s.adj_mat.length →
      ∃ r, a k t = (M_success (),r) ∧ r.dim = t.dim ∧ r.adj_mat.length = t.adj_mat.length) :
    ∃ r, st_ex_FOR i j a s = (M_success (),r) ∧ r.dim = s.dim ∧ r.adj_mat.length = s.adj_mat.length := by
  induction d : j-i using Nat.strongRecOn generalizing i s with
  | ind d ih =>
    rw [st_ex_FOR]
    split
    · exact ⟨s,rfl,rfl,rfl⟩
    · obtain ⟨t,e,ht,hl⟩ := ha i s (by omega) rfl rfl
      obtain ⟨r,er,hr,lr⟩ := ih (j-(i+1)) (by omega) (i+1) t
        (fun k u h hu lu => ha k u h (hu.trans ht) (lu.trans hl)) rfl
      exact ⟨r,by simpa only [st_ex_bind,e] using er,hr.trans ht,lr.trans hl⟩

end Aux.M6PartD

namespace floyd_warshallProg
open HOL ml_monadBase Aux.M6PartD
variable {α β γ δ φ : Type}
set_option maxHeartbeats 4000000

theorem mk_graph_SUCCESS (d : Nat) (s : graph) :
    ∃ r, mk_graph d s = ((M_success () : exc Unit state_exn), r) ∧
      d * d = r.adj_mat.length ∧ r.dim = d := by
  exact ⟨⟨List.replicate (d*d) none,d⟩,rfl,(List.length_replicate).symm,rfl⟩

/- HOL4: j + i * s.dim < LENGTH s.adj_mat ⇒
   ∃r. set_weight i j k s = (M_success (), r) ∧
       LENGTH r.adj_mat = LENGTH s.adj_mat ∧
       r.dim = s.dim -/
theorem set_weight_SUCCESS (i j k : Nat) (s : graph) :
    j + i * s.dim < s.adj_mat.length →
    ∃ r, set_weight i j k s = (M_success (), r) ∧
      r.adj_mat.length = s.adj_mat.length ∧ r.dim = s.dim := by
  intro h
  rw [Nat.add_comm] at h
  simp [set_weight, reind, st_ex_bind, get_dim, st_ex_return, update_adj_mat,
    Marray_update, updateEq, h, updLen]

/- HOL4: ∀i j d l. i < d ∧ j < d ∧ d * d ≤ l ⇒ (j:num) + i * d < l -/
theorem lemma : ∀ i j d l : Nat, i < d ∧ j < d ∧ d * d ≤ l → j + i * d < l := by
  rintro i j d l ⟨hi,hj,hl⟩
  have h := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at h
  omega

/- HOL4: ∀d s. d ≤ s.dim ∧ s.dim * s.dim ≤ LENGTH s.adj_mat ⇒
   ∃r. init_diag d s = (M_success (), r) ∧
       LENGTH r.adj_mat = LENGTH s.adj_mat ∧
       r.dim = s.dim -/
theorem init_diag_SUCCESS : ∀ d (s : graph),
    d ≤ s.dim ∧ s.dim * s.dim ≤ s.adj_mat.length →
    ∃ r, init_diag d s = (M_success (), r) ∧ r.adj_mat.length = s.adj_mat.length ∧ r.dim = s.dim := by
  rintro d s ⟨hd,hl⟩
  obtain ⟨r,e,hr,lr⟩ := Aux.M6PartD.loopOk (fun i => set_weight i i 0) 0 d s (by
    intro k t hk ht lt
    obtain ⟨r,e,a,b⟩ := set_weight_SUCCESS k k 0 t (lemma _ _ _ _ ⟨by omega,by omega,by rw [ht,lt]; exact hl⟩)
    exact ⟨r,e,b,a⟩)
  exact ⟨r,e,lr,hr⟩

/- HOL4: ∀e n ls v.
  Msub e n ls =
  if n < LENGTH ls then M_success (EL n ls)
                   else M_failure e -/
theorem Msub_eqn [Nonempty α] : ∀ (e : β) n (ls : List α) (_v : γ),
    Msub e n ls = if n < ls.length then M_success (EL n ls) else M_failure e := by
  intro e n ls u
  induction ls generalizing n with
  | nil => simp [Msub]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simp [Msub,ih,EL,TL]

/- HOL4: ∀s. i < s.dim ∧ j < s.dim ∧
  LENGTH s.adj_mat = s.dim * s.dim ⇒
  ∃v.
  adj_mat_sub (i + j *s.dim) s = (M_success v, s) -/
theorem adj_mat_sub_SUCCESS (i j : Nat) : ∀ s : graph,
    i < s.dim ∧ j < s.dim ∧ s.adj_mat.length = s.dim * s.dim →
    ∃ x, adj_mat_sub (i + j * s.dim) s = (M_success x, s) := by
  rintro s ⟨hi,hj,h⟩
  simp [adj_mat_sub,Marray_sub,Msub_eqn (γ := Unit) _ _ _ (),
    lemma j i s.dim s.adj_mat.length ⟨hj,hi,Nat.le_of_eq h.symm⟩]

/- HOL4: ∀e x n ls.
  Mupdate e x n ls =
  if n < LENGTH ls then
    M_success (LUPDATE x n ls)
  else
    M_failure e -/
theorem Mupdate_eqn : ∀ (e : β) (x : α) n ls,
    Mupdate e x n ls = if n < ls.length then M_success (LUPDATE x n ls) else M_failure e := by
  exact Aux.M6PartD.updateEq

/- HOL4: ∀s.
    i < s.dim ∧ j < s.dim ∧
    LENGTH s.adj_mat = s.dim * s.dim ⇒
  ∃res.
  update_adj_mat (j + i *s.dim) v s = (M_success (), res) ∧
  res.dim = s.dim ∧
  LENGTH res.adj_mat = res.dim * res.dim -/
theorem update_adj_mat_SUCCESS (i j : Nat) (v : Option Nat) : ∀ s : graph,
    i < s.dim ∧ j < s.dim ∧ s.adj_mat.length = s.dim * s.dim →
    ∃ r, update_adj_mat (j + i * s.dim) v s = (M_success (), r) ∧
      r.dim = s.dim ∧ r.adj_mat.length = r.dim * r.dim := by
  rintro s ⟨hi,hj,h⟩
  simp [update_adj_mat,Marray_update,Mupdate_eqn,lemma i j s.dim s.adj_mat.length ⟨hi,hj,Nat.le_of_eq h.symm⟩,updLen,h,lemma i j s.dim (s.dim*s.dim) ⟨hi,hj,Nat.le_refl _⟩]

/- HOL4: i < s.dim ∧
  k < s.dim ∧
  j < s.dim ∧
  LENGTH s.adj_mat = s.dim * s.dim ⇒
  ∃res.
  relax i k j s = (M_success (),res) ∧
  res.dim = s.dim ∧
  LENGTH res.adj_mat = res.dim * res.dim -/
theorem relax_SUCCESS (i k j : Nat) (s : graph) :
    i < s.dim ∧ k < s.dim ∧ j < s.dim ∧ s.adj_mat.length = s.dim * s.dim →
    ∃ r, relax i k j s = (M_success (), r) ∧ r.dim = s.dim ∧ r.adj_mat.length = r.dim * r.dim := by
  rintro ⟨hi,hk,hj,h⟩
  have read (a b : Nat) (ha : a < s.dim) (hb : b < s.dim) :
      ∃ x, get_weight a b s = (M_success x,s) := by
    simpa only [get_weight,reind,st_ex_bind,get_dim,st_ex_return,Nat.add_comm] using
      adj_mat_sub_SUCCESS b a s ⟨hb,ha,h⟩
  obtain ⟨a,ea⟩ := read i k hi hk
  obtain ⟨b,eb⟩ := read k j hk hj
  obtain ⟨c,ec⟩ := read i j hi hj
  have write (w : Nat) : ∃ r, set_weight i j w s = (M_success (),r) ∧
      r.dim = s.dim ∧ r.adj_mat.length = r.dim * r.dim := by
    obtain ⟨r,e,hl,hr⟩ := set_weight_SUCCESS i j w s (lemma _ _ _ _ ⟨hi,hj,Nat.le_of_eq h.symm⟩)
    exact ⟨r,e,hr,by rw [hl,hr,h]⟩
  simp only [relax,st_ex_bind,ea,eb,ec]
  split <;> try split
  all_goals first | exact ⟨s,rfl,rfl,h⟩ | apply write

/- HOL4: ∀j s.
  i < s.dim ∧
  k < s.dim ∧
  LENGTH s.adj_mat = s.dim * s.dim
  ⇒
  ∃res.
  st_ex_FOR j s.dim (\j. relax i k j) s = (M_success (),res) ∧
  res.dim = s.dim ∧
  LENGTH res.adj_mat = res.dim * s.dim -/
theorem floyd_warshall_SUCCESS_j (i k : Nat) : ∀ j (s : graph),
    i < s.dim ∧ k < s.dim ∧ s.adj_mat.length = s.dim * s.dim →
    ∃ r, st_ex_FOR j s.dim (fun j => relax i k j) s = (M_success (), r) ∧
      r.dim = s.dim ∧ r.adj_mat.length = r.dim * s.dim := by
  intro j s h
  suffices ∃ r, st_ex_FOR j s.dim (fun x => relax i k x) s = (M_success (),r) ∧ r.dim = s.dim ∧ r.adj_mat.length = s.adj_mat.length by
    obtain ⟨r,e,hr,hl⟩ := this
    exact ⟨r,e,hr,by rw [hl,hr]; exact h.2.2⟩
  apply loopOk
  intro x t hx ht lt
  have eq : t.adj_mat.length = t.dim * t.dim := by rw [lt,ht]; exact h.2.2
  obtain ⟨r,e,hr,lr⟩ := relax_SUCCESS i k x t ⟨by omega,by omega,by omega,eq⟩
  refine ⟨r,?_,hr,by rw [lr,hr,eq]⟩
  exact e

/- HOL4: ∀i s.
  k < s.dim ∧
  LENGTH s.adj_mat = s.dim * s.dim
  ⇒
  ∃res.
  st_ex_FOR i s.dim (\i. st_ex_FOR 0 s.dim (\j. relax i k j)) s =
    (M_success (),res) ∧
  res.dim = s.dim ∧
  LENGTH res.adj_mat = res.dim * s.dim -/
theorem floyd_warshall_SUCCESS_i (k : Nat) : ∀ i (s : graph),
    k < s.dim ∧ s.adj_mat.length = s.dim * s.dim →
    ∃ r, st_ex_FOR i s.dim (fun i => st_ex_FOR 0 s.dim (fun j => relax i k j)) s = (M_success (), r) ∧
      r.dim = s.dim ∧ r.adj_mat.length = r.dim * s.dim := by
  intro i s h
  suffices ∃ r, st_ex_FOR i s.dim (fun i => st_ex_FOR 0 s.dim (fun j => relax i k j)) s = (M_success (),r) ∧ r.dim = s.dim ∧ r.adj_mat.length = s.adj_mat.length by
    obtain ⟨r,e,hr,hl⟩ := this
    exact ⟨r,e,hr,by rw [hl,hr]; exact h.2⟩
  apply loopOk
  intro x t hx ht lt
  have eq : t.adj_mat.length = t.dim * t.dim := by rw [lt,ht]; exact h.2
  obtain ⟨r,e,hr,lr⟩ := floyd_warshall_SUCCESS_j x k 0 t ⟨by omega,by omega,eq⟩
  refine ⟨r,?_,hr,by rw [lr,hr,eq]⟩
  rwa [ht] at e

/- HOL4: ∀k s.
  LENGTH s.adj_mat = s.dim * s.dim ⇒
  ∃res.
  st_ex_FOR k s.dim
  (λk. st_ex_FOR 0 s.dim (λi. st_ex_FOR 0 s.dim (λj. relax i k j))) s =
  (M_success (),res) ∧
  res.dim = s.dim ∧
  LENGTH res.adj_mat = res.dim * res.dim -/
theorem floyd_warshall_SUCCESS_k : ∀ k (s : graph), s.adj_mat.length = s.dim * s.dim →
    ∃ r, st_ex_FOR k s.dim (fun k =>
      st_ex_FOR 0 s.dim (fun i => st_ex_FOR 0 s.dim (fun j => relax i k j))) s = (M_success (), r) ∧
      r.dim = s.dim ∧ r.adj_mat.length = r.dim * r.dim := by
  intro k s h
  suffices ∃ r, st_ex_FOR k s.dim (fun k => st_ex_FOR 0 s.dim (fun i => st_ex_FOR 0 s.dim (fun j => relax i k j))) s = (M_success (),r) ∧ r.dim = s.dim ∧ r.adj_mat.length = s.adj_mat.length by
    obtain ⟨r,e,hr,hl⟩ := this
    exact ⟨r,e,hr,by rw [hl,hr]; exact h⟩
  apply loopOk
  intro x t hx ht lt
  have eq : t.adj_mat.length = t.dim * t.dim := by rw [lt,ht]; exact h
  obtain ⟨r,e,hr,lr⟩ := floyd_warshall_SUCCESS_i x 0 t ⟨by omega,eq⟩
  refine ⟨r,?_,hr,by rw [lr,hr,eq]⟩
  rwa [ht] at e

/- HOL4: EVERY (λ (i,j,w). i < d ∧ j < d) ls ⇒
    ∃res.
    do_floyd d ls init_g = (M_success (),res) -/
theorem do_floyd_SUCCESS (d : Nat) (ls : List (Nat × Nat × Nat)) :
    EVERY (fun (i, j, _) => i < d ∧ j < d) ls →
    ∃ r, do_floyd d ls init_g = (M_success (), r) := by
  intro h
  have each (xs : List (Nat × Nat × Nat)) (t : graph) (ht : t.dim = d)
      (hl : t.adj_mat.length = d*d) (hx : EVERY (fun (i,j,_) => i < d ∧ j < d) xs) :
      ∃ r, st_ex_FOREACH xs (fun (i,j,w) => set_weight i j w) t = (M_success (),r) ∧
        r.dim = d ∧ r.adj_mat.length = d*d := by
    induction xs generalizing t with
    | nil => exact ⟨t,rfl,ht,hl⟩
    | cons p xs ih =>
      rcases p with ⟨i,j,w⟩
      obtain ⟨u,e,lu,hu⟩ := set_weight_SUCCESS i j w t (by rw [ht,hl]; exact lemma _ _ _ _ ⟨hx.1.1,hx.1.2,Nat.le_refl _⟩)
      simpa only [st_ex_FOREACH,st_ex_ignore_bind,st_ex_bind,e] using ih u (hu.trans ht) (lu.trans hl) hx.2
  obtain ⟨s,es,ls',ds⟩ := mk_graph_SUCCESS d init_g
  obtain ⟨t,et,lt,dt⟩ := init_diag_SUCCESS d s ⟨Nat.le_of_eq ds.symm,by rw [ds,ls']; omega⟩
  obtain ⟨u,eu,du,lu⟩ := each ls t (dt.trans ds) (lt.trans ls'.symm) h
  obtain ⟨r,er,_,_⟩ := floyd_warshall_SUCCESS_k 0 u (by rw [lu,du])
  rw [du] at er
  refine ⟨r,?_⟩
  simp only [do_floyd,st_ex_ignore_bind,init_from_ls,st_ex_bind,es,get_dim,ds,et,eu]
  exact er

end floyd_warshallProg
