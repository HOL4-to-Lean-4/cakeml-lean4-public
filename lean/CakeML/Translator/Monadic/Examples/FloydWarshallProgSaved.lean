import CakeML.Translator.Monadic.Examples.FloydWarshallProg
import CakeML.Aux.MCUPartD.FloydCerts

namespace floyd_warshallProg
open HOL mlstring ast «namespace» semanticPrimitives ml_prog
open ml_translator hiding Eq And write_list
open cfHeapsBase ml_monadBase ml_monad_translator

/- HOL4: ArrowP F (GRAPH,p) (PURE (LIST_TYPE c))
  (ArrowM F (GRAPH,p) (ArrowM F (GRAPH,p) (PURE c) (MONAD d STATE_EXN_TYPE)) (MONAD UNIT_TYPE STATE_EXN_TYPE))
  st_ex_FOREACH st_ex_foreach_v -/
theorem st_ex_foreach_v_thm {γ δ : Type} [Nonempty γ] [Nonempty δ]
    (c : γ → v → Prop) (d : δ → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE (LIST_TYPE c))
      (ArrowM False (GRAPH,p) (ArrowM False (GRAPH,p) (PURE c) (MONAD d STATE_EXN_TYPE)) (MONAD UNIT_TYPE STATE_EXN_TYPE))
      st_ex_FOREACH st_ex_foreach_v := Aux.MCUPartD.flo_foreach c d p

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM)
  (ArrowM F (GRAPH,p) (PURE NUM)
     (ArrowM F (GRAPH,p) (ArrowM F (GRAPH,p) (PURE NUM) (MONAD c STATE_EXN_TYPE)) (MONAD UNIT_TYPE STATE_EXN_TYPE)))
  st_ex_FOR st_ex_for_v -/
theorem st_ex_for_v_thm {γ : Type} [Nonempty γ]
    (c : γ → v → Prop) {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM)
      (ArrowM False (GRAPH,p) (PURE NUM)
         (ArrowM False (GRAPH,p) (ArrowM False (GRAPH,p) (PURE NUM) (MONAD c STATE_EXN_TYPE)) (MONAD UNIT_TYPE STATE_EXN_TYPE)))
      st_ex_FOR st_ex_for_v := Aux.MCUPartD.flo_for c p

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM)
  (ArrowM F (GRAPH,p) (PURE NUM) (ArrowM F (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))) set_weight
  set_weight_v -/
theorem set_weight_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM)
      (ArrowM False (GRAPH,p) (PURE NUM) (ArrowM False (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))) set_weight
      set_weight_v := Aux.MCUPartD.flo_set_weight p

/- HOL4: ∀x exp env.
  nsLookup env.v (Short «dim») = SOME dim ⇒
  CONTAINER T ⇒
  Eval env exp (NUM x) ⇒
  EvalM ro env st (App Opassign [Var (Short «dim»); exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_dim x)) (GRAPH,p) -/
theorem set_dim_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ)
    (ro : Prop) (st : graph) :
    ∀ (x : Nat) (exp : ast.exp) (env : sem_env v),
      nsLookup env.v (Short (mlit "dim")) = some dim →
      CONTAINER True →
      Eval env exp (NUM x) →
      EvalM ro env st (App Opassign [Var (Short (mlit "dim")), exp]) (MONAD UNIT_TYPE STATE_EXN_TYPE (set_dim x)) (GRAPH,p) :=
  fun _ _ _ h _ hx => Aux.MCUPartD.flo_set_dim p h hx

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM)
  (ArrowM F (GRAPH,p) (PURE NUM) (ArrowM F (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))) relax relax_v -/
theorem relax_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM)
      (ArrowM False (GRAPH,p) (PURE NUM) (ArrowM False (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE))) relax relax_v :=
  Aux.MCUPartD.flo_relax p

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM) (ArrowM F (GRAPH,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE)) reind reind_v -/
theorem reind_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM) (ArrowM False (GRAPH,p) (PURE NUM) (MONAD NUM STATE_EXN_TYPE)) reind reind_v :=
  Aux.MCUPartD.flo_reind p

/- HOL4: NUM ref_init_dim ref_init_dim_v -/
theorem ref_init_dim_v_thm :
    NUM ref_init_dim ref_init_dim_v := (rfl : ref_init_dim_v = NUM_v ref_init_dim)

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) mk_graph mk_graph_v -/
theorem mk_graph_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) mk_graph mk_graph_v :=
  Aux.MCUPartD.flo_mk_graph p

/- HOL4: ArrowP F (GRAPH,p) (PURE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) (MONAD UNIT_TYPE STATE_EXN_TYPE) init_from_ls
  init_from_ls_v -/
theorem init_from_ls_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) (MONAD UNIT_TYPE STATE_EXN_TYPE) init_from_ls
      init_from_ls_v := Aux.MCUPartD.flo_init_from_ls p

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) init_diag init_diag_v -/
theorem init_diag_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) init_diag init_diag_v :=
  Aux.MCUPartD.flo_init_diag p

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM) (ArrowM F (GRAPH,p) (PURE NUM) (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE)) get_weight
  get_weight_v -/
theorem get_weight_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM) (ArrowM False (GRAPH,p) (PURE NUM) (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE)) get_weight
      get_weight_v := Aux.MCUPartD.flo_get_weight p

/- HOL4: nsLookup env.v (Short «dim») = SOME dim ⇒
EvalM ro env st (App Opderef [Var (Short «dim»)]) (MONAD NUM STATE_EXN_TYPE get_dim) (GRAPH,p) -/
theorem get_dim_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ)
    (ro : Prop) (st : graph) (env : sem_env v) :
    nsLookup env.v (Short (mlit "dim")) = some dim →
    EvalM ro env st (App Opderef [Var (Short (mlit "dim"))]) (MONAD NUM STATE_EXN_TYPE get_dim) (GRAPH,p) :=
  fun h => Aux.MCUPartD.flo_get_dim p h

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) floyd_warshall floyd_warshall_v -/
theorem floyd_warshall_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM) (MONAD UNIT_TYPE STATE_EXN_TYPE) floyd_warshall floyd_warshall_v :=
  Aux.MCUPartD.flo_floyd_warshall p

/- HOL4: ∀a H.
  lookup_cons $var$(%%floyd_warshallProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%floyd_warshallProg%%state_exn%%Subscript%%)) []))
    (MONAD a STATE_EXN_TYPE raise_Subscript) H -/
theorem EvalM_raise_Subscript {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : graph) (cons_name : «namespace».id modN conN) :
    ∀ (a : α → v → Prop) (H : (graph → hprop) × ffi_proj δ),
      lookup_cons cons_name env = some (0,ExnStamp 3) →
      EvalM ro env st (Raise (Con (some cons_name) []))
        (MONAD a STATE_EXN_TYPE raise_Subscript) H :=
  fun _ _ hc => Aux.MCUPartD.flo_raise_Subscript hc

/- HOL4: ∀e1 _expr1 a H.
  lookup_cons $var$(%%floyd_warshallProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  Eval env _expr1 (LIST_TYPE CHAR e1) ⇒
  EvalM ro env st (Raise (Con (SOME $var$(%%floyd_warshallProg%%state_exn%%Fail%%)) [_expr1]))
    (MONAD a STATE_EXN_TYPE (raise_Fail e1)) H -/
theorem EvalM_raise_Fail {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : graph) (cons_name : «namespace».id modN conN) :
    ∀ e1 _expr1 (a : α → v → Prop) (H : (graph → hprop) × ffi_proj δ),
      lookup_cons cons_name env = some (1,ExnStamp 4) →
      Eval env _expr1 (LIST_TYPE CHAR e1) →
      EvalM ro env st (Raise (Con (some cons_name) [_expr1]))
        (MONAD a STATE_EXN_TYPE (raise_Fail e1)) H :=
  fun _ _ _ _ hc h => Aux.MCUPartD.flo_raise_Fail hc h

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  bind_names = [] ⇒
  lookup_cons $var$(%%floyd_warshallProg%%state_exn%%Subscript%%) env = SOME (0,ExnStamp 3) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st'. a2 st' ⇒ EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 state)) H) ⇒
  (∀st'. a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) ⇒ a2 st')) ⇒
  EvalM ro env st (Handle exp1 [(Pcon (SOME $var$(%%floyd_warshallProg%%state_exn%%Subscript%%)) [],exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H -/
theorem EvalM_handle_Subscript {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : graph) (cons_name : «namespace».id modN conN)
    (exp1 exp2 : exp) (a1 : Prop) (a2 : graph → Prop)
    (x1 : M graph α state_exn) (x2 : M graph α state_exn) :
    ∀ (bind_names : List mlstring) (a : α → v → Prop) (H : (graph → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      bind_names = [] →
      lookup_cons cons_name env = some (0,ExnStamp 3) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st', a2 st' → EvalM ro (write_list [] [] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 state)) H) →
      (∀ st', a1 ∧ (CONTAINER (x1 st = (M_failure Subscript,st')) → a2 st')) →
      EvalM ro env st (Handle exp1 [(Pcon (some cons_name) [],exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Subscript x1 x2)) H :=
  fun _ _ _ _ _ hc h1 h2 h3 => Aux.MCUPartD.flo_handle_Subscript hc h1 h2 h3

/- HOL4: ∀bind_names a H.
  ALL_DISTINCT bind_names ⇒
  LENGTH bind_names = 1 ⇒
  lookup_cons $var$(%%floyd_warshallProg%%state_exn%%Fail%%) env = SOME (1,ExnStamp 4) ⇒
  (a1 ⇒ EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) ⇒
  (∀st' e1 v1.
     LIST_TYPE CHAR e1 v1 ⇒
     a2 st' e1 ⇒
     EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (λstate. x2 e1 state)) H) ⇒
  (∀st' e1. a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) ⇒ a2 st' e1)) ⇒
  EvalM ro env st
    (Handle exp1 [(Pcon (SOME $var$(%%floyd_warshallProg%%state_exn%%Fail%%)) (MAP (λx. Pvar x) bind_names),exp2)])
    (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H -/
theorem EvalM_handle_Fail {α δ : Type} [Nonempty α] [Nonempty δ]
    (ro : Prop) (env : sem_env v) (st : graph) (cons_name : «namespace».id modN conN)
    (exp1 exp2 : exp) (a1 : Prop) (a2 : graph → HOL.string → Prop)
    (x1 : M graph α state_exn) (x2 : HOL.string → M graph α state_exn) :
    ∀ bind_names (a : α → v → Prop) (H : (graph → hprop) × ffi_proj δ),
      ALL_DISTINCT bind_names →
      LENGTH bind_names = 1 →
      lookup_cons cons_name env = some (1,ExnStamp 4) →
      (a1 → EvalM ro env st exp1 (MONAD a STATE_EXN_TYPE x1) H) →
      (∀ st' e1 v1,
         LIST_TYPE CHAR e1 v1 →
         a2 st' e1 →
         EvalM ro (write_list bind_names [v1] env) st' exp2 (MONAD a STATE_EXN_TYPE (fun state => x2 e1 state)) H) →
      (∀ st' e1, a1 ∧ (CONTAINER (x1 st = (M_failure (Fail e1),st')) → a2 st' e1)) →
      EvalM ro env st
        (Handle exp1 [(Pcon (some cons_name) (MAP (fun x => Pvar x) bind_names),exp2)])
        (MONAD a STATE_EXN_TYPE (handle_Fail x1 x2)) H :=
  fun _ _ _ hd hl hc h1 h2 h3 => Aux.MCUPartD.flo_handle_Fail hd hl hc h1 h2 h3

/- HOL4: ArrowP F (GRAPH,p) (PURE NUM)
  (ArrowM F (GRAPH,p) (PURE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) (MONAD UNIT_TYPE STATE_EXN_TYPE)) do_floyd
  do_floyd_v -/
theorem do_floyd_v_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ) :
    ArrowP False (GRAPH,p) (PURE NUM)
      (ArrowM False (GRAPH,p) (PURE (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM NUM)))) (MONAD UNIT_TYPE STATE_EXN_TYPE)) do_floyd
      do_floyd_v := Aux.MCUPartD.flo_do_floyd p

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3), nsLookup env.v (Short «adj_mat») = SOME rarray_init_adj_mat_ref, Eval env nexp (NUM n), Eval env xexp (OPTION_TYPE NUM x)] ⊢ EvalM ro env st (App Aupdate [App Opderef [Var (Short «adj_mat»)]; nexp; xexp])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (update_adj_mat n x)) (GRAPH,p) -/
theorem adj_mat_update_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ)
    (ro : Prop) (st : graph) (env : sem_env v) (n : Nat) (nexp : exp) (x : Option Nat) (xexp : exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0,ExnStamp 3) →
    nsLookup env.v (Short (mlit "adj_mat")) = some rarray_init_adj_mat_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (OPTION_TYPE NUM x) →
    EvalM ro env st (App Aupdate [App Opderef [Var (Short (mlit "adj_mat"))], nexp, xexp])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (update_adj_mat n x)) (GRAPH,p) :=
  fun hc h hn hx => Aux.MCUPartD.flo_update p hc h hn hx

/- HOL4: [lookup_cons (Short «Subscript») env = SOME (0,ExnStamp 3), nsLookup env.v (Short «adj_mat») = SOME rarray_init_adj_mat_ref] ⊢ Eval env nexp (NUM n) ⇒
EvalM ro env st (App Asub [App Opderef [Var (Short «adj_mat»)]; nexp])
  (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE (adj_mat_sub n)) (GRAPH,p) -/
theorem adj_mat_sub_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ)
    (ro : Prop) (st : graph) (env : sem_env v) (n : Nat) (nexp : exp) :
    lookup_cons (Short (mlit "Subscript")) env = some (0,ExnStamp 3) →
    nsLookup env.v (Short (mlit "adj_mat")) = some rarray_init_adj_mat_ref →
    Eval env nexp (NUM n) →
    EvalM ro env st (App Asub [App Opderef [Var (Short (mlit "adj_mat"))], nexp])
      (MONAD (OPTION_TYPE NUM) STATE_EXN_TYPE (adj_mat_sub n)) (GRAPH,p) :=
  fun hc h hn => Aux.MCUPartD.flo_sub p hc h hn

/- HOL4: ∀x env.
  nsLookup env.v (Short «adj_mat») = SOME rarray_init_adj_mat_ref ⇒
  EvalM ro env st (App Alength [App Opderef [Var (Short «adj_mat»)]]) (MONAD NUM STATE_EXN_TYPE adj_mat_length)
    (GRAPH,p) -/
theorem adj_mat_length_thm {δ : Type} [Nonempty δ] {φ : Type} [Nonempty φ] (p : ffi_proj φ)
    (ro : Prop) (st : graph) :
    ∀ (x : δ) (env : sem_env v),
      nsLookup env.v (Short (mlit "adj_mat")) = some rarray_init_adj_mat_ref →
      EvalM ro env st (App Alength [App Opderef [Var (Short (mlit "adj_mat"))]]) (MONAD NUM STATE_EXN_TYPE adj_mat_length)
        (GRAPH,p) :=
  fun _ _ h => Aux.MCUPartD.flo_length p h

/- HOL4: [nsLookup env.v (Short «adj_mat») = SOME rarray_init_adj_mat_ref] ⊢ Eval env nexp (NUM n) ⇒
Eval env xexp (OPTION_TYPE NUM x) ⇒
EvalM ro env st (App Opassign [Var (Short «adj_mat»); App Aalloc [nexp; xexp]])
  (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_adj_mat n x)) (GRAPH,p) -/
theorem adj_mat_alloc_thm {φ : Type} [Nonempty φ] (p : ffi_proj φ)
    (ro : Prop) (st : graph) (env : sem_env v) (n : Nat) (nexp : exp) (x : Option Nat) (xexp : exp) :
    nsLookup env.v (Short (mlit "adj_mat")) = some rarray_init_adj_mat_ref →
    Eval env nexp (NUM n) →
    Eval env xexp (OPTION_TYPE NUM x) →
    EvalM ro env st (App Opassign [Var (Short (mlit "adj_mat")), App Aalloc [nexp, xexp]])
      (MONAD UNIT_TYPE STATE_EXN_TYPE (alloc_adj_mat n x)) (GRAPH,p) :=
  fun h hn hx => Aux.MCUPartD.flo_alloc p h hn hx

end floyd_warshallProg
