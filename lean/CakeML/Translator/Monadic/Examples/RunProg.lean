import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace runProg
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
  state_references = <| the_num : num |>
End -/
structure state_references where
  the_num : Nat
  deriving Nonempty
/- HOL4: ∀n. STATE_REFERENCES_v (state_references n) = Conv (SOME (TypeStamp «Recordtypestate_references» 3 0)) [NUM_v n] -/
def STATE_REFERENCES_v (s : state_references) := Conv (some (TypeStamp (mlit "Recordtypestate_references") 3 0)) [NUM_v s.the_num]
/- HOL4: ∀x_1_x1_1_ v.
    STATE_REFERENCES_TYPE (state_references x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Recordtypestate_references» 3 0)) [v1_1] ∧ NUM x_1_x1_1_ v1_1 -/
def STATE_REFERENCES_TYPE (s : state_references) (w : v) := ∃ u0, w = Conv (some (TypeStamp (mlit "Recordtypestate_references") 3 0)) [u0] ∧ NUM s.the_num u0
/- HOL4: (∀t_'a_v t_'b_v a. EXC_v t_'a_v t_'b_v (M_success a) = Conv (SOME (TypeStamp «M_success» 4 0)) [t_'a_v a]) ∧
  ∀t_'a_v t_'b_v b. EXC_v t_'a_v t_'b_v (M_failure b) = Conv (SOME (TypeStamp «M_failure» 4 1)) [t_'b_v b] -/
def EXC_v (a : α → v) (b : β → v) : exc α β → v
  | .M_success x => Conv (some (TypeStamp (mlit "M_success") 4 0)) [a x]
  | .M_failure x => Conv (some (TypeStamp (mlit "M_failure") 4 1)) [b x]
/- HOL4: (∀a b x_1_x1_1_ v.
     EXC_TYPE a b (M_success x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «M_success» 4 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a b x_2_x2_1_ v.
    EXC_TYPE a b (M_failure x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «M_failure» 4 1)) [v1_1] ∧ b x_2_x2_1_ v1_1 -/
def EXC_TYPE (a : α → v → Prop) (b : β → v → Prop) := ml_monad_translator.EXC_TYPE_aux 4 a b
/- HOL4: get_the_num = (λstate. (M_success state.the_num,state)) -/
def get_the_num : M state_references (Nat) γ := fun s => (M_success s.the_num,s)
/- HOL4: ∀x. set_the_num x = (λstate. (M_success (),state with the_num := x)) -/
def set_the_num (x : Nat) : M state_references Unit γ := fun s => (M_success (),{s with the_num := x})
/- HOL4: ref_init_the_num = 0 -/
def ref_init_the_num : Nat := 0
/- HOL4: ∀init_the_num. STATE_REFERENCES init_the_num = (λstate. REF_REL NUM init_the_num state.the_num) -/
def STATE_REFERENCES (init_the_num : v) (s : state_references) : hprop := REF_REL NUM init_the_num s.the_num
/- HOL4: ∀x. test1 x = st_ex_bind get_the_num (λy. st_ex_return (x + y)) -/
def test1 (x : Nat) : M state_references Nat α := st_ex_bind get_the_num fun y => st_ex_return (x+y)
/- HOL4: ∀x y. test2 x y = st_ex_return (x + y) -/
def test2 (x y : Nat) : M α Nat β := st_ex_return (x+y)
/- HOL4: ∀n m z. test3 n m z = st_ex_ignore_bind (test2 n z) (st_ex_bind (test1 m) (λx. st_ex_return x)) -/
def test3 (n m z : Nat) : M state_references Nat α := st_ex_ignore_bind (test2 n z) (st_ex_bind (test1 m) st_ex_return)
/- HOL4: ∀n m z refs. run_test3 n m z refs = run (test3 n m z) refs -/
def run_test3 (n m z : Nat) (s : state_references) : exc Nat α := run (test3 n m z) s
/- HOL4: test3' (n, m, z, refs) = run_test3 n m z refs :(num, unit) exc -/
def test3' (p : Nat × Nat × Nat × state_references) : exc Nat Unit := run_test3 p.1 p.2.1 p.2.2.1 p.2.2.2
/- HOL4: (∀x l. test4 (x::l) = st_ex_bind (test4 l) (λy. st_ex_return (x + y))) ∧ test4 [] = st_ex_return 0 -/
def test4 : List Nat → M α Nat β
  | [] => st_ex_return 0
  | x::xs => st_ex_bind (test4 xs) fun y => st_ex_return (x+y)
/- HOL4: ∀l state. run_test4 l state = run (test4 l) state -/
def run_test4 (l : List Nat) (s : α) : exc Nat β := run (test4 l) s
/- HOL4: Datatype: data = C1 num | C2 (data list) -/
inductive data where
  | C1 : Nat → data
  | C2 : List data → data
  deriving Nonempty
export data (C1 C2)
mutual
/- HOL4: (∀n. DATA_v (C1 n) = Conv (SOME (TypeStamp «C1» 5 0)) [NUM_v n]) ∧
  (∀l. DATA_v (C2 l) = Conv (SOME (TypeStamp «C2» 5 1)) [DATA_v_aux_1 l]) ∧
  DATA_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. DATA_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [DATA_v h; DATA_v_aux_1 t] -/
def DATA_v : data → v
  | .C1 x => Conv (some (TypeStamp (mlit "C1") 5 0)) [NUM_v x]
  | .C2 xs => Conv (some (TypeStamp (mlit "C2") 5 1)) [DATA_v_aux_1 xs]
/- HOL4: (∀n. DATA_v (C1 n) = Conv (SOME (TypeStamp «C1» 5 0)) [NUM_v n]) ∧
  (∀l. DATA_v (C2 l) = Conv (SOME (TypeStamp «C2» 5 1)) [DATA_v_aux_1 l]) ∧
  DATA_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. DATA_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [DATA_v h; DATA_v_aux_1 t] -/
def DATA_v_aux_1 : List data → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x::xs => Conv (some (TypeStamp (mlit "::") 1 1)) [DATA_v x,DATA_v_aux_1 xs]
end
/- HOL4: (∀x_1_x1_1_ v. DATA_TYPE (C1 x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «C1» 5 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    DATA_TYPE (C2 x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «C2» 5 1)) [v1_1] ∧ LIST_TYPE DATA_TYPE x_2_x2_1_ v1_1 -/
def DATA_TYPE (x : data) (w : v) := w = DATA_v x
mutual
/- HOL4: (∀x. data_length1 (C1 x) = st_ex_return x) ∧ (∀x. data_length1 (C2 x) = data_length2 x) ∧
  data_length2 [] = st_ex_return 0 ∧
  ∀xl x.
    data_length2 (x::xl) = st_ex_bind (data_length1 x) (λy1. st_ex_bind (data_length2 xl) (λy2. st_ex_return (y1 + y2))) -/
def data_length1 : data → M α Nat β
  | .C1 x => st_ex_return x
  | .C2 xs => data_length2 xs
/- HOL4: (∀x. data_length1 (C1 x) = st_ex_return x) ∧ (∀x. data_length1 (C2 x) = data_length2 x) ∧
  data_length2 [] = st_ex_return 0 ∧
  ∀xl x.
    data_length2 (x::xl) = st_ex_bind (data_length1 x) (λy1. st_ex_bind (data_length2 xl) (λy2. st_ex_return (y1 + y2))) -/
def data_length2 : List data → M α Nat β
  | [] => st_ex_return 0
  | x::xs => st_ex_bind (data_length1 x) fun u => st_ex_bind (data_length2 xs) fun v => st_ex_return (u+v)
end
/- HOL4: ∀d state. run_data_length d state = run (data_length1 d) state -/
def run_data_length (x : data) (s : α) : exc Nat β := run (data_length1 x) s
/- HOL4: (∀x l. test6 (x::l) = st_ex_bind (test6 l) (λy. st_ex_bind (test1 x) (λz. st_ex_return (x + y + z)))) ∧
  test6 [] = st_ex_return 0 -/
def test6 : List Nat → M state_references Nat α
  | [] => st_ex_return 0
  | x::xs => st_ex_bind (test6 xs) fun y => st_ex_bind (test1 x) fun z => st_ex_return (x+y+z)
/- HOL4: ∀l state. run_test6 l state = run (test6 l) state -/
def run_test6 (l : List Nat) (s : state_references) : exc Nat α := run (test6 l) s
/- HOL4: ∀x l. test7 x l = st_ex_bind (test1 x) (λy. st_ex_return (y + LENGTH l)) -/
def test7 (x : Nat) (l : List α) : M state_references Nat β := st_ex_bind (test1 x) fun y => st_ex_return (y+l.length)
/- HOL4: ∀x l state. run_test7 x l state = run (test7 x l) state -/
def run_test7 (x : Nat) (l : List α) (s : state_references) : exc Nat β := run (test7 x l) s
/- HOL4: runProg_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def runProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: runProg_env_0 = write_cons «Recordtypestate_references» (1,TypeStamp «Recordtypestate_references» 3 0) runProg_env -/
def runProg_env_0 : sem_env v :=
  write_cons (mlit "Recordtypestate_references") (1,TypeStamp (mlit "Recordtypestate_references") 3 0) runProg_env
/- HOL4: recordtypestate_referencesseldefthe_num_v =
  Closure (merge_env runProg_env_0 init_env) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Recordtypestate_references»)) [Pvar «v1»],Var (Short «v1»))]) -/
def recordtypestate_referencesseldefthe_num_v : v :=
  Closure (merge_env runProg_env_0 init_env) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_references"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: runProg_env_1 =
  write «recordtypestate_referencesseldefthe_num» recordtypestate_referencesseldefthe_num_v runProg_env_0 -/
def runProg_env_1 : sem_env v :=
  write (mlit "recordtypestate_referencesseldefthe_num") recordtypestate_referencesseldefthe_num_v runProg_env_0
/- HOL4: recordtypestate_referencesseldefthe_num_fupd_v =
  Closure (merge_env runProg_env_1 init_env) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Recordtypestate_references»)) [Pvar «v1»],
            Con (SOME (Short «Recordtypestate_references»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def recordtypestate_referencesseldefthe_num_fupd_v : v :=
  Closure (merge_env runProg_env_1 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_references"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_references"))) [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]))
/- HOL4: runProg_env_2 =
  write «recordtypestate_referencesseldefthe_num_fupd» recordtypestate_referencesseldefthe_num_fupd_v runProg_env_1 -/
def runProg_env_2 : sem_env v :=
  write (mlit "recordtypestate_referencesseldefthe_num_fupd") recordtypestate_referencesseldefthe_num_fupd_v runProg_env_1
/- HOL4: runProg_env_3 =
  write_cons «M_failure» (1,TypeStamp «M_failure» 4 1)
    (write_cons «M_success» (1,TypeStamp «M_success» 4 0) runProg_env_2) -/
def runProg_env_3 : sem_env v :=
  write_cons (mlit "M_failure") (1,TypeStamp (mlit "M_failure") 4 1) (write_cons (mlit "M_success") (1,TypeStamp (mlit "M_success") 4 0) runProg_env_2)
/- HOL4: fst_v =
  Closure (merge_env runProg_env_3 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def fst_v : v :=
  Closure (merge_env runProg_env_3 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: runProg_env_4 = write «fst» fst_v runProg_env_3 -/
def runProg_env_4 : sem_env v :=
  write (mlit "fst") fst_v runProg_env_3
/- HOL4: snd_v =
  Closure (merge_env runProg_env_4 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def snd_v : v :=
  Closure (merge_env runProg_env_4 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: runProg_env_5 = write «snd» snd_v runProg_env_4 -/
def runProg_env_5 : sem_env v :=
  write (mlit "snd") snd_v runProg_env_4
/- HOL4: run_test3_v =
  Closure (merge_env runProg_env_5 init_env) «v4_n_»
    (Fun «v3_m_»
       (Fun «v2_z_»
          (Fun «v1_refs_»
             (Let (SOME «the_num»)
                (App Opref [App Opapp [Var (Short «recordtypestate_referencesseldefthe_num»); Var (Short «v1_refs_»)]])
                (Let (SOME «test1»)
                   (Fun «v2»
                      (Let (SOME «v1») (App Opderef [Var (Short «the_num»)])
                         (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))
                   (Let (SOME «test2») (Fun «v1» (Fun «v2» (App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)])))
                      (Let (SOME «test3»)
                         (Fun «v4»
                            (Fun «v3»
                               (Fun «v5»
                                  (Let (SOME «v2»)
                                     (App Opapp [App Opapp [Var (Short «test2»); Var (Short «v4»)]; Var (Short «v5»)])
                                     (Let (SOME «v1») (App Opapp [Var (Short «test1»); Var (Short «v3»)])
                                        (Var (Short «v1»)))))))
                         (handle_all
                            (Con (SOME (Short «M_success»))
                               [App Opapp
                                  [App Opapp [App Opapp [Var (Short «test3»); Var (Short «v4_n_»)]; Var (Short «v3_m_»)];
                                   Var (Short «v2_z_»)]]) «M_failure»)))))))) -/
def run_test3_v : v :=
  Closure (merge_env runProg_env_5 init_env) (mlit "v4_n_") (ast.Fun (mlit "v3_m_") (ast.Fun (mlit "v2_z_") (ast.Fun (mlit "v1_refs_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_referencesseldefthe_num")), ast.Var (Short (mlit "v1_refs_"))]]) (ast.Let (some (mlit "test1")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))) (ast.Let (some (mlit "test2")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))) (ast.Let (some (mlit "test3")) (ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Let (some (mlit "v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test2")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "test1")), ast.Var (Short (mlit "v3"))]) (ast.Var (Short (mlit "v1")))))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v4_n_"))], ast.Var (Short (mlit "v3_m_"))], ast.Var (Short (mlit "v2_z_"))]]) (mlit "M_failure")))))))))
/- HOL4: runProg_env_6 = write «run_test3» run_test3_v runProg_env_5 -/
def runProg_env_6 : sem_env v :=
  write (mlit "run_test3") run_test3_v runProg_env_5
/- HOL4: test3'_v =
  Closure (merge_env runProg_env_6 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon NONE [Pvar «v6»; Pvar «v5»],
         Mat (Var (Short «v5»))
           [(Pcon NONE [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 App Opapp
                   [App Opapp
                      [App Opapp [App Opapp [Var (Short «run_test3»); Var (Short «v6»)]; Var (Short «v4»)];
                       Var (Short «v2»)]; Var (Short «v1»)])])])]) -/
def test3'_v : v :=
  Closure (merge_env runProg_env_6 init_env) (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon none [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")], ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon none [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")], ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "run_test3")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])])])])
/- HOL4: runProg_env_7 = write «test3'» test3'_v runProg_env_6 -/
def runProg_env_7 : sem_env v :=
  write (mlit "test3'") test3'_v runProg_env_6
/- HOL4: run_test4_v =
  Closure (merge_env runProg_env_7 init_env) «v2_l_»
    (Fun «v1_state_»
       (Let (SOME «the_num»)
          (App Opref [App Opapp [Var (Short «recordtypestate_referencesseldefthe_num»); Var (Short «v1_state_»)]])
          (Letrec
             [(«test4»,«v4»,
               Mat (Var (Short «v4»))
                 [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
                  (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
                   Let (SOME «v1») (App Opapp [Var (Short «test4»); Var (Short «v2»)])
                     (App (Arith Add IntT) [Var (Short «v3»); Var (Short «v1»)]))])]
             (handle_all (Con (SOME (Short «M_success»)) [App Opapp [Var (Short «test4»); Var (Short «v2_l_»)]])
                «M_failure»)))) -/
def run_test4_v : v :=
  Closure (merge_env runProg_env_7 init_env) (mlit "v2_l_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_referencesseldefthe_num")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Letrec [((mlit "test4"),(mlit "v4"), ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "test4")), ast.Var (Short (mlit "v2"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]))])] (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test4")), ast.Var (Short (mlit "v2_l_"))]]) (mlit "M_failure")))))
/- HOL4: runProg_env_8 = write «run_test4» run_test4_v runProg_env_7 -/
def runProg_env_8 : sem_env v :=
  write (mlit "run_test4") run_test4_v runProg_env_7
/- HOL4: runProg_env_9 = write_cons «C2» (1,TypeStamp «C2» 5 1) (write_cons «C1» (1,TypeStamp «C1» 5 0) runProg_env_8) -/
def runProg_env_9 : sem_env v :=
  write_cons (mlit "C2") (1,TypeStamp (mlit "C2") 5 1) (write_cons (mlit "C1") (1,TypeStamp (mlit "C1") 5 0) runProg_env_8)
/- HOL4: run_data_length_v =
  Closure (merge_env runProg_env_9 init_env) «v2_d_»
    (Fun «v1_state_»
       (Let (SOME «the_num»)
          (App Opref [App Opapp [Var (Short «recordtypestate_referencesseldefthe_num»); Var (Short «v1_state_»)]])
          (Letrec
             [(«data_length1»,«v3»,
               Mat (Var (Short «v3»))
                 [(Pcon (SOME (Short «C1»)) (MAP Pvar [«v1»]),Var (Short «v1»));
                  (Pcon (SOME (Short «C2»)) (MAP Pvar [«v2»]),App Opapp [Var (Short «data_length2»); Var (Short «v2»)])]);
              («data_length2»,«v5»,
               Mat (Var (Short «v5»))
                 [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
                  (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
                   Let (SOME «v2») (App Opapp [Var (Short «data_length1»); Var (Short «v4»)])
                     (Let (SOME «v1») (App Opapp [Var (Short «data_length2»); Var (Short «v3»)])
                        (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))])]
             (handle_all (Con (SOME (Short «M_success»)) [App Opapp [Var (Short «data_length1»); Var (Short «v2_d_»)]])
                «M_failure»)))) -/
def run_data_length_v : v :=
  Closure (merge_env runProg_env_9 init_env) (mlit "v2_d_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_referencesseldefthe_num")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Letrec [((mlit "data_length1"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "C1"))) (MAP ast.Pvar [(mlit "v1")]),ast.Var (Short (mlit "v1"))), (ast.Pcon (some (Short (mlit "C2"))) (MAP ast.Pvar [(mlit "v2")]),ast.App Opapp [ast.Var (Short (mlit "data_length2")), ast.Var (Short (mlit "v2"))])]), ((mlit "data_length2"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "data_length1")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "data_length2")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])] (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "data_length1")), ast.Var (Short (mlit "v2_d_"))]]) (mlit "M_failure")))))
/- HOL4: runProg_env_10 = write «run_data_length» run_data_length_v runProg_env_9 -/
def runProg_env_10 : sem_env v :=
  write (mlit "run_data_length") run_data_length_v runProg_env_9
/- HOL4: run_test6_v =
  Closure (merge_env runProg_env_10 init_env) «v2_l_»
    (Fun «v1_state_»
       (Let (SOME «the_num»)
          (App Opref [App Opapp [Var (Short «recordtypestate_referencesseldefthe_num»); Var (Short «v1_state_»)]])
          (Let (SOME «test1»)
             (Fun «v2»
                (Let (SOME «v1») (App Opderef [Var (Short «the_num»)])
                   (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))
             (Letrec
                [(«test6»,«v5»,
                  Mat (Var (Short «v5»))
                    [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
                     (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
                      Let (SOME «v2») (App Opapp [Var (Short «test6»); Var (Short «v3»)])
                        (Let (SOME «v1») (App Opapp [Var (Short «test1»); Var (Short «v4»)])
                           (App (Arith Add IntT)
                              [App (Arith Add IntT) [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v1»)])))])]
                (handle_all (Con (SOME (Short «M_success»)) [App Opapp [Var (Short «test6»); Var (Short «v2_l_»)]])
                   «M_failure»))))) -/
def run_test6_v : v :=
  Closure (merge_env runProg_env_10 init_env) (mlit "v2_l_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_referencesseldefthe_num")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test1")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))) (ast.Letrec [((mlit "test6"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "test6")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "test1")), ast.Var (Short (mlit "v4"))]) (ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])))])] (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test6")), ast.Var (Short (mlit "v2_l_"))]]) (mlit "M_failure"))))))
/- HOL4: runProg_env_11 = write «run_test6» run_test6_v runProg_env_10 -/
def runProg_env_11 : sem_env v :=
  write (mlit "run_test6") run_test6_v runProg_env_10
/- HOL4: length_v =
  Recclosure (merge_env runProg_env_11 init_env)
    [(«length»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT) [App Opapp [Var (Short «length»); Var (Short «v1»)]; Lit (IntLit 1)])])] «length» -/
def length_v : v :=
  Recclosure (merge_env runProg_env_11 init_env) [((mlit "length"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Arith ast.Add IntT) [ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 1)])])] (mlit "length")
/- HOL4: runProg_env_12 = write «length» length_v runProg_env_11 -/
def runProg_env_12 : sem_env v :=
  write (mlit "length") length_v runProg_env_11
/- HOL4: run_test7_v =
  Closure (merge_env runProg_env_12 init_env) «v3_x_»
    (Fun «v2_l_»
       (Fun «v1_state_»
          (Let (SOME «the_num»)
             (App Opref [App Opapp [Var (Short «recordtypestate_referencesseldefthe_num»); Var (Short «v1_state_»)]])
             (Let (SOME «test1»)
                (Fun «v2»
                   (Let (SOME «v1») (App Opderef [Var (Short «the_num»)])
                      (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))
                (Let (SOME «test7»)
                   (Fun «v3»
                      (Fun «v2»
                         (Let (SOME «v1») (App Opapp [Var (Short «test1»); Var (Short «v3»)])
                            (App (Arith Add IntT) [Var (Short «v1»); App Opapp [Var (Short «length»); Var (Short «v2»)]]))))
                   (handle_all
                      (Con (SOME (Short «M_success»))
                         [App Opapp [App Opapp [Var (Short «test7»); Var (Short «v3_x_»)]; Var (Short «v2_l_»)]])
                      «M_failure»)))))) -/
def run_test7_v : v :=
  Closure (merge_env runProg_env_12 init_env) (mlit "v3_x_") (ast.Fun (mlit "v2_l_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_referencesseldefthe_num")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test1")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))) (ast.Let (some (mlit "test7")) (ast.Fun (mlit "v3") (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "test1")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v2"))]])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test7")), ast.Var (Short (mlit "v3_x_"))], ast.Var (Short (mlit "v2_l_"))]]) (mlit "M_failure")))))))
/- HOL4: runProg_env_13 = write «run_test7» run_test7_v runProg_env_12 -/
def runProg_env_13 : sem_env v :=
  write (mlit "run_test7") run_test7_v runProg_env_12
/- HOL4: ∀ffi po.
    runProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    runProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 4, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    runProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 5, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    runProg_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def runProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 4, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_test3'_code : ast.exp
  temp_snd_code : ast.exp
  temp_recordtypestate_referencesseldefthe_num_fupd_code : ast.exp
  temp_recordtypestate_referencesseldefthe_num_code : ast.exp
  temp_fst_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: runProg$@temp____test3'_code____ : exp -/
def temp_test3'_code : ast.exp := temporaryCode.temp_test3'_code
/- HOL4: runProg$@temp____snd_code____ : exp -/
def temp_snd_code : ast.exp := temporaryCode.temp_snd_code
/- HOL4: runProg$@temp____recordtypestate_referencesseldefthe_num_fupd_code____ : exp -/
def temp_recordtypestate_referencesseldefthe_num_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_referencesseldefthe_num_fupd_code
/- HOL4: runProg$@temp____recordtypestate_referencesseldefthe_num_code____ : exp -/
def temp_recordtypestate_referencesseldefthe_num_code : ast.exp := temporaryCode.temp_recordtypestate_referencesseldefthe_num_code
/- HOL4: runProg$@temp____fst_code____ : exp -/
def temp_fst_code : ast.exp := temporaryCode.temp_fst_code
/- HOL4: ∀f n. state_references n with the_num updated_by f = state_references (f n) -/
def state_references.the_num_fupd (g : (Nat) → Nat) (s : state_references) : state_references := {s with the_num := g s.the_num}
/- HOL4: ∀a0 f. state_references_CASE (state_references a0) f = f a0 -/
def state_references_CASE {ρ : Type} (z : state_references) (h0 : (Nat) → ρ) : ρ :=
  match z with
  | .mk x0 => h0 x0
/- HOL4: ∀a0. state_references_size (state_references a0) = 1 + a0 -/
/- HOL4: ∀a0. state_references_size (state_references a0) = 1 + a0 -/
def state_references_size : state_references → Nat
  | .mk x0 => 1 + x0
/- HOL4: (∀a. state_references_ABS (state_references_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_references_REP (state_references_ABS r) = r -/
private structure state_referencesBij where
  abs : ((Nat)) → state_references
  rep : state_references → ((Nat))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_referencesFrom : ((Nat)) → state_references
  | (x0) => .mk x0
private def state_referencesTo : state_references → ((Nat))
  | .mk x0 => (x0)
private def state_referencesChoice : state_referencesBij  :=
  Classical.choice ⟨⟨state_referencesFrom, state_referencesTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. state_references_ABS (state_references_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_references_REP (state_references_ABS r) = r -/
def state_references_ABS := (state_referencesChoice ).abs
/- HOL4: (∀a. state_references_ABS (state_references_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_references_REP (state_references_ABS r) = r -/
def state_references_REP := (state_referencesChoice ).rep
/- HOL4: state_references_CONS = state_references_ABS -/
/- HOL4: state_references_CONS = state_references_ABS -/
def state_references_CONS := (state_referencesChoice ).abs
/- HOL4: (∀a0 f f0. data_CASE (C1 a0) f f0 = f a0) ∧ ∀a0 f f0. data_CASE (C2 a0) f f0 = f0 a0 -/
def data_CASE {ρ : Type} (z : data) (h0 : (Nat) → ρ) (h1 : (List data) → ρ) : ρ :=
  match z with
  | .C1 x0 => h0 x0
  | .C2 x0 => h1 x0
mutual
/- HOL4: (∀a0. data_size (C1 a0) = 1 + a0) ∧ ∀a0. data_size (C2 a0) = 1 + list_size data_size a0 -/
/- HOL4: (∀a0. data_size (C1 a0) = 1 + a0) ∧ ∀a0. data_size (C2 a0) = 1 + list_size data_size a0 -/
def data_size : data → Nat
  | .C1 x0 => 1 + x0
  | .C2 x0 => 1 + data_sizeList x0
private def data_sizeList : List data → Nat
  | [] => 0
  | x::xs => 1 + data_size x + data_sizeList xs
end
/- HOL4: runProg$data_CONS -/
def data_CONS : ((Nat)) ⊕ ((List data)) → data := Classical.choice ⟨fun _ => .C2 []⟩

end runProg
