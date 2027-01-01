import CakeML.Translator.MlTranslator
import CakeML.Prelude.SemanticsSizes

noncomputable section
open Classical
namespace ml_translator_test
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And


set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {α β : Type}
open mlint


/- HOL4: (∀t_'a_v. OPTION_v t_'a_v NONE = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀t_'a_v a. OPTION_v t_'a_v (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [t_'a_v a] -/
def OPTION_v {α : Type} (f : α → v) : Option α → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x => Conv (some (TypeStamp (mlit "Some") 2 1)) [f x]
/- HOL4: (∀a v. OPTION_TYPE a NONE v ⇔ v = Conv (SOME (TypeStamp «None» 2 0)) []) ∧
  ∀a x_1_x2_1_ v.
    OPTION_TYPE a (SOME x_1_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Some» 2 1)) [v1_1] ∧ a x_1_x2_1_ v1_1 -/
def OPTION_TYPE {α : Type} (f : α → v → Prop) : Option α → v → Prop
  | none, u => u = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x, u => ∃ y, u = Conv (some (TypeStamp (mlit "Some") 2 1)) [y] ∧ f x y

abbrev PO := Nat → Nat → Prop
/- HOL4: LIST_TYPE a foo1 foo1_v -/
def foo1_v := LIST_v NUM_v []
/- HOL4: ∀po. foo1_refs po = [] -/
def foo1_refs (_ : PO) : store v := []
/- HOL4: ∀ffi po.
    ml_translator_test_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
structure Aux.foo1Oracle where
  fn : PO → PO
def foo1_po := (Classical.choice (show Nonempty Aux.foo1Oracle from ⟨⟨fun p => p⟩⟩)).fn
/- HOL4: NUM foo2 foo2_v -/
def foo2_v := NUM_v 4
/- HOL4: ∀po. foo2_refs po = [] -/
def foo2_refs (_ : PO) : store v := []
/- HOL4: ∀ffi po.
    ml_translator_test_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
/- HOL4: foo2_po, without a saved equation; the theorem about the theory's code that HOL4 saves allows only the identity -/
def foo2_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po
/- HOL4: LIST_TYPE a bar bar_v -/
def bar_v := LIST_v NUM_v []
/- HOL4: ∀po. bar_refs po = [] -/
def bar_refs (_ : PO) : store v := []
/- HOL4: ∀ffi po.
    ml_translator_test_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
structure Aux.barOracle where
  fn : PO → PO
def bar_po := (Classical.choice (show Nonempty Aux.barOracle from ⟨⟨fun p => p⟩⟩)).fn
/- HOL4: ml_translator_test_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def ml_translator_test_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)

/- HOL4: tuple_termination_v =
  Recclosure (merge_env ml_translator_test_env init_env)
    [(«tuple_termination»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
          If (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v1»)]) (Con NONE [])
            (App Opapp
               [Var (Short «tuple_termination»);
                Con NONE [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]]))])]
    «tuple_termination» -/
def tuple_termination_v : v :=
  Recclosure (merge_env ml_translator_test_env init_env)
    [((mlit "tuple_termination"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.Con none [])
            (ast.App ast.Opapp
               [ast.Var (Short (mlit "tuple_termination")),
                ast.Con none [ast.Var (Short (mlit "v2")), ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]]))])]
    (mlit "tuple_termination")

/- HOL4: ml_translator_test_env_0 = write «tuple_termination» tuple_termination_v ml_translator_test_env -/
def ml_translator_test_env_0 : sem_env v :=
  write (mlit "tuple_termination") tuple_termination_v ml_translator_test_env

/- HOL4: nested_tuple_termination_v =
  Recclosure (merge_env ml_translator_test_env_0 init_env)
    [(«nested_tuple_termination»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon NONE [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v3»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              If (App (Test (Compare Leq) IntT) [Var (Short «v4»); Var (Short «v2»)]) (Var (Short «v1»))
                (App Opapp
                   [Var (Short «nested_tuple_termination»);
                    Con NONE
                      [Var (Short «v4»);
                       Con NONE [App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]; Var (Short «v1»)]]]))])])]
    «nested_tuple_termination» -/
def nested_tuple_termination_v : v :=
  Recclosure (merge_env ml_translator_test_env_0 init_env)
    [((mlit "nested_tuple_termination"),(mlit "v5"),
      ast.Mat (ast.Var (Short (mlit "v5")))
        [(ast.Pcon none [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
          ast.Mat (ast.Var (Short (mlit "v3")))
            [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
              ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1")))
                (ast.App ast.Opapp
                   [ast.Var (Short (mlit "nested_tuple_termination")),
                    ast.Con none
                      [ast.Var (Short (mlit "v4")),
                       ast.Con none [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v1"))]]]))])])]
    (mlit "nested_tuple_termination")

/- HOL4: ml_translator_test_env_1 = write «nested_tuple_termination» nested_tuple_termination_v ml_translator_test_env_0 -/
def ml_translator_test_env_1 : sem_env v :=
  write (mlit "nested_tuple_termination") nested_tuple_termination_v ml_translator_test_env_0

/- HOL4: my_even_v =
  Recclosure (merge_env ml_translator_test_env_1 init_env)
    [(«my_even»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
        (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
        (App Opapp [Var (Short «my_odd»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]));
     («my_odd»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
        (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
        (App Opapp [Var (Short «my_even»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]))] «my_even» -/
def my_even_v : v :=
  Recclosure (merge_env ml_translator_test_env_1 init_env)
    [((mlit "my_even"),(mlit "v1"),
      ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)])
        (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])
        (ast.App ast.Opapp [ast.Var (Short (mlit "my_odd")), ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]])),
     ((mlit "my_odd"),(mlit "v1"),
      ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)])
        (ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])
        (ast.App ast.Opapp [ast.Var (Short (mlit "my_even")), ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]))] (mlit "my_even")

/- HOL4: my_odd_v =
  Recclosure (merge_env ml_translator_test_env_1 init_env)
    [(«my_even»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
        (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
        (App Opapp [Var (Short «my_odd»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]));
     («my_odd»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
        (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
        (App Opapp [Var (Short «my_even»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]))] «my_odd» -/
def my_odd_v : v :=
  Recclosure (merge_env ml_translator_test_env_1 init_env)
    [((mlit "my_even"),(mlit "v1"),
      ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)])
        (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])
        (ast.App ast.Opapp [ast.Var (Short (mlit "my_odd")), ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]])),
     ((mlit "my_odd"),(mlit "v1"),
      ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)])
        (ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])
        (ast.App ast.Opapp [ast.Var (Short (mlit "my_even")), ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]]))] (mlit "my_odd")

/- HOL4: ml_translator_test_env_2 = write «my_even» my_even_v (write «my_odd» my_odd_v ml_translator_test_env_1) -/
def ml_translator_test_env_2 : sem_env v :=
  write (mlit "my_even") my_even_v (write (mlit "my_odd") my_odd_v ml_translator_test_env_1)

/- HOL4: native_state_step_v =
  Recclosure (merge_env ml_translator_test_env_2 init_env)
    [(«native_state_step»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Var (Short «v2»))
           (App Opapp
              [App Opapp [Var (Short «native_state_step»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]];
               App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]])))] «native_state_step» -/
def native_state_step_v : v :=
  Recclosure (merge_env ml_translator_test_env_2 init_env)
    [((mlit "native_state_step"),(mlit "v1"),
      ast.Fun (mlit "v2")
        (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v2")))
           (ast.App ast.Opapp
              [ast.App ast.Opapp [ast.Var (Short (mlit "native_state_step")), ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]],
               ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]])))] (mlit "native_state_step")

/- HOL4: ml_translator_test_env_3 = write «native_state_step» native_state_step_v ml_translator_test_env_2 -/
def ml_translator_test_env_3 : sem_env v :=
  write (mlit "native_state_step") native_state_step_v ml_translator_test_env_2

/- HOL4: state_fold_v =
  Recclosure (merge_env ml_translator_test_env_3 init_env)
    [(«state_fold»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «state_fold»); Var (Short «v1»)];
                App (Arith Add IntT) [Var (Short «v4»); Var (Short «v2»)]])]))] «state_fold» -/
def state_fold_v : v :=
  Recclosure (merge_env ml_translator_test_env_3 init_env)
    [((mlit "state_fold"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v3")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v4"))),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.App ast.Opapp
               [ast.App ast.Opapp [ast.Var (Short (mlit "state_fold")), ast.Var (Short (mlit "v1"))],
                ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]])]))] (mlit "state_fold")

/- HOL4: ml_translator_test_env_4 = write «state_fold» state_fold_v ml_translator_test_env_3 -/
def ml_translator_test_env_4 : sem_env v :=
  write (mlit "state_fold") state_fold_v ml_translator_test_env_3

/- HOL4: state_fold_1_v =
  Recclosure (merge_env ml_translator_test_env_4 init_env)
    [(«state_fold_1»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «state_fold_1»); Var (Short «v1»)];
                App (Arith Add IntT) [Var (Short «v4»); Var (Short «v2»)]])]))] «state_fold_1» -/
def state_fold_1_v : v :=
  Recclosure (merge_env ml_translator_test_env_4 init_env)
    [((mlit "state_fold_1"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v3")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v4"))),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.App ast.Opapp
               [ast.App ast.Opapp [ast.Var (Short (mlit "state_fold_1")), ast.Var (Short (mlit "v1"))],
                ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))]])]))] (mlit "state_fold_1")

/- HOL4: ml_translator_test_env_5 = write «state_fold_1» state_fold_1_v ml_translator_test_env_4 -/
def ml_translator_test_env_5 : sem_env v :=
  write (mlit "state_fold_1") state_fold_1_v ml_translator_test_env_4

/- HOL4: list_rel_v =
  Recclosure (merge_env ml_translator_test_env_5 init_env)
    [(«list_rel»,«v7»,
      Fun «v9»
        (Fun «v8»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    Log Andalso (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v6»)]; Var (Short «v4»)])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «list_rel»); Var (Short «v7»)]; Var (Short «v5»)];
                          Var (Short «v3»)]))])])))] «list_rel» -/
def list_rel_v : v :=
  Recclosure (merge_env ml_translator_test_env_5 init_env)
    [((mlit "list_rel"),(mlit "v7"),
      ast.Fun (mlit "v9")
        (ast.Fun (mlit "v8")
           (ast.Mat (ast.Var (Short (mlit "v9")))
              [(ast.Pcon (some (Short (mlit "[]"))) [],
                ast.Mat (ast.Var (Short (mlit "v8")))
                  [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]),
                   (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
                    ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])]),
               (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")],
                ast.Mat (ast.Var (Short (mlit "v8")))
                  [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]),
                   (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
                    ast.Log Andalso (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v4"))])
                      (ast.App ast.Opapp
                         [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "list_rel")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v5"))],
                          ast.Var (Short (mlit "v3"))]))])])))] (mlit "list_rel")

/- HOL4: ml_translator_test_env_6 = write «list_rel» list_rel_v ml_translator_test_env_5 -/
def ml_translator_test_env_6 : sem_env v :=
  write (mlit "list_rel") list_rel_v ml_translator_test_env_5

/- HOL4: ml_translator_test_env_7 =
  write_cons «Indaux» (1,TypeStamp «Indaux» 4 2)
    (write_cons «Indauxbranch» (2,TypeStamp «Indauxbranch» 4 1)
       (write_cons «Indauxtip» (0,TypeStamp «Indauxtip» 4 0)
          (write_cons «Indlink» (1,TypeStamp «Indlink» 3 2)
             (write_cons «Indbranch» (2,TypeStamp «Indbranch» 3 1)
                (write_cons «Indtip» (1,TypeStamp «Indtip» 3 0) ml_translator_test_env_6))))) -/
def ml_translator_test_env_7 : sem_env v :=
  write_cons (mlit "Indaux") (1,TypeStamp (mlit "Indaux") 4 2)
    (write_cons (mlit "Indauxbranch") (2,TypeStamp (mlit "Indauxbranch") 4 1)
       (write_cons (mlit "Indauxtip") (0,TypeStamp (mlit "Indauxtip") 4 0)
          (write_cons (mlit "Indlink") (1,TypeStamp (mlit "Indlink") 3 2)
             (write_cons (mlit "Indbranch") (2,TypeStamp (mlit "Indbranch") 3 1)
                (write_cons (mlit "Indtip") (1,TypeStamp (mlit "Indtip") 3 0) ml_translator_test_env_6)))))

/- HOL4: induction_fold_v =
  Recclosure (merge_env ml_translator_test_env_7 init_env)
    [(«induction_fold»,«v6»,
      Fun «v5»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «Indtip»)) [Pvar «v1»],Var (Short «v6»));
            (Pcon (SOME (Short «Indbranch»)) [Pvar «v3»; Pvar «v2»],
             App Opapp
               [App Opapp
                  [Var (Short «induction_fold»);
                   App Opapp [App Opapp [Var (Short «induction_fold»); Var (Short «v6»)]; Var (Short «v2»)]];
                Var (Short «v3»)]); (Pcon (SOME (Short «Indlink»)) [Pvar «v4»],Var (Short «v6»))]))] «induction_fold» -/
def induction_fold_v : v :=
  Recclosure (merge_env ml_translator_test_env_7 init_env)
    [((mlit "induction_fold"),(mlit "v6"),
      ast.Fun (mlit "v5")
        (ast.Mat (ast.Var (Short (mlit "v5")))
           [(ast.Pcon (some (Short (mlit "Indtip"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v6"))),
            (ast.Pcon (some (Short (mlit "Indbranch"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")],
             ast.App ast.Opapp
               [ast.App ast.Opapp
                  [ast.Var (Short (mlit "induction_fold")),
                   ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "induction_fold")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v2"))]],
                ast.Var (Short (mlit "v3"))]), (ast.Pcon (some (Short (mlit "Indlink"))) [ast.Pvar (mlit "v4")],ast.Var (Short (mlit "v6")))]))] (mlit "induction_fold")

/- HOL4: ml_translator_test_env_8 = write «induction_fold» induction_fold_v ml_translator_test_env_7 -/
def ml_translator_test_env_8 : sem_env v :=
  write (mlit "induction_fold") induction_fold_v ml_translator_test_env_7

/- HOL4: last_v =
  Recclosure (merge_env ml_translator_test_env_8 init_env)
    [(«last»,«v»,
      Mat (Var (Short «v»))
        [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (App Equality [Var (Short «v1»); Con (SOME (Short «[]»)) []]) (Var (Short «v2»))
            (App Opapp [Var (Short «last»); Var (Short «v1»)]))])] «last» -/
def last_v : v :=
  Recclosure (merge_env ml_translator_test_env_8 init_env)
    [((mlit "last"),(mlit "v"),
      ast.Mat (ast.Var (Short (mlit "v")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.If (ast.App Equality [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]) (ast.Var (Short (mlit "v2")))
            (ast.App ast.Opapp [ast.Var (Short (mlit "last")), ast.Var (Short (mlit "v1"))]))])] (mlit "last")

/- HOL4: ml_translator_test_env_9 = write «last» last_v ml_translator_test_env_8 -/
def ml_translator_test_env_9 : sem_env v :=
  write (mlit "last") last_v ml_translator_test_env_8

/- HOL4: ml_translator_test_env_10 =
  write_cons «A2» (1,TypeStamp «A2» 6 1)
    (write_cons «B2» (0,TypeStamp «B2» 6 0)
       (write_cons «B1» (1,TypeStamp «B1» 5 1) (write_cons «A1» (0,TypeStamp «A1» 5 0) ml_translator_test_env_9))) -/
def ml_translator_test_env_10 : sem_env v :=
  write_cons (mlit "A2") (1,TypeStamp (mlit "A2") 6 1)
    (write_cons (mlit "B2") (0,TypeStamp (mlit "B2") 6 0)
       (write_cons (mlit "B1") (1,TypeStamp (mlit "B1") 5 1) (write_cons (mlit "A1") (0,TypeStamp (mlit "A1") 5 0) ml_translator_test_env_9)))

/- HOL4: dest_a2_v =
  Closure (merge_env ml_translator_test_env_10 init_env) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «B2»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «A2»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v1»)])]) -/
def dest_a2_v : v :=
  Closure (merge_env ml_translator_test_env_10 init_env) (mlit "v2")
    (ast.Mat (ast.Var (Short (mlit "v2")))
       [(ast.Pcon (some (Short (mlit "B2"))) [],ast.Con (some (Short (mlit "None"))) []),
        (ast.Pcon (some (Short (mlit "A2"))) [ast.Pvar (mlit "v1")],ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "v1"))])])

/- HOL4: ml_translator_test_env_11 = write «dest_a2» dest_a2_v ml_translator_test_env_10 -/
def ml_translator_test_env_11 : sem_env v :=
  write (mlit "dest_a2") dest_a2_v ml_translator_test_env_10

/- HOL4: ml_translator_test_env_12 =
  write_cons «Tytup» (1,TypeStamp «Tytup» 7 2)
    (write_cons «Tyvar» (1,TypeStamp «Tyvar» 7 1) (write_cons «Tyop» (2,TypeStamp «Tyop» 7 0) ml_translator_test_env_11)) -/
def ml_translator_test_env_12 : sem_env v :=
  write_cons (mlit "Tytup") (1,TypeStamp (mlit "Tytup") 7 2)
    (write_cons (mlit "Tyvar") (1,TypeStamp (mlit "Tyvar") 7 1) (write_cons (mlit "Tyop") (2,TypeStamp (mlit "Tyop") 7 0) ml_translator_test_env_11))

/- HOL4: ml_translator_test_env_13 =
  write_cons «Litstring» (1,TypeStamp «Litstring» 8 1)
    (write_cons «Litint» (1,TypeStamp «Litint» 8 0) ml_translator_test_env_12) -/
def ml_translator_test_env_13 : sem_env v :=
  write_cons (mlit "Litstring") (1,TypeStamp (mlit "Litstring") 8 1)
    (write_cons (mlit "Litint") (1,TypeStamp (mlit "Litint") 8 0) ml_translator_test_env_12)

/- HOL4: ml_translator_test_env_14 =
  write_cons «Patuscore» (0,TypeStamp «Patuscore» 9 4)
    (write_cons «Patlit» (1,TypeStamp «Patlit» 9 3)
       (write_cons «Pattup» (1,TypeStamp «Pattup» 9 2)
          (write_cons «Patapp» (2,TypeStamp «Patapp» 9 1)
             (write_cons «Patvar» (1,TypeStamp «Patvar» 9 0) ml_translator_test_env_13)))) -/
def ml_translator_test_env_14 : sem_env v :=
  write_cons (mlit "Patuscore") (0,TypeStamp (mlit "Patuscore") 9 4)
    (write_cons (mlit "Patlit") (1,TypeStamp (mlit "Patlit") 9 3)
       (write_cons (mlit "Pattup") (1,TypeStamp (mlit "Pattup") 9 2)
          (write_cons (mlit "Patapp") (2,TypeStamp (mlit "Patapp") 9 1)
             (write_cons (mlit "Patvar") (1,TypeStamp (mlit "Patvar") 9 0) ml_translator_test_env_13))))

/- HOL4: ml_translator_test_env_15 =
  write_cons «Expdostmtlet» (1,TypeStamp «Expdostmtlet» 12 2)
    (write_cons «Expdostmtbind» (2,TypeStamp «Expdostmtbind» 12 1)
       (write_cons «Expdostmtexp» (1,TypeStamp «Expdostmtexp» 12 0)
          (write_cons «Expdecfunbind» (3,TypeStamp «Expdecfunbind» 11 2)
             (write_cons «Expdecpatbind» (2,TypeStamp «Expdecpatbind» 11 1)
                (write_cons «Expdectysig» (2,TypeStamp «Expdectysig» 11 0)
                   (write_cons «Expcase» (2,TypeStamp «Expcase» 10 10)
                      (write_cons «Expdo» (2,TypeStamp «Expdo» 10 9)
                         (write_cons «Explet» (2,TypeStamp «Explet» 10 8)
                            (write_cons «Explit» (1,TypeStamp «Explit» 10 7)
                               (write_cons «Expif» (3,TypeStamp «Expif» 10 6)
                                  (write_cons «Expabs» (2,TypeStamp «Expabs» 10 5)
                                     (write_cons «Expapp» (2,TypeStamp «Expapp» 10 4)
                                        (write_cons «Exptup» (1,TypeStamp «Exptup» 10 3)
                                           (write_cons «Expop» (2,TypeStamp «Expop» 10 2)
                                              (write_cons «Expcon» (2,TypeStamp «Expcon» 10 1)
                                                 (write_cons «Expvar» (1,TypeStamp «Expvar» 10 0)
                                                    ml_translator_test_env_14)))))))))))))))) -/
def ml_translator_test_env_15 : sem_env v :=
  write_cons (mlit "Expdostmtlet") (1,TypeStamp (mlit "Expdostmtlet") 12 2)
    (write_cons (mlit "Expdostmtbind") (2,TypeStamp (mlit "Expdostmtbind") 12 1)
       (write_cons (mlit "Expdostmtexp") (1,TypeStamp (mlit "Expdostmtexp") 12 0)
          (write_cons (mlit "Expdecfunbind") (3,TypeStamp (mlit "Expdecfunbind") 11 2)
             (write_cons (mlit "Expdecpatbind") (2,TypeStamp (mlit "Expdecpatbind") 11 1)
                (write_cons (mlit "Expdectysig") (2,TypeStamp (mlit "Expdectysig") 11 0)
                   (write_cons (mlit "Expcase") (2,TypeStamp (mlit "Expcase") 10 10)
                      (write_cons (mlit "Expdo") (2,TypeStamp (mlit "Expdo") 10 9)
                         (write_cons (mlit "Explet") (2,TypeStamp (mlit "Explet") 10 8)
                            (write_cons (mlit "Explit") (1,TypeStamp (mlit "Explit") 10 7)
                               (write_cons (mlit "Expif") (3,TypeStamp (mlit "Expif") 10 6)
                                  (write_cons (mlit "Expabs") (2,TypeStamp (mlit "Expabs") 10 5)
                                     (write_cons (mlit "Expapp") (2,TypeStamp (mlit "Expapp") 10 4)
                                        (write_cons (mlit "Exptup") (1,TypeStamp (mlit "Exptup") 10 3)
                                           (write_cons (mlit "Expop") (2,TypeStamp (mlit "Expop") 10 2)
                                              (write_cons (mlit "Expcon") (2,TypeStamp (mlit "Expcon") 10 1)
                                                 (write_cons (mlit "Expvar") (1,TypeStamp (mlit "Expvar") 10 0)
                                                    ml_translator_test_env_14))))))))))))))))

/- HOL4: dest_var_v =
  Closure (merge_env ml_translator_test_env_15 init_env) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Expdectysig»)) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]]);
        (Pcon (SOME (Short «Expdecpatbind»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Expdecfunbind»)) [Pvar «v7»; Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) [])]) -/
def dest_var_v : v :=
  Closure (merge_env ml_translator_test_env_15 init_env) (mlit "v8")
    (ast.Mat (ast.Var (Short (mlit "v8")))
       [(ast.Pcon (some (Short (mlit "Expdectysig"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
         ast.Con (some (Short (mlit "Some"))) [ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]),
        (ast.Pcon (some (Short (mlit "Expdecpatbind"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],ast.Con (some (Short (mlit "None"))) []),
        (ast.Pcon (some (Short (mlit "Expdecfunbind"))) [ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")],ast.Con (some (Short (mlit "None"))) [])])

/- HOL4: ml_translator_test_env_16 = write «dest_var» dest_var_v ml_translator_test_env_15 -/
def ml_translator_test_env_16 : sem_env v :=
  write (mlit "dest_var") dest_var_v ml_translator_test_env_15

/- HOL4: hidden_v =
  Closure (merge_env empty_env (merge_env ml_translator_test_env_16 init_env)) «v1»
    (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 5)]) -/
def hidden_v : v :=
  Closure (merge_env empty_env (merge_env ml_translator_test_env_16 init_env)) (mlit "v1")
    (ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 5)])

/- HOL4: ml_translator_test_env_17 = write «hidden» hidden_v empty_env -/
def ml_translator_test_env_17 : sem_env v :=
  write (mlit "hidden") hidden_v empty_env

/- HOL4: uses_hidden1_v =
  Closure (merge_env empty_env (merge_env ml_translator_test_env_17 (merge_env ml_translator_test_env_16 init_env)))
    «v1» (App Opapp [Var (Short «hidden»); Var (Short «v1»)]) -/
def uses_hidden1_v : v :=
  Closure (merge_env empty_env (merge_env ml_translator_test_env_17 (merge_env ml_translator_test_env_16 init_env)))
    (mlit "v1") (ast.App ast.Opapp [ast.Var (Short (mlit "hidden")), ast.Var (Short (mlit "v1"))])

/- HOL4: ml_translator_test_env_18 = write «uses_hidden1» uses_hidden1_v empty_env -/
def ml_translator_test_env_18 : sem_env v :=
  write (mlit "uses_hidden1") uses_hidden1_v empty_env

/- HOL4: ml_translator_test_env_19 = merge_env ml_translator_test_env_18 ml_translator_test_env_16 -/
def ml_translator_test_env_19 : sem_env v :=
  merge_env ml_translator_test_env_18 ml_translator_test_env_16

/- HOL4: hidden_v_0 =
  Closure (merge_env ml_translator_test_env_19 init_env) «v1» (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 5)]) -/
def hidden_v_0 : v :=
  Closure (merge_env ml_translator_test_env_19 init_env) (mlit "v1") (ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 5)])

/- HOL4: ml_translator_test_env_20 = write «hidden» hidden_v_0 ml_translator_test_env_19 -/
def ml_translator_test_env_20 : sem_env v :=
  write (mlit "hidden") hidden_v_0 ml_translator_test_env_19

/- HOL4: uses_hidden2_v =
  Closure (merge_env ml_translator_test_env_20 init_env) «v1»
    (App (Arith Mul IntT)
       [App Opapp [Var (Short «hidden»); Var (Short «v1»)]; App Opapp [Var (Short «uses_hidden1»); Var (Short «v1»)]]) -/
def uses_hidden2_v : v :=
  Closure (merge_env ml_translator_test_env_20 init_env) (mlit "v1")
    (ast.App (Arith ast.Mul IntT)
       [ast.App ast.Opapp [ast.Var (Short (mlit "hidden")), ast.Var (Short (mlit "v1"))], ast.App ast.Opapp [ast.Var (Short (mlit "uses_hidden1")), ast.Var (Short (mlit "v1"))]])

/- HOL4: ml_translator_test_env_21 = write «uses_hidden2» uses_hidden2_v ml_translator_test_env_20 -/
def ml_translator_test_env_21 : sem_env v :=
  write (mlit "uses_hidden2") uses_hidden2_v ml_translator_test_env_20

/- HOL4: zip2_v =
  Recclosure (merge_env ml_translator_test_env_21 init_env)
    [(«zip2»,«v»,
      Fun «v9»
        (Mat (Var (Short «v»))
           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
             Mat (Var (Short «v8»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v7»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Raise (Con (SOME (Short «Bind»)) []))]);
                (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v7»))
                   [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
                    (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                     Con (SOME (Short «::»))
                       [Con NONE [Var (Short «v6»); Var (Short «v4»)];
                        App Opapp
                          [App Opapp [Var (Short «zip2»); Con NONE [Var (Short «v5»); Var (Short «v3»)]];
                           Lit (IntLit 5)]])])])]))] «zip2» -/
def zip2_v : v :=
  Recclosure (merge_env ml_translator_test_env_21 init_env)
    [((mlit "zip2"),(mlit "v"),
      ast.Fun (mlit "v9")
        (ast.Mat (ast.Var (Short (mlit "v")))
           [(ast.Pcon none [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")],
             ast.Mat (ast.Var (Short (mlit "v8")))
               [(ast.Pcon (some (Short (mlit "[]"))) [],
                 ast.Mat (ast.Var (Short (mlit "v7")))
                   [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
                    (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Raise (ast.Con (some (Short (mlit "Bind"))) []))]),
                (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5")],
                 ast.Mat (ast.Var (Short (mlit "v7")))
                   [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])),
                    (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
                     ast.Con (some (Short (mlit "::")))
                       [ast.Con none [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))],
                        ast.App ast.Opapp
                          [ast.App ast.Opapp [ast.Var (Short (mlit "zip2")), ast.Con none [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]],
                           ast.Lit (ast.IntLit 5)]])])])]))] (mlit "zip2")

/- HOL4: ml_translator_test_env_22 = write «zip2» zip2_v ml_translator_test_env_21 -/
def ml_translator_test_env_22 : sem_env v :=
  write (mlit "zip2") zip2_v ml_translator_test_env_21

/- HOL4: append_v =
  Recclosure (merge_env ml_translator_test_env_22 init_env)
    [(«append»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [Var (Short «v2»); App Opapp [App Opapp [Var (Short «append»); Var (Short «v1»)]; Var (Short «v4»)]])]))]
    «append» -/
def append_v : v :=
  Recclosure (merge_env ml_translator_test_env_22 init_env)
    [((mlit "append"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v3")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Var (Short (mlit "v4"))),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.Con (some (Short (mlit "::")))
               [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "append")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))]])]))]
    (mlit "append")

/- HOL4: ml_translator_test_env_23 = write «append» append_v ml_translator_test_env_22 -/
def ml_translator_test_env_23 : sem_env v :=
  write (mlit "append") append_v ml_translator_test_env_22

/- HOL4: reverse_v =
  Recclosure (merge_env ml_translator_test_env_23 init_env)
    [(«reverse»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «reverse»); Var (Short «v1»)];
             Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])])] «reverse» -/
def reverse_v : v :=
  Recclosure (merge_env ml_translator_test_env_23 init_env)
    [((mlit "reverse"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App ListAppend
            [ast.App ast.Opapp [ast.Var (Short (mlit "reverse")), ast.Var (Short (mlit "v1"))],
             ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]])])] (mlit "reverse")

/- HOL4: ml_translator_test_env_24 = write «reverse» reverse_v ml_translator_test_env_23 -/
def ml_translator_test_env_24 : sem_env v :=
  write (mlit "reverse") reverse_v ml_translator_test_env_23

/- HOL4: tabulate_aux_v =
  Recclosure (merge_env ml_translator_test_env_24 init_env)
    [(«tabulate_aux»,«v8»,
      Fun «v7»
        (Fun «v6»
           (Fun «v5»
              (Let (SOME «v4») (App (Test (Compare Geq) IntT) [Var (Short «v8»); Var (Short «v7»)])
                 (If (Var (Short «v4»)) (App Opapp [Var (Short «reverse»); Var (Short «v5»)])
                    (Let (SOME «v3») (App Opapp [Var (Short «v6»); Var (Short «v8»)])
                       (Let (SOME «v2») (App (Arith Add IntT) [Var (Short «v8»); Lit (IntLit 1)])
                          (Let (SOME «v1») (Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v5»)])
                             (App Opapp
                                [App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «tabulate_aux»); Var (Short «v2»)]; Var (Short «v7»)];
                                    Var (Short «v6»)]; Var (Short «v1»)])))))))))] «tabulate_aux» -/
def tabulate_aux_v : v :=
  Recclosure (merge_env ml_translator_test_env_24 init_env)
    [((mlit "tabulate_aux"),(mlit "v8"),
      ast.Fun (mlit "v7")
        (ast.Fun (mlit "v6")
           (ast.Fun (mlit "v5")
              (ast.Let (some (mlit "v4")) (ast.App (ast.Test (ast.Compare Geq) IntT) [ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7"))])
                 (ast.If (ast.Var (Short (mlit "v4"))) (ast.App ast.Opapp [ast.Var (Short (mlit "reverse")), ast.Var (Short (mlit "v5"))])
                    (ast.Let (some (mlit "v3")) (ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v8"))])
                       (ast.Let (some (mlit "v2")) (ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v8")), ast.Lit (ast.IntLit 1)])
                          (ast.Let (some (mlit "v1")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v5"))])
                             (ast.App ast.Opapp
                                [ast.App ast.Opapp
                                   [ast.App ast.Opapp
                                      [ast.App ast.Opapp [ast.Var (Short (mlit "tabulate_aux")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v7"))],
                                    ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v1"))])))))))))] (mlit "tabulate_aux")

/- HOL4: ml_translator_test_env_25 = write «tabulate_aux» tabulate_aux_v ml_translator_test_env_24 -/
def ml_translator_test_env_25 : sem_env v :=
  write (mlit "tabulate_aux") tabulate_aux_v ml_translator_test_env_24

/- HOL4: member_v =
  Recclosure (merge_env ml_translator_test_env_25 init_env)
    [(«member»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Orelse (App Equality [Var (Short «v4»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «member»); Var (Short «v4»)]; Var (Short «v1»)]))]))] «member» -/
def member_v : v :=
  Recclosure (merge_env ml_translator_test_env_25 init_env)
    [((mlit "member"),(mlit "v4"),
      ast.Fun (mlit "v3")
        (ast.Mat (ast.Var (Short (mlit "v3")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.Log Orelse (ast.App Equality [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v2"))])
               (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v1"))]))]))] (mlit "member")

/- HOL4: ml_translator_test_env_26 = write «member» member_v ml_translator_test_env_25 -/
def ml_translator_test_env_26 : sem_env v :=
  write (mlit "member") member_v ml_translator_test_env_25

/- HOL4: aevery_aux_v =
  Recclosure (merge_env ml_translator_test_env_26 init_env)
    [(«aevery_aux»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    If (App Opapp [App Opapp [Var (Short «member»); Var (Short «v2»)]; Var (Short «v5»)])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «aevery_aux»); Var (Short «v5»)]; Var (Short «v6»)];
                          Var (Short «v3»)])
                      (Log Andalso (App Opapp [Var (Short «v6»); Con NONE [Var (Short «v2»); Var (Short «v1»)]])
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [Var (Short «aevery_aux»);
                                   Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v5»)]]; Var (Short «v6»)];
                             Var (Short «v3»)])))])])))] «aevery_aux» -/
def aevery_aux_v : v :=
  Recclosure (merge_env ml_translator_test_env_26 init_env)
    [((mlit "aevery_aux"),(mlit "v5"),
      ast.Fun (mlit "v6")
        (ast.Fun (mlit "v7")
           (ast.Mat (ast.Var (Short (mlit "v7")))
              [(ast.Pcon (some (Short (mlit "[]"))) [],ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)]),
               (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
                ast.Mat (ast.Var (Short (mlit "v4")))
                  [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
                    ast.If (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "member")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))])
                      (ast.App ast.Opapp
                         [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "aevery_aux")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v6"))],
                          ast.Var (Short (mlit "v3"))])
                      (ast.Log Andalso (ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])
                         (ast.App ast.Opapp
                            [ast.App ast.Opapp
                               [ast.App ast.Opapp
                                  [ast.Var (Short (mlit "aevery_aux")),
                                   ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v5"))]], ast.Var (Short (mlit "v6"))],
                             ast.Var (Short (mlit "v3"))])))])])))] (mlit "aevery_aux")

/- HOL4: ml_translator_test_env_27 = write «aevery_aux» aevery_aux_v ml_translator_test_env_26 -/
def ml_translator_test_env_27 : sem_env v :=
  write (mlit "aevery_aux") aevery_aux_v ml_translator_test_env_26

/- HOL4: strcat_v =
  Closure (merge_env ml_translator_test_env_27 init_env) «v1»
    (Fun «v2»
       (App Strcat
          [Con (SOME (Short «::»))
             [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])) -/
def strcat_v : v :=
  Closure (merge_env ml_translator_test_env_27 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.App Strcat
          [ast.Con (some (Short (mlit "::")))
             [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]]]))

/- HOL4: ml_translator_test_env_28 = write «strcat» strcat_v ml_translator_test_env_27 -/
def ml_translator_test_env_28 : sem_env v :=
  write (mlit "strcat") strcat_v ml_translator_test_env_27

/- HOL4: adel_v =
  Recclosure (merge_env ml_translator_test_env_28 init_env)
    [(«adel»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 If (App Equality [Var (Short «v2»); Var (Short «v6»)])
                   (App Opapp [App Opapp [Var (Short «adel»); Var (Short «v3»)]; Var (Short «v6»)])
                   (Con (SOME (Short «::»))
                      [Con NONE [Var (Short «v2»); Var (Short «v1»)];
                       App Opapp [App Opapp [Var (Short «adel»); Var (Short «v3»)]; Var (Short «v6»)]]))])]))] «adel» -/
def adel_v : v :=
  Recclosure (merge_env ml_translator_test_env_28 init_env)
    [((mlit "adel"),(mlit "v5"),
      ast.Fun (mlit "v6")
        (ast.Mat (ast.Var (Short (mlit "v5")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
             ast.Mat (ast.Var (Short (mlit "v4")))
               [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
                 ast.If (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v6"))])
                   (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "adel")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v6"))])
                   (ast.Con (some (Short (mlit "::")))
                      [ast.Con none [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))],
                       ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "adel")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v6"))]]))])]))] (mlit "adel")

/- HOL4: ml_translator_test_env_29 = write «adel» adel_v ml_translator_test_env_28 -/
def ml_translator_test_env_29 : sem_env v :=
  write (mlit "adel") adel_v ml_translator_test_env_28

/- HOL4: zip4_v =
  Closure (merge_env ml_translator_test_env_29 init_env) «v1»
    (App Opapp [App Opapp [Var (Short «zip2»); Var (Short «v1»)]; Lit (IntLit 6)]) -/
def zip4_v : v :=
  Closure (merge_env ml_translator_test_env_29 init_env) (mlit "v1")
    (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "zip2")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 6)])

/- HOL4: ml_translator_test_env_30 = write «zip4» zip4_v ml_translator_test_env_29 -/
def ml_translator_test_env_30 : sem_env v :=
  write (mlit "zip4") zip4_v ml_translator_test_env_29

/- HOL4: char_to_byte_v =
  Closure (merge_env ml_translator_test_env_30 init_env) «v1»
    (App (FromTo IntT (WordT W8)) [App (FromTo CharT IntT) [Var (Short «v1»)]]) -/
def char_to_byte_v : v :=
  Closure (merge_env ml_translator_test_env_30 init_env) (mlit "v1")
    (ast.App (FromTo IntT (WordT W8)) [ast.App (FromTo CharT IntT) [ast.Var (Short (mlit "v1"))]])

/- HOL4: ml_translator_test_env_31 = write «char_to_byte» char_to_byte_v ml_translator_test_env_30 -/
def ml_translator_test_env_31 : sem_env v :=
  write (mlit "char_to_byte") char_to_byte_v ml_translator_test_env_30

/- HOL4: map_v =
  Recclosure (merge_env ml_translator_test_env_31 init_env)
    [(«map»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «v3»); Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «map»); Var (Short «v3»)]; Var (Short «v1»)]])]))] «map» -/
def map_v : v :=
  Recclosure (merge_env ml_translator_test_env_31 init_env)
    [((mlit "map"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v4")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.Con (some (Short (mlit "::")))
               [ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))],
                ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "map")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])]))] (mlit "map")

/- HOL4: ml_translator_test_env_32 = write «map» map_v ml_translator_test_env_31 -/
def ml_translator_test_env_32 : sem_env v :=
  write (mlit "map") map_v ml_translator_test_env_31

/- HOL4: flat_v =
  Recclosure (merge_env ml_translator_test_env_32 init_env)
    [(«flat»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend [Var (Short «v2»); App Opapp [Var (Short «flat»); Var (Short «v1»)]])])] «flat» -/
def flat_v : v :=
  Recclosure (merge_env ml_translator_test_env_32 init_env)
    [((mlit "flat"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App ListAppend [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.Var (Short (mlit "flat")), ast.Var (Short (mlit "v1"))]])])] (mlit "flat")

/- HOL4: ml_translator_test_env_33 = write «flat» flat_v ml_translator_test_env_32 -/
def ml_translator_test_env_33 : sem_env v :=
  write (mlit "flat") flat_v ml_translator_test_env_32

/- HOL4: ml_translator_test_env_34 =
  write_cons «Rosenode» (2,TypeStamp «Rosenode» 13 1)
    (write_cons «Roseleaf» (1,TypeStamp «Roseleaf» 13 0) ml_translator_test_env_33) -/
def ml_translator_test_env_34 : sem_env v :=
  write_cons (mlit "Rosenode") (2,TypeStamp (mlit "Rosenode") 13 1)
    (write_cons (mlit "Roseleaf") (1,TypeStamp (mlit "Roseleaf") 13 0) ml_translator_test_env_33)

/- HOL4: rose_flatten_v =
  Recclosure (merge_env ml_translator_test_env_34 init_env)
    [(«rose_flatten»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «Roseleaf»)) [Pvar «v1»],
          Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Rosenode»)) [Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «::»))
            [Var (Short «v4»);
             App Opapp
               [Var (Short «flat»);
                App Opapp
                  [App Opapp [Var (Short «map»); Fun «v2» (App Opapp [Var (Short «rose_flatten»); Var (Short «v2»)])];
                   Var (Short «v3»)]]])])] «rose_flatten» -/
def rose_flatten_v : v :=
  Recclosure (merge_env ml_translator_test_env_34 init_env)
    [((mlit "rose_flatten"),(mlit "v5"),
      ast.Mat (ast.Var (Short (mlit "v5")))
        [(ast.Pcon (some (Short (mlit "Roseleaf"))) [ast.Pvar (mlit "v1")],
          ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []]),
         (ast.Pcon (some (Short (mlit "Rosenode"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
          ast.Con (some (Short (mlit "::")))
            [ast.Var (Short (mlit "v4")),
             ast.App ast.Opapp
               [ast.Var (Short (mlit "flat")),
                ast.App ast.Opapp
                  [ast.App ast.Opapp [ast.Var (Short (mlit "map")), ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.Var (Short (mlit "rose_flatten")), ast.Var (Short (mlit "v2"))])],
                   ast.Var (Short (mlit "v3"))]]])])] (mlit "rose_flatten")

/- HOL4: ml_translator_test_env_35 = write «rose_flatten» rose_flatten_v ml_translator_test_env_34 -/
def ml_translator_test_env_35 : sem_env v :=
  write (mlit "rose_flatten") rose_flatten_v ml_translator_test_env_34

/- HOL4: rose_label_v =
  Recclosure (merge_env ml_translator_test_env_35 init_env)
    [(«rose_label»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «Roseleaf»)) [Pvar «v1»],
             Con (SOME (Short «::»))
               [App (Arith Add IntT) [Var (Short «v5»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «Rosenode»)) [Pvar «v4»; Pvar «v3»],
             Con (SOME (Short «::»))
               [App (Arith Add IntT) [Var (Short «v5»); Var (Short «v4»)];
                App Opapp
                  [Var (Short «flat»);
                   App Opapp
                     [App Opapp
                        [Var (Short «map»);
                         Fun «v2»
                           (App Opapp
                              [App Opapp
                                 [Var (Short «rose_label»); App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]];
                               Var (Short «v2»)])]; Var (Short «v3»)]]])]))] «rose_label» -/
def rose_label_v : v :=
  Recclosure (merge_env ml_translator_test_env_35 init_env)
    [((mlit "rose_label"),(mlit "v5"),
      ast.Fun (mlit "v6")
        (ast.Mat (ast.Var (Short (mlit "v6")))
           [(ast.Pcon (some (Short (mlit "Roseleaf"))) [ast.Pvar (mlit "v1")],
             ast.Con (some (Short (mlit "::")))
               [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v1"))], ast.Con (some (Short (mlit "[]"))) []]),
            (ast.Pcon (some (Short (mlit "Rosenode"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
             ast.Con (some (Short (mlit "::")))
               [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))],
                ast.App ast.Opapp
                  [ast.Var (Short (mlit "flat")),
                   ast.App ast.Opapp
                     [ast.App ast.Opapp
                        [ast.Var (Short (mlit "map")),
                         ast.Fun (mlit "v2")
                           (ast.App ast.Opapp
                              [ast.App ast.Opapp
                                 [ast.Var (Short (mlit "rose_label")), ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)]],
                               ast.Var (Short (mlit "v2"))])], ast.Var (Short (mlit "v3"))]]])]))] (mlit "rose_label")

/- HOL4: ml_translator_test_env_36 = write «rose_label» rose_label_v ml_translator_test_env_35 -/
def ml_translator_test_env_36 : sem_env v :=
  write (mlit "rose_label") rose_label_v ml_translator_test_env_35

/- HOL4: ml_translator_test_env_37 =
  write_cons «Listdata» (1,TypeStamp «Listdata» 14 1)
    (write_cons «Leafdata» (1,TypeStamp «Leafdata» 14 0) ml_translator_test_env_36) -/
def ml_translator_test_env_37 : sem_env v :=
  write_cons (mlit "Listdata") (1,TypeStamp (mlit "Listdata") 14 1)
    (write_cons (mlit "Leafdata") (1,TypeStamp (mlit "Leafdata") 14 0) ml_translator_test_env_36)

/- HOL4: list_data_length1_v =
  Recclosure (merge_env ml_translator_test_env_37 init_env)
    [(«list_data_length1»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «Leafdata»)) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Short «Listdata»)) [Pvar «v2»],App Opapp [Var (Short «list_data_length2»); Var (Short «v2»)])]);
     («list_data_length2»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «list_data_length1»); Var (Short «v2»)];
             App Opapp [Var (Short «list_data_length2»); Var (Short «v1»)]])])] «list_data_length1» -/
def list_data_length1_v : v :=
  Recclosure (merge_env ml_translator_test_env_37 init_env)
    [((mlit "list_data_length1"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "Leafdata"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1"))),
         (ast.Pcon (some (Short (mlit "Listdata"))) [ast.Pvar (mlit "v2")],ast.App ast.Opapp [ast.Var (Short (mlit "list_data_length2")), ast.Var (Short (mlit "v2"))])]),
     ((mlit "list_data_length2"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App (Arith ast.Add IntT)
            [ast.App ast.Opapp [ast.Var (Short (mlit "list_data_length1")), ast.Var (Short (mlit "v2"))],
             ast.App ast.Opapp [ast.Var (Short (mlit "list_data_length2")), ast.Var (Short (mlit "v1"))]])])] (mlit "list_data_length1")

/- HOL4: list_data_length2_v =
  Recclosure (merge_env ml_translator_test_env_37 init_env)
    [(«list_data_length1»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «Leafdata»)) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Short «Listdata»)) [Pvar «v2»],App Opapp [Var (Short «list_data_length2»); Var (Short «v2»)])]);
     («list_data_length2»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «list_data_length1»); Var (Short «v2»)];
             App Opapp [Var (Short «list_data_length2»); Var (Short «v1»)]])])] «list_data_length2» -/
def list_data_length2_v : v :=
  Recclosure (merge_env ml_translator_test_env_37 init_env)
    [((mlit "list_data_length1"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "Leafdata"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1"))),
         (ast.Pcon (some (Short (mlit "Listdata"))) [ast.Pvar (mlit "v2")],ast.App ast.Opapp [ast.Var (Short (mlit "list_data_length2")), ast.Var (Short (mlit "v2"))])]),
     ((mlit "list_data_length2"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App (Arith ast.Add IntT)
            [ast.App ast.Opapp [ast.Var (Short (mlit "list_data_length1")), ast.Var (Short (mlit "v2"))],
             ast.App ast.Opapp [ast.Var (Short (mlit "list_data_length2")), ast.Var (Short (mlit "v1"))]])])] (mlit "list_data_length2")

/- HOL4: ml_translator_test_env_38 =
  write «list_data_length1» list_data_length1_v
    (write «list_data_length2» list_data_length2_v ml_translator_test_env_37) -/
def ml_translator_test_env_38 : sem_env v :=
  write (mlit "list_data_length1") list_data_length1_v
    (write (mlit "list_data_length2") list_data_length2_v ml_translator_test_env_37)

/- HOL4: ml_translator_test_env_39 =
  write_cons «Pmat» (2,TypeStamp «Pmat» 15 2)
    (write_cons «Pcon» (2,TypeStamp «Pcon» 15 1) (write_cons «Plit» (1,TypeStamp «Plit» 15 0) ml_translator_test_env_38)) -/
def ml_translator_test_env_39 : sem_env v :=
  write_cons (mlit "Pmat") (2,TypeStamp (mlit "Pmat") 15 2)
    (write_cons (mlit "Pcon") (2,TypeStamp (mlit "Pcon") 15 1) (write_cons (mlit "Plit") (1,TypeStamp (mlit "Plit") 15 0) ml_translator_test_env_38))

/- HOL4: pexp_count_v =
  Recclosure (merge_env ml_translator_test_env_39 init_env)
    [(«pexp_count»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «Plit»)) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Short «Pcon»)) [Pvar «v3»; Pvar «v2»],App Opapp [Var (Short «pexp_counts»); Var (Short «v2»)]);
         (Pcon (SOME (Short «Pmat»)) [Pvar «v5»; Pvar «v4»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «pexp_count»); Var (Short «v5»)];
             App Opapp [Var (Short «pexp_count_pes»); Var (Short «v4»)]])]);
     («pexp_counts»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «pexp_count»); Var (Short «v2»)];
             App Opapp [Var (Short «pexp_counts»); Var (Short «v1»)]])]);
     («pexp_count_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              App (Arith Add IntT)
                [App (Arith Add IntT) [Var (Short «v2»); App Opapp [Var (Short «pexp_count»); Var (Short «v1»)]];
                 App Opapp [Var (Short «pexp_count_pes»); Var (Short «v3»)]])])])] «pexp_count» -/
def pexp_count_v : v :=
  Recclosure (merge_env ml_translator_test_env_39 init_env)
    [((mlit "pexp_count"),(mlit "v6"),
      ast.Mat (ast.Var (Short (mlit "v6")))
        [(ast.Pcon (some (Short (mlit "Plit"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1"))),
         (ast.Pcon (some (Short (mlit "Pcon"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")],ast.App ast.Opapp [ast.Var (Short (mlit "pexp_counts")), ast.Var (Short (mlit "v2"))]),
         (ast.Pcon (some (Short (mlit "Pmat"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")],
          ast.App (Arith ast.Add IntT)
            [ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v5"))],
             ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count_pes")), ast.Var (Short (mlit "v4"))]])]),
     ((mlit "pexp_counts"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App (Arith ast.Add IntT)
            [ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v2"))],
             ast.App ast.Opapp [ast.Var (Short (mlit "pexp_counts")), ast.Var (Short (mlit "v1"))]])]),
     ((mlit "pexp_count_pes"),(mlit "v5"),
      ast.Mat (ast.Var (Short (mlit "v5")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
          ast.Mat (ast.Var (Short (mlit "v4")))
            [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
              ast.App (Arith ast.Add IntT)
                [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v1"))]],
                 ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count_pes")), ast.Var (Short (mlit "v3"))]])])])] (mlit "pexp_count")

/- HOL4: pexp_counts_v =
  Recclosure (merge_env ml_translator_test_env_39 init_env)
    [(«pexp_count»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «Plit»)) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Short «Pcon»)) [Pvar «v3»; Pvar «v2»],App Opapp [Var (Short «pexp_counts»); Var (Short «v2»)]);
         (Pcon (SOME (Short «Pmat»)) [Pvar «v5»; Pvar «v4»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «pexp_count»); Var (Short «v5»)];
             App Opapp [Var (Short «pexp_count_pes»); Var (Short «v4»)]])]);
     («pexp_counts»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «pexp_count»); Var (Short «v2»)];
             App Opapp [Var (Short «pexp_counts»); Var (Short «v1»)]])]);
     («pexp_count_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              App (Arith Add IntT)
                [App (Arith Add IntT) [Var (Short «v2»); App Opapp [Var (Short «pexp_count»); Var (Short «v1»)]];
                 App Opapp [Var (Short «pexp_count_pes»); Var (Short «v3»)]])])])] «pexp_counts» -/
def pexp_counts_v : v :=
  Recclosure (merge_env ml_translator_test_env_39 init_env)
    [((mlit "pexp_count"),(mlit "v6"),
      ast.Mat (ast.Var (Short (mlit "v6")))
        [(ast.Pcon (some (Short (mlit "Plit"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1"))),
         (ast.Pcon (some (Short (mlit "Pcon"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")],ast.App ast.Opapp [ast.Var (Short (mlit "pexp_counts")), ast.Var (Short (mlit "v2"))]),
         (ast.Pcon (some (Short (mlit "Pmat"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")],
          ast.App (Arith ast.Add IntT)
            [ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v5"))],
             ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count_pes")), ast.Var (Short (mlit "v4"))]])]),
     ((mlit "pexp_counts"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App (Arith ast.Add IntT)
            [ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v2"))],
             ast.App ast.Opapp [ast.Var (Short (mlit "pexp_counts")), ast.Var (Short (mlit "v1"))]])]),
     ((mlit "pexp_count_pes"),(mlit "v5"),
      ast.Mat (ast.Var (Short (mlit "v5")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
          ast.Mat (ast.Var (Short (mlit "v4")))
            [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
              ast.App (Arith ast.Add IntT)
                [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v1"))]],
                 ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count_pes")), ast.Var (Short (mlit "v3"))]])])])] (mlit "pexp_counts")

/- HOL4: pexp_count_pes_v =
  Recclosure (merge_env ml_translator_test_env_39 init_env)
    [(«pexp_count»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «Plit»)) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Short «Pcon»)) [Pvar «v3»; Pvar «v2»],App Opapp [Var (Short «pexp_counts»); Var (Short «v2»)]);
         (Pcon (SOME (Short «Pmat»)) [Pvar «v5»; Pvar «v4»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «pexp_count»); Var (Short «v5»)];
             App Opapp [Var (Short «pexp_count_pes»); Var (Short «v4»)]])]);
     («pexp_counts»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT)
            [App Opapp [Var (Short «pexp_count»); Var (Short «v2»)];
             App Opapp [Var (Short «pexp_counts»); Var (Short «v1»)]])]);
     («pexp_count_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              App (Arith Add IntT)
                [App (Arith Add IntT) [Var (Short «v2»); App Opapp [Var (Short «pexp_count»); Var (Short «v1»)]];
                 App Opapp [Var (Short «pexp_count_pes»); Var (Short «v3»)]])])])] «pexp_count_pes» -/
def pexp_count_pes_v : v :=
  Recclosure (merge_env ml_translator_test_env_39 init_env)
    [((mlit "pexp_count"),(mlit "v6"),
      ast.Mat (ast.Var (Short (mlit "v6")))
        [(ast.Pcon (some (Short (mlit "Plit"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1"))),
         (ast.Pcon (some (Short (mlit "Pcon"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")],ast.App ast.Opapp [ast.Var (Short (mlit "pexp_counts")), ast.Var (Short (mlit "v2"))]),
         (ast.Pcon (some (Short (mlit "Pmat"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")],
          ast.App (Arith ast.Add IntT)
            [ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v5"))],
             ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count_pes")), ast.Var (Short (mlit "v4"))]])]),
     ((mlit "pexp_counts"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App (Arith ast.Add IntT)
            [ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v2"))],
             ast.App ast.Opapp [ast.Var (Short (mlit "pexp_counts")), ast.Var (Short (mlit "v1"))]])]),
     ((mlit "pexp_count_pes"),(mlit "v5"),
      ast.Mat (ast.Var (Short (mlit "v5")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3")],
          ast.Mat (ast.Var (Short (mlit "v4")))
            [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
              ast.App (Arith ast.Add IntT)
                [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count")), ast.Var (Short (mlit "v1"))]],
                 ast.App ast.Opapp [ast.Var (Short (mlit "pexp_count_pes")), ast.Var (Short (mlit "v3"))]])])])] (mlit "pexp_count_pes")

/- HOL4: ml_translator_test_env_40 =
  write «pexp_count» pexp_count_v
    (write «pexp_counts» pexp_counts_v (write «pexp_count_pes» pexp_count_pes_v ml_translator_test_env_39)) -/
def ml_translator_test_env_40 : sem_env v :=
  write (mlit "pexp_count") pexp_count_v
    (write (mlit "pexp_counts") pexp_counts_v (write (mlit "pexp_count_pes") pexp_count_pes_v ml_translator_test_env_39))

/- HOL4: any_word64_ror_v =
  Recclosure (merge_env ml_translator_test_env_40 init_env)
    [(«any_word64_ror»,«v2»,
      Fun «v1»
        (If (App (Test (Compare Leq) IntT) [Lit (IntLit 64); Var (Short «v1»)])
           (App Opapp
              [App Opapp [Var (Short «any_word64_ror»); Var (Short «v2»)];
               App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 64)]])
           (If (App (Test (Compare Leq) IntT) [Lit (IntLit 32); Var (Short «v1»)])
              (App Opapp
                 [App Opapp
                    [Var (Short «any_word64_ror»);
                     App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 32w)]];
                  App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 32)]])
              (If (App (Test (Compare Leq) IntT) [Lit (IntLit 16); Var (Short «v1»)])
                 (App Opapp
                    [App Opapp
                       [Var (Short «any_word64_ror»);
                        App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 16w)]];
                     App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 16)]])
                 (If (App (Test (Compare Leq) IntT) [Lit (IntLit 8); Var (Short «v1»)])
                    (App Opapp
                       [App Opapp
                          [Var (Short «any_word64_ror»);
                           App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 8w)]];
                        App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 8)]])
                    (If (App (Test (Compare Leq) IntT) [Lit (IntLit 4); Var (Short «v1»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «any_word64_ror»);
                              App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 4w)]];
                           App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 4)]])
                       (If (App (Test (Compare Leq) IntT) [Lit (IntLit 2); Var (Short «v1»)])
                          (App Opapp
                             [App Opapp
                                [Var (Short «any_word64_ror»);
                                 App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 2w)]];
                              App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 2)]])
                          (If (App (Test (Compare Leq) IntT) [Lit (IntLit 1); Var (Short «v1»)])
                             (App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 1w)])
                             (Var (Short «v2»))))))))))] «any_word64_ror» -/
def any_word64_ror_v : v :=
  Recclosure (merge_env ml_translator_test_env_40 init_env)
    [((mlit "any_word64_ror"),(mlit "v2"),
      ast.Fun (mlit "v1")
        (ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 64), ast.Var (Short (mlit "v1"))])
           (ast.App ast.Opapp
              [ast.App ast.Opapp [ast.Var (Short (mlit "any_word64_ror")), ast.Var (Short (mlit "v2"))],
               ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 64)]])
           (ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 32), ast.Var (Short (mlit "v1"))])
              (ast.App ast.Opapp
                 [ast.App ast.Opapp
                    [ast.Var (Short (mlit "any_word64_ror")),
                     ast.App (Arith (ast.Shift Ror) (WordT W64)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word64 (n2w 32))]],
                  ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 32)]])
              (ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 16), ast.Var (Short (mlit "v1"))])
                 (ast.App ast.Opapp
                    [ast.App ast.Opapp
                       [ast.Var (Short (mlit "any_word64_ror")),
                        ast.App (Arith (ast.Shift Ror) (WordT W64)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word64 (n2w 16))]],
                     ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 16)]])
                 (ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 8), ast.Var (Short (mlit "v1"))])
                    (ast.App ast.Opapp
                       [ast.App ast.Opapp
                          [ast.Var (Short (mlit "any_word64_ror")),
                           ast.App (Arith (ast.Shift Ror) (WordT W64)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word64 (n2w 8))]],
                        ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 8)]])
                    (ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 4), ast.Var (Short (mlit "v1"))])
                       (ast.App ast.Opapp
                          [ast.App ast.Opapp
                             [ast.Var (Short (mlit "any_word64_ror")),
                              ast.App (Arith (ast.Shift Ror) (WordT W64)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word64 (n2w 4))]],
                           ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 4)]])
                       (ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v1"))])
                          (ast.App ast.Opapp
                             [ast.App ast.Opapp
                                [ast.Var (Short (mlit "any_word64_ror")),
                                 ast.App (Arith (ast.Shift Ror) (WordT W64)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word64 (n2w 2))]],
                              ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 2)]])
                          (ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1"))])
                             (ast.App (Arith (ast.Shift Ror) (WordT W64)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word64 (n2w 1))])
                             (ast.Var (Short (mlit "v2")))))))))))] (mlit "any_word64_ror")

/- HOL4: ml_translator_test_env_41 = write «any_word64_ror» any_word64_ror_v ml_translator_test_env_40 -/
def ml_translator_test_env_41 : sem_env v :=
  write (mlit "any_word64_ror") any_word64_ror_v ml_translator_test_env_40

/- HOL4: ml_translator_test_env_42 = write «bar» bar_v ml_translator_test_env_41 -/
def ml_translator_test_env_42 : sem_env v :=
  write (mlit "bar") bar_v ml_translator_test_env_41

/- HOL4: ml_translator_test_env_43 = write «foo1» foo1_v ml_translator_test_env_42 -/
def ml_translator_test_env_43 : sem_env v :=
  write (mlit "foo1") foo1_v ml_translator_test_env_42

/- HOL4: ml_translator_test_env_44 = write «foo2» foo2_v ml_translator_test_env_43 -/
def ml_translator_test_env_44 : sem_env v :=
  write (mlit "foo2") foo2_v ml_translator_test_env_43

/- HOL4: ml_translator_test_env_45 = write_cons «Recordtypefoo» (5,TypeStamp «Recordtypefoo» 16 0) ml_translator_test_env_44 -/
def ml_translator_test_env_45 : sem_env v :=
  write_cons (mlit "Recordtypefoo") (5,TypeStamp (mlit "Recordtypefoo") 16 0) ml_translator_test_env_44

/- HOL4: recordtypefooseldefnext_loc_v =
  Closure (merge_env ml_translator_test_env_45 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def recordtypefooseldefnext_loc_v : v :=
  Closure (merge_env ml_translator_test_env_45 init_env) (mlit "v6")
    (ast.Mat (ast.Var (Short (mlit "v6")))
       [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v5")))])

/- HOL4: ml_translator_test_env_46 =
  write «recordtypefooseldefnext_loc» recordtypefooseldefnext_loc_v ml_translator_test_env_45 -/
def ml_translator_test_env_46 : sem_env v :=
  write (mlit "recordtypefooseldefnext_loc") recordtypefooseldefnext_loc_v ml_translator_test_env_45

/- HOL4: recordtypefooseldefstart_v =
  Closure (merge_env ml_translator_test_env_46 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def recordtypefooseldefstart_v : v :=
  Closure (merge_env ml_translator_test_env_46 init_env) (mlit "v6")
    (ast.Mat (ast.Var (Short (mlit "v6")))
       [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v4")))])

/- HOL4: ml_translator_test_env_47 = write «recordtypefooseldefstart» recordtypefooseldefstart_v ml_translator_test_env_46 -/
def ml_translator_test_env_47 : sem_env v :=
  write (mlit "recordtypefooseldefstart") recordtypefooseldefstart_v ml_translator_test_env_46

/- HOL4: recordtypefooseldefdo_mti_v =
  Closure (merge_env ml_translator_test_env_47 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypefooseldefdo_mti_v : v :=
  Closure (merge_env ml_translator_test_env_47 init_env) (mlit "v6")
    (ast.Mat (ast.Var (Short (mlit "v6")))
       [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v3")))])

/- HOL4: ml_translator_test_env_48 = write «recordtypefooseldefdo_mti» recordtypefooseldefdo_mti_v ml_translator_test_env_47 -/
def ml_translator_test_env_48 : sem_env v :=
  write (mlit "recordtypefooseldefdo_mti") recordtypefooseldefdo_mti_v ml_translator_test_env_47

/- HOL4: recordtypefooseldefdo_known_v =
  Closure (merge_env ml_translator_test_env_48 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypefooseldefdo_known_v : v :=
  Closure (merge_env ml_translator_test_env_48 init_env) (mlit "v6")
    (ast.Mat (ast.Var (Short (mlit "v6")))
       [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])

/- HOL4: ml_translator_test_env_49 =
  write «recordtypefooseldefdo_known» recordtypefooseldefdo_known_v ml_translator_test_env_48 -/
def ml_translator_test_env_49 : sem_env v :=
  write (mlit "recordtypefooseldefdo_known") recordtypefooseldefdo_known_v ml_translator_test_env_48

/- HOL4: recordtypefooseldefdo_call_v =
  Closure (merge_env ml_translator_test_env_49 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypefooseldefdo_call_v : v :=
  Closure (merge_env ml_translator_test_env_49 init_env) (mlit "v6")
    (ast.Mat (ast.Var (Short (mlit "v6")))
       [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])

/- HOL4: ml_translator_test_env_50 = write «recordtypefooseldefdo_call» recordtypefooseldefdo_call_v ml_translator_test_env_49 -/
def ml_translator_test_env_50 : sem_env v :=
  write (mlit "recordtypefooseldefdo_call") recordtypefooseldefdo_call_v ml_translator_test_env_49

/- HOL4: recordtypefooseldefnext_loc_fupd_v =
  Closure (merge_env ml_translator_test_env_50 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypefoo»))
              [App Opapp [Var (Short «v6»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypefooseldefnext_loc_fupd_v : v :=
  Closure (merge_env ml_translator_test_env_50 init_env) (mlit "v6")
    (ast.Fun (mlit "v7")
       (ast.Mat (ast.Var (Short (mlit "v7")))
          [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
            ast.Con (some (Short (mlit "Recordtypefoo")))
              [ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")),
               ast.Var (Short (mlit "v1"))])]))

/- HOL4: ml_translator_test_env_51 =
  write «recordtypefooseldefnext_loc_fupd» recordtypefooseldefnext_loc_fupd_v ml_translator_test_env_50 -/
def ml_translator_test_env_51 : sem_env v :=
  write (mlit "recordtypefooseldefnext_loc_fupd") recordtypefooseldefnext_loc_fupd_v ml_translator_test_env_50

/- HOL4: recordtypefooseldefstart_fupd_v =
  Closure (merge_env ml_translator_test_env_51 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypefoo»))
              [Var (Short «v5»); App Opapp [Var (Short «v6»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypefooseldefstart_fupd_v : v :=
  Closure (merge_env ml_translator_test_env_51 init_env) (mlit "v6")
    (ast.Fun (mlit "v7")
       (ast.Mat (ast.Var (Short (mlit "v7")))
          [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
            ast.Con (some (Short (mlit "Recordtypefoo")))
              [ast.Var (Short (mlit "v5")), ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")),
               ast.Var (Short (mlit "v1"))])]))

/- HOL4: ml_translator_test_env_52 =
  write «recordtypefooseldefstart_fupd» recordtypefooseldefstart_fupd_v ml_translator_test_env_51 -/
def ml_translator_test_env_52 : sem_env v :=
  write (mlit "recordtypefooseldefstart_fupd") recordtypefooseldefstart_fupd_v ml_translator_test_env_51

/- HOL4: recordtypefooseldefdo_mti_fupd_v =
  Closure (merge_env ml_translator_test_env_52 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypefoo»))
              [Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v6»); Var (Short «v3»)]; Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypefooseldefdo_mti_fupd_v : v :=
  Closure (merge_env ml_translator_test_env_52 init_env) (mlit "v6")
    (ast.Fun (mlit "v7")
       (ast.Mat (ast.Var (Short (mlit "v7")))
          [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
            ast.Con (some (Short (mlit "Recordtypefoo")))
              [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2")),
               ast.Var (Short (mlit "v1"))])]))

/- HOL4: ml_translator_test_env_53 =
  write «recordtypefooseldefdo_mti_fupd» recordtypefooseldefdo_mti_fupd_v ml_translator_test_env_52 -/
def ml_translator_test_env_53 : sem_env v :=
  write (mlit "recordtypefooseldefdo_mti_fupd") recordtypefooseldefdo_mti_fupd_v ml_translator_test_env_52

/- HOL4: recordtypefooseldefdo_known_fupd_v =
  Closure (merge_env ml_translator_test_env_53 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypefoo»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v6»); Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def recordtypefooseldefdo_known_fupd_v : v :=
  Closure (merge_env ml_translator_test_env_53 init_env) (mlit "v6")
    (ast.Fun (mlit "v7")
       (ast.Mat (ast.Var (Short (mlit "v7")))
          [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
            ast.Con (some (Short (mlit "Recordtypefoo")))
              [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v2"))],
               ast.Var (Short (mlit "v1"))])]))

/- HOL4: ml_translator_test_env_54 =
  write «recordtypefooseldefdo_known_fupd» recordtypefooseldefdo_known_fupd_v ml_translator_test_env_53 -/
def ml_translator_test_env_54 : sem_env v :=
  write (mlit "recordtypefooseldefdo_known_fupd") recordtypefooseldefdo_known_fupd_v ml_translator_test_env_53

/- HOL4: recordtypefooseldefdo_call_fupd_v =
  Closure (merge_env ml_translator_test_env_54 init_env) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Recordtypefoo»)) [Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypefoo»))
              [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v6»); Var (Short «v1»)]])])) -/
def recordtypefooseldefdo_call_fupd_v : v :=
  Closure (merge_env ml_translator_test_env_54 init_env) (mlit "v6")
    (ast.Fun (mlit "v7")
       (ast.Mat (ast.Var (Short (mlit "v7")))
          [(ast.Pcon (some (Short (mlit "Recordtypefoo"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
            ast.Con (some (Short (mlit "Recordtypefoo")))
              [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")),
               ast.App ast.Opapp [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v1"))]])]))

/- HOL4: ml_translator_test_env_55 =
  write «recordtypefooseldefdo_call_fupd» recordtypefooseldefdo_call_fupd_v ml_translator_test_env_54 -/
def ml_translator_test_env_55 : sem_env v :=
  write (mlit "recordtypefooseldefdo_call_fupd") recordtypefooseldefdo_call_fupd_v ml_translator_test_env_54

/- HOL4: foo_v =
  Recclosure (merge_env ml_translator_test_env_55 init_env)
    [(«foo»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
           (If (App (Test (Compare Leq) IntT) [Var (Short «v2»); Lit (IntLit 256)])
              (Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []])
              (App Opapp
                 [App Opapp [Var (Short «foo»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                  App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 256)]]))))] «foo» -/
def foo_v : v :=
  Recclosure (merge_env ml_translator_test_env_55 init_env)
    [((mlit "foo"),(mlit "v1"),
      ast.Fun (mlit "v2")
        (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "[]"))) [])
           (ast.If (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 256)])
              (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "[]"))) []])
              (ast.App ast.Opapp
                 [ast.App ast.Opapp [ast.Var (Short (mlit "foo")), ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]],
                  ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 256)]]))))] (mlit "foo")

/- HOL4: ml_translator_test_env_56 = write «foo» foo_v ml_translator_test_env_55 -/
def ml_translator_test_env_56 : sem_env v :=
  write (mlit "foo") foo_v ml_translator_test_env_55

/- HOL4: ml_translator_test_env_57 =
  write_cons «Ti» (0,TypeStamp «Ti» 17 1) (write_cons «Ta» (0,TypeStamp «Ta» 17 0) ml_translator_test_env_56) -/
def ml_translator_test_env_57 : sem_env v :=
  write_cons (mlit "Ti") (0,TypeStamp (mlit "Ti") 17 1) (write_cons (mlit "Ta") (0,TypeStamp (mlit "Ta") 17 0) ml_translator_test_env_56)

/- HOL4: ml_translator_test_env_58 =
  write_cons «Ti_1» (0,TypeStamp «Ti_1» 18 1) (write_cons «Ta_1» (0,TypeStamp «Ta_1» 18 0) ml_translator_test_env_57) -/
def ml_translator_test_env_58 : sem_env v :=
  write_cons (mlit "Ti_1") (0,TypeStamp (mlit "Ti_1") 18 1) (write_cons (mlit "Ta_1") (0,TypeStamp (mlit "Ta_1") 18 0) ml_translator_test_env_57)

/- HOL4: and_pre_v =
  Closure (merge_env ml_translator_test_env_58 init_env) «v1»
    (Log Andalso (App (Arith Not BoolT) [App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]])
       (App (Test (Compare Gt) IntT)
          [App (Arith (Div RoundDown) IntT) [Lit (IntLit 2); Var (Short «v1»)]; Lit (IntLit 0)])) -/
def and_pre_v : v :=
  Closure (merge_env ml_translator_test_env_58 init_env) (mlit "v1")
    (ast.Log Andalso (ast.App (Arith ast.Not BoolT) [ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]])
       (ast.App (ast.Test (ast.Compare Gt) IntT)
          [ast.App (Arith (ast.Div RoundDown) IntT) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)]))

/- HOL4: ml_translator_test_env_59 = write «and_pre» and_pre_v ml_translator_test_env_58 -/
def ml_translator_test_env_59 : sem_env v :=
  write (mlit "and_pre") and_pre_v ml_translator_test_env_58

/- HOL4: or_pre_v =
  Closure (merge_env ml_translator_test_env_59 init_env) «v1»
    (If
       (Log Orelse (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
          (App (Test (Compare Gt) IntT)
             [App (Arith (Div RoundDown) IntT) [Lit (IntLit 2); Var (Short «v1»)]; Lit (IntLit 0)]))
       (Log Orelse (App Opapp [Var (Short «and_pre»); Var (Short «v1»)])
          (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Var (Short «v1»)]))
       (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 0)])) -/
def or_pre_v : v :=
  Closure (merge_env ml_translator_test_env_59 init_env) (mlit "v1")
    (ast.If
       (ast.Log Orelse (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)])
          (ast.App (ast.Test (ast.Compare Gt) IntT)
             [ast.App (Arith (ast.Div RoundDown) IntT) [ast.Lit (ast.IntLit 2), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)]))
       (ast.Log Orelse (ast.App ast.Opapp [ast.Var (Short (mlit "and_pre")), ast.Var (Short (mlit "v1"))])
          (ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Lit (ast.IntLit 0), ast.Var (Short (mlit "v1"))]))
       (ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)]))

/- HOL4: ml_translator_test_env_60 = write «or_pre» or_pre_v ml_translator_test_env_59 -/
def ml_translator_test_env_60 : sem_env v :=
  write (mlit "or_pre") or_pre_v ml_translator_test_env_59

/- HOL4: ml_translator_test_env_61 =
  write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) ml_translator_test_env_60 -/
def ml_translator_test_env_61 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [Atapp [Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) ml_translator_test_env_60

/- HOL4: word_msb_v =
  Closure (merge_env ml_translator_test_env_61 init_env) «v1»
    (App (Test Equal (WordT W64))
       [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 0x8000000000000000w)];
        Lit (Word64 0x8000000000000000w)]) -/
def word_msb_v : v :=
  Closure (merge_env ml_translator_test_env_61 init_env) (mlit "v1")
    (ast.App (ast.Test ast.Equal (WordT W64))
       [ast.App (Arith ast.And (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 0x8000000000000000))],
        ast.Lit (ast.Word64 (n2w 0x8000000000000000))])

/- HOL4: ml_translator_test_env_62 = write «word_msb» word_msb_v ml_translator_test_env_61 -/
def ml_translator_test_env_62 : sem_env v :=
  write (mlit "word_msb") word_msb_v ml_translator_test_env_61

/- HOL4: arith_shift_right_v =
  Recclosure (merge_env ml_translator_test_env_62 init_env)
    [(«arith_shift_right»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v1»))
           (If
              (Log Orelse (App (Test Equal (WordT W64)) [Var (Short «v1»); Lit (Word64 0w)])
                 (Log Andalso (App (Test (Compare Gt) IntT) [Var (Short «v2»); Lit (IntLit 64)])
                    (App (Arith Not BoolT) [App Opapp [Var (Short «word_msb»); Var (Short «v1»)]]))) (Lit (Word64 0w))
              (If
                 (Log Orelse (App (Test Equal (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFFFFFFFFFFFFFFFFw)])
                    (Log Andalso (App (Test (Compare Gt) IntT) [Var (Short «v2»); Lit (IntLit 64)])
                       (App Opapp [Var (Short «word_msb»); Var (Short «v1»)]))) (Lit (Word64 0xFFFFFFFFFFFFFFFFw))
                 (If (App (Test (Compare Gt) IntT) [Var (Short «v2»); Lit (IntLit 32)])
                    (App Opapp
                       [App Opapp
                          [Var (Short «arith_shift_right»);
                           App (Arith (Shift Asr) (WordT W64)) [Var (Short «v1»); Lit (Word64 32w)]];
                        App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 32)]])
                    (If (App (Test (Compare Gt) IntT) [Var (Short «v2»); Lit (IntLit 16)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «arith_shift_right»);
                              App (Arith (Shift Asr) (WordT W64)) [Var (Short «v1»); Lit (Word64 16w)]];
                           App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 16)]])
                       (If (App (Test (Compare Gt) IntT) [Var (Short «v2»); Lit (IntLit 8)])
                          (App Opapp
                             [App Opapp
                                [Var (Short «arith_shift_right»);
                                 App (Arith (Shift Asr) (WordT W64)) [Var (Short «v1»); Lit (Word64 8w)]];
                              App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 8)]])
                          (App Opapp
                             [App Opapp
                                [Var (Short «arith_shift_right»);
                                 App (Arith (Shift Asr) (WordT W64)) [Var (Short «v1»); Lit (Word64 1w)]];
                              App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]]))))))))] «arith_shift_right» -/
def arith_shift_right_v : v :=
  Recclosure (merge_env ml_translator_test_env_62 init_env)
    [((mlit "arith_shift_right"),(mlit "v1"),
      ast.Fun (mlit "v2")
        (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v1")))
           (ast.If
              (ast.Log Orelse (ast.App (ast.Test ast.Equal (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 0))])
                 (ast.Log Andalso (ast.App (ast.Test (ast.Compare Gt) IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 64)])
                    (ast.App (Arith ast.Not BoolT) [ast.App ast.Opapp [ast.Var (Short (mlit "word_msb")), ast.Var (Short (mlit "v1"))]]))) (ast.Lit (ast.Word64 (n2w 0)))
              (ast.If
                 (ast.Log Orelse (ast.App (ast.Test ast.Equal (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 0xFFFFFFFFFFFFFFFF))])
                    (ast.Log Andalso (ast.App (ast.Test (ast.Compare Gt) IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 64)])
                       (ast.App ast.Opapp [ast.Var (Short (mlit "word_msb")), ast.Var (Short (mlit "v1"))]))) (ast.Lit (ast.Word64 (n2w 0xFFFFFFFFFFFFFFFF)))
                 (ast.If (ast.App (ast.Test (ast.Compare Gt) IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 32)])
                    (ast.App ast.Opapp
                       [ast.App ast.Opapp
                          [ast.Var (Short (mlit "arith_shift_right")),
                           ast.App (Arith (ast.Shift Asr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 32))]],
                        ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 32)]])
                    (ast.If (ast.App (ast.Test (ast.Compare Gt) IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 16)])
                       (ast.App ast.Opapp
                          [ast.App ast.Opapp
                             [ast.Var (Short (mlit "arith_shift_right")),
                              ast.App (Arith (ast.Shift Asr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 16))]],
                           ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 16)]])
                       (ast.If (ast.App (ast.Test (ast.Compare Gt) IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 8)])
                          (ast.App ast.Opapp
                             [ast.App ast.Opapp
                                [ast.Var (Short (mlit "arith_shift_right")),
                                 ast.App (Arith (ast.Shift Asr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 8))]],
                              ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 8)]])
                          (ast.App ast.Opapp
                             [ast.App ast.Opapp
                                [ast.Var (Short (mlit "arith_shift_right")),
                                 ast.App (Arith (ast.Shift Asr) (WordT W64)) [ast.Var (Short (mlit "v1")), ast.Lit (ast.Word64 (n2w 1))]],
                              ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]]))))))))] (mlit "arith_shift_right")

/- HOL4: ml_translator_test_env_79 =
  write_cons «None_1» (0,TypeStamp «None_1» 23 1) (write_cons «Some_1» (2,TypeStamp «Some_1» 23 0) empty_env) -/
def ml_translator_test_env_79 : sem_env v :=
  write_cons (mlit "None_1") (0,TypeStamp (mlit "None_1") 23 1) (write_cons (mlit "Some_1") (2,TypeStamp (mlit "Some_1") 23 0) empty_env)

/- HOL4: ml_translator_test_env_76 =
  write_cons «My_case3» (0,TypeStamp «My_case3» 22 2)
    (write_cons «My_case2» (0,TypeStamp «My_case2» 22 1) (write_cons «My_case1» (0,TypeStamp «My_case1» 22 0) empty_env)) -/
def ml_translator_test_env_76 : sem_env v :=
  write_cons (mlit "My_case3") (0,TypeStamp (mlit "My_case3") 22 2)
    (write_cons (mlit "My_case2") (0,TypeStamp (mlit "My_case2") 22 1) (write_cons (mlit "My_case1") (0,TypeStamp (mlit "My_case1") 22 0) empty_env))

/- HOL4: ml_translator_test_env_63 = write «arith_shift_right» arith_shift_right_v ml_translator_test_env_62 -/
def ml_translator_test_env_63 : sem_env v :=
  write (mlit "arith_shift_right") arith_shift_right_v ml_translator_test_env_62

/- HOL4: shift_test_v =
  Closure (merge_env ml_translator_test_env_63 init_env) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Short «arith_shift_right»); Var (Short «v1»)]; Var (Short «v2»)])) -/
def shift_test_v : v :=
  Closure (merge_env ml_translator_test_env_63 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "arith_shift_right")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))

/- HOL4: ml_translator_test_env_64 = write «shift_test» shift_test_v ml_translator_test_env_63 -/
def ml_translator_test_env_64 : sem_env v :=
  write (mlit "shift_test") shift_test_v ml_translator_test_env_63

/- HOL4: ml_translator_test_env_65 =
  write_cons «Recordtypeidrec» (2,TypeStamp «Recordtypeidrec» 19 0) ml_translator_test_env_64 -/
def ml_translator_test_env_65 : sem_env v :=
  write_cons (mlit "Recordtypeidrec") (2,TypeStamp (mlit "Recordtypeidrec") 19 0) ml_translator_test_env_64

/- HOL4: recordtypeidrecseldefv_v =
  Closure (merge_env ml_translator_test_env_65 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeidrec»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypeidrecseldefv_v : v :=
  Closure (merge_env ml_translator_test_env_65 init_env) (mlit "v3")
    (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Recordtypeidrec"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])

/- HOL4: ml_translator_test_env_66 = write «recordtypeidrecseldefv» recordtypeidrecseldefv_v ml_translator_test_env_65 -/
def ml_translator_test_env_66 : sem_env v :=
  write (mlit "recordtypeidrecseldefv") recordtypeidrecseldefv_v ml_translator_test_env_65

/- HOL4: recordtypeidrecseldeff_v =
  Closure (merge_env ml_translator_test_env_66 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeidrec»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypeidrecseldeff_v : v :=
  Closure (merge_env ml_translator_test_env_66 init_env) (mlit "v3")
    (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Recordtypeidrec"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])

/- HOL4: ml_translator_test_env_67 = write «recordtypeidrecseldeff» recordtypeidrecseldeff_v ml_translator_test_env_66 -/
def ml_translator_test_env_67 : sem_env v :=
  write (mlit "recordtypeidrecseldeff") recordtypeidrecseldeff_v ml_translator_test_env_66

/- HOL4: recordtypeidrecseldefv_fupd_v =
  Closure (merge_env ml_translator_test_env_67 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeidrec»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeidrec»)) [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def recordtypeidrecseldefv_fupd_v : v :=
  Closure (merge_env ml_translator_test_env_67 init_env) (mlit "v3")
    (ast.Fun (mlit "v4")
       (ast.Mat (ast.Var (Short (mlit "v4")))
          [(ast.Pcon (some (Short (mlit "Recordtypeidrec"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
            ast.Con (some (Short (mlit "Recordtypeidrec"))) [ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])]))

/- HOL4: ml_translator_test_env_68 =
  write «recordtypeidrecseldefv_fupd» recordtypeidrecseldefv_fupd_v ml_translator_test_env_67 -/
def ml_translator_test_env_68 : sem_env v :=
  write (mlit "recordtypeidrecseldefv_fupd") recordtypeidrecseldefv_fupd_v ml_translator_test_env_67

/- HOL4: recordtypeidrecseldeff_fupd_v =
  Closure (merge_env ml_translator_test_env_68 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeidrec»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeidrec»)) [Var (Short «v2»); App Opapp [Var (Short «v3»); Var (Short «v1»)]])])) -/
def recordtypeidrecseldeff_fupd_v : v :=
  Closure (merge_env ml_translator_test_env_68 init_env) (mlit "v3")
    (ast.Fun (mlit "v4")
       (ast.Mat (ast.Var (Short (mlit "v4")))
          [(ast.Pcon (some (Short (mlit "Recordtypeidrec"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
            ast.Con (some (Short (mlit "Recordtypeidrec"))) [ast.Var (Short (mlit "v2")), ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]])]))

/- HOL4: ml_translator_test_env_69 =
  write «recordtypeidrecseldeff_fupd» recordtypeidrecseldeff_fupd_v ml_translator_test_env_68 -/
def ml_translator_test_env_69 : sem_env v :=
  write (mlit "recordtypeidrecseldeff_fupd") recordtypeidrecseldeff_fupd_v ml_translator_test_env_68

/- HOL4: ml_translator_test_env_70 =
  write_cons «D» (2,TypeStamp «D» 20 2)
    (write_cons «F» (1,TypeStamp «F» 20 1) (write_cons «V» (1,TypeStamp «V» 20 0) ml_translator_test_env_69)) -/
def ml_translator_test_env_70 : sem_env v :=
  write_cons (mlit "D") (2,TypeStamp (mlit "D") 20 2)
    (write_cons (mlit "F") (1,TypeStamp (mlit "F") 20 1) (write_cons (mlit "V") (1,TypeStamp (mlit "V") 20 0) ml_translator_test_env_69))

/- HOL4: test_v =
  Closure (merge_env ml_translator_test_env_70 init_env) «v1»
    (Con (SOME (Short «D»))
       [Con (SOME (Short «F»)) [App Opapp [Var (Short «recordtypeidrecseldeff»); Var (Short «v1»)]];
        Con (SOME (Short «V»)) [App Opapp [Var (Short «recordtypeidrecseldefv»); Var (Short «v1»)]]]) -/
def test_v : v :=
  Closure (merge_env ml_translator_test_env_70 init_env) (mlit "v1")
    (ast.Con (some (Short (mlit "D")))
       [ast.Con (some (Short (mlit "F"))) [ast.App ast.Opapp [ast.Var (Short (mlit "recordtypeidrecseldeff")), ast.Var (Short (mlit "v1"))]],
        ast.Con (some (Short (mlit "V"))) [ast.App ast.Opapp [ast.Var (Short (mlit "recordtypeidrecseldefv")), ast.Var (Short (mlit "v1"))]]])

/- HOL4: ml_translator_test_env_71 = write «test» test_v ml_translator_test_env_70 -/
def ml_translator_test_env_71 : sem_env v :=
  write (mlit "test") test_v ml_translator_test_env_70

/- HOL4: test1_v =
  Closure (merge_env ml_translator_test_env_71 init_env) «v1»
    (App (Arith Add Float64T) [Var (Short «v1»); Var (Short «v1»)]) -/
def test1_v : v :=
  Closure (merge_env ml_translator_test_env_71 init_env) (mlit "v1")
    (ast.App (Arith ast.Add Float64T) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v1"))])

/- HOL4: ml_translator_test_env_72 = write «test1» test1_v ml_translator_test_env_71 -/
def ml_translator_test_env_72 : sem_env v :=
  write (mlit "test1") test1_v ml_translator_test_env_71

/- HOL4: test2_v =
  Closure (merge_env ml_translator_test_env_72 init_env) «v1»
    (Fun «v2» (Fun «v3» (App (Arith FMA Float64T) [Var (Short «v3»); Var (Short «v1»); Var (Short «v2»)]))) -/
def test2_v : v :=
  Closure (merge_env ml_translator_test_env_72 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (Arith ast.FMA Float64T) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))])))

/- HOL4: ml_translator_test_env_73 = write «test2» test2_v ml_translator_test_env_72 -/
def ml_translator_test_env_73 : sem_env v :=
  write (mlit "test2") test2_v ml_translator_test_env_72

/- HOL4: ml_translator_test_env_74 =
  write_cons «Ee1» (1,TypeStamp «Ee1» 21 4)
    (write_cons «Dd1» (1,TypeStamp «Dd1» 21 3)
       (write_cons «Cc1» (1,TypeStamp «Cc1» 21 2)
          (write_cons «Bb1» (1,TypeStamp «Bb1» 21 1)
             (write_cons «Aa1» (0,TypeStamp «Aa1» 21 0) ml_translator_test_env_73)))) -/
def ml_translator_test_env_74 : sem_env v :=
  write_cons (mlit "Ee1") (1,TypeStamp (mlit "Ee1") 21 4)
    (write_cons (mlit "Dd1") (1,TypeStamp (mlit "Dd1") 21 3)
       (write_cons (mlit "Cc1") (1,TypeStamp (mlit "Cc1") 21 2)
          (write_cons (mlit "Bb1") (1,TypeStamp (mlit "Bb1") 21 1)
             (write_cons (mlit "Aa1") (0,TypeStamp (mlit "Aa1") 21 0) ml_translator_test_env_73))))

/- HOL4: test3_v =
  Recclosure (merge_env ml_translator_test_env_74 init_env)
    [(«test3»,«v10»,
      Mat (Var (Short «v10»))
        [(Pcon (SOME (Short «Aa1»)) [],Con (SOME (Short «::»)) [Con NONE []; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Bb1»)) [Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «test3»); Var (Short «v1»)];
             Con (SOME (Short «::»)) [Con NONE []; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «Cc1»)) [Pvar «v3»],
          Mat (Var (Short «v3»))
            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
             (Pcon (SOME (Short «Some»)) [Pvar «v2»],
              App ListAppend
                [App Opapp [Var (Short «test3»); Var (Short «v2»)];
                 App Opapp [Var (Short «reverse»); App Opapp [Var (Short «test3»); Var (Short «v2»)]]])]);
         (Pcon (SOME (Short «Dd1»)) [Pvar «v6»],
          Mat (Var (Short «v6»))
            [(Pcon (SOME (Short «[]»)) [],
              Con (SOME (Short «::»)) [Con NONE []; Con (SOME (Short «::»)) [Con NONE []; Con (SOME (Short «[]»)) []]]);
             (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
              App ListAppend
                [App Opapp [Var (Short «test3»); Con (SOME (Short «Dd1»)) [Var (Short «v4»)]];
                 App Opapp [Var (Short «test3»); Var (Short «v5»)]])]);
         (Pcon (SOME (Short «Ee1»)) [Pvar «v9»],
          Mat (Var (Short «v9»))
            [(Pcon NONE [Pvar «v8»; Pvar «v7»],
              App ListAppend
                [App Opapp [Var (Short «reverse»); App Opapp [Var (Short «test3»); Var (Short «v8»)]];
                 App Opapp [Var (Short «test3»); Var (Short «v7»)]])])])] «test3» -/
def test3_v : v :=
  Recclosure (merge_env ml_translator_test_env_74 init_env)
    [((mlit "test3"),(mlit "v10"),
      ast.Mat (ast.Var (Short (mlit "v10")))
        [(ast.Pcon (some (Short (mlit "Aa1"))) [],ast.Con (some (Short (mlit "::"))) [ast.Con none [], ast.Con (some (Short (mlit "[]"))) []]),
         (ast.Pcon (some (Short (mlit "Bb1"))) [ast.Pvar (mlit "v1")],
          ast.App ListAppend
            [ast.App ast.Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v1"))],
             ast.Con (some (Short (mlit "::"))) [ast.Con none [], ast.Con (some (Short (mlit "[]"))) []]]),
         (ast.Pcon (some (Short (mlit "Cc1"))) [ast.Pvar (mlit "v3")],
          ast.Mat (ast.Var (Short (mlit "v3")))
            [(ast.Pcon (some (Short (mlit "None"))) [],ast.Con (some (Short (mlit "[]"))) []),
             (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v2")],
              ast.App ListAppend
                [ast.App ast.Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v2"))],
                 ast.App ast.Opapp [ast.Var (Short (mlit "reverse")), ast.App ast.Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v2"))]]])]),
         (ast.Pcon (some (Short (mlit "Dd1"))) [ast.Pvar (mlit "v6")],
          ast.Mat (ast.Var (Short (mlit "v6")))
            [(ast.Pcon (some (Short (mlit "[]"))) [],
              ast.Con (some (Short (mlit "::"))) [ast.Con none [], ast.Con (some (Short (mlit "::"))) [ast.Con none [], ast.Con (some (Short (mlit "[]"))) []]]),
             (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4")],
              ast.App ListAppend
                [ast.App ast.Opapp [ast.Var (Short (mlit "test3")), ast.Con (some (Short (mlit "Dd1"))) [ast.Var (Short (mlit "v4"))]],
                 ast.App ast.Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v5"))]])]),
         (ast.Pcon (some (Short (mlit "Ee1"))) [ast.Pvar (mlit "v9")],
          ast.Mat (ast.Var (Short (mlit "v9")))
            [(ast.Pcon none [ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7")],
              ast.App ListAppend
                [ast.App ast.Opapp [ast.Var (Short (mlit "reverse")), ast.App ast.Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v8"))]],
                 ast.App ast.Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v7"))]])])])] (mlit "test3")

/- HOL4: ml_translator_test_env_75 = write «test3» test3_v ml_translator_test_env_74 -/
def ml_translator_test_env_75 : sem_env v :=
  write (mlit "test3") test3_v ml_translator_test_env_74

/- HOL4: ml_translator_test_env_77 = write_mod «My_module» ml_translator_test_env_76 ml_translator_test_env_75 -/
def ml_translator_test_env_77 : sem_env v :=
  write_mod (mlit "My_module") ml_translator_test_env_76 ml_translator_test_env_75

/- HOL4: my_fun_v =
  Closure (merge_env ml_translator_test_env_77 init_env) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «My_module» (Short «My_case1»))) [],Lit (IntLit 0));
        (Pcon (SOME (Long «My_module» (Short «My_case2»))) [],Lit (IntLit 1));
        (Pcon (SOME (Long «My_module» (Short «My_case3»))) [],Lit (IntLit 2))]) -/
def my_fun_v : v :=
  Closure (merge_env ml_translator_test_env_77 init_env) (mlit "v1")
    (ast.Mat (ast.Var (Short (mlit "v1")))
       [(ast.Pcon (some (Long (mlit "My_module") (Short (mlit "My_case1")))) [],ast.Lit (ast.IntLit 0)),
        (ast.Pcon (some (Long (mlit "My_module") (Short (mlit "My_case2")))) [],ast.Lit (ast.IntLit 1)),
        (ast.Pcon (some (Long (mlit "My_module") (Short (mlit "My_case3")))) [],ast.Lit (ast.IntLit 2))])

/- HOL4: ml_translator_test_env_78 = write «my_fun» my_fun_v ml_translator_test_env_77 -/
def ml_translator_test_env_78 : sem_env v :=
  write (mlit "my_fun") my_fun_v ml_translator_test_env_77

/- HOL4: the_v =
  Closure (merge_env ml_translator_test_env_79 (merge_env ml_translator_test_env_78 init_env)) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «None»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]) -/
def the_v : v :=
  Closure (merge_env ml_translator_test_env_79 (merge_env ml_translator_test_env_78 init_env)) (mlit "v")
    (ast.Mat (ast.Var (Short (mlit "v")))
       [(ast.Pcon (some (Short (mlit "None"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])),
        (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])

/- HOL4: ml_translator_test_env_80 = write «the» the_v ml_translator_test_env_79 -/
def ml_translator_test_env_80 : sem_env v :=
  write (mlit "the") the_v ml_translator_test_env_79

/- HOL4: ml_translator_test_env_81 = write_mod «My_other_module» ml_translator_test_env_80 ml_translator_test_env_78 -/
def ml_translator_test_env_81 : sem_env v :=
  write_mod (mlit "My_other_module") ml_translator_test_env_80 ml_translator_test_env_78

/- HOL4: map_again_v =
  Recclosure (merge_env ml_translator_test_env_81 init_env)
    [(«map_again»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «v3»); Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «map_again»); Var (Short «v3»)]; Var (Short «v1»)]])]))] «map_again» -/
def map_again_v : v :=
  Recclosure (merge_env ml_translator_test_env_81 init_env)
    [((mlit "map_again"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v4")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.Con (some (Short (mlit "::")))
               [ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))],
                ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "map_again")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])]))] (mlit "map_again")

/- HOL4: ml_translator_test_env_82 = write «map_again» map_again_v ml_translator_test_env_81 -/
def ml_translator_test_env_82 : sem_env v :=
  write (mlit "map_again") map_again_v ml_translator_test_env_81

/- HOL4: inc_list_v =
  Closure (merge_env ml_translator_test_env_82 init_env) «v2»
    (App Opapp
       [App Opapp
          [Var (Short «map_again»);
           Fun «v1» (App (Arith Add IntT) [Var (Short «v1»); App (Arith Add IntT) [Lit (IntLit 0); Lit (IntLit 1)]])];
        Var (Short «v2»)]) -/
def inc_list_v : v :=
  Closure (merge_env ml_translator_test_env_82 init_env) (mlit "v2")
    (ast.App ast.Opapp
       [ast.App ast.Opapp
          [ast.Var (Short (mlit "map_again")),
           ast.Fun (mlit "v1") (ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.App (Arith ast.Add IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 1)]])],
        ast.Var (Short (mlit "v2"))])

/- HOL4: ml_translator_test_env_83 = write «inc_list» inc_list_v ml_translator_test_env_82 -/
def ml_translator_test_env_83 : sem_env v :=
  write (mlit "inc_list") inc_list_v ml_translator_test_env_82

/- HOL4: ml_translator_test_env_84 =
  write_cons «At_rec» (2,TypeStamp «At_rec» 24 1)
    (write_cons «At_nil» (0,TypeStamp «At_nil» 24 0) ml_translator_test_env_83) -/
def ml_translator_test_env_84 : sem_env v :=
  write_cons (mlit "At_rec") (2,TypeStamp (mlit "At_rec") 24 1)
    (write_cons (mlit "At_nil") (0,TypeStamp (mlit "At_nil") 24 0) ml_translator_test_env_83)

/- HOL4: ml_translator_test_env_85 =
  write_cons «Abt_rec» (2,TypeStamp «Abt_rec» 25 1)
    (write_cons «Abt_nil» (0,TypeStamp «Abt_nil» 25 0) ml_translator_test_env_84) -/
def ml_translator_test_env_85 : sem_env v :=
  write_cons (mlit "Abt_rec") (2,TypeStamp (mlit "Abt_rec") 25 1)
    (write_cons (mlit "Abt_nil") (0,TypeStamp (mlit "Abt_nil") 25 0) ml_translator_test_env_84)

/- HOL4: ml_translator_test_env_86 =
  write_cons «Act_rec» (1,TypeStamp «Act_rec» 26 3)
    (write_cons «Act_two» (1,TypeStamp «Act_two» 26 2)
       (write_cons «Act_one» (1,TypeStamp «Act_one» 26 1)
          (write_cons «Act_nil» (0,TypeStamp «Act_nil» 26 0) ml_translator_test_env_85))) -/
def ml_translator_test_env_86 : sem_env v :=
  write_cons (mlit "Act_rec") (1,TypeStamp (mlit "Act_rec") 26 3)
    (write_cons (mlit "Act_two") (1,TypeStamp (mlit "Act_two") 26 2)
       (write_cons (mlit "Act_one") (1,TypeStamp (mlit "Act_one") 26 1)
          (write_cons (mlit "Act_nil") (0,TypeStamp (mlit "Act_nil") 26 0) ml_translator_test_env_85)))

/- HOL4: ml_translator_test_env_87 =
  write_cons «Stz» (0,TypeStamp «Stz» 27 5)
    (write_cons «Sty» (0,TypeStamp «Sty» 27 4)
       (write_cons «Stx» (0,TypeStamp «Stx» 27 3)
          (write_cons «Stc» (0,TypeStamp «Stc» 27 2)
             (write_cons «Stb» (0,TypeStamp «Stb» 27 1)
                (write_cons «Sta» (0,TypeStamp «Sta» 27 0) ml_translator_test_env_86))))) -/
def ml_translator_test_env_87 : sem_env v :=
  write_cons (mlit "Stz") (0,TypeStamp (mlit "Stz") 27 5)
    (write_cons (mlit "Sty") (0,TypeStamp (mlit "Sty") 27 4)
       (write_cons (mlit "Stx") (0,TypeStamp (mlit "Stx") 27 3)
          (write_cons (mlit "Stc") (0,TypeStamp (mlit "Stc") 27 2)
             (write_cons (mlit "Stb") (0,TypeStamp (mlit "Stb") 27 1)
                (write_cons (mlit "Sta") (0,TypeStamp (mlit "Sta") 27 0) ml_translator_test_env_86)))))

/- HOL4: ml_translator_test_env_88 = write_cons «St2a» (LENGTH [],ExnStamp 5) ml_translator_test_env_87 -/
def ml_translator_test_env_88 : sem_env v :=
  write_cons (mlit "St2a") (0,ExnStamp 5) ml_translator_test_env_87

/- HOL4: ml_translator_test_env_89 = write_cons «St2b» (LENGTH [],ExnStamp 6) ml_translator_test_env_88 -/
def ml_translator_test_env_89 : sem_env v :=
  write_cons (mlit "St2b") (0,ExnStamp 6) ml_translator_test_env_88

/- HOL4: ml_translator_test_env_90 = write_cons «St2c» (LENGTH [],ExnStamp 7) ml_translator_test_env_89 -/
def ml_translator_test_env_90 : sem_env v :=
  write_cons (mlit "St2c") (0,ExnStamp 7) ml_translator_test_env_89

/- HOL4: ml_translator_test_env_91 = write_cons «St2x» (LENGTH [],ExnStamp 8) ml_translator_test_env_90 -/
def ml_translator_test_env_91 : sem_env v :=
  write_cons (mlit "St2x") (0,ExnStamp 8) ml_translator_test_env_90

/- HOL4: ml_translator_test_env_92 = write_cons «St2y» (LENGTH [],ExnStamp 9) ml_translator_test_env_91 -/
def ml_translator_test_env_92 : sem_env v :=
  write_cons (mlit "St2y") (0,ExnStamp 9) ml_translator_test_env_91

/- HOL4: ml_translator_test_env_93 = write_cons «St2z» (LENGTH [],ExnStamp 10) ml_translator_test_env_92 -/
def ml_translator_test_env_93 : sem_env v :=
  write_cons (mlit "St2z") (0,ExnStamp 10) ml_translator_test_env_92

/- HOL4: ml_translator_test_env_94 = write_cons «Non_eq_type» (2,TypeStamp «Non_eq_type» 28 0) ml_translator_test_env_93 -/
def ml_translator_test_env_94 : sem_env v :=
  write_cons (mlit "Non_eq_type") (2,TypeStamp (mlit "Non_eq_type") 28 0) ml_translator_test_env_93

/- HOL4: reverse_1_v =
  Recclosure (merge_env ml_translator_test_env_94 init_env)
    [(«reverse_1»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «reverse_1»); Var (Short «v1»)];
             Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])])] «reverse_1» -/
def reverse_1_v : v :=
  Recclosure (merge_env ml_translator_test_env_94 init_env)
    [((mlit "reverse_1"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App ListAppend
            [ast.App ast.Opapp [ast.Var (Short (mlit "reverse_1")), ast.Var (Short (mlit "v1"))],
             ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]])])] (mlit "reverse_1")

/- HOL4: ml_translator_test_env_95 = write «reverse_1» reverse_1_v ml_translator_test_env_94 -/
def ml_translator_test_env_95 : sem_env v :=
  write (mlit "reverse_1") reverse_1_v ml_translator_test_env_94

/- HOL4: hidden_f1_v =
  Closure (merge_env empty_env (merge_env ml_translator_test_env_95 init_env)) «v1»
    (App ListAppend
       [App Opapp [Var (Short «reverse_1»); Var (Short «v1»)];
        Con (SOME (Short «::»)) [Con NONE []; Con (SOME (Short «[]»)) []]]) -/
def hidden_f1_v : v :=
  Closure (merge_env empty_env (merge_env ml_translator_test_env_95 init_env)) (mlit "v1")
    (ast.App ListAppend
       [ast.App ast.Opapp [ast.Var (Short (mlit "reverse_1")), ast.Var (Short (mlit "v1"))],
        ast.Con (some (Short (mlit "::"))) [ast.Con none [], ast.Con (some (Short (mlit "[]"))) []]])

/- HOL4: ml_translator_test_env_96 = write «hidden_f1» hidden_f1_v empty_env -/
def ml_translator_test_env_96 : sem_env v :=
  write (mlit "hidden_f1") hidden_f1_v empty_env

/- HOL4: global_f2_v =
  Closure (merge_env empty_env (merge_env ml_translator_test_env_96 (merge_env ml_translator_test_env_95 init_env)))
    «v1»
    (App ListAppend
       [App Opapp [Var (Short «hidden_f1»); Var (Short «v1»)];
        Con (SOME (Short «::»)) [Con NONE []; Con (SOME (Short «[]»)) []]]) -/
def global_f2_v : v :=
  Closure (merge_env empty_env (merge_env ml_translator_test_env_96 (merge_env ml_translator_test_env_95 init_env)))
    (mlit "v1")
    (ast.App ListAppend
       [ast.App ast.Opapp [ast.Var (Short (mlit "hidden_f1")), ast.Var (Short (mlit "v1"))],
        ast.Con (some (Short (mlit "::"))) [ast.Con none [], ast.Con (some (Short (mlit "[]"))) []]])

/- HOL4: ml_translator_test_env_97 = write «global_f2» global_f2_v empty_env -/
def ml_translator_test_env_97 : sem_env v :=
  write (mlit "global_f2") global_f2_v empty_env

/- HOL4: hidden_f3_v =
  Closure
    (merge_env empty_env
       (merge_env empty_env
          (merge_env ml_translator_test_env_97
             (merge_env ml_translator_test_env_96 (merge_env ml_translator_test_env_95 init_env))))) «v1»
    (App Opapp [Var (Short «global_f2»); App Opapp [Var (Short «hidden_f1»); Var (Short «v1»)]]) -/
def hidden_f3_v : v :=
  Closure
    (merge_env empty_env
       (merge_env empty_env
          (merge_env ml_translator_test_env_97
             (merge_env ml_translator_test_env_96 (merge_env ml_translator_test_env_95 init_env))))) (mlit "v1")
    (ast.App ast.Opapp [ast.Var (Short (mlit "global_f2")), ast.App ast.Opapp [ast.Var (Short (mlit "hidden_f1")), ast.Var (Short (mlit "v1"))]])

/- HOL4: ml_translator_test_env_98 = write «hidden_f3» hidden_f3_v empty_env -/
def ml_translator_test_env_98 : sem_env v :=
  write (mlit "hidden_f3") hidden_f3_v empty_env

/- HOL4: module_f4_v =
  Closure
    (merge_env empty_env
       (merge_env ml_translator_test_env_98
          (merge_env empty_env
             (merge_env ml_translator_test_env_97
                (merge_env ml_translator_test_env_96 (merge_env ml_translator_test_env_95 init_env)))))) «v1»
    (App Opapp [Var (Short «hidden_f3»); App Opapp [Var (Short «global_f2»); Var (Short «v1»)]]) -/
def module_f4_v : v :=
  Closure
    (merge_env empty_env
       (merge_env ml_translator_test_env_98
          (merge_env empty_env
             (merge_env ml_translator_test_env_97
                (merge_env ml_translator_test_env_96 (merge_env ml_translator_test_env_95 init_env)))))) (mlit "v1")
    (ast.App ast.Opapp [ast.Var (Short (mlit "hidden_f3")), ast.App ast.Opapp [ast.Var (Short (mlit "global_f2")), ast.Var (Short (mlit "v1"))]])

/- HOL4: ml_translator_test_env_99 = write «module_f4» module_f4_v empty_env -/
def ml_translator_test_env_99 : sem_env v :=
  write (mlit "module_f4") module_f4_v empty_env

/- HOL4: module_f5_v =
  Closure
    (merge_env empty_env
       (merge_env empty_env
          (merge_env ml_translator_test_env_99
             (merge_env ml_translator_test_env_98
                (merge_env empty_env
                   (merge_env ml_translator_test_env_97
                      (merge_env ml_translator_test_env_96 (merge_env ml_translator_test_env_95 init_env)))))))) «v1»
    (App Opapp [Var (Short «module_f4»); Var (Short «v1»)]) -/
def module_f5_v : v :=
  Closure
    (merge_env empty_env
       (merge_env empty_env
          (merge_env ml_translator_test_env_99
             (merge_env ml_translator_test_env_98
                (merge_env empty_env
                   (merge_env ml_translator_test_env_97
                      (merge_env ml_translator_test_env_96 (merge_env ml_translator_test_env_95 init_env)))))))) (mlit "v1")
    (ast.App ast.Opapp [ast.Var (Short (mlit "module_f4")), ast.Var (Short (mlit "v1"))])

/- HOL4: ml_translator_test_env_100 = write «module_f5» module_f5_v empty_env -/
def ml_translator_test_env_100 : sem_env v :=
  write (mlit "module_f5") module_f5_v empty_env

/- HOL4: ml_translator_test_env_101 = merge_env ml_translator_test_env_100 ml_translator_test_env_99 -/
def ml_translator_test_env_101 : sem_env v :=
  merge_env ml_translator_test_env_100 ml_translator_test_env_99

/- HOL4: ml_translator_test_env_102 = merge_env ml_translator_test_env_101 empty_env -/
def ml_translator_test_env_102 : sem_env v :=
  merge_env ml_translator_test_env_101 empty_env

/- HOL4: ml_translator_test_env_103 = write_mod «f4_module» ml_translator_test_env_102 ml_translator_test_env_97 -/
def ml_translator_test_env_103 : sem_env v :=
  write_mod (mlit "f4_module") ml_translator_test_env_102 ml_translator_test_env_97

/- HOL4: ml_translator_test_env_104 = merge_env ml_translator_test_env_103 ml_translator_test_env_95 -/
def ml_translator_test_env_104 : sem_env v :=
  merge_env ml_translator_test_env_103 ml_translator_test_env_95

/- HOL4: global_f6_v =
  Closure (merge_env ml_translator_test_env_104 init_env) «v1»
    (App ListAppend
       [App Opapp [Var (Long «f4_module» (Short «module_f5»)); Var (Short «v1»)];
        App Opapp [Var (Long «f4_module» (Short «module_f4»)); Var (Short «v1»)]]) -/
def global_f6_v : v :=
  Closure (merge_env ml_translator_test_env_104 init_env) (mlit "v1")
    (ast.App ListAppend
       [ast.App ast.Opapp [ast.Var (Long (mlit "f4_module") (Short (mlit "module_f5"))), ast.Var (Short (mlit "v1"))],
        ast.App ast.Opapp [ast.Var (Long (mlit "f4_module") (Short (mlit "module_f4"))), ast.Var (Short (mlit "v1"))]])

/- HOL4: ml_translator_test_env_105 = write «global_f6» global_f6_v ml_translator_test_env_104 -/
def ml_translator_test_env_105 : sem_env v :=
  write (mlit "global_f6") global_f6_v ml_translator_test_env_104

/- HOL4: m1_m2_f_v =
  Closure (merge_env empty_env (merge_env empty_env (merge_env ml_translator_test_env_105 init_env))) «v1»
    (App (Arith Add IntT) [App (Arith Add IntT) [Lit (IntLit 1); Lit (IntLit 1)]; Var (Short «v1»)]) -/
def m1_m2_f_v : v :=
  Closure (merge_env empty_env (merge_env empty_env (merge_env ml_translator_test_env_105 init_env))) (mlit "v1")
    (ast.App (Arith ast.Add IntT) [ast.App (Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Lit (ast.IntLit 1)], ast.Var (Short (mlit "v1"))])

/- HOL4: ml_translator_test_env_106 = write «m1_m2_f» m1_m2_f_v empty_env -/
def ml_translator_test_env_106 : sem_env v :=
  write (mlit "m1_m2_f") m1_m2_f_v empty_env

/- HOL4: ml_translator_test_env_107 = write_mod «m2» ml_translator_test_env_106 empty_env -/
def ml_translator_test_env_107 : sem_env v :=
  write_mod (mlit "m2") ml_translator_test_env_106 empty_env

/- HOL4: m1_m3_f_v =
  Closure (merge_env empty_env (merge_env ml_translator_test_env_107 (merge_env ml_translator_test_env_105 init_env)))
    «v1» (App Opapp [Var (Long «m2» (Short «m1_m2_f»)); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]) -/
def m1_m3_f_v : v :=
  Closure (merge_env empty_env (merge_env ml_translator_test_env_107 (merge_env ml_translator_test_env_105 init_env)))
    (mlit "v1") (ast.App ast.Opapp [ast.Var (Long (mlit "m2") (Short (mlit "m1_m2_f"))), ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]])

/- HOL4: ml_translator_test_env_108 = write «m1_m3_f» m1_m3_f_v empty_env -/
def ml_translator_test_env_108 : sem_env v :=
  write (mlit "m1_m3_f") m1_m3_f_v empty_env

/- HOL4: ml_translator_test_env_109 = write_mod «m3» ml_translator_test_env_108 ml_translator_test_env_107 -/
def ml_translator_test_env_109 : sem_env v :=
  write_mod (mlit "m3") ml_translator_test_env_108 ml_translator_test_env_107

/- HOL4: m1_f_v =
  Closure (merge_env ml_translator_test_env_109 (merge_env ml_translator_test_env_105 init_env)) «v1»
    (App Opapp [Var (Long «m2» (Short «m1_m2_f»)); App Opapp [Var (Long «m3» (Short «m1_m3_f»)); Var (Short «v1»)]]) -/
def m1_f_v : v :=
  Closure (merge_env ml_translator_test_env_109 (merge_env ml_translator_test_env_105 init_env)) (mlit "v1")
    (ast.App ast.Opapp [ast.Var (Long (mlit "m2") (Short (mlit "m1_m2_f"))), ast.App ast.Opapp [ast.Var (Long (mlit "m3") (Short (mlit "m1_m3_f"))), ast.Var (Short (mlit "v1"))]])

/- HOL4: ml_translator_test_env_110 = write «m1_f» m1_f_v ml_translator_test_env_109 -/
def ml_translator_test_env_110 : sem_env v :=
  write (mlit "m1_f") m1_f_v ml_translator_test_env_109

/- HOL4: ml_translator_test_env_111 = write_mod «m1» ml_translator_test_env_110 ml_translator_test_env_105 -/
def ml_translator_test_env_111 : sem_env v :=
  write_mod (mlit "m1") ml_translator_test_env_110 ml_translator_test_env_105

/- HOL4: m4_f_v =
  Closure (merge_env empty_env (merge_env ml_translator_test_env_111 init_env)) «v1»
    (App (Arith Add IntT)
       [App Opapp [Var (Long «m1» (Short «m1_f»)); Var (Short «v1»)];
        App Opapp
          [Var (Long «m1» (Long «m3» (Short «m1_m3_f»)));
           App Opapp [Var (Long «m1» (Long «m2» (Short «m1_m2_f»))); Var (Short «v1»)]]]) -/
def m4_f_v : v :=
  Closure (merge_env empty_env (merge_env ml_translator_test_env_111 init_env)) (mlit "v1")
    (ast.App (Arith ast.Add IntT)
       [ast.App ast.Opapp [ast.Var (Long (mlit "m1") (Short (mlit "m1_f"))), ast.Var (Short (mlit "v1"))],
        ast.App ast.Opapp
          [ast.Var (Long (mlit "m1") (Long (mlit "m3") (Short (mlit "m1_m3_f")))),
           ast.App ast.Opapp [ast.Var (Long (mlit "m1") (Long (mlit "m2") (Short (mlit "m1_m2_f")))), ast.Var (Short (mlit "v1"))]]])

/- HOL4: ml_translator_test_env_112 = write «m4_f» m4_f_v empty_env -/
def ml_translator_test_env_112 : sem_env v :=
  write (mlit "m4_f") m4_f_v empty_env

/- HOL4: m4_m5_f_v =
  Closure (merge_env empty_env (merge_env ml_translator_test_env_112 (merge_env ml_translator_test_env_111 init_env)))
    «v1»
    (App (Arith Add IntT)
       [App (Arith Add IntT)
          [App Opapp [Var (Long «m1» (Short «m1_f»)); Var (Short «v1»)];
           App Opapp [Var (Short «m4_f»); Var (Short «v1»)]];
        App Opapp [Var (Long «m1» (Long «m2» (Short «m1_m2_f»))); Var (Short «v1»)]]) -/
def m4_m5_f_v : v :=
  Closure (merge_env empty_env (merge_env ml_translator_test_env_112 (merge_env ml_translator_test_env_111 init_env)))
    (mlit "v1")
    (ast.App (Arith ast.Add IntT)
       [ast.App (Arith ast.Add IntT)
          [ast.App ast.Opapp [ast.Var (Long (mlit "m1") (Short (mlit "m1_f"))), ast.Var (Short (mlit "v1"))],
           ast.App ast.Opapp [ast.Var (Short (mlit "m4_f")), ast.Var (Short (mlit "v1"))]],
        ast.App ast.Opapp [ast.Var (Long (mlit "m1") (Long (mlit "m2") (Short (mlit "m1_m2_f")))), ast.Var (Short (mlit "v1"))]])

/- HOL4: ml_translator_test_env_113 = write «m4_m5_f» m4_m5_f_v empty_env -/
def ml_translator_test_env_113 : sem_env v :=
  write (mlit "m4_m5_f") m4_m5_f_v empty_env

/- HOL4: ml_translator_test_env_114 = write_mod «m5» ml_translator_test_env_113 ml_translator_test_env_112 -/
def ml_translator_test_env_114 : sem_env v :=
  write_mod (mlit "m5") ml_translator_test_env_113 ml_translator_test_env_112

/- HOL4: ml_translator_test_env_115 = write_mod «m4» ml_translator_test_env_114 ml_translator_test_env_111 -/
def ml_translator_test_env_115 : sem_env v :=
  write_mod (mlit "m4") ml_translator_test_env_114 ml_translator_test_env_111

/- HOL4: str_ex1_v =
  Closure (merge_env ml_translator_test_env_115 init_env) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [App Strlen [Var (Short «v1»)]; Lit (IntLit 0)]) (Lit (StrLit «Hello!»))
          (If (App (Test Equal CharT) [App Strsub [Var (Short «v1»); Lit (IntLit 0)]; Lit (Char #"\n")])
             (Var (Short «v1»))
             (App Strcat
                [Con (SOME (Short «::»))
                   [Var (Short «v1»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]])))) -/
def str_ex1_v : v :=
  Closure (merge_env ml_translator_test_env_115 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.App Strlen [ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.StrLit (mlit "Hello!")))
          (ast.If (ast.App (ast.Test ast.Equal CharT) [ast.App Strsub [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.Char (CHR 10))])
             (ast.Var (Short (mlit "v1")))
             (ast.App Strcat
                [ast.Con (some (Short (mlit "::")))
                   [ast.Var (Short (mlit "v1")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Con (some (Short (mlit "[]"))) []]]]))))

/- HOL4: ml_translator_test_env_116 = write «str_ex1» str_ex1_v ml_translator_test_env_115 -/
def ml_translator_test_env_116 : sem_env v :=
  write (mlit "str_ex1") str_ex1_v ml_translator_test_env_115

/- HOL4: map_1_v =
  Recclosure (merge_env ml_translator_test_env_116 init_env)
    [(«map_1»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [Var (Short «v3»); Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «map_1»); Var (Short «v3»)]; Var (Short «v1»)]])]))] «map_1» -/
def map_1_v : v :=
  Recclosure (merge_env ml_translator_test_env_116 init_env)
    [((mlit "map_1"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v4")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.Con (some (Short (mlit "::")))
               [ast.App ast.Opapp [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))],
                ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "map_1")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]])]))] (mlit "map_1")

/- HOL4: ml_translator_test_env_117 = write «map_1» map_1_v ml_translator_test_env_116 -/
def ml_translator_test_env_117 : sem_env v :=
  write (mlit "map_1") map_1_v ml_translator_test_env_116

/- HOL4: str_ex2_v =
  Closure (merge_env ml_translator_test_env_117 init_env) «v2»
    (App Opapp
       [App Opapp [Var (Short «map_1»); Fun «v1» (App (FromTo CharT IntT) [Var (Short «v1»)])];
        App Explode [App Opapp [App Opapp [Var (Short «str_ex1»); Var (Short «v2»)]; Lit (StrLit «Test»)]]]) -/
def str_ex2_v : v :=
  Closure (merge_env ml_translator_test_env_117 init_env) (mlit "v2")
    (ast.App ast.Opapp
       [ast.App ast.Opapp [ast.Var (Short (mlit "map_1")), ast.Fun (mlit "v1") (ast.App (FromTo CharT IntT) [ast.Var (Short (mlit "v1"))])],
        ast.App Explode [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "str_ex1")), ast.Var (Short (mlit "v2"))], ast.Lit (ast.StrLit (mlit "Test"))]]])

/- HOL4: ml_translator_test_env_118 = write «str_ex2» str_ex2_v ml_translator_test_env_117 -/
def ml_translator_test_env_118 : sem_env v :=
  write (mlit "str_ex2") str_ex2_v ml_translator_test_env_117

/- HOL4: str_ex3_v =
  Closure (merge_env ml_translator_test_env_118 init_env) «v2»
    (App Opapp
       [App Opapp [Var (Short «map_1»); Fun «v1» (App (FromTo CharT IntT) [Var (Short «v1»)])];
        App Explode [App Opapp [App Opapp [Var (Short «str_ex1»); Var (Short «v2»)]; Lit (StrLit «Test»)]]]) -/
def str_ex3_v : v :=
  Closure (merge_env ml_translator_test_env_118 init_env) (mlit "v2")
    (ast.App ast.Opapp
       [ast.App ast.Opapp [ast.Var (Short (mlit "map_1")), ast.Fun (mlit "v1") (ast.App (FromTo CharT IntT) [ast.Var (Short (mlit "v1"))])],
        ast.App Explode [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "str_ex1")), ast.Var (Short (mlit "v2"))], ast.Lit (ast.StrLit (mlit "Test"))]]])

/- HOL4: ml_translator_test_env_119 = write «str_ex3» str_ex3_v ml_translator_test_env_118 -/
def ml_translator_test_env_119 : sem_env v :=
  write (mlit "str_ex3") str_ex3_v ml_translator_test_env_118

/- HOL4: str_ex4_v =
  Closure (merge_env ml_translator_test_env_119 init_env) «v2»
    (App Opapp
       [App Opapp [Var (Short «map_1»); Fun «v1» (App (FromTo IntT CharT) [Var (Short «v1»)])];
        App Opapp [Var (Short «str_ex3»); Var (Short «v2»)]]) -/
def str_ex4_v : v :=
  Closure (merge_env ml_translator_test_env_119 init_env) (mlit "v2")
    (ast.App ast.Opapp
       [ast.App ast.Opapp [ast.Var (Short (mlit "map_1")), ast.Fun (mlit "v1") (ast.App (FromTo IntT CharT) [ast.Var (Short (mlit "v1"))])],
        ast.App ast.Opapp [ast.Var (Short (mlit "str_ex3")), ast.Var (Short (mlit "v2"))]])

/- HOL4: ml_translator_test_env_120 = write «str_ex4» str_ex4_v ml_translator_test_env_119 -/
def ml_translator_test_env_120 : sem_env v :=
  write (mlit "str_ex4") str_ex4_v ml_translator_test_env_119

/- HOL4: str_ex5_v =
  Closure (merge_env ml_translator_test_env_120 init_env) «v2»
    (If (App Equality [Var (Short «v2»); Lit (StrLit «Hello»)]) (Lit (StrLit «There!»))
       (App Implode
          [App Opapp
             [App Opapp [Var (Short «map_1»); Fun «v1» (App (FromTo IntT CharT) [Var (Short «v1»)])];
              App Opapp [Var (Short «str_ex3»); Var (Short «v2»)]]])) -/
def str_ex5_v : v :=
  Closure (merge_env ml_translator_test_env_120 init_env) (mlit "v2")
    (ast.If (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Lit (ast.StrLit (mlit "Hello"))]) (ast.Lit (ast.StrLit (mlit "There!")))
       (ast.App Implode
          [ast.App ast.Opapp
             [ast.App ast.Opapp [ast.Var (Short (mlit "map_1")), ast.Fun (mlit "v1") (ast.App (FromTo IntT CharT) [ast.Var (Short (mlit "v1"))])],
              ast.App ast.Opapp [ast.Var (Short (mlit "str_ex3")), ast.Var (Short (mlit "v2"))]]]))

/- HOL4: ml_translator_test_env_121 = write «str_ex5» str_ex5_v ml_translator_test_env_120 -/
def ml_translator_test_env_121 : sem_env v :=
  write (mlit "str_ex5") str_ex5_v ml_translator_test_env_120

/- HOL4: str_ex6_v =
  Closure (merge_env ml_translator_test_env_121 init_env) «v1»
    (Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Lit (StrLit «before»)]])
       (Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Lit (StrLit «div»)]])
          (Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Lit (StrLit «mod»)]])
             (Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Lit (StrLit «o»)]])
                (If (App Equality [Var (Short «v1»); Lit (StrLit «»)])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                   (App (Test Equal CharT) [App Strsub [Var (Short «v1»); Lit (IntLit 0)]; Lit (Char #" ")])))))) -/
def str_ex6_v : v :=
  Closure (merge_env ml_translator_test_env_121 init_env) (mlit "v1")
    (ast.Log Andalso (ast.App (Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v1")), ast.Lit (ast.StrLit (mlit "before"))]])
       (ast.Log Andalso (ast.App (Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v1")), ast.Lit (ast.StrLit (mlit "div"))]])
          (ast.Log Andalso (ast.App (Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v1")), ast.Lit (ast.StrLit (mlit "mod"))]])
             (ast.Log Andalso (ast.App (Arith ast.Not BoolT) [ast.App Equality [ast.Var (Short (mlit "v1")), ast.Lit (ast.StrLit (mlit "o"))]])
                (ast.If (ast.App Equality [ast.Var (Short (mlit "v1")), ast.Lit (ast.StrLit (mlit ""))])
                   (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])
                   (ast.App (ast.Test ast.Equal CharT) [ast.App Strsub [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 0)], ast.Lit (ast.Char (CHR 32))]))))))

/- HOL4: ml_translator_test_env_122 = write «str_ex6» str_ex6_v ml_translator_test_env_121 -/
def ml_translator_test_env_122 : sem_env v :=
  write (mlit "str_ex6") str_ex6_v ml_translator_test_env_121

/- HOL4: ml_translator_test_env_123 =
  write_cons «Long» (2,TypeStamp «Long» 29 1) (write_cons «Short» (1,TypeStamp «Short» 29 0) ml_translator_test_env_122) -/
def ml_translator_test_env_123 : sem_env v :=
  write_cons (mlit "Long") (2,TypeStamp (mlit "Long") 29 1) (write_cons (mlit "Short") (1,TypeStamp (mlit "Short") 29 0) ml_translator_test_env_122)

/- HOL4: id_to_string_v =
  Recclosure (merge_env ml_translator_test_env_123 init_env)
    [(«id_to_string»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «Short»)) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Short «Long»)) [Pvar «v3»; Pvar «v2»],
          App Strcat
            [Con (SOME (Short «::»))
               [Var (Short «v3»);
                Con (SOME (Short «::»))
                  [Lit (StrLit «.»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «id_to_string»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]])])]
    «id_to_string» -/
def id_to_string_v : v :=
  Recclosure (merge_env ml_translator_test_env_123 init_env)
    [((mlit "id_to_string"),(mlit "v4"),
      ast.Mat (ast.Var (Short (mlit "v4")))
        [(ast.Pcon (some (Short (mlit "Short"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1"))),
         (ast.Pcon (some (Short (mlit "Long"))) [ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2")],
          ast.App Strcat
            [ast.Con (some (Short (mlit "::")))
               [ast.Var (Short (mlit "v3")),
                ast.Con (some (Short (mlit "::")))
                  [ast.Lit (ast.StrLit (mlit ".")),
                   ast.Con (some (Short (mlit "::")))
                     [ast.App ast.Opapp [ast.Var (Short (mlit "id_to_string")), ast.Var (Short (mlit "v2"))], ast.Con (some (Short (mlit "[]"))) []]]]])])]
    (mlit "id_to_string")

/- HOL4: ml_translator_test_env_124 = write «id_to_string» id_to_string_v ml_translator_test_env_123 -/
def ml_translator_test_env_124 : sem_env v :=
  write (mlit "id_to_string") id_to_string_v ml_translator_test_env_123

/- HOL4: ml_translator_test_env_125 =
  write_cons «Float64» (1,TypeStamp «Float64» 30 5)
    (write_cons «Word64» (1,TypeStamp «Word64» 30 4)
       (write_cons «Word8» (1,TypeStamp «Word8» 30 3)
          (write_cons «Strlit» (1,TypeStamp «Strlit» 30 2)
             (write_cons «Char» (1,TypeStamp «Char» 30 1)
                (write_cons «Intlit» (1,TypeStamp «Intlit» 30 0) ml_translator_test_env_124))))) -/
def ml_translator_test_env_125 : sem_env v :=
  write_cons (mlit "Float64") (1,TypeStamp (mlit "Float64") 30 5)
    (write_cons (mlit "Word64") (1,TypeStamp (mlit "Word64") 30 4)
       (write_cons (mlit "Word8") (1,TypeStamp (mlit "Word8") 30 3)
          (write_cons (mlit "Strlit") (1,TypeStamp (mlit "Strlit") 30 2)
             (write_cons (mlit "Char") (1,TypeStamp (mlit "Char") 30 1)
                (write_cons (mlit "Intlit") (1,TypeStamp (mlit "Intlit") 30 0) ml_translator_test_env_124)))))

/- HOL4: take_v =
  Recclosure (merge_env ml_translator_test_env_125 init_env)
    [(«take»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»);
                   App Opapp
                     [App Opapp [Var (Short «take»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                      Var (Short «v1»)]]))]))] «take» -/
def take_v : v :=
  Recclosure (merge_env ml_translator_test_env_125 init_env)
    [((mlit "take"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v4")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)]) (ast.Con (some (Short (mlit "[]"))) [])
               (ast.Con (some (Short (mlit "::")))
                  [ast.Var (Short (mlit "v2")),
                   ast.App ast.Opapp
                     [ast.App ast.Opapp [ast.Var (Short (mlit "take")), ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]],
                      ast.Var (Short (mlit "v1"))]]))]))] (mlit "take")

/- HOL4: ml_translator_test_env_126 = write «take» take_v ml_translator_test_env_125 -/
def ml_translator_test_env_126 : sem_env v :=
  write (mlit "take") take_v ml_translator_test_env_125

/- HOL4: drop_v =
  Recclosure (merge_env ml_translator_test_env_126 init_env)
    [(«drop»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
               (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])
               (App Opapp
                  [App Opapp [Var (Short «drop»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                   Var (Short «v1»)]))]))] «drop» -/
def drop_v : v :=
  Recclosure (merge_env ml_translator_test_env_126 init_env)
    [((mlit "drop"),(mlit "v3"),
      ast.Fun (mlit "v4")
        (ast.Mat (ast.Var (Short (mlit "v4")))
           [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
            (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
             ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 0)])
               (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])
               (ast.App ast.Opapp
                  [ast.App ast.Opapp [ast.Var (Short (mlit "drop")), ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]],
                   ast.Var (Short (mlit "v1"))]))]))] (mlit "drop")

/- HOL4: ml_translator_test_env_127 = write «drop» drop_v ml_translator_test_env_126 -/
def ml_translator_test_env_127 : sem_env v :=
  write (mlit "drop") drop_v ml_translator_test_env_126

/- HOL4: chop_str_v =
  Recclosure (merge_env ml_translator_test_env_127 init_env)
    [(«chop_str»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [Con (SOME (Short «Strlit»))
               [App Implode
                  [App Opapp
                     [App Opapp [Var (Short «take»); Lit (IntLit 5)];
                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]];
             App Opapp
               [Var (Short «chop_str»);
                App Opapp
                  [App Opapp [Var (Short «drop»); Lit (IntLit 5)];
                   Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]])])] «chop_str» -/
def chop_str_v : v :=
  Recclosure (merge_env ml_translator_test_env_127 init_env)
    [((mlit "chop_str"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Con (some (Short (mlit "[]"))) []),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.Con (some (Short (mlit "::")))
            [ast.Con (some (Short (mlit "Strlit")))
               [ast.App Implode
                  [ast.App ast.Opapp
                     [ast.App ast.Opapp [ast.Var (Short (mlit "take")), ast.Lit (ast.IntLit 5)],
                      ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]],
             ast.App ast.Opapp
               [ast.Var (Short (mlit "chop_str")),
                ast.App ast.Opapp
                  [ast.App ast.Opapp [ast.Var (Short (mlit "drop")), ast.Lit (ast.IntLit 5)],
                   ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]]]])])] (mlit "chop_str")

/- HOL4: ml_translator_test_env_128 = write «chop_str» chop_str_v ml_translator_test_env_127 -/
def ml_translator_test_env_128 : sem_env v :=
  write (mlit "chop_str") chop_str_v ml_translator_test_env_127

/- HOL4: foo_sub_v =
  Closure (merge_env ml_translator_test_env_128 init_env) «v1»
    (Fun «v2» (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v2»)])) -/
def foo_sub_v : v :=
  Closure (merge_env ml_translator_test_env_128 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))

/- HOL4: ml_translator_test_env_129 = write «foo_sub» foo_sub_v ml_translator_test_env_128 -/
def ml_translator_test_env_129 : sem_env v :=
  write (mlit "foo_sub") foo_sub_v ml_translator_test_env_128

/- HOL4: foo_sub_1_v =
  Closure (merge_env ml_translator_test_env_129 init_env) «v1»
    (Fun «v2»
       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v2»)])
          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»))))) -/
def foo_sub_1_v : v :=
  Closure (merge_env ml_translator_test_env_129 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.Let (some (mlit "k")) (ast.App (Arith ast.Sub IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))])
          (ast.If (ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Var (Short (mlit "k")), ast.Lit (ast.IntLit 0)]) (ast.Lit (ast.IntLit 0)) (ast.Var (Short (mlit "k"))))))

/- HOL4: ml_translator_test_env_130 = write «foo_sub_1» foo_sub_1_v ml_translator_test_env_129 -/
def ml_translator_test_env_130 : sem_env v :=
  write (mlit "foo_sub_1") foo_sub_1_v ml_translator_test_env_129

/- HOL4: char_at_v =
  Closure (merge_env ml_translator_test_env_130 init_env) «v2»
    (Fun «v1» (App Strsub [Var (Short «v2»); Var (Short «v1»)])) -/
def char_at_v : v :=
  Closure (merge_env ml_translator_test_env_130 init_env) (mlit "v2")
    (ast.Fun (mlit "v1") (ast.App Strsub [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))

/- HOL4: ml_translator_test_env_131 = write «char_at» char_at_v ml_translator_test_env_130 -/
def ml_translator_test_env_131 : sem_env v :=
  write (mlit "char_at") char_at_v ml_translator_test_env_130

/- HOL4: char_at_unsafe_v =
  Closure (merge_env ml_translator_test_env_131 init_env) «v2»
    (Fun «v1» (App Strsub_unsafe [Var (Short «v2»); Var (Short «v1»)])) -/
def char_at_unsafe_v : v :=
  Closure (merge_env ml_translator_test_env_131 init_env) (mlit "v2")
    (ast.Fun (mlit "v1") (ast.App Strsub_unsafe [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))

/- HOL4: ml_translator_test_env_132 = write «char_at_unsafe» char_at_unsafe_v ml_translator_test_env_131 -/
def ml_translator_test_env_132 : sem_env v :=
  write (mlit "char_at_unsafe") char_at_unsafe_v ml_translator_test_env_131

/- HOL4: count_char_v =
  Recclosure (merge_env ml_translator_test_env_132 init_env)
    [(«count_char»,«v1»,
      Fun «v3»
        (Fun «v2»
           (If (App (Test (Compare Lt) IntT) [Var (Short «v2»); App Strlen [Var (Short «v3»)]])
              (App (Arith Add IntT)
                 [If (App (Test Equal CharT) [App Strsub_unsafe [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])
                    (Lit (IntLit 1)) (Lit (IntLit 0));
                  App Opapp
                    [App Opapp [App Opapp [Var (Short «count_char»); Var (Short «v1»)]; Var (Short «v3»)];
                     App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]]]) (Lit (IntLit 0)))))] «count_char» -/
def count_char_v : v :=
  Recclosure (merge_env ml_translator_test_env_132 init_env)
    [((mlit "count_char"),(mlit "v1"),
      ast.Fun (mlit "v3")
        (ast.Fun (mlit "v2")
           (ast.If (ast.App (ast.Test (ast.Compare Lt) IntT) [ast.Var (Short (mlit "v2")), ast.App Strlen [ast.Var (Short (mlit "v3"))]])
              (ast.App (Arith ast.Add IntT)
                 [ast.If (ast.App (ast.Test ast.Equal CharT) [ast.App Strsub_unsafe [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])
                    (ast.Lit (ast.IntLit 1)) (ast.Lit (ast.IntLit 0)),
                  ast.App ast.Opapp
                    [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "count_char")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v3"))],
                     ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]]]) (ast.Lit (ast.IntLit 0)))))] (mlit "count_char")

/- HOL4: ml_translator_test_env_133 = write «count_char» count_char_v ml_translator_test_env_132 -/
def ml_translator_test_env_133 : sem_env v :=
  write (mlit "count_char") count_char_v ml_translator_test_env_132

/- HOL4: smallnum_div_test_v =
  Closure (merge_env ml_translator_test_env_133 init_env) «v1»
    (Fun «v2» (App (UnsafeIndexArith (Div RoundDown)) [Var (Short «v1»); Var (Short «v2»)])) -/
def smallnum_div_test_v : v :=
  Closure (merge_env ml_translator_test_env_133 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.App (UnsafeIndexArith (ast.Div RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))

/- HOL4: ml_translator_test_env_134 = write «smallnum_div_test» smallnum_div_test_v ml_translator_test_env_133 -/
def ml_translator_test_env_134 : sem_env v :=
  write (mlit "smallnum_div_test") smallnum_div_test_v ml_translator_test_env_133

/- HOL4: smallint_div_test_v =
  Closure (merge_env ml_translator_test_env_134 init_env) «v1»
    (Fun «v2» (App (UnsafeIndexArith (Div RoundDown)) [Var (Short «v1»); Var (Short «v2»)])) -/
def smallint_div_test_v : v :=
  Closure (merge_env ml_translator_test_env_134 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.App (UnsafeIndexArith (ast.Div RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))

/- HOL4: ml_translator_test_env_135 = write «smallint_div_test» smallint_div_test_v ml_translator_test_env_134 -/
def ml_translator_test_env_135 : sem_env v :=
  write (mlit "smallint_div_test") smallint_div_test_v ml_translator_test_env_134

/- HOL4: smallnum_add_vec_test_v =
  Closure (merge_env ml_translator_test_env_135 init_env) «v2»
    (Fun «v3» (Fun «v1» (App (UnsafeIndexArith Add) [Var (Short «v2»); Var (Short «v3»); Var (Short «v1»)]))) -/
def smallnum_add_vec_test_v : v :=
  Closure (merge_env ml_translator_test_env_135 init_env) (mlit "v2")
    (ast.Fun (mlit "v3") (ast.Fun (mlit "v1") (ast.App (UnsafeIndexArith ast.Add) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))])))

/- HOL4: ml_translator_test_env_136 = write «smallnum_add_vec_test» smallnum_add_vec_test_v ml_translator_test_env_135 -/
def ml_translator_test_env_136 : sem_env v :=
  write (mlit "smallnum_add_vec_test") smallnum_add_vec_test_v ml_translator_test_env_135

/- HOL4: smallint_lt_vec_test_v =
  Closure (merge_env ml_translator_test_env_136 init_env) «v2»
    (Fun «v3» (Fun «v1» (App (UnsafeIndexTest (Compare Lt)) [Var (Short «v2»); Var (Short «v3»); Var (Short «v1»)]))) -/
def smallint_lt_vec_test_v : v :=
  Closure (merge_env ml_translator_test_env_136 init_env) (mlit "v2")
    (ast.Fun (mlit "v3") (ast.Fun (mlit "v1") (ast.App (UnsafeIndexTest (ast.Compare Lt)) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))])))

/- HOL4: ml_translator_test_env_137 = write «smallint_lt_vec_test» smallint_lt_vec_test_v ml_translator_test_env_136 -/
def ml_translator_test_env_137 : sem_env v :=
  write (mlit "smallint_lt_vec_test") smallint_lt_vec_test_v ml_translator_test_env_136

/- HOL4: smallnum_sub_pre_test_v =
  Closure (merge_env ml_translator_test_env_137 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con NONE
             [App (UnsafeIndexArith Sub) [Var (Short «v1»); Var (Short «v2»)];
              App (UnsafeIndexArith Sub) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]]))) -/
def smallnum_sub_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_137 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.Fun (mlit "v3")
          (ast.Con none
             [ast.App (UnsafeIndexArith ast.Sub) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))],
              ast.App (UnsafeIndexArith ast.Sub) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])))

/- HOL4: ml_translator_test_env_138 = write «smallnum_sub_pre_test» smallnum_sub_pre_test_v ml_translator_test_env_137 -/
def ml_translator_test_env_138 : sem_env v :=
  write (mlit "smallnum_sub_pre_test") smallnum_sub_pre_test_v ml_translator_test_env_137

/- HOL4: smallnum_div_pre_test_v =
  Closure (merge_env ml_translator_test_env_138 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con NONE
             [App (UnsafeIndexArith (Div RoundDown)) [Var (Short «v1»); Var (Short «v2»)];
              App (UnsafeIndexArith (Div RoundDown)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]]))) -/
def smallnum_div_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_138 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.Fun (mlit "v3")
          (ast.Con none
             [ast.App (UnsafeIndexArith (ast.Div RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))],
              ast.App (UnsafeIndexArith (ast.Div RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])))

/- HOL4: ml_translator_test_env_139 = write «smallnum_div_pre_test» smallnum_div_pre_test_v ml_translator_test_env_138 -/
def ml_translator_test_env_139 : sem_env v :=
  write (mlit "smallnum_div_pre_test") smallnum_div_pre_test_v ml_translator_test_env_138

/- HOL4: smallnum_mod_pre_test_v =
  Closure (merge_env ml_translator_test_env_139 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con NONE
             [App (UnsafeIndexArith (Mod RoundDown)) [Var (Short «v1»); Var (Short «v2»)];
              App (UnsafeIndexArith (Mod RoundDown)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]]))) -/
def smallnum_mod_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_139 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.Fun (mlit "v3")
          (ast.Con none
             [ast.App (UnsafeIndexArith (ast.Mod RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))],
              ast.App (UnsafeIndexArith (ast.Mod RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])))

/- HOL4: ml_translator_test_env_140 = write «smallnum_mod_pre_test» smallnum_mod_pre_test_v ml_translator_test_env_139 -/
def ml_translator_test_env_140 : sem_env v :=
  write (mlit "smallnum_mod_pre_test") smallnum_mod_pre_test_v ml_translator_test_env_139

/- HOL4: smallint_div_pre_test_v =
  Closure (merge_env ml_translator_test_env_140 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con NONE
             [App (UnsafeIndexArith (Div RoundDown)) [Var (Short «v1»); Var (Short «v2»)];
              App (UnsafeIndexArith (Div RoundDown)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]]))) -/
def smallint_div_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_140 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.Fun (mlit "v3")
          (ast.Con none
             [ast.App (UnsafeIndexArith (ast.Div RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))],
              ast.App (UnsafeIndexArith (ast.Div RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])))

/- HOL4: ml_translator_test_env_141 = write «smallint_div_pre_test» smallint_div_pre_test_v ml_translator_test_env_140 -/
def ml_translator_test_env_141 : sem_env v :=
  write (mlit "smallint_div_pre_test") smallint_div_pre_test_v ml_translator_test_env_140

/- HOL4: smallint_mod_pre_test_v =
  Closure (merge_env ml_translator_test_env_141 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con NONE
             [App (UnsafeIndexArith (Mod RoundDown)) [Var (Short «v1»); Var (Short «v2»)];
              App (UnsafeIndexArith (Mod RoundDown)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]]))) -/
def smallint_mod_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_141 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.Fun (mlit "v3")
          (ast.Con none
             [ast.App (UnsafeIndexArith (ast.Mod RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))],
              ast.App (UnsafeIndexArith (ast.Mod RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]])))

/- HOL4: ml_translator_test_env_142 = write «smallint_mod_pre_test» smallint_mod_pre_test_v ml_translator_test_env_141 -/
def ml_translator_test_env_142 : sem_env v :=
  write (mlit "smallint_mod_pre_test") smallint_mod_pre_test_v ml_translator_test_env_141

/- HOL4: smallnum_sub_str_pre_test_v =
  Closure (merge_env ml_translator_test_env_142 init_env) «v1»
    (Fun «v2» (Fun «v3» (App (UnsafeIndexArith Sub) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]))) -/
def smallnum_sub_str_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_142 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (UnsafeIndexArith ast.Sub) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))])))

/- HOL4: ml_translator_test_env_143 = write «smallnum_sub_str_pre_test» smallnum_sub_str_pre_test_v ml_translator_test_env_142 -/
def ml_translator_test_env_143 : sem_env v :=
  write (mlit "smallnum_sub_str_pre_test") smallnum_sub_str_pre_test_v ml_translator_test_env_142

/- HOL4: smallnum_div_str_pre_test_v =
  Closure (merge_env ml_translator_test_env_143 init_env) «v1»
    (Fun «v2» (Fun «v3» (App (UnsafeIndexArith (Div RoundDown)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]))) -/
def smallnum_div_str_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_143 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (UnsafeIndexArith (ast.Div RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))])))

/- HOL4: ml_translator_test_env_144 = write «smallnum_div_str_pre_test» smallnum_div_str_pre_test_v ml_translator_test_env_143 -/
def ml_translator_test_env_144 : sem_env v :=
  write (mlit "smallnum_div_str_pre_test") smallnum_div_str_pre_test_v ml_translator_test_env_143

/- HOL4: smallnum_mod_str_pre_test_v =
  Closure (merge_env ml_translator_test_env_144 init_env) «v1»
    (Fun «v2» (Fun «v3» (App (UnsafeIndexArith (Mod RoundDown)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]))) -/
def smallnum_mod_str_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_144 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (UnsafeIndexArith (ast.Mod RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))])))

/- HOL4: ml_translator_test_env_145 = write «smallnum_mod_str_pre_test» smallnum_mod_str_pre_test_v ml_translator_test_env_144 -/
def ml_translator_test_env_145 : sem_env v :=
  write (mlit "smallnum_mod_str_pre_test") smallnum_mod_str_pre_test_v ml_translator_test_env_144

/- HOL4: smallint_div_str_pre_test_v =
  Closure (merge_env ml_translator_test_env_145 init_env) «v1»
    (Fun «v2» (Fun «v3» (App (UnsafeIndexArith (Div RoundDown)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]))) -/
def smallint_div_str_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_145 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (UnsafeIndexArith (ast.Div RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))])))

/- HOL4: ml_translator_test_env_146 = write «smallint_div_str_pre_test» smallint_div_str_pre_test_v ml_translator_test_env_145 -/
def ml_translator_test_env_146 : sem_env v :=
  write (mlit "smallint_div_str_pre_test") smallint_div_str_pre_test_v ml_translator_test_env_145

/- HOL4: smallint_mod_str_pre_test_v =
  Closure (merge_env ml_translator_test_env_146 init_env) «v1»
    (Fun «v2» (Fun «v3» (App (UnsafeIndexArith (Mod RoundDown)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]))) -/
def smallint_mod_str_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_146 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (UnsafeIndexArith (ast.Mod RoundDown)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))])))

/- HOL4: ml_translator_test_env_147 = write «smallint_mod_str_pre_test» smallint_mod_str_pre_test_v ml_translator_test_env_146 -/
def ml_translator_test_env_147 : sem_env v :=
  write (mlit "smallint_mod_str_pre_test") smallint_mod_str_pre_test_v ml_translator_test_env_146

/- HOL4: smallint_lt_str_pre_test_v =
  Closure (merge_env ml_translator_test_env_147 init_env) «v1»
    (Fun «v2» (Fun «v3» (App (UnsafeIndexTest (Compare Lt)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)]))) -/
def smallint_lt_str_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_147 init_env) (mlit "v1")
    (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (UnsafeIndexTest (ast.Compare Lt)) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))])))

/- HOL4: ml_translator_test_env_148 = write «smallint_lt_str_pre_test» smallint_lt_str_pre_test_v ml_translator_test_env_147 -/
def ml_translator_test_env_148 : sem_env v :=
  write (mlit "smallint_lt_str_pre_test") smallint_lt_str_pre_test_v ml_translator_test_env_147

/- HOL4: ptr_eq_fast_eq_v =
  Closure (merge_env ml_translator_test_env_148 init_env) «v1»
    (Fun «v2»
       (If (App PtrEq [Var (Short «v1»); Var (Short «v2»)])
          (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
          (App Equality [Var (Short «v1»); Var (Short «v2»)]))) -/
def ptr_eq_fast_eq_v : v :=
  Closure (merge_env ml_translator_test_env_148 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.If (ast.App PtrEq [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))])
          (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])
          (ast.App Equality [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))])))

/- HOL4: ml_translator_test_env_149 = write «ptr_eq_fast_eq» ptr_eq_fast_eq_v ml_translator_test_env_148 -/
def ml_translator_test_env_149 : sem_env v :=
  write (mlit "ptr_eq_fast_eq") ptr_eq_fast_eq_v ml_translator_test_env_148

/- HOL4: ptr_eq_pre_test_v =
  Closure (merge_env ml_translator_test_env_149 init_env) «v1»
    (Fun «v2»
       (If (App PtrEq [Var (Short «v1»); Var (Short «v2»)]) (Var (Short «v1»))
          (App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]))) -/
def ptr_eq_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_149 init_env) (mlit "v1")
    (ast.Fun (mlit "v2")
       (ast.If (ast.App PtrEq [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1")))
          (ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)])))

/- HOL4: ml_translator_test_env_150 = write «ptr_eq_pre_test» ptr_eq_pre_test_v ml_translator_test_env_149 -/
def ml_translator_test_env_150 : sem_env v :=
  write (mlit "ptr_eq_pre_test") ptr_eq_pre_test_v ml_translator_test_env_149

/- HOL4: ml_translator_test_env_151 =
  write_cons «W64» (0,TypeStamp «W64» 31 1) (write_cons «W8» (0,TypeStamp «W8» 31 0) ml_translator_test_env_150) -/
def ml_translator_test_env_151 : sem_env v :=
  write_cons (mlit "W64") (0,TypeStamp (mlit "W64") 31 1) (write_cons (mlit "W8") (0,TypeStamp (mlit "W8") 31 0) ml_translator_test_env_150)

/- HOL4: ml_translator_test_env_152 =
  write_cons «Float64t» (0,TypeStamp «Float64t» 32 5)
    (write_cons «Wordt» (1,TypeStamp «Wordt» 32 4)
       (write_cons «Strt» (0,TypeStamp «Strt» 32 3)
          (write_cons «Chart» (0,TypeStamp «Chart» 32 2)
             (write_cons «Intt» (0,TypeStamp «Intt» 32 1)
                (write_cons «Boolt» (0,TypeStamp «Boolt» 32 0) ml_translator_test_env_151))))) -/
def ml_translator_test_env_152 : sem_env v :=
  write_cons (mlit "Float64t") (0,TypeStamp (mlit "Float64t") 32 5)
    (write_cons (mlit "Wordt") (1,TypeStamp (mlit "Wordt") 32 4)
       (write_cons (mlit "Strt") (0,TypeStamp (mlit "Strt") 32 3)
          (write_cons (mlit "Chart") (0,TypeStamp (mlit "Chart") 32 2)
             (write_cons (mlit "Intt") (0,TypeStamp (mlit "Intt") 32 1)
                (write_cons (mlit "Boolt") (0,TypeStamp (mlit "Boolt") 32 0) ml_translator_test_env_151)))))

/- HOL4: ml_translator_test_env_153 =
  write_cons «Lista» (1,TypeStamp «Lista» 33 4)
    (write_cons «Tuplea» (1,TypeStamp «Tuplea» 33 3)
       (write_cons «Consa» (1,TypeStamp «Consa» 33 2)
          (write_cons «Prima» (1,TypeStamp «Prima» 33 1)
             (write_cons «Anya» (0,TypeStamp «Anya» 33 0) ml_translator_test_env_152)))) -/
def ml_translator_test_env_153 : sem_env v :=
  write_cons (mlit "Lista") (1,TypeStamp (mlit "Lista") 33 4)
    (write_cons (mlit "Tuplea") (1,TypeStamp (mlit "Tuplea") 33 3)
       (write_cons (mlit "Consa") (1,TypeStamp (mlit "Consa") 33 2)
          (write_cons (mlit "Prima") (1,TypeStamp (mlit "Prima") 33 1)
             (write_cons (mlit "Anya") (0,TypeStamp (mlit "Anya") 33 0) ml_translator_test_env_152))))

/- HOL4: length_v =
  Recclosure (merge_env ml_translator_test_env_153 init_env)
    [(«length»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT) [App Opapp [Var (Short «length»); Var (Short «v1»)]; Lit (IntLit 1)])])] «length» -/
def length_v : v :=
  Recclosure (merge_env ml_translator_test_env_153 init_env)
    [((mlit "length"),(mlit "v3"),
      ast.Mat (ast.Var (Short (mlit "v3")))
        [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)),
         (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],
          ast.App (Arith ast.Add IntT) [ast.App ast.Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 1)])])] (mlit "length")

/- HOL4: ml_translator_test_env_154 = write «length» length_v ml_translator_test_env_153 -/
def ml_translator_test_env_154 : sem_env v :=
  write (mlit "length") length_v ml_translator_test_env_153

/- HOL4: assert_shape_test_v =
  Closure (merge_env ml_translator_test_env_154 init_env) «v1»
    (App Opapp [Var (Short «length»); Assert (Var (Short «v1»)) (ListA (TupleA [PrimA StrT; PrimA IntT]))]) -/
def assert_shape_test_v : v :=
  Closure (merge_env ml_translator_test_env_154 init_env) (mlit "v1")
    (ast.App ast.Opapp [ast.Var (Short (mlit "length")), ast.Assert (ast.Var (Short (mlit "v1"))) (ListA (TupleA [PrimA StrT, PrimA IntT]))])

/- HOL4: ml_translator_test_env_155 = write «assert_shape_test» assert_shape_test_v ml_translator_test_env_154 -/
def ml_translator_test_env_155 : sem_env v :=
  write (mlit "assert_shape_test") assert_shape_test_v ml_translator_test_env_154

/- HOL4: ml_translator_test_env_156 =
  write_cons «Shapetestb» (2,TypeStamp «Shapetestb» 34 1)
    (write_cons «Shapetesta» (1,TypeStamp «Shapetesta» 34 0) ml_translator_test_env_155) -/
def ml_translator_test_env_156 : sem_env v :=
  write_cons (mlit "Shapetestb") (2,TypeStamp (mlit "Shapetestb") 34 1)
    (write_cons (mlit "Shapetesta") (1,TypeStamp (mlit "Shapetesta") 34 0) ml_translator_test_env_155)

/- HOL4: assert_cons_test_v =
  Closure (merge_env ml_translator_test_env_156 init_env) «v1» (Assert (Var (Short «v1»)) (ConsA (Short «Shapetesta»))) -/
def assert_cons_test_v : v :=
  Closure (merge_env ml_translator_test_env_156 init_env) (mlit "v1") (ast.Assert (ast.Var (Short (mlit "v1"))) (ConsA (Short (mlit "Shapetesta"))))

/- HOL4: ml_translator_test_env_157 = write «assert_cons_test» assert_cons_test_v ml_translator_test_env_156 -/
def ml_translator_test_env_157 : sem_env v :=
  write (mlit "assert_cons_test") assert_cons_test_v ml_translator_test_env_156

/- HOL4: assert_cons_list_test_v =
  Closure (merge_env ml_translator_test_env_157 init_env) «v1»
    (App Opapp [Var (Short «length»); Assert (Var (Short «v1»)) (ListA (ConsA (Short «Shapetestb»)))]) -/
def assert_cons_list_test_v : v :=
  Closure (merge_env ml_translator_test_env_157 init_env) (mlit "v1")
    (ast.App ast.Opapp [ast.Var (Short (mlit "length")), ast.Assert (ast.Var (Short (mlit "v1"))) (ListA (ConsA (Short (mlit "Shapetestb"))))])

/- HOL4: ml_translator_test_env_158 = write «assert_cons_list_test» assert_cons_list_test_v ml_translator_test_env_157 -/
def ml_translator_test_env_158 : sem_env v :=
  write (mlit "assert_cons_list_test") assert_cons_list_test_v ml_translator_test_env_157

/- HOL4: ptr_eq_pair_fast_v =
  Closure (merge_env ml_translator_test_env_158 init_env) «v2»
    (Fun «v4»
       (Fun «v1»
          (Fun «v3»
             (If
                (Log Andalso (App PtrEq [Var (Short «v2»); Var (Short «v4»)])
                   (App PtrEq
                      [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)];
                       App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))
                (Con NONE [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]])
                (Con NONE [Var (Short «v4»); App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]))))) -/
def ptr_eq_pair_fast_v : v :=
  Closure (merge_env ml_translator_test_env_158 init_env) (mlit "v2")
    (ast.Fun (mlit "v4")
       (ast.Fun (mlit "v1")
          (ast.Fun (mlit "v3")
             (ast.If
                (ast.Log Andalso (ast.App PtrEq [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v4"))])
                   (ast.App PtrEq
                      [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)],
                       ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]))
                (ast.Con none [ast.Var (Short (mlit "v2")), ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Lit (ast.IntLit 1)]])
                (ast.Con none [ast.Var (Short (mlit "v4")), ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]])))))

/- HOL4: ml_translator_test_env_159 = write «ptr_eq_pair_fast» ptr_eq_pair_fast_v ml_translator_test_env_158 -/
def ml_translator_test_env_159 : sem_env v :=
  write (mlit "ptr_eq_pair_fast") ptr_eq_pair_fast_v ml_translator_test_env_158

/- HOL4: ptr_eq_guard_fast_v =
  Closure (merge_env ml_translator_test_env_159 init_env) «v2»
    (Fun «v3»
       (Fun «v1»
          (If (Log Andalso (App PtrEq [Var (Short «v2»); Var (Short «v3»)]) (Var (Short «v1»)))
             (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
             (Log Andalso (App Equality [Var (Short «v2»); Var (Short «v3»)]) (Var (Short «v1»)))))) -/
def ptr_eq_guard_fast_v : v :=
  Closure (merge_env ml_translator_test_env_159 init_env) (mlit "v2")
    (ast.Fun (mlit "v3")
       (ast.Fun (mlit "v1")
          (ast.If (ast.Log Andalso (ast.App PtrEq [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.Var (Short (mlit "v1"))))
             (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])
             (ast.Log Andalso (ast.App Equality [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))]) (ast.Var (Short (mlit "v1")))))))

/- HOL4: ml_translator_test_env_160 = write «ptr_eq_guard_fast» ptr_eq_guard_fast_v ml_translator_test_env_159 -/
def ml_translator_test_env_160 : sem_env v :=
  write (mlit "ptr_eq_guard_fast") ptr_eq_guard_fast_v ml_translator_test_env_159

/- HOL4: ptr_eq_many_guard_fast_v =
  Closure (merge_env ml_translator_test_env_160 init_env) «v5»
    (Fun «v6»
       (Fun «v7»
          (Fun «v4»
             (Fun «v2»
                (Fun «v1»
                   (Fun «v3»
                      (If
                         (Log Andalso (App PtrEq [Var (Short «v5»); Var (Short «v6»)])
                            (Log Andalso (App PtrEq [Var (Short «v7»); Var (Short «v4»)])
                               (Log Andalso (App PtrEq [Var (Short «v2»); Var (Short «v1»)]) (Var (Short «v3»)))))
                         (Con NONE [Var (Short «v5»); Con NONE [Var (Short «v7»); Var (Short «v2»)]])
                         (Con NONE [Var (Short «v6»); Con NONE [Var (Short «v4»); Var (Short «v1»)]])))))))) -/
def ptr_eq_many_guard_fast_v : v :=
  Closure (merge_env ml_translator_test_env_160 init_env) (mlit "v5")
    (ast.Fun (mlit "v6")
       (ast.Fun (mlit "v7")
          (ast.Fun (mlit "v4")
             (ast.Fun (mlit "v2")
                (ast.Fun (mlit "v1")
                   (ast.Fun (mlit "v3")
                      (ast.If
                         (ast.Log Andalso (ast.App PtrEq [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v6"))])
                            (ast.Log Andalso (ast.App PtrEq [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v4"))])
                               (ast.Log Andalso (ast.App PtrEq [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]) (ast.Var (Short (mlit "v3"))))))
                         (ast.Con none [ast.Var (Short (mlit "v5")), ast.Con none [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v2"))]])
                         (ast.Con none [ast.Var (Short (mlit "v6")), ast.Con none [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v1"))]]))))))))

/- HOL4: ml_translator_test_env_161 = write «ptr_eq_many_guard_fast» ptr_eq_many_guard_fast_v ml_translator_test_env_160 -/
def ml_translator_test_env_161 : sem_env v :=
  write (mlit "ptr_eq_many_guard_fast") ptr_eq_many_guard_fast_v ml_translator_test_env_160

/- HOL4: ptr_eq_grouped_guard_fast_v =
  Closure (merge_env ml_translator_test_env_161 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (Fun «v3»
             (Fun «v2»
                (Fun «v1»
                   (If
                      (Log Andalso
                         (Log Andalso (App PtrEq [Var (Short «v4»); Var (Short «v5»)])
                            (App PtrEq [Var (Short «v6»); Var (Short «v3»)]))
                         (Log Andalso (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v1»)])
                            (App (Test (Compare Leq) IntT) [Var (Short «v1»); Var (Short «v2»)])))
                      (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                      (Log Andalso (App (Test Equal IntT) [Var (Short «v4»); Var (Short «v5»)])
                         (Log Andalso (App (Test Equal IntT) [Var (Short «v6»); Var (Short «v3»)])
                            (Log Andalso (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v1»)])
                               (App (Test (Compare Leq) IntT) [Var (Short «v1»); Var (Short «v2»)])))))))))) -/
def ptr_eq_grouped_guard_fast_v : v :=
  Closure (merge_env ml_translator_test_env_161 init_env) (mlit "v4")
    (ast.Fun (mlit "v5")
       (ast.Fun (mlit "v6")
          (ast.Fun (mlit "v3")
             (ast.Fun (mlit "v2")
                (ast.Fun (mlit "v1")
                   (ast.If
                      (ast.Log Andalso
                         (ast.Log Andalso (ast.App PtrEq [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))])
                            (ast.App PtrEq [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v3"))]))
                         (ast.Log Andalso (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])
                            (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))])))
                      (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Lit (ast.IntLit 0), ast.Lit (ast.IntLit 0)])
                      (ast.Log Andalso (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v5"))])
                         (ast.Log Andalso (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v3"))])
                            (ast.Log Andalso (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])
                               (ast.App (ast.Test (ast.Compare Leq) IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))))))))))

/- HOL4: ml_translator_test_env_162 = write «ptr_eq_grouped_guard_fast» ptr_eq_grouped_guard_fast_v ml_translator_test_env_161 -/
def ml_translator_test_env_162 : sem_env v :=
  write (mlit "ptr_eq_grouped_guard_fast") ptr_eq_grouped_guard_fast_v ml_translator_test_env_161

/- HOL4: ptr_eq_conj_pre_test_v =
  Closure (merge_env ml_translator_test_env_162 init_env) «v3»
    (Fun «v4»
       (Fun «v5»
          (Fun «v2»
             (Fun «v1»
                (If
                   (Log Andalso (App PtrEq [Var (Short «v3»); Var (Short «v4»)])
                      (Log Andalso (App PtrEq [Var (Short «v5»); Var (Short «v2»)]) (Var (Short «v1»))))
                   (Var (Short «v3»)) (App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)])))))) -/
def ptr_eq_conj_pre_test_v : v :=
  Closure (merge_env ml_translator_test_env_162 init_env) (mlit "v3")
    (ast.Fun (mlit "v4")
       (ast.Fun (mlit "v5")
          (ast.Fun (mlit "v2")
             (ast.Fun (mlit "v1")
                (ast.If
                   (ast.Log Andalso (ast.App PtrEq [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v4"))])
                      (ast.Log Andalso (ast.App PtrEq [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1")))))
                   (ast.Var (Short (mlit "v3"))) (ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]))))))

/- HOL4: ml_translator_test_env_163 = write «ptr_eq_conj_pre_test» ptr_eq_conj_pre_test_v ml_translator_test_env_162 -/
def ml_translator_test_env_163 : sem_env v :=
  write (mlit "ptr_eq_conj_pre_test") ptr_eq_conj_pre_test_v ml_translator_test_env_162

/- HOL4: ∀ffi po.
    ml_translator_test_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_0 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 5, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_10 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 16; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := foo1_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_10 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 16, next_exn_stamp := 4, ptr_eq_oracle := foo1_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_11 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 16; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_11 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 16, next_exn_stamp := 4, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_12 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 17; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_12 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 17, next_exn_stamp := 4, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_13 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 18; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_13 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 18, next_exn_stamp := 4, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_14 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 19; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_14 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 19, next_exn_stamp := 4, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_15 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 19; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_15 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 19, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_16 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 20; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_16 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 20, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_17 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 21; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_17 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 21, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_18 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 22; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_18 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 22, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_19 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 23; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_19 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 23, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 7; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_1 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 7, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_20 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 24; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_20 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 24, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_21 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 25; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_21 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 25, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_22 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 26; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_22 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 26, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_23 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 27; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_23 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 27, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_24 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 28; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_24 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 28, next_exn_stamp := 5, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_25 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 28; next_exn_stamp := 6; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_25 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 28, next_exn_stamp := 6, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_26 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 28; next_exn_stamp := 7; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_26 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 28, next_exn_stamp := 7, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_27 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 28; next_exn_stamp := 8; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_27 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 28, next_exn_stamp := 8, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_28 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 28; next_exn_stamp := 9; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_28 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 28, next_exn_stamp := 9, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_29 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 28; next_exn_stamp := 10; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_29 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 28, next_exn_stamp := 10, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 8; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_2 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 8, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_30 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 28; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_30 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 28, next_exn_stamp := 11, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_31 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 29; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_31 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 29, next_exn_stamp := 11, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_32 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 30; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_32 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 30, next_exn_stamp := 11, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_33 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 31; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_33 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 31, next_exn_stamp := 11, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_34 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 32; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_34 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 32, next_exn_stamp := 11, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_35 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 33; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_35 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 33, next_exn_stamp := 11, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_36 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 34; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_36 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 34, next_exn_stamp := 11, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_37 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 35; next_exn_stamp := 11; eval_state := NONE;
      ptr_eq_oracle := foo2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_37 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 35, next_exn_stamp := 11, ptr_eq_oracle := foo2_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 9; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_3 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 9, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_4 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 10; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_4 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 10, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_5 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 13; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_5 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 13, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_6 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 14; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_6 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 14, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_7 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 15; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_7 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 15, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_8 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 16; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_8 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 16, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st_9 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 16; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := bar_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st_9 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 16, next_exn_stamp := 4, ptr_eq_oracle := bar_po x.2}
/- HOL4: ∀ffi po.
    ml_translator_test_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_translator_test_st {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}

mutual
/- HOL4: Datatype:
  induction_tree = IndTip 'a
                 | IndBranch induction_tree induction_tree
                 | IndLink (induction_aux option);
  induction_aux = IndAuxTip
                | IndAuxBranch induction_aux induction_aux
                | IndAux induction_tree -/
inductive induction_tree (α : Type) where
  | IndTip : α → induction_tree α
  | IndBranch : induction_tree α → induction_tree α → induction_tree α
  | IndLink : Option (induction_aux α) → induction_tree α
/- HOL4: Datatype:
  induction_tree = IndTip 'a
                 | IndBranch induction_tree induction_tree
                 | IndLink (induction_aux option);
  induction_aux = IndAuxTip
                | IndAuxBranch induction_aux induction_aux
                | IndAux induction_tree -/
inductive induction_aux (α : Type) where
  | IndAuxTip : induction_aux α
  | IndAuxBranch : induction_aux α → induction_aux α → induction_aux α
  | IndAux : induction_tree α → induction_aux α
end

/- HOL4: (∀a0 f f0 f1. induction_tree_CASE (IndTip a0) f f0 f1 = f a0) ∧
  (∀a0 a1 f f0 f1. induction_tree_CASE (IndBranch a0 a1) f f0 f1 = f0 a0 a1) ∧
  ∀a0 f f0 f1. induction_tree_CASE (IndLink a0) f f0 f1 = f1 a0 -/
def induction_tree_CASE {α : Type} {ρ : Type} (x : induction_tree α)
    (f0 : α → ρ)
    (f1 : induction_tree α → induction_tree α → ρ)
    (f2 : Option (induction_aux α) → ρ) : ρ :=
  match x with
  | .IndTip x0 => f0 x0
  | .IndBranch x0 x1 => f1 x0 x1
  | .IndLink x0 => f2 x0
/- HOL4: (∀v f f0. induction_aux_CASE IndAuxTip v f f0 = v) ∧
  (∀a0 a1 v f f0. induction_aux_CASE (IndAuxBranch a0 a1) v f f0 = f a0 a1) ∧
  ∀a0 v f f0. induction_aux_CASE (IndAux a0) v f f0 = f0 a0 -/
def induction_aux_CASE {α : Type} {ρ : Type} (x : induction_aux α)
    (f0 : ρ)
    (f1 : induction_aux α → induction_aux α → ρ)
    (f2 : induction_tree α → ρ) : ρ :=
  match x with
  | .IndAuxTip => f0
  | .IndAuxBranch x0 x1 => f1 x0 x1
  | .IndAux x0 => f2 x0

mutual
/- HOL4: (∀f0 a0. induction_tree_size f0 (IndTip a0) = 1 + f0 a0) ∧
  (∀f0 a0 a1. induction_tree_size f0 (IndBranch a0 a1) = 1 + (induction_tree_size f0 a0 + induction_tree_size f0 a1)) ∧
  (∀f0 a0. induction_tree_size f0 (IndLink a0) = 1 + option_size (induction_aux_size f0) a0) ∧
  (∀f0. induction_aux_size f0 IndAuxTip = 0) ∧
  (∀f0 a0 a1. induction_aux_size f0 (IndAuxBranch a0 a1) = 1 + (induction_aux_size f0 a0 + induction_aux_size f0 a1)) ∧
  ∀f0 a0. induction_aux_size f0 (IndAux a0) = 1 + induction_tree_size f0 a0 -/
def induction_tree_size {α : Type} (f : α → Nat) : induction_tree α → Nat
  | .IndTip x0 => 1 + f x0
  | .IndBranch x0 x1 => 1 + induction_tree_size f x0 + induction_tree_size f x1
  | .IndLink x0 => 1 + (match x0 with | none => 0 | some y => 1 + induction_aux_size f y)
/- HOL4: (∀f0 a0. induction_tree_size f0 (IndTip a0) = 1 + f0 a0) ∧
  (∀f0 a0 a1. induction_tree_size f0 (IndBranch a0 a1) = 1 + (induction_tree_size f0 a0 + induction_tree_size f0 a1)) ∧
  (∀f0 a0. induction_tree_size f0 (IndLink a0) = 1 + option_size (induction_aux_size f0) a0) ∧
  (∀f0. induction_aux_size f0 IndAuxTip = 0) ∧
  (∀f0 a0 a1. induction_aux_size f0 (IndAuxBranch a0 a1) = 1 + (induction_aux_size f0 a0 + induction_aux_size f0 a1)) ∧
  ∀f0 a0. induction_aux_size f0 (IndAux a0) = 1 + induction_tree_size f0 a0 -/
def induction_aux_size {α : Type} (f : α → Nat) : induction_aux α → Nat
  | .IndAuxTip => 0
  | .IndAuxBranch x0 x1 => 1 + induction_aux_size f x0 + induction_aux_size f x1
  | .IndAux x0 => 1 + induction_tree_size f x0
end

mutual
/- HOL4: Datatype:
  a_ty = A1 | B1 (b_ty list) ;
  b_ty = B2 | A2 a_ty -/
inductive a_ty where
  | A1 : a_ty
  | B1 : List (b_ty) → a_ty
/- HOL4: Datatype:
  a_ty = A1 | B1 (b_ty list) ;
  b_ty = B2 | A2 a_ty -/
inductive b_ty where
  | B2 : b_ty
  | A2 : a_ty → b_ty
end

/- HOL4: (∀v f. a_ty_CASE A1 v f = v) ∧ ∀a0 v f. a_ty_CASE (B1 a0) v f = f a0 -/
def a_ty_CASE {ρ : Type} (x : a_ty)
    (f0 : ρ)
    (f1 : List (b_ty) → ρ) : ρ :=
  match x with
  | .A1 => f0
  | .B1 x0 => f1 x0
/- HOL4: (∀v f. b_ty_CASE B2 v f = v) ∧ ∀a0 v f. b_ty_CASE (A2 a0) v f = f a0 -/
def b_ty_CASE {ρ : Type} (x : b_ty)
    (f0 : ρ)
    (f1 : a_ty → ρ) : ρ :=
  match x with
  | .B2 => f0
  | .A2 x0 => f1 x0

mutual
/- HOL4: a_ty_size A1 = 0 ∧ (∀a0. a_ty_size (B1 a0) = 1 + list_size b_ty_size a0) ∧ b_ty_size B2 = 0 ∧
  ∀a0. b_ty_size (A2 a0) = 1 + a_ty_size a0 -/
def a_ty_size : a_ty → Nat
  | .A1 => 0
  | .B1 x0 => 1 + (x0.map fun y => 1 + b_ty_size y).sum
/- HOL4: a_ty_size A1 = 0 ∧ (∀a0. a_ty_size (B1 a0) = 1 + list_size b_ty_size a0) ∧ b_ty_size B2 = 0 ∧
  ∀a0. b_ty_size (A2 a0) = 1 + a_ty_size a0 -/
def b_ty_size : b_ty → Nat
  | .B2 => 0
  | .A2 x0 => 1 + a_ty_size x0
end

/- HOL4: Datatype:
  tyAST = tyOp string (tyAST list)
        | tyVar string
        | tyTup (tyAST list) -/
inductive tyAST where
  | tyOp : string → List (tyAST) → tyAST
  | tyVar : string → tyAST
  | tyTup : List (tyAST) → tyAST

/- HOL4: (∀a0 a1 f f0 f1. tyAST_CASE (tyOp a0 a1) f f0 f1 = f a0 a1) ∧ (∀a0 f f0 f1. tyAST_CASE (tyVar a0) f f0 f1 = f0 a0) ∧
  ∀a0 f f0 f1. tyAST_CASE (tyTup a0) f f0 f1 = f1 a0 -/
def tyAST_CASE {ρ : Type} (x : tyAST)
    (f0 : string → List (tyAST) → ρ)
    (f1 : string → ρ)
    (f2 : List (tyAST) → ρ) : ρ :=
  match x with
  | .tyOp x0 x1 => f0 x0 x1
  | .tyVar x0 => f1 x0
  | .tyTup x0 => f2 x0

/- HOL4: (∀a0 a1. tyAST_size (tyOp a0 a1) = 1 + (list_size char_size a0 + list_size tyAST_size a1)) ∧
  (∀a0. tyAST_size (tyVar a0) = 1 + list_size char_size a0) ∧ ∀a0. tyAST_size (tyTup a0) = 1 + list_size tyAST_size a0 -/
def tyAST_size : tyAST → Nat
  | .tyOp x0 x1 => 1 + list_size char_size x0 + (x1.map fun y => 1 + tyAST_size y).sum
  | .tyVar x0 => 1 + list_size char_size x0
  | .tyTup x0 => 1 + (x0.map fun y => 1 + tyAST_size y).sum

/- HOL4: Datatype:
  litAST = litInt int | litString string -/
inductive litAST where
  | litInt : Int → litAST
  | litString : string → litAST

/- HOL4: (∀a0 f f0. litAST_CASE (litInt a0) f f0 = f a0) ∧ ∀a0 f f0. litAST_CASE (litString a0) f f0 = f0 a0 -/
def litAST_CASE {ρ : Type} (x : litAST)
    (f0 : Int → ρ)
    (f1 : string → ρ) : ρ :=
  match x with
  | .litInt x0 => f0 x0
  | .litString x0 => f1 x0

/- HOL4: (∀a0. litAST_size (litInt a0) = 1) ∧ ∀a0. litAST_size (litString a0) = 1 + list_size char_size a0 -/
def litAST_size : litAST → Nat
  | .litInt x0 => 1 + 0
  | .litString x0 => 1 + list_size char_size x0

/- HOL4: Datatype:
  patAST = patVar string
         | patApp string (patAST list)
         | patTup (patAST list)
         | patLit litAST
         | patUScore -/
inductive patAST where
  | patVar : string → patAST
  | patApp : string → List (patAST) → patAST
  | patTup : List (patAST) → patAST
  | patLit : litAST → patAST
  | patUScore : patAST

/- HOL4: (∀a0 f f0 f1 f2 v. patAST_CASE (patVar a0) f f0 f1 f2 v = f a0) ∧
  (∀a0 a1 f f0 f1 f2 v. patAST_CASE (patApp a0 a1) f f0 f1 f2 v = f0 a0 a1) ∧
  (∀a0 f f0 f1 f2 v. patAST_CASE (patTup a0) f f0 f1 f2 v = f1 a0) ∧
  (∀a0 f f0 f1 f2 v. patAST_CASE (patLit a0) f f0 f1 f2 v = f2 a0) ∧
  ∀f f0 f1 f2 v. patAST_CASE patUScore f f0 f1 f2 v = v -/
def patAST_CASE {ρ : Type} (x : patAST)
    (f0 : string → ρ)
    (f1 : string → List (patAST) → ρ)
    (f2 : List (patAST) → ρ)
    (f3 : litAST → ρ)
    (f4 : ρ) : ρ :=
  match x with
  | .patVar x0 => f0 x0
  | .patApp x0 x1 => f1 x0 x1
  | .patTup x0 => f2 x0
  | .patLit x0 => f3 x0
  | .patUScore => f4

/- HOL4: (∀a0. patAST_size (patVar a0) = 1 + list_size char_size a0) ∧
  (∀a0 a1. patAST_size (patApp a0 a1) = 1 + (list_size char_size a0 + list_size patAST_size a1)) ∧
  (∀a0. patAST_size (patTup a0) = 1 + list_size patAST_size a0) ∧ (∀a0. patAST_size (patLit a0) = 1 + litAST_size a0) ∧
  patAST_size patUScore = 0 -/
def patAST_size : patAST → Nat
  | .patVar x0 => 1 + list_size char_size x0
  | .patApp x0 x1 => 1 + list_size char_size x0 + (x1.map fun y => 1 + patAST_size y).sum
  | .patTup x0 => 1 + (x0.map fun y => 1 + patAST_size y).sum
  | .patLit x0 => 1 + litAST_size x0
  | .patUScore => 0

mutual
/- HOL4: Datatype:
  expAST = expVar string
         | expCon string (expAST list)
         | expOp unit (expAST list)
         | expTup (expAST list)
         | expApp expAST expAST
         | expAbs patAST expAST
         | expIf expAST expAST expAST
         | expLit litAST
         | expLet (expdecAST list) expAST
         | expDo (expdostmtAST list) expAST
         | expCase expAST ((patAST # expAST) list);
  expdecAST = expdecTysig string tyAST
            | expdecPatbind patAST expAST
            | expdecFunbind string (patAST list) expAST ;
  expdostmtAST = expdostmtExp expAST
               | expdostmtBind patAST expAST
               | expdostmtLet (expdecAST list) -/
inductive expAST where
  | expVar : string → expAST
  | expCon : string → List (expAST) → expAST
  | expOp : Unit → List (expAST) → expAST
  | expTup : List (expAST) → expAST
  | expApp : expAST → expAST → expAST
  | expAbs : patAST → expAST → expAST
  | expIf : expAST → expAST → expAST → expAST
  | expLit : litAST → expAST
  | expLet : List (expdecAST) → expAST → expAST
  | expDo : List (expdostmtAST) → expAST → expAST
  | expCase : expAST → List (patAST × expAST) → expAST
/- HOL4: Datatype:
  expAST = expVar string
         | expCon string (expAST list)
         | expOp unit (expAST list)
         | expTup (expAST list)
         | expApp expAST expAST
         | expAbs patAST expAST
         | expIf expAST expAST expAST
         | expLit litAST
         | expLet (expdecAST list) expAST
         | expDo (expdostmtAST list) expAST
         | expCase expAST ((patAST # expAST) list);
  expdecAST = expdecTysig string tyAST
            | expdecPatbind patAST expAST
            | expdecFunbind string (patAST list) expAST ;
  expdostmtAST = expdostmtExp expAST
               | expdostmtBind patAST expAST
               | expdostmtLet (expdecAST list) -/
inductive expdecAST where
  | expdecTysig : string → tyAST → expdecAST
  | expdecPatbind : patAST → expAST → expdecAST
  | expdecFunbind : string → List (patAST) → expAST → expdecAST
/- HOL4: Datatype:
  expAST = expVar string
         | expCon string (expAST list)
         | expOp unit (expAST list)
         | expTup (expAST list)
         | expApp expAST expAST
         | expAbs patAST expAST
         | expIf expAST expAST expAST
         | expLit litAST
         | expLet (expdecAST list) expAST
         | expDo (expdostmtAST list) expAST
         | expCase expAST ((patAST # expAST) list);
  expdecAST = expdecTysig string tyAST
            | expdecPatbind patAST expAST
            | expdecFunbind string (patAST list) expAST ;
  expdostmtAST = expdostmtExp expAST
               | expdostmtBind patAST expAST
               | expdostmtLet (expdecAST list) -/
inductive expdostmtAST where
  | expdostmtExp : expAST → expdostmtAST
  | expdostmtBind : patAST → expAST → expdostmtAST
  | expdostmtLet : List (expdecAST) → expdostmtAST
end

/- HOL4: (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expVar a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expCon a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f0 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expOp a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f1 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expTup a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f2 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expApp a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f3 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expAbs a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f4 a0 a1) ∧
  (∀a0 a1 a2 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expIf a0 a1 a2) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f5 a0 a1 a2) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expLit a0) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f6 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expLet a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f7 a0 a1) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expDo a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f8 a0 a1) ∧
  ∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9. expAST_CASE (expCase a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 = f9 a0 a1 -/
def expAST_CASE {ρ : Type} (x : expAST)
    (f0 : string → ρ)
    (f1 : string → List (expAST) → ρ)
    (f2 : Unit → List (expAST) → ρ)
    (f3 : List (expAST) → ρ)
    (f4 : expAST → expAST → ρ)
    (f5 : patAST → expAST → ρ)
    (f6 : expAST → expAST → expAST → ρ)
    (f7 : litAST → ρ)
    (f8 : List (expdecAST) → expAST → ρ)
    (f9 : List (expdostmtAST) → expAST → ρ)
    (f10 : expAST → List (patAST × expAST) → ρ) : ρ :=
  match x with
  | .expVar x0 => f0 x0
  | .expCon x0 x1 => f1 x0 x1
  | .expOp x0 x1 => f2 x0 x1
  | .expTup x0 => f3 x0
  | .expApp x0 x1 => f4 x0 x1
  | .expAbs x0 x1 => f5 x0 x1
  | .expIf x0 x1 x2 => f6 x0 x1 x2
  | .expLit x0 => f7 x0
  | .expLet x0 x1 => f8 x0 x1
  | .expDo x0 x1 => f9 x0 x1
  | .expCase x0 x1 => f10 x0 x1
/- HOL4: (∀a0 a1 f f0 f1. expdecAST_CASE (expdecTysig a0 a1) f f0 f1 = f a0 a1) ∧
  (∀a0 a1 f f0 f1. expdecAST_CASE (expdecPatbind a0 a1) f f0 f1 = f0 a0 a1) ∧
  ∀a0 a1 a2 f f0 f1. expdecAST_CASE (expdecFunbind a0 a1 a2) f f0 f1 = f1 a0 a1 a2 -/
def expdecAST_CASE {ρ : Type} (x : expdecAST)
    (f0 : string → tyAST → ρ)
    (f1 : patAST → expAST → ρ)
    (f2 : string → List (patAST) → expAST → ρ) : ρ :=
  match x with
  | .expdecTysig x0 x1 => f0 x0 x1
  | .expdecPatbind x0 x1 => f1 x0 x1
  | .expdecFunbind x0 x1 x2 => f2 x0 x1 x2
/- HOL4: (∀a0 f f0 f1. expdostmtAST_CASE (expdostmtExp a0) f f0 f1 = f a0) ∧
  (∀a0 a1 f f0 f1. expdostmtAST_CASE (expdostmtBind a0 a1) f f0 f1 = f0 a0 a1) ∧
  ∀a0 f f0 f1. expdostmtAST_CASE (expdostmtLet a0) f f0 f1 = f1 a0 -/
def expdostmtAST_CASE {ρ : Type} (x : expdostmtAST)
    (f0 : expAST → ρ)
    (f1 : patAST → expAST → ρ)
    (f2 : List (expdecAST) → ρ) : ρ :=
  match x with
  | .expdostmtExp x0 => f0 x0
  | .expdostmtBind x0 x1 => f1 x0 x1
  | .expdostmtLet x0 => f2 x0

mutual
/- HOL4: (∀a0. expAST_size (expVar a0) = 1 + list_size char_size a0) ∧
  (∀a0 a1. expAST_size (expCon a0 a1) = 1 + (list_size char_size a0 + list_size expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expOp a0 a1) = 1 + (one_size a0 + list_size expAST_size a1)) ∧
  (∀a0. expAST_size (expTup a0) = 1 + list_size expAST_size a0) ∧
  (∀a0 a1. expAST_size (expApp a0 a1) = 1 + (expAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expAbs a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1 a2. expAST_size (expIf a0 a1 a2) = 1 + (expAST_size a0 + (expAST_size a1 + expAST_size a2))) ∧
  (∀a0. expAST_size (expLit a0) = 1 + litAST_size a0) ∧
  (∀a0 a1. expAST_size (expLet a0 a1) = 1 + (list_size expdecAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expDo a0 a1) = 1 + (list_size expdostmtAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expCase a0 a1) = 1 + (expAST_size a0 + list_size (pair_size patAST_size expAST_size) a1)) ∧
  (∀a0 a1. expdecAST_size (expdecTysig a0 a1) = 1 + (list_size char_size a0 + tyAST_size a1)) ∧
  (∀a0 a1. expdecAST_size (expdecPatbind a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1 a2.
     expdecAST_size (expdecFunbind a0 a1 a2) =
     1 + (list_size char_size a0 + (list_size patAST_size a1 + expAST_size a2))) ∧
  (∀a0. expdostmtAST_size (expdostmtExp a0) = 1 + expAST_size a0) ∧
  (∀a0 a1. expdostmtAST_size (expdostmtBind a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  ∀a0. expdostmtAST_size (expdostmtLet a0) = 1 + list_size expdecAST_size a0 -/
def expAST_size : expAST → Nat
  | .expVar x0 => 1 + list_size char_size x0
  | .expCon x0 x1 => 1 + list_size char_size x0 + (x1.map fun y => 1 + expAST_size y).sum
  | .expOp x0 x1 => 1 + 0 + (x1.map fun y => 1 + expAST_size y).sum
  | .expTup x0 => 1 + (x0.map fun y => 1 + expAST_size y).sum
  | .expApp x0 x1 => 1 + expAST_size x0 + expAST_size x1
  | .expAbs x0 x1 => 1 + patAST_size x0 + expAST_size x1
  | .expIf x0 x1 x2 => 1 + expAST_size x0 + expAST_size x1 + expAST_size x2
  | .expLit x0 => 1 + litAST_size x0
  | .expLet x0 x1 => 1 + (x0.map fun y => 1 + expdecAST_size y).sum + expAST_size x1
  | .expDo x0 x1 => 1 + (x0.map fun y => 1 + expdostmtAST_size y).sum + expAST_size x1
  | .expCase x0 x1 => 1 + expAST_size x0 + (x1.map fun y => 1 + (1 + patAST_size y.1 + expAST_size y.2)).sum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | (rename_i hm; have hmem := List.sizeOf_lt_of_mem hm; first | omega | (cases y; simp_all; omega))
    | (cases x0; simp_all; omega)
/- HOL4: (∀a0. expAST_size (expVar a0) = 1 + list_size char_size a0) ∧
  (∀a0 a1. expAST_size (expCon a0 a1) = 1 + (list_size char_size a0 + list_size expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expOp a0 a1) = 1 + (one_size a0 + list_size expAST_size a1)) ∧
  (∀a0. expAST_size (expTup a0) = 1 + list_size expAST_size a0) ∧
  (∀a0 a1. expAST_size (expApp a0 a1) = 1 + (expAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expAbs a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1 a2. expAST_size (expIf a0 a1 a2) = 1 + (expAST_size a0 + (expAST_size a1 + expAST_size a2))) ∧
  (∀a0. expAST_size (expLit a0) = 1 + litAST_size a0) ∧
  (∀a0 a1. expAST_size (expLet a0 a1) = 1 + (list_size expdecAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expDo a0 a1) = 1 + (list_size expdostmtAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expCase a0 a1) = 1 + (expAST_size a0 + list_size (pair_size patAST_size expAST_size) a1)) ∧
  (∀a0 a1. expdecAST_size (expdecTysig a0 a1) = 1 + (list_size char_size a0 + tyAST_size a1)) ∧
  (∀a0 a1. expdecAST_size (expdecPatbind a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1 a2.
     expdecAST_size (expdecFunbind a0 a1 a2) =
     1 + (list_size char_size a0 + (list_size patAST_size a1 + expAST_size a2))) ∧
  (∀a0. expdostmtAST_size (expdostmtExp a0) = 1 + expAST_size a0) ∧
  (∀a0 a1. expdostmtAST_size (expdostmtBind a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  ∀a0. expdostmtAST_size (expdostmtLet a0) = 1 + list_size expdecAST_size a0 -/
def expdecAST_size : expdecAST → Nat
  | .expdecTysig x0 x1 => 1 + list_size char_size x0 + tyAST_size x1
  | .expdecPatbind x0 x1 => 1 + patAST_size x0 + expAST_size x1
  | .expdecFunbind x0 x1 x2 => 1 + list_size char_size x0 + (x1.map fun y => 1 + patAST_size y).sum + expAST_size x2
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | (rename_i hm; have hmem := List.sizeOf_lt_of_mem hm; first | omega | (cases y; simp_all; omega))
    | (cases x0; simp_all; omega)
/- HOL4: (∀a0. expAST_size (expVar a0) = 1 + list_size char_size a0) ∧
  (∀a0 a1. expAST_size (expCon a0 a1) = 1 + (list_size char_size a0 + list_size expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expOp a0 a1) = 1 + (one_size a0 + list_size expAST_size a1)) ∧
  (∀a0. expAST_size (expTup a0) = 1 + list_size expAST_size a0) ∧
  (∀a0 a1. expAST_size (expApp a0 a1) = 1 + (expAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expAbs a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1 a2. expAST_size (expIf a0 a1 a2) = 1 + (expAST_size a0 + (expAST_size a1 + expAST_size a2))) ∧
  (∀a0. expAST_size (expLit a0) = 1 + litAST_size a0) ∧
  (∀a0 a1. expAST_size (expLet a0 a1) = 1 + (list_size expdecAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expDo a0 a1) = 1 + (list_size expdostmtAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1. expAST_size (expCase a0 a1) = 1 + (expAST_size a0 + list_size (pair_size patAST_size expAST_size) a1)) ∧
  (∀a0 a1. expdecAST_size (expdecTysig a0 a1) = 1 + (list_size char_size a0 + tyAST_size a1)) ∧
  (∀a0 a1. expdecAST_size (expdecPatbind a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  (∀a0 a1 a2.
     expdecAST_size (expdecFunbind a0 a1 a2) =
     1 + (list_size char_size a0 + (list_size patAST_size a1 + expAST_size a2))) ∧
  (∀a0. expdostmtAST_size (expdostmtExp a0) = 1 + expAST_size a0) ∧
  (∀a0 a1. expdostmtAST_size (expdostmtBind a0 a1) = 1 + (patAST_size a0 + expAST_size a1)) ∧
  ∀a0. expdostmtAST_size (expdostmtLet a0) = 1 + list_size expdecAST_size a0 -/
def expdostmtAST_size : expdostmtAST → Nat
  | .expdostmtExp x0 => 1 + expAST_size x0
  | .expdostmtBind x0 x1 => 1 + patAST_size x0 + expAST_size x1
  | .expdostmtLet x0 => 1 + (x0.map fun y => 1 + expdecAST_size y).sum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | (rename_i hm; have hmem := List.sizeOf_lt_of_mem hm; first | omega | (cases y; simp_all; omega))
    | (cases x0; simp_all; omega)
end

/- HOL4: Datatype:
  rose_tree = RoseLeaf num | RoseNode num (rose_tree list) -/
inductive rose_tree where
  | RoseLeaf : Nat → rose_tree
  | RoseNode : Nat → List (rose_tree) → rose_tree

/- HOL4: (∀a0 f f0. rose_tree_CASE (RoseLeaf a0) f f0 = f a0) ∧ ∀a0 a1 f f0. rose_tree_CASE (RoseNode a0 a1) f f0 = f0 a0 a1 -/
def rose_tree_CASE {ρ : Type} (x : rose_tree)
    (f0 : Nat → ρ)
    (f1 : Nat → List (rose_tree) → ρ) : ρ :=
  match x with
  | .RoseLeaf x0 => f0 x0
  | .RoseNode x0 x1 => f1 x0 x1

/- HOL4: (∀a0. rose_tree_size (RoseLeaf a0) = 1 + a0) ∧
  ∀a0 a1. rose_tree_size (RoseNode a0 a1) = 1 + (a0 + list_size rose_tree_size a1) -/
def rose_tree_size : rose_tree → Nat
  | .RoseLeaf x0 => 1 + x0
  | .RoseNode x0 x1 => 1 + x0 + (x1.map fun y => 1 + rose_tree_size y).sum

/- HOL4: Datatype:
  list_data = LeafData num | ListData (list_data list) -/
inductive list_data where
  | LeafData : Nat → list_data
  | ListData : List (list_data) → list_data

/- HOL4: (∀a0 f f0. list_data_CASE (LeafData a0) f f0 = f a0) ∧ ∀a0 f f0. list_data_CASE (ListData a0) f f0 = f0 a0 -/
def list_data_CASE {ρ : Type} (x : list_data)
    (f0 : Nat → ρ)
    (f1 : List (list_data) → ρ) : ρ :=
  match x with
  | .LeafData x0 => f0 x0
  | .ListData x0 => f1 x0

/- HOL4: (∀a0. list_data_size (LeafData a0) = 1 + a0) ∧ ∀a0. list_data_size (ListData a0) = 1 + list_size list_data_size a0 -/
def list_data_size : list_data → Nat
  | .LeafData x0 => 1 + x0
  | .ListData x0 => 1 + (x0.map fun y => 1 + list_data_size y).sum

/- HOL4: Datatype:
  pexp = PLit num | PCon (num option) (pexp list) | PMat pexp ((num # pexp) list) -/
inductive pexp where
  | PLit : Nat → pexp
  | PCon : Option (Nat) → List (pexp) → pexp
  | PMat : pexp → List (Nat × pexp) → pexp

/- HOL4: (∀a0 f f0 f1. pexp_CASE (PLit a0) f f0 f1 = f a0) ∧ (∀a0 a1 f f0 f1. pexp_CASE (PCon a0 a1) f f0 f1 = f0 a0 a1) ∧
  ∀a0 a1 f f0 f1. pexp_CASE (PMat a0 a1) f f0 f1 = f1 a0 a1 -/
def pexp_CASE {ρ : Type} (x : pexp)
    (f0 : Nat → ρ)
    (f1 : Option (Nat) → List (pexp) → ρ)
    (f2 : pexp → List (Nat × pexp) → ρ) : ρ :=
  match x with
  | .PLit x0 => f0 x0
  | .PCon x0 x1 => f1 x0 x1
  | .PMat x0 x1 => f2 x0 x1

/- HOL4: (∀a0. pexp_size (PLit a0) = 1 + a0) ∧
  (∀a0 a1. pexp_size (PCon a0 a1) = 1 + (option_size (λx. x) a0 + list_size pexp_size a1)) ∧
  ∀a0 a1. pexp_size (PMat a0 a1) = 1 + (pexp_size a0 + list_size (pair_size (λa. a) pexp_size) a1) -/
def pexp_size : pexp → Nat
  | .PLit x0 => 1 + x0
  | .PCon x0 x1 => 1 + (match x0 with | none => 0 | some y => 1 + y) + (x1.map fun y => 1 + pexp_size y).sum
  | .PMat x0 x1 => 1 + pexp_size x0 + (x1.map fun y => 1 + (1 + y.1 + pexp_size y.2)).sum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | (rename_i hm; have hmem := List.sizeOf_lt_of_mem hm; first | omega | (cases y; simp_all; omega))
    | (cases x0; simp_all; omega)

/- HOL4: Datatype:
  foo = <| next_loc : num
            ; start : num
            ; do_mti : bool
            ; do_known : bool
            ; do_call : bool |> -/
structure fooRec where
  next_loc : Nat
  start : Nat
  do_mti : Prop
  do_known : Prop
  do_call : Prop

/- HOL4: ∀a0 a1 a2 a3 a4 f. foo_CASE (foo a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
def foo_CASE {ρ : Type} (x : fooRec)
    (f0 : Nat → Nat → Prop → Prop → Prop → ρ) : ρ :=
  match x with
  | .mk x0 x1 x2 x3 x4 => f0 x0 x1 x2 x3 x4

/- HOL4: ∀a0 a1 a2 a3 a4. foo_size (foo a0 a1 a2 a3 a4) = 1 + (a0 + (a1 + (bool_size a2 + (bool_size a3 + bool_size a4)))) -/
def foo_size : fooRec → Nat
  | .mk x0 x1 x2 x3 x4 => 1 + x0 + x1 + 0 + 0 + 0

/- HOL4: Datatype:
  bar1 = ta | ti -/
inductive bar1 where
  | ta : bar1
  | ti : bar1

/- HOL4: ∀x v0 v1. (case x of ta => v0 | ti => v1) = (λm. if m = 0 then v0 else v1) (bar12num x) -/
def bar1_CASE {ρ : Type} (x : bar1)
    (f0 : ρ)
    (f1 : ρ) : ρ :=
  match x with
  | .ta => f0
  | .ti => f1

/- HOL4: ∀x. bar1_size x = 0 -/
def bar1_size : bar1 → Nat
  | .ta => 0
  | .ti => 0

/- HOL4: Datatype:
  bar2 = Ta | TI -/
inductive bar2 where
  | Ta : bar2
  | TI : bar2

/- HOL4: ∀x v0 v1. (case x of Ta => v0 | TI => v1) = (λm. if m = 0 then v0 else v1) (bar22num x) -/
def bar2_CASE {ρ : Type} (x : bar2)
    (f0 : ρ)
    (f1 : ρ) : ρ :=
  match x with
  | .Ta => f0
  | .TI => f1

/- HOL4: ∀x. bar2_size x = 0 -/
def bar2_size : bar2 → Nat
  | .Ta => 0
  | .TI => 0

/- HOL4: Datatype:
  exn_type = Fail string | Subscript -/
inductive exn_type where
  | Fail : string → exn_type
  | Subscript : exn_type

/- HOL4: (∀a0 f v. exn_type_CASE (Fail a0) f v = f a0) ∧ ∀f v. exn_type_CASE Subscript f v = v -/
def exn_type_CASE {ρ : Type} (x : exn_type)
    (f0 : string → ρ)
    (f1 : ρ) : ρ :=
  match x with
  | .Fail x0 => f0 x0
  | .Subscript => f1

/- HOL4: (∀a0. exn_type_size (Fail a0) = 1 + list_size char_size a0) ∧ exn_type_size Subscript = 0 -/
def exn_type_size : exn_type → Nat
  | .Fail x0 => 1 + list_size char_size x0
  | .Subscript => 0

/- HOL4: Datatype:
  idrec = <|v : num; f : 'a|> -/
structure idrec (α : Type) where
  v : Nat
  f : α

/- HOL4: ∀a0 a1 f. idrec_CASE (idrec a0 a1) f = f a0 a1 -/
def idrec_CASE {α : Type} {ρ : Type} (x : idrec α)
    (f0 : Nat → α → ρ) : ρ :=
  match x with
  | .mk x0 x1 => f0 x0 x1

/- HOL4: ∀f0 a0 a1. idrec_size f0 (idrec a0 a1) = 1 + (a0 + f0 a1) -/
def idrec_size {α : Type} (f : α → Nat) : idrec α → Nat
  | .mk x0 x1 => 1 + x0 + f x1

/- HOL4: Datatype:
  t = V num | F 'a | D t t -/
inductive t (α : Type) where
  | V : Nat → t α
  | F : α → t α
  | D : t α → t α → t α

/- HOL4: (∀a0 f f0 f1. t_CASE (V a0) f f0 f1 = f a0) ∧ (∀a0 f f0 f1. t_CASE (F a0) f f0 f1 = f0 a0) ∧
  ∀a0 a1 f f0 f1. t_CASE (D a0 a1) f f0 f1 = f1 a0 a1 -/
def t_CASE {α : Type} {ρ : Type} (x : t α)
    (f0 : Nat → ρ)
    (f1 : α → ρ)
    (f2 : t α → t α → ρ) : ρ :=
  match x with
  | .V x0 => f0 x0
  | .F x0 => f1 x0
  | .D x0 x1 => f2 x0 x1

/- HOL4: (∀f0 a0. t_size f0 (V a0) = 1 + a0) ∧ (∀f0 a0. t_size f0 (F a0) = 1 + f0 a0) ∧
  ∀f0 a0 a1. t_size f0 (D a0 a1) = 1 + (t_size f0 a0 + t_size f0 a1) -/
def t_size {α : Type} (f : α → Nat) : t α → Nat
  | .V x0 => 1 + x0
  | .F x0 => 1 + f x0
  | .D x0 x1 => 1 + t_size f x0 + t_size f x1

/- HOL4: Datatype:
  tt = AA1
     | BB1 tt
     | CC1 (tt option)
     | DD1 (tt list)
     | EE1 (tt # tt) -/
inductive tt where
  | AA1 : tt
  | BB1 : tt → tt
  | CC1 : Option (tt) → tt
  | DD1 : List (tt) → tt
  | EE1 : tt × tt → tt

/- HOL4: (∀v f f0 f1 f2. tt_CASE AA1 v f f0 f1 f2 = v) ∧ (∀a0 v f f0 f1 f2. tt_CASE (BB1 a0) v f f0 f1 f2 = f a0) ∧
  (∀a0 v f f0 f1 f2. tt_CASE (CC1 a0) v f f0 f1 f2 = f0 a0) ∧
  (∀a0 v f f0 f1 f2. tt_CASE (DD1 a0) v f f0 f1 f2 = f1 a0) ∧ ∀a0 v f f0 f1 f2. tt_CASE (EE1 a0) v f f0 f1 f2 = f2 a0 -/
def tt_CASE {ρ : Type} (x : tt)
    (f0 : ρ)
    (f1 : tt → ρ)
    (f2 : Option (tt) → ρ)
    (f3 : List (tt) → ρ)
    (f4 : tt × tt → ρ) : ρ :=
  match x with
  | .AA1 => f0
  | .BB1 x0 => f1 x0
  | .CC1 x0 => f2 x0
  | .DD1 x0 => f3 x0
  | .EE1 x0 => f4 x0

/- HOL4: tt_size AA1 = 0 ∧ (∀a0. tt_size (BB1 a0) = 1 + tt_size a0) ∧ (∀a0. tt_size (CC1 a0) = 1 + option_size tt_size a0) ∧
  (∀a0. tt_size (DD1 a0) = 1 + list_size tt_size a0) ∧ ∀a0. tt_size (EE1 a0) = 1 + pair_size tt_size tt_size a0 -/
def tt_size : tt → Nat
  | .AA1 => 0
  | .BB1 x0 => 1 + tt_size x0
  | .CC1 x0 => 1 + (match x0 with | none => 0 | some y => 1 + tt_size y)
  | .DD1 x0 => 1 + (x0.map fun y => 1 + tt_size y).sum
  | .EE1 x0 => 1 + (1 + tt_size x0.1 + tt_size x0.2)
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | (rename_i hm; have hmem := List.sizeOf_lt_of_mem hm; first | omega | (cases y; simp_all; omega))
    | (cases x0; simp_all; omega)

/- HOL4: Datatype:
  my_type = my_case1 | my_case2 | my_case3 -/
inductive my_type where
  | my_case1 : my_type
  | my_case2 : my_type
  | my_case3 : my_type

/- HOL4: ∀x v0 v1 v2.
    (case x of my_case1 => v0 | my_case2 => v1 | my_case3 => v2) =
    (λm. if m < 1 then v0 else if m = 1 then v1 else v2) (my_type2num x) -/
def my_type_CASE {ρ : Type} (x : my_type)
    (f0 : ρ)
    (f1 : ρ)
    (f2 : ρ) : ρ :=
  match x with
  | .my_case1 => f0
  | .my_case2 => f1
  | .my_case3 => f2

/- HOL4: ∀x. my_type_size x = 0 -/
def my_type_size : my_type → Nat
  | .my_case1 => 0
  | .my_case2 => 0
  | .my_case3 => 0

/- HOL4: Datatype:
  my_type3 = SomE num num | NonE -/
inductive my_type3 where
  | SomE : Nat → Nat → my_type3
  | NonE : my_type3

/- HOL4: (∀a0 a1 f v. my_type3_CASE (SomE a0 a1) f v = f a0 a1) ∧ ∀f v. my_type3_CASE NonE f v = v -/
def my_type3_CASE {ρ : Type} (x : my_type3)
    (f0 : Nat → Nat → ρ)
    (f1 : ρ) : ρ :=
  match x with
  | .SomE x0 x1 => f0 x0 x1
  | .NonE => f1

/- HOL4: (∀a0 a1. my_type3_size (SomE a0 a1) = 1 + (a0 + a1)) ∧ my_type3_size NonE = 0 -/
def my_type3_size : my_type3 → Nat
  | .SomE x0 x1 => 1 + x0 + x1
  | .NonE => 0

/- HOL4: Datatype:
  a_type = AT_Nil | AT_Rec (a_type list) ((a_type # num) list) -/
inductive a_type where
  | AT_Nil : a_type
  | AT_Rec : List (a_type) → List (a_type × Nat) → a_type

/- HOL4: (∀v f. a_type_CASE AT_Nil v f = v) ∧ ∀a0 a1 v f. a_type_CASE (AT_Rec a0 a1) v f = f a0 a1 -/
def a_type_CASE {ρ : Type} (x : a_type)
    (f0 : ρ)
    (f1 : List (a_type) → List (a_type × Nat) → ρ) : ρ :=
  match x with
  | .AT_Nil => f0
  | .AT_Rec x0 x1 => f1 x0 x1

/- HOL4: a_type_size AT_Nil = 0 ∧
  ∀a0 a1. a_type_size (AT_Rec a0 a1) = 1 + (list_size a_type_size a0 + list_size (pair_size a_type_size (λb. b)) a1) -/
def a_type_size : a_type → Nat
  | .AT_Nil => 0
  | .AT_Rec x0 x1 => 1 + (x0.map fun y => 1 + a_type_size y).sum + (x1.map fun y => 1 + (1 + a_type_size y.1 + y.2)).sum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | (rename_i hm; have hmem := List.sizeOf_lt_of_mem hm; first | omega | (cases y; simp_all; omega))
    | (cases x0; simp_all; omega)

/- HOL4: Datatype:
  a_b_type = ABT_Nil
  | ABT_Rec (bool list) ((a_b_type # num) list) -/
inductive a_b_type where
  | ABT_Nil : a_b_type
  | ABT_Rec : List (Prop) → List (a_b_type × Nat) → a_b_type

/- HOL4: (∀v f. a_b_type_CASE ABT_Nil v f = v) ∧ ∀a0 a1 v f. a_b_type_CASE (ABT_Rec a0 a1) v f = f a0 a1 -/
def a_b_type_CASE {ρ : Type} (x : a_b_type)
    (f0 : ρ)
    (f1 : List (Prop) → List (a_b_type × Nat) → ρ) : ρ :=
  match x with
  | .ABT_Nil => f0
  | .ABT_Rec x0 x1 => f1 x0 x1

/- HOL4: a_b_type_size ABT_Nil = 0 ∧
  ∀a0 a1. a_b_type_size (ABT_Rec a0 a1) = 1 + (list_size bool_size a0 + list_size (pair_size a_b_type_size (λb. b)) a1) -/
def a_b_type_size : a_b_type → Nat
  | .ABT_Nil => 0
  | .ABT_Rec x0 x1 => 1 + (x0.map fun y => 1 + 0).sum + (x1.map fun y => 1 + (1 + a_b_type_size y.1 + y.2)).sum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | (rename_i hm; have hmem := List.sizeOf_lt_of_mem hm; first | omega | (cases y; simp_all; omega))
    | (cases x0; simp_all; omega)

/- HOL4: Datatype:
  a_c_type = ACT_Nil | ACT_One 'a | ACT_Two 'b | ACT_Rec ((a_c_type # num) list) -/
inductive a_c_type (α β : Type) where
  | ACT_Nil : a_c_type α β
  | ACT_One : α → a_c_type α β
  | ACT_Two : β → a_c_type α β
  | ACT_Rec : List (a_c_type α β × Nat) → a_c_type α β

/- HOL4: (∀v f f0 f1. a_c_type_CASE ACT_Nil v f f0 f1 = v) ∧ (∀a0 v f f0 f1. a_c_type_CASE (ACT_One a0) v f f0 f1 = f a0) ∧
  (∀a0 v f f0 f1. a_c_type_CASE (ACT_Two a0) v f f0 f1 = f0 a0) ∧
  ∀a0 v f f0 f1. a_c_type_CASE (ACT_Rec a0) v f f0 f1 = f1 a0 -/
def a_c_type_CASE {α β : Type} {ρ : Type} (x : a_c_type α β)
    (f0 : ρ)
    (f1 : α → ρ)
    (f2 : β → ρ)
    (f3 : List (a_c_type α β × Nat) → ρ) : ρ :=
  match x with
  | .ACT_Nil => f0
  | .ACT_One x0 => f1 x0
  | .ACT_Two x0 => f2 x0
  | .ACT_Rec x0 => f3 x0

/- HOL4: (∀f0 f1. a_c_type_size f0 f1 ACT_Nil = 0) ∧ (∀f0 f1 a0. a_c_type_size f0 f1 (ACT_One a0) = 1 + f0 a0) ∧
  (∀f0 f1 a0. a_c_type_size f0 f1 (ACT_Two a0) = 1 + f1 a0) ∧
  ∀f0 f1 a0. a_c_type_size f0 f1 (ACT_Rec a0) = 1 + list_size (pair_size (a_c_type_size f0 f1) (λb. b)) a0 -/
def a_c_type_size {α β : Type} (f : α → Nat) (g : β → Nat) : a_c_type α β → Nat
  | .ACT_Nil => 0
  | .ACT_One x0 => 1 + f x0
  | .ACT_Two x0 => 1 + g x0
  | .ACT_Rec x0 => 1 + (x0.map fun y => 1 + (1 + a_c_type_size f g y.1 + y.2)).sum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals first
    | (rename_i hm; have hmem := List.sizeOf_lt_of_mem hm; first | omega | (cases y; simp_all; omega))
    | (cases x0; simp_all; omega)

/- HOL4: Datatype:
  simple_type = STA | STB | STC | STX | STY | STZ -/
inductive simple_type where
  | STA : simple_type
  | STB : simple_type
  | STC : simple_type
  | STX : simple_type
  | STY : simple_type
  | STZ : simple_type

/- HOL4: ∀x v0 v1 v2 v3 v4 v5.
    (case x of STA => v0 | STB => v1 | STC => v2 | STX => v3 | STY => v4 | STZ => v5) =
    (λm.
       if m < 2 then if m = 0 then v0 else v1 else if m < 3 then v2 else if m < 4 then v3 else if m = 4 then v4 else v5)
      (simple_type2num x) -/
def simple_type_CASE {ρ : Type} (x : simple_type)
    (f0 : ρ)
    (f1 : ρ)
    (f2 : ρ)
    (f3 : ρ)
    (f4 : ρ)
    (f5 : ρ) : ρ :=
  match x with
  | .STA => f0
  | .STB => f1
  | .STC => f2
  | .STX => f3
  | .STY => f4
  | .STZ => f5

/- HOL4: ∀x. simple_type_size x = 0 -/
def simple_type_size : simple_type → Nat
  | .STA => 0
  | .STB => 0
  | .STC => 0
  | .STX => 0
  | .STY => 0
  | .STZ => 0

/- HOL4: Datatype:
  simple_type2 = ST2A | ST2B | ST2C | ST2X | ST2Y | ST2Z -/
inductive simple_type2 where
  | ST2A : simple_type2
  | ST2B : simple_type2
  | ST2C : simple_type2
  | ST2X : simple_type2
  | ST2Y : simple_type2
  | ST2Z : simple_type2

/- HOL4: ∀x v0 v1 v2 v3 v4 v5.
    (case x of ST2A => v0 | ST2B => v1 | ST2C => v2 | ST2X => v3 | ST2Y => v4 | ST2Z => v5) =
    (λm.
       if m < 2 then if m = 0 then v0 else v1 else if m < 3 then v2 else if m < 4 then v3 else if m = 4 then v4 else v5)
      (simple_type22num x) -/
def simple_type2_CASE {ρ : Type} (x : simple_type2)
    (f0 : ρ)
    (f1 : ρ)
    (f2 : ρ)
    (f3 : ρ)
    (f4 : ρ)
    (f5 : ρ) : ρ :=
  match x with
  | .ST2A => f0
  | .ST2B => f1
  | .ST2C => f2
  | .ST2X => f3
  | .ST2Y => f4
  | .ST2Z => f5

/- HOL4: ∀x. simple_type2_size x = 0 -/
def simple_type2_size : simple_type2 → Nat
  | .ST2A => 0
  | .ST2B => 0
  | .ST2C => 0
  | .ST2X => 0
  | .ST2Y => 0
  | .ST2Z => 0

/- HOL4: Datatype:
  non_eq_type = Non_Eq_Type (num -> bool) (num list) -/
inductive non_eq_type where
  | Non_Eq_Type : (Nat → Prop) → List (Nat) → non_eq_type

/- HOL4: ∀a0 a1 f. non_eq_type_CASE (Non_Eq_Type a0 a1) f = f a0 a1 -/
def non_eq_type_CASE {ρ : Type} (x : non_eq_type)
    (f0 : (Nat → Prop) → List (Nat) → ρ) : ρ :=
  match x with
  | .Non_Eq_Type x0 x1 => f0 x0 x1

/- HOL4: ∀a0 a1. non_eq_type_size (Non_Eq_Type a0 a1) = 1 + list_size (λx. x) a1 -/
def non_eq_type_size : non_eq_type → Nat
  | .Non_Eq_Type x0 x1 => 1 + 0 + (x1.map fun y => 1 + y).sum

/- HOL4: Datatype:
  oldlit =
    IntLit int
  | Char char
  | StrLit string
  | Word8 word8
  | Word64 word64
  | Float64 word64 -/
inductive oldlit where
  | IntLit : Int → oldlit
  | Char : char → oldlit
  | StrLit : string → oldlit
  | Word8 : word8 → oldlit
  | Word64 : word64 → oldlit
  | Float64 : word64 → oldlit

/- HOL4: (∀a0 f f0 f1 f2 f3 f4. oldlit_CASE (IntLit a0) f f0 f1 f2 f3 f4 = f a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. oldlit_CASE (Char a0) f f0 f1 f2 f3 f4 = f0 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. oldlit_CASE (StrLit a0) f f0 f1 f2 f3 f4 = f1 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. oldlit_CASE (Word8 a0) f f0 f1 f2 f3 f4 = f2 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4. oldlit_CASE (Word64 a0) f f0 f1 f2 f3 f4 = f3 a0) ∧
  ∀a0 f f0 f1 f2 f3 f4. oldlit_CASE (Float64 a0) f f0 f1 f2 f3 f4 = f4 a0 -/
def oldlit_CASE {ρ : Type} (x : oldlit)
    (f0 : Int → ρ)
    (f1 : char → ρ)
    (f2 : string → ρ)
    (f3 : word8 → ρ)
    (f4 : word64 → ρ)
    (f5 : word64 → ρ) : ρ :=
  match x with
  | .IntLit x0 => f0 x0
  | .Char x0 => f1 x0
  | .StrLit x0 => f2 x0
  | .Word8 x0 => f3 x0
  | .Word64 x0 => f4 x0
  | .Float64 x0 => f5 x0

/- HOL4: (∀a0. oldlit_size (IntLit a0) = 1) ∧ (∀a0. oldlit_size (Char a0) = 1 + char_size a0) ∧
  (∀a0. oldlit_size (StrLit a0) = 1 + list_size char_size a0) ∧ (∀a0. oldlit_size (Word8 a0) = 1 + w2n a0) ∧
  (∀a0. oldlit_size (Word64 a0) = 1 + w2n a0) ∧ ∀a0. oldlit_size (Float64 a0) = 1 + w2n a0 -/
def oldlit_size : oldlit → Nat
  | .IntLit x0 => 1 + 0
  | .Char x0 => 1 + 0
  | .StrLit x0 => 1 + list_size char_size x0
  | .Word8 x0 => 1 + x0.toNat
  | .Word64 x0 => 1 + x0.toNat
  | .Float64 x0 => 1 + x0.toNat

/- HOL4: Datatype:
  clash_ty = Clash | clash -/
inductive clash_ty where
  | Clash : clash_ty
  | clash : clash_ty

/- HOL4: ∀x v0 v1. (case x of Clash => v0 | clash => v1) = (λm. if m = 0 then v0 else v1) (clash_ty2num x) -/
def clash_ty_CASE {ρ : Type} (x : clash_ty)
    (f0 : ρ)
    (f1 : ρ) : ρ :=
  match x with
  | .Clash => f0
  | .clash => f1

/- HOL4: ∀x. clash_ty_size x = 0 -/
def clash_ty_size : clash_ty → Nat
  | .Clash => 0
  | .clash => 0

/- HOL4: Datatype:
  shape_test = ShapeTestA num | ShapeTestB mlstring num -/
inductive shape_test where
  | ShapeTestA : Nat → shape_test
  | ShapeTestB : mlstring → Nat → shape_test

/- HOL4: (∀a0 f f0. shape_test_CASE (ShapeTestA a0) f f0 = f a0) ∧
  ∀a0 a1 f f0. shape_test_CASE (ShapeTestB a0 a1) f f0 = f0 a0 a1 -/
def shape_test_CASE {ρ : Type} (x : shape_test)
    (f0 : Nat → ρ)
    (f1 : mlstring → Nat → ρ) : ρ :=
  match x with
  | .ShapeTestA x0 => f0 x0
  | .ShapeTestB x0 x1 => f1 x0 x1

/- HOL4: (∀a0. shape_test_size (ShapeTestA a0) = 1 + a0) ∧
  ∀a0 a1. shape_test_size (ShapeTestB a0 a1) = 1 + (mlstring_size a0 + a1) -/
def shape_test_size : shape_test → Nat
  | .ShapeTestA x0 => 1 + x0
  | .ShapeTestB x0 x1 => 1 + mlstring_size x0 + x1



/- HOL4: Definition tuple_termination_def:
  tuple_termination (a, b) =
    if a ≤ b then () else tuple_termination (a, b + 1:num) -/
def tuple_termination : Nat × Nat → Unit
  | (a,b) => if a ≤ b then () else tuple_termination (a,b+1)
termination_by p => p.1-p.2
decreasing_by omega
/- HOL4: Definition nested_tuple_termination_def:
  nested_tuple_termination (a, (b, c)) =
    if a ≤ b then c else nested_tuple_termination (a, (b + 1:num, c:num)) -/
def nested_tuple_termination : Nat × Nat × Nat → Nat
  | (a,b,c) => if a ≤ b then c else nested_tuple_termination (a,b+1,c)
termination_by p => p.1-p.2.1
decreasing_by omega
mutual
/- HOL4: Definition parity_def:
  (my_even 0 = T) /\
  (my_even (SUC n) = my_odd n) /\
  (my_odd 0 = F) /\
  (my_odd (SUC n) = my_even n) -/
def my_even : Nat → Prop
  | 0 => True
  | n+1 => my_odd n
/- HOL4: Definition parity_def:
  (my_even 0 = T) /\
  (my_even (SUC n) = my_odd n) /\
  (my_odd 0 = F) /\
  (my_odd (SUC n) = my_even n) -/
def my_odd : Nat → Prop
  | 0 => False
  | n+1 => my_even n
end
/- HOL4: Definition even_flag_def:
  even_flag n ⇔ EVEN n -/
def even_flag (n : Nat) := n % 2 = 0
/- HOL4: Definition odd_flag_def:
  odd_flag n ⇔ ODD n -/
def odd_flag (n : Nat) := n % 2 = 1
/- HOL4: Definition native_state_step_def:
  native_state_step (n:num) =
    if n = 0 then (I:num -> num) else native_state_step (n - 1) o SUC -/
def native_state_step : Nat → Nat → Nat
  | 0 => fun s => s
  | n+1 => fun s => native_state_step n (s+1)
/- HOL4: Definition state_fold_def:
  (state_fold [] = (λs:num. s)) /\
  (state_fold (x::xs) = (λs. state_fold xs (s + x))) -/
def state_fold : List Nat → Nat → Nat
  | [] => fun s => s
  | x::xs => fun s => state_fold xs (s+x)
/- HOL4: Definition induction_fold_recursion_def:
  (induction_fold (n:num) (IndTip x) = n) /\
  (induction_fold n (IndBranch left right) =
    induction_fold (induction_fold n right) left) /\
  (induction_fold n (IndLink child) = n) -/
def induction_fold (n : Nat) : induction_tree α → Nat
  | .IndBranch l r => induction_fold (induction_fold n r) l
  | _ => n
/- HOL4: ∀P. (∀n. (n ≠ 0 ⇒ P (n − 1)) ⇒ P n) ⇒ ∀v. P v -/
def native_state_step_ind :=
  ∀ P : Nat → Nat → Prop, (∀ n s, (∀ k, n = k+1 → P k (s+1) ∧ 1 ≤ k+1) → P n s) → ∀ n s, P n s
/- HOL4: state_fold_ind ⇔
  ∀P. (∀v3 v4. (∀x2_v2_ x1_v1_. v3 = x2_v2_::x1_v1_ ⇒ P x1_v1_ (v4 + x2_v2_)) ⇒ P v3 v4) ⇒ ∀v3 v4. P v3 v4 -/
def state_fold_ind :=
  ∀ P : List Nat → Nat → Prop, (∀ l s, (∀ h t, l = h::t → P t (s+h)) → P l s) → ∀ l s, P l s
/- HOL4: induction_fold_ind (:α) ⇔
  ∀P. (∀v6 v5.
         (∀x2_v3_ x1_v2_. v5 = IndBranch x2_v3_ x1_v2_ ⇒ P (induction_fold v6 x1_v2_) x2_v3_ ∧ P v6 x1_v2_) ⇒ P v6 v5) ⇒
      ∀v6 v5. P v6 v5 -/
def induction_fold_ind (α : Type) :=
  ∀ P : Nat → induction_tree α → Prop,
    (∀ n t, (∀ l r, t = .IndBranch l r → P (induction_fold n r) l ∧ P n r) → P n t) → ∀ n t, P n t
/- HOL4: Definition dest_A2_def:
  dest_A2 (A2 a) = SOME a ∧
  dest_A2 _ = NONE -/
def dest_A2 : b_ty → Option a_ty
  | .A2 a => some a
  | _ => none
/- HOL4: Definition dest_Var_def:
  dest_Var (expdecTysig a b) = SOME (a,b) ∧
  dest_Var _ = NONE -/
def dest_Var : expdecAST → Option (string × tyAST)
  | .expdecTysig a b => some (a,b)
  | _ => none
/- HOL4: Definition hidden_def:
  hidden x = x + 5:num -/
def hidden (x : Nat) := x+5
/- HOL4: Definition uses_hidden1_def:
  uses_hidden1 x = hidden x -/
def uses_hidden1 := hidden
/- HOL4: Definition uses_hidden2_def:
  uses_hidden2 x = hidden x * uses_hidden1 x -/
def uses_hidden2 (x : Nat) := hidden x * uses_hidden1 x
/- HOL4: Definition ZIP2_def:
  (ZIP2 ([],[]) z = []) /\
  (ZIP2 (x::xs,y::ys) z = (x,y) :: ZIP2 (xs, ys) (5:int)) -/
def ZIP2 : List α × List β → Int → List (α × β)
  | ([],[]), _ => []
  | (x::xs,y::ys), _ => (x,y)::ZIP2 (xs,ys) 5
  | p,z => Classical.choice (inferInstance : Nonempty (List α × List β → Int → List (α × β))) p z
/- HOL4: Definition AEVERY_AUX_def:
  (AEVERY_AUX aux P [] = T) /\
  (AEVERY_AUX aux P ((x:'a,y:'b)::xs) =
     if MEMBER x aux then AEVERY_AUX aux P xs else
       P (x,y) /\ AEVERY_AUX (x::aux) P xs) -/
def AEVERY_AUX (aux : List α) (P : α × β → Prop) : List (α × β) → Prop
  | [] => True
  | (x,y)::xs => if MEMBER x aux then AEVERY_AUX aux P xs else P (x,y) ∧ AEVERY_AUX (x::aux) P xs
/- HOL4: Definition ADEL_def:
  (ADEL [] z = []) /\
  (ADEL ((x:'a,y:'b)::xs) z = if x = z then ADEL xs z else (x,y)::ADEL xs z) -/
def ADEL : List (α × β) → α → List (α × β)
  | [], _ => []
  | (x,y)::xs, z => if x = z then ADEL xs z else (x,y)::ADEL xs z
/- HOL4: Definition ZIP4_def:
  ZIP4 xs = ZIP2 xs 6 -/
def ZIP4 (p : List α × List β) := ZIP2 p 6
/- HOL4: ∀a0 a1.
    zip2_side a0 a1 ⇔
    (a0 = ([],[]) ∨ ∃x2_ys_ x1_y_ xs x. a0 = (x::xs,x1_y_::x2_ys_)) ∧
    ∀x10_v8_ x9_v7_.
      a0 = (x10_v8_,x9_v7_) ⇒
      ∀x8_v6_ x7_v5_.
        (x10_v8_ = [] ⇒ ∀x4_v2_ x3_v1_. x9_v7_ = x4_v2_::x3_v1_ ⇒ F) ∧
        (x10_v8_ = x8_v6_::x7_v5_ ⇒
         ∀x6_v4_ x5_v3_. (x9_v7_ = [] ⇒ F) ∧ (x9_v7_ = x6_v4_::x5_v3_ ⇒ T ∧ zip2_side (x7_v5_,x5_v3_) 5)) -/
def zip2_side (p : List α × List β) (_ : Int) := p.1.length = p.2.length
/- HOL4: ∀v1. zip4_side v1 ⇔ zip2_side v1 6 -/
def zip4_side (p : List α × List β) := zip2_side p 6
/- HOL4: ∀a0.
    last_side a0 ⇔
    ((∃x1_h_. a0 = [x1_h_]) ∨ ∃x3_t_ x2_h_. a0 = x2_h_::x3_t_) ∧
    ∀x5_v2_ x4_v1_. (a0 = [] ⇒ F) ∧ (a0 = x5_v2_::x4_v1_ ⇒ x4_v1_ ≠ [] ⇒ T ∧ last_side x4_v1_) -/
def last_side (xs : List α) := xs ≠ []
/- HOL4: ∀v. the_side v ⇔ v ≠ NONE ∧ ∃x. v = SOME x -/
def the_side (x : Option α) := x ≠ none
/- HOL4: Definition char_to_byte_def:
  char_to_byte c = (n2w (ORD c) : word8) -/
def char_to_byte (c : char) : word8 := n2w (ORD c)
/- HOL4: Definition rose_flatten_def:
  rose_flatten (RoseLeaf n) = [n] ∧
  rose_flatten (RoseNode n ts) = n :: FLAT (MAP rose_flatten ts) -/
def rose_flatten : rose_tree → List Nat
  | .RoseLeaf n => [n]
  | .RoseNode n ts => n :: (ts.map rose_flatten).flatten
/- HOL4: Definition rose_label_def:
  rose_label k (RoseLeaf n) = [k + n] ∧
  rose_label k (RoseNode n ts) = (k + n) :: FLAT (MAP (rose_label (k + 1)) ts) -/
def rose_label (k : Nat) : rose_tree → List Nat
  | .RoseLeaf n => [k+n]
  | .RoseNode n ts => (k+n) :: (ts.map (rose_label (k+1))).flatten
mutual
/- HOL4: Definition list_data_length_def:
  (list_data_length1 (LeafData n) = n) /\
  (list_data_length1 (ListData ds) = list_data_length2 ds) /\
  (list_data_length2 [] = 0n) /\
  (list_data_length2 (d::ds) = list_data_length1 d + list_data_length2 ds) -/
def list_data_length1 : list_data → Nat
  | .LeafData n => n
  | .ListData ds => list_data_length2 ds
/- HOL4: Definition list_data_length_def:
  (list_data_length1 (LeafData n) = n) /\
  (list_data_length1 (ListData ds) = list_data_length2 ds) /\
  (list_data_length2 [] = 0n) /\
  (list_data_length2 (d::ds) = list_data_length1 d + list_data_length2 ds) -/
def list_data_length2 : List list_data → Nat
  | [] => 0
  | d::ds => list_data_length1 d + list_data_length2 ds
end
mutual
/- HOL4: Definition pexp_measure_def:
  (pexp_count (PLit n) = n) /\
  (pexp_count (PCon opt es) = pexp_counts es) /\
  (pexp_count (PMat e pes) = pexp_count e + pexp_count_pes pes) /\
  (pexp_counts [] = 0) /\
  (pexp_counts (e::es) = pexp_count e + pexp_counts es) /\
  (pexp_count_pes [] = 0) /\
  (pexp_count_pes ((n,e)::pes) = n + pexp_count e + pexp_count_pes pes) -/
def pexp_count : pexp → Nat
  | .PLit n => n
  | .PCon _ es => pexp_counts es
  | .PMat e ps => pexp_count e + pexp_count_pes ps
/- HOL4: Definition pexp_measure_def:
  (pexp_count (PLit n) = n) /\
  (pexp_count (PCon opt es) = pexp_counts es) /\
  (pexp_count (PMat e pes) = pexp_count e + pexp_count_pes pes) /\
  (pexp_counts [] = 0) /\
  (pexp_counts (e::es) = pexp_count e + pexp_counts es) /\
  (pexp_count_pes [] = 0) /\
  (pexp_count_pes ((n,e)::pes) = n + pexp_count e + pexp_count_pes pes) -/
def pexp_counts : List pexp → Nat
  | [] => 0
  | x::xs => pexp_count x + pexp_counts xs
/- HOL4: Definition pexp_measure_def:
  (pexp_count (PLit n) = n) /\
  (pexp_count (PCon opt es) = pexp_counts es) /\
  (pexp_count (PMat e pes) = pexp_count e + pexp_count_pes pes) /\
  (pexp_counts [] = 0) /\
  (pexp_counts (e::es) = pexp_count e + pexp_counts es) /\
  (pexp_count_pes [] = 0) /\
  (pexp_count_pes ((n,e)::pes) = n + pexp_count e + pexp_count_pes pes) -/
def pexp_count_pes : List (Nat × pexp) → Nat
  | [] => 0
  | (n,e)::ps => n + pexp_count e + pexp_count_pes ps
end
/- HOL4: Definition bar_def:
  bar = []:'a list -/
def bar : List α := []
/- HOL4: Definition foo1_def:
  foo1 = if bar = []:'a list then [] else []:'a list -/
def foo1 : List α := []
/- HOL4: Definition foo2_def:
  foo2 = 4:num -/
def foo2 : Nat := 4
/- HOL4: Definition foo_def:
  foo (k:num) n =
  if n = 0 then []
  else if n ≤ 256n then [k]
  else foo (k+1) (n-256) -/
def foo (k n : Nat) : List Nat :=
  if n = 0 then [] else if n ≤ 256 then [k] else foo (k+1) (n-256)
termination_by n
/- HOL4: Definition and_pre_def:
  and_pre x ⇔ x <> 0i ∧ 2 / x > 0 -/
def and_pre (x : Int) := x ≠ 0 ∧ int_div 2 x > 0
/- HOL4: Definition or_pre_def:
  or_pre x = if (x = 0) \/ 2 / x > 0 then and_pre x \/ 0 < x else x < 0 -/
def or_pre (x : Int) := if x = 0 ∨ int_div 2 x > 0 then and_pre x ∨ 0 < x else x < 0
/- HOL4: Definition shift_test_def:
  shift_test (x:word64) y = arith_shift_right x y -/
def shift_test (x : word64) (y : Nat) := misc.arith_shift_right x y
/- HOL4: arith_shift_right_ind ⇔
  ∀P. (∀v1 v2.
         (∀x1_n_.
            v2 = SUC x1_n_ ⇒
            ¬(v1 = 0w ∨ SUC x1_n_ > 64 ∧ ¬word_msb v1) ⇒
            ¬(v1 = 0xFFFFFFFFFFFFFFFFw ∨ SUC x1_n_ > 64 ∧ word_msb v1) ⇒
            (SUC x1_n_ > 32 ⇒ P (v1 ≫ 32) (SUC x1_n_ − 32) ∧ 32 ≤ SUC x1_n_) ∧
            (¬(SUC x1_n_ > 32) ⇒
             (SUC x1_n_ > 16 ⇒ P (v1 ≫ 16) (SUC x1_n_ − 16) ∧ 16 ≤ SUC x1_n_) ∧
             (¬(SUC x1_n_ > 16) ⇒
              (SUC x1_n_ > 8 ⇒ P (v1 ≫ 8) (SUC x1_n_ − 8) ∧ 8 ≤ SUC x1_n_) ∧
              (¬(SUC x1_n_ > 8) ⇒ P (v1 ≫ 1) (SUC x1_n_ − 1) ∧ 1 ≤ SUC x1_n_)))) ⇒
         P v1 v2) ⇒
      ∀v1 v2. P v1 v2 -/
def arith_shift_right_ind :=
  ∀ P : word64 → Nat → Prop, (∀ x n,
    (∀ k, n = k+1 → ¬(x = 0 ∨ k+1 > 64 ∧ ¬word_msb x) → ¬(x = -1 ∨ k+1 > 64 ∧ word_msb x) →
      let step := fun m => P (word_asr x m) (k+1-m) ∧ m ≤ k+1
      if k+1 > 32 then step 32 else if k+1 > 16 then step 16 else if k+1 > 8 then step 8 else step 1) →
    P x n) → ∀ x n, P x n
/- HOL4: Definition test_def:
  test ids = D (F ids.f) (V ids.v) -/
def test (ids : idrec α) : t α := .D (.F ids.f) (.V ids.v)
/- HOL4: Definition test1_def:
  test1 f = float64_add f f -/
def test1 (f : F64) := float64_add f f
/- HOL4: Definition test2_def:
  test2 f1 f2 f3 = float64_fma f1 f2 f3 -/
def test2 := float64_fma
/- HOL4: Definition test3_def:
  test3 x =
  (case x of
   | AA1 => [()]
   | BB1 x => test3 x ++ [()]
   | CC1 NONE => []
   | CC1 (SOME x) => test3 x ++ REVERSE (test3 x)
   | DD1 tts =>
       (case tts of
        | [] => [(); ()]
        | (tt :: tts) => test3 (DD1 tts) ++ test3 tt)
   | EE1 (x, y) => REVERSE (test3 x) ++ test3 y) -/
def test3 : tt → List Unit
  | .AA1 => [()]
  | .BB1 x => test3 x ++ [()]
  | .CC1 none => []
  | .CC1 (some x) => test3 x ++ (test3 x).reverse
  | .DD1 [] => [(),()]
  | .DD1 (x::xs) => test3 (.DD1 xs) ++ test3 x
  | .EE1 (x,y) => (test3 x).reverse ++ test3 y
termination_by x => sizeOf x
decreasing_by all_goals simp_wf <;> omega
/- HOL4: ∀P. (∀x. (∀v2 tt tts. x = DD1 v2 ∧ v2 = tt::tts ⇒ P tt) ∧ (∀v2 tt tts. x = DD1 v2 ∧ v2 = tt::tts ⇒ P (DD1 tts)) ∧
           (∀v1 x'. x = CC1 v1 ∧ v1 = SOME x' ⇒ P x') ∧ (∀v3 x'' y. x = EE1 v3 ∧ v3 = (x'',y) ⇒ P y) ∧
           (∀v3 x'' y. x = EE1 v3 ∧ v3 = (x'',y) ⇒ P x'') ∧ (∀x'. x = BB1 x' ⇒ P x') ⇒
           P x) ⇒
      ∀v. P v -/
def test3_ind :=
  ∀ P : tt → Prop, (∀ x, ((∀ y, x = .BB1 y → P y) ∧ (∀ y, x = .CC1 (some y) → P y) ∧
    (∀ y ys, x = .DD1 (y::ys) → P (.DD1 ys) ∧ P y) ∧ (∀ y z, x = .EE1 (y,z) → P y ∧ P z)) → P x) → ∀ x, P x
/- HOL4: Definition my_fun_def:
  (my_fun my_case1 = 0n) /\ (my_fun my_case2 = 1n) /\
                         (my_fun my_case3 = 2n) -/
def my_fun : my_type → Nat
  | .my_case1 => 0
  | .my_case2 => 1
  | .my_case3 => 2
/- HOL4: Definition map_again_def:
  map_again f [] = []
  /\ map_again f (x :: xs) = f x :: map_again f xs -/
def map_again (f : α → β) (xs : List α) := xs.map f
/- HOL4: Definition inc_list_def:
  inc_list xs = map_again (\x. x + SUC 0) xs -/
def inc_list (xs : List Nat) := map_again (fun x => x+1) xs
/- HOL4: Definition hidden_f1_def:
  hidden_f1 xs = REVERSE xs ++ [()] -/
def hidden_f1 (xs : List Unit) := xs.reverse ++ [()]
/- HOL4: Definition global_f2_def:
  global_f2 xs = hidden_f1 xs ++ [()] -/
def global_f2 (xs : List Unit) := hidden_f1 xs ++ [()]
/- HOL4: Definition hidden_f3_def:
  hidden_f3 xs = global_f2 (hidden_f1 xs) -/
def hidden_f3 (xs : List Unit) := global_f2 (hidden_f1 xs)
/- HOL4: Definition module_f4_def:
  module_f4 xs = hidden_f3 (global_f2 xs) -/
def module_f4 (xs : List Unit) := hidden_f3 (global_f2 xs)
/- HOL4: Definition module_f5_def:
  module_f5 xs = module_f4 xs -/
def module_f5 (xs : List Unit) := module_f4 xs
/- HOL4: Definition global_f6_def:
  global_f6 xs = module_f5 xs ++ module_f4 xs -/
def global_f6 (xs : List Unit) := module_f5 xs ++ module_f4 xs
/- HOL4: Definition m1_m2_f_def:
  m1_m2_f i = SUC 1 + i -/
def m1_m2_f (i : Nat) := Nat.succ 1 + i
/- HOL4: Definition m1_m3_f_def:
  m1_m3_f i = m1_m2_f (SUC i) -/
def m1_m3_f (i : Nat) := m1_m2_f (Nat.succ i)
/- HOL4: Definition m1_f_def:
  m1_f i = m1_m2_f (m1_m3_f i) -/
def m1_f (i : Nat) := m1_m2_f (m1_m3_f i)
/- HOL4: Definition m4_f_def:
  m4_f i = m1_f i + m1_m3_f (m1_m2_f i) -/
def m4_f (i : Nat) := m1_f i + m1_m3_f (m1_m2_f i)
/- HOL4: Definition m4_m5_f_def:
  m4_m5_f i = m1_f i + m4_f i + m1_m2_f i -/
def m4_m5_f (i : Nat) := m1_f i + m4_f i + m1_m2_f i

/- HOL4: Definition str_ex1_def:
  str_ex1 s1 s2 = if LENGTH s1 = 0 then "Hello!" else
                  if EL 0 s1 = #"\n" then s1 else STRCAT s1 s2 -/
def str_ex1 (s t : string) := if s.length = 0 then HOL.lit "Hello!" else if EL 0 s = CHR 10 then s else s ++ t
/- HOL4: Definition str_ex2_def:
  str_ex2 s1 = MAP ORD (str_ex1 s1 "Test") -/
def str_ex2 (s : string) := (str_ex1 s (HOL.lit "Test")).map ORD
/- HOL4: Definition str_ex3_def:
  str_ex3 s1 = MAP ORD (EXPLODE (str_ex1 s1 "Test")) -/
def str_ex3 := str_ex2
/- HOL4: Definition str_ex4_def:
  str_ex4 s1 = MAP CHR (str_ex3 s1) -/
def str_ex4 (s : string) := (str_ex3 s).map CHR
/- HOL4: Definition str_ex5_def:
  str_ex5 s1 = if s1 = "Hello" then "There!" else IMPLODE (MAP CHR (str_ex3 s1)) -/
def str_ex5 (s : string) := if s = HOL.lit "Hello" then HOL.lit "There!" else str_ex4 s
/- HOL4: Definition str_ex6_def:
  str_ex6 s <=>
    s <> "before" /\ s <> "div" /\ s <> "mod" /\ s <> "o" ∧
    if s = "" then T else HD s = #" " -/
def str_ex6 (s : string) :=
  s ≠ HOL.lit "before" ∧ s ≠ HOL.lit "div" ∧ s ≠ HOL.lit "mod" ∧ s ≠ HOL.lit "o" ∧ (s = [] ∨ HD s = CHR 32)
/- HOL4: ∀v1 v2. str_ex1_side v1 v2 ⇔ v1 ≠ "" ⇒ 0 < STRLEN v1 -/
def str_ex1_side (s _ : string) := s ≠ [] → 0 < s.length
/- HOL4: ∀v2. str_ex4_side v2 ⇔ ∀v1. MEM v1 (str_ex3 v2) ⇒ v1 < 256 -/
def str_ex4_side (s : string) := ∀ i ∈ str_ex3 s, i < 256
/- HOL4: ∀v2. str_ex5_side v2 ⇔ v2 ≠ "Hello" ⇒ ∀v1. MEM v1 (str_ex3 v2) ⇒ v1 < 256 -/
def str_ex5_side (s : string) := s ≠ HOL.lit "Hello" → str_ex4_side s
/- HOL4: Definition id_to_string_def:
  id_to_string (Short s) = implode s /\
  id_to_string (Long x id) = concat [implode x; implode "."; id_to_string id] -/
def id_to_string : «namespace».id string string → mlstring
  | .Short s => implode s
  | .Long x n => mlstring.concat [implode x,mlit ".",id_to_string n]
/- HOL4: Definition chop_str_def:
  chop_str [] = [] /\
  chop_str xs = StrLit (TAKE 5 xs) :: chop_str (DROP 5 xs) -/
def chop_str (s : string) : List oldlit :=
  if s = [] then [] else .StrLit (s.take 5) :: chop_str (s.drop 5)
termination_by s.length
decreasing_by simp; have : 0 < s.length := List.length_pos_iff.mpr (by assumption); omega
/- HOL4: Definition foo_sub_def:
  foo_sub (x:num) y = x - y -/
def foo_sub (x y : Nat) := x-y
/- HOL4: ∀v1 v2. foo_sub_side v1 v2 ⇔ v2 ≤ v1 -/
def foo_sub_side (x y : Nat) := y ≤ x
/- HOL4: Definition char_at_def:
  char_at s n = strsub s n -/
def char_at := strsub
/- HOL4: Definition char_at_unsafe_def:
  char_at_unsafe s n = strsub_unsafe s n -/
def char_at_unsafe := strsub_unsafe
/- HOL4: ∀v2 v1. char_at_side v2 v1 ⇔ v1 < strlen v2 -/
def char_at_side (s : mlstring) (i : Nat) := i < strlen s
/- HOL4: ∀v2 v1. char_at_unsafe_side v2 v1 ⇔ v1 < strlen v2 -/
def char_at_unsafe_side := char_at_side
/- HOL4: Definition count_char_def:
  count_char c s i =
    if i < strlen s then
      (if strsub_unsafe s i = c then 1 else 0) + count_char c s (i + 1)
    else 0n -/
def count_char (c : char) (s : mlstring) (i : Nat) : Nat :=
  if i < strlen s then (if strsub_unsafe s i = c then 1 else 0) + count_char c s (i+1) else 0
termination_by strlen s - i
decreasing_by omega
/- HOL4: Definition smallnum_div_test_def:
  smallnum_div_test x y = smallnum_div x y -/
def smallnum_div_test (x y : Nat) := smallnum_div x y
/- HOL4: ∀v1 v2. smallnum_div_test_side v1 v2 ⇔ index_in_bounds NONE (&v1) ∧ index_in_bounds NONE (&v2) ∧ v2 ≠ 0 -/
def smallnum_div_test_side (x y : Nat) :=
  index_in_bounds none x ∧ index_in_bounds none y ∧ y ≠ 0
/- HOL4: Definition smallint_div_test_def:
  smallint_div_test x y = smallint_div x y -/
def smallint_div_test (x y : Int) := smallint_div x y
/- HOL4: ∀v1 v2.
    smallint_div_test_side v1 v2 ⇔
    index_in_bounds NONE v1 ∧ index_in_bounds NONE v2 ∧ index_in_bounds NONE (v1 / v2) ∧ v2 ≠ 0 -/
def smallint_div_test_side (x y : Int) :=
  index_in_bounds none x ∧ index_in_bounds none y ∧ index_in_bounds none (int_div x y) ∧ y ≠ 0
/- HOL4: Definition smallnum_add_vec_test_def:
  smallnum_add_vec_test x y witness = smallnum_add_vec x y witness -/
def smallnum_add_vec_test (x y : Nat) (w : regexp_compiler.vector α) := smallnum_add_vec x y w
/- HOL4: ∀v2 v3 v1.
    smallnum_add_vec_test_side v2 v3 v1 ⇔
    index_in_bounds (SOME (256 * length v1)) (&v2) ∧ index_in_bounds (SOME (256 * length v1)) (&v3) ∧
    index_in_bounds (SOME (256 * length v1)) (&(v2 + v3)) -/
def smallnum_add_vec_test_side (x y : Nat) (w : regexp_compiler.vector α) :=
  index_in_bounds (some (256 * regexp_compiler.length w)) x ∧ index_in_bounds (some (256 * regexp_compiler.length w)) y ∧ index_in_bounds (some (256 * regexp_compiler.length w)) (↑(x+y : Nat))
/- HOL4: Definition smallint_lt_vec_test_def:
  smallint_lt_vec_test x y witness = smallint_lt_vec x y witness -/
def smallint_lt_vec_test (x y : Int) (w : regexp_compiler.vector α) := smallint_lt_vec x y w
/- HOL4: ∀v2 v3 v1.
    smallint_lt_vec_test_side v2 v3 v1 ⇔
    index_in_bounds (SOME (256 * length v1)) v2 ∧ index_in_bounds (SOME (256 * length v1)) v3 -/
def smallint_lt_vec_test_side (x y : Int) (w : regexp_compiler.vector α) :=
  index_in_bounds (some (256 * regexp_compiler.length w)) x ∧ index_in_bounds (some (256 * regexp_compiler.length w)) y
/- HOL4: Definition smallnum_sub_pre_test_def:
  smallnum_sub_pre_test i j (witness:num vector) =
    (smallnum_sub i j, smallnum_sub_vec i j witness) -/
def smallnum_sub_pre_test (x y : Nat) (w : regexp_compiler.vector Nat) := (smallnum_sub x y, smallnum_sub_vec x y w)
/- HOL4: ∀v1 v2 v3.
    smallnum_sub_pre_test_side v1 v2 v3 ⇔
    (index_in_bounds (SOME (256 * length v3)) (&v1) ∧ index_in_bounds (SOME (256 * length v3)) (&v2) ∧ v2 ≤ v1) ∧
    index_in_bounds NONE (&v1) ∧ index_in_bounds NONE (&v2) ∧ v2 ≤ v1 -/
def smallnum_sub_pre_test_side (x y : Nat) (w : regexp_compiler.vector Nat) :=
  index_in_bounds (some (256 * regexp_compiler.length w)) x ∧ index_in_bounds (some (256 * regexp_compiler.length w)) y ∧ y ≤ x ∧
  index_in_bounds none x ∧ index_in_bounds none y ∧ y ≤ x
/- HOL4: Definition smallnum_div_pre_test_def:
  smallnum_div_pre_test i j (witness:num vector) =
    (smallnum_div i j, smallnum_div_vec i j witness) -/
def smallnum_div_pre_test (x y : Nat) (w : regexp_compiler.vector Nat) := (smallnum_div x y, smallnum_div_vec x y w)
/- HOL4: ∀v1 v2 v3.
    smallnum_div_pre_test_side v1 v2 v3 ⇔
    (index_in_bounds (SOME (256 * length v3)) (&v1) ∧ index_in_bounds (SOME (256 * length v3)) (&v2) ∧ v2 ≠ 0) ∧
    index_in_bounds NONE (&v1) ∧ index_in_bounds NONE (&v2) ∧ v2 ≠ 0 -/
def smallnum_div_pre_test_side (x y : Nat) (w : regexp_compiler.vector Nat) :=
  index_in_bounds (some (256 * regexp_compiler.length w)) x ∧ index_in_bounds (some (256 * regexp_compiler.length w)) y ∧ y ≠ 0 ∧
  index_in_bounds none x ∧ index_in_bounds none y ∧ y ≠ 0
/- HOL4: Definition smallnum_mod_pre_test_def:
  smallnum_mod_pre_test i j (witness:num vector) =
    (smallnum_mod i j, smallnum_mod_vec i j witness) -/
def smallnum_mod_pre_test (x y : Nat) (w : regexp_compiler.vector Nat) := (smallnum_mod x y, smallnum_mod_vec x y w)
/- HOL4: ∀v1 v2 v3.
    smallnum_mod_pre_test_side v1 v2 v3 ⇔
    (index_in_bounds (SOME (256 * length v3)) (&v1) ∧ index_in_bounds (SOME (256 * length v3)) (&v2) ∧ v2 ≠ 0) ∧
    index_in_bounds NONE (&v1) ∧ index_in_bounds NONE (&v2) ∧ v2 ≠ 0 -/
def smallnum_mod_pre_test_side (x y : Nat) (w : regexp_compiler.vector Nat) :=
  index_in_bounds (some (256 * regexp_compiler.length w)) x ∧ index_in_bounds (some (256 * regexp_compiler.length w)) y ∧ y ≠ 0 ∧
  index_in_bounds none x ∧ index_in_bounds none y ∧ y ≠ 0
/- HOL4: Definition smallint_div_pre_test_def:
  smallint_div_pre_test i j (witness:num vector) =
    (smallint_div i j, smallint_div_vec i j witness) -/
def smallint_div_pre_test (x y : Int) (w : regexp_compiler.vector Nat) := (smallint_div x y, smallint_div_vec x y w)
/- HOL4: ∀v1 v2 v3.
    smallint_div_pre_test_side v1 v2 v3 ⇔
    (index_in_bounds (SOME (256 * length v3)) v1 ∧ index_in_bounds (SOME (256 * length v3)) v2 ∧
     index_in_bounds (SOME (256 * length v3)) (v1 / v2) ∧ v2 ≠ 0) ∧ index_in_bounds NONE v1 ∧ index_in_bounds NONE v2 ∧
    index_in_bounds NONE (v1 / v2) ∧ v2 ≠ 0 -/
def smallint_div_pre_test_side (x y : Int) (w : regexp_compiler.vector Nat) :=
  index_in_bounds (some (256 * regexp_compiler.length w)) x ∧ index_in_bounds (some (256 * regexp_compiler.length w)) y ∧ index_in_bounds (some (256 * regexp_compiler.length w)) (int_div x y) ∧ y ≠ 0 ∧
  index_in_bounds none x ∧ index_in_bounds none y ∧ index_in_bounds none (int_div x y) ∧ y ≠ 0
/- HOL4: Definition smallint_mod_pre_test_def:
  smallint_mod_pre_test i j (witness:num vector) =
    (smallint_mod i j, smallint_mod_vec i j witness) -/
def smallint_mod_pre_test (x y : Int) (w : regexp_compiler.vector Nat) := (smallint_mod x y, smallint_mod_vec x y w)
/- HOL4: ∀v1 v2 v3.
    smallint_mod_pre_test_side v1 v2 v3 ⇔
    (index_in_bounds (SOME (256 * length v3)) v1 ∧ index_in_bounds (SOME (256 * length v3)) v2 ∧ v2 ≠ 0) ∧
    index_in_bounds NONE v1 ∧ index_in_bounds NONE v2 ∧ v2 ≠ 0 -/
def smallint_mod_pre_test_side (x y : Int) (w : regexp_compiler.vector Nat) :=
  index_in_bounds (some (256 * regexp_compiler.length w)) x ∧ index_in_bounds (some (256 * regexp_compiler.length w)) y ∧ y ≠ 0 ∧
  index_in_bounds none x ∧ index_in_bounds none y ∧ y ≠ 0
/- HOL4: Definition smallnum_sub_str_pre_test_def:
  smallnum_sub_str_pre_test i j witness = smallnum_sub_str i j witness -/
def smallnum_sub_str_pre_test (x y : Nat) (w : mlstring) := smallnum_sub_str x y w
/- HOL4: ∀v1 v2 v3.
    smallnum_sub_str_pre_test_side v1 v2 v3 ⇔
    index_in_bounds (SOME (32 * strlen v3)) (&v1) ∧ index_in_bounds (SOME (32 * strlen v3)) (&v2) ∧ v2 ≤ v1 -/
def smallnum_sub_str_pre_test_side (x y : Nat) (w : mlstring) :=
  index_in_bounds (some (32 * strlen w)) x ∧ index_in_bounds (some (32 * strlen w)) y ∧ y ≤ x
/- HOL4: Definition smallnum_div_str_pre_test_def:
  smallnum_div_str_pre_test i j witness = smallnum_div_str i j witness -/
def smallnum_div_str_pre_test (x y : Nat) (w : mlstring) := smallnum_div_str x y w
/- HOL4: ∀v1 v2 v3.
    smallnum_div_str_pre_test_side v1 v2 v3 ⇔
    index_in_bounds (SOME (32 * strlen v3)) (&v1) ∧ index_in_bounds (SOME (32 * strlen v3)) (&v2) ∧ v2 ≠ 0 -/
def smallnum_div_str_pre_test_side (x y : Nat) (w : mlstring) :=
  index_in_bounds (some (32 * strlen w)) x ∧ index_in_bounds (some (32 * strlen w)) y ∧ y ≠ 0
/- HOL4: Definition smallnum_mod_str_pre_test_def:
  smallnum_mod_str_pre_test i j witness = smallnum_mod_str i j witness -/
def smallnum_mod_str_pre_test (x y : Nat) (w : mlstring) := smallnum_mod_str x y w
/- HOL4: ∀v1 v2 v3.
    smallnum_mod_str_pre_test_side v1 v2 v3 ⇔
    index_in_bounds (SOME (32 * strlen v3)) (&v1) ∧ index_in_bounds (SOME (32 * strlen v3)) (&v2) ∧ v2 ≠ 0 -/
def smallnum_mod_str_pre_test_side (x y : Nat) (w : mlstring) :=
  index_in_bounds (some (32 * strlen w)) x ∧ index_in_bounds (some (32 * strlen w)) y ∧ y ≠ 0
/- HOL4: Definition smallint_div_str_pre_test_def:
  smallint_div_str_pre_test i j witness = smallint_div_str i j witness -/
def smallint_div_str_pre_test (x y : Int) (w : mlstring) := smallint_div_str x y w
/- HOL4: ∀v1 v2 v3.
    smallint_div_str_pre_test_side v1 v2 v3 ⇔
    index_in_bounds (SOME (32 * strlen v3)) v1 ∧ index_in_bounds (SOME (32 * strlen v3)) v2 ∧
    index_in_bounds (SOME (32 * strlen v3)) (v1 / v2) ∧ v2 ≠ 0 -/
def smallint_div_str_pre_test_side (x y : Int) (w : mlstring) :=
  index_in_bounds (some (32 * strlen w)) x ∧ index_in_bounds (some (32 * strlen w)) y ∧ index_in_bounds (some (32 * strlen w)) (int_div x y) ∧ y ≠ 0
/- HOL4: Definition smallint_mod_str_pre_test_def:
  smallint_mod_str_pre_test i j witness = smallint_mod_str i j witness -/
def smallint_mod_str_pre_test (x y : Int) (w : mlstring) := smallint_mod_str x y w
/- HOL4: ∀v1 v2 v3.
    smallint_mod_str_pre_test_side v1 v2 v3 ⇔
    index_in_bounds (SOME (32 * strlen v3)) v1 ∧ index_in_bounds (SOME (32 * strlen v3)) v2 ∧ v2 ≠ 0 -/
def smallint_mod_str_pre_test_side (x y : Int) (w : mlstring) :=
  index_in_bounds (some (32 * strlen w)) x ∧ index_in_bounds (some (32 * strlen w)) y ∧ y ≠ 0
/- HOL4: Definition smallint_lt_str_pre_test_def:
  smallint_lt_str_pre_test i j witness = smallint_lt_str i j witness -/
def smallint_lt_str_pre_test (x y : Int) (w : mlstring) := smallint_lt_str x y w
/- HOL4: ∀v1 v2 v3.
    smallint_lt_str_pre_test_side v1 v2 v3 ⇔
    index_in_bounds (SOME (32 * strlen v3)) v1 ∧ index_in_bounds (SOME (32 * strlen v3)) v2 -/
def smallint_lt_str_pre_test_side (x y : Int) (w : mlstring) :=
  index_in_bounds (some (32 * strlen w)) x ∧ index_in_bounds (some (32 * strlen w)) y

/- HOL4: Definition ptr_eq_fast_eq_def:
  ptr_eq_fast_eq (xs:num list) ys = if ptr_eq xs ys then T else xs = ys -/
def ptr_eq_fast_eq (x y : List Nat) := if ptr_eq x y then True else x = y
/- HOL4: Definition ptr_eq_pre_test_def:
  ptr_eq_pre_test (x:num) y = if ptr_eq x y then x else y + 1 -/
def ptr_eq_pre_test (x y : Nat) := if ptr_eq x y then x else y+1
/- HOL4: ∀v1 v2. ptr_eq_pre_test_side v1 v2 ⇔ v1 ≠ v2 -/
def ptr_eq_pre_test_side (x y : Nat) := x ≠ y
/- HOL4: Definition assert_shape_test_def:
  assert_shape_test (xs:(mlstring # num) list) =
    LENGTH (assert_shape (ListA (TupleA [PrimA StrT; PrimA IntT])) xs) -/
def assert_shape_test (xs : List (mlstring × Nat)) := (assert_shape (ListA (TupleA [PrimA StrT,PrimA IntT])) xs).length
/- HOL4: Definition assert_cons_test_def:
  assert_cons_test (x:shape_test) =
    assert_shape (ConsA (Short «ShapeTestA»)) x -/
def assert_cons_test (x : shape_test) := assert_shape (ConsA (Short (mlit "ShapeTestA"))) x
/- HOL4: Definition assert_cons_list_test_def:
  assert_cons_list_test (ys:shape_test list) =
    LENGTH (assert_shape (ListA (ConsA (Short «ShapeTestB»))) ys) -/
def assert_cons_list_test (xs : List shape_test) := (assert_shape (ListA (ConsA (Short (mlit "ShapeTestB")))) xs).length
/- HOL4: Definition ptr_eq_pair_fast_def:
  ptr_eq_pair_fast (xs:num list) ys x y =
    if ptr_eq xs ys ∧ ptr_eq (x + 1:num) (y + 1)
    then (xs,x + 1) else (ys,y + 1) -/
def ptr_eq_pair_fast (xs ys : List Nat) (x y : Nat) :=
  if ptr_eq xs ys ∧ ptr_eq (x+1) (y+1) then (xs,x+1) else (ys,y+1)
/- HOL4: Definition ptr_eq_guard_fast_def:
  ptr_eq_guard_fast (xs:num list) ys ready =
    if ptr_eq xs ys ∧ ready then T else xs = ys ∧ ready -/
def ptr_eq_guard_fast (xs ys : List Nat) (r : Prop) := if ptr_eq xs ys ∧ r then True else xs = ys ∧ r
/- HOL4: Definition ptr_eq_many_guard_fast_def:
  ptr_eq_many_guard_fast (xs:num list) ys (zs:num list) ws (n:num) m ready =
    if ptr_eq xs ys ∧ ptr_eq zs ws ∧ ptr_eq n m ∧ ready
    then (xs,zs,n) else (ys,ws,m) -/
def ptr_eq_many_guard_fast (xs ys zs ws : List Nat) (n m : Nat) (r : Prop) :=
  if ptr_eq xs ys ∧ ptr_eq zs ws ∧ ptr_eq n m ∧ r then (xs,zs,n) else (ys,ws,m)
/- HOL4: Definition ptr_eq_grouped_guard_fast_def:
  ptr_eq_grouped_guard_fast (x:num) y (z:num) w (n:num) m =
    if (ptr_eq x y ∧ ptr_eq z w) ∧ (n <= m ∧ m <= n)
    then T else x = y ∧ z = w ∧ (n <= m ∧ m <= n) -/
def ptr_eq_grouped_guard_fast (x y z w n m : Nat) :=
  if (ptr_eq x y ∧ ptr_eq z w) ∧ (n ≤ m ∧ m ≤ n) then True else x = y ∧ z = w ∧ n ≤ m ∧ m ≤ n
/- HOL4: Definition ptr_eq_conj_pre_test_def:
  ptr_eq_conj_pre_test (x:num) y (z:num) w ready =
    if ptr_eq x y ∧ ptr_eq z w ∧ ready then x else x + 1 -/
def ptr_eq_conj_pre_test (x y z w : Nat) (r : Prop) :=
  if ptr_eq x y ∧ ptr_eq z w ∧ r then x else x+1
/- HOL4: ∀v3 v4 v5 v2 v1. ptr_eq_conj_pre_test_side v3 v4 v5 v2 v1 ⇔ v3 = v4 ∧ v5 = v2 ⇒ ¬v1 -/
def ptr_eq_conj_pre_test_side (x y z w : Nat) (r : Prop) := x = y ∧ z = w → ¬r

mutual
/- HOL4: (∀x_1_x1_1_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndTip x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Indtip» 3 0)) [v3_1] ∧ a x_1_x1_1_ v3_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndBranch x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Indbranch» 3 1)) [v2_1; v2_2] ∧
       ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_3_x2_1_ v2_1 ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_2_x2_2_ v2_2) ∧
  (∀x_4_x3_1_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndLink x_4_x3_1_) v ⇔
     ∃v1_1.
       v = Conv (SOME (TypeStamp «Indlink» 3 2)) [v1_1] ∧
       OPTION_TYPE (ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a) x_4_x3_1_ v1_1) ∧
  (∀a v. ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a IndAuxTip v ⇔ v = Conv (SOME (TypeStamp «Indauxtip» 4 0)) []) ∧
  (∀x_6_x2_1_ x_5_x2_2_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a (IndAuxBranch x_6_x2_1_ x_5_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Indauxbranch» 4 1)) [v2_1; v2_2] ∧
       ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x_6_x2_1_ v2_1 ∧ ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x_5_x2_2_ v2_2) ∧
  ∀x_7_x3_1_ a v.
    ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a (IndAux x_7_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Indaux» 4 2)) [v1_1] ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_7_x3_1_ v1_1 -/
def ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE {α : Type} (a : α → v → Prop) : induction_tree α → v → Prop
  | .IndTip x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Indtip") 3 0)) [y0] ∧ a x0 y0
  | .IndBranch x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Indbranch") 3 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x0 y0 ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x1 y1
  | .IndLink x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Indlink") 3 2)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE_aux_1 a x0 y0
/- HOL4: (∀x_1_x1_1_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndTip x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Indtip» 3 0)) [v3_1] ∧ a x_1_x1_1_ v3_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndBranch x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Indbranch» 3 1)) [v2_1; v2_2] ∧
       ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_3_x2_1_ v2_1 ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_2_x2_2_ v2_2) ∧
  (∀x_4_x3_1_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndLink x_4_x3_1_) v ⇔
     ∃v1_1.
       v = Conv (SOME (TypeStamp «Indlink» 3 2)) [v1_1] ∧
       OPTION_TYPE (ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a) x_4_x3_1_ v1_1) ∧
  (∀a v. ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a IndAuxTip v ⇔ v = Conv (SOME (TypeStamp «Indauxtip» 4 0)) []) ∧
  (∀x_6_x2_1_ x_5_x2_2_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a (IndAuxBranch x_6_x2_1_ x_5_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Indauxbranch» 4 1)) [v2_1; v2_2] ∧
       ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x_6_x2_1_ v2_1 ∧ ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x_5_x2_2_ v2_2) ∧
  ∀x_7_x3_1_ a v.
    ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a (IndAux x_7_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Indaux» 4 2)) [v1_1] ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_7_x3_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE_aux_1 {α : Type} (a : α → v → Prop) : Option (induction_aux α) → v → Prop
  | none, u => u = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Some") 2 1)) [y0] ∧ ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x0 y0
/- HOL4: (∀x_1_x1_1_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndTip x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Indtip» 3 0)) [v3_1] ∧ a x_1_x1_1_ v3_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndBranch x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Indbranch» 3 1)) [v2_1; v2_2] ∧
       ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_3_x2_1_ v2_1 ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_2_x2_2_ v2_2) ∧
  (∀x_4_x3_1_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a (IndLink x_4_x3_1_) v ⇔
     ∃v1_1.
       v = Conv (SOME (TypeStamp «Indlink» 3 2)) [v1_1] ∧
       OPTION_TYPE (ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a) x_4_x3_1_ v1_1) ∧
  (∀a v. ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a IndAuxTip v ⇔ v = Conv (SOME (TypeStamp «Indauxtip» 4 0)) []) ∧
  (∀x_6_x2_1_ x_5_x2_2_ a v.
     ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a (IndAuxBranch x_6_x2_1_ x_5_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Indauxbranch» 4 1)) [v2_1; v2_2] ∧
       ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x_6_x2_1_ v2_1 ∧ ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x_5_x2_2_ v2_2) ∧
  ∀x_7_x3_1_ a v.
    ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a (IndAux x_7_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Indaux» 4 2)) [v1_1] ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x_7_x3_1_ v1_1 -/
def ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE {α : Type} (a : α → v → Prop) : induction_aux α → v → Prop
  | .IndAuxTip, u => u = Conv (some (TypeStamp (mlit "Indauxtip") 4 0)) []
  | .IndAuxBranch x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Indauxbranch") 4 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x0 y0 ∧ ML_TRANSLATOR_TEST_INDUCTION_AUX_TYPE a x1 y1
  | .IndAux x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Indaux") 4 2)) [y0] ∧ ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE a x0 y0
end

mutual
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_TY_TYPE A1 v ⇔ v = Conv (SOME (TypeStamp «A1» 5 0)) []) ∧
  (∀x_1_x2_1_ v.
     ML_TRANSLATOR_TEST_A_TY_TYPE (B1 x_1_x2_1_) v ⇔
     ∃v1_1. v = Conv (SOME (TypeStamp «B1» 5 1)) [v1_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_B_TY_TYPE x_1_x2_1_ v1_1) ∧
  (∀v. ML_TRANSLATOR_TEST_B_TY_TYPE B2 v ⇔ v = Conv (SOME (TypeStamp «B2» 6 0)) []) ∧
  ∀x_2_x2_1_ v.
    ML_TRANSLATOR_TEST_B_TY_TYPE (A2 x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «A2» 6 1)) [v1_1] ∧ ML_TRANSLATOR_TEST_A_TY_TYPE x_2_x2_1_ v1_1 -/
def ML_TRANSLATOR_TEST_A_TY_TYPE : a_ty → v → Prop
  | .A1, u => u = Conv (some (TypeStamp (mlit "A1") 5 0)) []
  | .B1 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "B1") 5 1)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_A_TY_TYPE_aux_1 x0 y0
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_TY_TYPE A1 v ⇔ v = Conv (SOME (TypeStamp «A1» 5 0)) []) ∧
  (∀x_1_x2_1_ v.
     ML_TRANSLATOR_TEST_A_TY_TYPE (B1 x_1_x2_1_) v ⇔
     ∃v1_1. v = Conv (SOME (TypeStamp «B1» 5 1)) [v1_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_B_TY_TYPE x_1_x2_1_ v1_1) ∧
  (∀v. ML_TRANSLATOR_TEST_B_TY_TYPE B2 v ⇔ v = Conv (SOME (TypeStamp «B2» 6 0)) []) ∧
  ∀x_2_x2_1_ v.
    ML_TRANSLATOR_TEST_B_TY_TYPE (A2 x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «A2» 6 1)) [v1_1] ∧ ML_TRANSLATOR_TEST_A_TY_TYPE x_2_x2_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_A_TY_TYPE_aux_1 : List (b_ty) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_B_TY_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_A_TY_TYPE_aux_1 x1 y1
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_TY_TYPE A1 v ⇔ v = Conv (SOME (TypeStamp «A1» 5 0)) []) ∧
  (∀x_1_x2_1_ v.
     ML_TRANSLATOR_TEST_A_TY_TYPE (B1 x_1_x2_1_) v ⇔
     ∃v1_1. v = Conv (SOME (TypeStamp «B1» 5 1)) [v1_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_B_TY_TYPE x_1_x2_1_ v1_1) ∧
  (∀v. ML_TRANSLATOR_TEST_B_TY_TYPE B2 v ⇔ v = Conv (SOME (TypeStamp «B2» 6 0)) []) ∧
  ∀x_2_x2_1_ v.
    ML_TRANSLATOR_TEST_B_TY_TYPE (A2 x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «A2» 6 1)) [v1_1] ∧ ML_TRANSLATOR_TEST_A_TY_TYPE x_2_x2_1_ v1_1 -/
def ML_TRANSLATOR_TEST_B_TY_TYPE : b_ty → v → Prop
  | .B2, u => u = Conv (some (TypeStamp (mlit "B2") 6 0)) []
  | .A2 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "A2") 6 1)) [y0] ∧ ML_TRANSLATOR_TEST_A_TY_TYPE x0 y0
end

mutual
/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     ML_TRANSLATOR_TEST_TYAST_TYPE (tyOp x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Tyop» 7 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_2_x1_1_ v3_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_TYAST_TYPE x_1_x1_2_ v3_2) ∧
  (∀x_3_x2_1_ v.
     ML_TRANSLATOR_TEST_TYAST_TYPE (tyVar x_3_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tyvar» 7 1)) [v2_1] ∧ LIST_TYPE CHAR x_3_x2_1_ v2_1) ∧
  ∀x_4_x3_1_ v.
    ML_TRANSLATOR_TEST_TYAST_TYPE (tyTup x_4_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Tytup» 7 2)) [v1_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_TYAST_TYPE x_4_x3_1_ v1_1 -/
def ML_TRANSLATOR_TEST_TYAST_TYPE : tyAST → v → Prop
  | .tyOp x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Tyop") 7 0)) [y0, y1] ∧ LIST_TYPE CHAR x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_TYAST_TYPE_aux_1 x1 y1
  | .tyVar x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Tyvar") 7 1)) [y0] ∧ LIST_TYPE CHAR x0 y0
  | .tyTup x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Tytup") 7 2)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_TYAST_TYPE_aux_1 x0 y0
/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     ML_TRANSLATOR_TEST_TYAST_TYPE (tyOp x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Tyop» 7 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_2_x1_1_ v3_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_TYAST_TYPE x_1_x1_2_ v3_2) ∧
  (∀x_3_x2_1_ v.
     ML_TRANSLATOR_TEST_TYAST_TYPE (tyVar x_3_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tyvar» 7 1)) [v2_1] ∧ LIST_TYPE CHAR x_3_x2_1_ v2_1) ∧
  ∀x_4_x3_1_ v.
    ML_TRANSLATOR_TEST_TYAST_TYPE (tyTup x_4_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Tytup» 7 2)) [v1_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_TYAST_TYPE x_4_x3_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_TYAST_TYPE_aux_1 : List (tyAST) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_TYAST_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_TYAST_TYPE_aux_1 x1 y1
end

mutual
/- HOL4: (∀s l.
     ML_TRANSLATOR_TEST_TYAST_v (tyOp s l) =
     Conv (SOME (TypeStamp «Tyop» 7 0)) [LIST_v CHAR_v s; ML_TRANSLATOR_TEST_TYAST_v_aux_1 l]) ∧
  (∀s. ML_TRANSLATOR_TEST_TYAST_v (tyVar s) = Conv (SOME (TypeStamp «Tyvar» 7 1)) [LIST_v CHAR_v s]) ∧
  (∀l. ML_TRANSLATOR_TEST_TYAST_v (tyTup l) = Conv (SOME (TypeStamp «Tytup» 7 2)) [ML_TRANSLATOR_TEST_TYAST_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_TYAST_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_TRANSLATOR_TEST_TYAST_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_TYAST_v h; ML_TRANSLATOR_TEST_TYAST_v_aux_1 t] -/
def ML_TRANSLATOR_TEST_TYAST_v : tyAST → v
  | .tyOp x0 x1 => Conv (some (TypeStamp (mlit "Tyop") 7 0)) [LIST_v CHAR_v x0, ML_TRANSLATOR_TEST_TYAST_v_aux_1 x1]
  | .tyVar x0 => Conv (some (TypeStamp (mlit "Tyvar") 7 1)) [LIST_v CHAR_v x0]
  | .tyTup x0 => Conv (some (TypeStamp (mlit "Tytup") 7 2)) [ML_TRANSLATOR_TEST_TYAST_v_aux_1 x0]
/- HOL4: (∀s l.
     ML_TRANSLATOR_TEST_TYAST_v (tyOp s l) =
     Conv (SOME (TypeStamp «Tyop» 7 0)) [LIST_v CHAR_v s; ML_TRANSLATOR_TEST_TYAST_v_aux_1 l]) ∧
  (∀s. ML_TRANSLATOR_TEST_TYAST_v (tyVar s) = Conv (SOME (TypeStamp «Tyvar» 7 1)) [LIST_v CHAR_v s]) ∧
  (∀l. ML_TRANSLATOR_TEST_TYAST_v (tyTup l) = Conv (SOME (TypeStamp «Tytup» 7 2)) [ML_TRANSLATOR_TEST_TYAST_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_TYAST_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_TRANSLATOR_TEST_TYAST_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_TYAST_v h; ML_TRANSLATOR_TEST_TYAST_v_aux_1 t] -/
def ML_TRANSLATOR_TEST_TYAST_v_aux_1 : List (tyAST) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_TYAST_v x0, ML_TRANSLATOR_TEST_TYAST_v_aux_1 x1]
end

/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_LITAST_TYPE (litInt x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Litint» 8 0)) [v2_1] ∧ INT x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    ML_TRANSLATOR_TEST_LITAST_TYPE (litString x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Litstring» 8 1)) [v1_1] ∧ LIST_TYPE CHAR x_2_x2_1_ v1_1 -/
def ML_TRANSLATOR_TEST_LITAST_TYPE : litAST → v → Prop
  | .litInt x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Litint") 8 0)) [y0] ∧ INT x0 y0
  | .litString x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Litstring") 8 1)) [y0] ∧ LIST_TYPE CHAR x0 y0

/- HOL4: (∀i. ML_TRANSLATOR_TEST_LITAST_v (litInt i) = Conv (SOME (TypeStamp «Litint» 8 0)) [INT_v i]) ∧
  ∀s. ML_TRANSLATOR_TEST_LITAST_v (litString s) = Conv (SOME (TypeStamp «Litstring» 8 1)) [LIST_v CHAR_v s] -/
def ML_TRANSLATOR_TEST_LITAST_v : litAST → v
  | .litInt x0 => Conv (some (TypeStamp (mlit "Litint") 8 0)) [INT_v x0]
  | .litString x0 => Conv (some (TypeStamp (mlit "Litstring") 8 1)) [LIST_v CHAR_v x0]

mutual
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_PATAST_TYPE (patVar x_1_x1_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Patvar» 9 0)) [v5_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v5_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_PATAST_TYPE (patApp x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Patapp» 9 1)) [v4_1; v4_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v4_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_2_x2_2_ v4_2) ∧
  (∀x_4_x3_1_ v.
     ML_TRANSLATOR_TEST_PATAST_TYPE (patTup x_4_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Pattup» 9 2)) [v3_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_4_x3_1_ v3_1) ∧
  (∀x_5_x4_1_ v.
     ML_TRANSLATOR_TEST_PATAST_TYPE (patLit x_5_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Patlit» 9 3)) [v2_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_5_x4_1_ v2_1) ∧
  ∀v. ML_TRANSLATOR_TEST_PATAST_TYPE patUScore v ⇔ v = Conv (SOME (TypeStamp «Patuscore» 9 4)) [] -/
def ML_TRANSLATOR_TEST_PATAST_TYPE : patAST → v → Prop
  | .patVar x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Patvar") 9 0)) [y0] ∧ LIST_TYPE CHAR x0 y0
  | .patApp x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Patapp") 9 1)) [y0, y1] ∧ LIST_TYPE CHAR x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_PATAST_TYPE_aux_1 x1 y1
  | .patTup x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Pattup") 9 2)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_PATAST_TYPE_aux_1 x0 y0
  | .patLit x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Patlit") 9 3)) [y0] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x0 y0
  | .patUScore, u => u = Conv (some (TypeStamp (mlit "Patuscore") 9 4)) []
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_PATAST_TYPE (patVar x_1_x1_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Patvar» 9 0)) [v5_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v5_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_PATAST_TYPE (patApp x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Patapp» 9 1)) [v4_1; v4_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v4_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_2_x2_2_ v4_2) ∧
  (∀x_4_x3_1_ v.
     ML_TRANSLATOR_TEST_PATAST_TYPE (patTup x_4_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Pattup» 9 2)) [v3_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_4_x3_1_ v3_1) ∧
  (∀x_5_x4_1_ v.
     ML_TRANSLATOR_TEST_PATAST_TYPE (patLit x_5_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Patlit» 9 3)) [v2_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_5_x4_1_ v2_1) ∧
  ∀v. ML_TRANSLATOR_TEST_PATAST_TYPE patUScore v ⇔ v = Conv (SOME (TypeStamp «Patuscore» 9 4)) [] -/
def Aux.ML_TRANSLATOR_TEST_PATAST_TYPE_aux_1 : List (patAST) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_PATAST_TYPE_aux_1 x1 y1
end

mutual
/- HOL4: (∀s. ML_TRANSLATOR_TEST_PATAST_v (patVar s) = Conv (SOME (TypeStamp «Patvar» 9 0)) [LIST_v CHAR_v s]) ∧
  (∀s l.
     ML_TRANSLATOR_TEST_PATAST_v (patApp s l) =
     Conv (SOME (TypeStamp «Patapp» 9 1)) [LIST_v CHAR_v s; ML_TRANSLATOR_TEST_PATAST_v_aux_1 l]) ∧
  (∀l. ML_TRANSLATOR_TEST_PATAST_v (patTup l) =
       Conv (SOME (TypeStamp «Pattup» 9 2)) [ML_TRANSLATOR_TEST_PATAST_v_aux_1 l]) ∧
  (∀l. ML_TRANSLATOR_TEST_PATAST_v (patLit l) = Conv (SOME (TypeStamp «Patlit» 9 3)) [ML_TRANSLATOR_TEST_LITAST_v l]) ∧
  ML_TRANSLATOR_TEST_PATAST_v patUScore = Conv (SOME (TypeStamp «Patuscore» 9 4)) [] ∧
  ML_TRANSLATOR_TEST_PATAST_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_TRANSLATOR_TEST_PATAST_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PATAST_v h; ML_TRANSLATOR_TEST_PATAST_v_aux_1 t] -/
def ML_TRANSLATOR_TEST_PATAST_v : patAST → v
  | .patVar x0 => Conv (some (TypeStamp (mlit "Patvar") 9 0)) [LIST_v CHAR_v x0]
  | .patApp x0 x1 => Conv (some (TypeStamp (mlit "Patapp") 9 1)) [LIST_v CHAR_v x0, ML_TRANSLATOR_TEST_PATAST_v_aux_1 x1]
  | .patTup x0 => Conv (some (TypeStamp (mlit "Pattup") 9 2)) [ML_TRANSLATOR_TEST_PATAST_v_aux_1 x0]
  | .patLit x0 => Conv (some (TypeStamp (mlit "Patlit") 9 3)) [ML_TRANSLATOR_TEST_LITAST_v x0]
  | .patUScore => Conv (some (TypeStamp (mlit "Patuscore") 9 4)) []
/- HOL4: (∀s. ML_TRANSLATOR_TEST_PATAST_v (patVar s) = Conv (SOME (TypeStamp «Patvar» 9 0)) [LIST_v CHAR_v s]) ∧
  (∀s l.
     ML_TRANSLATOR_TEST_PATAST_v (patApp s l) =
     Conv (SOME (TypeStamp «Patapp» 9 1)) [LIST_v CHAR_v s; ML_TRANSLATOR_TEST_PATAST_v_aux_1 l]) ∧
  (∀l. ML_TRANSLATOR_TEST_PATAST_v (patTup l) =
       Conv (SOME (TypeStamp «Pattup» 9 2)) [ML_TRANSLATOR_TEST_PATAST_v_aux_1 l]) ∧
  (∀l. ML_TRANSLATOR_TEST_PATAST_v (patLit l) = Conv (SOME (TypeStamp «Patlit» 9 3)) [ML_TRANSLATOR_TEST_LITAST_v l]) ∧
  ML_TRANSLATOR_TEST_PATAST_v patUScore = Conv (SOME (TypeStamp «Patuscore» 9 4)) [] ∧
  ML_TRANSLATOR_TEST_PATAST_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_TRANSLATOR_TEST_PATAST_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PATAST_v h; ML_TRANSLATOR_TEST_PATAST_v_aux_1 t] -/
def ML_TRANSLATOR_TEST_PATAST_v_aux_1 : List (patAST) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_PATAST_v x0, ML_TRANSLATOR_TEST_PATAST_v_aux_1 x1]
end

mutual
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def ML_TRANSLATOR_TEST_EXPAST_TYPE : expAST → v → Prop
  | .expVar x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Expvar") 10 0)) [y0] ∧ LIST_TYPE CHAR x0 y0
  | .expCon x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expcon") 10 1)) [y0, y1] ∧ LIST_TYPE CHAR x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_1 x1 y1
  | .expOp x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expop") 10 2)) [y0, y1] ∧ UNIT_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_1 x1 y1
  | .expTup x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Exptup") 10 3)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_1 x0 y0
  | .expApp x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expapp") 10 4)) [y0, y1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x0 y0 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x1 y1
  | .expAbs x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expabs") 10 5)) [y0, y1] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x0 y0 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x1 y1
  | .expIf x0 x1 x2, u => ∃ y0 y1 y2, u = Conv (some (TypeStamp (mlit "Expif") 10 6)) [y0, y1, y2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x0 y0 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x1 y1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x2 y2
  | .expLit x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Explit") 10 7)) [y0] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x0 y0
  | .expLet x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Explet") 10 8)) [y0, y1] ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_2 x0 y0 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x1 y1
  | .expDo x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expdo") 10 9)) [y0, y1] ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_3 x0 y0 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x1 y1
  | .expCase x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expcase") 10 10)) [y0, y1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_4 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_1 : List (expAST) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_1 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_2 : List (expdecAST) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_EXPDECAST_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_2 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_3 : List (expdostmtAST) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_3 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_4 : List (patAST × expAST) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_5 x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_4 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_EXPAST_TYPE_aux_5 : patAST × expAST → v → Prop
  | (x0,x1), u => ∃ y0 y1, u = Conv none [y0, y1] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x0 y0 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def ML_TRANSLATOR_TEST_EXPDECAST_TYPE : expdecAST → v → Prop
  | .expdecTysig x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expdectysig") 11 0)) [y0, y1] ∧ LIST_TYPE CHAR x0 y0 ∧ ML_TRANSLATOR_TEST_TYAST_TYPE x1 y1
  | .expdecPatbind x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expdecpatbind") 11 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x0 y0 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x1 y1
  | .expdecFunbind x0 x1 x2, u => ∃ y0 y1 y2, u = Conv (some (TypeStamp (mlit "Expdecfunbind") 11 2)) [y0, y1, y2] ∧ LIST_TYPE CHAR x0 y0 ∧ LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x1 y1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x2 y2
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE : expdostmtAST → v → Prop
  | .expdostmtExp x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Expdostmtexp") 12 0)) [y0] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x0 y0
  | .expdostmtBind x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Expdostmtbind") 12 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x0 y0 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x1 y1
  | .expdostmtLet x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Expdostmtlet") 12 2)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE_aux_1 x0 y0
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expVar x_1_x1_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Expvar» 10 0)) [v11_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v11_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Expcon» 10 1)) [v10_1; v10_2] ∧ LIST_TYPE CHAR x_3_x2_1_ v10_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_2_x2_2_ v10_2) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expOp x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Expop» 10 2)) [v9_1; v9_2] ∧ UNIT_TYPE x_5_x3_1_ v9_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_4_x3_2_ v9_2) ∧
  (∀x_6_x4_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expTup x_6_x4_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Exptup» 10 3)) [v8_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE x_6_x4_1_ v8_1) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expApp x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v7_1 v7_2.
       v = Conv (SOME (TypeStamp «Expapp» 10 4)) [v7_1; v7_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_8_x5_1_ v7_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_7_x5_2_ v7_2) ∧
  (∀x_9_x6_2_ x_10_x6_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expAbs x_10_x6_1_ x_9_x6_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Expabs» 10 5)) [v6_1; v6_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_10_x6_1_ v6_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_9_x6_2_ v6_2) ∧
  (∀x_13_x7_1_ x_12_x7_2_ x_11_x7_3_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expIf x_13_x7_1_ x_12_x7_2_ x_11_x7_3_) v ⇔
     ∃v5_1 v5_2 v5_3.
       v = Conv (SOME (TypeStamp «Expif» 10 6)) [v5_1; v5_2; v5_3] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_13_x7_1_ v5_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_12_x7_2_ v5_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_11_x7_3_ v5_3) ∧
  (∀x_14_x8_1_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLit x_14_x8_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Explit» 10 7)) [v4_1] ∧ ML_TRANSLATOR_TEST_LITAST_TYPE x_14_x8_1_ v4_1) ∧
  (∀x_16_x9_1_ x_15_x9_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expLet x_16_x9_1_ x_15_x9_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Explet» 10 8)) [v3_1; v3_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_16_x9_1_ v3_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_15_x9_2_ v3_2) ∧
  (∀x_18_x10_1_ x_17_x10_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expDo x_18_x10_1_ x_17_x10_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdo» 10 9)) [v2_1; v2_2] ∧
       LIST_TYPE ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE x_18_x10_1_ v2_1 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_17_x10_2_ v2_2) ∧
  (∀x_20_x11_1_ x_19_x11_2_ v.
     ML_TRANSLATOR_TEST_EXPAST_TYPE (expCase x_20_x11_1_ x_19_x11_2_) v ⇔
     ∃v1_1 v1_2.
       v = Conv (SOME (TypeStamp «Expcase» 10 10)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_20_x11_1_ v1_1 ∧
       LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE ML_TRANSLATOR_TEST_EXPAST_TYPE) x_19_x11_2_ v1_2) ∧
  (∀x_22_x1_1_ x_21_x1_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecTysig x_22_x1_1_ x_21_x1_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Expdectysig» 11 0)) [v3_1; v3_2] ∧ LIST_TYPE CHAR x_22_x1_1_ v3_1 ∧
       ML_TRANSLATOR_TEST_TYAST_TYPE x_21_x1_2_ v3_2) ∧
  (∀x_24_x2_1_ x_23_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecPatbind x_24_x2_1_ x_23_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdecpatbind» 11 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_24_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_23_x2_2_ v2_2) ∧
  (∀x_27_x3_1_ x_26_x3_2_ x_25_x3_3_ v.
     ML_TRANSLATOR_TEST_EXPDECAST_TYPE (expdecFunbind x_27_x3_1_ x_26_x3_2_ x_25_x3_3_) v ⇔
     ∃v1_1 v1_2 v1_3.
       v = Conv (SOME (TypeStamp «Expdecfunbind» 11 2)) [v1_1; v1_2; v1_3] ∧ LIST_TYPE CHAR x_27_x3_1_ v1_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PATAST_TYPE x_26_x3_2_ v1_2 ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_25_x3_3_ v1_3) ∧
  (∀x_28_x1_1_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtExp x_28_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Expdostmtexp» 12 0)) [v3_1] ∧ ML_TRANSLATOR_TEST_EXPAST_TYPE x_28_x1_1_ v3_1) ∧
  (∀x_30_x2_1_ x_29_x2_2_ v.
     ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtBind x_30_x2_1_ x_29_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Expdostmtbind» 12 1)) [v2_1; v2_2] ∧ ML_TRANSLATOR_TEST_PATAST_TYPE x_30_x2_1_ v2_1 ∧
       ML_TRANSLATOR_TEST_EXPAST_TYPE x_29_x2_2_ v2_2) ∧
  ∀x_31_x3_1_ v.
    ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE (expdostmtLet x_31_x3_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Expdostmtlet» 12 2)) [v1_1] ∧
      LIST_TYPE ML_TRANSLATOR_TEST_EXPDECAST_TYPE x_31_x3_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE_aux_1 : List (expdecAST) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_EXPDECAST_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_EXPDOSTMTAST_TYPE_aux_1 x1 y1
end

mutual
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_ROSE_TREE_TYPE (RoseLeaf x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Roseleaf» 13 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    ML_TRANSLATOR_TEST_ROSE_TREE_TYPE (RoseNode x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Rosenode» 13 1)) [v1_1; v1_2] ∧ NUM x_3_x2_1_ v1_1 ∧
      LIST_TYPE ML_TRANSLATOR_TEST_ROSE_TREE_TYPE x_2_x2_2_ v1_2 -/
def ML_TRANSLATOR_TEST_ROSE_TREE_TYPE : rose_tree → v → Prop
  | .RoseLeaf x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Roseleaf") 13 0)) [y0] ∧ NUM x0 y0
  | .RoseNode x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Rosenode") 13 1)) [y0, y1] ∧ NUM x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_ROSE_TREE_TYPE_aux_1 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_ROSE_TREE_TYPE (RoseLeaf x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Roseleaf» 13 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    ML_TRANSLATOR_TEST_ROSE_TREE_TYPE (RoseNode x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Rosenode» 13 1)) [v1_1; v1_2] ∧ NUM x_3_x2_1_ v1_1 ∧
      LIST_TYPE ML_TRANSLATOR_TEST_ROSE_TREE_TYPE x_2_x2_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_ROSE_TREE_TYPE_aux_1 : List (rose_tree) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_ROSE_TREE_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_ROSE_TREE_TYPE_aux_1 x1 y1
end

mutual
/- HOL4: (∀n. ML_TRANSLATOR_TEST_ROSE_TREE_v (RoseLeaf n) = Conv (SOME (TypeStamp «Roseleaf» 13 0)) [NUM_v n]) ∧
  (∀n l.
     ML_TRANSLATOR_TEST_ROSE_TREE_v (RoseNode n l) =
     Conv (SOME (TypeStamp «Rosenode» 13 1)) [NUM_v n; ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_ROSE_TREE_v h; ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 t] -/
def ML_TRANSLATOR_TEST_ROSE_TREE_v : rose_tree → v
  | .RoseLeaf x0 => Conv (some (TypeStamp (mlit "Roseleaf") 13 0)) [NUM_v x0]
  | .RoseNode x0 x1 => Conv (some (TypeStamp (mlit "Rosenode") 13 1)) [NUM_v x0, ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 x1]
/- HOL4: (∀n. ML_TRANSLATOR_TEST_ROSE_TREE_v (RoseLeaf n) = Conv (SOME (TypeStamp «Roseleaf» 13 0)) [NUM_v n]) ∧
  (∀n l.
     ML_TRANSLATOR_TEST_ROSE_TREE_v (RoseNode n l) =
     Conv (SOME (TypeStamp «Rosenode» 13 1)) [NUM_v n; ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_ROSE_TREE_v h; ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 t] -/
def ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 : List (rose_tree) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_ROSE_TREE_v x0, ML_TRANSLATOR_TEST_ROSE_TREE_v_aux_1 x1]
end

mutual
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_LIST_DATA_TYPE (LeafData x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Leafdata» 14 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    ML_TRANSLATOR_TEST_LIST_DATA_TYPE (ListData x_2_x2_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Listdata» 14 1)) [v1_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_LIST_DATA_TYPE x_2_x2_1_ v1_1 -/
def ML_TRANSLATOR_TEST_LIST_DATA_TYPE : list_data → v → Prop
  | .LeafData x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Leafdata") 14 0)) [y0] ∧ NUM x0 y0
  | .ListData x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Listdata") 14 1)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_LIST_DATA_TYPE_aux_1 x0 y0
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_LIST_DATA_TYPE (LeafData x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Leafdata» 14 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    ML_TRANSLATOR_TEST_LIST_DATA_TYPE (ListData x_2_x2_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Listdata» 14 1)) [v1_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_LIST_DATA_TYPE x_2_x2_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_LIST_DATA_TYPE_aux_1 : List (list_data) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_LIST_DATA_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_LIST_DATA_TYPE_aux_1 x1 y1
end

mutual
/- HOL4: (∀n. ML_TRANSLATOR_TEST_LIST_DATA_v (LeafData n) = Conv (SOME (TypeStamp «Leafdata» 14 0)) [NUM_v n]) ∧
  (∀l. ML_TRANSLATOR_TEST_LIST_DATA_v (ListData l) =
       Conv (SOME (TypeStamp «Listdata» 14 1)) [ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_LIST_DATA_v h; ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 t] -/
def ML_TRANSLATOR_TEST_LIST_DATA_v : list_data → v
  | .LeafData x0 => Conv (some (TypeStamp (mlit "Leafdata") 14 0)) [NUM_v x0]
  | .ListData x0 => Conv (some (TypeStamp (mlit "Listdata") 14 1)) [ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 x0]
/- HOL4: (∀n. ML_TRANSLATOR_TEST_LIST_DATA_v (LeafData n) = Conv (SOME (TypeStamp «Leafdata» 14 0)) [NUM_v n]) ∧
  (∀l. ML_TRANSLATOR_TEST_LIST_DATA_v (ListData l) =
       Conv (SOME (TypeStamp «Listdata» 14 1)) [ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_LIST_DATA_v h; ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 t] -/
def ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 : List (list_data) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_LIST_DATA_v x0, ML_TRANSLATOR_TEST_LIST_DATA_v_aux_1 x1]
end

mutual
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_PEXP_TYPE (PLit x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Plit» 15 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_PEXP_TYPE (PCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Pcon» 15 1)) [v2_1; v2_2] ∧ OPTION_TYPE NUM x_3_x2_1_ v2_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE x_2_x2_2_ v2_2) ∧
  ∀x_5_x3_1_ x_4_x3_2_ v.
    ML_TRANSLATOR_TEST_PEXP_TYPE (PMat x_5_x3_1_ x_4_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Pmat» 15 2)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_PEXP_TYPE x_5_x3_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE NUM ML_TRANSLATOR_TEST_PEXP_TYPE) x_4_x3_2_ v1_2 -/
def ML_TRANSLATOR_TEST_PEXP_TYPE : pexp → v → Prop
  | .PLit x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Plit") 15 0)) [y0] ∧ NUM x0 y0
  | .PCon x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Pcon") 15 1)) [y0, y1] ∧ OPTION_TYPE NUM x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_1 x1 y1
  | .PMat x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Pmat") 15 2)) [y0, y1] ∧ ML_TRANSLATOR_TEST_PEXP_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_2 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_PEXP_TYPE (PLit x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Plit» 15 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_PEXP_TYPE (PCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Pcon» 15 1)) [v2_1; v2_2] ∧ OPTION_TYPE NUM x_3_x2_1_ v2_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE x_2_x2_2_ v2_2) ∧
  ∀x_5_x3_1_ x_4_x3_2_ v.
    ML_TRANSLATOR_TEST_PEXP_TYPE (PMat x_5_x3_1_ x_4_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Pmat» 15 2)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_PEXP_TYPE x_5_x3_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE NUM ML_TRANSLATOR_TEST_PEXP_TYPE) x_4_x3_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_1 : List (pexp) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_PEXP_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_1 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_PEXP_TYPE (PLit x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Plit» 15 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_PEXP_TYPE (PCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Pcon» 15 1)) [v2_1; v2_2] ∧ OPTION_TYPE NUM x_3_x2_1_ v2_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE x_2_x2_2_ v2_2) ∧
  ∀x_5_x3_1_ x_4_x3_2_ v.
    ML_TRANSLATOR_TEST_PEXP_TYPE (PMat x_5_x3_1_ x_4_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Pmat» 15 2)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_PEXP_TYPE x_5_x3_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE NUM ML_TRANSLATOR_TEST_PEXP_TYPE) x_4_x3_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_2 : List (Nat × pexp) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_3 x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_2 x1 y1
/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_PEXP_TYPE (PLit x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Plit» 15 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1) ∧
  (∀x_3_x2_1_ x_2_x2_2_ v.
     ML_TRANSLATOR_TEST_PEXP_TYPE (PCon x_3_x2_1_ x_2_x2_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Pcon» 15 1)) [v2_1; v2_2] ∧ OPTION_TYPE NUM x_3_x2_1_ v2_1 ∧
       LIST_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE x_2_x2_2_ v2_2) ∧
  ∀x_5_x3_1_ x_4_x3_2_ v.
    ML_TRANSLATOR_TEST_PEXP_TYPE (PMat x_5_x3_1_ x_4_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Pmat» 15 2)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_PEXP_TYPE x_5_x3_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE NUM ML_TRANSLATOR_TEST_PEXP_TYPE) x_4_x3_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_3 : Nat × pexp → v → Prop
  | (x0,x1), u => ∃ y0 y1, u = Conv none [y0, y1] ∧ NUM x0 y0 ∧ ML_TRANSLATOR_TEST_PEXP_TYPE x1 y1
end

mutual
/- HOL4: (∀n. ML_TRANSLATOR_TEST_PEXP_v (PLit n) = Conv (SOME (TypeStamp «Plit» 15 0)) [NUM_v n]) ∧
  (∀ $o l.
     ML_TRANSLATOR_TEST_PEXP_v (PCon $o l) =
     Conv (SOME (TypeStamp «Pcon» 15 1)) [OPTION_v NUM_v $o; ML_TRANSLATOR_TEST_PEXP_v_aux_1 l]) ∧
  (∀p l.
     ML_TRANSLATOR_TEST_PEXP_v (PMat p l) =
     Conv (SOME (TypeStamp «Pmat» 15 2)) [ML_TRANSLATOR_TEST_PEXP_v p; ML_TRANSLATOR_TEST_PEXP_v_aux_2 l]) ∧
  ML_TRANSLATOR_TEST_PEXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_PEXP_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PEXP_v h; ML_TRANSLATOR_TEST_PEXP_v_aux_1 t]) ∧
  ML_TRANSLATOR_TEST_PEXP_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_PEXP_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PEXP_v_aux_3 h; ML_TRANSLATOR_TEST_PEXP_v_aux_2 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_PEXP_v_aux_3 (p_1,p_2) = Conv NONE [NUM_v p_1; ML_TRANSLATOR_TEST_PEXP_v p_2] -/
def ML_TRANSLATOR_TEST_PEXP_v : pexp → v
  | .PLit x0 => Conv (some (TypeStamp (mlit "Plit") 15 0)) [NUM_v x0]
  | .PCon x0 x1 => Conv (some (TypeStamp (mlit "Pcon") 15 1)) [OPTION_v NUM_v x0, ML_TRANSLATOR_TEST_PEXP_v_aux_1 x1]
  | .PMat x0 x1 => Conv (some (TypeStamp (mlit "Pmat") 15 2)) [ML_TRANSLATOR_TEST_PEXP_v x0, ML_TRANSLATOR_TEST_PEXP_v_aux_2 x1]
/- HOL4: (∀n. ML_TRANSLATOR_TEST_PEXP_v (PLit n) = Conv (SOME (TypeStamp «Plit» 15 0)) [NUM_v n]) ∧
  (∀ $o l.
     ML_TRANSLATOR_TEST_PEXP_v (PCon $o l) =
     Conv (SOME (TypeStamp «Pcon» 15 1)) [OPTION_v NUM_v $o; ML_TRANSLATOR_TEST_PEXP_v_aux_1 l]) ∧
  (∀p l.
     ML_TRANSLATOR_TEST_PEXP_v (PMat p l) =
     Conv (SOME (TypeStamp «Pmat» 15 2)) [ML_TRANSLATOR_TEST_PEXP_v p; ML_TRANSLATOR_TEST_PEXP_v_aux_2 l]) ∧
  ML_TRANSLATOR_TEST_PEXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_PEXP_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PEXP_v h; ML_TRANSLATOR_TEST_PEXP_v_aux_1 t]) ∧
  ML_TRANSLATOR_TEST_PEXP_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_PEXP_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PEXP_v_aux_3 h; ML_TRANSLATOR_TEST_PEXP_v_aux_2 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_PEXP_v_aux_3 (p_1,p_2) = Conv NONE [NUM_v p_1; ML_TRANSLATOR_TEST_PEXP_v p_2] -/
def ML_TRANSLATOR_TEST_PEXP_v_aux_1 : List (pexp) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_PEXP_v x0, ML_TRANSLATOR_TEST_PEXP_v_aux_1 x1]
/- HOL4: (∀n. ML_TRANSLATOR_TEST_PEXP_v (PLit n) = Conv (SOME (TypeStamp «Plit» 15 0)) [NUM_v n]) ∧
  (∀ $o l.
     ML_TRANSLATOR_TEST_PEXP_v (PCon $o l) =
     Conv (SOME (TypeStamp «Pcon» 15 1)) [OPTION_v NUM_v $o; ML_TRANSLATOR_TEST_PEXP_v_aux_1 l]) ∧
  (∀p l.
     ML_TRANSLATOR_TEST_PEXP_v (PMat p l) =
     Conv (SOME (TypeStamp «Pmat» 15 2)) [ML_TRANSLATOR_TEST_PEXP_v p; ML_TRANSLATOR_TEST_PEXP_v_aux_2 l]) ∧
  ML_TRANSLATOR_TEST_PEXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_PEXP_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PEXP_v h; ML_TRANSLATOR_TEST_PEXP_v_aux_1 t]) ∧
  ML_TRANSLATOR_TEST_PEXP_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_PEXP_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PEXP_v_aux_3 h; ML_TRANSLATOR_TEST_PEXP_v_aux_2 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_PEXP_v_aux_3 (p_1,p_2) = Conv NONE [NUM_v p_1; ML_TRANSLATOR_TEST_PEXP_v p_2] -/
def ML_TRANSLATOR_TEST_PEXP_v_aux_2 : List (Nat × pexp) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_PEXP_v_aux_3 x0, ML_TRANSLATOR_TEST_PEXP_v_aux_2 x1]
/- HOL4: (∀n. ML_TRANSLATOR_TEST_PEXP_v (PLit n) = Conv (SOME (TypeStamp «Plit» 15 0)) [NUM_v n]) ∧
  (∀ $o l.
     ML_TRANSLATOR_TEST_PEXP_v (PCon $o l) =
     Conv (SOME (TypeStamp «Pcon» 15 1)) [OPTION_v NUM_v $o; ML_TRANSLATOR_TEST_PEXP_v_aux_1 l]) ∧
  (∀p l.
     ML_TRANSLATOR_TEST_PEXP_v (PMat p l) =
     Conv (SOME (TypeStamp «Pmat» 15 2)) [ML_TRANSLATOR_TEST_PEXP_v p; ML_TRANSLATOR_TEST_PEXP_v_aux_2 l]) ∧
  ML_TRANSLATOR_TEST_PEXP_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_PEXP_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PEXP_v h; ML_TRANSLATOR_TEST_PEXP_v_aux_1 t]) ∧
  ML_TRANSLATOR_TEST_PEXP_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_PEXP_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_PEXP_v_aux_3 h; ML_TRANSLATOR_TEST_PEXP_v_aux_2 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_PEXP_v_aux_3 (p_1,p_2) = Conv NONE [NUM_v p_1; ML_TRANSLATOR_TEST_PEXP_v p_2] -/
def ML_TRANSLATOR_TEST_PEXP_v_aux_3 : Nat × pexp → v
  | (x0,x1) => Conv none [NUM_v x0, ML_TRANSLATOR_TEST_PEXP_v x1]
end

/- HOL4: ∀x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_ v.
    ML_TRANSLATOR_TEST_FOO_TYPE (foo x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Recordtypefoo» 16 0)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧ NUM x_5_x1_1_ v1_1 ∧
      NUM x_4_x1_2_ v1_2 ∧ BOOL x_3_x1_3_ v1_3 ∧ BOOL x_2_x1_4_ v1_4 ∧ BOOL x_1_x1_5_ v1_5 -/
def ML_TRANSLATOR_TEST_FOO_TYPE : fooRec → v → Prop
  | .mk x0 x1 x2 x3 x4, u => ∃ y0 y1 y2 y3 y4, u = Conv (some (TypeStamp (mlit "Recordtypefoo") 16 0)) [y0, y1, y2, y3, y4] ∧ NUM x0 y0 ∧ NUM x1 y1 ∧ BOOL x2 y2 ∧ BOOL x3 y3 ∧ BOOL x4 y4

/- HOL4: ∀n n0 b b0 b1.
    ML_TRANSLATOR_TEST_FOO_v (foo n n0 b b0 b1) =
    Conv (SOME (TypeStamp «Recordtypefoo» 16 0)) [NUM_v n; NUM_v n0; BOOL_v b; BOOL_v b0; BOOL_v b1] -/
def ML_TRANSLATOR_TEST_FOO_v : fooRec → v
  | .mk x0 x1 x2 x3 x4 => Conv (some (TypeStamp (mlit "Recordtypefoo") 16 0)) [NUM_v x0, NUM_v x1, BOOL_v x2, BOOL_v x3, BOOL_v x4]

/- HOL4: (∀v. ML_TRANSLATOR_TEST_BAR1_TYPE ta v ⇔ v = Conv (SOME (TypeStamp «Ta» 17 0)) []) ∧
  ∀v. ML_TRANSLATOR_TEST_BAR1_TYPE ti v ⇔ v = Conv (SOME (TypeStamp «Ti» 17 1)) [] -/
def ML_TRANSLATOR_TEST_BAR1_TYPE : bar1 → v → Prop
  | .ta, u => u = Conv (some (TypeStamp (mlit "Ta") 17 0)) []
  | .ti, u => u = Conv (some (TypeStamp (mlit "Ti") 17 1)) []

/- HOL4: ML_TRANSLATOR_TEST_BAR1_v ta = Conv (SOME (TypeStamp «Ta» 17 0)) [] ∧
  ML_TRANSLATOR_TEST_BAR1_v ti = Conv (SOME (TypeStamp «Ti» 17 1)) [] -/
def ML_TRANSLATOR_TEST_BAR1_v : bar1 → v
  | .ta => Conv (some (TypeStamp (mlit "Ta") 17 0)) []
  | .ti => Conv (some (TypeStamp (mlit "Ti") 17 1)) []

/- HOL4: (∀v. ML_TRANSLATOR_TEST_BAR2_TYPE Ta v ⇔ v = Conv (SOME (TypeStamp «Ta_1» 18 0)) []) ∧
  ∀v. ML_TRANSLATOR_TEST_BAR2_TYPE TI v ⇔ v = Conv (SOME (TypeStamp «Ti_1» 18 1)) [] -/
def ML_TRANSLATOR_TEST_BAR2_TYPE : bar2 → v → Prop
  | .Ta, u => u = Conv (some (TypeStamp (mlit "Ta_1") 18 0)) []
  | .TI, u => u = Conv (some (TypeStamp (mlit "Ti_1") 18 1)) []

/- HOL4: ML_TRANSLATOR_TEST_BAR2_v TI = Conv (SOME (TypeStamp «Ti_1» 18 1)) [] ∧
  ML_TRANSLATOR_TEST_BAR2_v Ta = Conv (SOME (TypeStamp «Ta_1» 18 0)) [] -/
def ML_TRANSLATOR_TEST_BAR2_v : bar2 → v
  | .Ta => Conv (some (TypeStamp (mlit "Ta_1") 18 0)) []
  | .TI => Conv (some (TypeStamp (mlit "Ti_1") 18 1)) []

/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_EXN_TYPE_TYPE (Fail x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (ExnStamp 4)) [v2_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v2_1) ∧
  ∀v. ML_TRANSLATOR_TEST_EXN_TYPE_TYPE Subscript v ⇔ v = Conv (SOME (ExnStamp 3)) [] -/
def ML_TRANSLATOR_TEST_EXN_TYPE_TYPE : exn_type → v → Prop
  | .Fail x0, u => ∃ y0, u = Conv (some (ExnStamp 4)) [y0] ∧ LIST_TYPE CHAR x0 y0
  | .Subscript, u => u = Conv (some (ExnStamp 3)) []

/- HOL4: (∀s. ML_TRANSLATOR_TEST_EXN_v_v (Fail s) = Conv (SOME (ExnStamp 4)) [LIST_v CHAR_v s]) ∧
  ML_TRANSLATOR_TEST_EXN_v_v Subscript = Conv (SOME (ExnStamp 3)) [] -/
def ML_TRANSLATOR_TEST_EXN_v_v : exn_type → v
  | .Fail x0 => Conv (some (ExnStamp 4)) [LIST_v CHAR_v x0]
  | .Subscript => Conv (some (ExnStamp 3)) []

/- HOL4: ∀a x_2_x1_1_ x_1_x1_2_ v.
    ML_TRANSLATOR_TEST_IDREC_TYPE a (idrec x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Recordtypeidrec» 19 0)) [v1_1; v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧ a x_1_x1_2_ v1_2 -/
def ML_TRANSLATOR_TEST_IDREC_TYPE {α : Type} (a : α → v → Prop) : idrec α → v → Prop
  | .mk x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Recordtypeidrec") 19 0)) [y0, y1] ∧ NUM x0 y0 ∧ a x1 y1

/- HOL4: ∀t_'a_v n a.
    ML_TRANSLATOR_TEST_IDREC_v t_'a_v (idrec n a) = Conv (SOME (TypeStamp «Recordtypeidrec» 19 0)) [NUM_v n; t_'a_v a] -/
def ML_TRANSLATOR_TEST_IDREC_v {α : Type} (a : α → v) : idrec α → v
  | .mk x0 x1 => Conv (some (TypeStamp (mlit "Recordtypeidrec") 19 0)) [NUM_v x0, a x1]

/- HOL4: (∀a x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_T_TYPE a (V x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «V» 20 0)) [v3_1] ∧ NUM x_1_x1_1_ v3_1) ∧
  (∀a x_2_x2_1_ v.
     ML_TRANSLATOR_TEST_T_TYPE a (F x_2_x2_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «F» 20 1)) [v2_1] ∧ a x_2_x2_1_ v2_1) ∧
  ∀a x_4_x3_1_ x_3_x3_2_ v.
    ML_TRANSLATOR_TEST_T_TYPE a (D x_4_x3_1_ x_3_x3_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «D» 20 2)) [v1_1; v1_2] ∧ ML_TRANSLATOR_TEST_T_TYPE a x_4_x3_1_ v1_1 ∧
      ML_TRANSLATOR_TEST_T_TYPE a x_3_x3_2_ v1_2 -/
def ML_TRANSLATOR_TEST_T_TYPE {α : Type} (a : α → v → Prop) : t α → v → Prop
  | .V x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "V") 20 0)) [y0] ∧ NUM x0 y0
  | .F x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "F") 20 1)) [y0] ∧ a x0 y0
  | .D x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "D") 20 2)) [y0, y1] ∧ ML_TRANSLATOR_TEST_T_TYPE a x0 y0 ∧ ML_TRANSLATOR_TEST_T_TYPE a x1 y1

/- HOL4: (∀t_'a_v n. ML_TRANSLATOR_TEST_T_v t_'a_v (V n) = Conv (SOME (TypeStamp «V» 20 0)) [NUM_v n]) ∧
  (∀t_'a_v a. ML_TRANSLATOR_TEST_T_v t_'a_v (F a) = Conv (SOME (TypeStamp «F» 20 1)) [t_'a_v a]) ∧
  ∀t_'a_v t t0.
    ML_TRANSLATOR_TEST_T_v t_'a_v (D t t0) =
    Conv (SOME (TypeStamp «D» 20 2)) [ML_TRANSLATOR_TEST_T_v t_'a_v t; ML_TRANSLATOR_TEST_T_v t_'a_v t0] -/
def ML_TRANSLATOR_TEST_T_v {α : Type} (a : α → v) : t α → v
  | .V x0 => Conv (some (TypeStamp (mlit "V") 20 0)) [NUM_v x0]
  | .F x0 => Conv (some (TypeStamp (mlit "F") 20 1)) [a x0]
  | .D x0 x1 => Conv (some (TypeStamp (mlit "D") 20 2)) [ML_TRANSLATOR_TEST_T_v a x0, ML_TRANSLATOR_TEST_T_v a x1]

mutual
/- HOL4: (∀v. ML_TRANSLATOR_TEST_TT_TYPE AA1 v ⇔ v = Conv (SOME (TypeStamp «Aa1» 21 0)) []) ∧
  (∀x_1_x2_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (BB1 x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Bb1» 21 1)) [v4_1] ∧ ML_TRANSLATOR_TEST_TT_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (CC1 x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Cc1» 21 2)) [v3_1] ∧ OPTION_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (DD1 x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Dd1» 21 3)) [v2_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    ML_TRANSLATOR_TEST_TT_TYPE (EE1 x_4_x5_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Ee1» 21 4)) [v1_1] ∧
      PAIR_TYPE ML_TRANSLATOR_TEST_TT_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_4_x5_1_ v1_1 -/
def ML_TRANSLATOR_TEST_TT_TYPE : tt → v → Prop
  | .AA1, u => u = Conv (some (TypeStamp (mlit "Aa1") 21 0)) []
  | .BB1 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Bb1") 21 1)) [y0] ∧ ML_TRANSLATOR_TEST_TT_TYPE x0 y0
  | .CC1 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Cc1") 21 2)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_1 x0 y0
  | .DD1 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Dd1") 21 3)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_2 x0 y0
  | .EE1 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Ee1") 21 4)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_3 x0 y0
/- HOL4: (∀v. ML_TRANSLATOR_TEST_TT_TYPE AA1 v ⇔ v = Conv (SOME (TypeStamp «Aa1» 21 0)) []) ∧
  (∀x_1_x2_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (BB1 x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Bb1» 21 1)) [v4_1] ∧ ML_TRANSLATOR_TEST_TT_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (CC1 x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Cc1» 21 2)) [v3_1] ∧ OPTION_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (DD1 x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Dd1» 21 3)) [v2_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    ML_TRANSLATOR_TEST_TT_TYPE (EE1 x_4_x5_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Ee1» 21 4)) [v1_1] ∧
      PAIR_TYPE ML_TRANSLATOR_TEST_TT_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_4_x5_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_1 : Option (tt) → v → Prop
  | none, u => u = Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Some") 2 1)) [y0] ∧ ML_TRANSLATOR_TEST_TT_TYPE x0 y0
/- HOL4: (∀v. ML_TRANSLATOR_TEST_TT_TYPE AA1 v ⇔ v = Conv (SOME (TypeStamp «Aa1» 21 0)) []) ∧
  (∀x_1_x2_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (BB1 x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Bb1» 21 1)) [v4_1] ∧ ML_TRANSLATOR_TEST_TT_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (CC1 x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Cc1» 21 2)) [v3_1] ∧ OPTION_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (DD1 x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Dd1» 21 3)) [v2_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    ML_TRANSLATOR_TEST_TT_TYPE (EE1 x_4_x5_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Ee1» 21 4)) [v1_1] ∧
      PAIR_TYPE ML_TRANSLATOR_TEST_TT_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_4_x5_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_2 : List (tt) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_TT_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_2 x1 y1
/- HOL4: (∀v. ML_TRANSLATOR_TEST_TT_TYPE AA1 v ⇔ v = Conv (SOME (TypeStamp «Aa1» 21 0)) []) ∧
  (∀x_1_x2_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (BB1 x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Bb1» 21 1)) [v4_1] ∧ ML_TRANSLATOR_TEST_TT_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (CC1 x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Cc1» 21 2)) [v3_1] ∧ OPTION_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     ML_TRANSLATOR_TEST_TT_TYPE (DD1 x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Dd1» 21 3)) [v2_1] ∧ LIST_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    ML_TRANSLATOR_TEST_TT_TYPE (EE1 x_4_x5_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Ee1» 21 4)) [v1_1] ∧
      PAIR_TYPE ML_TRANSLATOR_TEST_TT_TYPE ML_TRANSLATOR_TEST_TT_TYPE x_4_x5_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_3 : tt × tt → v → Prop
  | (x0,x1), u => ∃ y0 y1, u = Conv none [y0, y1] ∧ ML_TRANSLATOR_TEST_TT_TYPE x0 y0 ∧ ML_TRANSLATOR_TEST_TT_TYPE x1 y1
end

mutual
/- HOL4: ML_TRANSLATOR_TEST_TT_v AA1 = Conv (SOME (TypeStamp «Aa1» 21 0)) [] ∧
  (∀t. ML_TRANSLATOR_TEST_TT_v (BB1 t) = Conv (SOME (TypeStamp «Bb1» 21 1)) [ML_TRANSLATOR_TEST_TT_v t]) ∧
  (∀ $o. ML_TRANSLATOR_TEST_TT_v (CC1 $o) = Conv (SOME (TypeStamp «Cc1» 21 2)) [ML_TRANSLATOR_TEST_TT_v_aux_1 $o]) ∧
  (∀l. ML_TRANSLATOR_TEST_TT_v (DD1 l) = Conv (SOME (TypeStamp «Dd1» 21 3)) [ML_TRANSLATOR_TEST_TT_v_aux_2 l]) ∧
  (∀p. ML_TRANSLATOR_TEST_TT_v (EE1 p) = Conv (SOME (TypeStamp «Ee1» 21 4)) [ML_TRANSLATOR_TEST_TT_v_aux_3 p]) ∧
  ML_TRANSLATOR_TEST_TT_v_aux_1 NONE = Conv (SOME (TypeStamp «None» 2 0)) [] ∧
  (∀a. ML_TRANSLATOR_TEST_TT_v_aux_1 (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [ML_TRANSLATOR_TEST_TT_v a]) ∧
  ML_TRANSLATOR_TEST_TT_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_TT_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_TT_v h; ML_TRANSLATOR_TEST_TT_v_aux_2 t]) ∧
  ∀p_2 p_1.
    ML_TRANSLATOR_TEST_TT_v_aux_3 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_TT_v p_1; ML_TRANSLATOR_TEST_TT_v p_2] -/
def ML_TRANSLATOR_TEST_TT_v : tt → v
  | .AA1 => Conv (some (TypeStamp (mlit "Aa1") 21 0)) []
  | .BB1 x0 => Conv (some (TypeStamp (mlit "Bb1") 21 1)) [ML_TRANSLATOR_TEST_TT_v x0]
  | .CC1 x0 => Conv (some (TypeStamp (mlit "Cc1") 21 2)) [ML_TRANSLATOR_TEST_TT_v_aux_1 x0]
  | .DD1 x0 => Conv (some (TypeStamp (mlit "Dd1") 21 3)) [ML_TRANSLATOR_TEST_TT_v_aux_2 x0]
  | .EE1 x0 => Conv (some (TypeStamp (mlit "Ee1") 21 4)) [ML_TRANSLATOR_TEST_TT_v_aux_3 x0]
/- HOL4: ML_TRANSLATOR_TEST_TT_v AA1 = Conv (SOME (TypeStamp «Aa1» 21 0)) [] ∧
  (∀t. ML_TRANSLATOR_TEST_TT_v (BB1 t) = Conv (SOME (TypeStamp «Bb1» 21 1)) [ML_TRANSLATOR_TEST_TT_v t]) ∧
  (∀ $o. ML_TRANSLATOR_TEST_TT_v (CC1 $o) = Conv (SOME (TypeStamp «Cc1» 21 2)) [ML_TRANSLATOR_TEST_TT_v_aux_1 $o]) ∧
  (∀l. ML_TRANSLATOR_TEST_TT_v (DD1 l) = Conv (SOME (TypeStamp «Dd1» 21 3)) [ML_TRANSLATOR_TEST_TT_v_aux_2 l]) ∧
  (∀p. ML_TRANSLATOR_TEST_TT_v (EE1 p) = Conv (SOME (TypeStamp «Ee1» 21 4)) [ML_TRANSLATOR_TEST_TT_v_aux_3 p]) ∧
  ML_TRANSLATOR_TEST_TT_v_aux_1 NONE = Conv (SOME (TypeStamp «None» 2 0)) [] ∧
  (∀a. ML_TRANSLATOR_TEST_TT_v_aux_1 (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [ML_TRANSLATOR_TEST_TT_v a]) ∧
  ML_TRANSLATOR_TEST_TT_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_TT_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_TT_v h; ML_TRANSLATOR_TEST_TT_v_aux_2 t]) ∧
  ∀p_2 p_1.
    ML_TRANSLATOR_TEST_TT_v_aux_3 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_TT_v p_1; ML_TRANSLATOR_TEST_TT_v p_2] -/
def ML_TRANSLATOR_TEST_TT_v_aux_1 : Option (tt) → v
  | none => Conv (some (TypeStamp (mlit "None") 2 0)) []
  | some x0 => Conv (some (TypeStamp (mlit "Some") 2 1)) [ML_TRANSLATOR_TEST_TT_v x0]
/- HOL4: ML_TRANSLATOR_TEST_TT_v AA1 = Conv (SOME (TypeStamp «Aa1» 21 0)) [] ∧
  (∀t. ML_TRANSLATOR_TEST_TT_v (BB1 t) = Conv (SOME (TypeStamp «Bb1» 21 1)) [ML_TRANSLATOR_TEST_TT_v t]) ∧
  (∀ $o. ML_TRANSLATOR_TEST_TT_v (CC1 $o) = Conv (SOME (TypeStamp «Cc1» 21 2)) [ML_TRANSLATOR_TEST_TT_v_aux_1 $o]) ∧
  (∀l. ML_TRANSLATOR_TEST_TT_v (DD1 l) = Conv (SOME (TypeStamp «Dd1» 21 3)) [ML_TRANSLATOR_TEST_TT_v_aux_2 l]) ∧
  (∀p. ML_TRANSLATOR_TEST_TT_v (EE1 p) = Conv (SOME (TypeStamp «Ee1» 21 4)) [ML_TRANSLATOR_TEST_TT_v_aux_3 p]) ∧
  ML_TRANSLATOR_TEST_TT_v_aux_1 NONE = Conv (SOME (TypeStamp «None» 2 0)) [] ∧
  (∀a. ML_TRANSLATOR_TEST_TT_v_aux_1 (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [ML_TRANSLATOR_TEST_TT_v a]) ∧
  ML_TRANSLATOR_TEST_TT_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_TT_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_TT_v h; ML_TRANSLATOR_TEST_TT_v_aux_2 t]) ∧
  ∀p_2 p_1.
    ML_TRANSLATOR_TEST_TT_v_aux_3 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_TT_v p_1; ML_TRANSLATOR_TEST_TT_v p_2] -/
def ML_TRANSLATOR_TEST_TT_v_aux_2 : List (tt) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_TT_v x0, ML_TRANSLATOR_TEST_TT_v_aux_2 x1]
/- HOL4: ML_TRANSLATOR_TEST_TT_v AA1 = Conv (SOME (TypeStamp «Aa1» 21 0)) [] ∧
  (∀t. ML_TRANSLATOR_TEST_TT_v (BB1 t) = Conv (SOME (TypeStamp «Bb1» 21 1)) [ML_TRANSLATOR_TEST_TT_v t]) ∧
  (∀ $o. ML_TRANSLATOR_TEST_TT_v (CC1 $o) = Conv (SOME (TypeStamp «Cc1» 21 2)) [ML_TRANSLATOR_TEST_TT_v_aux_1 $o]) ∧
  (∀l. ML_TRANSLATOR_TEST_TT_v (DD1 l) = Conv (SOME (TypeStamp «Dd1» 21 3)) [ML_TRANSLATOR_TEST_TT_v_aux_2 l]) ∧
  (∀p. ML_TRANSLATOR_TEST_TT_v (EE1 p) = Conv (SOME (TypeStamp «Ee1» 21 4)) [ML_TRANSLATOR_TEST_TT_v_aux_3 p]) ∧
  ML_TRANSLATOR_TEST_TT_v_aux_1 NONE = Conv (SOME (TypeStamp «None» 2 0)) [] ∧
  (∀a. ML_TRANSLATOR_TEST_TT_v_aux_1 (SOME a) = Conv (SOME (TypeStamp «Some» 2 1)) [ML_TRANSLATOR_TEST_TT_v a]) ∧
  ML_TRANSLATOR_TEST_TT_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_TT_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_TT_v h; ML_TRANSLATOR_TEST_TT_v_aux_2 t]) ∧
  ∀p_2 p_1.
    ML_TRANSLATOR_TEST_TT_v_aux_3 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_TT_v p_1; ML_TRANSLATOR_TEST_TT_v p_2] -/
def ML_TRANSLATOR_TEST_TT_v_aux_3 : tt × tt → v
  | (x0,x1) => Conv none [ML_TRANSLATOR_TEST_TT_v x0, ML_TRANSLATOR_TEST_TT_v x1]
end

/- HOL4: (∀v. ML_TRANSLATOR_TEST_MY_TYPE_TYPE my_case1 v ⇔ v = Conv (SOME (TypeStamp «My_case1» 22 0)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_MY_TYPE_TYPE my_case2 v ⇔ v = Conv (SOME (TypeStamp «My_case2» 22 1)) []) ∧
  ∀v. ML_TRANSLATOR_TEST_MY_TYPE_TYPE my_case3 v ⇔ v = Conv (SOME (TypeStamp «My_case3» 22 2)) [] -/
def ML_TRANSLATOR_TEST_MY_TYPE_TYPE : my_type → v → Prop
  | .my_case1, u => u = Conv (some (TypeStamp (mlit "My_case1") 22 0)) []
  | .my_case2, u => u = Conv (some (TypeStamp (mlit "My_case2") 22 1)) []
  | .my_case3, u => u = Conv (some (TypeStamp (mlit "My_case3") 22 2)) []

/- HOL4: ML_TRANSLATOR_TEST_MY_v_v my_case1 = Conv (SOME (TypeStamp «My_case1» 22 0)) [] ∧
  ML_TRANSLATOR_TEST_MY_v_v my_case2 = Conv (SOME (TypeStamp «My_case2» 22 1)) [] ∧
  ML_TRANSLATOR_TEST_MY_v_v my_case3 = Conv (SOME (TypeStamp «My_case3» 22 2)) [] -/
def ML_TRANSLATOR_TEST_MY_v_v : my_type → v
  | .my_case1 => Conv (some (TypeStamp (mlit "My_case1") 22 0)) []
  | .my_case2 => Conv (some (TypeStamp (mlit "My_case2") 22 1)) []
  | .my_case3 => Conv (some (TypeStamp (mlit "My_case3") 22 2)) []

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     ML_TRANSLATOR_TEST_MY_TYPE3_TYPE (SomE x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v2_1 v2_2. v = Conv (SOME (TypeStamp «Some_1» 23 0)) [v2_1; v2_2] ∧ NUM x_2_x1_1_ v2_1 ∧ NUM x_1_x1_2_ v2_2) ∧
  ∀v. ML_TRANSLATOR_TEST_MY_TYPE3_TYPE NonE v ⇔ v = Conv (SOME (TypeStamp «None_1» 23 1)) [] -/
def ML_TRANSLATOR_TEST_MY_TYPE3_TYPE : my_type3 → v → Prop
  | .SomE x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Some_1") 23 0)) [y0, y1] ∧ NUM x0 y0 ∧ NUM x1 y1
  | .NonE, u => u = Conv (some (TypeStamp (mlit "None_1") 23 1)) []

/- HOL4: (∀n n0. ML_TRANSLATOR_TEST_MY_v3_v (SomE n n0) = Conv (SOME (TypeStamp «Some_1» 23 0)) [NUM_v n; NUM_v n0]) ∧
  ML_TRANSLATOR_TEST_MY_v3_v NonE = Conv (SOME (TypeStamp «None_1» 23 1)) [] -/
def ML_TRANSLATOR_TEST_MY_v3_v : my_type3 → v
  | .SomE x0 x1 => Conv (some (TypeStamp (mlit "Some_1") 23 0)) [NUM_v x0, NUM_v x1]
  | .NonE => Conv (some (TypeStamp (mlit "None_1") 23 1)) []

mutual
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_TYPE_TYPE AT_Nil v ⇔ v = Conv (SOME (TypeStamp «At_nil» 24 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    ML_TRANSLATOR_TEST_A_TYPE_TYPE (AT_Rec x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «At_rec» 24 1)) [v1_1; v1_2] ∧ LIST_TYPE ML_TRANSLATOR_TEST_A_TYPE_TYPE x_2_x2_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_A_TYPE_TYPE NUM) x_1_x2_2_ v1_2 -/
def ML_TRANSLATOR_TEST_A_TYPE_TYPE : a_type → v → Prop
  | .AT_Nil, u => u = Conv (some (TypeStamp (mlit "At_nil") 24 0)) []
  | .AT_Rec x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "At_rec") 24 1)) [y0, y1] ∧ Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_1 x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_2 x1 y1
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_TYPE_TYPE AT_Nil v ⇔ v = Conv (SOME (TypeStamp «At_nil» 24 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    ML_TRANSLATOR_TEST_A_TYPE_TYPE (AT_Rec x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «At_rec» 24 1)) [v1_1; v1_2] ∧ LIST_TYPE ML_TRANSLATOR_TEST_A_TYPE_TYPE x_2_x2_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_A_TYPE_TYPE NUM) x_1_x2_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_1 : List (a_type) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ ML_TRANSLATOR_TEST_A_TYPE_TYPE x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_1 x1 y1
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_TYPE_TYPE AT_Nil v ⇔ v = Conv (SOME (TypeStamp «At_nil» 24 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    ML_TRANSLATOR_TEST_A_TYPE_TYPE (AT_Rec x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «At_rec» 24 1)) [v1_1; v1_2] ∧ LIST_TYPE ML_TRANSLATOR_TEST_A_TYPE_TYPE x_2_x2_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_A_TYPE_TYPE NUM) x_1_x2_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_2 : List (a_type × Nat) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_3 x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_2 x1 y1
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_TYPE_TYPE AT_Nil v ⇔ v = Conv (SOME (TypeStamp «At_nil» 24 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    ML_TRANSLATOR_TEST_A_TYPE_TYPE (AT_Rec x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «At_rec» 24 1)) [v1_1; v1_2] ∧ LIST_TYPE ML_TRANSLATOR_TEST_A_TYPE_TYPE x_2_x2_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_A_TYPE_TYPE NUM) x_1_x2_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_3 : a_type × Nat → v → Prop
  | (x0,x1), u => ∃ y0 y1, u = Conv none [y0, y1] ∧ ML_TRANSLATOR_TEST_A_TYPE_TYPE x0 y0 ∧ NUM x1 y1
end

mutual
/- HOL4: ML_TRANSLATOR_TEST_A_v_v AT_Nil = Conv (SOME (TypeStamp «At_nil» 24 0)) [] ∧
  (∀l0 l.
     ML_TRANSLATOR_TEST_A_v_v (AT_Rec l l0) =
     Conv (SOME (TypeStamp «At_rec» 24 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_1 l; ML_TRANSLATOR_TEST_A_v_v_aux_2 l0]) ∧
  ML_TRANSLATOR_TEST_A_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_v_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_v_v h; ML_TRANSLATOR_TEST_A_v_v_aux_1 t]) ∧
  ML_TRANSLATOR_TEST_A_v_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_v_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_3 h; ML_TRANSLATOR_TEST_A_v_v_aux_2 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_A_v_v_aux_3 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_A_v_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_v_v : a_type → v
  | .AT_Nil => Conv (some (TypeStamp (mlit "At_nil") 24 0)) []
  | .AT_Rec x0 x1 => Conv (some (TypeStamp (mlit "At_rec") 24 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_1 x0, ML_TRANSLATOR_TEST_A_v_v_aux_2 x1]
/- HOL4: ML_TRANSLATOR_TEST_A_v_v AT_Nil = Conv (SOME (TypeStamp «At_nil» 24 0)) [] ∧
  (∀l0 l.
     ML_TRANSLATOR_TEST_A_v_v (AT_Rec l l0) =
     Conv (SOME (TypeStamp «At_rec» 24 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_1 l; ML_TRANSLATOR_TEST_A_v_v_aux_2 l0]) ∧
  ML_TRANSLATOR_TEST_A_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_v_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_v_v h; ML_TRANSLATOR_TEST_A_v_v_aux_1 t]) ∧
  ML_TRANSLATOR_TEST_A_v_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_v_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_3 h; ML_TRANSLATOR_TEST_A_v_v_aux_2 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_A_v_v_aux_3 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_A_v_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_v_v_aux_1 : List (a_type) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_A_v_v x0, ML_TRANSLATOR_TEST_A_v_v_aux_1 x1]
/- HOL4: ML_TRANSLATOR_TEST_A_v_v AT_Nil = Conv (SOME (TypeStamp «At_nil» 24 0)) [] ∧
  (∀l0 l.
     ML_TRANSLATOR_TEST_A_v_v (AT_Rec l l0) =
     Conv (SOME (TypeStamp «At_rec» 24 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_1 l; ML_TRANSLATOR_TEST_A_v_v_aux_2 l0]) ∧
  ML_TRANSLATOR_TEST_A_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_v_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_v_v h; ML_TRANSLATOR_TEST_A_v_v_aux_1 t]) ∧
  ML_TRANSLATOR_TEST_A_v_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_v_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_3 h; ML_TRANSLATOR_TEST_A_v_v_aux_2 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_A_v_v_aux_3 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_A_v_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_v_v_aux_2 : List (a_type × Nat) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_3 x0, ML_TRANSLATOR_TEST_A_v_v_aux_2 x1]
/- HOL4: ML_TRANSLATOR_TEST_A_v_v AT_Nil = Conv (SOME (TypeStamp «At_nil» 24 0)) [] ∧
  (∀l0 l.
     ML_TRANSLATOR_TEST_A_v_v (AT_Rec l l0) =
     Conv (SOME (TypeStamp «At_rec» 24 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_1 l; ML_TRANSLATOR_TEST_A_v_v_aux_2 l0]) ∧
  ML_TRANSLATOR_TEST_A_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_v_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_v_v h; ML_TRANSLATOR_TEST_A_v_v_aux_1 t]) ∧
  ML_TRANSLATOR_TEST_A_v_v_aux_2 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_v_v_aux_2 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_v_v_aux_3 h; ML_TRANSLATOR_TEST_A_v_v_aux_2 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_A_v_v_aux_3 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_A_v_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_v_v_aux_3 : a_type × Nat → v
  | (x0,x1) => Conv none [ML_TRANSLATOR_TEST_A_v_v x0, NUM_v x1]
end

mutual
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_B_TYPE_TYPE ABT_Nil v ⇔ v = Conv (SOME (TypeStamp «Abt_nil» 25 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    ML_TRANSLATOR_TEST_A_B_TYPE_TYPE (ABT_Rec x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Abt_rec» 25 1)) [v1_1; v1_2] ∧ LIST_TYPE BOOL x_2_x2_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_A_B_TYPE_TYPE NUM) x_1_x2_2_ v1_2 -/
def ML_TRANSLATOR_TEST_A_B_TYPE_TYPE : a_b_type → v → Prop
  | .ABT_Nil, u => u = Conv (some (TypeStamp (mlit "Abt_nil") 25 0)) []
  | .ABT_Rec x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Abt_rec") 25 1)) [y0, y1] ∧ LIST_TYPE BOOL x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_1 x1 y1
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_B_TYPE_TYPE ABT_Nil v ⇔ v = Conv (SOME (TypeStamp «Abt_nil» 25 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    ML_TRANSLATOR_TEST_A_B_TYPE_TYPE (ABT_Rec x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Abt_rec» 25 1)) [v1_1; v1_2] ∧ LIST_TYPE BOOL x_2_x2_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_A_B_TYPE_TYPE NUM) x_1_x2_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_1 : List (a_b_type × Nat) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_2 x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_1 x1 y1
/- HOL4: (∀v. ML_TRANSLATOR_TEST_A_B_TYPE_TYPE ABT_Nil v ⇔ v = Conv (SOME (TypeStamp «Abt_nil» 25 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    ML_TRANSLATOR_TEST_A_B_TYPE_TYPE (ABT_Rec x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Abt_rec» 25 1)) [v1_1; v1_2] ∧ LIST_TYPE BOOL x_2_x2_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE ML_TRANSLATOR_TEST_A_B_TYPE_TYPE NUM) x_1_x2_2_ v1_2 -/
def Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_2 : a_b_type × Nat → v → Prop
  | (x0,x1), u => ∃ y0 y1, u = Conv none [y0, y1] ∧ ML_TRANSLATOR_TEST_A_B_TYPE_TYPE x0 y0 ∧ NUM x1 y1
end

mutual
/- HOL4: ML_TRANSLATOR_TEST_A_B_v_v ABT_Nil = Conv (SOME (TypeStamp «Abt_nil» 25 0)) [] ∧
  (∀l0 l.
     ML_TRANSLATOR_TEST_A_B_v_v (ABT_Rec l0 l) =
     Conv (SOME (TypeStamp «Abt_rec» 25 1)) [LIST_v BOOL_v l0; ML_TRANSLATOR_TEST_A_B_v_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_A_B_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_B_v_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_B_v_v_aux_2 h; ML_TRANSLATOR_TEST_A_B_v_v_aux_1 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_A_B_v_v_aux_2 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_A_B_v_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_B_v_v : a_b_type → v
  | .ABT_Nil => Conv (some (TypeStamp (mlit "Abt_nil") 25 0)) []
  | .ABT_Rec x0 x1 => Conv (some (TypeStamp (mlit "Abt_rec") 25 1)) [LIST_v BOOL_v x0, ML_TRANSLATOR_TEST_A_B_v_v_aux_1 x1]
/- HOL4: ML_TRANSLATOR_TEST_A_B_v_v ABT_Nil = Conv (SOME (TypeStamp «Abt_nil» 25 0)) [] ∧
  (∀l0 l.
     ML_TRANSLATOR_TEST_A_B_v_v (ABT_Rec l0 l) =
     Conv (SOME (TypeStamp «Abt_rec» 25 1)) [LIST_v BOOL_v l0; ML_TRANSLATOR_TEST_A_B_v_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_A_B_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_B_v_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_B_v_v_aux_2 h; ML_TRANSLATOR_TEST_A_B_v_v_aux_1 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_A_B_v_v_aux_2 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_A_B_v_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_B_v_v_aux_1 : List (a_b_type × Nat) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_A_B_v_v_aux_2 x0, ML_TRANSLATOR_TEST_A_B_v_v_aux_1 x1]
/- HOL4: ML_TRANSLATOR_TEST_A_B_v_v ABT_Nil = Conv (SOME (TypeStamp «Abt_nil» 25 0)) [] ∧
  (∀l0 l.
     ML_TRANSLATOR_TEST_A_B_v_v (ABT_Rec l0 l) =
     Conv (SOME (TypeStamp «Abt_rec» 25 1)) [LIST_v BOOL_v l0; ML_TRANSLATOR_TEST_A_B_v_v_aux_1 l]) ∧
  ML_TRANSLATOR_TEST_A_B_v_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  (∀t h.
     ML_TRANSLATOR_TEST_A_B_v_v_aux_1 (h::t) =
     Conv (SOME (TypeStamp «::» 1 1)) [ML_TRANSLATOR_TEST_A_B_v_v_aux_2 h; ML_TRANSLATOR_TEST_A_B_v_v_aux_1 t]) ∧
  ∀p_2 p_1. ML_TRANSLATOR_TEST_A_B_v_v_aux_2 (p_1,p_2) = Conv NONE [ML_TRANSLATOR_TEST_A_B_v_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_B_v_v_aux_2 : a_b_type × Nat → v
  | (x0,x1) => Conv none [ML_TRANSLATOR_TEST_A_B_v_v x0, NUM_v x1]
end

mutual
/- HOL4: (∀b a v. ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b ACT_Nil v ⇔ v = Conv (SOME (TypeStamp «Act_nil» 26 0)) []) ∧
  (∀x_1_x2_1_ b a v.
     ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_One x_1_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Act_one» 26 1)) [v3_1] ∧ a x_1_x2_1_ v3_1) ∧
  (∀x_2_x3_1_ b a v.
     ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_Two x_2_x3_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Act_two» 26 2)) [v2_1] ∧ b x_2_x3_1_ v2_1) ∧
  ∀x_3_x4_1_ b a v.
    ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_Rec x_3_x4_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Act_rec» 26 3)) [v1_1] ∧
      LIST_TYPE (PAIR_TYPE (ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b) NUM) x_3_x4_1_ v1_1 -/
def ML_TRANSLATOR_TEST_A_C_TYPE_TYPE {α β : Type} (a : α → v → Prop) (b : β → v → Prop) : a_c_type α β → v → Prop
  | .ACT_Nil, u => u = Conv (some (TypeStamp (mlit "Act_nil") 26 0)) []
  | .ACT_One x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Act_one") 26 1)) [y0] ∧ a x0 y0
  | .ACT_Two x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Act_two") 26 2)) [y0] ∧ b x0 y0
  | .ACT_Rec x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Act_rec") 26 3)) [y0] ∧ Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_1 a b x0 y0
/- HOL4: (∀b a v. ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b ACT_Nil v ⇔ v = Conv (SOME (TypeStamp «Act_nil» 26 0)) []) ∧
  (∀x_1_x2_1_ b a v.
     ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_One x_1_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Act_one» 26 1)) [v3_1] ∧ a x_1_x2_1_ v3_1) ∧
  (∀x_2_x3_1_ b a v.
     ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_Two x_2_x3_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Act_two» 26 2)) [v2_1] ∧ b x_2_x3_1_ v2_1) ∧
  ∀x_3_x4_1_ b a v.
    ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_Rec x_3_x4_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Act_rec» 26 3)) [v1_1] ∧
      LIST_TYPE (PAIR_TYPE (ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b) NUM) x_3_x4_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_1 {α β : Type} (a : α → v → Prop) (b : β → v → Prop) : List (a_c_type α β × Nat) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_2 a b x0 y0 ∧ Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_1 a b x1 y1
/- HOL4: (∀b a v. ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b ACT_Nil v ⇔ v = Conv (SOME (TypeStamp «Act_nil» 26 0)) []) ∧
  (∀x_1_x2_1_ b a v.
     ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_One x_1_x2_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Act_one» 26 1)) [v3_1] ∧ a x_1_x2_1_ v3_1) ∧
  (∀x_2_x3_1_ b a v.
     ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_Two x_2_x3_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Act_two» 26 2)) [v2_1] ∧ b x_2_x3_1_ v2_1) ∧
  ∀x_3_x4_1_ b a v.
    ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b (ACT_Rec x_3_x4_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Act_rec» 26 3)) [v1_1] ∧
      LIST_TYPE (PAIR_TYPE (ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b) NUM) x_3_x4_1_ v1_1 -/
def Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_2 {α β : Type} (a : α → v → Prop) (b : β → v → Prop) : a_c_type α β × Nat → v → Prop
  | (x0,x1), u => ∃ y0 y1, u = Conv none [y0, y1] ∧ ML_TRANSLATOR_TEST_A_C_TYPE_TYPE a b x0 y0 ∧ NUM x1 y1
end

mutual
/- HOL4: (∀t_'b_v t_'a_v. ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v ACT_Nil = Conv (SOME (TypeStamp «Act_nil» 26 0)) []) ∧
  (∀t_'b_v t_'a_v a.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_One a) = Conv (SOME (TypeStamp «Act_one» 26 1)) [t_'a_v a]) ∧
  (∀t_'b_v t_'a_v b.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_Two b) = Conv (SOME (TypeStamp «Act_two» 26 2)) [t_'b_v b]) ∧
  (∀t_'b_v t_'a_v l.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_Rec l) =
     Conv (SOME (TypeStamp «Act_rec» 26 3)) [ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v l]) ∧
  (∀t_'b_v t_'a_v. ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v [] = Conv (SOME (TypeStamp «[]» 1 0)) []) ∧
  (∀t_'b_v t_'a_v t h.
     ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v (h::t) =
     Conv (SOME (TypeStamp «::» 1 1))
       [ML_TRANSLATOR_TEST_A_C_v_v_aux_2 t_'a_v t_'b_v h; ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v t]) ∧
  ∀t_'b_v t_'a_v p_2 p_1.
    ML_TRANSLATOR_TEST_A_C_v_v_aux_2 t_'a_v t_'b_v (p_1,p_2) =
    Conv NONE [ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_C_v_v {α β : Type} (a : α → v) (b : β → v) : a_c_type α β → v
  | .ACT_Nil => Conv (some (TypeStamp (mlit "Act_nil") 26 0)) []
  | .ACT_One x0 => Conv (some (TypeStamp (mlit "Act_one") 26 1)) [a x0]
  | .ACT_Two x0 => Conv (some (TypeStamp (mlit "Act_two") 26 2)) [b x0]
  | .ACT_Rec x0 => Conv (some (TypeStamp (mlit "Act_rec") 26 3)) [ML_TRANSLATOR_TEST_A_C_v_v_aux_1 a b x0]
/- HOL4: (∀t_'b_v t_'a_v. ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v ACT_Nil = Conv (SOME (TypeStamp «Act_nil» 26 0)) []) ∧
  (∀t_'b_v t_'a_v a.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_One a) = Conv (SOME (TypeStamp «Act_one» 26 1)) [t_'a_v a]) ∧
  (∀t_'b_v t_'a_v b.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_Two b) = Conv (SOME (TypeStamp «Act_two» 26 2)) [t_'b_v b]) ∧
  (∀t_'b_v t_'a_v l.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_Rec l) =
     Conv (SOME (TypeStamp «Act_rec» 26 3)) [ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v l]) ∧
  (∀t_'b_v t_'a_v. ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v [] = Conv (SOME (TypeStamp «[]» 1 0)) []) ∧
  (∀t_'b_v t_'a_v t h.
     ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v (h::t) =
     Conv (SOME (TypeStamp «::» 1 1))
       [ML_TRANSLATOR_TEST_A_C_v_v_aux_2 t_'a_v t_'b_v h; ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v t]) ∧
  ∀t_'b_v t_'a_v p_2 p_1.
    ML_TRANSLATOR_TEST_A_C_v_v_aux_2 t_'a_v t_'b_v (p_1,p_2) =
    Conv NONE [ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_C_v_v_aux_1 {α β : Type} (a : α → v) (b : β → v) : List (a_c_type α β × Nat) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [ML_TRANSLATOR_TEST_A_C_v_v_aux_2 a b x0, ML_TRANSLATOR_TEST_A_C_v_v_aux_1 a b x1]
/- HOL4: (∀t_'b_v t_'a_v. ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v ACT_Nil = Conv (SOME (TypeStamp «Act_nil» 26 0)) []) ∧
  (∀t_'b_v t_'a_v a.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_One a) = Conv (SOME (TypeStamp «Act_one» 26 1)) [t_'a_v a]) ∧
  (∀t_'b_v t_'a_v b.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_Two b) = Conv (SOME (TypeStamp «Act_two» 26 2)) [t_'b_v b]) ∧
  (∀t_'b_v t_'a_v l.
     ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v (ACT_Rec l) =
     Conv (SOME (TypeStamp «Act_rec» 26 3)) [ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v l]) ∧
  (∀t_'b_v t_'a_v. ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v [] = Conv (SOME (TypeStamp «[]» 1 0)) []) ∧
  (∀t_'b_v t_'a_v t h.
     ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v (h::t) =
     Conv (SOME (TypeStamp «::» 1 1))
       [ML_TRANSLATOR_TEST_A_C_v_v_aux_2 t_'a_v t_'b_v h; ML_TRANSLATOR_TEST_A_C_v_v_aux_1 t_'a_v t_'b_v t]) ∧
  ∀t_'b_v t_'a_v p_2 p_1.
    ML_TRANSLATOR_TEST_A_C_v_v_aux_2 t_'a_v t_'b_v (p_1,p_2) =
    Conv NONE [ML_TRANSLATOR_TEST_A_C_v_v t_'a_v t_'b_v p_1; NUM_v p_2] -/
def ML_TRANSLATOR_TEST_A_C_v_v_aux_2 {α β : Type} (a : α → v) (b : β → v) : a_c_type α β × Nat → v
  | (x0,x1) => Conv none [ML_TRANSLATOR_TEST_A_C_v_v a b x0, NUM_v x1]
end

/- HOL4: (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE STA v ⇔ v = Conv (SOME (TypeStamp «Sta» 27 0)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE STB v ⇔ v = Conv (SOME (TypeStamp «Stb» 27 1)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE STC v ⇔ v = Conv (SOME (TypeStamp «Stc» 27 2)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE STX v ⇔ v = Conv (SOME (TypeStamp «Stx» 27 3)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE STY v ⇔ v = Conv (SOME (TypeStamp «Sty» 27 4)) []) ∧
  ∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE STZ v ⇔ v = Conv (SOME (TypeStamp «Stz» 27 5)) [] -/
def ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE : simple_type → v → Prop
  | .STA, u => u = Conv (some (TypeStamp (mlit "Sta") 27 0)) []
  | .STB, u => u = Conv (some (TypeStamp (mlit "Stb") 27 1)) []
  | .STC, u => u = Conv (some (TypeStamp (mlit "Stc") 27 2)) []
  | .STX, u => u = Conv (some (TypeStamp (mlit "Stx") 27 3)) []
  | .STY, u => u = Conv (some (TypeStamp (mlit "Sty") 27 4)) []
  | .STZ, u => u = Conv (some (TypeStamp (mlit "Stz") 27 5)) []

/- HOL4: ML_TRANSLATOR_TEST_SIMPLE_v_v STA = Conv (SOME (TypeStamp «Sta» 27 0)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v_v STB = Conv (SOME (TypeStamp «Stb» 27 1)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v_v STC = Conv (SOME (TypeStamp «Stc» 27 2)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v_v STX = Conv (SOME (TypeStamp «Stx» 27 3)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v_v STY = Conv (SOME (TypeStamp «Sty» 27 4)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v_v STZ = Conv (SOME (TypeStamp «Stz» 27 5)) [] -/
def ML_TRANSLATOR_TEST_SIMPLE_v_v : simple_type → v
  | .STA => Conv (some (TypeStamp (mlit "Sta") 27 0)) []
  | .STB => Conv (some (TypeStamp (mlit "Stb") 27 1)) []
  | .STC => Conv (some (TypeStamp (mlit "Stc") 27 2)) []
  | .STX => Conv (some (TypeStamp (mlit "Stx") 27 3)) []
  | .STY => Conv (some (TypeStamp (mlit "Sty") 27 4)) []
  | .STZ => Conv (some (TypeStamp (mlit "Stz") 27 5)) []

/- HOL4: (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE ST2A v ⇔ v = Conv (SOME (ExnStamp 5)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE ST2B v ⇔ v = Conv (SOME (ExnStamp 6)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE ST2C v ⇔ v = Conv (SOME (ExnStamp 7)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE ST2X v ⇔ v = Conv (SOME (ExnStamp 8)) []) ∧
  (∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE ST2Y v ⇔ v = Conv (SOME (ExnStamp 9)) []) ∧
  ∀v. ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE ST2Z v ⇔ v = Conv (SOME (ExnStamp 10)) [] -/
def ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE : simple_type2 → v → Prop
  | .ST2A, u => u = Conv (some (ExnStamp 5)) []
  | .ST2B, u => u = Conv (some (ExnStamp 6)) []
  | .ST2C, u => u = Conv (some (ExnStamp 7)) []
  | .ST2X, u => u = Conv (some (ExnStamp 8)) []
  | .ST2Y, u => u = Conv (some (ExnStamp 9)) []
  | .ST2Z, u => u = Conv (some (ExnStamp 10)) []

/- HOL4: ML_TRANSLATOR_TEST_SIMPLE_v2_v ST2A = Conv (SOME (ExnStamp 5)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v2_v ST2B = Conv (SOME (ExnStamp 6)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v2_v ST2C = Conv (SOME (ExnStamp 7)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v2_v ST2X = Conv (SOME (ExnStamp 8)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v2_v ST2Y = Conv (SOME (ExnStamp 9)) [] ∧
  ML_TRANSLATOR_TEST_SIMPLE_v2_v ST2Z = Conv (SOME (ExnStamp 10)) [] -/
def ML_TRANSLATOR_TEST_SIMPLE_v2_v : simple_type2 → v
  | .ST2A => Conv (some (ExnStamp 5)) []
  | .ST2B => Conv (some (ExnStamp 6)) []
  | .ST2C => Conv (some (ExnStamp 7)) []
  | .ST2X => Conv (some (ExnStamp 8)) []
  | .ST2Y => Conv (some (ExnStamp 9)) []
  | .ST2Z => Conv (some (ExnStamp 10)) []

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    ML_TRANSLATOR_TEST_NON_EQ_TYPE_TYPE (Non_Eq_Type x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Non_eq_type» 28 0)) [v1_1; v1_2] ∧ (NUM --> BOOL) x_2_x1_1_ v1_1 ∧
      LIST_TYPE NUM x_1_x1_2_ v1_2 -/
def ML_TRANSLATOR_TEST_NON_EQ_TYPE_TYPE : non_eq_type → v → Prop
  | .Non_Eq_Type x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Non_eq_type") 28 0)) [y0, y1] ∧ Arrow NUM BOOL x0 y0 ∧ LIST_TYPE NUM x1 y1

/- HOL4: ∀f l.
    ML_TRANSLATOR_TEST_NON_EQ_v_v (Non_Eq_Type f l) =
    Conv (SOME (TypeStamp «Non_eq_type» 28 0)) [DUMMY_TYPE_REP_v f; LIST_v NUM_v l] -/
def ML_TRANSLATOR_TEST_NON_EQ_v_v : non_eq_type → v
  | .Non_Eq_Type x0 x1 => Conv (some (TypeStamp (mlit "Non_eq_type") 28 0)) [DUMMY_TYPE_REP_v x0, LIST_v NUM_v x1]

/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_OLDLIT_TYPE (IntLit x_1_x1_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Intlit» 30 0)) [v6_1] ∧ INT x_1_x1_1_ v6_1) ∧
  (∀x_2_x2_1_ v.
     ML_TRANSLATOR_TEST_OLDLIT_TYPE (Char x_2_x2_1_) v ⇔
     ∃v5_1. v = Conv (SOME (TypeStamp «Char» 30 1)) [v5_1] ∧ CHAR x_2_x2_1_ v5_1) ∧
  (∀x_3_x3_1_ v.
     ML_TRANSLATOR_TEST_OLDLIT_TYPE (StrLit x_3_x3_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Strlit» 30 2)) [v4_1] ∧ HOL_STRING_TYPE x_3_x3_1_ v4_1) ∧
  (∀x_4_x4_1_ v.
     ML_TRANSLATOR_TEST_OLDLIT_TYPE (Word8 x_4_x4_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Word8» 30 3)) [v3_1] ∧ WORD x_4_x4_1_ v3_1) ∧
  (∀x_5_x5_1_ v.
     ML_TRANSLATOR_TEST_OLDLIT_TYPE (Word64 x_5_x5_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Word64» 30 4)) [v2_1] ∧ WORD x_5_x5_1_ v2_1) ∧
  ∀x_6_x6_1_ v.
    ML_TRANSLATOR_TEST_OLDLIT_TYPE (Float64 x_6_x6_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Float64» 30 5)) [v1_1] ∧ WORD x_6_x6_1_ v1_1 -/
def ML_TRANSLATOR_TEST_OLDLIT_TYPE : oldlit → v → Prop
  | .IntLit x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Intlit") 30 0)) [y0] ∧ INT x0 y0
  | .Char x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Char") 30 1)) [y0] ∧ CHAR x0 y0
  | .StrLit x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Strlit") 30 2)) [y0] ∧ HOL_STRING_TYPE x0 y0
  | .Word8 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Word8") 30 3)) [y0] ∧ WORD x0 y0
  | .Word64 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Word64") 30 4)) [y0] ∧ WORD x0 y0
  | .Float64 x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Float64") 30 5)) [y0] ∧ WORD x0 y0

/- HOL4: (∀i. ML_TRANSLATOR_TEST_OLDLIT_v (IntLit i) = Conv (SOME (TypeStamp «Intlit» 30 0)) [INT_v i]) ∧
  (∀c. ML_TRANSLATOR_TEST_OLDLIT_v (Char c) = Conv (SOME (TypeStamp «Char» 30 1)) [CHAR_v c]) ∧
  (∀s. ML_TRANSLATOR_TEST_OLDLIT_v (StrLit s) = Conv (SOME (TypeStamp «Strlit» 30 2)) [HOL_STRING_v s]) ∧
  (∀c. ML_TRANSLATOR_TEST_OLDLIT_v (Word8 c) = Conv (SOME (TypeStamp «Word8» 30 3)) [WORD_v c]) ∧
  (∀c. ML_TRANSLATOR_TEST_OLDLIT_v (Word64 c) = Conv (SOME (TypeStamp «Word64» 30 4)) [WORD_v c]) ∧
  ∀c. ML_TRANSLATOR_TEST_OLDLIT_v (Float64 c) = Conv (SOME (TypeStamp «Float64» 30 5)) [WORD_v c] -/
def ML_TRANSLATOR_TEST_OLDLIT_v : oldlit → v
  | .IntLit x0 => Conv (some (TypeStamp (mlit "Intlit") 30 0)) [INT_v x0]
  | .Char x0 => Conv (some (TypeStamp (mlit "Char") 30 1)) [CHAR_v x0]
  | .StrLit x0 => Conv (some (TypeStamp (mlit "Strlit") 30 2)) [HOL_STRING_v x0]
  | .Word8 x0 => Conv (some (TypeStamp (mlit "Word8") 30 3)) [WORD_v x0]
  | .Word64 x0 => Conv (some (TypeStamp (mlit "Word64") 30 4)) [WORD_v x0]
  | .Float64 x0 => Conv (some (TypeStamp (mlit "Float64") 30 5)) [WORD_v x0]

/- HOL4: (∀x_1_x1_1_ v.
     ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE (ShapeTestA x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Shapetesta» 34 0)) [v2_1] ∧ NUM x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE (ShapeTestB x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Shapetestb» 34 1)) [v1_1; v1_2] ∧ STRING_TYPE x_3_x2_1_ v1_1 ∧ NUM x_2_x2_2_ v1_2 -/
def ML_TRANSLATOR_TEST_SHAPE_TEST_TYPE : shape_test → v → Prop
  | .ShapeTestA x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Shapetesta") 34 0)) [y0] ∧ NUM x0 y0
  | .ShapeTestB x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Shapetestb") 34 1)) [y0, y1] ∧ STRING_TYPE x0 y0 ∧ NUM x1 y1

/- HOL4: (∀n. ML_TRANSLATOR_TEST_SHAPE_TEST_v (ShapeTestA n) = Conv (SOME (TypeStamp «Shapetesta» 34 0)) [NUM_v n]) ∧
  ∀m n.
    ML_TRANSLATOR_TEST_SHAPE_TEST_v (ShapeTestB m n) = Conv (SOME (TypeStamp «Shapetestb» 34 1)) [STRING_v m; NUM_v n] -/
def ML_TRANSLATOR_TEST_SHAPE_TEST_v : shape_test → v
  | .ShapeTestA x0 => Conv (some (TypeStamp (mlit "Shapetesta") 34 0)) [NUM_v x0]
  | .ShapeTestB x0 x1 => Conv (some (TypeStamp (mlit "Shapetestb") 34 1)) [STRING_v x0, NUM_v x1]

/- HOL4: (∀m n x_1_x1_1_ v.
     NAMESPACE_ID_TYPE m n (Short x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Short» 29 0)) [v2_1] ∧ n x_1_x1_1_ v2_1) ∧
  ∀m n x_3_x2_1_ x_2_x2_2_ v.
    NAMESPACE_ID_TYPE m n (Long x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Long» 29 1)) [v1_1; v1_2] ∧ m x_3_x2_1_ v1_1 ∧ NAMESPACE_ID_TYPE m n x_2_x2_2_ v1_2 -/
def NAMESPACE_ID_TYPE {α β : Type} (a : α → v → Prop) (b : β → v → Prop) : «namespace».id α β → v → Prop
  | .Short x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Short") 29 0)) [y0] ∧ b x0 y0
  | .Long x0 x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "Long") 29 1)) [y0, y1] ∧ a x0 y0 ∧ NAMESPACE_ID_TYPE a b x1 y1

/- HOL4: (∀t_'m_v t_'n_v n. NAMESPACE_ID_v t_'m_v t_'n_v (Short n) = Conv (SOME (TypeStamp «Short» 29 0)) [t_'n_v n]) ∧
  ∀t_'m_v t_'n_v m i.
    NAMESPACE_ID_v t_'m_v t_'n_v (Long m i) =
    Conv (SOME (TypeStamp «Long» 29 1)) [t_'m_v m; NAMESPACE_ID_v t_'m_v t_'n_v i] -/
def NAMESPACE_ID_v {α β : Type} (a : α → v) (b : β → v) : «namespace».id α β → v
  | .Short x0 => Conv (some (TypeStamp (mlit "Short") 29 0)) [b x0]
  | .Long x0 x1 => Conv (some (TypeStamp (mlit "Long") 29 1)) [a x0, NAMESPACE_ID_v a b x1]

/- HOL4: (∀v. AST_WORD_SIZE_TYPE W8 v ⇔ v = Conv (SOME (TypeStamp «W8» 31 0)) []) ∧
  ∀v. AST_WORD_SIZE_TYPE W64 v ⇔ v = Conv (SOME (TypeStamp «W64» 31 1)) [] -/
def AST_WORD_SIZE_TYPE : word_size → v → Prop
  | .W8, u => u = Conv (some (TypeStamp (mlit "W8") 31 0)) []
  | .W64, u => u = Conv (some (TypeStamp (mlit "W64") 31 1)) []

/- HOL4: AST_WORD_SIZE_v W64 = Conv (SOME (TypeStamp «W64» 31 1)) [] ∧
  AST_WORD_SIZE_v W8 = Conv (SOME (TypeStamp «W8» 31 0)) [] -/
def AST_WORD_SIZE_v : word_size → v
  | .W8 => Conv (some (TypeStamp (mlit "W8") 31 0)) []
  | .W64 => Conv (some (TypeStamp (mlit "W64") 31 1)) []

/- HOL4: (∀v. AST_PRIM_TYPE_TYPE BoolT v ⇔ v = Conv (SOME (TypeStamp «Boolt» 32 0)) []) ∧
  (∀v. AST_PRIM_TYPE_TYPE IntT v ⇔ v = Conv (SOME (TypeStamp «Intt» 32 1)) []) ∧
  (∀v. AST_PRIM_TYPE_TYPE CharT v ⇔ v = Conv (SOME (TypeStamp «Chart» 32 2)) []) ∧
  (∀v. AST_PRIM_TYPE_TYPE StrT v ⇔ v = Conv (SOME (TypeStamp «Strt» 32 3)) []) ∧
  (∀x_1_x5_1_ v.
     AST_PRIM_TYPE_TYPE (WordT x_1_x5_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Wordt» 32 4)) [v2_1] ∧ AST_WORD_SIZE_TYPE x_1_x5_1_ v2_1) ∧
  ∀v. AST_PRIM_TYPE_TYPE Float64T v ⇔ v = Conv (SOME (TypeStamp «Float64t» 32 5)) [] -/
def AST_PRIM_TYPE_TYPE : prim_type → v → Prop
  | .BoolT, u => u = Conv (some (TypeStamp (mlit "Boolt") 32 0)) []
  | .IntT, u => u = Conv (some (TypeStamp (mlit "Intt") 32 1)) []
  | .CharT, u => u = Conv (some (TypeStamp (mlit "Chart") 32 2)) []
  | .StrT, u => u = Conv (some (TypeStamp (mlit "Strt") 32 3)) []
  | .WordT x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Wordt") 32 4)) [y0] ∧ AST_WORD_SIZE_TYPE x0 y0
  | .Float64T, u => u = Conv (some (TypeStamp (mlit "Float64t") 32 5)) []

/- HOL4: AST_PRIM_v_v BoolT = Conv (SOME (TypeStamp «Boolt» 32 0)) [] ∧
  AST_PRIM_v_v IntT = Conv (SOME (TypeStamp «Intt» 32 1)) [] ∧
  AST_PRIM_v_v CharT = Conv (SOME (TypeStamp «Chart» 32 2)) [] ∧
  AST_PRIM_v_v StrT = Conv (SOME (TypeStamp «Strt» 32 3)) [] ∧
  (∀w. AST_PRIM_v_v (WordT w) = Conv (SOME (TypeStamp «Wordt» 32 4)) [AST_WORD_SIZE_v w]) ∧
  AST_PRIM_v_v Float64T = Conv (SOME (TypeStamp «Float64t» 32 5)) [] -/
def AST_PRIM_v_v : prim_type → v
  | .BoolT => Conv (some (TypeStamp (mlit "Boolt") 32 0)) []
  | .IntT => Conv (some (TypeStamp (mlit "Intt") 32 1)) []
  | .CharT => Conv (some (TypeStamp (mlit "Chart") 32 2)) []
  | .StrT => Conv (some (TypeStamp (mlit "Strt") 32 3)) []
  | .WordT x0 => Conv (some (TypeStamp (mlit "Wordt") 32 4)) [AST_WORD_SIZE_v x0]
  | .Float64T => Conv (some (TypeStamp (mlit "Float64t") 32 5)) []

mutual
/- HOL4: (∀v. AST_SHAPE_ASSERT_TYPE AnyA v ⇔ v = Conv (SOME (TypeStamp «Anya» 33 0)) []) ∧
  (∀x_1_x2_1_ v.
     AST_SHAPE_ASSERT_TYPE (PrimA x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Prima» 33 1)) [v4_1] ∧ AST_PRIM_TYPE_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     AST_SHAPE_ASSERT_TYPE (ConsA x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Consa» 33 2)) [v3_1] ∧ NAMESPACE_ID_TYPE STRING_TYPE STRING_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     AST_SHAPE_ASSERT_TYPE (TupleA x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tuplea» 33 3)) [v2_1] ∧ LIST_TYPE AST_SHAPE_ASSERT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    AST_SHAPE_ASSERT_TYPE (ListA x_4_x5_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Lista» 33 4)) [v1_1] ∧ AST_SHAPE_ASSERT_TYPE x_4_x5_1_ v1_1 -/
def AST_SHAPE_ASSERT_TYPE : shape_assert → v → Prop
  | .AnyA, u => u = Conv (some (TypeStamp (mlit "Anya") 33 0)) []
  | .PrimA x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Prima") 33 1)) [y0] ∧ AST_PRIM_TYPE_TYPE x0 y0
  | .ConsA x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Consa") 33 2)) [y0] ∧ NAMESPACE_ID_TYPE STRING_TYPE STRING_TYPE x0 y0
  | .TupleA x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Tuplea") 33 3)) [y0] ∧ Aux.AST_SHAPE_ASSERT_TYPE_aux_1 x0 y0
  | .ListA x0, u => ∃ y0, u = Conv (some (TypeStamp (mlit "Lista") 33 4)) [y0] ∧ AST_SHAPE_ASSERT_TYPE x0 y0
/- HOL4: (∀v. AST_SHAPE_ASSERT_TYPE AnyA v ⇔ v = Conv (SOME (TypeStamp «Anya» 33 0)) []) ∧
  (∀x_1_x2_1_ v.
     AST_SHAPE_ASSERT_TYPE (PrimA x_1_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Prima» 33 1)) [v4_1] ∧ AST_PRIM_TYPE_TYPE x_1_x2_1_ v4_1) ∧
  (∀x_2_x3_1_ v.
     AST_SHAPE_ASSERT_TYPE (ConsA x_2_x3_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Consa» 33 2)) [v3_1] ∧ NAMESPACE_ID_TYPE STRING_TYPE STRING_TYPE x_2_x3_1_ v3_1) ∧
  (∀x_3_x4_1_ v.
     AST_SHAPE_ASSERT_TYPE (TupleA x_3_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tuplea» 33 3)) [v2_1] ∧ LIST_TYPE AST_SHAPE_ASSERT_TYPE x_3_x4_1_ v2_1) ∧
  ∀x_4_x5_1_ v.
    AST_SHAPE_ASSERT_TYPE (ListA x_4_x5_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Lista» 33 4)) [v1_1] ∧ AST_SHAPE_ASSERT_TYPE x_4_x5_1_ v1_1 -/
def Aux.AST_SHAPE_ASSERT_TYPE_aux_1 : List (shape_assert) → v → Prop
  | [], u => u = Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1, u => ∃ y0 y1, u = Conv (some (TypeStamp (mlit "::") 1 1)) [y0, y1] ∧ AST_SHAPE_ASSERT_TYPE x0 y0 ∧ Aux.AST_SHAPE_ASSERT_TYPE_aux_1 x1 y1
end

mutual
/- HOL4: AST_SHAPE_ASSERT_v AnyA = Conv (SOME (TypeStamp «Anya» 33 0)) [] ∧
  (∀p. AST_SHAPE_ASSERT_v (PrimA p) = Conv (SOME (TypeStamp «Prima» 33 1)) [AST_PRIM_v_v p]) ∧
  (∀i. AST_SHAPE_ASSERT_v (ConsA i) = Conv (SOME (TypeStamp «Consa» 33 2)) [NAMESPACE_ID_v STRING_v STRING_v i]) ∧
  (∀l. AST_SHAPE_ASSERT_v (TupleA l) = Conv (SOME (TypeStamp «Tuplea» 33 3)) [AST_SHAPE_ASSERT_v_aux_1 l]) ∧
  (∀s. AST_SHAPE_ASSERT_v (ListA s) = Conv (SOME (TypeStamp «Lista» 33 4)) [AST_SHAPE_ASSERT_v s]) ∧
  AST_SHAPE_ASSERT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    AST_SHAPE_ASSERT_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [AST_SHAPE_ASSERT_v h; AST_SHAPE_ASSERT_v_aux_1 t] -/
def AST_SHAPE_ASSERT_v : shape_assert → v
  | .AnyA => Conv (some (TypeStamp (mlit "Anya") 33 0)) []
  | .PrimA x0 => Conv (some (TypeStamp (mlit "Prima") 33 1)) [AST_PRIM_v_v x0]
  | .ConsA x0 => Conv (some (TypeStamp (mlit "Consa") 33 2)) [NAMESPACE_ID_v STRING_v STRING_v x0]
  | .TupleA x0 => Conv (some (TypeStamp (mlit "Tuplea") 33 3)) [AST_SHAPE_ASSERT_v_aux_1 x0]
  | .ListA x0 => Conv (some (TypeStamp (mlit "Lista") 33 4)) [AST_SHAPE_ASSERT_v x0]
/- HOL4: AST_SHAPE_ASSERT_v AnyA = Conv (SOME (TypeStamp «Anya» 33 0)) [] ∧
  (∀p. AST_SHAPE_ASSERT_v (PrimA p) = Conv (SOME (TypeStamp «Prima» 33 1)) [AST_PRIM_v_v p]) ∧
  (∀i. AST_SHAPE_ASSERT_v (ConsA i) = Conv (SOME (TypeStamp «Consa» 33 2)) [NAMESPACE_ID_v STRING_v STRING_v i]) ∧
  (∀l. AST_SHAPE_ASSERT_v (TupleA l) = Conv (SOME (TypeStamp «Tuplea» 33 3)) [AST_SHAPE_ASSERT_v_aux_1 l]) ∧
  (∀s. AST_SHAPE_ASSERT_v (ListA s) = Conv (SOME (TypeStamp «Lista» 33 4)) [AST_SHAPE_ASSERT_v s]) ∧
  AST_SHAPE_ASSERT_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    AST_SHAPE_ASSERT_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [AST_SHAPE_ASSERT_v h; AST_SHAPE_ASSERT_v_aux_1 t] -/
def AST_SHAPE_ASSERT_v_aux_1 : List (shape_assert) → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x0::x1 => Conv (some (TypeStamp (mlit "::") 1 1)) [AST_SHAPE_ASSERT_v x0, AST_SHAPE_ASSERT_v_aux_1 x1]
end



/- HOL4: Overload boolTy = “tyOp "Bool" []” -/
abbrev boolTy := tyAST.tyOp (HOL.lit "Bool") []
/- HOL4: Overload intTy = “tyOp "Int" []” -/
abbrev intTy := tyAST.tyOp (HOL.lit "Int") []
/- HOL4: Overload listTy = “λty. tyOp "[]" [ty]” -/
abbrev listTy (a : tyAST) := tyAST.tyOp (HOL.lit "[]") [a]
/- HOL4: Overload funTy = “λd r. tyOp "Fun" [d; r]” -/
abbrev funTy (a b : tyAST) := tyAST.tyOp (HOL.lit "Fun") [a,b]

/- HOL4: (∀f n n0 b b0 b1. foo n n0 b b0 b1 with next_loc updated_by f = foo (f n) n0 b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with start updated_by f = foo n (f n0) b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_mti updated_by f = foo n n0 (f b) b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_known updated_by f = foo n n0 b (f b0) b1) ∧
  ∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_call updated_by f = foo n n0 b b0 (f b1) -/
def fooRec.next_loc_fupd (g : Nat → Nat) (x : fooRec) := {x with next_loc := g x.next_loc}
/- HOL4: (∀f n n0 b b0 b1. foo n n0 b b0 b1 with next_loc updated_by f = foo (f n) n0 b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with start updated_by f = foo n (f n0) b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_mti updated_by f = foo n n0 (f b) b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_known updated_by f = foo n n0 b (f b0) b1) ∧
  ∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_call updated_by f = foo n n0 b b0 (f b1) -/
def fooRec.start_fupd (g : Nat → Nat) (x : fooRec) := {x with start := g x.start}
/- HOL4: (∀f n n0 b b0 b1. foo n n0 b b0 b1 with next_loc updated_by f = foo (f n) n0 b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with start updated_by f = foo n (f n0) b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_mti updated_by f = foo n n0 (f b) b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_known updated_by f = foo n n0 b (f b0) b1) ∧
  ∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_call updated_by f = foo n n0 b b0 (f b1) -/
def fooRec.do_mti_fupd (g : Prop → Prop) (x : fooRec) := {x with do_mti := g x.do_mti}
/- HOL4: (∀f n n0 b b0 b1. foo n n0 b b0 b1 with next_loc updated_by f = foo (f n) n0 b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with start updated_by f = foo n (f n0) b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_mti updated_by f = foo n n0 (f b) b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_known updated_by f = foo n n0 b (f b0) b1) ∧
  ∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_call updated_by f = foo n n0 b b0 (f b1) -/
def fooRec.do_known_fupd (g : Prop → Prop) (x : fooRec) := {x with do_known := g x.do_known}
/- HOL4: (∀f n n0 b b0 b1. foo n n0 b b0 b1 with next_loc updated_by f = foo (f n) n0 b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with start updated_by f = foo n (f n0) b b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_mti updated_by f = foo n n0 (f b) b0 b1) ∧
  (∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_known updated_by f = foo n n0 b (f b0) b1) ∧
  ∀f n n0 b b0 b1. foo n n0 b b0 b1 with do_call updated_by f = foo n n0 b b0 (f b1) -/
def fooRec.do_call_fupd (g : Prop → Prop) (x : fooRec) := {x with do_call := g x.do_call}
/- HOL4: (∀f n a. idrec n a with v updated_by f = idrec (f n) a) ∧ ∀f n a. idrec n a with f updated_by f = idrec n (f a) -/
def idrec.v_fupd (g : Nat → Nat) (x : idrec α) := {x with v := g x.v}
/- HOL4: (∀f n a. idrec n a with v updated_by f = idrec (f n) a) ∧ ∀f n a. idrec n a with f updated_by f = idrec n (f a) -/
def idrec.f_fupd (g : α → β) (x : idrec α) : idrec β := ⟨x.v, g x.f⟩
/- HOL4: bar12num ta = 0 ∧ bar12num ti = 1 -/
def bar12num : bar1 → Nat
  | .ta => 0
  | .ti => 1
/- HOL4: (∀a. num2bar1 (bar12num a) = a) ∧ ∀r. (λn. n < 2) r ⇔ bar12num (num2bar1 r) = r -/
def num2bar1 : Nat → bar1
  | 0 => .ta
  | 1 => .ti
  | n => Classical.choice (show Nonempty (Nat → bar1) from ⟨fun _ => .ta⟩) n
/- HOL4: bar22num Ta = 0 ∧ bar22num TI = 1 -/
def bar22num : bar2 → Nat
  | .Ta => 0
  | .TI => 1
/- HOL4: (∀a. num2bar2 (bar22num a) = a) ∧ ∀r. (λn. n < 2) r ⇔ bar22num (num2bar2 r) = r -/
def num2bar2 : Nat → bar2
  | 0 => .Ta
  | 1 => .TI
  | n => Classical.choice (show Nonempty (Nat → bar2) from ⟨fun _ => .Ta⟩) n
/- HOL4: my_type2num my_case1 = 0 ∧ my_type2num my_case2 = 1 ∧ my_type2num my_case3 = 2 -/
def my_type2num : my_type → Nat
  | .my_case1 => 0
  | .my_case2 => 1
  | .my_case3 => 2
/- HOL4: (∀a. num2my_type (my_type2num a) = a) ∧ ∀r. (λn. n < 3) r ⇔ my_type2num (num2my_type r) = r -/
def num2my_type : Nat → my_type
  | 0 => .my_case1
  | 1 => .my_case2
  | 2 => .my_case3
  | n => Classical.choice (show Nonempty (Nat → my_type) from ⟨fun _ => .my_case1⟩) n
/- HOL4: simple_type2num STA = 0 ∧ simple_type2num STB = 1 ∧ simple_type2num STC = 2 ∧ simple_type2num STX = 3 ∧
  simple_type2num STY = 4 ∧ simple_type2num STZ = 5 -/
def simple_type2num : simple_type → Nat
  | .STA => 0
  | .STB => 1
  | .STC => 2
  | .STX => 3
  | .STY => 4
  | .STZ => 5
/- HOL4: (∀a. num2simple_type (simple_type2num a) = a) ∧ ∀r. (λn. n < 6) r ⇔ simple_type2num (num2simple_type r) = r -/
def num2simple_type : Nat → simple_type
  | 0 => .STA
  | 1 => .STB
  | 2 => .STC
  | 3 => .STX
  | 4 => .STY
  | 5 => .STZ
  | n => Classical.choice (show Nonempty (Nat → simple_type) from ⟨fun _ => .STA⟩) n
/- HOL4: simple_type22num ST2A = 0 ∧ simple_type22num ST2B = 1 ∧ simple_type22num ST2C = 2 ∧ simple_type22num ST2X = 3 ∧
  simple_type22num ST2Y = 4 ∧ simple_type22num ST2Z = 5 -/
def simple_type22num : simple_type2 → Nat
  | .ST2A => 0
  | .ST2B => 1
  | .ST2C => 2
  | .ST2X => 3
  | .ST2Y => 4
  | .ST2Z => 5
/- HOL4: (∀a. num2simple_type2 (simple_type22num a) = a) ∧ ∀r. (λn. n < 6) r ⇔ simple_type22num (num2simple_type2 r) = r -/
def num2simple_type2 : Nat → simple_type2
  | 0 => .ST2A
  | 1 => .ST2B
  | 2 => .ST2C
  | 3 => .ST2X
  | 4 => .ST2Y
  | 5 => .ST2Z
  | n => Classical.choice (show Nonempty (Nat → simple_type2) from ⟨fun _ => .ST2A⟩) n
/- HOL4: clash_ty2num Clash = 0 ∧ clash_ty2num clash = 1 -/
def clash_ty2num : clash_ty → Nat
  | .Clash => 0
  | .clash => 1
/- HOL4: (∀a. num2clash_ty (clash_ty2num a) = a) ∧ ∀r. (λn. n < 2) r ⇔ clash_ty2num (num2clash_ty r) = r -/
def num2clash_ty : Nat → clash_ty
  | 0 => .Clash
  | 1 => .clash
  | n => Classical.choice (show Nonempty (Nat → clash_ty) from ⟨fun _ => .Clash⟩) n

/- HOL4: tMAP f (V a0) = V a0 ∧ tMAP f (F a0) = F (f a0) ∧ tMAP f (D a0 a1) = D (tMAP f a0) (tMAP f a1) -/
def tMAP (f : α → β) : t α → t β
  | .V n => .V n
  | .F x => .F (f x)
  | .D l r => .D (tMAP f l) (tMAP f r)
/- HOL4: tSET (V a0) = ∅ ∧ tSET (F a0) = {a0} ∧ tSET (D a0 a1) = tSET a0 ∪ tSET a1 -/
def tSET : t α → set α
  | .V _ => EMPTY
  | .F x => INSERT x EMPTY
  | .D l r => UNION (tSET l) (tSET r)
/- HOL4: idrecMAP f (idrec a0 a1) = idrec a0 (f a1) -/
def idrecMAP (f : α → β) (x : idrec α) : idrec β := ⟨x.v,f x.f⟩
/- HOL4: idrecSET (idrec a0 a1) = {a1} -/
def idrecSET (x : idrec α) : set α := INSERT x.f EMPTY

mutual
/- HOL4: (∀f a0. induction_treeMAP f (IndTip a0) = IndTip (f a0)) ∧
  (∀f a0 a1. induction_treeMAP f (IndBranch a0 a1) = IndBranch (induction_treeMAP f a0) (induction_treeMAP f a1)) ∧
  ∀f a0.
    induction_treeMAP f (IndLink a0) =
    induction_tree_ABS
      (induction_tree_raw_CONS
         (INR (INR (OPTION_MAP (induction_aux_rawMAP (induction_tree_rawMAP f)) (OPTION_MAP induction_aux_REP a0))))) -/
def induction_treeMAP (f : α → β) : induction_tree α → induction_tree β
  | .IndTip a => .IndTip (f a)
  | .IndBranch l r => .IndBranch (induction_treeMAP f l) (induction_treeMAP f r)
  | .IndLink none => .IndLink none
  | .IndLink (some t) => .IndLink (some (induction_auxMAP f t))
/- HOL4: (∀f. induction_auxMAP f IndAuxTip = IndAuxTip) ∧
  (∀f a0 a1. induction_auxMAP f (IndAuxBranch a0 a1) = IndAuxBranch (induction_auxMAP f a0) (induction_auxMAP f a1)) ∧
  ∀f a0. induction_auxMAP f (IndAux a0) = IndAux (induction_treeMAP f a0) -/
def induction_auxMAP (f : α → β) : induction_aux α → induction_aux β
  | .IndAuxTip => .IndAuxTip
  | .IndAuxBranch l r => .IndAuxBranch (induction_auxMAP f l) (induction_auxMAP f r)
  | .IndAux t => .IndAux (induction_treeMAP f t)
end
mutual
/- HOL4: (∀a0. induction_treeSET (IndTip a0) = {a0}) ∧
  (∀a0 a1. induction_treeSET (IndBranch a0 a1) = induction_treeSET a0 ∪ induction_treeSET a1) ∧
  ∀a0. induction_treeSET (IndLink a0) = (BIMG induction_auxSET ∘ optSET) a0 -/
def induction_treeSET : induction_tree α → set α
  | .IndTip x => INSERT x EMPTY
  | .IndBranch l r => UNION (induction_treeSET l) (induction_treeSET r)
  | .IndLink none => EMPTY
  | .IndLink (some t) => induction_auxSET t
/- HOL4: induction_auxSET IndAuxTip = ∅ ∧
  (∀a0 a1. induction_auxSET (IndAuxBranch a0 a1) = induction_auxSET a0 ∪ induction_auxSET a1) ∧
  ∀a0. induction_auxSET (IndAux a0) = induction_treeSET a0 -/
def induction_auxSET : induction_aux α → set α
  | .IndAuxTip => EMPTY
  | .IndAuxBranch l r => UNION (induction_auxSET l) (induction_auxSET r)
  | .IndAux t => induction_treeSET t
end
/- HOL4: tREL = (λR x y. ∃z. (∀p. p ∈ tSET z ⇒ R (FST p) (SND p)) ∧ tMAP FST z = x ∧ tMAP SND z = y) -/
def tREL (R : α → β → Prop) (x : t α) (y : t β) :=
  ∃ z : t (α × β), (∀ p ∈ tSET z, R p.1 p.2) ∧
    tMAP Prod.fst z = x ∧ tMAP Prod.snd z = y
/- HOL4: idrecREL = (λR x y. ∃z. (∀p. p ∈ idrecSET z ⇒ R (FST p) (SND p)) ∧ idrecMAP FST z = x ∧ idrecMAP SND z = y) -/
def idrecREL (R : α → β → Prop) (x : idrec α) (y : idrec β) :=
  ∃ z : idrec (α × β), (∀ p ∈ idrecSET z, R p.1 p.2) ∧
    idrecMAP Prod.fst z = x ∧ idrecMAP Prod.snd z = y
/- HOL4: induction_treeREL =
  (λR x y.
     ∃z. (∀p. p ∈ induction_treeSET z ⇒ R (FST p) (SND p)) ∧ induction_treeMAP FST z = x ∧ induction_treeMAP SND z = y) -/
def induction_treeREL (R : α → β → Prop) (x : induction_tree α) (y : induction_tree β) :=
  ∃ z : induction_tree (α × β), (∀ p ∈ induction_treeSET z, R p.1 p.2) ∧
    induction_treeMAP Prod.fst z = x ∧ induction_treeMAP Prod.snd z = y
/- HOL4: induction_auxREL =
  (λR x y.
     ∃z. (∀p. p ∈ induction_auxSET z ⇒ R (FST p) (SND p)) ∧ induction_auxMAP FST z = x ∧ induction_auxMAP SND z = y) -/
def induction_auxREL (R : α → β → Prop) (x : induction_aux α) (y : induction_aux β) :=
  ∃ z : induction_aux (α × β), (∀ p ∈ induction_auxSET z, R p.1 p.2) ∧
    induction_auxMAP Prod.fst z = x ∧ induction_auxMAP Prod.snd z = y

variable {γ δ : Type}
/- HOL4: a_c_typeMAP f1 f2 ACT_Nil = ACT_Nil ∧ a_c_typeMAP f1 f2 (ACT_One a0) = ACT_One (f1 a0) ∧
  a_c_typeMAP f1 f2 (ACT_Two a0) = ACT_Two (f2 a0) ∧
  a_c_typeMAP f1 f2 (ACT_Rec a0) = ACT_Rec (MAP (a_c_typeMAP f1 f2 ## I) a0) -/
def a_c_typeMAP (f : α → γ) (g : β → δ) : a_c_type α β → a_c_type γ δ
  | .ACT_Nil => .ACT_Nil
  | .ACT_One x => .ACT_One (f x)
  | .ACT_Two y => .ACT_Two (g y)
  | .ACT_Rec ps => .ACT_Rec (ps.map fun p => (a_c_typeMAP f g p.1,p.2))
termination_by t => sizeOf t
decreasing_by rename_i h; have := List.sizeOf_lt_of_mem h; cases p; simp_all; omega
/- HOL4: a_c_typeSET1 ACT_Nil = ∅ ∧ a_c_typeSET1 (ACT_One a0) = {a0} ∧ a_c_typeSET1 (ACT_Two a0) = ∅ ∧
  a_c_typeSET1 (ACT_Rec a0) = BIGUNION (IMAGE a_c_typeSET1 (BIGUNION (IMAGE setFST (set a0)))) -/
def a_c_typeSET1 : a_c_type α β → set α
  | .ACT_One x => INSERT x EMPTY
  | .ACT_Rec ps => fun x => ∃ p : {u // u ∈ ps}, a_c_typeSET1 p.val.1 x
  | _ => EMPTY
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem p.property
  obtain ⟨⟨x,n⟩,h⟩ := p
  simp_all; omega
/- HOL4: a_c_typeSET2 ACT_Nil = ∅ ∧ a_c_typeSET2 (ACT_One a0) = ∅ ∧ a_c_typeSET2 (ACT_Two a0) = {a0} ∧
  a_c_typeSET2 (ACT_Rec a0) = BIGUNION (IMAGE a_c_typeSET2 (BIGUNION (IMAGE setFST (set a0)))) -/
def a_c_typeSET2 : a_c_type α β → set β
  | .ACT_Two x => INSERT x EMPTY
  | .ACT_Rec ps => fun x => ∃ p : {u // u ∈ ps}, a_c_typeSET2 p.val.1 x
  | _ => EMPTY
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem p.property
  obtain ⟨⟨x,n⟩,h⟩ := p
  simp_all; omega

/- HOL4: a_c_typeREL =
  (λR1 R2 x y.
     ∃z. (∀p. p ∈ a_c_typeSET1 z ⇒ R1 (FST p) (SND p)) ∧ (∀p. p ∈ a_c_typeSET2 z ⇒ R2 (FST p) (SND p)) ∧
         a_c_typeMAP FST FST z = x ∧ a_c_typeMAP SND SND z = y) -/
def a_c_typeREL (R : α → γ → Prop) (S : β → δ → Prop) (x : a_c_type α β) (y : a_c_type γ δ) :=
  ∃ z : a_c_type (α × γ) (β × δ), (∀ p ∈ a_c_typeSET1 z, R p.1 p.2) ∧
    (∀ p ∈ a_c_typeSET2 z, S p.1 p.2) ∧ a_c_typeMAP Prod.fst Prod.fst z = x ∧
    a_c_typeMAP Prod.snd Prod.snd z = y
/- HOL4: (∀a. litAST_ABS (litAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ litAST_REP (litAST_ABS r) = r -/
structure Aux.litASTBij where
  abs : (Int) ⊕ (string) → litAST
  rep : litAST → (Int) ⊕ (string)
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.litASTChoice : Aux.litASTBij :=
  let a : (Int) ⊕ (string) → litAST := fun
    | Sum.inl ((x0)) => .litInt x0
    | Sum.inr ((x0)) => .litString x0
  let r : litAST → (Int) ⊕ (string) := fun
    | .litInt x0 => Sum.inl ((x0))
    | .litString x0 => Sum.inr ((x0))
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_⟩ | ⟨_⟩ <;> rfl⟩⟩

/- HOL4: (∀a. litAST_ABS (litAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ litAST_REP (litAST_ABS r) = r -/
def litAST_ABS := Aux.litASTChoice.abs
/- HOL4: (∀a. litAST_ABS (litAST_REP a) = a) ∧ ∀r. (λx. T) r ⇔ litAST_REP (litAST_ABS r) = r -/
def litAST_REP := Aux.litASTChoice.rep
/- HOL4: litAST_CONS = litAST_ABS -/
def litAST_CONS := Aux.litASTChoice.abs

/- HOL4: (∀a. exn_type_ABS (exn_type_REP a) = a) ∧ ∀r. (λx. T) r ⇔ exn_type_REP (exn_type_ABS r) = r -/
structure Aux.exn_typeBij where
  abs : (string) ⊕ Unit → exn_type
  rep : exn_type → (string) ⊕ Unit
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.exn_typeChoice : Aux.exn_typeBij :=
  let a : (string) ⊕ Unit → exn_type := fun
    | Sum.inl ((x0)) => .Fail x0
    | Sum.inr (()) => .Subscript
  let r : exn_type → (string) ⊕ Unit := fun
    | .Fail x0 => Sum.inl ((x0))
    | .Subscript => Sum.inr (())
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_⟩ | ⟨⟩ <;> rfl⟩⟩

/- HOL4: (∀a. exn_type_ABS (exn_type_REP a) = a) ∧ ∀r. (λx. T) r ⇔ exn_type_REP (exn_type_ABS r) = r -/
def exn_type_ABS := Aux.exn_typeChoice.abs
/- HOL4: (∀a. exn_type_ABS (exn_type_REP a) = a) ∧ ∀r. (λx. T) r ⇔ exn_type_REP (exn_type_ABS r) = r -/
def exn_type_REP := Aux.exn_typeChoice.rep
/- HOL4: exn_type_CONS = exn_type_ABS -/
def exn_type_CONS := Aux.exn_typeChoice.abs

/- HOL4: (∀a. idrec_ABS (idrec_REP a) = a) ∧ ∀r. (λx. T) r ⇔ idrec_REP (idrec_ABS r) = r -/
structure Aux.idrecBij (α : Type) where
  abs : (Nat × α) → idrec α
  rep : idrec α → (Nat × α)
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.idrecChoice {α : Type} : Aux.idrecBij α :=
  let a : (Nat × α) → idrec α := fun
    | (x0, x1) => .mk x0 x1
  let r : idrec α → (Nat × α) := fun
    | .mk x0 x1 => (x0, x1)
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rfl⟩⟩

/- HOL4: (∀a. idrec_ABS (idrec_REP a) = a) ∧ ∀r. (λx. T) r ⇔ idrec_REP (idrec_ABS r) = r -/
def idrec_ABS {α : Type} := (@Aux.idrecChoice α).abs
/- HOL4: (∀a. idrec_ABS (idrec_REP a) = a) ∧ ∀r. (λx. T) r ⇔ idrec_REP (idrec_ABS r) = r -/
def idrec_REP {α : Type} := (@Aux.idrecChoice α).rep
/- HOL4: idrec_CONS = idrec_ABS -/
def idrec_CONS {α : Type} := (@Aux.idrecChoice α).abs

/- HOL4: (∀a. my_type3_ABS (my_type3_REP a) = a) ∧ ∀r. (λx. T) r ⇔ my_type3_REP (my_type3_ABS r) = r -/
structure Aux.my_type3Bij where
  abs : (Nat × Nat) ⊕ Unit → my_type3
  rep : my_type3 → (Nat × Nat) ⊕ Unit
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.my_type3Choice : Aux.my_type3Bij :=
  let a : (Nat × Nat) ⊕ Unit → my_type3 := fun
    | Sum.inl ((x0, x1)) => .SomE x0 x1
    | Sum.inr (()) => .NonE
  let r : my_type3 → (Nat × Nat) ⊕ Unit := fun
    | .SomE x0 x1 => Sum.inl ((x0, x1))
    | .NonE => Sum.inr (())
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl⟩⟩

/- HOL4: (∀a. my_type3_ABS (my_type3_REP a) = a) ∧ ∀r. (λx. T) r ⇔ my_type3_REP (my_type3_ABS r) = r -/
def my_type3_ABS := Aux.my_type3Choice.abs
/- HOL4: (∀a. my_type3_ABS (my_type3_REP a) = a) ∧ ∀r. (λx. T) r ⇔ my_type3_REP (my_type3_ABS r) = r -/
def my_type3_REP := Aux.my_type3Choice.rep
/- HOL4: my_type3_CONS = my_type3_ABS -/
def my_type3_CONS := Aux.my_type3Choice.abs

/- HOL4: (∀a. non_eq_type_ABS (non_eq_type_REP a) = a) ∧ ∀r. (λx. T) r ⇔ non_eq_type_REP (non_eq_type_ABS r) = r -/
structure Aux.non_eq_typeBij where
  abs : ((Nat → Prop) × List Nat) → non_eq_type
  rep : non_eq_type → ((Nat → Prop) × List Nat)
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.non_eq_typeChoice : Aux.non_eq_typeBij :=
  let a : ((Nat → Prop) × List Nat) → non_eq_type := fun
    | (x0, x1) => .Non_Eq_Type x0 x1
  let r : non_eq_type → ((Nat → Prop) × List Nat) := fun
    | .Non_Eq_Type x0 x1 => (x0, x1)
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rfl⟩⟩

/- HOL4: (∀a. non_eq_type_ABS (non_eq_type_REP a) = a) ∧ ∀r. (λx. T) r ⇔ non_eq_type_REP (non_eq_type_ABS r) = r -/
def non_eq_type_ABS := Aux.non_eq_typeChoice.abs
/- HOL4: (∀a. non_eq_type_ABS (non_eq_type_REP a) = a) ∧ ∀r. (λx. T) r ⇔ non_eq_type_REP (non_eq_type_ABS r) = r -/
def non_eq_type_REP := Aux.non_eq_typeChoice.rep
/- HOL4: non_eq_type_CONS = non_eq_type_ABS -/
def non_eq_type_CONS := Aux.non_eq_typeChoice.abs

/- HOL4: (∀a. oldlit_ABS (oldlit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ oldlit_REP (oldlit_ABS r) = r -/
structure Aux.oldlitBij where
  abs : (Int) ⊕ (char) ⊕ (string) ⊕ (word8) ⊕ (word64) ⊕ (word64) → oldlit
  rep : oldlit → (Int) ⊕ (char) ⊕ (string) ⊕ (word8) ⊕ (word64) ⊕ (word64)
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.oldlitChoice : Aux.oldlitBij :=
  let a : (Int) ⊕ (char) ⊕ (string) ⊕ (word8) ⊕ (word64) ⊕ (word64) → oldlit := fun
    | Sum.inl ((x0)) => .IntLit x0
    | Sum.inr (Sum.inl ((x0))) => .Char x0
    | Sum.inr (Sum.inr (Sum.inl ((x0)))) => .StrLit x0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ((x0))))) => .Word8 x0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((x0)))))) => .Word64 x0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((x0)))))) => .Float64 x0
  let r : oldlit → (Int) ⊕ (char) ⊕ (string) ⊕ (word8) ⊕ (word64) ⊕ (word64) := fun
    | .IntLit x0 => Sum.inl ((x0))
    | .Char x0 => Sum.inr (Sum.inl ((x0)))
    | .StrLit x0 => Sum.inr (Sum.inr (Sum.inl ((x0))))
    | .Word8 x0 => Sum.inr (Sum.inr (Sum.inr (Sum.inl ((x0)))))
    | .Word64 x0 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ((x0))))))
    | .Float64 x0 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ((x0))))))
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> rfl⟩⟩

/- HOL4: (∀a. oldlit_ABS (oldlit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ oldlit_REP (oldlit_ABS r) = r -/
def oldlit_ABS := Aux.oldlitChoice.abs
/- HOL4: (∀a. oldlit_ABS (oldlit_REP a) = a) ∧ ∀r. (λx. T) r ⇔ oldlit_REP (oldlit_ABS r) = r -/
def oldlit_REP := Aux.oldlitChoice.rep
/- HOL4: oldlit_CONS = oldlit_ABS -/
def oldlit_CONS := Aux.oldlitChoice.abs

/- HOL4: (∀a. shape_test_ABS (shape_test_REP a) = a) ∧ ∀r. (λx. T) r ⇔ shape_test_REP (shape_test_ABS r) = r -/
structure Aux.shape_testBij where
  abs : (Nat) ⊕ (mlstring × Nat) → shape_test
  rep : shape_test → (Nat) ⊕ (mlstring × Nat)
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.shape_testChoice : Aux.shape_testBij :=
  let a : (Nat) ⊕ (mlstring × Nat) → shape_test := fun
    | Sum.inl ((x0)) => .ShapeTestA x0
    | Sum.inr ((x0, x1)) => .ShapeTestB x0 x1
  let r : shape_test → (Nat) ⊕ (mlstring × Nat) := fun
    | .ShapeTestA x0 => Sum.inl ((x0))
    | .ShapeTestB x0 x1 => Sum.inr ((x0, x1))
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_⟩ | ⟨_, _⟩ <;> rfl⟩⟩

/- HOL4: (∀a. shape_test_ABS (shape_test_REP a) = a) ∧ ∀r. (λx. T) r ⇔ shape_test_REP (shape_test_ABS r) = r -/
def shape_test_ABS := Aux.shape_testChoice.abs
/- HOL4: (∀a. shape_test_ABS (shape_test_REP a) = a) ∧ ∀r. (λx. T) r ⇔ shape_test_REP (shape_test_ABS r) = r -/
def shape_test_REP := Aux.shape_testChoice.rep
/- HOL4: shape_test_CONS = shape_test_ABS -/
def shape_test_CONS := Aux.shape_testChoice.abs



/- HOL4: (∀n. my_even n = if n = 0 then T else my_odd (n - 1)) /\
  (∀n. my_odd n = if n = 0 then F else my_even (n - 1)) -/
theorem parity_all_variable :
    (∀ n, my_even n ↔ (if n = 0 then True else my_odd (n - 1))) ∧
    (∀ n, my_odd n ↔ (if n = 0 then False else my_even (n - 1))) := by
  constructor <;> intro n <;> cases n <;> simp [my_even,my_odd]

/- HOL4: (∀n. even_flag n ⇔ if n = 0 then T else odd_flag (n - 1)) /\
  (∀n. odd_flag n ⇔ if n = 0 then F else even_flag (n - 1)) -/
theorem flags_all_variable :
    (∀ n, even_flag n ↔ (if n = 0 then True else odd_flag (n - 1))) ∧
    (∀ n, odd_flag n ↔ (if n = 0 then False else even_flag (n - 1))) := by
  constructor <;> intro n <;> cases n <;> simp [even_flag,odd_flag] <;> omega

/- HOL4: ∀P. P [] ∧ (∀t. P t ⇒ ∀h. P (h::t)) ⇒ ∀l. P l -/
theorem state_fold_trans_ind_stale :
    ∀ P : List α → Prop, P [] ∧ (∀ t, P t → ∀ h, P (h :: t)) → ∀ l, P l := by
  rintro P ⟨b,c⟩ l
  induction l with
  | nil => exact b
  | cons a l ih => exact c l ih a

/- HOL4: ∀P. (∀s. P [] s) ∧ (∀t. (∀s. P t s) ⇒ ∀h s. P (h::t) s) ⇒ ∀l s. P l s -/
theorem state_fold_trans_ind :
    ∀ P : List α → β → Prop,
      (∀ s, P [] s) ∧ (∀ t, (∀ s, P t s) → ∀ h s, P (h :: t) s) → ∀ l s, P l s := by
  rintro P ⟨b,c⟩ l
  induction l with
  | nil => exact b
  | cons a l ih => exact c l ih a

/- HOL4: induction_fold_ind (:'a) -/
theorem induction_fold_ind_local : induction_fold_ind α := by
  intro P f n t
  induction t using WellFounded.induction (_root_.measure (fun a : induction_tree α => sizeOf a)).wf generalizing n
  rename_i t ih
  apply f
  rintro l r rfl
  exact ⟨ih l (by change sizeOf l < sizeOf (induction_tree.IndBranch l r); simp; omega) _,
    ih r (by change sizeOf r < sizeOf (induction_tree.IndBranch l r); simp; omega) _⟩

/- HOL4: !w. word_msb (w:word64) =
         ((w && 0x8000000000000000w) = 0x8000000000000000w) -/
theorem word64_msb_thm :
    ∀ w : word64, word_msb w ↔ word_and w 0x8000000000000000 = 0x8000000000000000 := by
  have aux (n : Nat) (h : n = 64) (w : BitVec n) :
      w.getLsbD 63 = true ↔ w &&& 0x8000000000000000 = 0x8000000000000000 := by
    subst n
    have mask (j : Nat) : (0x8000000000000000 : BitVec 64).getLsbD j = decide (j = 63) := by
      change (BitVec.ofNat 64 (2^63)).getLsbD j = _
      change Nat.testBit (2^63) j = _
      simp only [Nat.testBit_two_pow,eq_comm]
    constructor
    · intro hw
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_and,mask]
      by_cases e : j = 63 <;> simp [e,hw]
    · intro hw
      have he := congrArg (fun x : BitVec 64 => x.getLsbD 63) hw
      simpa [mask] using he
  intro w
  unfold word_msb fcp_index
  rw [if_pos (by rw [Aux.dimindex_64]; decide)]
  simpa only [show dimindex (Fin 64) - 1 = 63 by rw [Aux.dimindex_64]] using
    aux _ Aux.dimindex_64 w

/- HOL4: arith_shift_right_ind -/
theorem arith_shift_right_ind_local : arith_shift_right_ind := by
  intro P f x n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    apply f
    intro k e _ _
    subst n
    dsimp only
    repeat' split
    all_goals exact ⟨ih _ (by omega) _,by omega⟩

/- HOL4: EqualityType (^a_inv) /\ EqualityType (^a_b_inv)
    /\ EqualityType (^a_c_inv_num) /\ EqualityType (^st_inv)
    /\ EqualityType (^st2_inv) -/
end ml_translator_test

namespace Aux.M5PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog ml_translator_test
open ml_translator hiding Eq And

def valueOK {α : Type} (R : α → v → Prop) (n : Nat) : Prop :=
  ∀ x u, sizeOf u < n → R x u → no_closures u ∧
    ∀ y w, R y w → (u = w ↔ x = y) ∧ types_match u w

theorem finishOK {α : Type} {R : α → v → Prop} (h : ∀ n, valueOK R n) : EqualityType R := by
  have H (x u) := h (sizeOf u + 1) x u (Nat.lt_succ_self _)
  exact ⟨fun x u hx => (H x u hx).1,
    fun x u y w p => ((H x u p.1).2 y w p.2).1,
    fun x u y w p => ((H x u p.1).2 y w p.2).2⟩

theorem natOK (n : Nat) : valueOK NUM n := by
  intro x u _ h
  rw [NUM,NUM_v] at h
  subst u
  refine ⟨by simp [no_closures],?_⟩
  intro y w hw
  rw [NUM,NUM_v] at hw
  subst w
  simp [types_match,lit_same_type]
  exact Int.ofNat_inj

theorem boolOK (n : Nat) : valueOK BOOL n := by
  intro x u _ h
  rw [BOOL,BOOL_v] at h
  subst u
  refine ⟨by unfold Boolv; split <;> simp [no_closures],?_⟩
  intro y w hw
  rw [BOOL,BOOL_v] at hw
  subst w
  by_cases p : x <;> by_cases q : y <;>
    simp [Boolv,p,q,types_match,ctor_same_type,same_type,types_match_list]

theorem boolListOK (n : Nat) :
    valueOK (LIST_TYPE BOOL) n := by
  induction n with
  | zero => simp [valueOK]
  | succ n ih =>
    intro x u hu hx
    cases x <;> rw [LIST_TYPE] at hx
    · subst u
      refine ⟨by simp [no_closures],?_⟩
      intro y w hy
      cases y <;> rw [LIST_TYPE] at hy
      · subst w
        simp [types_match,ctor_same_type,same_type,types_match_list]
      · obtain ⟨c,d,rfl,hc,hd⟩ := hy
        simp [types_match,ctor_same_type,same_type]
    · obtain ⟨a,b,rfl,ha,hb⟩ := hx
      simp at hu
      obtain ⟨ca,ea⟩ := boolOK (sizeOf a + 1) _ _ (by omega) ha
      obtain ⟨cb,eb⟩ := ih _ _ (by omega) hb
      refine ⟨by simp [no_closures,ca,cb],?_⟩
      intro y w hy
      cases y <;> rw [LIST_TYPE] at hy
      · subst w
        simp [types_match,ctor_same_type,same_type]
      · obtain ⟨c,d,rfl,hc,hd⟩ := hy
        obtain ⟨qa,ta⟩ := ea _ _ hc
        obtain ⟨qb,tb⟩ := eb _ _ hd
        simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]

theorem aOK (n : Nat) :
    valueOK (ML_TRANSLATOR_TEST_A_TYPE_TYPE) n ∧
    valueOK (ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_2) n ∧
    valueOK (ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_3) n ∧
    valueOK (ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_1) n := by
  induction n with
  | zero => simp [valueOK]
  | succ n ih =>
    obtain ⟨ihR,ihL,ihP,ihS⟩ := ih
    refine ⟨?_,?_,?_,?_⟩
    · intro x u hu hx
      cases x <;> rw [ML_TRANSLATOR_TEST_A_TYPE_TYPE] at hx
      · subst u
        refine ⟨by simp [no_closures],?_⟩
        intro y w hy
        cases y <;> rw [ML_TRANSLATOR_TEST_A_TYPE_TYPE] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type,types_match_list]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihS _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := ihL _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ML_TRANSLATOR_TEST_A_TYPE_TYPE] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]
    · intro x u hu hx
      cases x <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_2] at hx
      · subst u
        refine ⟨by simp [no_closures],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_2] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type,types_match_list]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihP _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := ihL _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_2] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]
    · intro x u hu hx
      cases x <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_3] at hx
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihR _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := natOK (sizeOf b + 1) _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_3] at hy
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]
    · intro x u hu hx
      cases x <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_1] at hx
      · subst u
        refine ⟨by simp [no_closures],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_1] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type,types_match_list]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihR _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := ihS _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_TYPE_TYPE_aux_1] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]

theorem abOK (n : Nat) :
    valueOK (ML_TRANSLATOR_TEST_A_B_TYPE_TYPE) n ∧
    valueOK (ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_1) n ∧
    valueOK (ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_2) n := by
  induction n with
  | zero => simp [valueOK]
  | succ n ih =>
    obtain ⟨ihR,ihL,ihP⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro x u hu hx
      cases x <;> rw [ML_TRANSLATOR_TEST_A_B_TYPE_TYPE] at hx
      · subst u
        refine ⟨by simp [no_closures],?_⟩
        intro y w hy
        cases y <;> rw [ML_TRANSLATOR_TEST_A_B_TYPE_TYPE] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type,types_match_list]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := boolListOK (sizeOf a + 1) _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := ihL _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ML_TRANSLATOR_TEST_A_B_TYPE_TYPE] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]
    · intro x u hu hx
      cases x <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_1] at hx
      · subst u
        refine ⟨by simp [no_closures],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_1] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type,types_match_list]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihP _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := ihL _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_1] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]
    · intro x u hu hx
      cases x <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_2] at hx
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihR _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := natOK (sizeOf b + 1) _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_B_TYPE_TYPE_aux_2] at hy
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]

theorem acOK (n : Nat) :
    valueOK (ML_TRANSLATOR_TEST_A_C_TYPE_TYPE NUM NUM) n ∧
    valueOK (ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_1 NUM NUM) n ∧
    valueOK (ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_2 NUM NUM) n := by
  induction n with
  | zero => simp [valueOK]
  | succ n ih =>
    obtain ⟨ihR,ihL,ihP⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro x u hu hx
      cases x <;> rw [ML_TRANSLATOR_TEST_A_C_TYPE_TYPE] at hx
      · subst u
        refine ⟨by simp [no_closures],?_⟩
        intro y w hy
        cases y <;> rw [ML_TRANSLATOR_TEST_A_C_TYPE_TYPE] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type,types_match_list]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,rfl,ha⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := natOK (sizeOf a + 1) _ _ (by omega) ha
        refine ⟨by simp [no_closures,ca],?_⟩
        intro y w hy
        cases y <;> rw [ML_TRANSLATOR_TEST_A_C_TYPE_TYPE] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,rfl,ha⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := natOK (sizeOf a + 1) _ _ (by omega) ha
        refine ⟨by simp [no_closures,ca],?_⟩
        intro y w hy
        cases y <;> rw [ML_TRANSLATOR_TEST_A_C_TYPE_TYPE] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,rfl,ha⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihL _ _ (by omega) ha
        refine ⟨by simp [no_closures,ca],?_⟩
        intro y w hy
        cases y <;> rw [ML_TRANSLATOR_TEST_A_C_TYPE_TYPE] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,rfl,hc⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta]
    · intro x u hu hx
      cases x <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_1] at hx
      · subst u
        refine ⟨by simp [no_closures],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_1] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type,types_match_list]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          simp [types_match,ctor_same_type,same_type]
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihP _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := ihL _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_1] at hy
        · subst w
          simp [types_match,ctor_same_type,same_type]
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]
    · intro x u hu hx
      cases x <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_2] at hx
      · obtain ⟨a,b,rfl,ha,hb⟩ := hx
        simp at hu
        obtain ⟨ca,ea⟩ := ihR _ _ (by omega) ha
        obtain ⟨cb,eb⟩ := natOK (sizeOf b + 1) _ _ (by omega) hb
        refine ⟨by simp [no_closures,ca,cb],?_⟩
        intro y w hy
        cases y <;> rw [ml_translator_test.Aux.ML_TRANSLATOR_TEST_A_C_TYPE_TYPE_aux_2] at hy
        · obtain ⟨c,d,rfl,hc,hd⟩ := hy
          obtain ⟨qa,ta⟩ := ea _ _ hc
          obtain ⟨qb,tb⟩ := eb _ _ hd
          simp [types_match,ctor_same_type,same_type,types_match_list,qa,ta,qb,tb]

theorem simpleOK (n : Nat) : valueOK ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE n := by
  intro x u _ hx
  cases x <;> rw [ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE] at hx <;> subst u <;>
    refine ⟨by simp [no_closures],?_⟩ <;> intro y w hy <;> cases y <;>
      rw [ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE] at hy <;> subst w <;>
      simp [types_match,ctor_same_type,same_type,types_match_list]

theorem simple2OK (n : Nat) : valueOK ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE n := by
  intro x u _ hx
  cases x <;> rw [ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE] at hx <;> subst u <;>
    refine ⟨by simp [no_closures],?_⟩ <;> intro y w hy <;> cases y <;>
      rw [ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE] at hy <;> subst w <;>
      simp [types_match,ctor_same_type,same_type,types_match_list]

end Aux.M5PartB

namespace ml_translator_test
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And

theorem EqTyp_test_lemmas :
    EqualityType ML_TRANSLATOR_TEST_A_TYPE_TYPE ∧
    EqualityType ML_TRANSLATOR_TEST_A_B_TYPE_TYPE ∧
    EqualityType (ML_TRANSLATOR_TEST_A_C_TYPE_TYPE NUM NUM) ∧
    EqualityType ML_TRANSLATOR_TEST_SIMPLE_TYPE_TYPE ∧
    EqualityType ML_TRANSLATOR_TEST_SIMPLE_TYPE2_TYPE := by
  exact ⟨Aux.M5PartB.finishOK (fun n => (Aux.M5PartB.aOK n).1),
    Aux.M5PartB.finishOK (fun n => (Aux.M5PartB.abOK n).1),
    Aux.M5PartB.finishOK (fun n => (Aux.M5PartB.acOK n).1),
    Aux.M5PartB.finishOK Aux.M5PartB.simpleOK,
    Aux.M5PartB.finishOK Aux.M5PartB.simple2OK⟩

/- HOL4: char_at_unsafe_side s n ⇔ n < strlen s -/
theorem char_at_unsafe_side_bound (s : mlstring) (n : Nat) : char_at_unsafe_side s n ↔ n < strlen s := by
  rfl

end ml_translator_test
