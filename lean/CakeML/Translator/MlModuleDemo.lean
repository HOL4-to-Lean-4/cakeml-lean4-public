import CakeML.Translator.MlTranslator

noncomputable section
open Classical
namespace ml_module_demo
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And

/- HOL4: Datatype:
  even = Even num -/
inductive even where
  | Even : Nat → even
export even (Even)

/- HOL4: ∀a0 f. even_CASE (Even a0) f = f a0 -/
def even_CASE {ρ : Type} (x : even)
    (f0 : Nat → ρ) : ρ :=
  match x with
  | .Even x0 => f0 x0

/- HOL4: ∀a0. even_size (Even a0) = 1 + a0 -/
def even_size : even → Nat
  | .Even x0 => 1 + x0

/- HOL4: (∀a. even_ABS (even_REP a) = a) ∧ ∀r. (λx. T) r ⇔ even_REP (even_ABS r) = r -/
structure Aux.evenBij where
  abs : (Nat) → even
  rep : even → (Nat)
  left : ∀ a, abs (rep a) = a
  right : ∀ r, rep (abs r) = r

def Aux.evenChoice : Aux.evenBij :=
  let a : (Nat) → even := fun
    | (x0) => .Even x0
  let r : even → (Nat) := fun
    | .Even x0 => (x0)
  Classical.choice ⟨⟨a, r, by intro x; cases x <;> rfl, by
    intro x
    rcases x with ⟨_⟩ <;> rfl⟩⟩

/- HOL4: (∀a. even_ABS (even_REP a) = a) ∧ ∀r. (λx. T) r ⇔ even_REP (even_ABS r) = r -/
def even_ABS := Aux.evenChoice.abs
/- HOL4: (∀a. even_ABS (even_REP a) = a) ∧ ∀r. (λx. T) r ⇔ even_REP (even_ABS r) = r -/
def even_REP := Aux.evenChoice.rep
/- HOL4: even_CONS = even_ABS -/
def even_CONS := Aux.evenChoice.abs


/- HOL4: Definition zero_def:
  zero = Even 0 -/
def zero := Even 0
/- HOL4: Definition two_def:
  two = Even 2 -/
def two := Even 2
/- HOL4: Definition add_def:
  add x y =
    case x of Even m => case y of Even n => Even (m + n) -/
def add : even → even → even
  | .Even x, .Even y => Even (x+y)
/- HOL4: ∀x_1_x1_1_ v. EVEN_TYPE (Even x_1_x1_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Even» 3 0)) [v1_1] ∧ NUM x_1_x1_1_ v1_1 -/
def EVEN_TYPE : even → v → Prop
  | .Even x, u => ∃ y, u = Conv (some (TypeStamp (mlit "Even") 3 0)) [y] ∧ NUM x y
/- HOL4: ∀n. EVEN_v (Even n) = Conv (SOME (TypeStamp «Even» 3 0)) [NUM_v n] -/
def EVEN_v : even → v
  | .Even x => Conv (some (TypeStamp (mlit "Even") 3 0)) [NUM_v x]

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
/- HOL4: EVEN_TYPE zero zero_v -/
def zero_v := EVEN_v zero
/- HOL4: ∀po. zero_refs po = [] -/
def zero_refs (_ : PO) : store v := []
/- HOL4: ∀ffi po.
    ml_module_demo_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := zero_po po; eval_oracle := K (F,K (K (K 0)))|> -/
structure Aux.zeroOracle where
  fn : PO → PO
def zero_po := (Classical.choice (show Nonempty Aux.zeroOracle from ⟨⟨fun p => p⟩⟩)).fn
/- HOL4: EVEN_TYPE two two_v -/
def two_v := EVEN_v two
/- HOL4: ∀po. two_refs po = [] -/
def two_refs (_ : PO) : store v := []
/- HOL4: ∀ffi po.
    ml_module_demo_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := two_po po; eval_oracle := K (F,K (K (K 0)))|> -/
/- HOL4: two_po, without a saved equation; the theorem about the theory's code that HOL4 saves allows only the identity -/
def two_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po
/- HOL4: ml_module_demo_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def ml_module_demo_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)

/- HOL4: ml_module_demo_env_0 = write_cons «Even» (1,TypeStamp «Even» 3 0) ml_module_demo_env -/
def ml_module_demo_env_0 : sem_env v :=
  write_cons (mlit "Even") (1,TypeStamp (mlit "Even") 3 0) ml_module_demo_env

/- HOL4: ml_module_demo_env_1 = write «zero» zero_v ml_module_demo_env_0 -/
def ml_module_demo_env_1 : sem_env v :=
  write (mlit "zero") zero_v ml_module_demo_env_0

/- HOL4: ml_module_demo_env_2 = write «two» two_v ml_module_demo_env_1 -/
def ml_module_demo_env_2 : sem_env v :=
  write (mlit "two") two_v ml_module_demo_env_1

/- HOL4: add_v =
  Closure (merge_env ml_module_demo_env_2 (merge_env empty_env init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Even»)) [Pvar «v2»],
            Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «Even»)) [Pvar «v1»],
                Con (SOME (Short «Even»)) [App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]])])])) -/
def add_v : v :=
  Closure (merge_env ml_module_demo_env_2 (merge_env empty_env init_env)) (mlit "v3")
    (ast.Fun (mlit "v4")
       (ast.Mat (ast.Var (Short (mlit "v3")))
          [(ast.Pcon (some (Short (mlit "Even"))) [ast.Pvar (mlit "v2")],
            ast.Mat (ast.Var (Short (mlit "v4")))
              [(ast.Pcon (some (Short (mlit "Even"))) [ast.Pvar (mlit "v1")],
                ast.Con (some (Short (mlit "Even"))) [ast.App (Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])])]))

/- HOL4: ml_module_demo_env_3 = write «add» add_v ml_module_demo_env_2 -/
def ml_module_demo_env_3 : sem_env v :=
  write (mlit "add") add_v ml_module_demo_env_2

/- HOL4: ml_module_demo_env_4 = write_mod «Even» ml_module_demo_env_3 empty_env -/
def ml_module_demo_env_4 : sem_env v :=
  write_mod (mlit "Even") ml_module_demo_env_3 empty_env

/- HOL4: ∀ffi po.
    ml_module_demo_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_module_demo_st_0 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 4, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    ml_module_demo_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := zero_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_module_demo_st_1 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 4, next_exn_stamp := 4, ptr_eq_oracle := zero_po x.2}
/- HOL4: ∀ffi po.
    ml_module_demo_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := two_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_module_demo_st_2 {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 4, next_exn_stamp := 4, ptr_eq_oracle := two_po x.2}
/- HOL4: ∀ffi po.
    ml_module_demo_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def ml_module_demo_st {φ : Type} (x : ffi_state φ × PO) : state φ :=
  {init_state x.1 with next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}


end ml_module_demo
