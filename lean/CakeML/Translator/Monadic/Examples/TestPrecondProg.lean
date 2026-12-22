import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace test_precondProg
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
  state_refs = <| the_num : num ;
                  the_num_array : num list ;
                  the_int_array : int list |>
End -/
structure state_refs where
  the_num : Nat
  the_num_array : List Nat
  the_int_array : List Int
  deriving Nonempty
/- HOL4: Datatype:
  state_exn = Fail string | Subscript
End -/
inductive state_exn where
  | Fail : string → state_exn
  | Subscript : state_exn
  deriving Nonempty
export state_exn (Fail Subscript)
/- HOL4: ∀e1. failwith e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail (x0 : string) : M state_refs β state_exn := fun s => (M_failure (Fail x0),s)
/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => f e1 state
       | (M_failure Subscript,state) => (M_failure Subscript,state)) -/
def handle_Fail (x : M state_refs β state_exn) (f : string → M state_refs β state_exn) : M state_refs β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail x0),t) => f x0 t
  | r => r
/- HOL4: raise_Subscript = (λstate. (M_failure Subscript,state)) -/
def raise_Subscript  : M state_refs β state_exn := fun s => (M_failure (Subscript ),s)
/- HOL4: ∀x f.
    handle_Subscript x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => (M_failure (Fail e1),state)
       | (M_failure Subscript,state) => f state) -/
def handle_Subscript (x : M state_refs β state_exn) (f : M state_refs β state_exn) : M state_refs β state_exn := fun s =>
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
/- HOL4: get_the_num = (λstate. (M_success state.the_num,state)) -/
def get_the_num : M state_refs (Nat) γ := fun s => (M_success s.the_num,s)
/- HOL4: ∀x. set_the_num x = (λstate. (M_success (),state with the_num := x)) -/
def set_the_num (x : Nat) : M state_refs Unit γ := fun s => (M_success (),{s with the_num := x})
/- HOL4: ref_init_the_num = 0 -/
def ref_init_the_num : Nat := 0
/- HOL4: NUM ref_init_the_num ref_init_the_num_v -/
def ref_init_the_num_v := NUM_v ref_init_the_num
/- HOL4: ∀po. ref_init_the_num_refs po = [] -/
def ref_init_the_num_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_the_numOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_the_num_po -/
def ref_init_the_num_po := (Classical.choice (inferInstance : Nonempty ref_init_the_numOracle)).fn
/- HOL4: get_the_num_array = (λstate. (M_success state.the_num_array,state)) -/
def get_the_num_array : M state_refs (List Nat) γ := fun s => (M_success s.the_num_array,s)
/- HOL4: ∀x. set_the_num_array x = (λstate. (M_success (),state with the_num_array := x)) -/
def set_the_num_array (x : List Nat) : M state_refs Unit γ := fun s => (M_success (),{s with the_num_array := x})
/- HOL4: the_num_array_length = Marray_length (λstate. state.the_num_array) -/
def the_num_array_length : M state_refs Nat γ := Marray_length state_refs.the_num_array
/- HOL4: the_num_array_sub = Marray_sub (λstate. state.the_num_array) Subscript -/
def the_num_array_sub : Nat → M state_refs Nat state_exn := Marray_sub state_refs.the_num_array Subscript
/- HOL4: update_the_num_array = Marray_update (λstate. state.the_num_array) (λx state. state with the_num_array := x) Subscript -/
def update_the_num_array := Marray_update state_refs.the_num_array (fun x (s : state_refs) => {s with the_num_array := x}) Subscript
/- HOL4: alloc_the_num_array = Marray_alloc (λx state. state with the_num_array := x) -/
def alloc_the_num_array (n : Nat) (x : Nat) : M state_refs Unit γ := Marray_alloc (fun x (s : state_refs) => {s with the_num_array := x}) n x
/- HOL4: rarray_init_the_num_array = [] -/
def rarray_init_the_num_array : List Nat := []
/- HOL4: rarray_init_the_num_array_v = [] -/
def rarray_init_the_num_array_v : List v := []
/- HOL4: get_the_int_array = (λstate. (M_success state.the_int_array,state)) -/
def get_the_int_array : M state_refs (List Int) γ := fun s => (M_success s.the_int_array,s)
/- HOL4: ∀x. set_the_int_array x = (λstate. (M_success (),state with the_int_array := x)) -/
def set_the_int_array (x : List Int) : M state_refs Unit γ := fun s => (M_success (),{s with the_int_array := x})
/- HOL4: the_int_array_length = Marray_length (λstate. state.the_int_array) -/
def the_int_array_length : M state_refs Nat γ := Marray_length state_refs.the_int_array
/- HOL4: the_int_array_sub = Marray_sub (λstate. state.the_int_array) Subscript -/
def the_int_array_sub : Nat → M state_refs Int state_exn := Marray_sub state_refs.the_int_array Subscript
/- HOL4: update_the_int_array = Marray_update (λstate. state.the_int_array) (λx state. state with the_int_array := x) Subscript -/
def update_the_int_array := Marray_update state_refs.the_int_array (fun x (s : state_refs) => {s with the_int_array := x}) Subscript
/- HOL4: alloc_the_int_array = Marray_alloc (λx state. state with the_int_array := x) -/
def alloc_the_int_array (n : Nat) (x : Int) : M state_refs Unit γ := Marray_alloc (fun x (s : state_refs) => {s with the_int_array := x}) n x
/- HOL4: rarray_init_the_int_array = [] -/
def rarray_init_the_int_array : List Int := []
/- HOL4: rarray_init_the_int_array_v = [] -/
def rarray_init_the_int_array_v : List v := []
/- HOL4: rarray_init_the_int_array_loc = Loc T 3 -/
def rarray_init_the_int_array_loc := Loc True 3
/- HOL4: rarray_init_the_int_array_ref = Loc T 4 -/
def rarray_init_the_int_array_ref := Loc True 4
/- HOL4: rarray_init_the_num_array_loc = Loc T 1 -/
def rarray_init_the_num_array_loc := Loc True 1
/- HOL4: rarray_init_the_num_array_ref = Loc T 2 -/
def rarray_init_the_num_array_ref := Loc True 2
/- HOL4: the_num = Loc T 0 -/
def the_num := Loc True 0
/- HOL4: STATE_REFS =
  (λstate.
     REF_REL NUM the_num state.the_num * RARRAY_REL NUM rarray_init_the_num_array_ref state.the_num_array *
     RARRAY_REL INT rarray_init_the_int_array_ref state.the_int_array) -/
def STATE_REFS (s : state_refs) : hprop := STAR (REF_REL NUM the_num s.the_num) (STAR (RARRAY_REL NUM rarray_init_the_num_array_ref s.the_num_array) (RARRAY_REL INT rarray_init_the_int_array_ref s.the_int_array))
/- HOL4: ∀x y z. f1 x y z = st_ex_return (x + y + z) -/
def f1 (x y z : Nat) : M α Nat β := st_ex_return (x+y+z)
/- HOL4: ∀x y z. f2 x y z = st_ex_return (HD x + y + z) -/
def f2 (x : List Nat) (y z : Nat) : M α Nat β := st_ex_return (HD x+y+z)
/- HOL4: ∀x. f3 x = st_ex_return (HD x) -/
def f3 [Nonempty α] (xs : List α) : M β α γ := st_ex_return (HD xs)
/- HOL4: ∀x. f4 x = st_ex_bind (st_ex_return x) (λy. st_ex_return y) -/
def f4 (x : α) : M β α γ := st_ex_bind (st_ex_return x) st_ex_return
/- HOL4: ∀l n1. f5 l n1 = st_ex_bind get_the_num (λn2. st_ex_return l❲n1 + n2❳) -/
def f5 [Nonempty α] (xs : List α) (n : Nat) : M state_refs α β := st_ex_bind get_the_num fun m => st_ex_return (EL (n+m) xs)
/- HOL4: ∀l n. f6 l n = f5 l n -/
def f6 [Nonempty α] (xs : List α) (n : Nat) : M state_refs α β := f5 xs n
/- HOL4: ∀x y z. f7 x y z = f1 x y z -/
def f7 (x y z : Nat) : M α Nat β := f1 x y z
/- HOL4: (∀x xs n. f8 (x::xs) n = st_ex_bind (f8 xs n) (λl. st_ex_return (1 + l))) ∧ ∀n. f8 [] n = st_ex_return n -/
def f8 : List α → Nat → M β Nat γ
  | [],n => st_ex_return n
  | _::xs,n => st_ex_bind (f8 xs n) fun m => st_ex_return (1+m)
/- HOL4: (∀x xs n. f9 (x::xs) n = st_ex_bind (f9 xs n) (λl. st_ex_return (1 + l))) ∧ ∀n. f9 [] n = st_ex_return (HD n) -/
def f9 : List α → List Nat → M β Nat γ
  | [],n => st_ex_return (HD n)
  | _::xs,n => st_ex_bind (f9 xs n) fun m => st_ex_return (1+m)
/- HOL4: ∀y. f10 y = handle_Fail (st_ex_bind (failwith "fail") (λx. st_ex_return x)) (λe. st_ex_return e) -/
def f10 (_ : α) : M state_refs string state_exn := handle_Fail (st_ex_bind (raise_Fail (HOL.lit "fail")) st_ex_return) st_ex_return
/- HOL4: ∀x. f11 x = case x of [] => st_ex_return 0 | x'::xs => st_ex_bind (f11 xs) (λl. st_ex_return (1 + l)) -/
def f11 : List α → M β Nat γ
  | [] => st_ex_return 0
  | _::xs => st_ex_bind (f11 xs) fun n => st_ex_return (1+n)
/- HOL4: ∀x. f12 x = (st_ex_return 1 otherwise st_ex_return 0) -/
def f12 (_ : α) : M β Nat γ := st_ex_return 1
/- HOL4: ∀v. hd_side v ⇔ v ≠ [] ∧ ∃t h. v = h::t -/
def hd_side (l : List α) := l ≠ []
/- HOL4: ∀v. tl_side v ⇔ v ≠ [] ∧ ∃t h. v = h::t -/
def tl_side (l : List α) := l ≠ []
/- HOL4: ∀a0 a1.
    el_side a0 a1 ⇔
    (a0 = 0 ⇒ hd_side a1) ∧
    ∀x1_n_. a0 = SUC x1_n_ ⇒ ((T ∧ 1 ≤ SUC x1_n_) ∧ el_side (SUC x1_n_ − 1) (TL a1)) ∧ tl_side a1 -/
def el_side (i : Nat) (l : List α) := i < l.length
/- HOL4: ∀st1 v1 v2 v3. f2_side st1 v1 v2 v3 ⇔ hd_side v1 -/
def f2_side (_ : state_refs) (x : List Nat) (_ _ : Nat) := hd_side x
/- HOL4: ∀st1 v1. f3_side st1 v1 ⇔ hd_side v1 -/
def f3_side (_ : state_refs) (x : List β) := hd_side x
/- HOL4: ∀st1 v2 v3. f5_side st1 v2 v3 ⇔ el_side (v3 + st1.the_num) v2 -/
def f5_side (s : state_refs) (x : List α) (n : Nat) := el_side (n+s.the_num) x
/- HOL4: ∀st1 v1 v2. f6_side st1 v1 v2 ⇔ f5_side st1 v1 v2 -/
def f6_side (s : state_refs) (x : List α) (n : Nat) := f5_side s x n
/- HOL4: ∀a0 a1 a2. f9_side a0 a1 a2 ⇔ ∀x3_v3_ x2_v2_. (a1 = [] ⇒ hd_side a2) ∧ (a1 = x3_v3_::x2_v2_ ⇒ f9_side a0 x2_v2_ a2) -/
def f9_side (_ : state_refs) (_ : List β) (n : List Nat) := hd_side n
/- HOL4: Datatype: tree = T1 (num list) | T2 (tree list) -/
inductive tree where
  | T1 : List Nat → tree
  | T2 : List tree → tree
  deriving Nonempty
export tree (T1 T2)
mutual
/- HOL4: (∀l. TREE_v (T1 l) = Conv (SOME (TypeStamp «T1» 3 0)) [LIST_v NUM_v l]) ∧
  (∀l. TREE_v (T2 l) = Conv (SOME (TypeStamp «T2» 3 1)) [TREE_v_aux_1 l]) ∧
  TREE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. TREE_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [TREE_v h; TREE_v_aux_1 t] -/
def TREE_v : tree → v
  | .T1 x => Conv (some (TypeStamp (mlit "T1") 3 0)) [LIST_v NUM_v x]
  | .T2 xs => Conv (some (TypeStamp (mlit "T2") 3 1)) [TREE_v_aux_1 xs]
/- HOL4: (∀l. TREE_v (T1 l) = Conv (SOME (TypeStamp «T1» 3 0)) [LIST_v NUM_v l]) ∧
  (∀l. TREE_v (T2 l) = Conv (SOME (TypeStamp «T2» 3 1)) [TREE_v_aux_1 l]) ∧
  TREE_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h. TREE_v_aux_1 (h::t) = Conv (SOME (TypeStamp «::» 1 1)) [TREE_v h; TREE_v_aux_1 t] -/
def TREE_v_aux_1 : List tree → v
  | [] => Conv (some (TypeStamp (mlit "[]") 1 0)) []
  | x::xs => Conv (some (TypeStamp (mlit "::") 1 1)) [TREE_v x,TREE_v_aux_1 xs]
end
/- HOL4: (∀x_1_x1_1_ v.
     TREE_TYPE (T1 x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «T1» 3 0)) [v2_1] ∧ LIST_TYPE NUM x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    TREE_TYPE (T2 x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «T2» 3 1)) [v1_1] ∧ LIST_TYPE TREE_TYPE x_2_x2_1_ v1_1 -/
def TREE_TYPE (x : tree) (w : v) := w = TREE_v x
mutual
/- HOL4: (∀l. tree_sum (T1 l) = st_ex_return (HD l)) ∧ (∀x. tree_sum (T2 x) = tree_suml x) ∧ tree_suml [] = st_ex_return 0 ∧
  ∀t l. tree_suml (t::l) = st_ex_bind (tree_sum t) (λx1. st_ex_bind (tree_suml l) (λx2. st_ex_return (x1 + x2))) -/
def tree_sum : tree → M α Nat β
  | .T1 x => st_ex_return (HD x)
  | .T2 xs => tree_suml xs
/- HOL4: (∀l. tree_sum (T1 l) = st_ex_return (HD l)) ∧ (∀x. tree_sum (T2 x) = tree_suml x) ∧ tree_suml [] = st_ex_return 0 ∧
  ∀t l. tree_suml (t::l) = st_ex_bind (tree_sum t) (λx1. st_ex_bind (tree_suml l) (λx2. st_ex_return (x1 + x2))) -/
def tree_suml : List tree → M α Nat β
  | [] => st_ex_return 0
  | x::xs => st_ex_bind (tree_sum x) fun u => st_ex_bind (tree_suml xs) fun v => st_ex_return (u+v)
end
mutual
/- HOL4: (∀l. tree_sum2 (T1 l) = st_ex_return 1) ∧ (∀x. tree_sum2 (T2 x) = tree_suml2 x) ∧ tree_suml2 [] = st_ex_return 0 ∧
  ∀t l. tree_suml2 (t::l) = st_ex_bind (tree_sum2 t) (λx1. st_ex_bind (tree_suml2 l) (λx2. st_ex_return (x1 + x2))) -/
def tree_sum2 : tree → M α Nat β
  | .T1 x => st_ex_return 1
  | .T2 xs => tree_suml2 xs
/- HOL4: (∀l. tree_sum2 (T1 l) = st_ex_return 1) ∧ (∀x. tree_sum2 (T2 x) = tree_suml2 x) ∧ tree_suml2 [] = st_ex_return 0 ∧
  ∀t l. tree_suml2 (t::l) = st_ex_bind (tree_sum2 t) (λx1. st_ex_bind (tree_suml2 l) (λx2. st_ex_return (x1 + x2))) -/
def tree_suml2 : List tree → M α Nat β
  | [] => st_ex_return 0
  | x::xs => st_ex_bind (tree_sum2 x) fun u => st_ex_bind (tree_suml2 xs) fun v => st_ex_return (u+v)
end
mutual
/- HOL4: (∀l. tree_sum3 (T1 l) = st_ex_return (HD l)) ∧ (∀x. tree_sum3 (T2 x) = tree_suml3 x) ∧
  tree_suml3 [] = st_ex_return 0 ∧
  ∀t l. tree_suml3 (t::l) = st_ex_bind (tree_sum3 t) (λx1. st_ex_bind (tree_suml3 l) (λx2. st_ex_return (x1 + x2))) -/
def tree_sum3 : tree → M α Nat β
  | .T1 x => st_ex_return (HD x)
  | .T2 xs => tree_suml3 xs
/- HOL4: (∀l. tree_sum3 (T1 l) = st_ex_return (HD l)) ∧ (∀x. tree_sum3 (T2 x) = tree_suml3 x) ∧
  tree_suml3 [] = st_ex_return 0 ∧
  ∀t l. tree_suml3 (t::l) = st_ex_bind (tree_sum3 t) (λx1. st_ex_bind (tree_suml3 l) (λx2. st_ex_return (x1 + x2))) -/
def tree_suml3 : List tree → M α Nat β
  | [] => st_ex_return 0
  | x::xs => st_ex_bind (tree_sum3 x) fun u => st_ex_bind (tree_suml3 xs) fun v => st_ex_return (u+v)
end
mutual
/- HOL4: (∀a0 a1.
     tree_sum_side a0 a1 ⇔
     ∀x3_v1_ x2_v2_. (a1 = T1 x3_v1_ ⇒ hd_side x3_v1_) ∧ (a1 = T2 x2_v2_ ⇒ tree_suml_side a0 x2_v2_)) ∧
  ∀a2 a3.
    tree_suml_side a2 a3 ⇔
    ∀x5_v4_ x4_v3_.
      a3 = x5_v4_::x4_v3_ ⇒
      tree_sum_side a2 x5_v4_ ∧
      ∀x3_z_. FST (tree_sum x5_v4_ a2) = M_success x3_z_ ⇒ tree_suml_side (SND (tree_sum x5_v4_ a2)) x4_v3_ -/
def tree_sum_side (s : state_refs) : tree → Prop
  | .T1 l => hd_side l
  | .T2 l => tree_suml_side s l
/- HOL4: (∀a0 a1.
     tree_sum_side a0 a1 ⇔
     ∀x3_v1_ x2_v2_. (a1 = T1 x3_v1_ ⇒ hd_side x3_v1_) ∧ (a1 = T2 x2_v2_ ⇒ tree_suml_side a0 x2_v2_)) ∧
  ∀a2 a3.
    tree_suml_side a2 a3 ⇔
    ∀x5_v4_ x4_v3_.
      a3 = x5_v4_::x4_v3_ ⇒
      tree_sum_side a2 x5_v4_ ∧
      ∀x3_z_. FST (tree_sum x5_v4_ a2) = M_success x3_z_ ⇒ tree_suml_side (SND (tree_sum x5_v4_ a2)) x4_v3_ -/
def tree_suml_side (s : state_refs) : List tree → Prop
  | [] => True
  | t::ts => tree_sum_side s t ∧ tree_suml_side s ts
end
/- HOL4: (∀a0 a1.
     tree_sum_1_side a0 a1 ⇔
     ∀x3_v1_ x2_v2_. (a1 = T1 x3_v1_ ⇒ hd_side x3_v1_) ∧ (a1 = T2 x2_v2_ ⇒ tree_suml_1_side a0 x2_v2_)) ∧
  ∀a2 a3.
    tree_suml_1_side a2 a3 ⇔
    ∀x5_v4_ x4_v3_.
      a3 = x5_v4_::x4_v3_ ⇒
      tree_sum_1_side a2 x5_v4_ ∧
      ∀x3_z_. FST (tree_sum x5_v4_ a2) = M_success x3_z_ ⇒ tree_suml_1_side (SND (tree_sum x5_v4_ a2)) x4_v3_ -/
def tree_sum_1_side (s : state_refs) := tree_sum_side s
/- HOL4: (∀a0 a1.
     tree_sum_1_side a0 a1 ⇔
     ∀x3_v1_ x2_v2_. (a1 = T1 x3_v1_ ⇒ hd_side x3_v1_) ∧ (a1 = T2 x2_v2_ ⇒ tree_suml_1_side a0 x2_v2_)) ∧
  ∀a2 a3.
    tree_suml_1_side a2 a3 ⇔
    ∀x5_v4_ x4_v3_.
      a3 = x5_v4_::x4_v3_ ⇒
      tree_sum_1_side a2 x5_v4_ ∧
      ∀x3_z_. FST (tree_sum x5_v4_ a2) = M_success x3_z_ ⇒ tree_suml_1_side (SND (tree_sum x5_v4_ a2)) x4_v3_ -/
def tree_suml_1_side (s : state_refs) := tree_suml_side s
/- HOL4: test_precondProg_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def test_precondProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: test_precondProg_env_0 =
  write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) test_precondProg_env -/
def test_precondProg_env_0 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) test_precondProg_env
/- HOL4: test_precondProg_env_1 = write «ref_init_the_num» ref_init_the_num_v test_precondProg_env_0 -/
def test_precondProg_env_1 : sem_env v :=
  write (mlit "ref_init_the_num") ref_init_the_num_v test_precondProg_env_0
/- HOL4: test_precondProg_env_2 = write «the_num» the_num test_precondProg_env_1 -/
def test_precondProg_env_2 : sem_env v :=
  write (mlit "the_num") the_num test_precondProg_env_1
/- HOL4: test_precondProg_env_3 = write «the_num_array» rarray_init_the_num_array_ref test_precondProg_env_2 -/
def test_precondProg_env_3 : sem_env v :=
  write (mlit "the_num_array") rarray_init_the_num_array_ref test_precondProg_env_2
/- HOL4: test_precondProg_env_4 = write «the_int_array» rarray_init_the_int_array_ref test_precondProg_env_3 -/
def test_precondProg_env_4 : sem_env v :=
  write (mlit "the_int_array") rarray_init_the_int_array_ref test_precondProg_env_3
/- HOL4: hd_v =
  Closure (merge_env test_precondProg_env_4 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def hd_v : v :=
  Closure (merge_env test_precondProg_env_4 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: test_precondProg_env_5 = write «hd» hd_v test_precondProg_env_4 -/
def test_precondProg_env_5 : sem_env v :=
  write (mlit "hd") hd_v test_precondProg_env_4
/- HOL4: tl_v =
  Closure (merge_env test_precondProg_env_5 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def tl_v : v :=
  Closure (merge_env test_precondProg_env_5 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: test_precondProg_env_6 = write «tl» tl_v test_precondProg_env_5 -/
def test_precondProg_env_6 : sem_env v :=
  write (mlit "tl") tl_v test_precondProg_env_5
/- HOL4: el_v =
  Recclosure (merge_env test_precondProg_env_6 init_env)
    [(«el»,«v2»,
      Fun «v1»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (App Opapp [Var (Short «hd»); Var (Short «v1»)])
           (App Opapp
              [App Opapp [Var (Short «el»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
               App Opapp [Var (Short «tl»); Var (Short «v1»)]])))] «el» -/
def el_v : v :=
  Recclosure (merge_env test_precondProg_env_6 init_env) [((mlit "el"),(mlit "v2"), ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "el")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App Opapp [ast.Var (Short (mlit "tl")), ast.Var (Short (mlit "v1"))]])))] (mlit "el")
/- HOL4: test_precondProg_env_7 = write «el» el_v test_precondProg_env_6 -/
def test_precondProg_env_7 : sem_env v :=
  write (mlit "el") el_v test_precondProg_env_6
/- HOL4: f1_v =
  Closure (merge_env test_precondProg_env_7 init_env) «v1»
    (Fun «v2»
       (Fun «v3» (App (Arith Add IntT) [App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)]; Var (Short «v3»)]))) -/
def f1_v : v :=
  Closure (merge_env test_precondProg_env_7 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))])))
/- HOL4: test_precondProg_env_8 = write «f1» f1_v test_precondProg_env_7 -/
def test_precondProg_env_8 : sem_env v :=
  write (mlit "f1") f1_v test_precondProg_env_7
/- HOL4: f2_v =
  Closure (merge_env test_precondProg_env_8 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (App (Arith Add IntT)
             [App (Arith Add IntT) [App Opapp [Var (Short «hd»); Var (Short «v1»)]; Var (Short «v2»)]; Var (Short «v3»)]))) -/
def f2_v : v :=
  Closure (merge_env test_precondProg_env_8 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))])))
/- HOL4: test_precondProg_env_9 = write «f2» f2_v test_precondProg_env_8 -/
def test_precondProg_env_9 : sem_env v :=
  write (mlit "f2") f2_v test_precondProg_env_8
/- HOL4: f3_v = Closure (merge_env test_precondProg_env_9 init_env) «v1» (App Opapp [Var (Short «hd»); Var (Short «v1»)]) -/
def f3_v : v :=
  Closure (merge_env test_precondProg_env_9 init_env) (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))])
/- HOL4: test_precondProg_env_10 = write «f3» f3_v test_precondProg_env_9 -/
def test_precondProg_env_10 : sem_env v :=
  write (mlit "f3") f3_v test_precondProg_env_9
/- HOL4: f4_v =
  Closure (merge_env test_precondProg_env_10 init_env) «v2» (Let (SOME «v1») (Var (Short «v2»)) (Var (Short «v1»))) -/
def f4_v : v :=
  Closure (merge_env test_precondProg_env_10 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.Var (Short (mlit "v2"))) (ast.Var (Short (mlit "v1"))))
/- HOL4: test_precondProg_env_11 = write «f4» f4_v test_precondProg_env_10 -/
def test_precondProg_env_11 : sem_env v :=
  write (mlit "f4") f4_v test_precondProg_env_10
/- HOL4: f5_v =
  Closure (merge_env test_precondProg_env_11 init_env) «v2»
    (Fun «v3»
       (Let (SOME «v1») (App Opderef [Var (Short «the_num»)])
          (App Opapp
             [App Opapp [Var (Short «el»); App (Arith Add IntT) [Var (Short «v3»); Var (Short «v1»)]]; Var (Short «v2»)]))) -/
def f5_v : v :=
  Closure (merge_env test_precondProg_env_11 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "el")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))])))
/- HOL4: test_precondProg_env_12 = write «f5» f5_v test_precondProg_env_11 -/
def test_precondProg_env_12 : sem_env v :=
  write (mlit "f5") f5_v test_precondProg_env_11
/- HOL4: f6_v =
  Closure (merge_env test_precondProg_env_12 init_env) «v1»
    (Fun «v2» (App Opapp [App Opapp [Var (Short «f5»); Var (Short «v1»)]; Var (Short «v2»)])) -/
def f6_v : v :=
  Closure (merge_env test_precondProg_env_12 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f5")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))
/- HOL4: test_precondProg_env_13 = write «f6» f6_v test_precondProg_env_12 -/
def test_precondProg_env_13 : sem_env v :=
  write (mlit "f6") f6_v test_precondProg_env_12
/- HOL4: f7_v =
  Closure (merge_env test_precondProg_env_13 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp [App Opapp [App Opapp [Var (Short «f1»); Var (Short «v1»)]; Var (Short «v2»)]; Var (Short «v3»)]))) -/
def f7_v : v :=
  Closure (merge_env test_precondProg_env_13 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f1")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))])))
/- HOL4: test_precondProg_env_14 = write «f7» f7_v test_precondProg_env_13 -/
def test_precondProg_env_14 : sem_env v :=
  write (mlit "f7") f7_v test_precondProg_env_13
/- HOL4: f8_v =
  Recclosure (merge_env test_precondProg_env_14 init_env)
    [(«f8»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Var (Short «v5»));
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
             Let (SOME «v1») (App Opapp [App Opapp [Var (Short «f8»); Var (Short «v2»)]; Var (Short «v5»)])
               (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v1»)]))]))] «f8» -/
def f8_v : v :=
  Recclosure (merge_env test_precondProg_env_14 init_env) [((mlit "f8"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f8")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1"))]))]))] (mlit "f8")
/- HOL4: test_precondProg_env_15 = write «f8» f8_v test_precondProg_env_14 -/
def test_precondProg_env_15 : sem_env v :=
  write (mlit "f8") f8_v test_precondProg_env_14
/- HOL4: f9_v =
  Recclosure (merge_env test_precondProg_env_15 init_env)
    [(«f9»,«v4»,
      Fun «v5»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) (MAP Pvar []),App Opapp [Var (Short «hd»); Var (Short «v5»)]);
            (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
             Let (SOME «v1») (App Opapp [App Opapp [Var (Short «f9»); Var (Short «v2»)]; Var (Short «v5»)])
               (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v1»)]))]))] «f9» -/
def f9_v : v :=
  Recclosure (merge_env test_precondProg_env_15 init_env) [((mlit "f9"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v5"))]), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f9")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1"))]))]))] (mlit "f9")
/- HOL4: test_precondProg_env_16 = write «f9» f9_v test_precondProg_env_15 -/
def test_precondProg_env_16 : sem_env v :=
  write (mlit "f9") f9_v test_precondProg_env_15
/- HOL4: f10_v =
  Closure (merge_env test_precondProg_env_16 init_env) «v3»
    (Handle
       (Let (SOME «v1»)
          (Raise
             (Con (SOME (Short «Fail»))
                [Con (SOME (Short «::»))
                   [Lit (Char #"f");
                    Con (SOME (Short «::»))
                      [Lit (Char #"a");
                       Con (SOME (Short «::»))
                         [Lit (Char #"i"); Con (SOME (Short «::»)) [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]))
          (Var (Short «v1»))) [(Pcon (SOME (Short «Fail»)) [Pvar «v2»],Var (Short «v2»))]) -/
def f10_v : v :=
  Closure (merge_env test_precondProg_env_16 init_env) (mlit "v3") (ast.Handle (ast.Let (some (mlit "v1")) (ast.Raise (ast.Con (some (Short (mlit "Fail"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 102)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 97)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 105)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 108)), ast.Con (some (Short (mlit "[]"))) []]]]]])) (ast.Var (Short (mlit "v1")))) [(ast.Pcon (some (Short (mlit "Fail"))) [ast.Pvar (mlit "v2")],ast.Var (Short (mlit "v2")))])
/- HOL4: test_precondProg_env_17 = write «f10» f10_v test_precondProg_env_16 -/
def test_precondProg_env_17 : sem_env v :=
  write (mlit "f10") f10_v test_precondProg_env_16
/- HOL4: f11_v =
  Recclosure (merge_env test_precondProg_env_17 init_env)
    [(«f11»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
          Let (SOME «v1») (App Opapp [Var (Short «f11»); Var (Short «v2»)])
            (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v1»)]))])] «f11» -/
def f11_v : v :=
  Recclosure (merge_env test_precondProg_env_17 init_env) [((mlit "f11"),(mlit "v4"), ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "f11")), ast.Var (Short (mlit "v2"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1"))]))])] (mlit "f11")
/- HOL4: test_precondProg_env_18 = write «f11» f11_v test_precondProg_env_17 -/
def test_precondProg_env_18 : sem_env v :=
  write (mlit "f11") f11_v test_precondProg_env_17
/- HOL4: f12_v =
  Closure (merge_env test_precondProg_env_18 init_env) «v1» (Handle (Lit (IntLit 1)) [(Pvar «v»,Lit (IntLit 0))]) -/
def f12_v : v :=
  Closure (merge_env test_precondProg_env_18 init_env) (mlit "v1") (ast.Handle (ast.Lit (ast.IntLit 1)) [(ast.Pvar (mlit "v"),ast.Lit (ast.IntLit 0))])
/- HOL4: test_precondProg_env_19 = write «f12» f12_v test_precondProg_env_18 -/
def test_precondProg_env_19 : sem_env v :=
  write (mlit "f12") f12_v test_precondProg_env_18
/- HOL4: test_precondProg_env_20 =
  write_cons «T2» (1,TypeStamp «T2» 3 1) (write_cons «T1» (1,TypeStamp «T1» 3 0) test_precondProg_env_19) -/
def test_precondProg_env_20 : sem_env v :=
  write_cons (mlit "T2") (1,TypeStamp (mlit "T2") 3 1) (write_cons (mlit "T1") (1,TypeStamp (mlit "T1") 3 0) test_precondProg_env_19)
/- HOL4: tree_sum_v =
  Recclosure (merge_env test_precondProg_env_20 init_env)
    [(«tree_sum»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «T1»)) (MAP Pvar [«v1»]),App Opapp [Var (Short «hd»); Var (Short «v1»)]);
         (Pcon (SOME (Short «T2»)) (MAP Pvar [«v2»]),App Opapp [Var (Short «tree_suml»); Var (Short «v2»)])]);
     («tree_suml»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
          Let (SOME «v2») (App Opapp [Var (Short «tree_sum»); Var (Short «v4»)])
            (Let (SOME «v1») (App Opapp [Var (Short «tree_suml»); Var (Short «v3»)])
               (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))])] «tree_sum» -/
def tree_sum_v : v :=
  Recclosure (merge_env test_precondProg_env_20 init_env) [((mlit "tree_sum"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "T1"))) (MAP ast.Pvar [(mlit "v1")]),ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "T2"))) (MAP ast.Pvar [(mlit "v2")]),ast.App Opapp [ast.Var (Short (mlit "tree_suml")), ast.Var (Short (mlit "v2"))])]), ((mlit "tree_suml"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "tree_sum")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "tree_suml")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])] (mlit "tree_sum")
/- HOL4: tree_suml_v =
  Recclosure (merge_env test_precondProg_env_20 init_env)
    [(«tree_sum»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «T1»)) (MAP Pvar [«v1»]),App Opapp [Var (Short «hd»); Var (Short «v1»)]);
         (Pcon (SOME (Short «T2»)) (MAP Pvar [«v2»]),App Opapp [Var (Short «tree_suml»); Var (Short «v2»)])]);
     («tree_suml»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
          Let (SOME «v2») (App Opapp [Var (Short «tree_sum»); Var (Short «v4»)])
            (Let (SOME «v1») (App Opapp [Var (Short «tree_suml»); Var (Short «v3»)])
               (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))])] «tree_suml» -/
def tree_suml_v : v :=
  Recclosure (merge_env test_precondProg_env_20 init_env) [((mlit "tree_sum"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "T1"))) (MAP ast.Pvar [(mlit "v1")]),ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "T2"))) (MAP ast.Pvar [(mlit "v2")]),ast.App Opapp [ast.Var (Short (mlit "tree_suml")), ast.Var (Short (mlit "v2"))])]), ((mlit "tree_suml"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "tree_sum")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "tree_suml")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])] (mlit "tree_suml")
/- HOL4: test_precondProg_env_21 = write «tree_sum» tree_sum_v (write «tree_suml» tree_suml_v test_precondProg_env_20) -/
def test_precondProg_env_21 : sem_env v :=
  write (mlit "tree_sum") tree_sum_v (write (mlit "tree_suml") tree_suml_v test_precondProg_env_20)
/- HOL4: tree_sum2_v =
  Recclosure (merge_env test_precondProg_env_21 init_env)
    [(«tree_sum2»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «T1»)) (MAP Pvar [«v1»]),Lit (IntLit 1));
         (Pcon (SOME (Short «T2»)) (MAP Pvar [«v2»]),App Opapp [Var (Short «tree_suml2»); Var (Short «v2»)])]);
     («tree_suml2»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
          Let (SOME «v2») (App Opapp [Var (Short «tree_sum2»); Var (Short «v4»)])
            (Let (SOME «v1») (App Opapp [Var (Short «tree_suml2»); Var (Short «v3»)])
               (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))])] «tree_sum2» -/
def tree_sum2_v : v :=
  Recclosure (merge_env test_precondProg_env_21 init_env) [((mlit "tree_sum2"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "T1"))) (MAP ast.Pvar [(mlit "v1")]),ast.Lit (ast.IntLit 1)), (ast.Pcon (some (Short (mlit "T2"))) (MAP ast.Pvar [(mlit "v2")]),ast.App Opapp [ast.Var (Short (mlit "tree_suml2")), ast.Var (Short (mlit "v2"))])]), ((mlit "tree_suml2"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "tree_sum2")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "tree_suml2")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])] (mlit "tree_sum2")
/- HOL4: tree_suml2_v =
  Recclosure (merge_env test_precondProg_env_21 init_env)
    [(«tree_sum2»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «T1»)) (MAP Pvar [«v1»]),Lit (IntLit 1));
         (Pcon (SOME (Short «T2»)) (MAP Pvar [«v2»]),App Opapp [Var (Short «tree_suml2»); Var (Short «v2»)])]);
     («tree_suml2»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
          Let (SOME «v2») (App Opapp [Var (Short «tree_sum2»); Var (Short «v4»)])
            (Let (SOME «v1») (App Opapp [Var (Short «tree_suml2»); Var (Short «v3»)])
               (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))])] «tree_suml2» -/
def tree_suml2_v : v :=
  Recclosure (merge_env test_precondProg_env_21 init_env) [((mlit "tree_sum2"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "T1"))) (MAP ast.Pvar [(mlit "v1")]),ast.Lit (ast.IntLit 1)), (ast.Pcon (some (Short (mlit "T2"))) (MAP ast.Pvar [(mlit "v2")]),ast.App Opapp [ast.Var (Short (mlit "tree_suml2")), ast.Var (Short (mlit "v2"))])]), ((mlit "tree_suml2"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "tree_sum2")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "tree_suml2")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])] (mlit "tree_suml2")
/- HOL4: test_precondProg_env_22 = write «tree_sum2» tree_sum2_v (write «tree_suml2» tree_suml2_v test_precondProg_env_21) -/
def test_precondProg_env_22 : sem_env v :=
  write (mlit "tree_sum2") tree_sum2_v (write (mlit "tree_suml2") tree_suml2_v test_precondProg_env_21)
/- HOL4: tree_sum_1_v =
  Recclosure (merge_env test_precondProg_env_22 init_env)
    [(«tree_sum_1»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «T1»)) (MAP Pvar [«v1»]),App Opapp [Var (Short «hd»); Var (Short «v1»)]);
         (Pcon (SOME (Short «T2»)) (MAP Pvar [«v2»]),App Opapp [Var (Short «tree_suml_1»); Var (Short «v2»)])]);
     («tree_suml_1»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
          Let (SOME «v2») (App Opapp [Var (Short «tree_sum_1»); Var (Short «v4»)])
            (Let (SOME «v1») (App Opapp [Var (Short «tree_suml_1»); Var (Short «v3»)])
               (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))])] «tree_sum_1» -/
def tree_sum_1_v : v :=
  Recclosure (merge_env test_precondProg_env_22 init_env) [((mlit "tree_sum_1"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "T1"))) (MAP ast.Pvar [(mlit "v1")]),ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "T2"))) (MAP ast.Pvar [(mlit "v2")]),ast.App Opapp [ast.Var (Short (mlit "tree_suml_1")), ast.Var (Short (mlit "v2"))])]), ((mlit "tree_suml_1"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "tree_sum_1")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "tree_suml_1")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])] (mlit "tree_sum_1")
/- HOL4: tree_suml_1_v =
  Recclosure (merge_env test_precondProg_env_22 init_env)
    [(«tree_sum_1»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «T1»)) (MAP Pvar [«v1»]),App Opapp [Var (Short «hd»); Var (Short «v1»)]);
         (Pcon (SOME (Short «T2»)) (MAP Pvar [«v2»]),App Opapp [Var (Short «tree_suml_1»); Var (Short «v2»)])]);
     («tree_suml_1»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) (MAP Pvar [«v4»; «v3»]),
          Let (SOME «v2») (App Opapp [Var (Short «tree_sum_1»); Var (Short «v4»)])
            (Let (SOME «v1») (App Opapp [Var (Short «tree_suml_1»); Var (Short «v3»)])
               (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))])] «tree_suml_1» -/
def tree_suml_1_v : v :=
  Recclosure (merge_env test_precondProg_env_22 init_env) [((mlit "tree_sum_1"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "T1"))) (MAP ast.Pvar [(mlit "v1")]),ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))]), (ast.Pcon (some (Short (mlit "T2"))) (MAP ast.Pvar [(mlit "v2")]),ast.App Opapp [ast.Var (Short (mlit "tree_suml_1")), ast.Var (Short (mlit "v2"))])]), ((mlit "tree_suml_1"),(mlit "v5"), ast.Mat (ast.Var (Short (mlit "v5"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v4"), (mlit "v3")]), ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "tree_sum_1")), ast.Var (Short (mlit "v4"))]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.Var (Short (mlit "tree_suml_1")), ast.Var (Short (mlit "v3"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])))])] (mlit "tree_suml_1")
/- HOL4: test_precondProg_env_23 = write «tree_sum_1» tree_sum_1_v (write «tree_suml_1» tree_suml_1_v test_precondProg_env_22) -/
def test_precondProg_env_23 : sem_env v :=
  write (mlit "tree_sum_1") tree_sum_1_v (write (mlit "tree_suml_1") tree_suml_1_v test_precondProg_env_22)
/- HOL4: ∀ffi po.
    test_precondProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_precondProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    test_precondProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_precondProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    test_precondProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := ref_init_the_num_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_precondProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_num_po x.2}
/- HOL4: ∀ffi po.
    test_precondProg_st_2 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_the_num_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := ref_init_the_num_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_precondProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_num_po x.2}
/- HOL4: ∀ffi po.
    test_precondProg_st_3 (ffi,po) =
    <|clock := 0;
      refs := [Refv ref_init_the_num_v; Varray rarray_init_the_num_array_v; Refv rarray_init_the_num_array_loc];
      ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := ref_init_the_num_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_precondProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_v, Varray rarray_init_the_num_array_v, Refv rarray_init_the_num_array_loc], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_num_po x.2}
/- HOL4: ∀ffi po.
    test_precondProg_st_4 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_the_num_v; Varray rarray_init_the_num_array_v; Refv rarray_init_the_num_array_loc;
         Varray rarray_init_the_int_array_v; Refv rarray_init_the_int_array_loc]; ffi := ffi; next_type_stamp := 3;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := ref_init_the_num_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def test_precondProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_v, Varray rarray_init_the_num_array_v, Refv rarray_init_the_num_array_loc, Varray rarray_init_the_int_array_v, Refv rarray_init_the_int_array_loc], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_num_po x.2}
/- HOL4: ∀ffi po.
    test_precondProg_st_5 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_the_num_v; Varray rarray_init_the_num_array_v; Refv rarray_init_the_num_array_loc;
         Varray rarray_init_the_int_array_v; Refv rarray_init_the_int_array_loc]; ffi := ffi; next_type_stamp := 4;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := ref_init_the_num_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def test_precondProg_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_the_num_v, Varray rarray_init_the_num_array_v, Refv rarray_init_the_num_array_loc, Varray rarray_init_the_int_array_v, Refv rarray_init_the_int_array_loc], next_type_stamp := 4, next_exn_stamp := 5, ptr_eq_oracle := ref_init_the_num_po x.2}

private structure TemporaryCode where
  temp_tl_code : ast.exp
  temp_ref_init_the_num_code : ast.exp
  temp_hd_code : ast.exp
  temp_f7_code : ast.exp
  temp_f6_code : ast.exp
  temp_f5_code : ast.exp
  temp_f4_code : ast.exp
  temp_f3_code : ast.exp
  temp_f2_code : ast.exp
  temp_f1_code : ast.exp
  temp_f12_code : ast.exp
  temp_f10_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: test_precondProg$@temp____tl_code____ : exp -/
def temp_tl_code : ast.exp := temporaryCode.temp_tl_code
/- HOL4: test_precondProg$@temp____ref_init_the_num_code____ : exp -/
def temp_ref_init_the_num_code : ast.exp := temporaryCode.temp_ref_init_the_num_code
/- HOL4: test_precondProg$@temp____hd_code____ : exp -/
def temp_hd_code : ast.exp := temporaryCode.temp_hd_code
/- HOL4: test_precondProg$@temp____f7_code____ : exp -/
def temp_f7_code : ast.exp := temporaryCode.temp_f7_code
/- HOL4: test_precondProg$@temp____f6_code____ : exp -/
def temp_f6_code : ast.exp := temporaryCode.temp_f6_code
/- HOL4: test_precondProg$@temp____f5_code____ : exp -/
def temp_f5_code : ast.exp := temporaryCode.temp_f5_code
/- HOL4: test_precondProg$@temp____f4_code____ : exp -/
def temp_f4_code : ast.exp := temporaryCode.temp_f4_code
/- HOL4: test_precondProg$@temp____f3_code____ : exp -/
def temp_f3_code : ast.exp := temporaryCode.temp_f3_code
/- HOL4: test_precondProg$@temp____f2_code____ : exp -/
def temp_f2_code : ast.exp := temporaryCode.temp_f2_code
/- HOL4: test_precondProg$@temp____f1_code____ : exp -/
def temp_f1_code : ast.exp := temporaryCode.temp_f1_code
/- HOL4: test_precondProg$@temp____f12_code____ : exp -/
def temp_f12_code : ast.exp := temporaryCode.temp_f12_code
/- HOL4: test_precondProg$@temp____f10_code____ : exp -/
def temp_f10_code : ast.exp := temporaryCode.temp_f10_code
/- HOL4: (∀a0 f f0. tree_CASE (T1 a0) f f0 = f a0) ∧ ∀a0 f f0. tree_CASE (T2 a0) f f0 = f0 a0 -/
def tree_CASE {ρ : Type} (z : tree) (h0 : (List Nat) → ρ) (h1 : (List tree) → ρ) : ρ :=
  match z with
  | .T1 x0 => h0 x0
  | .T2 x0 => h1 x0
mutual
/- HOL4: (∀a0. tree_size (T1 a0) = 1 + list_size (λx. x) a0) ∧ ∀a0. tree_size (T2 a0) = 1 + list_size tree_size a0 -/
/- HOL4: (∀a0. tree_size (T1 a0) = 1 + list_size (λx. x) a0) ∧ ∀a0. tree_size (T2 a0) = 1 + list_size tree_size a0 -/
def tree_size : tree → Nat
  | .T1 x0 => 1 + list_size (fun x => x) x0
  | .T2 x0 => 1 + tree_sizeList x0
private def tree_sizeList : List tree → Nat
  | [] => 0
  | x::xs => 1 + tree_size x + tree_sizeList xs
end
/- HOL4: test_precondProg$tree_CONS -/
def tree_CONS : ((List Nat)) ⊕ ((List tree)) → tree := Classical.choice ⟨fun _ => .T2 []⟩
/- HOL4: ∀f n l l0. state_refs n l l0 with the_num updated_by f = state_refs (f n) l l0 -/
def state_refs.the_num_fupd (g : (Nat) → Nat) (s : state_refs) : state_refs := {s with the_num := g s.the_num}
/- HOL4: ∀f n l l0. state_refs n l l0 with the_num_array updated_by f = state_refs n (f l) l0 -/
def state_refs.the_num_array_fupd (g : (List Nat) → List Nat) (s : state_refs) : state_refs := {s with the_num_array := g s.the_num_array}
/- HOL4: ∀f n l l0. state_refs n l l0 with the_int_array updated_by f = state_refs n l (f l0) -/
def state_refs.the_int_array_fupd (g : (List Int) → List Int) (s : state_refs) : state_refs := {s with the_int_array := g s.the_int_array}
/- HOL4: ∀a0 a1 a2 f. state_refs_CASE (state_refs a0 a1 a2) f = f a0 a1 a2 -/
def state_refs_CASE {ρ : Type} (z : state_refs) (h0 : (Nat) → (List Nat) → (List Int) → ρ) : ρ :=
  match z with
  | .mk x0 x1 x2 => h0 x0 x1 x2
/- HOL4: ∀a0 a1 a2. state_refs_size (state_refs a0 a1 a2) = 1 + (a0 + (list_size (λx. x) a1 + list_size (λv. 0) a2)) -/
/- HOL4: ∀a0 a1 a2. state_refs_size (state_refs a0 a1 a2) = 1 + (a0 + (list_size (λx. x) a1 + list_size (λv. 0) a2)) -/
def state_refs_size : state_refs → Nat
  | .mk x0 x1 x2 => 1 + (x0 + (list_size (fun x => x) x1 + list_size (fun _ => 0) x2))
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
private structure state_refsBij where
  abs : ((Nat) × (List Nat) × (List Int)) → state_refs
  rep : state_refs → ((Nat) × (List Nat) × (List Int))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_refsFrom : ((Nat) × (List Nat) × (List Int)) → state_refs
  | (x0,x1,x2) => .mk x0 x1 x2
private def state_refsTo : state_refs → ((Nat) × (List Nat) × (List Int))
  | .mk x0 x1 x2 => (x0,x1,x2)
private def state_refsChoice : state_refsBij  :=
  Classical.choice ⟨⟨state_refsFrom, state_refsTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def state_refs_ABS := (state_refsChoice ).abs
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def state_refs_REP := (state_refsChoice ).rep
/- HOL4: state_refs_CONS = state_refs_ABS -/
/- HOL4: state_refs_CONS = state_refs_ABS -/
def state_refs_CONS := (state_refsChoice ).abs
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

/- HOL4: Overload failwith = ``raise_Fail`` -/
abbrev failwith : string → M state_refs β state_exn := raise_Fail

end test_precondProg
