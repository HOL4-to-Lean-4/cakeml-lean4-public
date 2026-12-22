import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace test_run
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
  state_refs = <| the_num : num |>
End -/
structure state_refs where
  the_num : Nat
  deriving Nonempty
/- HOL4: ∀n. STATE_REFS_v (state_refs n) = Conv (SOME (TypeStamp «Recordtypestate_refs» 4 0)) [NUM_v n] -/
def STATE_REFS_v (s : state_refs) := Conv (some (TypeStamp (mlit "Recordtypestate_refs") 4 0)) [NUM_v s.the_num]
/- HOL4: ∀x_1_x1_1_ v.
    STATE_REFS_TYPE (state_refs x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Recordtypestate_refs» 4 0)) [v1_1] ∧ NUM x_1_x1_1_ v1_1 -/
def STATE_REFS_TYPE (s : state_refs) (w : v) := ∃ u0, w = Conv (some (TypeStamp (mlit "Recordtypestate_refs") 4 0)) [u0] ∧ NUM s.the_num u0
/- HOL4: Datatype:
  state_exn = Fail string
End -/
inductive state_exn where
  | Fail : string → state_exn
  deriving Nonempty
export state_exn (Fail)
/- HOL4: ∀e1. failwith e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail (x0 : string) : M state_refs β state_exn := fun s => (M_failure (Fail x0),s)
/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate. case x state of (M_success y,state) => (M_success y,state) | (M_failure (Fail e1),state) => f e1 state) -/
def handle_Fail (x : M state_refs β state_exn) (f : string → M state_refs β state_exn) : M state_refs β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail x0),t) => f x0 t
  | r => r
/- HOL4: ∀s. STATE_EXN_v (Fail s) = Conv (SOME (ExnStamp 4)) [LIST_v CHAR_v s] -/
def STATE_EXN_v : state_exn → v
  | .Fail x0 => Conv (some (ExnStamp 4)) [LIST_v CHAR_v x0]
/- HOL4: ∀x_1_x1_1_ v.
    STATE_EXN_TYPE (Fail x_1_x1_1_) v ⇔ ∃v1_1. v = Conv (SOME (ExnStamp 4)) [v1_1] ∧ LIST_TYPE CHAR x_1_x1_1_ v1_1 -/
def STATE_EXN_TYPE : state_exn → v → Prop
  | .Fail x0,w => ∃ u0, w = Conv (some (ExnStamp 4)) [u0] ∧ LIST_TYPE CHAR x0 u0
/- HOL4: (∀t_'a_v t_'b_v a. EXC_v t_'a_v t_'b_v (M_success a) = Conv (SOME (TypeStamp «M_success» 5 0)) [t_'a_v a]) ∧
  ∀t_'a_v t_'b_v b. EXC_v t_'a_v t_'b_v (M_failure b) = Conv (SOME (TypeStamp «M_failure» 5 1)) [t_'b_v b] -/
def EXC_v (a : α → v) (b : β → v) : exc α β → v
  | .M_success x => Conv (some (TypeStamp (mlit "M_success") 5 0)) [a x]
  | .M_failure x => Conv (some (TypeStamp (mlit "M_failure") 5 1)) [b x]
/- HOL4: (∀a b x_1_x1_1_ v.
     EXC_TYPE a b (M_success x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «M_success» 5 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a b x_2_x2_1_ v.
    EXC_TYPE a b (M_failure x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «M_failure» 5 1)) [v1_1] ∧ b x_2_x2_1_ v1_1 -/
def EXC_TYPE (a : α → v → Prop) (b : β → v → Prop) := ml_monad_translator.EXC_TYPE_aux 5 a b
/- HOL4: get_the_num = (λstate. (M_success state.the_num,state)) -/
def get_the_num : M state_refs (Nat) γ := fun s => (M_success s.the_num,s)
/- HOL4: ∀x. set_the_num x = (λstate. (M_success (),state with the_num := x)) -/
def set_the_num (x : Nat) : M state_refs Unit γ := fun s => (M_success (),{s with the_num := x})
/- HOL4: ref_init_the_num = 0 -/
def ref_init_the_num : Nat := 0
/- HOL4: ∀init_the_num. STATE_REFS init_the_num = (λstate. REF_REL NUM init_the_num state.the_num) -/
def STATE_REFS (init_the_num : v) (s : state_refs) : hprop := REF_REL NUM init_the_num s.the_num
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
/- HOL4: ∀x. f11 x =
      PMATCH x
        [PMATCH_ROW (λ_. []) (λ_. T) (λ_. st_ex_return 0);
         PMATCH_ROW (λ(x,xs). x::xs) (λ(x',xs). T) (λ(x',xs). st_ex_bind (f11 xs) (λl. st_ex_return (1 + l)))] -/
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
/- HOL4: ∀l1 n1 l2 n2. f13 l1 n1 l2 n2 = st_ex_bind (f5 l1 n1) (λx1. f5 l2 n2) -/
def f13 [Nonempty α] [Nonempty β] (x : List α) (i : Nat) (y : List β) (j : Nat) : M state_refs β γ := st_ex_bind (f5 x i) fun _ => f5 y j
/- HOL4: ∀st1 v2 v4 v3 v5.
    f13_side st1 v2 v4 v3 v5 ⇔
    f5_side st1 v2 v4 ∧ ∀z. FST (f5 v2 v4 st1) = M_success z ⇒ f5_side (SND (f5 v2 v4 st1)) v3 v5 -/
def f13_side (s : state_refs) (x : List α) (i : Nat) (y : List β) (j : Nat) := f5_side s x i ∧ f5_side s y j
/- HOL4: ∀a0 a1.
    f11_side a0 a1 ⇔
    [] ≠ a1 ⇒
    (∀x3_p_1_ x2_p_2_. x3_p_1_::x2_p_2_ = a1 ⇒ f11_side a0 x2_p_2_) ∧ ((∀x5_p_1_ x4_p_2_. x5_p_1_::x4_p_2_ ≠ a1) ⇒ F) -/
def f11_side (s : state_refs) : List β → Prop
  | [] => True
  | _ :: xs => f11_side s xs
/- HOL4: ∀x y z st. r1 x y z st = run (f1 x y z) st -/
def r1 (x y z : Nat) (s : α) : exc Nat β := run (f1 x y z) s
/- HOL4: ∀x y z st. r2 x y z st = run (f2 x y z) st -/
def r2 (x : List Nat) (y z : Nat) (s : α) : exc Nat β := run (f2 x y z) s
/- HOL4: ∀x st. r3 x st = run (f3 x) st -/
def r3 [Nonempty α] (x : List α) (s : β) : exc α γ := run (f3 x) s
/- HOL4: ∀x st. r4 x st = run (f4 x) st -/
def r4 (x : α) (s : β) : exc α γ := run (f4 x) s
/- HOL4: ∀l n1 st. r5 l n1 st = run (f5 l n1) st -/
def r5 [Nonempty α] (x : List α) (i : Nat) (s : state_refs) : exc α β := run (f5 x i) s
/- HOL4: ∀l n1 st. r6 l n1 st = run (f6 l n1) st -/
def r6 [Nonempty α] (x : List α) (i : Nat) (s : state_refs) : exc α β := run (f6 x i) s
/- HOL4: ∀x y z st. r7 x y z st = run (f7 x y z) st -/
def r7 (x y z : Nat) (s : α) : exc Nat β := run (f7 x y z) s
/- HOL4: ∀xs n st. r8 xs n st = run (f8 xs n) st -/
def r8 (x : List α) (i : Nat) (s : β) : exc Nat γ := run (f8 x i) s
/- HOL4: ∀xs n st. r9 xs n st = run (f9 xs n) st -/
def r9 (x : List α) (i : List Nat) (s : β) : exc Nat γ := run (f9 x i) s
/- HOL4: ∀x st. r10 x st = run (f10 x) st -/
def r10 (x : α) (s : state_refs) := run (f10 x) s
/- HOL4: ∀x st. r11 x st = run (f11 x) st -/
def r11 (x : List α) (s : β) : exc Nat γ := run (f11 x) s
/- HOL4: ∀x st. r12 x st = run (f12 x) st -/
def r12 (x : α) (s : β) : exc Nat γ := run (f12 x) s
/- HOL4: ∀w x y z st. r13 w x y z st = run (f13 w x y z) st -/
def r13 [Nonempty α] [Nonempty β] (x : List α) (i : Nat) (y : List β) (j : Nat) (s : state_refs) : exc β γ := run (f13 x i y j) s
/- HOL4: ∀l n1. r14 l n1 = run (f5 l n1) <|the_num := 0|> -/
def r14 [Nonempty α] (x : List α) (i : Nat) : exc α β := run (f5 x i) ⟨0⟩
/- HOL4: ∀v4_x_ v3_y_ v2_z_ v1_st_. r2_side v4_x_ v3_y_ v2_z_ v1_st_ ⇔ f2_side v1_st_ v4_x_ v3_y_ v2_z_ -/
def r2_side (x : List Nat) (y z : Nat) (s : state_refs) := f2_side s x y z
/- HOL4: ∀v2_x_ v1_st_. r3_side v2_x_ v1_st_ ⇔ f3_side v1_st_ v2_x_ -/
def r3_side (x : List α) (s : state_refs) := f3_side s x
/- HOL4: ∀v3_l_ v2_n1_ v1_st_. r5_side v3_l_ v2_n1_ v1_st_ ⇔ f5_side v1_st_ v3_l_ v2_n1_ -/
def r5_side (x : List α) (i : Nat) (s : state_refs) := f5_side s x i
/- HOL4: ∀v3_l_ v2_n1_ v1_st_. r6_side v3_l_ v2_n1_ v1_st_ ⇔ f6_side v1_st_ v3_l_ v2_n1_ -/
def r6_side (x : List α) (i : Nat) (s : state_refs) := f6_side s x i
/- HOL4: ∀v3_xs_ v2_n_ v1_st_. r9_side v3_xs_ v2_n_ v1_st_ ⇔ f9_side v1_st_ v3_xs_ v2_n_ -/
def r9_side (x : List α) (i : List Nat) (s : state_refs) := f9_side s x i
/- HOL4: ∀v2_x_ v1_st_. r11_side v2_x_ v1_st_ ⇔ f11_side v1_st_ v2_x_ -/
def r11_side (x : List α) (s : state_refs) := f11_side s x
/- HOL4: ∀v5_w_ v4_x_ v3_y_ v2_z_ v1_st_. r13_side v5_w_ v4_x_ v3_y_ v2_z_ v1_st_ ⇔ f13_side v1_st_ v5_w_ v4_x_ v3_y_ v2_z_ -/
def r13_side (x : List α) (i : Nat) (y : List β) (j : Nat) (s : state_refs) := f13_side s x i y j
/- HOL4: ∀v2_l_ v1_n1_. r14_side v2_l_ v1_n1_ ⇔ f5_side <|the_num := 0|> v2_l_ v1_n1_ -/
def r14_side (x : List α) (i : Nat) := f5_side ⟨0⟩ x i
/- HOL4: test_run_env = write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def test_run_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: test_run_env_0 = write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) test_run_env -/
def test_run_env_0 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) test_run_env
/- HOL4: hd_v =
  Closure (merge_env test_run_env_0 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def hd_v : v :=
  Closure (merge_env test_run_env_0 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: test_run_env_1 = write «hd» hd_v test_run_env_0 -/
def test_run_env_1 : sem_env v :=
  write (mlit "hd") hd_v test_run_env_0
/- HOL4: tl_v =
  Closure (merge_env test_run_env_1 init_env) «v»
    (Mat (Var (Short «v»))
       [(Pcon (SOME (Short «[]»)) [],Raise (Con (SOME (Short «Bind»)) []));
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def tl_v : v :=
  Closure (merge_env test_run_env_1 init_env) (mlit "v") (ast.Mat (ast.Var (Short (mlit "v"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Raise (ast.Con (some (Short (mlit "Bind"))) [])), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: test_run_env_2 = write «tl» tl_v test_run_env_1 -/
def test_run_env_2 : sem_env v :=
  write (mlit "tl") tl_v test_run_env_1
/- HOL4: el_v =
  Recclosure (merge_env test_run_env_2 init_env)
    [(«el»,«v2»,
      Fun «v1»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (App Opapp [Var (Short «hd»); Var (Short «v1»)])
           (App Opapp
              [App Opapp [Var (Short «el»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
               App Opapp [Var (Short «tl»); Var (Short «v1»)]])))] «el» -/
def el_v : v :=
  Recclosure (merge_env test_run_env_2 init_env) [((mlit "el"),(mlit "v2"), ast.Fun (mlit "v1") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 0)]) (ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "el")), ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.App Opapp [ast.Var (Short (mlit "tl")), ast.Var (Short (mlit "v1"))]])))] (mlit "el")
/- HOL4: test_run_env_3 = write «el» el_v test_run_env_2 -/
def test_run_env_3 : sem_env v :=
  write (mlit "el") el_v test_run_env_2
/- HOL4: test_run_env_4 = write_cons «T2» (1,TypeStamp «T2» 3 1) (write_cons «T1» (1,TypeStamp «T1» 3 0) test_run_env_3) -/
def test_run_env_4 : sem_env v :=
  write_cons (mlit "T2") (1,TypeStamp (mlit "T2") 3 1) (write_cons (mlit "T1") (1,TypeStamp (mlit "T1") 3 0) test_run_env_3)
/- HOL4: test_run_env_5 = write_cons «Recordtypestate_refs» (1,TypeStamp «Recordtypestate_refs» 4 0) test_run_env_4 -/
def test_run_env_5 : sem_env v :=
  write_cons (mlit "Recordtypestate_refs") (1,TypeStamp (mlit "Recordtypestate_refs") 4 0) test_run_env_4
/- HOL4: recordtypestate_refsseldefthe_num_v =
  Closure (merge_env test_run_env_5 init_env) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Recordtypestate_refs»)) [Pvar «v1»],Var (Short «v1»))]) -/
def recordtypestate_refsseldefthe_num_v : v :=
  Closure (merge_env test_run_env_5 init_env) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: test_run_env_6 = write «recordtypestate_refsseldefthe_num» recordtypestate_refsseldefthe_num_v test_run_env_5 -/
def test_run_env_6 : sem_env v :=
  write (mlit "recordtypestate_refsseldefthe_num") recordtypestate_refsseldefthe_num_v test_run_env_5
/- HOL4: recordtypestate_refsseldefthe_num_fupd_v =
  Closure (merge_env test_run_env_6 init_env) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Recordtypestate_refs»)) [Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def recordtypestate_refsseldefthe_num_fupd_v : v :=
  Closure (merge_env test_run_env_6 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]))
/- HOL4: test_run_env_7 =
  write «recordtypestate_refsseldefthe_num_fupd» recordtypestate_refsseldefthe_num_fupd_v test_run_env_6 -/
def test_run_env_7 : sem_env v :=
  write (mlit "recordtypestate_refsseldefthe_num_fupd") recordtypestate_refsseldefthe_num_fupd_v test_run_env_6
/- HOL4: test_run_env_8 =
  write_cons «M_failure» (1,TypeStamp «M_failure» 5 1)
    (write_cons «M_success» (1,TypeStamp «M_success» 5 0) test_run_env_7) -/
def test_run_env_8 : sem_env v :=
  write_cons (mlit "M_failure") (1,TypeStamp (mlit "M_failure") 5 1) (write_cons (mlit "M_success") (1,TypeStamp (mlit "M_success") 5 0) test_run_env_7)
/- HOL4: fst_v =
  Closure (merge_env test_run_env_8 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def fst_v : v :=
  Closure (merge_env test_run_env_8 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: test_run_env_9 = write «fst» fst_v test_run_env_8 -/
def test_run_env_9 : sem_env v :=
  write (mlit "fst") fst_v test_run_env_8
/- HOL4: snd_v =
  Closure (merge_env test_run_env_9 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def snd_v : v :=
  Closure (merge_env test_run_env_9 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: test_run_env_10 = write «snd» snd_v test_run_env_9 -/
def test_run_env_10 : sem_env v :=
  write (mlit "snd") snd_v test_run_env_9
/- HOL4: r1_v =
  Closure (merge_env test_run_env_10 init_env) «v4_x_»
    (Fun «v3_y_»
       (Fun «v2_z_»
          (Fun «v1_st_»
             (Let (SOME «the_num»)
                (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
                (Let (SOME «f1»)
                   (Fun «v1»
                      (Fun «v2»
                         (Fun «v3»
                            (App (Arith Add IntT)
                               [App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)]; Var (Short «v3»)]))))
                   (handle_all
                      (Con (SOME (Short «M_success»))
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «f1»); Var (Short «v4_x_»)]; Var (Short «v3_y_»)];
                             Var (Short «v2_z_»)]]) «M_failure»)))))) -/
def r1_v : v :=
  Closure (merge_env test_run_env_10 init_env) (mlit "v4_x_") (ast.Fun (mlit "v3_y_") (ast.Fun (mlit "v2_z_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f1")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f1")), ast.Var (Short (mlit "v4_x_"))], ast.Var (Short (mlit "v3_y_"))], ast.Var (Short (mlit "v2_z_"))]]) (mlit "M_failure")))))))
/- HOL4: test_run_env_11 = write «r1» r1_v test_run_env_10 -/
def test_run_env_11 : sem_env v :=
  write (mlit "r1") r1_v test_run_env_10
/- HOL4: r2_v =
  Closure (merge_env test_run_env_11 init_env) «v4_x_»
    (Fun «v3_y_»
       (Fun «v2_z_»
          (Fun «v1_st_»
             (Let (SOME «the_num»)
                (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
                (Let (SOME «f2»)
                   (Fun «v1»
                      (Fun «v2»
                         (Fun «v3»
                            (App (Arith Add IntT)
                               [App (Arith Add IntT) [App Opapp [Var (Short «hd»); Var (Short «v1»)]; Var (Short «v2»)];
                                Var (Short «v3»)]))))
                   (handle_all
                      (Con (SOME (Short «M_success»))
                         [App Opapp
                            [App Opapp [App Opapp [Var (Short «f2»); Var (Short «v4_x_»)]; Var (Short «v3_y_»)];
                             Var (Short «v2_z_»)]]) «M_failure»)))))) -/
def r2_v : v :=
  Closure (merge_env test_run_env_11 init_env) (mlit "v4_x_") (ast.Fun (mlit "v3_y_") (ast.Fun (mlit "v2_z_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f2")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f2")), ast.Var (Short (mlit "v4_x_"))], ast.Var (Short (mlit "v3_y_"))], ast.Var (Short (mlit "v2_z_"))]]) (mlit "M_failure")))))))
/- HOL4: test_run_env_12 = write «r2» r2_v test_run_env_11 -/
def test_run_env_12 : sem_env v :=
  write (mlit "r2") r2_v test_run_env_11
/- HOL4: r3_v =
  Closure (merge_env test_run_env_12 init_env) «v2_x_»
    (Fun «v1_st_»
       (Let (SOME «the_num»)
          (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
          (Let (SOME «f3») (Fun «v1» (App Opapp [Var (Short «hd»); Var (Short «v1»)]))
             (handle_all (Con (SOME (Short «M_success»)) [App Opapp [Var (Short «f3»); Var (Short «v2_x_»)]])
                «M_failure»)))) -/
def r3_v : v :=
  Closure (merge_env test_run_env_12 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f3")) (ast.Fun (mlit "v1") (ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v1"))])) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "f3")), ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure")))))
/- HOL4: test_run_env_13 = write «r3» r3_v test_run_env_12 -/
def test_run_env_13 : sem_env v :=
  write (mlit "r3") r3_v test_run_env_12
/- HOL4: r4_v =
  Closure (merge_env test_run_env_13 init_env) «v2_x_»
    (Fun «v1_st_»
       (Let (SOME «the_num»)
          (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
          (Let (SOME «f4») (Fun «v2» (Let (SOME «v1») (Var (Short «v2»)) (Var (Short «v1»))))
             (handle_all (Con (SOME (Short «M_success»)) [App Opapp [Var (Short «f4»); Var (Short «v2_x_»)]])
                «M_failure»)))) -/
def r4_v : v :=
  Closure (merge_env test_run_env_13 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f4")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.Var (Short (mlit "v2"))) (ast.Var (Short (mlit "v1"))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "f4")), ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure")))))
/- HOL4: test_run_env_14 = write «r4» r4_v test_run_env_13 -/
def test_run_env_14 : sem_env v :=
  write (mlit "r4") r4_v test_run_env_13
/- HOL4: r5_v =
  Closure (merge_env test_run_env_14 init_env) «v3_l_»
    (Fun «v2_n1_»
       (Fun «v1_st_»
          (Let (SOME «the_num»)
             (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
             (Let (SOME «f5»)
                (Fun «v2»
                   (Fun «v3»
                      (Let (SOME «v1») (App Opderef [Var (Short «the_num»)])
                         (App Opapp
                            [App Opapp [Var (Short «el»); App (Arith Add IntT) [Var (Short «v3»); Var (Short «v1»)]];
                             Var (Short «v2»)]))))
                (handle_all
                   (Con (SOME (Short «M_success»))
                      [App Opapp [App Opapp [Var (Short «f5»); Var (Short «v3_l_»)]; Var (Short «v2_n1_»)]]) «M_failure»))))) -/
def r5_v : v :=
  Closure (merge_env test_run_env_14 init_env) (mlit "v3_l_") (ast.Fun (mlit "v2_n1_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f5")) (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "el")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f5")), ast.Var (Short (mlit "v3_l_"))], ast.Var (Short (mlit "v2_n1_"))]]) (mlit "M_failure"))))))
/- HOL4: test_run_env_15 = write «r5» r5_v test_run_env_14 -/
def test_run_env_15 : sem_env v :=
  write (mlit "r5") r5_v test_run_env_14
/- HOL4: r6_v =
  Closure (merge_env test_run_env_15 init_env) «v3_l_»
    (Fun «v2_n1_»
       (Fun «v1_st_»
          (Let (SOME «the_num»)
             (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
             (Let (SOME «f5»)
                (Fun «v2»
                   (Fun «v3»
                      (Let (SOME «v1») (App Opderef [Var (Short «the_num»)])
                         (App Opapp
                            [App Opapp [Var (Short «el»); App (Arith Add IntT) [Var (Short «v3»); Var (Short «v1»)]];
                             Var (Short «v2»)]))))
                (Let (SOME «f6»)
                   (Fun «v1» (Fun «v2» (App Opapp [App Opapp [Var (Short «f5»); Var (Short «v1»)]; Var (Short «v2»)])))
                   (handle_all
                      (Con (SOME (Short «M_success»))
                         [App Opapp [App Opapp [Var (Short «f6»); Var (Short «v3_l_»)]; Var (Short «v2_n1_»)]])
                      «M_failure»)))))) -/
def r6_v : v :=
  Closure (merge_env test_run_env_15 init_env) (mlit "v3_l_") (ast.Fun (mlit "v2_n1_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f5")) (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "el")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))])))) (ast.Let (some (mlit "f6")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f5")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f6")), ast.Var (Short (mlit "v3_l_"))], ast.Var (Short (mlit "v2_n1_"))]]) (mlit "M_failure")))))))
/- HOL4: test_run_env_16 = write «r6» r6_v test_run_env_15 -/
def test_run_env_16 : sem_env v :=
  write (mlit "r6") r6_v test_run_env_15
/- HOL4: r7_v =
  Closure (merge_env test_run_env_16 init_env) «v4_x_»
    (Fun «v3_y_»
       (Fun «v2_z_»
          (Fun «v1_st_»
             (Let (SOME «the_num»)
                (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
                (Let (SOME «f1»)
                   (Fun «v1»
                      (Fun «v2»
                         (Fun «v3»
                            (App (Arith Add IntT)
                               [App (Arith Add IntT) [Var (Short «v1»); Var (Short «v2»)]; Var (Short «v3»)]))))
                   (Let (SOME «f7»)
                      (Fun «v1»
                         (Fun «v2»
                            (Fun «v3»
                               (App Opapp
                                  [App Opapp [App Opapp [Var (Short «f1»); Var (Short «v1»)]; Var (Short «v2»)];
                                   Var (Short «v3»)]))))
                      (handle_all
                         (Con (SOME (Short «M_success»))
                            [App Opapp
                               [App Opapp [App Opapp [Var (Short «f7»); Var (Short «v4_x_»)]; Var (Short «v3_y_»)];
                                Var (Short «v2_z_»)]]) «M_failure»))))))) -/
def r7_v : v :=
  Closure (merge_env test_run_env_16 init_env) (mlit "v4_x_") (ast.Fun (mlit "v3_y_") (ast.Fun (mlit "v2_z_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f1")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App (ast.Arith ast.Add IntT) [ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))])))) (ast.Let (some (mlit "f7")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f1")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f7")), ast.Var (Short (mlit "v4_x_"))], ast.Var (Short (mlit "v3_y_"))], ast.Var (Short (mlit "v2_z_"))]]) (mlit "M_failure"))))))))
/- HOL4: test_run_env_17 = write «r7» r7_v test_run_env_16 -/
def test_run_env_17 : sem_env v :=
  write (mlit "r7") r7_v test_run_env_16
/- HOL4: r8_v =
  Closure (merge_env test_run_env_17 init_env) «v3_xs_»
    (Fun «v2_n_»
       (Fun «v1_st_»
          (Let (SOME «the_num»)
             (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
             (Letrec
                [(«f8»,«v4»,
                  Fun «v5»
                    (Mat (Var (Short «v4»))
                       [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Var (Short «v5»));
                        (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
                         Let (SOME «v1») (App Opapp [App Opapp [Var (Short «f8»); Var (Short «v2»)]; Var (Short «v5»)])
                           (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v1»)]))]))]
                (handle_all
                   (Con (SOME (Short «M_success»))
                      [App Opapp [App Opapp [Var (Short «f8»); Var (Short «v3_xs_»)]; Var (Short «v2_n_»)]]) «M_failure»))))) -/
def r8_v : v :=
  Closure (merge_env test_run_env_17 init_env) (mlit "v3_xs_") (ast.Fun (mlit "v2_n_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Letrec [((mlit "f8"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Var (Short (mlit "v5"))), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f8")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1"))]))]))] (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f8")), ast.Var (Short (mlit "v3_xs_"))], ast.Var (Short (mlit "v2_n_"))]]) (mlit "M_failure"))))))
/- HOL4: test_run_env_18 = write «r8» r8_v test_run_env_17 -/
def test_run_env_18 : sem_env v :=
  write (mlit "r8") r8_v test_run_env_17
/- HOL4: r9_v =
  Closure (merge_env test_run_env_18 init_env) «v3_xs_»
    (Fun «v2_n_»
       (Fun «v1_st_»
          (Let (SOME «the_num»)
             (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
             (Letrec
                [(«f9»,«v4»,
                  Fun «v5»
                    (Mat (Var (Short «v4»))
                       [(Pcon (SOME (Short «[]»)) (MAP Pvar []),App Opapp [Var (Short «hd»); Var (Short «v5»)]);
                        (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
                         Let (SOME «v1») (App Opapp [App Opapp [Var (Short «f9»); Var (Short «v2»)]; Var (Short «v5»)])
                           (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v1»)]))]))]
                (handle_all
                   (Con (SOME (Short «M_success»))
                      [App Opapp [App Opapp [Var (Short «f9»); Var (Short «v3_xs_»)]; Var (Short «v2_n_»)]]) «M_failure»))))) -/
def r9_v : v :=
  Closure (merge_env test_run_env_18 init_env) (mlit "v3_xs_") (ast.Fun (mlit "v2_n_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Letrec [((mlit "f9"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.App Opapp [ast.Var (Short (mlit "hd")), ast.Var (Short (mlit "v5"))]), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f9")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v5"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v1"))]))]))] (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f9")), ast.Var (Short (mlit "v3_xs_"))], ast.Var (Short (mlit "v2_n_"))]]) (mlit "M_failure"))))))
/- HOL4: test_run_env_19 = write «r9» r9_v test_run_env_18 -/
def test_run_env_19 : sem_env v :=
  write (mlit "r9") r9_v test_run_env_18
/- HOL4: r10_v =
  Closure (merge_env test_run_env_19 init_env) «v2_x_»
    (Fun «v1_st_»
       (Let (SOME «the_num»)
          (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
          (Let (SOME «f10»)
             (Fun «v3»
                (Handle
                   (Let (SOME «v1»)
                      (Raise
                         (Con (SOME (Short «Fail»))
                            [Con (SOME (Short «::»))
                               [Lit (Char #"f");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"a");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"i");
                                      Con (SOME (Short «::»)) [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]))
                      (Var (Short «v1»))) [(Pcon (SOME (Short «Fail»)) [Pvar «v2»],Var (Short «v2»))]))
             (handle_all (Con (SOME (Short «M_success»)) [App Opapp [Var (Short «f10»); Var (Short «v2_x_»)]])
                «M_failure»)))) -/
def r10_v : v :=
  Closure (merge_env test_run_env_19 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f10")) (ast.Fun (mlit "v3") (ast.Handle (ast.Let (some (mlit "v1")) (ast.Raise (ast.Con (some (Short (mlit "Fail"))) [ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 102)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 97)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 105)), ast.Con (some (Short (mlit "::"))) [ast.Lit (ast.Char (HOL.CHR 108)), ast.Con (some (Short (mlit "[]"))) []]]]]])) (ast.Var (Short (mlit "v1")))) [(ast.Pcon (some (Short (mlit "Fail"))) [ast.Pvar (mlit "v2")],ast.Var (Short (mlit "v2")))])) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "f10")), ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure")))))
/- HOL4: test_run_env_20 = write «r10» r10_v test_run_env_19 -/
def test_run_env_20 : sem_env v :=
  write (mlit "r10") r10_v test_run_env_19
/- HOL4: r11_v =
  Closure (merge_env test_run_env_20 init_env) «v2_x_»
    (Fun «v1_st_»
       (Let (SOME «the_num»)
          (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
          (Letrec
             [(«f11»,«v14»,
               Mat (Var (Short «v14»))
                 [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
                  (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                   Let (SOME «v10») (App Opapp [Var (Short «f11»); Var (Short «v11»)])
                     (App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v10»)]))])]
             (handle_all (Con (SOME (Short «M_success»)) [App Opapp [Var (Short «f11»); Var (Short «v2_x_»)]])
                «M_failure»)))) -/
def r11_v : v :=
  Closure (merge_env test_run_env_20 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Letrec [((mlit "f11"),(mlit "v14"), ast.Mat (ast.Var (Short (mlit "v14"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v12"), ast.Pvar (mlit "v11")], ast.Let (some (mlit "v10")) (ast.App Opapp [ast.Var (Short (mlit "f11")), ast.Var (Short (mlit "v11"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Lit (ast.IntLit 1), ast.Var (Short (mlit "v10"))]))])] (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "f11")), ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure")))))
/- HOL4: test_run_env_21 = write «r11» r11_v test_run_env_20 -/
def test_run_env_21 : sem_env v :=
  write (mlit "r11") r11_v test_run_env_20
/- HOL4: r12_v =
  Closure (merge_env test_run_env_21 init_env) «v2_x_»
    (Fun «v1_st_»
       (Let (SOME «the_num»)
          (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
          (Let (SOME «f12») (Fun «v1» (Handle (Lit (IntLit 1)) [(Pvar «v»,Lit (IntLit 0))]))
             (handle_all (Con (SOME (Short «M_success»)) [App Opapp [Var (Short «f12»); Var (Short «v2_x_»)]])
                «M_failure»)))) -/
def r12_v : v :=
  Closure (merge_env test_run_env_21 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f12")) (ast.Fun (mlit "v1") (ast.Handle (ast.Lit (ast.IntLit 1)) [(ast.Pvar (mlit "v"),ast.Lit (ast.IntLit 0))])) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "f12")), ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure")))))
/- HOL4: test_run_env_22 = write «r12» r12_v test_run_env_21 -/
def test_run_env_22 : sem_env v :=
  write (mlit "r12") r12_v test_run_env_21
/- HOL4: r13_v =
  Closure (merge_env test_run_env_22 init_env) «v5_w_»
    (Fun «v4_x_»
       (Fun «v3_y_»
          (Fun «v2_z_»
             (Fun «v1_st_»
                (Let (SOME «the_num»)
                   (App Opref [App Opapp [Var (Short «recordtypestate_refsseldefthe_num»); Var (Short «v1_st_»)]])
                   (Let (SOME «f5»)
                      (Fun «v2»
                         (Fun «v3»
                            (Let (SOME «v1») (App Opderef [Var (Short «the_num»)])
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «el»); App (Arith Add IntT) [Var (Short «v3»); Var (Short «v1»)]];
                                   Var (Short «v2»)]))))
                      (Let (SOME «f13»)
                         (Fun «v2»
                            (Fun «v4»
                               (Fun «v3»
                                  (Fun «v5»
                                     (Let (SOME «v1»)
                                        (App Opapp [App Opapp [Var (Short «f5»); Var (Short «v2»)]; Var (Short «v4»)])
                                        (App Opapp [App Opapp [Var (Short «f5»); Var (Short «v3»)]; Var (Short «v5»)]))))))
                         (handle_all
                            (Con (SOME (Short «M_success»))
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «f13»); Var (Short «v5_w_»)]; Var (Short «v4_x_»)];
                                      Var (Short «v3_y_»)]; Var (Short «v2_z_»)]]) «M_failure»)))))))) -/
def r13_v : v :=
  Closure (merge_env test_run_env_22 init_env) (mlit "v5_w_") (ast.Fun (mlit "v4_x_") (ast.Fun (mlit "v3_y_") (ast.Fun (mlit "v2_z_") (ast.Fun (mlit "v1_st_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypestate_refsseldefthe_num")), ast.Var (Short (mlit "v1_st_"))]]) (ast.Let (some (mlit "f5")) (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "el")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))])))) (ast.Let (some (mlit "f13")) (ast.Fun (mlit "v2") (ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.Fun (mlit "v5") (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f5")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f5")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5"))])))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f13")), ast.Var (Short (mlit "v5_w_"))], ast.Var (Short (mlit "v4_x_"))], ast.Var (Short (mlit "v3_y_"))], ast.Var (Short (mlit "v2_z_"))]]) (mlit "M_failure")))))))))
/- HOL4: test_run_env_23 = write «r13» r13_v test_run_env_22 -/
def test_run_env_23 : sem_env v :=
  write (mlit "r13") r13_v test_run_env_22
/- HOL4: r14_v =
  Closure (merge_env test_run_env_23 init_env) «v2_l_»
    (Fun «v1_n1_»
       (Let (SOME «the_num») (App Opref [Lit (IntLit 0)])
          (Let (SOME «f5»)
             (Fun «v2»
                (Fun «v3»
                   (Let (SOME «v1») (App Opderef [Var (Short «the_num»)])
                      (App Opapp
                         [App Opapp [Var (Short «el»); App (Arith Add IntT) [Var (Short «v3»); Var (Short «v1»)]];
                          Var (Short «v2»)]))))
             (handle_all
                (Con (SOME (Short «M_success»))
                   [App Opapp [App Opapp [Var (Short «f5»); Var (Short «v2_l_»)]; Var (Short «v1_n1_»)]]) «M_failure»)))) -/
def r14_v : v :=
  Closure (merge_env test_run_env_23 init_env) (mlit "v2_l_") (ast.Fun (mlit "v1_n1_") (ast.Let (some (mlit "the_num")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "f5")) (ast.Fun (mlit "v2") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "the_num"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "el")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v1"))]], ast.Var (Short (mlit "v2"))])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "f5")), ast.Var (Short (mlit "v2_l_"))], ast.Var (Short (mlit "v1_n1_"))]]) (mlit "M_failure")))))
/- HOL4: test_run_env_24 = write «r14» r14_v test_run_env_23 -/
def test_run_env_24 : sem_env v :=
  write (mlit "r14") r14_v test_run_env_23
/- HOL4: ∀ffi po.
    test_run_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_run_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    test_run_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_run_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    test_run_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_run_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 4, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    test_run_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_run_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 5, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    test_run_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def test_run_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 5, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_tl_code : ast.exp
  temp_snd_code : ast.exp
  temp_recordtypestate_refsseldefthe_num_fupd_code : ast.exp
  temp_recordtypestate_refsseldefthe_num_code : ast.exp
  temp_hd_code : ast.exp
  temp_fst_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: test_run$@temp____tl_code____ : exp -/
def temp_tl_code : ast.exp := temporaryCode.temp_tl_code
/- HOL4: test_run$@temp____snd_code____ : exp -/
def temp_snd_code : ast.exp := temporaryCode.temp_snd_code
/- HOL4: test_run$@temp____recordtypestate_refsseldefthe_num_fupd_code____ : exp -/
def temp_recordtypestate_refsseldefthe_num_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefthe_num_fupd_code
/- HOL4: test_run$@temp____recordtypestate_refsseldefthe_num_code____ : exp -/
def temp_recordtypestate_refsseldefthe_num_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefthe_num_code
/- HOL4: test_run$@temp____hd_code____ : exp -/
def temp_hd_code : ast.exp := temporaryCode.temp_hd_code
/- HOL4: test_run$@temp____fst_code____ : exp -/
def temp_fst_code : ast.exp := temporaryCode.temp_fst_code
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
/- HOL4: test_run$tree_CONS -/
def tree_CONS : ((List Nat)) ⊕ ((List tree)) → tree := Classical.choice ⟨fun _ => .T2 []⟩
/- HOL4: ∀f n. state_refs n with the_num updated_by f = state_refs (f n) -/
def state_refs.the_num_fupd (g : (Nat) → Nat) (s : state_refs) : state_refs := {s with the_num := g s.the_num}
/- HOL4: ∀a0 f. state_refs_CASE (state_refs a0) f = f a0 -/
def state_refs_CASE {ρ : Type} (z : state_refs) (h0 : (Nat) → ρ) : ρ :=
  match z with
  | .mk x0 => h0 x0
/- HOL4: ∀a0. state_refs_size (state_refs a0) = 1 + a0 -/
/- HOL4: ∀a0. state_refs_size (state_refs a0) = 1 + a0 -/
def state_refs_size : state_refs → Nat
  | .mk x0 => 1 + x0
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
private structure state_refsBij where
  abs : ((Nat)) → state_refs
  rep : state_refs → ((Nat))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_refsFrom : ((Nat)) → state_refs
  | (x0) => .mk x0
private def state_refsTo : state_refs → ((Nat))
  | .mk x0 => (x0)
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
/- HOL4: ∀a0 f. state_exn_CASE (Fail a0) f = f a0 -/
def state_exn_CASE {ρ : Type} (z : state_exn) (h0 : (string) → ρ) : ρ :=
  match z with
  | .Fail x0 => h0 x0
/- HOL4: ∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0 -/
/- HOL4: ∀a0. state_exn_size (Fail a0) = 1 + list_size char_size a0 -/
def state_exn_size : state_exn → Nat
  | .Fail x0 => 1 + list_size char_size x0
/- HOL4: (∀a. state_exn_ABS (state_exn_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_exn_REP (state_exn_ABS r) = r -/
private structure state_exnBij where
  abs : ((string)) → state_exn
  rep : state_exn → ((string))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_exnFrom : ((string)) → state_exn
  | (x0) => .Fail x0
private def state_exnTo : state_exn → ((string))
  | .Fail x0 => (x0)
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

/- HOL4: !xs st. f11_side st xs -/
theorem f11_side_true :
    ∀ (xs : List α) (st : state_refs), f11_side st xs := by
  intro xs st
  induction xs <;> simp_all [f11_side]

end test_run
