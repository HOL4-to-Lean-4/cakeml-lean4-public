import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace array_local_stateProg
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
  state_refs = <|
                 ref1    : num ;
                 ref2    : int;
                 rarray1 : num list ;
                 rarray2 : int list;
                 farray1 : num list;
                 farray2 : int list;
                 fbarray : word8 list;
                 rbarray : word8 list;
                 fbits : bool list;
                 rbits : bool list;
                |>
End -/
structure state_refs where
  ref1 : Nat
  ref2 : Int
  rarray1 : List Nat
  rarray2 : List Int
  farray1 : List Nat
  farray2 : List Int
  fbarray : List word8
  rbarray : List word8
  fbits : List Prop
  rbits : List Prop
  deriving Nonempty
/- HOL4: ∀n i l l0 l1 l2 l3 l4 l5 l6.
    STATE_REFS_v (state_refs n i l l0 l1 l2 l3 l4 l5 l6) =
    Conv (SOME (TypeStamp «Recordtypestate_refs» 4 0))
      [NUM_v n; INT_v i; LIST_v NUM_v l; LIST_v INT_v l0; LIST_v NUM_v l1; LIST_v INT_v l2; LIST_v WORD_v l3;
       LIST_v WORD_v l4; LIST_v BOOL_v l5; LIST_v BOOL_v l6] -/
def STATE_REFS_v (s : state_refs) := Conv (some (TypeStamp (mlit "Recordtypestate_refs") 4 0)) [NUM_v s.ref1,INT_v s.ref2,LIST_v NUM_v s.rarray1,LIST_v INT_v s.rarray2,LIST_v NUM_v s.farray1,LIST_v INT_v s.farray2,LIST_v WORD_v s.fbarray,LIST_v WORD_v s.rbarray,LIST_v BOOL_v s.fbits,LIST_v BOOL_v s.rbits]
/- HOL4: ∀x_10_x1_1_ x_9_x1_2_ x_8_x1_3_ x_7_x1_4_ x_6_x1_5_ x_5_x1_6_ x_4_x1_7_ x_3_x1_8_ x_2_x1_9_ x_1_x1_10_ v.
    STATE_REFS_TYPE
      (state_refs x_10_x1_1_ x_9_x1_2_ x_8_x1_3_ x_7_x1_4_ x_6_x1_5_ x_5_x1_6_ x_4_x1_7_ x_3_x1_8_ x_2_x1_9_ x_1_x1_10_)
      v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10.
      v =
      Conv (SOME (TypeStamp «Recordtypestate_refs» 4 0)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8; v1_9; v1_10] ∧
      NUM x_10_x1_1_ v1_1 ∧ INT x_9_x1_2_ v1_2 ∧ LIST_TYPE NUM x_8_x1_3_ v1_3 ∧ LIST_TYPE INT x_7_x1_4_ v1_4 ∧
      LIST_TYPE NUM x_6_x1_5_ v1_5 ∧ LIST_TYPE INT x_5_x1_6_ v1_6 ∧ LIST_TYPE WORD8 x_4_x1_7_ v1_7 ∧
      LIST_TYPE WORD8 x_3_x1_8_ v1_8 ∧ LIST_TYPE BOOL x_2_x1_9_ v1_9 ∧ LIST_TYPE BOOL x_1_x1_10_ v1_10 -/
def STATE_REFS_TYPE (s : state_refs) (w : v) := ∃ u0 u1 u2 u3 u4 u5 u6 u7 u8 u9, w = Conv (some (TypeStamp (mlit "Recordtypestate_refs") 4 0)) [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9] ∧ NUM s.ref1 u0 ∧ INT s.ref2 u1 ∧ LIST_TYPE NUM s.rarray1 u2 ∧ LIST_TYPE INT s.rarray2 u3 ∧ LIST_TYPE NUM s.farray1 u4 ∧ LIST_TYPE INT s.farray2 u5 ∧ LIST_TYPE WORD s.fbarray u6 ∧ LIST_TYPE WORD s.rbarray u7 ∧ LIST_TYPE BOOL s.fbits u8 ∧ LIST_TYPE BOOL s.rbits u9
/- HOL4: ∀n i l l0 p p0 p1 l1 n0 l2.
    INIT_STATE_v (init_state n i l l0 p p0 p1 l1 n0 l2) =
    Conv (SOME (TypeStamp «Recordtypeinit_state» 3 0))
      [NUM_v n; INT_v i; LIST_v NUM_v l; LIST_v INT_v l0; PAIR_v NUM_v NUM_v p; PAIR_v NUM_v INT_v p0;
       PAIR_v NUM_v WORD_v p1; LIST_v WORD_v l1; NUM_v n0; LIST_v BOOL_v l2] -/
structure init_state where
  ref1 : Nat
  ref2 : Int
  rarray1 : List Nat
  rarray2 : List Int
  farray1 : Nat × Nat
  farray2 : Nat × Int
  fbarray : Nat × word8
  rbarray : List word8
  fbits : Nat
  rbits : List Prop
  deriving Nonempty
/- HOL4: ∀n i l l0 p p0 p1 l1 n0 l2.
    INIT_STATE_v (init_state n i l l0 p p0 p1 l1 n0 l2) =
    Conv (SOME (TypeStamp «Recordtypeinit_state» 3 0))
      [NUM_v n; INT_v i; LIST_v NUM_v l; LIST_v INT_v l0; PAIR_v NUM_v NUM_v p; PAIR_v NUM_v INT_v p0;
       PAIR_v NUM_v WORD_v p1; LIST_v WORD_v l1; NUM_v n0; LIST_v BOOL_v l2] -/
def INIT_STATE_v (s : init_state) := Conv (some (TypeStamp (mlit "Recordtypeinit_state") 3 0)) [NUM_v s.ref1,INT_v s.ref2,LIST_v NUM_v s.rarray1,LIST_v INT_v s.rarray2,PAIR_v NUM_v NUM_v s.farray1,PAIR_v NUM_v INT_v s.farray2,PAIR_v NUM_v WORD_v s.fbarray,LIST_v WORD_v s.rbarray,NUM_v s.fbits,LIST_v BOOL_v s.rbits]
/- HOL4: ∀x_10_x1_1_ x_9_x1_2_ x_8_x1_3_ x_7_x1_4_ x_6_x1_5_ x_5_x1_6_ x_4_x1_7_ x_3_x1_8_ x_2_x1_9_ x_1_x1_10_ v.
    INIT_STATE_TYPE
      (init_state x_10_x1_1_ x_9_x1_2_ x_8_x1_3_ x_7_x1_4_ x_6_x1_5_ x_5_x1_6_ x_4_x1_7_ x_3_x1_8_ x_2_x1_9_ x_1_x1_10_)
      v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10.
      v =
      Conv (SOME (TypeStamp «Recordtypeinit_state» 3 0)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8; v1_9; v1_10] ∧
      NUM x_10_x1_1_ v1_1 ∧ INT x_9_x1_2_ v1_2 ∧ LIST_TYPE NUM x_8_x1_3_ v1_3 ∧ LIST_TYPE INT x_7_x1_4_ v1_4 ∧
      PAIR_TYPE NUM NUM x_6_x1_5_ v1_5 ∧ PAIR_TYPE NUM INT x_5_x1_6_ v1_6 ∧ PAIR_TYPE NUM WORD8 x_4_x1_7_ v1_7 ∧
      LIST_TYPE WORD8 x_3_x1_8_ v1_8 ∧ NUM x_2_x1_9_ v1_9 ∧ LIST_TYPE BOOL x_1_x1_10_ v1_10 -/
def INIT_STATE_TYPE (s : init_state) (w : v) := ∃ u0 u1 u2 u3 u4 u5 u6 u7 u8 u9, w = Conv (some (TypeStamp (mlit "Recordtypeinit_state") 3 0)) [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9] ∧ NUM s.ref1 u0 ∧ INT s.ref2 u1 ∧ LIST_TYPE NUM s.rarray1 u2 ∧ LIST_TYPE INT s.rarray2 u3 ∧ PAIR_TYPE NUM NUM s.farray1 u4 ∧ PAIR_TYPE NUM INT s.farray2 u5 ∧ PAIR_TYPE NUM WORD s.fbarray u6 ∧ LIST_TYPE WORD s.rbarray u7 ∧ NUM s.fbits u8 ∧ LIST_TYPE BOOL s.rbits u9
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
/- HOL4: get_ref1 = (λstate. (M_success state.ref1,state)) -/
def get_ref1 : M state_refs (Nat) γ := fun s => (M_success s.ref1,s)
/- HOL4: ∀x. set_ref1 x = (λstate. (M_success (),state with ref1 := x)) -/
def set_ref1 (x : Nat) : M state_refs Unit γ := fun s => (M_success (),{s with ref1 := x})
/- HOL4: ref_init_ref1 = 0 -/
def ref_init_ref1 : Nat := 0
/- HOL4: get_ref2 = (λstate. (M_success state.ref2,state)) -/
def get_ref2 : M state_refs (Int) γ := fun s => (M_success s.ref2,s)
/- HOL4: ∀x. set_ref2 x = (λstate. (M_success (),state with ref2 := x)) -/
def set_ref2 (x : Int) : M state_refs Unit γ := fun s => (M_success (),{s with ref2 := x})
/- HOL4: ref_init_ref2 = 0 -/
def ref_init_ref2 : Int := 0
/- HOL4: get_rarray1 = (λstate. (M_success state.rarray1,state)) -/
def get_rarray1 : M state_refs (List Nat) γ := fun s => (M_success s.rarray1,s)
/- HOL4: ∀x. set_rarray1 x = (λstate. (M_success (),state with rarray1 := x)) -/
def set_rarray1 (x : List Nat) : M state_refs Unit γ := fun s => (M_success (),{s with rarray1 := x})
/- HOL4: rarray1_length = Marray_length (λstate. state.rarray1) -/
def rarray1_length : M state_refs Nat γ := Marray_length state_refs.rarray1
/- HOL4: rarray1_sub = Marray_sub (λstate. state.rarray1) Subscript -/
def rarray1_sub : Nat → M state_refs Nat state_exn := Marray_sub state_refs.rarray1 Subscript
/- HOL4: update_rarray1 = Marray_update (λstate. state.rarray1) (λx state. state with rarray1 := x) Subscript -/
def update_rarray1 := Marray_update state_refs.rarray1 (fun x (s : state_refs) => {s with rarray1 := x}) Subscript
/- HOL4: alloc_rarray1 = Marray_alloc (λx state. state with rarray1 := x) -/
def alloc_rarray1 (n : Nat) (x : Nat) : M state_refs Unit γ := Marray_alloc (fun x (s : state_refs) => {s with rarray1 := x}) n x
/- HOL4: rarray_init_rarray1 = [] -/
def rarray_init_rarray1 : List Nat := []
/- HOL4: get_rarray2 = (λstate. (M_success state.rarray2,state)) -/
def get_rarray2 : M state_refs (List Int) γ := fun s => (M_success s.rarray2,s)
/- HOL4: ∀x. set_rarray2 x = (λstate. (M_success (),state with rarray2 := x)) -/
def set_rarray2 (x : List Int) : M state_refs Unit γ := fun s => (M_success (),{s with rarray2 := x})
/- HOL4: rarray2_length = Marray_length (λstate. state.rarray2) -/
def rarray2_length : M state_refs Nat γ := Marray_length state_refs.rarray2
/- HOL4: rarray2_sub = Marray_sub (λstate. state.rarray2) Subscript -/
def rarray2_sub : Nat → M state_refs Int state_exn := Marray_sub state_refs.rarray2 Subscript
/- HOL4: update_rarray2 = Marray_update (λstate. state.rarray2) (λx state. state with rarray2 := x) Subscript -/
def update_rarray2 := Marray_update state_refs.rarray2 (fun x (s : state_refs) => {s with rarray2 := x}) Subscript
/- HOL4: alloc_rarray2 = Marray_alloc (λx state. state with rarray2 := x) -/
def alloc_rarray2 (n : Nat) (x : Int) : M state_refs Unit γ := Marray_alloc (fun x (s : state_refs) => {s with rarray2 := x}) n x
/- HOL4: rarray_init_rarray2 = [] -/
def rarray_init_rarray2 : List Int := []
/- HOL4: get_farray1 = (λstate. (M_success state.farray1,state)) -/
def get_farray1 : M state_refs (List Nat) γ := fun s => (M_success s.farray1,s)
/- HOL4: ∀x. set_farray1 x = (λstate. (M_success (),state with farray1 := x)) -/
def set_farray1 (x : List Nat) : M state_refs Unit γ := fun s => (M_success (),{s with farray1 := x})
/- HOL4: farray1_length = Marray_length (λstate. state.farray1) -/
def farray1_length : M state_refs Nat γ := Marray_length state_refs.farray1
/- HOL4: farray1_sub = Marray_sub (λstate. state.farray1) Subscript -/
def farray1_sub : Nat → M state_refs Nat state_exn := Marray_sub state_refs.farray1 Subscript
/- HOL4: update_farray1 = Marray_update (λstate. state.farray1) (λx state. state with farray1 := x) Subscript -/
def update_farray1 := Marray_update state_refs.farray1 (fun x (s : state_refs) => {s with farray1 := x}) Subscript
/- HOL4: farray_init_farray1 = 0 -/
def farray_init_farray1 : Nat := 0
/- HOL4: get_farray2 = (λstate. (M_success state.farray2,state)) -/
def get_farray2 : M state_refs (List Int) γ := fun s => (M_success s.farray2,s)
/- HOL4: ∀x. set_farray2 x = (λstate. (M_success (),state with farray2 := x)) -/
def set_farray2 (x : List Int) : M state_refs Unit γ := fun s => (M_success (),{s with farray2 := x})
/- HOL4: farray2_length = Marray_length (λstate. state.farray2) -/
def farray2_length : M state_refs Nat γ := Marray_length state_refs.farray2
/- HOL4: farray2_sub = Marray_sub (λstate. state.farray2) Subscript -/
def farray2_sub : Nat → M state_refs Int state_exn := Marray_sub state_refs.farray2 Subscript
/- HOL4: update_farray2 = Marray_update (λstate. state.farray2) (λx state. state with farray2 := x) Subscript -/
def update_farray2 := Marray_update state_refs.farray2 (fun x (s : state_refs) => {s with farray2 := x}) Subscript
/- HOL4: farray_init_farray2 = 0 -/
def farray_init_farray2 : Nat := 0
/- HOL4: get_fbarray = (λstate. (M_success state.fbarray,state)) -/
def get_fbarray : M state_refs (List word8) γ := fun s => (M_success s.fbarray,s)
/- HOL4: ∀x. set_fbarray x = (λstate. (M_success (),state with fbarray := x)) -/
def set_fbarray (x : List word8) : M state_refs Unit γ := fun s => (M_success (),{s with fbarray := x})
/- HOL4: fbarray_length = Marray_length (λstate. state.fbarray) -/
def fbarray_length : M state_refs Nat γ := Marray_length state_refs.fbarray
/- HOL4: fbarray_sub = Marray_sub (λstate. state.fbarray) Subscript -/
def fbarray_sub : Nat → M state_refs word8 state_exn := Marray_sub state_refs.fbarray Subscript
/- HOL4: update_fbarray = Marray_update (λstate. state.fbarray) (λx state. state with fbarray := x) Subscript -/
def update_fbarray := Marray_update state_refs.fbarray (fun x (s : state_refs) => {s with fbarray := x}) Subscript
/- HOL4: farray_init_fbarray = 0w -/
def farray_init_fbarray : word8 := n2w 0
/- HOL4: get_rbarray = (λstate. (M_success state.rbarray,state)) -/
def get_rbarray : M state_refs (List word8) γ := fun s => (M_success s.rbarray,s)
/- HOL4: ∀x. set_rbarray x = (λstate. (M_success (),state with rbarray := x)) -/
def set_rbarray (x : List word8) : M state_refs Unit γ := fun s => (M_success (),{s with rbarray := x})
/- HOL4: rbarray_length = Marray_length (λstate. state.rbarray) -/
def rbarray_length : M state_refs Nat γ := Marray_length state_refs.rbarray
/- HOL4: rbarray_sub = Marray_sub (λstate. state.rbarray) Subscript -/
def rbarray_sub : Nat → M state_refs word8 state_exn := Marray_sub state_refs.rbarray Subscript
/- HOL4: update_rbarray = Marray_update (λstate. state.rbarray) (λx state. state with rbarray := x) Subscript -/
def update_rbarray := Marray_update state_refs.rbarray (fun x (s : state_refs) => {s with rbarray := x}) Subscript
/- HOL4: alloc_rbarray = Marray_alloc (λx state. state with rbarray := x) -/
def alloc_rbarray (n : Nat) (x : word8) : M state_refs Unit γ := Marray_alloc (fun x (s : state_refs) => {s with rbarray := x}) n x
/- HOL4: rarray_init_rbarray = [] -/
def rarray_init_rbarray : List word8 := []
/- HOL4: get_fbits = (λstate. (M_success state.fbits,state)) -/
def get_fbits : M state_refs (List Prop) γ := fun s => (M_success s.fbits,s)
/- HOL4: ∀x. set_fbits x = (λstate. (M_success (),state with fbits := x)) -/
def set_fbits (x : List Prop) : M state_refs Unit γ := fun s => (M_success (),{s with fbits := x})
/- HOL4: fbits_length = Marray_length (λstate. state.fbits) -/
def fbits_length : M state_refs Nat γ := Marray_length state_refs.fbits
/- HOL4: fbits_sub = Marray_sub (λstate. state.fbits) Subscript -/
def fbits_sub : Nat → M state_refs Prop state_exn := Marray_sub state_refs.fbits Subscript
/- HOL4: update_fbits = Marray_update (λstate. state.fbits) (λx state. state with fbits := x) Subscript -/
def update_fbits := Marray_update state_refs.fbits (fun x (s : state_refs) => {s with fbits := x}) Subscript
/- HOL4: farray_init_fbits ⇔ F -/
def farray_init_fbits : Prop := False
/- HOL4: get_rbits = (λstate. (M_success state.rbits,state)) -/
def get_rbits : M state_refs (List Prop) γ := fun s => (M_success s.rbits,s)
/- HOL4: ∀x. set_rbits x = (λstate. (M_success (),state with rbits := x)) -/
def set_rbits (x : List Prop) : M state_refs Unit γ := fun s => (M_success (),{s with rbits := x})
/- HOL4: rbits_length = Marray_length (λstate. state.rbits) -/
def rbits_length : M state_refs Nat γ := Marray_length state_refs.rbits
/- HOL4: rbits_sub = Marray_sub (λstate. state.rbits) Subscript -/
def rbits_sub : Nat → M state_refs Prop state_exn := Marray_sub state_refs.rbits Subscript
/- HOL4: update_rbits = Marray_update (λstate. state.rbits) (λx state. state with rbits := x) Subscript -/
def update_rbits := Marray_update state_refs.rbits (fun x (s : state_refs) => {s with rbits := x}) Subscript
/- HOL4: ∀n. alloc_rbits n = Marray_alloc (λx state. state with rbits := x) (8 * n) F -/
def alloc_rbits (n : Nat)  : M state_refs Unit γ := Marray_alloc (fun x (s : state_refs) => {s with rbits := x}) (8*n) False
/- HOL4: rarray_init_rbits = [] -/
def rarray_init_rbits : List Prop := []
/- HOL4: ∀init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2 init_fbarray
      init_fbits.
    STATE_REFS init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2
      init_fbarray init_fbits =
    (λstate.
       REF_REL NUM init_ref1 state.ref1 * REF_REL INT init_ref2 state.ref2 * RARRAY_REL NUM init_rarray1 state.rarray1 *
       RARRAY_REL INT init_rarray2 state.rarray2 * RW8ARRAY init_rbarray state.rbarray *
       RBITARRAY init_rbits state.rbits * ARRAY_REL NUM init_farray1 state.farray1 *
       ARRAY_REL INT init_farray2 state.farray2 * W8ARRAY init_fbarray state.fbarray * BITARRAY init_fbits state.fbits) -/
def STATE_REFS (init_ref1 init_ref2 init_rarray1 init_rarray2 init_rbarray init_rbits init_farray1 init_farray2 init_fbarray init_fbits : v) (s : state_refs) : hprop := STAR (REF_REL NUM init_ref1 s.ref1) (STAR (REF_REL INT init_ref2 s.ref2) (STAR (RARRAY_REL NUM init_rarray1 s.rarray1) (STAR (RARRAY_REL INT init_rarray2 s.rarray2) (STAR (RW8ARRAY init_rbarray s.rbarray) (STAR (RBITARRAY init_rbits s.rbits) (STAR (ARRAY_REL NUM init_farray1 s.farray1) (STAR (ARRAY_REL INT init_farray2 s.farray2) (STAR (W8ARRAY init_fbarray s.fbarray) (BITARRAY init_fbits s.fbits)))))))))
/- HOL4: ∀x. test1 x = st_ex_bind get_ref1 (λy. st_ex_return (x + y)) -/
def test1 (x : Nat) : M state_refs Nat α := st_ex_bind get_ref1 fun y => st_ex_return (x+y)
/- HOL4: ∀n. test2 n = st_ex_bind (rarray1_sub n) (λx. st_ex_return x) -/
def test2 (n : Nat) := rarray1_sub n
/- HOL4: ∀n. test3 n = st_ex_bind (farray1_sub n) (λx. st_ex_return x) -/
def test3 (n : Nat) := farray1_sub n
/- HOL4: ∀n x. test4 n x = update_rarray1 n x -/
def test4 := update_rarray1
/- HOL4: ∀n x. test5 n x = update_farray1 n x -/
def test5 := update_farray1
/- HOL4: ∀n x. test6 n x = alloc_rarray1 n x -/
def test6 (n x : Nat) : M state_refs Unit α := alloc_rarray1 n x
/- HOL4: ∀n. test7 n = st_ex_bind (fbarray_sub n) (λx. st_ex_ignore_bind (update_fbarray n (x + 1w)) fbarray_length) -/
def test7 (n : Nat) : M state_refs Nat state_exn := st_ex_bind (fbarray_sub n) fun x => st_ex_ignore_bind (update_fbarray n (x+n2w 1)) fbarray_length
/- HOL4: ∀n. test8 n =
      st_ex_ignore_bind (alloc_rbarray n 0w)
        (st_ex_bind (rbarray_sub 0) (λx. st_ex_ignore_bind (update_rbarray 0 (x + 1w)) rbarray_length)) -/
def test8 (n : Nat) : M state_refs Nat state_exn := st_ex_ignore_bind (alloc_rbarray n (n2w 0)) (st_ex_bind (rbarray_sub 0) fun x => st_ex_ignore_bind (update_rbarray 0 (x+n2w 1)) rbarray_length)
/- HOL4: ∀n. test9 n = st_ex_bind (fbits_sub n) (λx. st_ex_ignore_bind (update_fbits n (¬x)) fbits_length) -/
def test9 (n : Nat) : M state_refs Nat state_exn := st_ex_bind (fbits_sub n) fun x => st_ex_ignore_bind (update_fbits n (¬x)) fbits_length
/- HOL4: ∀n. test10 n =
      st_ex_ignore_bind (alloc_rbits n)
        (st_ex_bind (rbits_sub 0) (λx. st_ex_ignore_bind (update_rbits 0 (¬x)) rbits_length)) -/
def test10 (n : Nat) : M state_refs Nat state_exn := st_ex_ignore_bind (alloc_rbits n) (st_ex_bind (rbits_sub 0) fun x => st_ex_ignore_bind (update_rbits 0 (¬x)) rbits_length)
/- HOL4: ∀x state.
    run_init_state x state =
    run x
      (state_refs state.ref1 state.ref2 state.rarray1 state.rarray2 (REPLICATE (FST state.farray1) (SND state.farray1))
         (REPLICATE (FST state.farray2) (SND state.farray2)) (REPLICATE (FST state.fbarray) (SND state.fbarray))
         state.rbarray (REPLICATE (8 * state.fbits) F) state.rbits) -/
def run_init_state (x : M state_refs α β) (s : init_state) :=
  run x ⟨s.ref1,s.ref2,s.rarray1,s.rarray2,List.replicate s.farray1.1 s.farray1.2,List.replicate s.farray2.1 s.farray2.2,List.replicate s.fbarray.1 s.fbarray.2,s.rbarray,List.replicate (8*s.fbits) False,s.rbits⟩
/- HOL4: ∀x state. run_test1 x state = run_init_state (test1 x) state -/
def run_test1 (n : Nat) (s : init_state) : exc Nat α := run_init_state (test1 n) s
/- HOL4: ∀x. crun_test1 x = run_init_state (test1 x) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test1 (n : Nat) : exc Nat α := run_test1 n ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v2_x_ v1_state_.
    run_test1_side v2_x_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test1_side (_ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀x state. run_test2 x state = run_init_state (test2 x) state -/
def run_test2 (n : Nat) (s : init_state) := run_init_state (test2 n) s
/- HOL4: ∀x. crun_test2 x = run_init_state (test2 x) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test2 (n : Nat) := run_test2 n ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v2_x_ v1_state_.
    run_test2_side v2_x_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test2_side (_ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀x state. run_test3 x state = run_init_state (test3 x) state -/
def run_test3 (n : Nat) (s : init_state) := run_init_state (test3 n) s
/- HOL4: ∀x. crun_test3 x = run_init_state (test3 x) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test3 (n : Nat) := run_test3 n ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v2_x_ v1_state_.
    run_test3_side v2_x_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test3_side (_ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀n x state. run_test4 n x state = run_init_state (test4 n x) state -/
def run_test4 (n x : Nat) (s : init_state) := run_init_state (test4 n x) s
/- HOL4: ∀n x. crun_test4 n x = run_init_state (test4 n x) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test4 (n x : Nat) := run_test4 n x ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v3_n_ v2_x_ v1_state_.
    run_test4_side v3_n_ v2_x_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test4_side (_ _ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀n x state. run_test5 n x state = run_init_state (test5 n x) state -/
def run_test5 (n x : Nat) (s : init_state) := run_init_state (test5 n x) s
/- HOL4: ∀n x. crun_test5 n x = run_init_state (test5 n x) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test5 (n x : Nat) := run_test5 n x ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v3_n_ v2_x_ v1_state_.
    run_test5_side v3_n_ v2_x_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test5_side (_ _ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀n x state. run_test6 n x state = run_init_state (test6 n x) state -/
def run_test6 (n x : Nat) (s : init_state) : exc Unit α := run_init_state (test6 n x) s
/- HOL4: ∀n x. crun_test6 n x = run_init_state (test6 n x) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test6 (n x : Nat) : exc Unit α := run_test6 n x ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v3_n_ v2_x_ v1_state_.
    run_test6_side v3_n_ v2_x_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test6_side (_ _ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀n state. run_test7 n state = run_init_state (test7 n) state -/
def run_test7 (n : Nat) (s : init_state) := run_init_state (test7 n) s
/- HOL4: ∀n. crun_test7 n = run_init_state (test7 n) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test7 (n : Nat) := run_test7 n ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v2_n_ v1_state_.
    run_test7_side v2_n_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test7_side (_ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀n state. run_test8 n state = run_init_state (test8 n) state -/
def run_test8 (n : Nat) (s : init_state) := run_init_state (test8 n) s
/- HOL4: ∀n. crun_test8 n = run_init_state (test8 n) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test8 (n : Nat) := run_test8 n ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v2_n_ v1_state_.
    run_test8_side v2_n_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test8_side (_ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀n state. run_test9 n state = run_init_state (test9 n) state -/
def run_test9 (n : Nat) (s : init_state) := run_init_state (test9 n) s
/- HOL4: ∀n. crun_test9 n = run_init_state (test9 n) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test9 (n : Nat) := run_test9 n ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v2_n_ v1_state_.
    run_test9_side v2_n_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test9_side (_ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: ∀n state. run_test10 n state = run_init_state (test10 n) state -/
def run_test10 (n : Nat) (s : init_state) := run_init_state (test10 n) s
/- HOL4: ∀n. crun_test10 n = run_init_state (test10 n) (init_state 0 0 [] [] (10,0) (11,0) (12,0w) [] 2 []) -/
def crun_test10 (n : Nat) := run_test10 n ⟨0,0,[],[],(10,0),(11,0),(12,n2w 0),[],2,[]⟩
/- HOL4: ∀v2_n_ v1_state_.
    run_test10_side v2_n_ v1_state_ ⇔
    ((v1_state_.rarray1 = [] ∧ v1_state_.rarray2 = []) ∧ v1_state_.rbarray = []) ∧ v1_state_.rbits = [] -/
def run_test10_side (_ : Nat) (s : init_state) := s.rarray1 = [] ∧ s.rarray2 = [] ∧ s.rbarray = [] ∧ s.rbits = []
/- HOL4: array_local_stateProg_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def array_local_stateProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: array_local_stateProg_env_0 =
  write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) array_local_stateProg_env -/
def array_local_stateProg_env_0 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) array_local_stateProg_env
/- HOL4: array_local_stateProg_env_1 =
  write_cons «Recordtypeinit_state» (10,TypeStamp «Recordtypeinit_state» 3 0) array_local_stateProg_env_0 -/
def array_local_stateProg_env_1 : sem_env v :=
  write_cons (mlit "Recordtypeinit_state") (10,TypeStamp (mlit "Recordtypeinit_state") 3 0) array_local_stateProg_env_0
/- HOL4: recordtypeinit_stateseldefref1_v =
  Closure (merge_env array_local_stateProg_env_1 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v10»))]) -/
def recordtypeinit_stateseldefref1_v : v :=
  Closure (merge_env array_local_stateProg_env_1 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v10")))])
/- HOL4: array_local_stateProg_env_2 =
  write «recordtypeinit_stateseldefref1» recordtypeinit_stateseldefref1_v array_local_stateProg_env_1 -/
def array_local_stateProg_env_2 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefref1") recordtypeinit_stateseldefref1_v array_local_stateProg_env_1
/- HOL4: recordtypeinit_stateseldefref2_v =
  Closure (merge_env array_local_stateProg_env_2 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v9»))]) -/
def recordtypeinit_stateseldefref2_v : v :=
  Closure (merge_env array_local_stateProg_env_2 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v9")))])
/- HOL4: array_local_stateProg_env_3 =
  write «recordtypeinit_stateseldefref2» recordtypeinit_stateseldefref2_v array_local_stateProg_env_2 -/
def array_local_stateProg_env_3 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefref2") recordtypeinit_stateseldefref2_v array_local_stateProg_env_2
/- HOL4: recordtypeinit_stateseldefrarray1_v =
  Closure (merge_env array_local_stateProg_env_3 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v8»))]) -/
def recordtypeinit_stateseldefrarray1_v : v :=
  Closure (merge_env array_local_stateProg_env_3 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v8")))])
/- HOL4: array_local_stateProg_env_4 =
  write «recordtypeinit_stateseldefrarray1» recordtypeinit_stateseldefrarray1_v array_local_stateProg_env_3 -/
def array_local_stateProg_env_4 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefrarray1") recordtypeinit_stateseldefrarray1_v array_local_stateProg_env_3
/- HOL4: recordtypeinit_stateseldefrarray2_v =
  Closure (merge_env array_local_stateProg_env_4 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v7»))]) -/
def recordtypeinit_stateseldefrarray2_v : v :=
  Closure (merge_env array_local_stateProg_env_4 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v7")))])
/- HOL4: array_local_stateProg_env_5 =
  write «recordtypeinit_stateseldefrarray2» recordtypeinit_stateseldefrarray2_v array_local_stateProg_env_4 -/
def array_local_stateProg_env_5 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefrarray2") recordtypeinit_stateseldefrarray2_v array_local_stateProg_env_4
/- HOL4: recordtypeinit_stateseldeffarray1_v =
  Closure (merge_env array_local_stateProg_env_5 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v6»))]) -/
def recordtypeinit_stateseldeffarray1_v : v :=
  Closure (merge_env array_local_stateProg_env_5 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v6")))])
/- HOL4: array_local_stateProg_env_6 =
  write «recordtypeinit_stateseldeffarray1» recordtypeinit_stateseldeffarray1_v array_local_stateProg_env_5 -/
def array_local_stateProg_env_6 : sem_env v :=
  write (mlit "recordtypeinit_stateseldeffarray1") recordtypeinit_stateseldeffarray1_v array_local_stateProg_env_5
/- HOL4: recordtypeinit_stateseldeffarray2_v =
  Closure (merge_env array_local_stateProg_env_6 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v5»))]) -/
def recordtypeinit_stateseldeffarray2_v : v :=
  Closure (merge_env array_local_stateProg_env_6 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v5")))])
/- HOL4: array_local_stateProg_env_7 =
  write «recordtypeinit_stateseldeffarray2» recordtypeinit_stateseldeffarray2_v array_local_stateProg_env_6 -/
def array_local_stateProg_env_7 : sem_env v :=
  write (mlit "recordtypeinit_stateseldeffarray2") recordtypeinit_stateseldeffarray2_v array_local_stateProg_env_6
/- HOL4: recordtypeinit_stateseldeffbarray_v =
  Closure (merge_env array_local_stateProg_env_7 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v4»))]) -/
def recordtypeinit_stateseldeffbarray_v : v :=
  Closure (merge_env array_local_stateProg_env_7 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v4")))])
/- HOL4: array_local_stateProg_env_8 =
  write «recordtypeinit_stateseldeffbarray» recordtypeinit_stateseldeffbarray_v array_local_stateProg_env_7 -/
def array_local_stateProg_env_8 : sem_env v :=
  write (mlit "recordtypeinit_stateseldeffbarray") recordtypeinit_stateseldeffbarray_v array_local_stateProg_env_7
/- HOL4: recordtypeinit_stateseldefrbarray_v =
  Closure (merge_env array_local_stateProg_env_8 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v3»))]) -/
def recordtypeinit_stateseldefrbarray_v : v :=
  Closure (merge_env array_local_stateProg_env_8 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v3")))])
/- HOL4: array_local_stateProg_env_9 =
  write «recordtypeinit_stateseldefrbarray» recordtypeinit_stateseldefrbarray_v array_local_stateProg_env_8 -/
def array_local_stateProg_env_9 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefrbarray") recordtypeinit_stateseldefrbarray_v array_local_stateProg_env_8
/- HOL4: recordtypeinit_stateseldeffbits_v =
  Closure (merge_env array_local_stateProg_env_9 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v2»))]) -/
def recordtypeinit_stateseldeffbits_v : v :=
  Closure (merge_env array_local_stateProg_env_9 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: array_local_stateProg_env_10 =
  write «recordtypeinit_stateseldeffbits» recordtypeinit_stateseldeffbits_v array_local_stateProg_env_9 -/
def array_local_stateProg_env_10 : sem_env v :=
  write (mlit "recordtypeinit_stateseldeffbits") recordtypeinit_stateseldeffbits_v array_local_stateProg_env_9
/- HOL4: recordtypeinit_stateseldefrbits_v =
  Closure (merge_env array_local_stateProg_env_10 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypeinit_state»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v1»))]) -/
def recordtypeinit_stateseldefrbits_v : v :=
  Closure (merge_env array_local_stateProg_env_10 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: array_local_stateProg_env_11 =
  write «recordtypeinit_stateseldefrbits» recordtypeinit_stateseldefrbits_v array_local_stateProg_env_10 -/
def array_local_stateProg_env_11 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefrbits") recordtypeinit_stateseldefrbits_v array_local_stateProg_env_10
/- HOL4: recordtypeinit_stateseldefref1_fupd_v =
  Closure (merge_env array_local_stateProg_env_11 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [App Opapp [Var (Short «v11»); Var (Short «v10»)]; Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypeinit_stateseldefref1_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_11 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_12 =
  write «recordtypeinit_stateseldefref1_fupd» recordtypeinit_stateseldefref1_fupd_v array_local_stateProg_env_11 -/
def array_local_stateProg_env_12 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefref1_fupd") recordtypeinit_stateseldefref1_fupd_v array_local_stateProg_env_11
/- HOL4: recordtypeinit_stateseldefref2_fupd_v =
  Closure (merge_env array_local_stateProg_env_12 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); App Opapp [Var (Short «v11»); Var (Short «v9»)]; Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypeinit_stateseldefref2_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_12 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_13 =
  write «recordtypeinit_stateseldefref2_fupd» recordtypeinit_stateseldefref2_fupd_v array_local_stateProg_env_12 -/
def array_local_stateProg_env_13 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefref2_fupd") recordtypeinit_stateseldefref2_fupd_v array_local_stateProg_env_12
/- HOL4: recordtypeinit_stateseldefrarray1_fupd_v =
  Closure (merge_env array_local_stateProg_env_13 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); Var (Short «v9»); App Opapp [Var (Short «v11»); Var (Short «v8»)]; Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypeinit_stateseldefrarray1_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_13 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_14 =
  write «recordtypeinit_stateseldefrarray1_fupd» recordtypeinit_stateseldefrarray1_fupd_v array_local_stateProg_env_13 -/
def array_local_stateProg_env_14 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefrarray1_fupd") recordtypeinit_stateseldefrarray1_fupd_v array_local_stateProg_env_13
/- HOL4: recordtypeinit_stateseldefrarray2_fupd_v =
  Closure (merge_env array_local_stateProg_env_14 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); App Opapp [Var (Short «v11»); Var (Short «v7»)];
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypeinit_stateseldefrarray2_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_14 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_15 =
  write «recordtypeinit_stateseldefrarray2_fupd» recordtypeinit_stateseldefrarray2_fupd_v array_local_stateProg_env_14 -/
def array_local_stateProg_env_15 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefrarray2_fupd") recordtypeinit_stateseldefrarray2_fupd_v array_local_stateProg_env_14
/- HOL4: recordtypeinit_stateseldeffarray1_fupd_v =
  Closure (merge_env array_local_stateProg_env_15 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               App Opapp [Var (Short «v11»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeinit_stateseldeffarray1_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_15 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_16 =
  write «recordtypeinit_stateseldeffarray1_fupd» recordtypeinit_stateseldeffarray1_fupd_v array_local_stateProg_env_15 -/
def array_local_stateProg_env_16 : sem_env v :=
  write (mlit "recordtypeinit_stateseldeffarray1_fupd") recordtypeinit_stateseldeffarray1_fupd_v array_local_stateProg_env_15
/- HOL4: recordtypeinit_stateseldeffarray2_fupd_v =
  Closure (merge_env array_local_stateProg_env_16 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               App Opapp [Var (Short «v11»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypeinit_stateseldeffarray2_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_16 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_17 =
  write «recordtypeinit_stateseldeffarray2_fupd» recordtypeinit_stateseldeffarray2_fupd_v array_local_stateProg_env_16 -/
def array_local_stateProg_env_17 : sem_env v :=
  write (mlit "recordtypeinit_stateseldeffarray2_fupd") recordtypeinit_stateseldeffarray2_fupd_v array_local_stateProg_env_16
/- HOL4: recordtypeinit_stateseldeffbarray_fupd_v =
  Closure (merge_env array_local_stateProg_env_17 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); App Opapp [Var (Short «v11»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypeinit_stateseldeffbarray_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_17 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_18 =
  write «recordtypeinit_stateseldeffbarray_fupd» recordtypeinit_stateseldeffbarray_fupd_v array_local_stateProg_env_17 -/
def array_local_stateProg_env_18 : sem_env v :=
  write (mlit "recordtypeinit_stateseldeffbarray_fupd") recordtypeinit_stateseldeffbarray_fupd_v array_local_stateProg_env_17
/- HOL4: recordtypeinit_stateseldefrbarray_fupd_v =
  Closure (merge_env array_local_stateProg_env_18 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v11»); Var (Short «v3»)]; Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypeinit_stateseldefrbarray_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_18 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_19 =
  write «recordtypeinit_stateseldefrbarray_fupd» recordtypeinit_stateseldefrbarray_fupd_v array_local_stateProg_env_18 -/
def array_local_stateProg_env_19 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefrbarray_fupd") recordtypeinit_stateseldefrbarray_fupd_v array_local_stateProg_env_18
/- HOL4: recordtypeinit_stateseldeffbits_fupd_v =
  Closure (merge_env array_local_stateProg_env_19 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v11»); Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def recordtypeinit_stateseldeffbits_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_19 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_20 =
  write «recordtypeinit_stateseldeffbits_fupd» recordtypeinit_stateseldeffbits_fupd_v array_local_stateProg_env_19 -/
def array_local_stateProg_env_20 : sem_env v :=
  write (mlit "recordtypeinit_stateseldeffbits_fupd") recordtypeinit_stateseldeffbits_fupd_v array_local_stateProg_env_19
/- HOL4: recordtypeinit_stateseldefrbits_fupd_v =
  Closure (merge_env array_local_stateProg_env_20 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypeinit_state»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v11»); Var (Short «v1»)]])])) -/
def recordtypeinit_stateseldefrbits_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_20 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v1"))]])]))
/- HOL4: array_local_stateProg_env_21 =
  write «recordtypeinit_stateseldefrbits_fupd» recordtypeinit_stateseldefrbits_fupd_v array_local_stateProg_env_20 -/
def array_local_stateProg_env_21 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefrbits_fupd") recordtypeinit_stateseldefrbits_fupd_v array_local_stateProg_env_20
/- HOL4: array_local_stateProg_env_22 =
  write_cons «Recordtypestate_refs» (10,TypeStamp «Recordtypestate_refs» 4 0) array_local_stateProg_env_21 -/
def array_local_stateProg_env_22 : sem_env v :=
  write_cons (mlit "Recordtypestate_refs") (10,TypeStamp (mlit "Recordtypestate_refs") 4 0) array_local_stateProg_env_21
/- HOL4: recordtypestate_refsseldefref1_v =
  Closure (merge_env array_local_stateProg_env_22 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v10»))]) -/
def recordtypestate_refsseldefref1_v : v :=
  Closure (merge_env array_local_stateProg_env_22 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v10")))])
/- HOL4: array_local_stateProg_env_23 =
  write «recordtypestate_refsseldefref1» recordtypestate_refsseldefref1_v array_local_stateProg_env_22 -/
def array_local_stateProg_env_23 : sem_env v :=
  write (mlit "recordtypestate_refsseldefref1") recordtypestate_refsseldefref1_v array_local_stateProg_env_22
/- HOL4: recordtypestate_refsseldefref2_v =
  Closure (merge_env array_local_stateProg_env_23 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v9»))]) -/
def recordtypestate_refsseldefref2_v : v :=
  Closure (merge_env array_local_stateProg_env_23 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v9")))])
/- HOL4: array_local_stateProg_env_24 =
  write «recordtypestate_refsseldefref2» recordtypestate_refsseldefref2_v array_local_stateProg_env_23 -/
def array_local_stateProg_env_24 : sem_env v :=
  write (mlit "recordtypestate_refsseldefref2") recordtypestate_refsseldefref2_v array_local_stateProg_env_23
/- HOL4: recordtypestate_refsseldefrarray1_v =
  Closure (merge_env array_local_stateProg_env_24 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v8»))]) -/
def recordtypestate_refsseldefrarray1_v : v :=
  Closure (merge_env array_local_stateProg_env_24 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v8")))])
/- HOL4: array_local_stateProg_env_25 =
  write «recordtypestate_refsseldefrarray1» recordtypestate_refsseldefrarray1_v array_local_stateProg_env_24 -/
def array_local_stateProg_env_25 : sem_env v :=
  write (mlit "recordtypestate_refsseldefrarray1") recordtypestate_refsseldefrarray1_v array_local_stateProg_env_24
/- HOL4: recordtypestate_refsseldefrarray2_v =
  Closure (merge_env array_local_stateProg_env_25 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v7»))]) -/
def recordtypestate_refsseldefrarray2_v : v :=
  Closure (merge_env array_local_stateProg_env_25 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v7")))])
/- HOL4: array_local_stateProg_env_26 =
  write «recordtypestate_refsseldefrarray2» recordtypestate_refsseldefrarray2_v array_local_stateProg_env_25 -/
def array_local_stateProg_env_26 : sem_env v :=
  write (mlit "recordtypestate_refsseldefrarray2") recordtypestate_refsseldefrarray2_v array_local_stateProg_env_25
/- HOL4: recordtypestate_refsseldeffarray1_v =
  Closure (merge_env array_local_stateProg_env_26 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v6»))]) -/
def recordtypestate_refsseldeffarray1_v : v :=
  Closure (merge_env array_local_stateProg_env_26 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v6")))])
/- HOL4: array_local_stateProg_env_27 =
  write «recordtypestate_refsseldeffarray1» recordtypestate_refsseldeffarray1_v array_local_stateProg_env_26 -/
def array_local_stateProg_env_27 : sem_env v :=
  write (mlit "recordtypestate_refsseldeffarray1") recordtypestate_refsseldeffarray1_v array_local_stateProg_env_26
/- HOL4: recordtypestate_refsseldeffarray2_v =
  Closure (merge_env array_local_stateProg_env_27 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v5»))]) -/
def recordtypestate_refsseldeffarray2_v : v :=
  Closure (merge_env array_local_stateProg_env_27 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v5")))])
/- HOL4: array_local_stateProg_env_28 =
  write «recordtypestate_refsseldeffarray2» recordtypestate_refsseldeffarray2_v array_local_stateProg_env_27 -/
def array_local_stateProg_env_28 : sem_env v :=
  write (mlit "recordtypestate_refsseldeffarray2") recordtypestate_refsseldeffarray2_v array_local_stateProg_env_27
/- HOL4: recordtypestate_refsseldeffbarray_v =
  Closure (merge_env array_local_stateProg_env_28 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v4»))]) -/
def recordtypestate_refsseldeffbarray_v : v :=
  Closure (merge_env array_local_stateProg_env_28 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v4")))])
/- HOL4: array_local_stateProg_env_29 =
  write «recordtypestate_refsseldeffbarray» recordtypestate_refsseldeffbarray_v array_local_stateProg_env_28 -/
def array_local_stateProg_env_29 : sem_env v :=
  write (mlit "recordtypestate_refsseldeffbarray") recordtypestate_refsseldeffbarray_v array_local_stateProg_env_28
/- HOL4: recordtypestate_refsseldefrbarray_v =
  Closure (merge_env array_local_stateProg_env_29 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v3»))]) -/
def recordtypestate_refsseldefrbarray_v : v :=
  Closure (merge_env array_local_stateProg_env_29 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v3")))])
/- HOL4: array_local_stateProg_env_30 =
  write «recordtypestate_refsseldefrbarray» recordtypestate_refsseldefrbarray_v array_local_stateProg_env_29 -/
def array_local_stateProg_env_30 : sem_env v :=
  write (mlit "recordtypestate_refsseldefrbarray") recordtypestate_refsseldefrbarray_v array_local_stateProg_env_29
/- HOL4: recordtypestate_refsseldeffbits_v =
  Closure (merge_env array_local_stateProg_env_30 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v2»))]) -/
def recordtypestate_refsseldeffbits_v : v :=
  Closure (merge_env array_local_stateProg_env_30 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: array_local_stateProg_env_31 =
  write «recordtypestate_refsseldeffbits» recordtypestate_refsseldeffbits_v array_local_stateProg_env_30 -/
def array_local_stateProg_env_31 : sem_env v :=
  write (mlit "recordtypestate_refsseldeffbits") recordtypestate_refsseldeffbits_v array_local_stateProg_env_30
/- HOL4: recordtypestate_refsseldefrbits_v =
  Closure (merge_env array_local_stateProg_env_31 init_env) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Short «Recordtypestate_refs»))
           [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
            Pvar «v1»],Var (Short «v1»))]) -/
def recordtypestate_refsseldefrbits_v : v :=
  Closure (merge_env array_local_stateProg_env_31 init_env) (mlit "v11") (ast.Mat (ast.Var (Short (mlit "v11"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: array_local_stateProg_env_32 =
  write «recordtypestate_refsseldefrbits» recordtypestate_refsseldefrbits_v array_local_stateProg_env_31 -/
def array_local_stateProg_env_32 : sem_env v :=
  write (mlit "recordtypestate_refsseldefrbits") recordtypestate_refsseldefrbits_v array_local_stateProg_env_31
/- HOL4: recordtypestate_refsseldefref1_fupd_v =
  Closure (merge_env array_local_stateProg_env_32 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [App Opapp [Var (Short «v11»); Var (Short «v10»)]; Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypestate_refsseldefref1_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_32 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_33 =
  write «recordtypestate_refsseldefref1_fupd» recordtypestate_refsseldefref1_fupd_v array_local_stateProg_env_32 -/
def array_local_stateProg_env_33 : sem_env v :=
  write (mlit "recordtypestate_refsseldefref1_fupd") recordtypestate_refsseldefref1_fupd_v array_local_stateProg_env_32
/- HOL4: recordtypestate_refsseldefref2_fupd_v =
  Closure (merge_env array_local_stateProg_env_33 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); App Opapp [Var (Short «v11»); Var (Short «v9»)]; Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypestate_refsseldefref2_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_33 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v9"))], ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_34 =
  write «recordtypestate_refsseldefref2_fupd» recordtypestate_refsseldefref2_fupd_v array_local_stateProg_env_33 -/
def array_local_stateProg_env_34 : sem_env v :=
  write (mlit "recordtypestate_refsseldefref2_fupd") recordtypestate_refsseldefref2_fupd_v array_local_stateProg_env_33
/- HOL4: recordtypestate_refsseldefrarray1_fupd_v =
  Closure (merge_env array_local_stateProg_env_34 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); Var (Short «v9»); App Opapp [Var (Short «v11»); Var (Short «v8»)]; Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypestate_refsseldefrarray1_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_34 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_35 =
  write «recordtypestate_refsseldefrarray1_fupd» recordtypestate_refsseldefrarray1_fupd_v array_local_stateProg_env_34 -/
def array_local_stateProg_env_35 : sem_env v :=
  write (mlit "recordtypestate_refsseldefrarray1_fupd") recordtypestate_refsseldefrarray1_fupd_v array_local_stateProg_env_34
/- HOL4: recordtypestate_refsseldefrarray2_fupd_v =
  Closure (merge_env array_local_stateProg_env_35 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); App Opapp [Var (Short «v11»); Var (Short «v7»)];
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypestate_refsseldefrarray2_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_35 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v7"))], ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_36 =
  write «recordtypestate_refsseldefrarray2_fupd» recordtypestate_refsseldefrarray2_fupd_v array_local_stateProg_env_35 -/
def array_local_stateProg_env_36 : sem_env v :=
  write (mlit "recordtypestate_refsseldefrarray2_fupd") recordtypestate_refsseldefrarray2_fupd_v array_local_stateProg_env_35
/- HOL4: recordtypestate_refsseldeffarray1_fupd_v =
  Closure (merge_env array_local_stateProg_env_36 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               App Opapp [Var (Short «v11»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypestate_refsseldeffarray1_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_36 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_37 =
  write «recordtypestate_refsseldeffarray1_fupd» recordtypestate_refsseldeffarray1_fupd_v array_local_stateProg_env_36 -/
def array_local_stateProg_env_37 : sem_env v :=
  write (mlit "recordtypestate_refsseldeffarray1_fupd") recordtypestate_refsseldeffarray1_fupd_v array_local_stateProg_env_36
/- HOL4: recordtypestate_refsseldeffarray2_fupd_v =
  Closure (merge_env array_local_stateProg_env_37 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               App Opapp [Var (Short «v11»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypestate_refsseldeffarray2_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_37 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_38 =
  write «recordtypestate_refsseldeffarray2_fupd» recordtypestate_refsseldeffarray2_fupd_v array_local_stateProg_env_37 -/
def array_local_stateProg_env_38 : sem_env v :=
  write (mlit "recordtypestate_refsseldeffarray2_fupd") recordtypestate_refsseldeffarray2_fupd_v array_local_stateProg_env_37
/- HOL4: recordtypestate_refsseldeffbarray_fupd_v =
  Closure (merge_env array_local_stateProg_env_38 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); App Opapp [Var (Short «v11»); Var (Short «v4»)]; Var (Short «v3»); Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypestate_refsseldeffbarray_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_38 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_39 =
  write «recordtypestate_refsseldeffbarray_fupd» recordtypestate_refsseldeffbarray_fupd_v array_local_stateProg_env_38 -/
def array_local_stateProg_env_39 : sem_env v :=
  write (mlit "recordtypestate_refsseldeffbarray_fupd") recordtypestate_refsseldeffbarray_fupd_v array_local_stateProg_env_38
/- HOL4: recordtypestate_refsseldefrbarray_fupd_v =
  Closure (merge_env array_local_stateProg_env_39 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v11»); Var (Short «v3»)]; Var (Short «v2»);
               Var (Short «v1»)])])) -/
def recordtypestate_refsseldefrbarray_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_39 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_40 =
  write «recordtypestate_refsseldefrbarray_fupd» recordtypestate_refsseldefrbarray_fupd_v array_local_stateProg_env_39 -/
def array_local_stateProg_env_40 : sem_env v :=
  write (mlit "recordtypestate_refsseldefrbarray_fupd") recordtypestate_refsseldefrbarray_fupd_v array_local_stateProg_env_39
/- HOL4: recordtypestate_refsseldeffbits_fupd_v =
  Closure (merge_env array_local_stateProg_env_40 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); App Opapp [Var (Short «v11»); Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def recordtypestate_refsseldeffbits_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_40 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v1"))])]))
/- HOL4: array_local_stateProg_env_41 =
  write «recordtypestate_refsseldeffbits_fupd» recordtypestate_refsseldeffbits_fupd_v array_local_stateProg_env_40 -/
def array_local_stateProg_env_41 : sem_env v :=
  write (mlit "recordtypestate_refsseldeffbits_fupd") recordtypestate_refsseldeffbits_fupd_v array_local_stateProg_env_40
/- HOL4: recordtypestate_refsseldefrbits_fupd_v =
  Closure (merge_env array_local_stateProg_env_41 init_env) «v11»
    (Fun «v12»
       (Mat (Var (Short «v12»))
          [(Pcon (SOME (Short «Recordtypestate_refs»))
              [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»;
               Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»))
              [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v11»); Var (Short «v1»)]])])) -/
def recordtypestate_refsseldefrbits_fupd_v : v :=
  Closure (merge_env array_local_stateProg_env_41 init_env) (mlit "v11") (ast.Fun (mlit "v12") (ast.Mat (ast.Var (Short (mlit "v12"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v10"), ast.Pvar (mlit "v9"), ast.Pvar (mlit "v8"), ast.Pvar (mlit "v7"), ast.Pvar (mlit "v6"), ast.Pvar (mlit "v5"), ast.Pvar (mlit "v4"), ast.Pvar (mlit "v3"), ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.Var (Short (mlit "v10")), ast.Var (Short (mlit "v9")), ast.Var (Short (mlit "v8")), ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3")), ast.Var (Short (mlit "v2")), ast.App Opapp [ast.Var (Short (mlit "v11")), ast.Var (Short (mlit "v1"))]])]))
/- HOL4: array_local_stateProg_env_42 =
  write «recordtypestate_refsseldefrbits_fupd» recordtypestate_refsseldefrbits_fupd_v array_local_stateProg_env_41 -/
def array_local_stateProg_env_42 : sem_env v :=
  write (mlit "recordtypestate_refsseldefrbits_fupd") recordtypestate_refsseldefrbits_fupd_v array_local_stateProg_env_41
/- HOL4: array_local_stateProg_env_43 =
  write_cons «M_failure» (1,TypeStamp «M_failure» 5 1)
    (write_cons «M_success» (1,TypeStamp «M_success» 5 0) array_local_stateProg_env_42) -/
def array_local_stateProg_env_43 : sem_env v :=
  write_cons (mlit "M_failure") (1,TypeStamp (mlit "M_failure") 5 1) (write_cons (mlit "M_success") (1,TypeStamp (mlit "M_success") 5 0) array_local_stateProg_env_42)
/- HOL4: fst_v =
  Closure (merge_env array_local_stateProg_env_43 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def fst_v : v :=
  Closure (merge_env array_local_stateProg_env_43 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: array_local_stateProg_env_44 = write «fst» fst_v array_local_stateProg_env_43 -/
def array_local_stateProg_env_44 : sem_env v :=
  write (mlit "fst") fst_v array_local_stateProg_env_43
/- HOL4: snd_v =
  Closure (merge_env array_local_stateProg_env_44 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def snd_v : v :=
  Closure (merge_env array_local_stateProg_env_44 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: array_local_stateProg_env_45 = write «snd» snd_v array_local_stateProg_env_44 -/
def array_local_stateProg_env_45 : sem_env v :=
  write (mlit "snd") snd_v array_local_stateProg_env_44
/- HOL4: run_test1_v =
  Closure (merge_env array_local_stateProg_env_45 init_env) «v2_x_»
    (Fun «v1_state_»
       (Let (SOME «fbits»)
          (App Aw8alloc
             [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
          (Let (SOME «fbarray»)
             (App Aw8alloc
                [App Opapp
                   [Var (Short «fst»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                 App Opapp
                   [Var (Short «snd»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
             (Let (SOME «farray2»)
                (App Aalloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray1»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2»)
                                  (App Opref
                                     [App Opapp [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                  (Let (SOME «ref1»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                     (Let (SOME «test1»)
                                        (Fun «v2»
                                           (Let (SOME «v1») (App Opderef [Var (Short «ref1»)])
                                              (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp [Var (Short «test1»); Var (Short «v2_x_»)]]) «M_failure»))))))))))))) -/
def run_test1_v : v :=
  Closure (merge_env array_local_stateProg_env_45 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test1")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "ref1"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test1")), ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_46 = write «run_test1» run_test1_v array_local_stateProg_env_45 -/
def array_local_stateProg_env_46 : sem_env v :=
  write (mlit "run_test1") run_test1_v array_local_stateProg_env_45
/- HOL4: crun_test1_v =
  Closure (merge_env array_local_stateProg_env_46 init_env) «v1_x_»
    (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
       (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
          (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
             (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                   (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                         (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                               (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «test1»)
                                     (Fun «v2»
                                        (Let (SOME «v1») (App Opderef [Var (Short «ref1»)])
                                           (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])))
                                     (handle_all
                                        (Con (SOME (Short «M_success»))
                                           [App Opapp [Var (Short «test1»); Var (Short «v1_x_»)]]) «M_failure»)))))))))))) -/
def crun_test1_v : v :=
  Closure (merge_env array_local_stateProg_env_46 init_env) (mlit "v1_x_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test1")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "ref1"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test1")), ast.Var (Short (mlit "v1_x_"))]]) (mlit "M_failure")))))))))))))
/- HOL4: array_local_stateProg_env_47 = write «crun_test1» crun_test1_v array_local_stateProg_env_46 -/
def array_local_stateProg_env_47 : sem_env v :=
  write (mlit "crun_test1") crun_test1_v array_local_stateProg_env_46
/- HOL4: run_test2_v =
  Closure (merge_env array_local_stateProg_env_47 init_env) «v2_x_»
    (Fun «v1_state_»
       (Let (SOME «fbits»)
          (App Aw8alloc
             [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
          (Let (SOME «fbarray»)
             (App Aw8alloc
                [App Opapp
                   [Var (Short «fst»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                 App Opapp
                   [Var (Short «snd»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
             (Let (SOME «farray2»)
                (App Aalloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray1»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2»)
                                  (App Opref
                                     [App Opapp [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                  (Let (SOME «ref1»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                     (Let (SOME «test2»)
                                        (Fun «v2»
                                           (Let (SOME «v1»)
                                              (App Asub [App Opderef [Var (Short «rarray1»)]; Var (Short «v2»)])
                                              (Var (Short «v1»))))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp [Var (Short «test2»); Var (Short «v2_x_»)]]) «M_failure»))))))))))))) -/
def run_test2_v : v :=
  Closure (merge_env array_local_stateProg_env_47 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test2")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test2")), ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_48 = write «run_test2» run_test2_v array_local_stateProg_env_47 -/
def array_local_stateProg_env_48 : sem_env v :=
  write (mlit "run_test2") run_test2_v array_local_stateProg_env_47
/- HOL4: crun_test2_v =
  Closure (merge_env array_local_stateProg_env_48 init_env) «v1_x_»
    (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
       (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
          (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
             (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                   (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                         (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                               (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «test2»)
                                     (Fun «v2»
                                        (Let (SOME «v1»)
                                           (App Asub [App Opderef [Var (Short «rarray1»)]; Var (Short «v2»)])
                                           (Var (Short «v1»))))
                                     (handle_all
                                        (Con (SOME (Short «M_success»))
                                           [App Opapp [Var (Short «test2»); Var (Short «v1_x_»)]]) «M_failure»)))))))))))) -/
def crun_test2_v : v :=
  Closure (merge_env array_local_stateProg_env_48 init_env) (mlit "v1_x_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test2")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test2")), ast.Var (Short (mlit "v1_x_"))]]) (mlit "M_failure")))))))))))))
/- HOL4: array_local_stateProg_env_49 = write «crun_test2» crun_test2_v array_local_stateProg_env_48 -/
def array_local_stateProg_env_49 : sem_env v :=
  write (mlit "crun_test2") crun_test2_v array_local_stateProg_env_48
/- HOL4: run_test3_v =
  Closure (merge_env array_local_stateProg_env_49 init_env) «v2_x_»
    (Fun «v1_state_»
       (Let (SOME «fbits»)
          (App Aw8alloc
             [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
          (Let (SOME «fbarray»)
             (App Aw8alloc
                [App Opapp
                   [Var (Short «fst»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                 App Opapp
                   [Var (Short «snd»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
             (Let (SOME «farray2»)
                (App Aalloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray1»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2»)
                                  (App Opref
                                     [App Opapp [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                  (Let (SOME «ref1»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                     (Let (SOME «test3»)
                                        (Fun «v2»
                                           (Let (SOME «v1») (App Asub [Var (Short «farray1»); Var (Short «v2»)])
                                              (Var (Short «v1»))))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp [Var (Short «test3»); Var (Short «v2_x_»)]]) «M_failure»))))))))))))) -/
def run_test3_v : v :=
  Closure (merge_env array_local_stateProg_env_49 init_env) (mlit "v2_x_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test3")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Asub [ast.Var (Short (mlit "farray1")), ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_50 = write «run_test3» run_test3_v array_local_stateProg_env_49 -/
def array_local_stateProg_env_50 : sem_env v :=
  write (mlit "run_test3") run_test3_v array_local_stateProg_env_49
/- HOL4: crun_test3_v =
  Closure (merge_env array_local_stateProg_env_50 init_env) «v1_x_»
    (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
       (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
          (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
             (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                   (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                         (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                               (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «test3»)
                                     (Fun «v2»
                                        (Let (SOME «v1») (App Asub [Var (Short «farray1»); Var (Short «v2»)])
                                           (Var (Short «v1»))))
                                     (handle_all
                                        (Con (SOME (Short «M_success»))
                                           [App Opapp [Var (Short «test3»); Var (Short «v1_x_»)]]) «M_failure»)))))))))))) -/
def crun_test3_v : v :=
  Closure (merge_env array_local_stateProg_env_50 init_env) (mlit "v1_x_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test3")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Asub [ast.Var (Short (mlit "farray1")), ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test3")), ast.Var (Short (mlit "v1_x_"))]]) (mlit "M_failure")))))))))))))
/- HOL4: array_local_stateProg_env_51 = write «crun_test3» crun_test3_v array_local_stateProg_env_50 -/
def array_local_stateProg_env_51 : sem_env v :=
  write (mlit "crun_test3") crun_test3_v array_local_stateProg_env_50
/- HOL4: run_test4_v =
  Closure (merge_env array_local_stateProg_env_51 init_env) «v3_n_»
    (Fun «v2_x_»
       (Fun «v1_state_»
          (Let (SOME «fbits»)
             (App Aw8alloc
                [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
             (Let (SOME «fbarray»)
                (App Aw8alloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray2»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                   (Let (SOME «farray1»)
                      (App Aalloc
                         [App Opapp
                            [Var (Short «fst»);
                             App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                          App Opapp
                            [Var (Short «snd»);
                             App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                      (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                            (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                                  (Let (SOME «ref2»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                     (Let (SOME «ref1»)
                                        (App Opref
                                           [App Opapp
                                              [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                        (Let (SOME «test4»)
                                           (Fun «v1»
                                              (Fun «v2»
                                                 (App Aupdate
                                                    [App Opderef [Var (Short «rarray1»)]; Var (Short «v1»);
                                                     Var (Short «v2»)])))
                                           (handle_all
                                              (Con (SOME (Short «M_success»))
                                                 [App Opapp
                                                    [App Opapp [Var (Short «test4»); Var (Short «v3_n_»)];
                                                     Var (Short «v2_x_»)]]) «M_failure»)))))))))))))) -/
def run_test4_v : v :=
  Closure (merge_env array_local_stateProg_env_51 init_env) (mlit "v3_n_") (ast.Fun (mlit "v2_x_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test4")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test4")), ast.Var (Short (mlit "v3_n_"))], ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure")))))))))))))))
/- HOL4: array_local_stateProg_env_52 = write «run_test4» run_test4_v array_local_stateProg_env_51 -/
def array_local_stateProg_env_52 : sem_env v :=
  write (mlit "run_test4") run_test4_v array_local_stateProg_env_51
/- HOL4: crun_test4_v =
  Closure (merge_env array_local_stateProg_env_52 init_env) «v2_n_»
    (Fun «v1_x_»
       (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
          (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
             (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
                (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                     (Let (SOME «test4»)
                                        (Fun «v1»
                                           (Fun «v2»
                                              (App Aupdate
                                                 [App Opderef [Var (Short «rarray1»)]; Var (Short «v1»);
                                                  Var (Short «v2»)])))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp
                                                 [App Opapp [Var (Short «test4»); Var (Short «v2_n_»)];
                                                  Var (Short «v1_x_»)]]) «M_failure»))))))))))))) -/
def crun_test4_v : v :=
  Closure (merge_env array_local_stateProg_env_52 init_env) (mlit "v2_n_") (ast.Fun (mlit "v1_x_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test4")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test4")), ast.Var (Short (mlit "v2_n_"))], ast.Var (Short (mlit "v1_x_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_53 = write «crun_test4» crun_test4_v array_local_stateProg_env_52 -/
def array_local_stateProg_env_53 : sem_env v :=
  write (mlit "crun_test4") crun_test4_v array_local_stateProg_env_52
/- HOL4: run_test5_v =
  Closure (merge_env array_local_stateProg_env_53 init_env) «v3_n_»
    (Fun «v2_x_»
       (Fun «v1_state_»
          (Let (SOME «fbits»)
             (App Aw8alloc
                [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
             (Let (SOME «fbarray»)
                (App Aw8alloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray2»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                   (Let (SOME «farray1»)
                      (App Aalloc
                         [App Opapp
                            [Var (Short «fst»);
                             App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                          App Opapp
                            [Var (Short «snd»);
                             App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                      (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                            (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                                  (Let (SOME «ref2»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                     (Let (SOME «ref1»)
                                        (App Opref
                                           [App Opapp
                                              [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                        (Let (SOME «test5»)
                                           (Fun «v1»
                                              (Fun «v2»
                                                 (App Aupdate
                                                    [Var (Short «farray1»); Var (Short «v1»); Var (Short «v2»)])))
                                           (handle_all
                                              (Con (SOME (Short «M_success»))
                                                 [App Opapp
                                                    [App Opapp [Var (Short «test5»); Var (Short «v3_n_»)];
                                                     Var (Short «v2_x_»)]]) «M_failure»)))))))))))))) -/
def run_test5_v : v :=
  Closure (merge_env array_local_stateProg_env_53 init_env) (mlit "v3_n_") (ast.Fun (mlit "v2_x_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test5")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App Aupdate [ast.Var (Short (mlit "farray1")), ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test5")), ast.Var (Short (mlit "v3_n_"))], ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure")))))))))))))))
/- HOL4: array_local_stateProg_env_54 = write «run_test5» run_test5_v array_local_stateProg_env_53 -/
def array_local_stateProg_env_54 : sem_env v :=
  write (mlit "run_test5") run_test5_v array_local_stateProg_env_53
/- HOL4: crun_test5_v =
  Closure (merge_env array_local_stateProg_env_54 init_env) «v2_n_»
    (Fun «v1_x_»
       (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
          (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
             (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
                (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                     (Let (SOME «test5»)
                                        (Fun «v1»
                                           (Fun «v2»
                                              (App Aupdate [Var (Short «farray1»); Var (Short «v1»); Var (Short «v2»)])))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp
                                                 [App Opapp [Var (Short «test5»); Var (Short «v2_n_»)];
                                                  Var (Short «v1_x_»)]]) «M_failure»))))))))))))) -/
def crun_test5_v : v :=
  Closure (merge_env array_local_stateProg_env_54 init_env) (mlit "v2_n_") (ast.Fun (mlit "v1_x_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test5")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App Aupdate [ast.Var (Short (mlit "farray1")), ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test5")), ast.Var (Short (mlit "v2_n_"))], ast.Var (Short (mlit "v1_x_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_55 = write «crun_test5» crun_test5_v array_local_stateProg_env_54 -/
def array_local_stateProg_env_55 : sem_env v :=
  write (mlit "crun_test5") crun_test5_v array_local_stateProg_env_54
/- HOL4: run_test6_v =
  Closure (merge_env array_local_stateProg_env_55 init_env) «v3_n_»
    (Fun «v2_x_»
       (Fun «v1_state_»
          (Let (SOME «fbits»)
             (App Aw8alloc
                [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
             (Let (SOME «fbarray»)
                (App Aw8alloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray2»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                   (Let (SOME «farray1»)
                      (App Aalloc
                         [App Opapp
                            [Var (Short «fst»);
                             App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                          App Opapp
                            [Var (Short «snd»);
                             App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                      (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                            (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                                  (Let (SOME «ref2»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                     (Let (SOME «ref1»)
                                        (App Opref
                                           [App Opapp
                                              [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                        (Let (SOME «test6»)
                                           (Fun «v1»
                                              (Fun «v2»
                                                 (App Opassign
                                                    [Var (Short «rarray1»);
                                                     App Aalloc [Var (Short «v1»); Var (Short «v2»)]])))
                                           (handle_all
                                              (Con (SOME (Short «M_success»))
                                                 [App Opapp
                                                    [App Opapp [Var (Short «test6»); Var (Short «v3_n_»)];
                                                     Var (Short «v2_x_»)]]) «M_failure»)))))))))))))) -/
def run_test6_v : v :=
  Closure (merge_env array_local_stateProg_env_55 init_env) (mlit "v3_n_") (ast.Fun (mlit "v2_x_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test6")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opassign [ast.Var (Short (mlit "rarray1")), ast.App Aalloc [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test6")), ast.Var (Short (mlit "v3_n_"))], ast.Var (Short (mlit "v2_x_"))]]) (mlit "M_failure")))))))))))))))
/- HOL4: array_local_stateProg_env_56 = write «run_test6» run_test6_v array_local_stateProg_env_55 -/
def array_local_stateProg_env_56 : sem_env v :=
  write (mlit "run_test6") run_test6_v array_local_stateProg_env_55
/- HOL4: crun_test6_v =
  Closure (merge_env array_local_stateProg_env_56 init_env) «v2_n_»
    (Fun «v1_x_»
       (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
          (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
             (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
                (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                     (Let (SOME «test6»)
                                        (Fun «v1»
                                           (Fun «v2»
                                              (App Opassign
                                                 [Var (Short «rarray1»);
                                                  App Aalloc [Var (Short «v1»); Var (Short «v2»)]])))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp
                                                 [App Opapp [Var (Short «test6»); Var (Short «v2_n_»)];
                                                  Var (Short «v1_x_»)]]) «M_failure»))))))))))))) -/
def crun_test6_v : v :=
  Closure (merge_env array_local_stateProg_env_56 init_env) (mlit "v2_n_") (ast.Fun (mlit "v1_x_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test6")) (ast.Fun (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opassign [ast.Var (Short (mlit "rarray1")), ast.App Aalloc [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "test6")), ast.Var (Short (mlit "v2_n_"))], ast.Var (Short (mlit "v1_x_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_57 = write «crun_test6» crun_test6_v array_local_stateProg_env_56 -/
def array_local_stateProg_env_57 : sem_env v :=
  write (mlit "crun_test6") crun_test6_v array_local_stateProg_env_56
/- HOL4: run_test7_v =
  Closure (merge_env array_local_stateProg_env_57 init_env) «v2_n_»
    (Fun «v1_state_»
       (Let (SOME «fbits»)
          (App Aw8alloc
             [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
          (Let (SOME «fbarray»)
             (App Aw8alloc
                [App Opapp
                   [Var (Short «fst»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                 App Opapp
                   [Var (Short «snd»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
             (Let (SOME «farray2»)
                (App Aalloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray1»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2»)
                                  (App Opref
                                     [App Opapp [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                  (Let (SOME «ref1»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                     (Let (SOME «test7»)
                                        (Fun «v3»
                                           (Let (SOME «v2») (App Aw8sub [Var (Short «fbarray»); Var (Short «v3»)])
                                              (Let (SOME «v1»)
                                                 (App Aw8update
                                                    [Var (Short «fbarray»); Var (Short «v3»);
                                                     App (Arith Add (WordT W8)) [Var (Short «v2»); Lit (Word8 1w)]])
                                                 (App Aw8length [Var (Short «fbarray»)]))))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp [Var (Short «test7»); Var (Short «v2_n_»)]]) «M_failure»))))))))))))) -/
def run_test7_v : v :=
  Closure (merge_env array_local_stateProg_env_57 init_env) (mlit "v2_n_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test7")) (ast.Fun (mlit "v3") (ast.Let (some (mlit "v2")) (ast.App Aw8sub [ast.Var (Short (mlit "fbarray")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Aw8update [ast.Var (Short (mlit "fbarray")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Add (WordT W8)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word8 (n2w 1))]]) (ast.App Aw8length [ast.Var (Short (mlit "fbarray"))])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test7")), ast.Var (Short (mlit "v2_n_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_58 = write «run_test7» run_test7_v array_local_stateProg_env_57 -/
def array_local_stateProg_env_58 : sem_env v :=
  write (mlit "run_test7") run_test7_v array_local_stateProg_env_57
/- HOL4: crun_test7_v =
  Closure (merge_env array_local_stateProg_env_58 init_env) «v1_n_»
    (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
       (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
          (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
             (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                   (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                         (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                               (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «test7»)
                                     (Fun «v3»
                                        (Let (SOME «v2») (App Aw8sub [Var (Short «fbarray»); Var (Short «v3»)])
                                           (Let (SOME «v1»)
                                              (App Aw8update
                                                 [Var (Short «fbarray»); Var (Short «v3»);
                                                  App (Arith Add (WordT W8)) [Var (Short «v2»); Lit (Word8 1w)]])
                                              (App Aw8length [Var (Short «fbarray»)]))))
                                     (handle_all
                                        (Con (SOME (Short «M_success»))
                                           [App Opapp [Var (Short «test7»); Var (Short «v1_n_»)]]) «M_failure»)))))))))))) -/
def crun_test7_v : v :=
  Closure (merge_env array_local_stateProg_env_58 init_env) (mlit "v1_n_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test7")) (ast.Fun (mlit "v3") (ast.Let (some (mlit "v2")) (ast.App Aw8sub [ast.Var (Short (mlit "fbarray")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Aw8update [ast.Var (Short (mlit "fbarray")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Add (WordT W8)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word8 (n2w 1))]]) (ast.App Aw8length [ast.Var (Short (mlit "fbarray"))])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test7")), ast.Var (Short (mlit "v1_n_"))]]) (mlit "M_failure")))))))))))))
/- HOL4: array_local_stateProg_env_59 = write «crun_test7» crun_test7_v array_local_stateProg_env_58 -/
def array_local_stateProg_env_59 : sem_env v :=
  write (mlit "crun_test7") crun_test7_v array_local_stateProg_env_58
/- HOL4: run_test8_v =
  Closure (merge_env array_local_stateProg_env_59 init_env) «v2_n_»
    (Fun «v1_state_»
       (Let (SOME «fbits»)
          (App Aw8alloc
             [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
          (Let (SOME «fbarray»)
             (App Aw8alloc
                [App Opapp
                   [Var (Short «fst»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                 App Opapp
                   [Var (Short «snd»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
             (Let (SOME «farray2»)
                (App Aalloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray1»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2»)
                                  (App Opref
                                     [App Opapp [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                  (Let (SOME «ref1»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                     (Let (SOME «test8»)
                                        (Fun «v4»
                                           (Let (SOME «v3»)
                                              (App Opassign
                                                 [Var (Short «rbarray»);
                                                  App Aw8alloc [Var (Short «v4»); Lit (Word8 0w)]])
                                              (Let (SOME «v2»)
                                                 (App Aw8sub [App Opderef [Var (Short «rbarray»)]; Lit (IntLit 0)])
                                                 (Let (SOME «v1»)
                                                    (App Aw8update
                                                       [App Opderef [Var (Short «rbarray»)]; Lit (IntLit 0);
                                                        App (Arith Add (WordT W8)) [Var (Short «v2»); Lit (Word8 1w)]])
                                                    (App Aw8length [App Opderef [Var (Short «rbarray»)]])))))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp [Var (Short «test8»); Var (Short «v2_n_»)]]) «M_failure»))))))))))))) -/
def run_test8_v : v :=
  Closure (merge_env array_local_stateProg_env_59 init_env) (mlit "v2_n_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test8")) (ast.Fun (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App Opassign [ast.Var (Short (mlit "rbarray")), ast.App Aw8alloc [ast.Var (Short (mlit "v4")), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "v2")) (ast.App Aw8sub [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "v1")) (ast.App Aw8update [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], ast.Lit (ast.IntLit 0), ast.App (ast.Arith ast.Add (WordT W8)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word8 (n2w 1))]]) (ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbarray"))]]))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test8")), ast.Var (Short (mlit "v2_n_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_60 = write «run_test8» run_test8_v array_local_stateProg_env_59 -/
def array_local_stateProg_env_60 : sem_env v :=
  write (mlit "run_test8") run_test8_v array_local_stateProg_env_59
/- HOL4: crun_test8_v =
  Closure (merge_env array_local_stateProg_env_60 init_env) «v1_n_»
    (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
       (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
          (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
             (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                   (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                         (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                               (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «test8»)
                                     (Fun «v4»
                                        (Let (SOME «v3»)
                                           (App Opassign
                                              [Var (Short «rbarray»); App Aw8alloc [Var (Short «v4»); Lit (Word8 0w)]])
                                           (Let (SOME «v2»)
                                              (App Aw8sub [App Opderef [Var (Short «rbarray»)]; Lit (IntLit 0)])
                                              (Let (SOME «v1»)
                                                 (App Aw8update
                                                    [App Opderef [Var (Short «rbarray»)]; Lit (IntLit 0);
                                                     App (Arith Add (WordT W8)) [Var (Short «v2»); Lit (Word8 1w)]])
                                                 (App Aw8length [App Opderef [Var (Short «rbarray»)]])))))
                                     (handle_all
                                        (Con (SOME (Short «M_success»))
                                           [App Opapp [Var (Short «test8»); Var (Short «v1_n_»)]]) «M_failure»)))))))))))) -/
def crun_test8_v : v :=
  Closure (merge_env array_local_stateProg_env_60 init_env) (mlit "v1_n_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test8")) (ast.Fun (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App Opassign [ast.Var (Short (mlit "rbarray")), ast.App Aw8alloc [ast.Var (Short (mlit "v4")), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "v2")) (ast.App Aw8sub [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "v1")) (ast.App Aw8update [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], ast.Lit (ast.IntLit 0), ast.App (ast.Arith ast.Add (WordT W8)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word8 (n2w 1))]]) (ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbarray"))]]))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test8")), ast.Var (Short (mlit "v1_n_"))]]) (mlit "M_failure")))))))))))))
/- HOL4: array_local_stateProg_env_61 = write «crun_test8» crun_test8_v array_local_stateProg_env_60 -/
def array_local_stateProg_env_61 : sem_env v :=
  write (mlit "crun_test8") crun_test8_v array_local_stateProg_env_60
/- HOL4: run_test9_v =
  Closure (merge_env array_local_stateProg_env_61 init_env) «v2_n_»
    (Fun «v1_state_»
       (Let (SOME «fbits»)
          (App Aw8alloc
             [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
          (Let (SOME «fbarray»)
             (App Aw8alloc
                [App Opapp
                   [Var (Short «fst»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                 App Opapp
                   [Var (Short «snd»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
             (Let (SOME «farray2»)
                (App Aalloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray1»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2»)
                                  (App Opref
                                     [App Opapp [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                  (Let (SOME «ref1»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                     (Let (SOME «test9»)
                                        (Fun «v3»
                                           (Let (SOME «v2») (App Aw8subBit [Var (Short «fbits»); Var (Short «v3»)])
                                              (Let (SOME «v1»)
                                                 (App Aw8updateBit
                                                    [Var (Short «fbits»); Var (Short «v3»);
                                                     App (Arith Not BoolT) [Var (Short «v2»)]])
                                                 (App (Arith Mul IntT)
                                                    [Lit (IntLit 8); App Aw8length [Var (Short «fbits»)]]))))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp [Var (Short «test9»); Var (Short «v2_n_»)]]) «M_failure»))))))))))))) -/
def run_test9_v : v :=
  Closure (merge_env array_local_stateProg_env_61 init_env) (mlit "v2_n_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test9")) (ast.Fun (mlit "v3") (ast.Let (some (mlit "v2")) (ast.App Aw8subBit [ast.Var (Short (mlit "fbits")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Aw8updateBit [ast.Var (Short (mlit "fbits")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v2"))]]) (ast.App (ast.Arith ast.Mul IntT) [ast.Lit (ast.IntLit 8), ast.App Aw8length [ast.Var (Short (mlit "fbits"))]])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test9")), ast.Var (Short (mlit "v2_n_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_62 = write «run_test9» run_test9_v array_local_stateProg_env_61 -/
def array_local_stateProg_env_62 : sem_env v :=
  write (mlit "run_test9") run_test9_v array_local_stateProg_env_61
/- HOL4: crun_test9_v =
  Closure (merge_env array_local_stateProg_env_62 init_env) «v1_n_»
    (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
       (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
          (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
             (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                   (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                         (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                               (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «test9»)
                                     (Fun «v3»
                                        (Let (SOME «v2») (App Aw8subBit [Var (Short «fbits»); Var (Short «v3»)])
                                           (Let (SOME «v1»)
                                              (App Aw8updateBit
                                                 [Var (Short «fbits»); Var (Short «v3»);
                                                  App (Arith Not BoolT) [Var (Short «v2»)]])
                                              (App (Arith Mul IntT)
                                                 [Lit (IntLit 8); App Aw8length [Var (Short «fbits»)]]))))
                                     (handle_all
                                        (Con (SOME (Short «M_success»))
                                           [App Opapp [Var (Short «test9»); Var (Short «v1_n_»)]]) «M_failure»)))))))))))) -/
def crun_test9_v : v :=
  Closure (merge_env array_local_stateProg_env_62 init_env) (mlit "v1_n_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test9")) (ast.Fun (mlit "v3") (ast.Let (some (mlit "v2")) (ast.App Aw8subBit [ast.Var (Short (mlit "fbits")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Aw8updateBit [ast.Var (Short (mlit "fbits")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v2"))]]) (ast.App (ast.Arith ast.Mul IntT) [ast.Lit (ast.IntLit 8), ast.App Aw8length [ast.Var (Short (mlit "fbits"))]])))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test9")), ast.Var (Short (mlit "v1_n_"))]]) (mlit "M_failure")))))))))))))
/- HOL4: array_local_stateProg_env_63 = write «crun_test9» crun_test9_v array_local_stateProg_env_62 -/
def array_local_stateProg_env_63 : sem_env v :=
  write (mlit "crun_test9") crun_test9_v array_local_stateProg_env_62
/- HOL4: run_test10_v =
  Closure (merge_env array_local_stateProg_env_63 init_env) «v2_n_»
    (Fun «v1_state_»
       (Let (SOME «fbits»)
          (App Aw8alloc
             [App Opapp [Var (Short «recordtypeinit_stateseldeffbits»); Var (Short «v1_state_»)]; Lit (Word8 0w)])
          (Let (SOME «fbarray»)
             (App Aw8alloc
                [App Opapp
                   [Var (Short «fst»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]];
                 App Opapp
                   [Var (Short «snd»);
                    App Opapp [Var (Short «recordtypeinit_stateseldeffbarray»); Var (Short «v1_state_»)]]])
             (Let (SOME «farray2»)
                (App Aalloc
                   [App Opapp
                      [Var (Short «fst»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]];
                    App Opapp
                      [Var (Short «snd»);
                       App Opapp [Var (Short «recordtypeinit_stateseldeffarray2»); Var (Short «v1_state_»)]]])
                (Let (SOME «farray1»)
                   (App Aalloc
                      [App Opapp
                         [Var (Short «fst»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]];
                       App Opapp
                         [Var (Short «snd»);
                          App Opapp [Var (Short «recordtypeinit_stateseldeffarray1»); Var (Short «v1_state_»)]]])
                   (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                         (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                               (Let (SOME «ref2»)
                                  (App Opref
                                     [App Opapp [Var (Short «recordtypeinit_stateseldefref2»); Var (Short «v1_state_»)]])
                                  (Let (SOME «ref1»)
                                     (App Opref
                                        [App Opapp
                                           [Var (Short «recordtypeinit_stateseldefref1»); Var (Short «v1_state_»)]])
                                     (Let (SOME «test10»)
                                        (Fun «v4»
                                           (Let (SOME «v3»)
                                              (App Opassign
                                                 [Var (Short «rbits»); App Aw8alloc [Var (Short «v4»); Lit (Word8 0w)]])
                                              (Let (SOME «v2»)
                                                 (App Aw8subBit [App Opderef [Var (Short «rbits»)]; Lit (IntLit 0)])
                                                 (Let (SOME «v1»)
                                                    (App Aw8updateBit
                                                       [App Opderef [Var (Short «rbits»)]; Lit (IntLit 0);
                                                        App (Arith Not BoolT) [Var (Short «v2»)]])
                                                    (App (Arith Mul IntT)
                                                       [Lit (IntLit 8);
                                                        App Aw8length [App Opderef [Var (Short «rbits»)]]])))))
                                        (handle_all
                                           (Con (SOME (Short «M_success»))
                                              [App Opapp [Var (Short «test10»); Var (Short «v2_n_»)]]) «M_failure»))))))))))))) -/
def run_test10_v : v :=
  Closure (merge_env array_local_stateProg_env_63 init_env) (mlit "v2_n_") (ast.Fun (mlit "v1_state_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbits")), ast.Var (Short (mlit "v1_state_"))], ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffbarray")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray2")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "fst")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]], ast.App Opapp [ast.Var (Short (mlit "snd")), ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldeffarray1")), ast.Var (Short (mlit "v1_state_"))]]]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref2")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.App Opapp [ast.Var (Short (mlit "recordtypeinit_stateseldefref1")), ast.Var (Short (mlit "v1_state_"))]]) (ast.Let (some (mlit "test10")) (ast.Fun (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App Opassign [ast.Var (Short (mlit "rbits")), ast.App Aw8alloc [ast.Var (Short (mlit "v4")), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "v2")) (ast.App Aw8subBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "v1")) (ast.App Aw8updateBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], ast.Lit (ast.IntLit 0), ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v2"))]]) (ast.App (ast.Arith ast.Mul IntT) [ast.Lit (ast.IntLit 8), ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbits"))]]]))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test10")), ast.Var (Short (mlit "v2_n_"))]]) (mlit "M_failure"))))))))))))))
/- HOL4: array_local_stateProg_env_64 = write «run_test10» run_test10_v array_local_stateProg_env_63 -/
def array_local_stateProg_env_64 : sem_env v :=
  write (mlit "run_test10") run_test10_v array_local_stateProg_env_63
/- HOL4: crun_test10_v =
  Closure (merge_env array_local_stateProg_env_64 init_env) «v1_n_»
    (Let (SOME «fbits») (App Aw8alloc [Lit (IntLit 2); Lit (Word8 0w)])
       (Let (SOME «fbarray») (App Aw8alloc [Lit (IntLit 12); Lit (Word8 0w)])
          (Let (SOME «farray2») (App Aalloc [Lit (IntLit 11); Lit (IntLit 0)])
             (Let (SOME «farray1») (App Aalloc [Lit (IntLit 10); Lit (IntLit 0)])
                (Let (SOME «rbits») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                   (Let (SOME «rbarray») (App Opref [App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]])
                      (Let (SOME «rarray2») (App Opref [App AallocEmpty [Con NONE []]])
                         (Let (SOME «rarray1») (App Opref [App AallocEmpty [Con NONE []]])
                            (Let (SOME «ref2») (App Opref [Lit (IntLit 0)])
                               (Let (SOME «ref1») (App Opref [Lit (IntLit 0)])
                                  (Let (SOME «test10»)
                                     (Fun «v4»
                                        (Let (SOME «v3»)
                                           (App Opassign
                                              [Var (Short «rbits»); App Aw8alloc [Var (Short «v4»); Lit (Word8 0w)]])
                                           (Let (SOME «v2»)
                                              (App Aw8subBit [App Opderef [Var (Short «rbits»)]; Lit (IntLit 0)])
                                              (Let (SOME «v1»)
                                                 (App Aw8updateBit
                                                    [App Opderef [Var (Short «rbits»)]; Lit (IntLit 0);
                                                     App (Arith Not BoolT) [Var (Short «v2»)]])
                                                 (App (Arith Mul IntT)
                                                    [Lit (IntLit 8); App Aw8length [App Opderef [Var (Short «rbits»)]]])))))
                                     (handle_all
                                        (Con (SOME (Short «M_success»))
                                           [App Opapp [Var (Short «test10»); Var (Short «v1_n_»)]]) «M_failure»)))))))))))) -/
def crun_test10_v : v :=
  Closure (merge_env array_local_stateProg_env_64 init_env) (mlit "v1_n_") (ast.Let (some (mlit "fbits")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 2), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "fbarray")) (ast.App Aw8alloc [ast.Lit (ast.IntLit 12), ast.Lit (ast.Word8 (n2w 0))]) (ast.Let (some (mlit "farray2")) (ast.App Aalloc [ast.Lit (ast.IntLit 11), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "farray1")) (ast.App Aalloc [ast.Lit (ast.IntLit 10), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "rbits")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rbarray")) (ast.App Opref [ast.App Aw8alloc [ast.Lit (ast.IntLit 0), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "rarray2")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "rarray1")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Let (some (mlit "ref2")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "ref1")) (ast.App Opref [ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "test10")) (ast.Fun (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App Opassign [ast.Var (Short (mlit "rbits")), ast.App Aw8alloc [ast.Var (Short (mlit "v4")), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "v2")) (ast.App Aw8subBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "v1")) (ast.App Aw8updateBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], ast.Lit (ast.IntLit 0), ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v2"))]]) (ast.App (ast.Arith ast.Mul IntT) [ast.Lit (ast.IntLit 8), ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbits"))]]]))))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.Var (Short (mlit "test10")), ast.Var (Short (mlit "v1_n_"))]]) (mlit "M_failure")))))))))))))
/- HOL4: array_local_stateProg_env_65 = write «crun_test10» crun_test10_v array_local_stateProg_env_64 -/
def array_local_stateProg_env_65 : sem_env v :=
  write (mlit "crun_test10") crun_test10_v array_local_stateProg_env_64
/- HOL4: ∀ffi po.
    array_local_stateProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_local_stateProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    array_local_stateProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_local_stateProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    array_local_stateProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_local_stateProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 4, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    array_local_stateProg_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_local_stateProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 5, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    array_local_stateProg_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_local_stateProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 5, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_snd_code : ast.exp
  temp_recordtypestate_refsseldefref2_fupd_code : ast.exp
  temp_recordtypestate_refsseldefref2_code : ast.exp
  temp_recordtypestate_refsseldefref1_fupd_code : ast.exp
  temp_recordtypestate_refsseldefref1_code : ast.exp
  temp_recordtypestate_refsseldefrbits_fupd_code : ast.exp
  temp_recordtypestate_refsseldefrbits_code : ast.exp
  temp_recordtypestate_refsseldefrbarray_fupd_code : ast.exp
  temp_recordtypestate_refsseldefrbarray_code : ast.exp
  temp_recordtypestate_refsseldefrarray2_fupd_code : ast.exp
  temp_recordtypestate_refsseldefrarray2_code : ast.exp
  temp_recordtypestate_refsseldefrarray1_fupd_code : ast.exp
  temp_recordtypestate_refsseldefrarray1_code : ast.exp
  temp_recordtypestate_refsseldeffbits_fupd_code : ast.exp
  temp_recordtypestate_refsseldeffbits_code : ast.exp
  temp_recordtypestate_refsseldeffbarray_fupd_code : ast.exp
  temp_recordtypestate_refsseldeffbarray_code : ast.exp
  temp_recordtypestate_refsseldeffarray2_fupd_code : ast.exp
  temp_recordtypestate_refsseldeffarray2_code : ast.exp
  temp_recordtypestate_refsseldeffarray1_fupd_code : ast.exp
  temp_recordtypestate_refsseldeffarray1_code : ast.exp
  temp_recordtypeinit_stateseldefref2_fupd_code : ast.exp
  temp_recordtypeinit_stateseldefref2_code : ast.exp
  temp_recordtypeinit_stateseldefref1_fupd_code : ast.exp
  temp_recordtypeinit_stateseldefref1_code : ast.exp
  temp_recordtypeinit_stateseldefrbits_fupd_code : ast.exp
  temp_recordtypeinit_stateseldefrbits_code : ast.exp
  temp_recordtypeinit_stateseldefrbarray_fupd_code : ast.exp
  temp_recordtypeinit_stateseldefrbarray_code : ast.exp
  temp_recordtypeinit_stateseldefrarray2_fupd_code : ast.exp
  temp_recordtypeinit_stateseldefrarray2_code : ast.exp
  temp_recordtypeinit_stateseldefrarray1_fupd_code : ast.exp
  temp_recordtypeinit_stateseldefrarray1_code : ast.exp
  temp_recordtypeinit_stateseldeffbits_fupd_code : ast.exp
  temp_recordtypeinit_stateseldeffbits_code : ast.exp
  temp_recordtypeinit_stateseldeffbarray_fupd_code : ast.exp
  temp_recordtypeinit_stateseldeffbarray_code : ast.exp
  temp_recordtypeinit_stateseldeffarray2_fupd_code : ast.exp
  temp_recordtypeinit_stateseldeffarray2_code : ast.exp
  temp_recordtypeinit_stateseldeffarray1_fupd_code : ast.exp
  temp_recordtypeinit_stateseldeffarray1_code : ast.exp
  temp_fst_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: array_local_stateProg$@temp____snd_code____ : exp -/
def temp_snd_code : ast.exp := temporaryCode.temp_snd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefref2_fupd_code____ : exp -/
def temp_recordtypestate_refsseldefref2_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefref2_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefref2_code____ : exp -/
def temp_recordtypestate_refsseldefref2_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefref2_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefref1_fupd_code____ : exp -/
def temp_recordtypestate_refsseldefref1_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefref1_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefref1_code____ : exp -/
def temp_recordtypestate_refsseldefref1_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefref1_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefrbits_fupd_code____ : exp -/
def temp_recordtypestate_refsseldefrbits_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefrbits_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefrbits_code____ : exp -/
def temp_recordtypestate_refsseldefrbits_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefrbits_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefrbarray_fupd_code____ : exp -/
def temp_recordtypestate_refsseldefrbarray_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefrbarray_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefrbarray_code____ : exp -/
def temp_recordtypestate_refsseldefrbarray_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefrbarray_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefrarray2_fupd_code____ : exp -/
def temp_recordtypestate_refsseldefrarray2_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefrarray2_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefrarray2_code____ : exp -/
def temp_recordtypestate_refsseldefrarray2_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefrarray2_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefrarray1_fupd_code____ : exp -/
def temp_recordtypestate_refsseldefrarray1_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefrarray1_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldefrarray1_code____ : exp -/
def temp_recordtypestate_refsseldefrarray1_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefrarray1_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldeffbits_fupd_code____ : exp -/
def temp_recordtypestate_refsseldeffbits_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldeffbits_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldeffbits_code____ : exp -/
def temp_recordtypestate_refsseldeffbits_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldeffbits_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldeffbarray_fupd_code____ : exp -/
def temp_recordtypestate_refsseldeffbarray_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldeffbarray_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldeffbarray_code____ : exp -/
def temp_recordtypestate_refsseldeffbarray_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldeffbarray_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldeffarray2_fupd_code____ : exp -/
def temp_recordtypestate_refsseldeffarray2_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldeffarray2_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldeffarray2_code____ : exp -/
def temp_recordtypestate_refsseldeffarray2_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldeffarray2_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldeffarray1_fupd_code____ : exp -/
def temp_recordtypestate_refsseldeffarray1_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldeffarray1_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypestate_refsseldeffarray1_code____ : exp -/
def temp_recordtypestate_refsseldeffarray1_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldeffarray1_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefref2_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldefref2_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefref2_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefref2_code____ : exp -/
def temp_recordtypeinit_stateseldefref2_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefref2_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefref1_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldefref1_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefref1_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefref1_code____ : exp -/
def temp_recordtypeinit_stateseldefref1_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefref1_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefrbits_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldefrbits_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefrbits_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefrbits_code____ : exp -/
def temp_recordtypeinit_stateseldefrbits_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefrbits_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefrbarray_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldefrbarray_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefrbarray_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefrbarray_code____ : exp -/
def temp_recordtypeinit_stateseldefrbarray_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefrbarray_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefrarray2_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldefrarray2_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefrarray2_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefrarray2_code____ : exp -/
def temp_recordtypeinit_stateseldefrarray2_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefrarray2_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefrarray1_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldefrarray1_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefrarray1_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldefrarray1_code____ : exp -/
def temp_recordtypeinit_stateseldefrarray1_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefrarray1_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldeffbits_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldeffbits_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldeffbits_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldeffbits_code____ : exp -/
def temp_recordtypeinit_stateseldeffbits_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldeffbits_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldeffbarray_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldeffbarray_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldeffbarray_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldeffbarray_code____ : exp -/
def temp_recordtypeinit_stateseldeffbarray_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldeffbarray_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldeffarray2_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldeffarray2_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldeffarray2_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldeffarray2_code____ : exp -/
def temp_recordtypeinit_stateseldeffarray2_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldeffarray2_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldeffarray1_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldeffarray1_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldeffarray1_fupd_code
/- HOL4: array_local_stateProg$@temp____recordtypeinit_stateseldeffarray1_code____ : exp -/
def temp_recordtypeinit_stateseldeffarray1_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldeffarray1_code
/- HOL4: array_local_stateProg$@temp____fst_code____ : exp -/
def temp_fst_code : ast.exp := temporaryCode.temp_fst_code
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with ref1 updated_by f = state_refs (f n) i l l0 l1 l2 l3 l4 l5 l6 -/
def state_refs.ref1_fupd (g : (Nat) → Nat) (s : state_refs) : state_refs := {s with ref1 := g s.ref1}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with ref2 updated_by f = state_refs n (f i) l l0 l1 l2 l3 l4 l5 l6 -/
def state_refs.ref2_fupd (g : (Int) → Int) (s : state_refs) : state_refs := {s with ref2 := g s.ref2}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with rarray1 updated_by f = state_refs n i (f l) l0 l1 l2 l3 l4 l5 l6 -/
def state_refs.rarray1_fupd (g : (List Nat) → List Nat) (s : state_refs) : state_refs := {s with rarray1 := g s.rarray1}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with rarray2 updated_by f = state_refs n i l (f l0) l1 l2 l3 l4 l5 l6 -/
def state_refs.rarray2_fupd (g : (List Int) → List Int) (s : state_refs) : state_refs := {s with rarray2 := g s.rarray2}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with farray1 updated_by f = state_refs n i l l0 (f l1) l2 l3 l4 l5 l6 -/
def state_refs.farray1_fupd (g : (List Nat) → List Nat) (s : state_refs) : state_refs := {s with farray1 := g s.farray1}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with farray2 updated_by f = state_refs n i l l0 l1 (f l2) l3 l4 l5 l6 -/
def state_refs.farray2_fupd (g : (List Int) → List Int) (s : state_refs) : state_refs := {s with farray2 := g s.farray2}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with fbarray updated_by f = state_refs n i l l0 l1 l2 (f l3) l4 l5 l6 -/
def state_refs.fbarray_fupd (g : (List word8) → List word8) (s : state_refs) : state_refs := {s with fbarray := g s.fbarray}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with rbarray updated_by f = state_refs n i l l0 l1 l2 l3 (f l4) l5 l6 -/
def state_refs.rbarray_fupd (g : (List word8) → List word8) (s : state_refs) : state_refs := {s with rbarray := g s.rbarray}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with fbits updated_by f = state_refs n i l l0 l1 l2 l3 l4 (f l5) l6 -/
def state_refs.fbits_fupd (g : (List Prop) → List Prop) (s : state_refs) : state_refs := {s with fbits := g s.fbits}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_refs n i l l0 l1 l2 l3 l4 l5 l6 with rbits updated_by f = state_refs n i l l0 l1 l2 l3 l4 l5 (f l6) -/
def state_refs.rbits_fupd (g : (List Prop) → List Prop) (s : state_refs) : state_refs := {s with rbits := g s.rbits}
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 f.
    state_refs_CASE (state_refs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) f = f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 -/
def state_refs_CASE {ρ : Type} (z : state_refs) (h0 : (Nat) → (Int) → (List Nat) → (List Int) → (List Nat) → (List Int) → (List word8) → (List word8) → (List Prop) → (List Prop) → ρ) : ρ :=
  match z with
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => h0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9.
    state_refs_size (state_refs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) =
    1 +
    (a0 +
     (list_size (λx. x) a2 +
      (list_size (λv. 0) a3 +
       (list_size (λx. x) a4 +
        (list_size (λv. 0) a5 +
         (list_size w2n a6 + (list_size w2n a7 + (list_size bool_size a8 + list_size bool_size a9)))))))) -/
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9.
    state_refs_size (state_refs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) =
    1 +
    (a0 +
     (list_size (λx. x) a2 +
      (list_size (λv. 0) a3 +
       (list_size (λx. x) a4 +
        (list_size (λv. 0) a5 +
         (list_size w2n a6 + (list_size w2n a7 + (list_size bool_size a8 + list_size bool_size a9)))))))) -/
def state_refs_size : state_refs → Nat
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => 1 + (x0 + (list_size (fun x => x) x2 + (list_size (fun _ => 0) x3 + (list_size (fun x => x) x4 + (list_size (fun _ => 0) x5 + (list_size w2n x6 + (list_size w2n x7 + (list_size bool_size x8 + list_size bool_size x9))))))))
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
private structure state_refsBij where
  abs : ((Nat) × (Int) × (List Nat) × (List Int) × (List Nat) × (List Int) × (List word8) × (List word8) × (List Prop) × (List Prop)) → state_refs
  rep : state_refs → ((Nat) × (Int) × (List Nat) × (List Int) × (List Nat) × (List Int) × (List word8) × (List word8) × (List Prop) × (List Prop))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_refsFrom : ((Nat) × (Int) × (List Nat) × (List Int) × (List Nat) × (List Int) × (List word8) × (List word8) × (List Prop) × (List Prop)) → state_refs
  | (x0,x1,x2,x3,x4,x5,x6,x7,x8,x9) => .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
private def state_refsTo : state_refs → ((Nat) × (Int) × (List Nat) × (List Int) × (List Nat) × (List Int) × (List word8) × (List word8) × (List Prop) × (List Prop))
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0,x1,x2,x3,x4,x5,x6,x7,x8,x9)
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
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with ref1 updated_by f = init_state (f n) i l l0 p p0 p1 l1 n0 l2 -/
def init_state.ref1_fupd (g : (Nat) → Nat) (s : init_state) : init_state := {s with ref1 := g s.ref1}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with ref2 updated_by f = init_state n (f i) l l0 p p0 p1 l1 n0 l2 -/
def init_state.ref2_fupd (g : (Int) → Int) (s : init_state) : init_state := {s with ref2 := g s.ref2}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with rarray1 updated_by f = init_state n i (f l) l0 p p0 p1 l1 n0 l2 -/
def init_state.rarray1_fupd (g : (List Nat) → List Nat) (s : init_state) : init_state := {s with rarray1 := g s.rarray1}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with rarray2 updated_by f = init_state n i l (f l0) p p0 p1 l1 n0 l2 -/
def init_state.rarray2_fupd (g : (List Int) → List Int) (s : init_state) : init_state := {s with rarray2 := g s.rarray2}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with farray1 updated_by f = init_state n i l l0 (f p) p0 p1 l1 n0 l2 -/
def init_state.farray1_fupd (g : (Nat × Nat) → Nat × Nat) (s : init_state) : init_state := {s with farray1 := g s.farray1}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with farray2 updated_by f = init_state n i l l0 p (f p0) p1 l1 n0 l2 -/
def init_state.farray2_fupd (g : (Nat × Int) → Nat × Int) (s : init_state) : init_state := {s with farray2 := g s.farray2}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with fbarray updated_by f = init_state n i l l0 p p0 (f p1) l1 n0 l2 -/
def init_state.fbarray_fupd (g : (Nat × word8) → Nat × word8) (s : init_state) : init_state := {s with fbarray := g s.fbarray}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with rbarray updated_by f = init_state n i l l0 p p0 p1 (f l1) n0 l2 -/
def init_state.rbarray_fupd (g : (List word8) → List word8) (s : init_state) : init_state := {s with rbarray := g s.rbarray}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with fbits updated_by f = init_state n i l l0 p p0 p1 l1 (f n0) l2 -/
def init_state.fbits_fupd (g : (Nat) → Nat) (s : init_state) : init_state := {s with fbits := g s.fbits}
/- HOL4: ∀f n i l l0 p p0 p1 l1 n0 l2.
    init_state n i l l0 p p0 p1 l1 n0 l2 with rbits updated_by f = init_state n i l l0 p p0 p1 l1 n0 (f l2) -/
def init_state.rbits_fupd (g : (List Prop) → List Prop) (s : init_state) : init_state := {s with rbits := g s.rbits}
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 f.
    init_state_CASE (init_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) f = f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 -/
def init_state_CASE {ρ : Type} (z : init_state) (h0 : (Nat) → (Int) → (List Nat) → (List Int) → (Nat × Nat) → (Nat × Int) → (Nat × word8) → (List word8) → (Nat) → (List Prop) → ρ) : ρ :=
  match z with
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => h0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9.
    init_state_size (init_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) =
    1 +
    (a0 +
     (list_size (λx. x) a2 +
      (list_size (λv. 0) a3 +
       (pair_size (λx. x) (λx. x) a4 +
        (pair_size (λx. x) (λv. 0) a5 + (pair_size (λx. x) w2n a6 + (list_size w2n a7 + (a8 + list_size bool_size a9)))))))) -/
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9.
    init_state_size (init_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) =
    1 +
    (a0 +
     (list_size (λx. x) a2 +
      (list_size (λv. 0) a3 +
       (pair_size (λx. x) (λx. x) a4 +
        (pair_size (λx. x) (λv. 0) a5 + (pair_size (λx. x) w2n a6 + (list_size w2n a7 + (a8 + list_size bool_size a9)))))))) -/
def init_state_size : init_state → Nat
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => 1 + (x0 + (list_size (fun x => x) x2 + (list_size (fun _ => 0) x3 + (pair_size (fun x => x) (fun x => x) x4 + (pair_size (fun x => x) (fun _ => 0) x5 + (pair_size (fun x => x) w2n x6 + (list_size w2n x7 + (x8 + list_size bool_size x9))))))))
/- HOL4: (∀a. init_state_ABS (init_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ init_state_REP (init_state_ABS r) = r -/
private structure init_stateBij where
  abs : ((Nat) × (Int) × (List Nat) × (List Int) × (Nat × Nat) × (Nat × Int) × (Nat × word8) × (List word8) × (Nat) × (List Prop)) → init_state
  rep : init_state → ((Nat) × (Int) × (List Nat) × (List Int) × (Nat × Nat) × (Nat × Int) × (Nat × word8) × (List word8) × (Nat) × (List Prop))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def init_stateFrom : ((Nat) × (Int) × (List Nat) × (List Int) × (Nat × Nat) × (Nat × Int) × (Nat × word8) × (List word8) × (Nat) × (List Prop)) → init_state
  | (x0,x1,x2,x3,x4,x5,x6,x7,x8,x9) => .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
private def init_stateTo : init_state → ((Nat) × (Int) × (List Nat) × (List Int) × (Nat × Nat) × (Nat × Int) × (Nat × word8) × (List word8) × (Nat) × (List Prop))
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0,x1,x2,x3,x4,x5,x6,x7,x8,x9)
private def init_stateChoice : init_stateBij  :=
  Classical.choice ⟨⟨init_stateFrom, init_stateTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. init_state_ABS (init_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ init_state_REP (init_state_ABS r) = r -/
def init_state_ABS := (init_stateChoice ).abs
/- HOL4: (∀a. init_state_ABS (init_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ init_state_REP (init_state_ABS r) = r -/
def init_state_REP := (init_stateChoice ).rep
/- HOL4: init_state_CONS = init_state_ABS -/
/- HOL4: init_state_CONS = init_state_ABS -/
def init_state_CONS := (init_stateChoice ).abs

/- HOL4: Overload failwith = ``raise_Fail`` -/
abbrev failwith : string → M state_refs β state_exn := raise_Fail

end array_local_stateProg
