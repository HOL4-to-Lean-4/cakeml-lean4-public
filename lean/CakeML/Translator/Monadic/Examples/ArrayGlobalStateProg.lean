import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace array_global_stateProg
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
  state_references = <|
                   ref1 : num ;
                   ref2 : int;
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
structure state_references where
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
/- HOL4: Datatype:
  state_exn = Fail string | Subscript
End -/
inductive state_exn where
  | Fail : string → state_exn
  | Subscript : state_exn
  deriving Nonempty
export state_exn (Fail Subscript)
/- HOL4: ∀e1. failwith e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail (x0 : string) : M state_references β state_exn := fun s => (M_failure (Fail x0),s)
/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => f e1 state
       | (M_failure Subscript,state) => (M_failure Subscript,state)) -/
def handle_Fail (x : M state_references β state_exn) (f : string → M state_references β state_exn) : M state_references β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail x0),t) => f x0 t
  | r => r
/- HOL4: raise_Subscript = (λstate. (M_failure Subscript,state)) -/
def raise_Subscript  : M state_references β state_exn := fun s => (M_failure (Subscript ),s)
/- HOL4: ∀x f.
    handle_Subscript x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => (M_failure (Fail e1),state)
       | (M_failure Subscript,state) => f state) -/
def handle_Subscript (x : M state_references β state_exn) (f : M state_references β state_exn) : M state_references β state_exn := fun s =>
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
/- HOL4: get_ref1 = (λstate. (M_success state.ref1,state)) -/
def get_ref1 : M state_references (Nat) γ := fun s => (M_success s.ref1,s)
/- HOL4: ∀x. set_ref1 x = (λstate. (M_success (),state with ref1 := x)) -/
def set_ref1 (x : Nat) : M state_references Unit γ := fun s => (M_success (),{s with ref1 := x})
/- HOL4: ref_init_ref1 = 36 -/
def ref_init_ref1 : Nat := 36
/- HOL4: NUM ref_init_ref1 ref_init_ref1_v -/
def ref_init_ref1_v := NUM_v ref_init_ref1
/- HOL4: ∀po. ref_init_ref1_refs po = [] -/
def ref_init_ref1_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_ref1Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_ref1_po -/
def ref_init_ref1_po := (Classical.choice (inferInstance : Nonempty ref_init_ref1Oracle)).fn
/- HOL4: get_ref2 = (λstate. (M_success state.ref2,state)) -/
def get_ref2 : M state_references (Int) γ := fun s => (M_success s.ref2,s)
/- HOL4: ∀x. set_ref2 x = (λstate. (M_success (),state with ref2 := x)) -/
def set_ref2 (x : Int) : M state_references Unit γ := fun s => (M_success (),{s with ref2 := x})
/- HOL4: ref_init_ref2 = 42 -/
def ref_init_ref2 : Int := 42
/- HOL4: INT ref_init_ref2 ref_init_ref2_v -/
def ref_init_ref2_v := INT_v ref_init_ref2
/- HOL4: ∀po. ref_init_ref2_refs po = [] -/
def ref_init_ref2_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure ref_init_ref2Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: ref_init_ref2_po -/
def ref_init_ref2_po := (Classical.choice (inferInstance : Nonempty ref_init_ref2Oracle)).fn
/- HOL4: get_rarray1 = (λstate. (M_success state.rarray1,state)) -/
def get_rarray1 : M state_references (List Nat) γ := fun s => (M_success s.rarray1,s)
/- HOL4: ∀x. set_rarray1 x = (λstate. (M_success (),state with rarray1 := x)) -/
def set_rarray1 (x : List Nat) : M state_references Unit γ := fun s => (M_success (),{s with rarray1 := x})
/- HOL4: rarray1_length = Marray_length (λstate. state.rarray1) -/
def rarray1_length : M state_references Nat γ := Marray_length state_references.rarray1
/- HOL4: rarray1_sub = Marray_sub (λstate. state.rarray1) Subscript -/
def rarray1_sub : Nat → M state_references Nat state_exn := Marray_sub state_references.rarray1 Subscript
/- HOL4: update_rarray1 = Marray_update (λstate. state.rarray1) (λx state. state with rarray1 := x) Subscript -/
def update_rarray1 := Marray_update state_references.rarray1 (fun x (s : state_references) => {s with rarray1 := x}) Subscript
/- HOL4: alloc_rarray1 = Marray_alloc (λx state. state with rarray1 := x) -/
def alloc_rarray1 (n : Nat) (x : Nat) : M state_references Unit γ := Marray_alloc (fun x (s : state_references) => {s with rarray1 := x}) n x
/- HOL4: rarray_init_rarray1 = [] -/
def rarray_init_rarray1 : List Nat := []
/- HOL4: rarray_init_rarray1_v = [] -/
def rarray_init_rarray1_v : List v := []
/- HOL4: get_rarray2 = (λstate. (M_success state.rarray2,state)) -/
def get_rarray2 : M state_references (List Int) γ := fun s => (M_success s.rarray2,s)
/- HOL4: ∀x. set_rarray2 x = (λstate. (M_success (),state with rarray2 := x)) -/
def set_rarray2 (x : List Int) : M state_references Unit γ := fun s => (M_success (),{s with rarray2 := x})
/- HOL4: rarray2_length = Marray_length (λstate. state.rarray2) -/
def rarray2_length : M state_references Nat γ := Marray_length state_references.rarray2
/- HOL4: rarray2_sub = Marray_sub (λstate. state.rarray2) Subscript -/
def rarray2_sub : Nat → M state_references Int state_exn := Marray_sub state_references.rarray2 Subscript
/- HOL4: update_rarray2 = Marray_update (λstate. state.rarray2) (λx state. state with rarray2 := x) Subscript -/
def update_rarray2 := Marray_update state_references.rarray2 (fun x (s : state_references) => {s with rarray2 := x}) Subscript
/- HOL4: alloc_rarray2 = Marray_alloc (λx state. state with rarray2 := x) -/
def alloc_rarray2 (n : Nat) (x : Int) : M state_references Unit γ := Marray_alloc (fun x (s : state_references) => {s with rarray2 := x}) n x
/- HOL4: rarray_init_rarray2 = [] -/
def rarray_init_rarray2 : List Int := []
/- HOL4: rarray_init_rarray2_v = [] -/
def rarray_init_rarray2_v : List v := []
/- HOL4: get_farray1 = (λstate. (M_success state.farray1,state)) -/
def get_farray1 : M state_references (List Nat) γ := fun s => (M_success s.farray1,s)
/- HOL4: ∀x. set_farray1 x = (λstate. (M_success (),state with farray1 := x)) -/
def set_farray1 (x : List Nat) : M state_references Unit γ := fun s => (M_success (),{s with farray1 := x})
/- HOL4: farray1_length = Marray_length (λstate. state.farray1) -/
def farray1_length : M state_references Nat γ := Marray_length state_references.farray1
/- HOL4: farray1_sub = Marray_sub (λstate. state.farray1) Subscript -/
def farray1_sub : Nat → M state_references Nat state_exn := Marray_sub state_references.farray1 Subscript
/- HOL4: update_farray1 = Marray_update (λstate. state.farray1) (λx state. state with farray1 := x) Subscript -/
def update_farray1 := Marray_update state_references.farray1 (fun x (s : state_references) => {s with farray1 := x}) Subscript
/- HOL4: farray_init_farray1 = 0 -/
def farray_init_farray1 : Nat := 0
/- HOL4: NUM farray_init_farray1 farray_init_farray1_v -/
def farray_init_farray1_v := NUM_v farray_init_farray1
/- HOL4: ∀po. farray_init_farray1_refs po = [] -/
def farray_init_farray1_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure farray_init_farray1Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: farray_init_farray1_po -/
def farray_init_farray1_po := (Classical.choice (inferInstance : Nonempty farray_init_farray1Oracle)).fn
/- HOL4: get_farray2 = (λstate. (M_success state.farray2,state)) -/
def get_farray2 : M state_references (List Int) γ := fun s => (M_success s.farray2,s)
/- HOL4: ∀x. set_farray2 x = (λstate. (M_success (),state with farray2 := x)) -/
def set_farray2 (x : List Int) : M state_references Unit γ := fun s => (M_success (),{s with farray2 := x})
/- HOL4: farray2_length = Marray_length (λstate. state.farray2) -/
def farray2_length : M state_references Nat γ := Marray_length state_references.farray2
/- HOL4: farray2_sub = Marray_sub (λstate. state.farray2) Subscript -/
def farray2_sub : Nat → M state_references Int state_exn := Marray_sub state_references.farray2 Subscript
/- HOL4: update_farray2 = Marray_update (λstate. state.farray2) (λx state. state with farray2 := x) Subscript -/
def update_farray2 := Marray_update state_references.farray2 (fun x (s : state_references) => {s with farray2 := x}) Subscript
/- HOL4: farray_init_farray2 = 0 -/
def farray_init_farray2 : Int := 0
/- HOL4: INT farray_init_farray2 farray_init_farray2_v -/
def farray_init_farray2_v := INT_v farray_init_farray2
/- HOL4: ∀po. farray_init_farray2_refs po = [] -/
def farray_init_farray2_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure farray_init_farray2Oracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: farray_init_farray2_po -/
def farray_init_farray2_po := (Classical.choice (inferInstance : Nonempty farray_init_farray2Oracle)).fn
/- HOL4: get_fbarray = (λstate. (M_success state.fbarray,state)) -/
def get_fbarray : M state_references (List word8) γ := fun s => (M_success s.fbarray,s)
/- HOL4: ∀x. set_fbarray x = (λstate. (M_success (),state with fbarray := x)) -/
def set_fbarray (x : List word8) : M state_references Unit γ := fun s => (M_success (),{s with fbarray := x})
/- HOL4: fbarray_length = Marray_length (λstate. state.fbarray) -/
def fbarray_length : M state_references Nat γ := Marray_length state_references.fbarray
/- HOL4: fbarray_sub = Marray_sub (λstate. state.fbarray) Subscript -/
def fbarray_sub : Nat → M state_references word8 state_exn := Marray_sub state_references.fbarray Subscript
/- HOL4: update_fbarray = Marray_update (λstate. state.fbarray) (λx state. state with fbarray := x) Subscript -/
def update_fbarray := Marray_update state_references.fbarray (fun x (s : state_references) => {s with fbarray := x}) Subscript
/- HOL4: farray_init_fbarray = 0w -/
def farray_init_fbarray : word8 := n2w 0
/- HOL4: WORD8 farray_init_fbarray farray_init_fbarray_v -/
def farray_init_fbarray_v := WORD_v farray_init_fbarray
/- HOL4: ∀po. farray_init_fbarray_refs po = [] -/
def farray_init_fbarray_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure farray_init_fbarrayOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: farray_init_fbarray_po -/
def farray_init_fbarray_po := (Classical.choice (inferInstance : Nonempty farray_init_fbarrayOracle)).fn
/- HOL4: get_rbarray = (λstate. (M_success state.rbarray,state)) -/
def get_rbarray : M state_references (List word8) γ := fun s => (M_success s.rbarray,s)
/- HOL4: ∀x. set_rbarray x = (λstate. (M_success (),state with rbarray := x)) -/
def set_rbarray (x : List word8) : M state_references Unit γ := fun s => (M_success (),{s with rbarray := x})
/- HOL4: rbarray_length = Marray_length (λstate. state.rbarray) -/
def rbarray_length : M state_references Nat γ := Marray_length state_references.rbarray
/- HOL4: rbarray_sub = Marray_sub (λstate. state.rbarray) Subscript -/
def rbarray_sub : Nat → M state_references word8 state_exn := Marray_sub state_references.rbarray Subscript
/- HOL4: update_rbarray = Marray_update (λstate. state.rbarray) (λx state. state with rbarray := x) Subscript -/
def update_rbarray := Marray_update state_references.rbarray (fun x (s : state_references) => {s with rbarray := x}) Subscript
/- HOL4: alloc_rbarray = Marray_alloc (λx state. state with rbarray := x) -/
def alloc_rbarray (n : Nat) (x : word8) : M state_references Unit γ := Marray_alloc (fun x (s : state_references) => {s with rbarray := x}) n x
/- HOL4: rarray_init_rbarray = [] -/
def rarray_init_rbarray : List word8 := []
/- HOL4: rarray_init_rbarray_v = [] -/
def rarray_init_rbarray_v : List word8 := []
/- HOL4: get_fbits = (λstate. (M_success state.fbits,state)) -/
def get_fbits : M state_references (List Prop) γ := fun s => (M_success s.fbits,s)
/- HOL4: ∀x. set_fbits x = (λstate. (M_success (),state with fbits := x)) -/
def set_fbits (x : List Prop) : M state_references Unit γ := fun s => (M_success (),{s with fbits := x})
/- HOL4: fbits_length = Marray_length (λstate. state.fbits) -/
def fbits_length : M state_references Nat γ := Marray_length state_references.fbits
/- HOL4: fbits_sub = Marray_sub (λstate. state.fbits) Subscript -/
def fbits_sub : Nat → M state_references Prop state_exn := Marray_sub state_references.fbits Subscript
/- HOL4: update_fbits = Marray_update (λstate. state.fbits) (λx state. state with fbits := x) Subscript -/
def update_fbits := Marray_update state_references.fbits (fun x (s : state_references) => {s with fbits := x}) Subscript
/- HOL4: farray_init_fbits ⇔ F -/
def farray_init_fbits : Prop := False
/- HOL4: BOOL farray_init_fbits farray_init_fbits_v -/
def farray_init_fbits_v := BOOL_v farray_init_fbits
/- HOL4: ∀po. farray_init_fbits_refs po = [] -/
def farray_init_fbits_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure farray_init_fbitsOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: farray_init_fbits_po -/
def farray_init_fbits_po := (Classical.choice (inferInstance : Nonempty farray_init_fbitsOracle)).fn
/- HOL4: get_rbits = (λstate. (M_success state.rbits,state)) -/
def get_rbits : M state_references (List Prop) γ := fun s => (M_success s.rbits,s)
/- HOL4: ∀x. set_rbits x = (λstate. (M_success (),state with rbits := x)) -/
def set_rbits (x : List Prop) : M state_references Unit γ := fun s => (M_success (),{s with rbits := x})
/- HOL4: rbits_length = Marray_length (λstate. state.rbits) -/
def rbits_length : M state_references Nat γ := Marray_length state_references.rbits
/- HOL4: rbits_sub = Marray_sub (λstate. state.rbits) Subscript -/
def rbits_sub : Nat → M state_references Prop state_exn := Marray_sub state_references.rbits Subscript
/- HOL4: update_rbits = Marray_update (λstate. state.rbits) (λx state. state with rbits := x) Subscript -/
def update_rbits := Marray_update state_references.rbits (fun x (s : state_references) => {s with rbits := x}) Subscript
/- HOL4: ∀n. alloc_rbits n = Marray_alloc (λx state. state with rbits := x) (8 * n) F -/
def alloc_rbits (n : Nat)  : M state_references Unit γ := Marray_alloc (fun x (s : state_references) => {s with rbits := x}) (8*n) False
/- HOL4: rarray_init_rbits = [] -/
def rarray_init_rbits : List Prop := []
/- HOL4: rarray_init_rbits_v = [] -/
def rarray_init_rbits_v : List word8 := []
/- HOL4: farray1_loc = Loc T 10 -/
def farray1_loc := Loc True 10
/- HOL4: farray1_v = REPLICATE 12 farray_init_farray1_v -/
def farray1_v := List.replicate 12 farray_init_farray1_v
/- HOL4: farray2_loc = Loc T 11 -/
def farray2_loc := Loc True 11
/- HOL4: farray2_v = REPLICATE 7 farray_init_farray2_v -/
def farray2_v := List.replicate 7 farray_init_farray2_v
/- HOL4: fbarray_loc = Loc T 12 -/
def fbarray_loc := Loc True 12
/- HOL4: fbarray_v = REPLICATE 5 farray_init_fbarray -/
def fbarray_v := List.replicate 5 farray_init_fbarray
/- HOL4: fbits_loc = Loc T 13 -/
def fbits_loc := Loc True 13
/- HOL4: fbits_v = REPLICATE 3 0w -/
def fbits_v : List word8 := List.replicate 3 (n2w 0)
/- HOL4: init_farray1 = REPLICATE 12 farray_init_farray1 -/
def init_farray1 := List.replicate 12 farray_init_farray1
/- HOL4: init_farray2 = REPLICATE 7 farray_init_farray2 -/
def init_farray2 := List.replicate 7 farray_init_farray2
/- HOL4: init_fbarray = REPLICATE 5 farray_init_fbarray -/
def init_fbarray := List.replicate 5 farray_init_fbarray
/- HOL4: init_fbits = REPLICATE 24 F -/
def init_fbits := List.replicate 24 False
/- HOL4: rarray_init_rarray1_loc = Loc T 2 -/
def rarray_init_rarray1_loc := Loc True 2
/- HOL4: rarray_init_rarray1_ref = Loc T 3 -/
def rarray_init_rarray1_ref := Loc True 3
/- HOL4: rarray_init_rarray2_loc = Loc T 4 -/
def rarray_init_rarray2_loc := Loc True 4
/- HOL4: rarray_init_rarray2_ref = Loc T 5 -/
def rarray_init_rarray2_ref := Loc True 5
/- HOL4: rarray_init_rbarray_loc = Loc T 6 -/
def rarray_init_rbarray_loc := Loc True 6
/- HOL4: rarray_init_rbarray_ref = Loc T 7 -/
def rarray_init_rbarray_ref := Loc True 7
/- HOL4: rarray_init_rbits_loc = Loc T 8 -/
def rarray_init_rbits_loc := Loc True 8
/- HOL4: rarray_init_rbits_ref = Loc T 9 -/
def rarray_init_rbits_ref := Loc True 9
/- HOL4: ref1 = Loc T 0 -/
def ref1 := Loc True 0
/- HOL4: ref2 = Loc T 1 -/
def ref2 := Loc True 1
/- HOL4: STATE_REFERENCES =
  (λstate.
     REF_REL NUM ref1 state.ref1 * REF_REL INT ref2 state.ref2 * RARRAY_REL NUM rarray_init_rarray1_ref state.rarray1 *
     RARRAY_REL INT rarray_init_rarray2_ref state.rarray2 * RW8ARRAY rarray_init_rbarray_ref state.rbarray *
     RBITARRAY rarray_init_rbits_ref state.rbits * ARRAY_REL NUM farray1_loc state.farray1 *
     ARRAY_REL INT farray2_loc state.farray2 * W8ARRAY fbarray_loc state.fbarray * BITARRAY fbits_loc state.fbits) -/
def STATE_REFERENCES (s : state_references) : hprop := STAR (REF_REL NUM ref1 s.ref1) (STAR (REF_REL INT ref2 s.ref2) (STAR (RARRAY_REL NUM rarray_init_rarray1_ref s.rarray1) (STAR (RARRAY_REL INT rarray_init_rarray2_ref s.rarray2) (STAR (RW8ARRAY rarray_init_rbarray_ref s.rbarray) (STAR (RBITARRAY rarray_init_rbits_ref s.rbits) (STAR (ARRAY_REL NUM farray1_loc s.farray1) (STAR (ARRAY_REL INT farray2_loc s.farray2) (STAR (W8ARRAY fbarray_loc s.fbarray) (BITARRAY fbits_loc s.fbits)))))))))
/- HOL4: ∀x. test1 x = st_ex_bind get_ref1 (λy. st_ex_return (x + y)) -/
def test1 (x : Nat) : M state_references Nat α := st_ex_bind get_ref1 fun y => st_ex_return (x+y)
/- HOL4: ∀n. test2 n = st_ex_bind (rarray1_sub n) (λx. st_ex_return x) -/
def test2 (n : Nat) := rarray1_sub n
/- HOL4: ∀n. test3 n = st_ex_bind (farray1_sub n) (λx. st_ex_return x) -/
def test3 (n : Nat) := farray1_sub n
/- HOL4: ∀n x. test4 n x = update_rarray1 n x -/
def test4 := update_rarray1
/- HOL4: ∀n x. test5 n x = update_farray1 n x -/
def test5 := update_farray1
/- HOL4: ∀n x. test6 n x = alloc_rarray1 n x -/
def test6 (n x : Nat) : M state_references Unit α := alloc_rarray1 n x
/- HOL4: ∀n. test7 n = st_ex_bind (fbarray_sub n) (λx. st_ex_ignore_bind (update_fbarray n (x + 1w)) fbarray_length) -/
def test7 (n : Nat) : M state_references Nat state_exn := st_ex_bind (fbarray_sub n) fun x => st_ex_ignore_bind (update_fbarray n (x+n2w 1)) fbarray_length
/- HOL4: ∀n. test8 n =
      st_ex_ignore_bind (alloc_rbarray n 0w)
        (st_ex_bind (rbarray_sub 0) (λx. st_ex_ignore_bind (update_rbarray 0 (x + 1w)) rbarray_length)) -/
def test8 (n : Nat) : M state_references Nat state_exn := st_ex_ignore_bind (alloc_rbarray n (n2w 0)) (st_ex_bind (rbarray_sub 0) fun x => st_ex_ignore_bind (update_rbarray 0 (x+n2w 1)) rbarray_length)
/- HOL4: ∀n. test9 n = st_ex_bind (fbits_sub n) (λx. st_ex_ignore_bind (update_fbits n (¬x)) fbits_length) -/
def test9 (n : Nat) : M state_references Nat state_exn := st_ex_bind (fbits_sub n) fun x => st_ex_ignore_bind (update_fbits n (¬x)) fbits_length
/- HOL4: ∀n. test10 n =
      st_ex_ignore_bind (alloc_rbits n)
        (st_ex_bind (rbits_sub 0) (λx. st_ex_ignore_bind (update_rbits 0 (¬x)) rbits_length)) -/
def test10 (n : Nat) : M state_references Nat state_exn := st_ex_ignore_bind (alloc_rbits n) (st_ex_bind (rbits_sub 0) fun x => st_ex_ignore_bind (update_rbits 0 (¬x)) rbits_length)
/- HOL4: array_global_stateProg_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def array_global_stateProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: array_global_stateProg_env_0 =
  write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) array_global_stateProg_env -/
def array_global_stateProg_env_0 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) array_global_stateProg_env
/- HOL4: array_global_stateProg_env_1 = write «ref_init_ref1» ref_init_ref1_v array_global_stateProg_env_0 -/
def array_global_stateProg_env_1 : sem_env v :=
  write (mlit "ref_init_ref1") ref_init_ref1_v array_global_stateProg_env_0
/- HOL4: array_global_stateProg_env_2 = write «ref1» ref1 array_global_stateProg_env_1 -/
def array_global_stateProg_env_2 : sem_env v :=
  write (mlit "ref1") ref1 array_global_stateProg_env_1
/- HOL4: array_global_stateProg_env_3 = write «ref_init_ref2» ref_init_ref2_v array_global_stateProg_env_2 -/
def array_global_stateProg_env_3 : sem_env v :=
  write (mlit "ref_init_ref2") ref_init_ref2_v array_global_stateProg_env_2
/- HOL4: array_global_stateProg_env_4 = write «ref2» ref2 array_global_stateProg_env_3 -/
def array_global_stateProg_env_4 : sem_env v :=
  write (mlit "ref2") ref2 array_global_stateProg_env_3
/- HOL4: array_global_stateProg_env_5 = write «rarray1» rarray_init_rarray1_ref array_global_stateProg_env_4 -/
def array_global_stateProg_env_5 : sem_env v :=
  write (mlit "rarray1") rarray_init_rarray1_ref array_global_stateProg_env_4
/- HOL4: array_global_stateProg_env_6 = write «rarray2» rarray_init_rarray2_ref array_global_stateProg_env_5 -/
def array_global_stateProg_env_6 : sem_env v :=
  write (mlit "rarray2") rarray_init_rarray2_ref array_global_stateProg_env_5
/- HOL4: array_global_stateProg_env_7 = write «rbarray» rarray_init_rbarray_ref array_global_stateProg_env_6 -/
def array_global_stateProg_env_7 : sem_env v :=
  write (mlit "rbarray") rarray_init_rbarray_ref array_global_stateProg_env_6
/- HOL4: array_global_stateProg_env_8 = write «rbits» rarray_init_rbits_ref array_global_stateProg_env_7 -/
def array_global_stateProg_env_8 : sem_env v :=
  write (mlit "rbits") rarray_init_rbits_ref array_global_stateProg_env_7
/- HOL4: array_global_stateProg_env_9 = write «farray_init_farray1» farray_init_farray1_v array_global_stateProg_env_8 -/
def array_global_stateProg_env_9 : sem_env v :=
  write (mlit "farray_init_farray1") farray_init_farray1_v array_global_stateProg_env_8
/- HOL4: array_global_stateProg_env_10 = write «farray1» farray1_loc array_global_stateProg_env_9 -/
def array_global_stateProg_env_10 : sem_env v :=
  write (mlit "farray1") farray1_loc array_global_stateProg_env_9
/- HOL4: array_global_stateProg_env_11 = write «farray_init_farray2» farray_init_farray2_v array_global_stateProg_env_10 -/
def array_global_stateProg_env_11 : sem_env v :=
  write (mlit "farray_init_farray2") farray_init_farray2_v array_global_stateProg_env_10
/- HOL4: array_global_stateProg_env_12 = write «farray2» farray2_loc array_global_stateProg_env_11 -/
def array_global_stateProg_env_12 : sem_env v :=
  write (mlit "farray2") farray2_loc array_global_stateProg_env_11
/- HOL4: array_global_stateProg_env_13 = write «farray_init_fbarray» farray_init_fbarray_v array_global_stateProg_env_12 -/
def array_global_stateProg_env_13 : sem_env v :=
  write (mlit "farray_init_fbarray") farray_init_fbarray_v array_global_stateProg_env_12
/- HOL4: array_global_stateProg_env_14 = write «fbarray» fbarray_loc array_global_stateProg_env_13 -/
def array_global_stateProg_env_14 : sem_env v :=
  write (mlit "fbarray") fbarray_loc array_global_stateProg_env_13
/- HOL4: array_global_stateProg_env_15 = write «farray_init_fbits» farray_init_fbits_v array_global_stateProg_env_14 -/
def array_global_stateProg_env_15 : sem_env v :=
  write (mlit "farray_init_fbits") farray_init_fbits_v array_global_stateProg_env_14
/- HOL4: array_global_stateProg_env_16 = write «fbits» fbits_loc array_global_stateProg_env_15 -/
def array_global_stateProg_env_16 : sem_env v :=
  write (mlit "fbits") fbits_loc array_global_stateProg_env_15
/- HOL4: test1_v =
  Closure (merge_env array_global_stateProg_env_16 init_env) «v2»
    (Let (SOME «v1») (App Opderef [Var (Short «ref1»)]) (App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)])) -/
def test1_v : v :=
  Closure (merge_env array_global_stateProg_env_16 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Opderef [ast.Var (Short (mlit "ref1"))]) (ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]))
/- HOL4: array_global_stateProg_env_17 = write «test1» test1_v array_global_stateProg_env_16 -/
def array_global_stateProg_env_17 : sem_env v :=
  write (mlit "test1") test1_v array_global_stateProg_env_16
/- HOL4: test2_v =
  Closure (merge_env array_global_stateProg_env_17 init_env) «v2»
    (Let (SOME «v1») (App Asub [App Opderef [Var (Short «rarray1»)]; Var (Short «v2»)]) (Var (Short «v1»))) -/
def test2_v : v :=
  Closure (merge_env array_global_stateProg_env_17 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))))
/- HOL4: array_global_stateProg_env_18 = write «test2» test2_v array_global_stateProg_env_17 -/
def array_global_stateProg_env_18 : sem_env v :=
  write (mlit "test2") test2_v array_global_stateProg_env_17
/- HOL4: test3_v =
  Closure (merge_env array_global_stateProg_env_18 init_env) «v2»
    (Let (SOME «v1») (App Asub [Var (Short «farray1»); Var (Short «v2»)]) (Var (Short «v1»))) -/
def test3_v : v :=
  Closure (merge_env array_global_stateProg_env_18 init_env) (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Asub [ast.Var (Short (mlit "farray1")), ast.Var (Short (mlit "v2"))]) (ast.Var (Short (mlit "v1"))))
/- HOL4: array_global_stateProg_env_19 = write «test3» test3_v array_global_stateProg_env_18 -/
def array_global_stateProg_env_19 : sem_env v :=
  write (mlit "test3") test3_v array_global_stateProg_env_18
/- HOL4: test4_v =
  Closure (merge_env array_global_stateProg_env_19 init_env) «v1»
    (Fun «v2» (App Aupdate [App Opderef [Var (Short «rarray1»)]; Var (Short «v1»); Var (Short «v2»)])) -/
def test4_v : v :=
  Closure (merge_env array_global_stateProg_env_19 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "rarray1"))], ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: array_global_stateProg_env_20 = write «test4» test4_v array_global_stateProg_env_19 -/
def array_global_stateProg_env_20 : sem_env v :=
  write (mlit "test4") test4_v array_global_stateProg_env_19
/- HOL4: test5_v =
  Closure (merge_env array_global_stateProg_env_20 init_env) «v1»
    (Fun «v2» (App Aupdate [Var (Short «farray1»); Var (Short «v1»); Var (Short «v2»)])) -/
def test5_v : v :=
  Closure (merge_env array_global_stateProg_env_20 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Aupdate [ast.Var (Short (mlit "farray1")), ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]))
/- HOL4: array_global_stateProg_env_21 = write «test5» test5_v array_global_stateProg_env_20 -/
def array_global_stateProg_env_21 : sem_env v :=
  write (mlit "test5") test5_v array_global_stateProg_env_20
/- HOL4: test6_v =
  Closure (merge_env array_global_stateProg_env_21 init_env) «v1»
    (Fun «v2» (App Opassign [Var (Short «rarray1»); App Aalloc [Var (Short «v1»); Var (Short «v2»)]])) -/
def test6_v : v :=
  Closure (merge_env array_global_stateProg_env_21 init_env) (mlit "v1") (ast.Fun (mlit "v2") (ast.App Opassign [ast.Var (Short (mlit "rarray1")), ast.App Aalloc [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))]]))
/- HOL4: array_global_stateProg_env_22 = write «test6» test6_v array_global_stateProg_env_21 -/
def array_global_stateProg_env_22 : sem_env v :=
  write (mlit "test6") test6_v array_global_stateProg_env_21
/- HOL4: test7_v =
  Closure (merge_env array_global_stateProg_env_22 init_env) «v3»
    (Let (SOME «v2») (App Aw8sub [Var (Short «fbarray»); Var (Short «v3»)])
       (Let (SOME «v1»)
          (App Aw8update
             [Var (Short «fbarray»); Var (Short «v3»); App (Arith Add (WordT W8)) [Var (Short «v2»); Lit (Word8 1w)]])
          (App Aw8length [Var (Short «fbarray»)]))) -/
def test7_v : v :=
  Closure (merge_env array_global_stateProg_env_22 init_env) (mlit "v3") (ast.Let (some (mlit "v2")) (ast.App Aw8sub [ast.Var (Short (mlit "fbarray")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Aw8update [ast.Var (Short (mlit "fbarray")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Add (WordT W8)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word8 (n2w 1))]]) (ast.App Aw8length [ast.Var (Short (mlit "fbarray"))])))
/- HOL4: array_global_stateProg_env_23 = write «test7» test7_v array_global_stateProg_env_22 -/
def array_global_stateProg_env_23 : sem_env v :=
  write (mlit "test7") test7_v array_global_stateProg_env_22
/- HOL4: test8_v =
  Closure (merge_env array_global_stateProg_env_23 init_env) «v4»
    (Let (SOME «v3») (App Opassign [Var (Short «rbarray»); App Aw8alloc [Var (Short «v4»); Lit (Word8 0w)]])
       (Let (SOME «v2») (App Aw8sub [App Opderef [Var (Short «rbarray»)]; Lit (IntLit 0)])
          (Let (SOME «v1»)
             (App Aw8update
                [App Opderef [Var (Short «rbarray»)]; Lit (IntLit 0);
                 App (Arith Add (WordT W8)) [Var (Short «v2»); Lit (Word8 1w)]])
             (App Aw8length [App Opderef [Var (Short «rbarray»)]])))) -/
def test8_v : v :=
  Closure (merge_env array_global_stateProg_env_23 init_env) (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App Opassign [ast.Var (Short (mlit "rbarray")), ast.App Aw8alloc [ast.Var (Short (mlit "v4")), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "v2")) (ast.App Aw8sub [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "v1")) (ast.App Aw8update [ast.App Opderef [ast.Var (Short (mlit "rbarray"))], ast.Lit (ast.IntLit 0), ast.App (ast.Arith ast.Add (WordT W8)) [ast.Var (Short (mlit "v2")), ast.Lit (ast.Word8 (n2w 1))]]) (ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbarray"))]]))))
/- HOL4: array_global_stateProg_env_24 = write «test8» test8_v array_global_stateProg_env_23 -/
def array_global_stateProg_env_24 : sem_env v :=
  write (mlit "test8") test8_v array_global_stateProg_env_23
/- HOL4: test9_v =
  Closure (merge_env array_global_stateProg_env_24 init_env) «v3»
    (Let (SOME «v2») (App Aw8subBit [Var (Short «fbits»); Var (Short «v3»)])
       (Let (SOME «v1»)
          (App Aw8updateBit [Var (Short «fbits»); Var (Short «v3»); App (Arith Not BoolT) [Var (Short «v2»)]])
          (App (Arith Mul IntT) [Lit (IntLit 8); App Aw8length [Var (Short «fbits»)]]))) -/
def test9_v : v :=
  Closure (merge_env array_global_stateProg_env_24 init_env) (mlit "v3") (ast.Let (some (mlit "v2")) (ast.App Aw8subBit [ast.Var (Short (mlit "fbits")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Aw8updateBit [ast.Var (Short (mlit "fbits")), ast.Var (Short (mlit "v3")), ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v2"))]]) (ast.App (ast.Arith ast.Mul IntT) [ast.Lit (ast.IntLit 8), ast.App Aw8length [ast.Var (Short (mlit "fbits"))]])))
/- HOL4: array_global_stateProg_env_25 = write «test9» test9_v array_global_stateProg_env_24 -/
def array_global_stateProg_env_25 : sem_env v :=
  write (mlit "test9") test9_v array_global_stateProg_env_24
/- HOL4: test10_v =
  Closure (merge_env array_global_stateProg_env_25 init_env) «v4»
    (Let (SOME «v3») (App Opassign [Var (Short «rbits»); App Aw8alloc [Var (Short «v4»); Lit (Word8 0w)]])
       (Let (SOME «v2») (App Aw8subBit [App Opderef [Var (Short «rbits»)]; Lit (IntLit 0)])
          (Let (SOME «v1»)
             (App Aw8updateBit
                [App Opderef [Var (Short «rbits»)]; Lit (IntLit 0); App (Arith Not BoolT) [Var (Short «v2»)]])
             (App (Arith Mul IntT) [Lit (IntLit 8); App Aw8length [App Opderef [Var (Short «rbits»)]]])))) -/
def test10_v : v :=
  Closure (merge_env array_global_stateProg_env_25 init_env) (mlit "v4") (ast.Let (some (mlit "v3")) (ast.App Opassign [ast.Var (Short (mlit "rbits")), ast.App Aw8alloc [ast.Var (Short (mlit "v4")), ast.Lit (ast.Word8 (n2w 0))]]) (ast.Let (some (mlit "v2")) (ast.App Aw8subBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "v1")) (ast.App Aw8updateBit [ast.App Opderef [ast.Var (Short (mlit "rbits"))], ast.Lit (ast.IntLit 0), ast.App (ast.Arith ast.Not BoolT) [ast.Var (Short (mlit "v2"))]]) (ast.App (ast.Arith ast.Mul IntT) [ast.Lit (ast.IntLit 8), ast.App Aw8length [ast.App Opderef [ast.Var (Short (mlit "rbits"))]]]))))
/- HOL4: array_global_stateProg_env_26 = write «test10» test10_v array_global_stateProg_env_25 -/
def array_global_stateProg_env_26 : sem_env v :=
  write (mlit "test10") test10_v array_global_stateProg_env_25
/- HOL4: ∀ffi po.
    array_global_stateProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := ref_init_ref1_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_ref1_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_10 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc; Varray farray1_v];
      ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := farray_init_farray1_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_10 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc, Varray farray1_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := farray_init_farray1_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_11 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc; Varray farray1_v];
      ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := farray_init_farray2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_11 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc, Varray farray1_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := farray_init_farray2_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_12 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc; Varray farray1_v;
         Varray farray2_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := farray_init_farray2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_12 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc, Varray farray1_v, Varray farray2_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := farray_init_farray2_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_13 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc; Varray farray1_v;
         Varray farray2_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := farray_init_fbarray_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_13 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc, Varray farray1_v, Varray farray2_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := farray_init_fbarray_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_14 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc; Varray farray1_v;
         Varray farray2_v; W8array fbarray_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := farray_init_fbarray_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_14 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc, Varray farray1_v, Varray farray2_v, W8array fbarray_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := farray_init_fbarray_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_15 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc; Varray farray1_v;
         Varray farray2_v; W8array fbarray_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := farray_init_fbits_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_15 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc, Varray farray1_v, Varray farray2_v, W8array fbarray_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := farray_init_fbits_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_16 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc; Varray farray1_v;
         Varray farray2_v; W8array fbarray_v; W8array fbits_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := farray_init_fbits_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_16 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc, Varray farray1_v, Varray farray2_v, W8array fbarray_v, W8array fbits_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := farray_init_fbits_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_2 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_ref1_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := ref_init_ref1_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_ref1_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_3 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_ref1_v]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5;
      eval_state := NONE; ptr_eq_oracle := ref_init_ref2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_ref2_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_4 (ffi,po) =
    <|clock := 0; refs := [Refv ref_init_ref1_v; Refv ref_init_ref2_v]; ffi := ffi; next_type_stamp := 3;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := ref_init_ref2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_ref2_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_5 (ffi,po) =
    <|clock := 0;
      refs := [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc];
      ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := ref_init_ref2_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_ref2_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_6 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc]; ffi := ffi; next_type_stamp := 3;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := ref_init_ref2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_ref2_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_7 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc]; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := ref_init_ref2_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_7 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_ref2_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_8 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc]; ffi := ffi;
      next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := ref_init_ref2_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_8 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := ref_init_ref2_po x.2}
/- HOL4: ∀ffi po.
    array_global_stateProg_st_9 (ffi,po) =
    <|clock := 0;
      refs :=
        [Refv ref_init_ref1_v; Refv ref_init_ref2_v; Varray rarray_init_rarray1_v; Refv rarray_init_rarray1_loc;
         Varray rarray_init_rarray2_v; Refv rarray_init_rarray2_loc; W8array rarray_init_rbarray_v;
         Refv rarray_init_rbarray_loc; W8array rarray_init_rbits_v; Refv rarray_init_rbits_loc]; ffi := ffi;
      next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := farray_init_farray1_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def array_global_stateProg_st_9 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [Refv ref_init_ref1_v, Refv ref_init_ref2_v, Varray rarray_init_rarray1_v, Refv rarray_init_rarray1_loc, Varray rarray_init_rarray2_v, Refv rarray_init_rarray2_loc, W8array rarray_init_rbarray_v, Refv rarray_init_rbarray_loc, W8array rarray_init_rbits_v, Refv rarray_init_rbits_loc], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := farray_init_farray1_po x.2}

private structure TemporaryCode where
  temp_test9_code : ast.exp
  temp_test8_code : ast.exp
  temp_test7_code : ast.exp
  temp_test6_code : ast.exp
  temp_test5_code : ast.exp
  temp_test4_code : ast.exp
  temp_test3_code : ast.exp
  temp_test2_code : ast.exp
  temp_test1_code : ast.exp
  temp_test10_code : ast.exp
  temp_ref_init_ref2_code : ast.exp
  temp_ref_init_ref1_code : ast.exp
  temp_farray_init_fbits_code : ast.exp
  temp_farray_init_fbarray_code : ast.exp
  temp_farray_init_farray2_code : ast.exp
  temp_farray_init_farray1_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: array_global_stateProg$@temp____test9_code____ : exp -/
def temp_test9_code : ast.exp := temporaryCode.temp_test9_code
/- HOL4: array_global_stateProg$@temp____test8_code____ : exp -/
def temp_test8_code : ast.exp := temporaryCode.temp_test8_code
/- HOL4: array_global_stateProg$@temp____test7_code____ : exp -/
def temp_test7_code : ast.exp := temporaryCode.temp_test7_code
/- HOL4: array_global_stateProg$@temp____test6_code____ : exp -/
def temp_test6_code : ast.exp := temporaryCode.temp_test6_code
/- HOL4: array_global_stateProg$@temp____test5_code____ : exp -/
def temp_test5_code : ast.exp := temporaryCode.temp_test5_code
/- HOL4: array_global_stateProg$@temp____test4_code____ : exp -/
def temp_test4_code : ast.exp := temporaryCode.temp_test4_code
/- HOL4: array_global_stateProg$@temp____test3_code____ : exp -/
def temp_test3_code : ast.exp := temporaryCode.temp_test3_code
/- HOL4: array_global_stateProg$@temp____test2_code____ : exp -/
def temp_test2_code : ast.exp := temporaryCode.temp_test2_code
/- HOL4: array_global_stateProg$@temp____test1_code____ : exp -/
def temp_test1_code : ast.exp := temporaryCode.temp_test1_code
/- HOL4: array_global_stateProg$@temp____test10_code____ : exp -/
def temp_test10_code : ast.exp := temporaryCode.temp_test10_code
/- HOL4: array_global_stateProg$@temp____ref_init_ref2_code____ : exp -/
def temp_ref_init_ref2_code : ast.exp := temporaryCode.temp_ref_init_ref2_code
/- HOL4: array_global_stateProg$@temp____ref_init_ref1_code____ : exp -/
def temp_ref_init_ref1_code : ast.exp := temporaryCode.temp_ref_init_ref1_code
/- HOL4: array_global_stateProg$@temp____farray_init_fbits_code____ : exp -/
def temp_farray_init_fbits_code : ast.exp := temporaryCode.temp_farray_init_fbits_code
/- HOL4: array_global_stateProg$@temp____farray_init_fbarray_code____ : exp -/
def temp_farray_init_fbarray_code : ast.exp := temporaryCode.temp_farray_init_fbarray_code
/- HOL4: array_global_stateProg$@temp____farray_init_farray2_code____ : exp -/
def temp_farray_init_farray2_code : ast.exp := temporaryCode.temp_farray_init_farray2_code
/- HOL4: array_global_stateProg$@temp____farray_init_farray1_code____ : exp -/
def temp_farray_init_farray1_code : ast.exp := temporaryCode.temp_farray_init_farray1_code
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with ref1 updated_by f = state_references (f n) i l l0 l1 l2 l3 l4 l5 l6 -/
def state_references.ref1_fupd (g : (Nat) → Nat) (s : state_references) : state_references := {s with ref1 := g s.ref1}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with ref2 updated_by f = state_references n (f i) l l0 l1 l2 l3 l4 l5 l6 -/
def state_references.ref2_fupd (g : (Int) → Int) (s : state_references) : state_references := {s with ref2 := g s.ref2}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with rarray1 updated_by f =
    state_references n i (f l) l0 l1 l2 l3 l4 l5 l6 -/
def state_references.rarray1_fupd (g : (List Nat) → List Nat) (s : state_references) : state_references := {s with rarray1 := g s.rarray1}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with rarray2 updated_by f =
    state_references n i l (f l0) l1 l2 l3 l4 l5 l6 -/
def state_references.rarray2_fupd (g : (List Int) → List Int) (s : state_references) : state_references := {s with rarray2 := g s.rarray2}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with farray1 updated_by f =
    state_references n i l l0 (f l1) l2 l3 l4 l5 l6 -/
def state_references.farray1_fupd (g : (List Nat) → List Nat) (s : state_references) : state_references := {s with farray1 := g s.farray1}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with farray2 updated_by f =
    state_references n i l l0 l1 (f l2) l3 l4 l5 l6 -/
def state_references.farray2_fupd (g : (List Int) → List Int) (s : state_references) : state_references := {s with farray2 := g s.farray2}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with fbarray updated_by f =
    state_references n i l l0 l1 l2 (f l3) l4 l5 l6 -/
def state_references.fbarray_fupd (g : (List word8) → List word8) (s : state_references) : state_references := {s with fbarray := g s.fbarray}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with rbarray updated_by f =
    state_references n i l l0 l1 l2 l3 (f l4) l5 l6 -/
def state_references.rbarray_fupd (g : (List word8) → List word8) (s : state_references) : state_references := {s with rbarray := g s.rbarray}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with fbits updated_by f =
    state_references n i l l0 l1 l2 l3 l4 (f l5) l6 -/
def state_references.fbits_fupd (g : (List Prop) → List Prop) (s : state_references) : state_references := {s with fbits := g s.fbits}
/- HOL4: ∀f n i l l0 l1 l2 l3 l4 l5 l6.
    state_references n i l l0 l1 l2 l3 l4 l5 l6 with rbits updated_by f =
    state_references n i l l0 l1 l2 l3 l4 l5 (f l6) -/
def state_references.rbits_fupd (g : (List Prop) → List Prop) (s : state_references) : state_references := {s with rbits := g s.rbits}
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 f.
    state_references_CASE (state_references a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) f = f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 -/
def state_references_CASE {ρ : Type} (z : state_references) (h0 : (Nat) → (Int) → (List Nat) → (List Int) → (List Nat) → (List Int) → (List word8) → (List word8) → (List Prop) → (List Prop) → ρ) : ρ :=
  match z with
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => h0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9.
    state_references_size (state_references a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) =
    1 +
    (a0 +
     (list_size (λx. x) a2 +
      (list_size (λv. 0) a3 +
       (list_size (λx. x) a4 +
        (list_size (λv. 0) a5 +
         (list_size w2n a6 + (list_size w2n a7 + (list_size bool_size a8 + list_size bool_size a9)))))))) -/
/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 a7 a8 a9.
    state_references_size (state_references a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) =
    1 +
    (a0 +
     (list_size (λx. x) a2 +
      (list_size (λv. 0) a3 +
       (list_size (λx. x) a4 +
        (list_size (λv. 0) a5 +
         (list_size w2n a6 + (list_size w2n a7 + (list_size bool_size a8 + list_size bool_size a9)))))))) -/
def state_references_size : state_references → Nat
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => 1 + (x0 + (list_size (fun x => x) x2 + (list_size (fun _ => 0) x3 + (list_size (fun x => x) x4 + (list_size (fun _ => 0) x5 + (list_size w2n x6 + (list_size w2n x7 + (list_size bool_size x8 + list_size bool_size x9))))))))
/- HOL4: (∀a. state_references_ABS (state_references_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ state_references_REP (state_references_ABS r) = r -/
private structure state_referencesBij where
  abs : ((Nat) × (Int) × (List Nat) × (List Int) × (List Nat) × (List Int) × (List word8) × (List word8) × (List Prop) × (List Prop)) → state_references
  rep : state_references → ((Nat) × (Int) × (List Nat) × (List Int) × (List Nat) × (List Int) × (List word8) × (List word8) × (List Prop) × (List Prop))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_referencesFrom : ((Nat) × (Int) × (List Nat) × (List Int) × (List Nat) × (List Int) × (List word8) × (List word8) × (List Prop) × (List Prop)) → state_references
  | (x0,x1,x2,x3,x4,x5,x6,x7,x8,x9) => .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
private def state_referencesTo : state_references → ((Nat) × (Int) × (List Nat) × (List Int) × (List Nat) × (List Int) × (List word8) × (List word8) × (List Prop) × (List Prop))
  | .mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0,x1,x2,x3,x4,x5,x6,x7,x8,x9)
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
abbrev failwith : string → M state_references β state_exn := raise_Fail

end array_global_stateProg
