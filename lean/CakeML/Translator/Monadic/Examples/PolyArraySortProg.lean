import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Prelude.BasisSizes
import CakeML.Aux.M6PartC.SortEval

noncomputable section
open Classical
namespace poly_array_sortProg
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
  state_refs = <| arr : 'a list |>
End -/
structure state_refs (α : Type) where
  arr : List α
  deriving Nonempty
/- HOL4: ∀t_'a_v l. STATE_REFS_v t_'a_v (state_refs l) = Conv (SOME (TypeStamp «Recordtypestate_refs» 4 0)) [LIST_v t_'a_v l] -/
def STATE_REFS_v (a : α → v) (s : state_refs α) := Conv (some (TypeStamp (mlit "Recordtypestate_refs") 4 0)) [LIST_v a s.arr]
/- HOL4: ∀a x_1_x1_1_ v.
    STATE_REFS_TYPE a (state_refs x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Recordtypestate_refs» 4 0)) [v1_1] ∧ LIST_TYPE a x_1_x1_1_ v1_1 -/
def STATE_REFS_TYPE (a : α → v → Prop) (s : state_refs α) (w : v) := ∃ u0, w = Conv (some (TypeStamp (mlit "Recordtypestate_refs") 4 0)) [u0] ∧ LIST_TYPE a s.arr u0
/- HOL4: Datatype: init_state = <| arr : 'a list |> End -/
structure init_state (α : Type) where
  arr : List α
  deriving Nonempty
/- HOL4: ∀t_'a_v l. INIT_STATE_v t_'a_v (init_state l) = Conv (SOME (TypeStamp «Recordtypeinit_state» 3 0)) [LIST_v t_'a_v l] -/
def INIT_STATE_v (a : α → v) (s : init_state α) := Conv (some (TypeStamp (mlit "Recordtypeinit_state") 3 0)) [LIST_v a s.arr]
/- HOL4: ∀a x_1_x1_1_ v.
    INIT_STATE_TYPE a (init_state x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Recordtypeinit_state» 3 0)) [v1_1] ∧ LIST_TYPE a x_1_x1_1_ v1_1 -/
def INIT_STATE_TYPE (a : α → v → Prop) (s : init_state α) (w : v) := ∃ u0, w = Conv (some (TypeStamp (mlit "Recordtypeinit_state") 3 0)) [u0] ∧ LIST_TYPE a s.arr u0
/- HOL4: Datatype:
  state_exn = Fail string | Subscript
End -/
inductive state_exn where
  | Fail : string → state_exn
  | Subscript : state_exn
  deriving Nonempty
export state_exn (Fail Subscript)
/- HOL4: ∀e1. raise_Fail e1 = (λstate. (M_failure (Fail e1),state)) -/
def raise_Fail (x0 : string) : M δ β state_exn := fun s => (M_failure (Fail x0),s)
/- HOL4: ∀x f.
    handle_Fail x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => f e1 state
       | (M_failure Subscript,state) => (M_failure Subscript,state)) -/
def handle_Fail (x : M δ β state_exn) (f : string → M δ β state_exn) : M δ β state_exn := fun s =>
  match x s with
  | (.M_failure (.Fail x0),t) => f x0 t
  | r => r
/- HOL4: raise_Subscript = (λstate. (M_failure Subscript,state)) -/
def raise_Subscript  : M δ β state_exn := fun s => (M_failure (Subscript ),s)
/- HOL4: ∀x f.
    handle_Subscript x f =
    (λstate.
       case x state of
         (M_success y,state) => (M_success y,state)
       | (M_failure (Fail e1),state) => (M_failure (Fail e1),state)
       | (M_failure Subscript,state) => f state) -/
def handle_Subscript (x : M δ β state_exn) (f : M δ β state_exn) : M δ β state_exn := fun s =>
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
/- HOL4: get_arr = (λstate. (M_success state.arr,state)) -/
def get_arr : M (state_refs α) (List α) γ := fun s => (M_success s.arr,s)
/- HOL4: ∀x. set_arr x = (λstate. (M_success (),state with arr := x)) -/
def set_arr (x : List β) (_ : state_refs α) : exc Unit γ × state_refs β := (M_success (),⟨x⟩)
/- HOL4: arr_length = Marray_length (λstate. state.arr) -/
def arr_length : M (state_refs α) Nat γ := Marray_length state_refs.arr
/- HOL4: arr_sub = Marray_sub (λstate. state.arr) Subscript -/
def arr_sub : Nat → M (state_refs α) α state_exn := Marray_sub state_refs.arr Subscript
/- HOL4: update_arr = Marray_update (λstate. state.arr) (λx state. state with arr := x) Subscript -/
def update_arr := Marray_update state_refs.arr (fun x (s : state_refs α) => {s with arr := x}) Subscript
/- HOL4: alloc_arr = Marray_alloc (λx state. state with arr := x) -/
def alloc_arr (n : Nat) (x : β) : state_refs α → exc Unit γ × state_refs β :=
  Marray_alloc (fun xs _ => state_refs.mk xs) n x
/- HOL4: rarray_init_arr = [] -/
def rarray_init_arr : List α := []
/- HOL4: ∀a init_arr. STATE_REFS a init_arr = (λstate. RARRAY_REL a init_arr state.arr) -/
def STATE_REFS (a : α → v → Prop) (init_arr : v) (s : state_refs α) : hprop := RARRAY_REL a init_arr s.arr
/- HOL4: ∀x state. run_init_state x state = run x (state_refs state.arr) -/
def run_init_state (x : M (state_refs α) β γ) (s : init_state α) := run x ⟨s.arr⟩
/- HOL4: ∀r. strict_weak_order r ⇔ transitive r ∧ (∀x y. r x y ⇒ ¬r y x) ∧ transitive (λx y. ¬r x y ∧ ¬r y x) -/
def strict_weak_order (r : α → α → Prop) := transitive r ∧ (∀ x y, r x y → ¬r y x) ∧ transitive (fun x y => ¬r x y ∧ ¬r y x)
abbrev SortM (α β : Type) := M (state_refs α) β state_exn
/- HOL4: ∀pivot lb cmp.
    scan_lower cmp pivot lb =
    st_ex_bind (arr_sub lb) (λelem. if cmp elem pivot then scan_lower cmp pivot (lb + 1) else st_ex_return lb) -/
def scan_lower (c : α → α → Prop) (p : α) (l : Nat) : SortM α Nat := fun s =>
  if h : l < s.arr.length then
    if c (s.arr.get ⟨l,h⟩) p then scan_lower c p (l+1) s else (M_success l,s)
  else (M_failure Subscript,s)
termination_by s => s.arr.length-l
decreasing_by omega
/- HOL4: ∀ub pivot cmp.
    scan_upper cmp pivot ub =
    if ub = 0 then st_ex_return ub
    else
      st_ex_bind (arr_sub (ub − 1))
        (λelem. if cmp pivot elem then scan_upper cmp pivot (ub − 1) else st_ex_return (ub − 1)) -/
def scan_upper (c : α → α → Prop) (p : α) : Nat → SortM α Nat
  | 0 => st_ex_return 0
  | n+1 => st_ex_bind (arr_sub n) fun x => if c p x then scan_upper c p n else st_ex_return n
/- HOL4: ∀ub pivot lb cmp.
    partition_helper cmp pivot lb ub =
    if ub ≤ lb then st_ex_return ub
    else
      st_ex_bind (scan_lower cmp pivot lb)
        (λnew_lb.
           st_ex_bind (scan_upper cmp pivot ub)
             (λnew_ub.
                if new_lb < new_ub then
                  st_ex_bind (arr_sub new_lb)
                    (λlow_elem.
                       st_ex_bind (arr_sub new_ub)
                         (λhigh_elem.
                            st_ex_ignore_bind (update_arr new_lb high_elem)
                              (st_ex_ignore_bind (update_arr new_ub low_elem) (partition_helper cmp pivot new_lb new_ub))))
                else st_ex_return new_ub)) -/
def partition_helper (c : α → α → Prop) (p : α) (l u : Nat) : SortM α Nat :=
  if u ≤ l then st_ex_return u else
  st_ex_bind (scan_lower c p l) fun i =>
  st_ex_bind (scan_upper c p u) fun j =>
  if i < j ∧ j < u then
    st_ex_bind (arr_sub i) fun x =>
    st_ex_bind (arr_sub j) fun y =>
    st_ex_ignore_bind (update_arr i y) (st_ex_ignore_bind (update_arr j x) (partition_helper c p i j))
  else st_ex_return j
termination_by u
decreasing_by omega
/- HOL4: (∀v0. array_set_aux v0 [] = st_ex_return ()) ∧
  ∀n x xs. array_set_aux n (x::xs) = st_ex_ignore_bind (update_arr n x) (array_set_aux (n + 1) xs) -/
def array_set_aux (i : Nat) : List α → SortM α Unit
  | [] => st_ex_return ()
  | x::xs => st_ex_ignore_bind (update_arr i x) (array_set_aux (i+1) xs)
/- HOL4: ∀l. array_set l = array_set_aux 0 l -/
def array_set (xs : List α) := array_set_aux 0 xs
/- HOL4: ∀n length.
    array_get_aux length n =
    if n ≥ length then st_ex_return []
    else st_ex_bind (array_get_aux length (n + 1)) (λrest. st_ex_bind (arr_sub n) (λelem. st_ex_return (elem::rest))) -/
def array_get_aux (n i : Nat) : SortM α (List α) :=
  if i ≥ n then st_ex_return [] else st_ex_bind (array_get_aux n (i+1)) fun xs => st_ex_bind (arr_sub i) fun x => st_ex_return (x::xs)
termination_by n-i
decreasing_by omega
/- HOL4: array_get () = st_ex_bind arr_length (λlen. array_get_aux len 0) -/
def array_get (_ : Unit) : SortM α (List α) := st_ex_bind arr_length fun n => array_get_aux n 0
/- HOL4: ∀upper lower cmp.
    quicksort_aux cmp lower upper =
    if lower ≥ upper then st_ex_return ()
    else
      st_ex_bind (arr_sub lower)
        (λpivot.
           st_ex_bind (partition_helper cmp pivot lower (upper + 1))
             (λpart_index.
                if part_index ≥ lower ∧ part_index < upper then
                  st_ex_ignore_bind (quicksort_aux cmp lower part_index) (quicksort_aux cmp (part_index + 1) upper)
                else st_ex_return ())) -/
def quicksort_aux (c : α → α → Prop) (l u : Nat) : SortM α Unit :=
  if l ≥ u then st_ex_return () else
  st_ex_bind (arr_sub l) fun p => st_ex_bind (partition_helper c p l (u+1)) fun i =>
    if i ≥ l ∧ i < u then st_ex_ignore_bind (quicksort_aux c l i) (quicksort_aux c (i+1) u) else st_ex_return ()
termination_by u-l
decreasing_by all_goals omega
/- HOL4: (∀cmp. quicksort cmp [] = st_ex_return []) ∧
  ∀cmp x xs.
    quicksort cmp (x::xs) =
    st_ex_ignore_bind (alloc_arr (LENGTH (x::xs)) x)
      (st_ex_ignore_bind (array_set (x::xs)) (st_ex_ignore_bind (quicksort_aux cmp 0 (LENGTH xs)) (array_get ()))) -/
def quicksort (c : α → α → Prop) : List α → SortM α (List α)
  | [] => st_ex_return []
  | x::xs => st_ex_ignore_bind (alloc_arr (xs.length+1) x) (st_ex_ignore_bind (array_set (x::xs)) (st_ex_ignore_bind (quicksort_aux c 0 xs.length) (array_get ())))
/- HOL4: ∀cmp l. run_quicksort cmp l = run_init_state (quicksort l cmp) (init_state []) -/
def run_quicksort (xs : List α) (c : α → α → Prop) := run_init_state (quicksort c xs) ⟨[]⟩
/- HOL4: ∀cmp l.
    qsort cmp l = PMATCH (run_quicksort l cmp) [PMATCH_ROW (λresult. M_success result) (λresult. T) (λresult. result)] -/
def qsort (c : α → α → Prop) (xs : List α) := match run_quicksort xs c with
  | .M_success ys => ys
  | _ => (ARB : List α)
/- HOL4: ∀v4 v5. qsort_side v4 v5 ⇔ ∃vars. M_success vars = run_quicksort v5 v4 -/
def qsort_side (c : α → α → Prop) (xs : List α) := ∃ ys, M_success ys = run_quicksort xs c
/- HOL4: poly_array_sortProg_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) -/
def poly_array_sortProg_env : sem_env v :=
  write_cons (mlit "Some") (1,TypeStamp (mlit "Some") 2 1) (write_cons (mlit "None") (0,TypeStamp (mlit "None") 2 0) empty_env)
/- HOL4: poly_array_sortProg_env_0 =
  write_cons «Fail» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 4) poly_array_sortProg_env -/
def poly_array_sortProg_env_0 : sem_env v :=
  write_cons (mlit "Fail") (LENGTH [ast.Atapp [ast.Atapp [] (Short (mlit "char"))] (Short (mlit "list"))],ExnStamp 4) poly_array_sortProg_env
/- HOL4: length_v =
  Recclosure (merge_env poly_array_sortProg_env_0 init_env)
    [(«length»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App (Arith Add IntT) [App Opapp [Var (Short «length»); Var (Short «v1»)]; Lit (IntLit 1)])])] «length» -/
def length_v : v :=
  Recclosure (merge_env poly_array_sortProg_env_0 init_env) [((mlit "length"),(mlit "v3"), ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "[]"))) [],ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")], ast.App (ast.Arith ast.Add IntT) [ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 1)])])] (mlit "length")
/- HOL4: poly_array_sortProg_env_1 = write «length» length_v poly_array_sortProg_env_0 -/
def poly_array_sortProg_env_1 : sem_env v :=
  write (mlit "length") length_v poly_array_sortProg_env_0
/- HOL4: poly_array_sortProg_env_2 =
  write_cons «Recordtypeinit_state» (1,TypeStamp «Recordtypeinit_state» 3 0) poly_array_sortProg_env_1 -/
def poly_array_sortProg_env_2 : sem_env v :=
  write_cons (mlit "Recordtypeinit_state") (1,TypeStamp (mlit "Recordtypeinit_state") 3 0) poly_array_sortProg_env_1
/- HOL4: recordtypeinit_stateseldefarr_v =
  Closure (merge_env poly_array_sortProg_env_2 init_env) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Recordtypeinit_state»)) [Pvar «v1»],Var (Short «v1»))]) -/
def recordtypeinit_stateseldefarr_v : v :=
  Closure (merge_env poly_array_sortProg_env_2 init_env) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: poly_array_sortProg_env_3 =
  write «recordtypeinit_stateseldefarr» recordtypeinit_stateseldefarr_v poly_array_sortProg_env_2 -/
def poly_array_sortProg_env_3 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefarr") recordtypeinit_stateseldefarr_v poly_array_sortProg_env_2
/- HOL4: recordtypeinit_stateseldefarr_fupd_v =
  Closure (merge_env poly_array_sortProg_env_3 init_env) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Recordtypeinit_state»)) [Pvar «v1»],
            Con (SOME (Short «Recordtypeinit_state»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def recordtypeinit_stateseldefarr_fupd_v : v :=
  Closure (merge_env poly_array_sortProg_env_3 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Recordtypeinit_state"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypeinit_state"))) [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]))
/- HOL4: poly_array_sortProg_env_4 =
  write «recordtypeinit_stateseldefarr_fupd» recordtypeinit_stateseldefarr_fupd_v poly_array_sortProg_env_3 -/
def poly_array_sortProg_env_4 : sem_env v :=
  write (mlit "recordtypeinit_stateseldefarr_fupd") recordtypeinit_stateseldefarr_fupd_v poly_array_sortProg_env_3
/- HOL4: poly_array_sortProg_env_5 =
  write_cons «Recordtypestate_refs» (1,TypeStamp «Recordtypestate_refs» 4 0) poly_array_sortProg_env_4 -/
def poly_array_sortProg_env_5 : sem_env v :=
  write_cons (mlit "Recordtypestate_refs") (1,TypeStamp (mlit "Recordtypestate_refs") 4 0) poly_array_sortProg_env_4
/- HOL4: recordtypestate_refsseldefarr_v =
  Closure (merge_env poly_array_sortProg_env_5 init_env) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Recordtypestate_refs»)) [Pvar «v1»],Var (Short «v1»))]) -/
def recordtypestate_refsseldefarr_v : v :=
  Closure (merge_env poly_array_sortProg_env_5 init_env) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: poly_array_sortProg_env_6 =
  write «recordtypestate_refsseldefarr» recordtypestate_refsseldefarr_v poly_array_sortProg_env_5 -/
def poly_array_sortProg_env_6 : sem_env v :=
  write (mlit "recordtypestate_refsseldefarr") recordtypestate_refsseldefarr_v poly_array_sortProg_env_5
/- HOL4: recordtypestate_refsseldefarr_fupd_v =
  Closure (merge_env poly_array_sortProg_env_6 init_env) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Recordtypestate_refs»)) [Pvar «v1»],
            Con (SOME (Short «Recordtypestate_refs»)) [App Opapp [Var (Short «v2»); Var (Short «v1»)]])])) -/
def recordtypestate_refsseldefarr_fupd_v : v :=
  Closure (merge_env poly_array_sortProg_env_6 init_env) (mlit "v2") (ast.Fun (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon (some (Short (mlit "Recordtypestate_refs"))) [ast.Pvar (mlit "v1")], ast.Con (some (Short (mlit "Recordtypestate_refs"))) [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))]])]))
/- HOL4: poly_array_sortProg_env_7 =
  write «recordtypestate_refsseldefarr_fupd» recordtypestate_refsseldefarr_fupd_v poly_array_sortProg_env_6 -/
def poly_array_sortProg_env_7 : sem_env v :=
  write (mlit "recordtypestate_refsseldefarr_fupd") recordtypestate_refsseldefarr_fupd_v poly_array_sortProg_env_6
/- HOL4: poly_array_sortProg_env_8 =
  write_cons «M_failure» (1,TypeStamp «M_failure» 5 1)
    (write_cons «M_success» (1,TypeStamp «M_success» 5 0) poly_array_sortProg_env_7) -/
def poly_array_sortProg_env_8 : sem_env v :=
  write_cons (mlit "M_failure") (1,TypeStamp (mlit "M_failure") 5 1) (write_cons (mlit "M_success") (1,TypeStamp (mlit "M_success") 5 0) poly_array_sortProg_env_7)
/- HOL4: fst_v =
  Closure (merge_env poly_array_sortProg_env_8 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def fst_v : v :=
  Closure (merge_env poly_array_sortProg_env_8 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v2")))])
/- HOL4: poly_array_sortProg_env_9 = write «fst» fst_v poly_array_sortProg_env_8 -/
def poly_array_sortProg_env_9 : sem_env v :=
  write (mlit "fst") fst_v poly_array_sortProg_env_8
/- HOL4: snd_v =
  Closure (merge_env poly_array_sortProg_env_9 init_env) «v3»
    (Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def snd_v : v :=
  Closure (merge_env poly_array_sortProg_env_9 init_env) (mlit "v3") (ast.Mat (ast.Var (Short (mlit "v3"))) [(ast.Pcon none [ast.Pvar (mlit "v2"), ast.Pvar (mlit "v1")],ast.Var (Short (mlit "v1")))])
/- HOL4: poly_array_sortProg_env_10 = write «snd» snd_v poly_array_sortProg_env_9 -/
def poly_array_sortProg_env_10 : sem_env v :=
  write (mlit "snd") snd_v poly_array_sortProg_env_9
/- HOL4: run_quicksort_v =
  Closure (merge_env poly_array_sortProg_env_10 init_env) «v2_cmp_»
    (Fun «v1_l_»
       (Let (SOME «arr») (App Opref [App AallocEmpty [Con NONE []]])
          (Letrec
             [(«scan_lower»,«v2»,
               Fun «v4»
                 (Fun «v3»
                    (Let (SOME «v1») (App Asub [App Opderef [Var (Short «arr»)]; Var (Short «v3»)])
                       (If (App Opapp [App Opapp [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v4»)])
                          (App Opapp
                             [App Opapp [App Opapp [Var (Short «scan_lower»); Var (Short «v2»)]; Var (Short «v4»)];
                              App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]]) (Var (Short «v3»))))))]
             (Letrec
                [(«scan_upper»,«v2»,
                  Fun «v3»
                    (Fun «v4»
                       (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Var (Short «v4»))
                          (Let (SOME «v1»)
                             (App Asub
                                [App Opderef [Var (Short «arr»)];
                                 App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]])
                             (If (App Opapp [App Opapp [Var (Short «v2»); Var (Short «v3»)]; Var (Short «v1»)])
                                (App Opapp
                                   [App Opapp [App Opapp [Var (Short «scan_upper»); Var (Short «v2»)]; Var (Short «v3»)];
                                    App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]])
                                (App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]))))))]
                (Letrec
                   [(«partition_helper»,«v8»,
                     Fun «v10»
                       (Fun «v9»
                          (Fun «v7»
                             (If (App (Test (Compare Leq) IntT) [Var (Short «v7»); Var (Short «v9»)]) (Var (Short «v7»))
                                (Let (SOME «v6»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «scan_lower»); Var (Short «v8»)]; Var (Short «v10»)];
                                       Var (Short «v9»)])
                                   (Let (SOME «v5»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «scan_upper»); Var (Short «v8»)]; Var (Short «v10»)];
                                          Var (Short «v7»)])
                                      (If (App (Test (Compare Lt) IntT) [Var (Short «v6»); Var (Short «v5»)])
                                         (Let (SOME «v4») (App Asub [App Opderef [Var (Short «arr»)]; Var (Short «v6»)])
                                            (Let (SOME «v3»)
                                               (App Asub [App Opderef [Var (Short «arr»)]; Var (Short «v5»)])
                                               (Let (SOME «v2»)
                                                  (App Aupdate
                                                     [App Opderef [Var (Short «arr»)]; Var (Short «v6»);
                                                      Var (Short «v3»)])
                                                  (Let (SOME «v1»)
                                                     (App Aupdate
                                                        [App Opderef [Var (Short «arr»)]; Var (Short «v5»);
                                                         Var (Short «v4»)])
                                                     (App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «partition_helper»); Var (Short «v8»)];
                                                               Var (Short «v10»)]; Var (Short «v6»)]; Var (Short «v5»)])))))
                                         (Var (Short «v5»)))))))))]
                   (Letrec
                      [(«quicksort_aux»,«v4»,
                        Fun «v5»
                          (Fun «v6»
                             (If (App (Test (Compare Geq) IntT) [Var (Short «v5»); Var (Short «v6»)]) (Con NONE [])
                                (Let (SOME «v3») (App Asub [App Opderef [Var (Short «arr»)]; Var (Short «v5»)])
                                   (Let (SOME «v2»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «partition_helper»); Var (Short «v4»)];
                                                Var (Short «v3»)]; Var (Short «v5»)];
                                          App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]])
                                      (If
                                         (Log Andalso
                                            (App (Test (Compare Geq) IntT) [Var (Short «v2»); Var (Short «v5»)])
                                            (App (Test (Compare Lt) IntT) [Var (Short «v2»); Var (Short «v6»)]))
                                         (Let (SOME «v1»)
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «quicksort_aux»); Var (Short «v4»)];
                                                   Var (Short «v5»)]; Var (Short «v2»)])
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «quicksort_aux»); Var (Short «v4»)];
                                                   App (Arith Add IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                                                Var (Short «v6»)])) (Con NONE [])))))))]
                      (Letrec
                         [(«array_get_aux»,«v3»,
                           Fun «v4»
                             (If (App (Test (Compare Geq) IntT) [Var (Short «v4»); Var (Short «v3»)])
                                (Con (SOME (Short «[]»)) [])
                                (Let (SOME «v2»)
                                   (App Opapp
                                      [App Opapp [Var (Short «array_get_aux»); Var (Short «v3»)];
                                       App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]])
                                   (Let (SOME «v1») (App Asub [App Opderef [Var (Short «arr»)]; Var (Short «v4»)])
                                      (Con (SOME (Short «::»)) [Var (Short «v1»); Var (Short «v2»)])))))]
                         (Let (SOME «array_get»)
                            (Fun «v2»
                               (Let (SOME «v1») (App Alength [App Opderef [Var (Short «arr»)]])
                                  (App Opapp [App Opapp [Var (Short «array_get_aux»); Var (Short «v1»)]; Lit (IntLit 0)])))
                            (Letrec
                               [(«array_set_aux»,«v5»,
                                 Fun «v4»
                                   (Mat (Var (Short «v4»))
                                      [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Con NONE []);
                                       (Pcon (SOME (Short «::»)) (MAP Pvar [«v3»; «v2»]),
                                        Let (SOME «v1»)
                                          (App Aupdate
                                             [App Opderef [Var (Short «arr»)]; Var (Short «v5»); Var (Short «v3»)])
                                          (App Opapp
                                             [App Opapp
                                                [Var (Short «array_set_aux»);
                                                 App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]];
                                              Var (Short «v2»)]))]))]
                               (Let (SOME «array_set»)
                                  (Fun «v1»
                                     (App Opapp
                                        [App Opapp [Var (Short «array_set_aux»); Lit (IntLit 0)]; Var (Short «v1»)]))
                                  (Let (SOME «quicksort»)
                                     (Fun «v6»
                                        (Fun «v7»
                                           (Mat (Var (Short «v7»))
                                              [(Pcon (SOME (Short «[]»)) (MAP Pvar []),Con (SOME (Short «[]»)) []);
                                               (Pcon (SOME (Short «::»)) (MAP Pvar [«v5»; «v4»]),
                                                Let (SOME «v3»)
                                                  (App Opassign
                                                     [Var (Short «arr»);
                                                      App Aalloc
                                                        [App Opapp
                                                           [Var (Short «length»);
                                                            Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]];
                                                         Var (Short «v5»)]])
                                                  (Let (SOME «v2»)
                                                     (App Opapp
                                                        [Var (Short «array_set»);
                                                         Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v4»)]])
                                                     (Let (SOME «v1»)
                                                        (App Opapp
                                                           [App Opapp
                                                              [App Opapp [Var (Short «quicksort_aux»); Var (Short «v6»)];
                                                               Lit (IntLit 0)];
                                                            App Opapp [Var (Short «length»); Var (Short «v4»)]])
                                                        (App Opapp [Var (Short «array_get»); Con NONE []]))))])))
                                     (handle_all
                                        (Con (SOME (Short «M_success»))
                                           [App Opapp
                                              [App Opapp [Var (Short «quicksort»); Var (Short «v1_l_»)];
                                               Var (Short «v2_cmp_»)]]) «M_failure»)))))))))))) -/
def run_quicksort_v : v :=
  Closure (merge_env poly_array_sortProg_env_10 init_env) (mlit "v2_cmp_") (ast.Fun (mlit "v1_l_") (ast.Let (some (mlit "arr")) (ast.App Opref [ast.App AallocEmpty [ast.Con none []]]) (ast.Letrec [((mlit "scan_lower"),(mlit "v2"), ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "scan_lower")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]) (ast.Var (Short (mlit "v3")))))))] (ast.Letrec [((mlit "scan_upper"),(mlit "v2"), ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v4"))) (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "scan_upper")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]))))))] (ast.Letrec [((mlit "partition_helper"),(mlit "v8"), ast.Fun (mlit "v10") (ast.Fun (mlit "v9") (ast.Fun (mlit "v7") (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v9"))]) (ast.Var (Short (mlit "v7"))) (ast.Let (some (mlit "v6")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "scan_lower")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v9"))]) (ast.Let (some (mlit "v5")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "scan_upper")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v7"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v4")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v6"))]) (ast.Let (some (mlit "v3")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v2")) (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "partition_helper")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))]))))) (ast.Var (Short (mlit "v5"))))))))))] (ast.Letrec [((mlit "quicksort_aux"),(mlit "v4"), ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v6"))]) (ast.Con none []) (ast.Let (some (mlit "v3")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v2")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "partition_helper")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v6")), ast.Lit (ast.IntLit 1)]]) (ast.If (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v5"))]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v6"))])) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "quicksort_aux")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "quicksort_aux")), ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v6"))])) (ast.Con none [])))))))] (ast.Letrec [((mlit "array_get_aux"),(mlit "v3"), ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit "v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array_get_aux")), ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]) (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v4"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))])))))] (ast.Let (some (mlit "array_get")) (ast.Fun (mlit "v2") (ast.Let (some (mlit "v1")) (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "arr"))]]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array_get_aux")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)]))) (ast.Letrec [((mlit "array_set_aux"),(mlit "v5"), ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Con none []), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array_set_aux")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v2"))]))]))] (ast.Let (some (mlit "array_set")) (ast.Fun (mlit "v1") (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array_set_aux")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v1"))])) (ast.Let (some (mlit "quicksort")) (ast.Fun (mlit "v6") (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v5"), (mlit "v4")]), ast.Let (some (mlit "v3")) (ast.App Opassign [ast.Var (Short (mlit "arr")), ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "length")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]], ast.Var (Short (mlit "v5"))]]) (ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "array_set")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "quicksort_aux")), ast.Var (Short (mlit "v6"))], ast.Lit (ast.IntLit 0)], ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v4"))]]) (ast.App Opapp [ast.Var (Short (mlit "array_get")), ast.Con none []]))))]))) (handle_all (ast.Con (some (Short (mlit "M_success"))) [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "quicksort")), ast.Var (Short (mlit "v1_l_"))], ast.Var (Short (mlit "v2_cmp_"))]]) (mlit "M_failure")))))))))))))
/- HOL4: poly_array_sortProg_env_11 = write «run_quicksort» run_quicksort_v poly_array_sortProg_env_10 -/
def poly_array_sortProg_env_11 : sem_env v :=
  write (mlit "run_quicksort") run_quicksort_v poly_array_sortProg_env_10
/- HOL4: qsort_v =
  Closure (merge_env poly_array_sortProg_env_11 init_env) «v4»
    (Fun «v5»
       (Mat (App Opapp [App Opapp [Var (Short «run_quicksort»); Var (Short «v5»)]; Var (Short «v4»)])
          [(Pcon (SOME (Short «M_success»)) [Pvar «v3»],Var (Short «v3»))])) -/
def qsort_v : v :=
  Closure (merge_env poly_array_sortProg_env_11 init_env) (mlit "v4") (ast.Fun (mlit "v5") (ast.Mat (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "run_quicksort")), ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v4"))]) [(ast.Pcon (some (Short (mlit "M_success"))) [ast.Pvar (mlit "v3")],ast.Var (Short (mlit "v3")))]))
/- HOL4: poly_array_sortProg_env_12 = write «qsort» qsort_v poly_array_sortProg_env_11 -/
def poly_array_sortProg_env_12 : sem_env v :=
  write (mlit "qsort") qsort_v poly_array_sortProg_env_11
/- HOL4: ∀ffi po.
    poly_array_sortProg_st (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def poly_array_sortProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 4, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    poly_array_sortProg_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def poly_array_sortProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 3, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    poly_array_sortProg_st_1 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def poly_array_sortProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 4, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    poly_array_sortProg_st_2 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def poly_array_sortProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 5, next_exn_stamp := 5, ptr_eq_oracle := x.2}
/- HOL4: ∀ffi po.
    poly_array_sortProg_st_3 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 6; next_exn_stamp := 5; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
def poly_array_sortProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : state φ :=
  {ml_prog.init_state x.1 with refs := [], next_type_stamp := 6, next_exn_stamp := 5, ptr_eq_oracle := x.2}

private structure TemporaryCode where
  temp_snd_code : ast.exp
  temp_recordtypestate_refsseldefarr_fupd_code : ast.exp
  temp_recordtypestate_refsseldefarr_code : ast.exp
  temp_recordtypeinit_stateseldefarr_fupd_code : ast.exp
  temp_recordtypeinit_stateseldefarr_code : ast.exp
  temp_qsort_code : ast.exp
  temp_fst_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: poly_array_sortProg$@temp____snd_code____ : exp -/
def temp_snd_code : ast.exp := temporaryCode.temp_snd_code
/- HOL4: poly_array_sortProg$@temp____recordtypestate_refsseldefarr_fupd_code____ : exp -/
def temp_recordtypestate_refsseldefarr_fupd_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefarr_fupd_code
/- HOL4: poly_array_sortProg$@temp____recordtypestate_refsseldefarr_code____ : exp -/
def temp_recordtypestate_refsseldefarr_code : ast.exp := temporaryCode.temp_recordtypestate_refsseldefarr_code
/- HOL4: poly_array_sortProg$@temp____recordtypeinit_stateseldefarr_fupd_code____ : exp -/
def temp_recordtypeinit_stateseldefarr_fupd_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefarr_fupd_code
/- HOL4: poly_array_sortProg$@temp____recordtypeinit_stateseldefarr_code____ : exp -/
def temp_recordtypeinit_stateseldefarr_code : ast.exp := temporaryCode.temp_recordtypeinit_stateseldefarr_code
/- HOL4: poly_array_sortProg$@temp____qsort_code____ : exp -/
def temp_qsort_code : ast.exp := temporaryCode.temp_qsort_code
/- HOL4: poly_array_sortProg$@temp____fst_code____ : exp -/
def temp_fst_code : ast.exp := temporaryCode.temp_fst_code
/- HOL4: ∀f l. state_refs l with arr updated_by f = state_refs (f l) -/
def state_refs.arr_fupd (g : List α → List β) (s : state_refs α) : state_refs β := ⟨g s.arr⟩
/- HOL4: ∀a0 f. state_refs_CASE (state_refs a0) f = f a0 -/
def state_refs_CASE {ρ : Type} (z : state_refs α) (h0 : (List α) → ρ) : ρ :=
  match z with
  | .mk x0 => h0 x0
/- HOL4: ∀f0 a0. state_refs_size f0 (state_refs a0) = 1 + list_size f0 a0 -/
/- HOL4: ∀f0 a0. state_refs_size f0 (state_refs a0) = 1 + list_size f0 a0 -/
def state_refs_size (f0 : α → Nat) : state_refs α → Nat
  | .mk x0 => 1 + list_size f0 x0
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
private structure state_refsBij (α : Type) where
  abs : ((List α)) → state_refs α
  rep : state_refs α → ((List α))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def state_refsFrom {α : Type} : ((List α)) → state_refs α
  | (x0) => .mk x0
private def state_refsTo {α : Type} : state_refs α → ((List α))
  | .mk x0 => (x0)
/- HOL4: state_refsMAP f (state_refs a0) = state_refs (MAP f a0)
   state_refsSET (state_refs a0) = set a0 -/
structure Aux.StateRefsFamily where
  bij : (α : Type) → state_refsBij α
  natural : ∀ {α β : Type} (f : α → β) (xs : List α),
    (bij β).abs (((bij α).rep ⟨xs⟩).map f) = ⟨xs.map f⟩
  support : ∀ {α : Type} (xs : List α) (x : α), x ∈ (bij α).rep ⟨xs⟩ ↔ x ∈ xs
def Aux.stateRefsFamily : Aux.StateRefsFamily :=
  Classical.choice ⟨{
    bij := fun _ => ⟨state_refsFrom, state_refsTo, by intro x; rfl, by intro y; rfl⟩
    natural := by intros; rfl
    support := by intros; rfl
  }⟩
private def state_refsChoice (α : Type) := Aux.stateRefsFamily.bij α
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def state_refs_ABS := (state_refsChoice α).abs
/- HOL4: (∀a. state_refs_ABS (state_refs_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_refs_REP (state_refs_ABS r) = r -/
def state_refs_REP := (state_refsChoice α).rep
/- HOL4: state_refs_CONS = state_refs_ABS -/
/- HOL4: state_refs_CONS = state_refs_ABS -/
def state_refs_CONS := (state_refsChoice α).abs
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
/- HOL4: ∀f l. init_state l with arr updated_by f = init_state (f l) -/
def init_state.arr_fupd (g : List α → List β) (s : init_state α) : init_state β := ⟨g s.arr⟩
/- HOL4: ∀a0 f. init_state_CASE (init_state a0) f = f a0 -/
def init_state_CASE {ρ : Type} (z : init_state α) (h0 : (List α) → ρ) : ρ :=
  match z with
  | .mk x0 => h0 x0
/- HOL4: ∀f0 a0. init_state_size f0 (init_state a0) = 1 + list_size f0 a0 -/
/- HOL4: ∀f0 a0. init_state_size f0 (init_state a0) = 1 + list_size f0 a0 -/
def init_state_size (f0 : α → Nat) : init_state α → Nat
  | .mk x0 => 1 + list_size f0 x0
/- HOL4: (∀a. init_state_ABS (init_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ init_state_REP (init_state_ABS r) = r -/
private structure init_stateBij (α : Type) where
  abs : ((List α)) → init_state α
  rep : init_state α → ((List α))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def init_stateFrom {α : Type} : ((List α)) → init_state α
  | (x0) => .mk x0
private def init_stateTo {α : Type} : init_state α → ((List α))
  | .mk x0 => (x0)
/- HOL4: init_stateMAP f (init_state a0) = init_state (MAP f a0)
   init_stateSET (init_state a0) = set a0 -/
structure Aux.InitStateFamily where
  bij : (α : Type) → init_stateBij α
  natural : ∀ {α β : Type} (f : α → β) (xs : List α),
    (bij β).abs (((bij α).rep ⟨xs⟩).map f) = ⟨xs.map f⟩
  support : ∀ {α : Type} (xs : List α) (x : α), x ∈ (bij α).rep ⟨xs⟩ ↔ x ∈ xs
def Aux.initStateFamily : Aux.InitStateFamily :=
  Classical.choice ⟨{
    bij := fun _ => ⟨init_stateFrom, init_stateTo, by intro x; rfl, by intro y; rfl⟩
    natural := by intros; rfl
    support := by intros; rfl
  }⟩
private def init_stateChoice (α : Type) := Aux.initStateFamily.bij α
/- HOL4: (∀a. init_state_ABS (init_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ init_state_REP (init_state_ABS r) = r -/
def init_state_ABS := (init_stateChoice α).abs
/- HOL4: (∀a. init_state_ABS (init_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ init_state_REP (init_state_ABS r) = r -/
def init_state_REP := (init_stateChoice α).rep
/- HOL4: init_state_CONS = init_state_ABS -/
/- HOL4: init_state_CONS = init_state_ABS -/
def init_state_CONS := (init_stateChoice α).abs
/- HOL4: ∀f. state_refsMAP f = state_refs_ABS ∘ MAP f ∘ state_refs_REP -/
/- HOL4: ∀f. state_refsMAP f = state_refs_ABS ∘ MAP f ∘ state_refs_REP -/
def state_refsMAP (f : α → β) (x : state_refs α) : state_refs β := state_refs_ABS ((state_refs_REP x).map f)
/- HOL4: state_refsSET = (BIMG $= ∘ set) ∘ state_refs_REP -/
/- HOL4: state_refsSET = (BIMG $= ∘ set) ∘ state_refs_REP -/
def state_refsSET (x : state_refs α) : set α := fun y => y ∈ state_refs_REP x
/- HOL4: state_refsREL =
  (λR x y. ∃z. (∀p. p ∈ state_refsSET z ⇒ R (FST p) (SND p)) ∧ state_refsMAP FST z = x ∧ state_refsMAP SND z = y) -/
/- HOL4: state_refsREL =
  (λR x y. ∃z. (∀p. p ∈ state_refsSET z ⇒ R (FST p) (SND p)) ∧ state_refsMAP FST z = x ∧ state_refsMAP SND z = y) -/
def state_refsREL (r : α → β → Prop) (x : state_refs α) (y : state_refs β) := LIST_REL r (state_refs_REP x) (state_refs_REP y)
/- HOL4: ∀f. init_stateMAP f = init_state_ABS ∘ MAP f ∘ init_state_REP -/
/- HOL4: ∀f. init_stateMAP f = init_state_ABS ∘ MAP f ∘ init_state_REP -/
def init_stateMAP (f : α → β) (x : init_state α) : init_state β := init_state_ABS ((init_state_REP x).map f)
/- HOL4: init_stateSET = (BIMG $= ∘ set) ∘ init_state_REP -/
/- HOL4: init_stateSET = (BIMG $= ∘ set) ∘ init_state_REP -/
def init_stateSET (x : init_state α) : set α := fun y => y ∈ init_state_REP x
/- HOL4: init_stateREL =
  (λR x y. ∃z. (∀p. p ∈ init_stateSET z ⇒ R (FST p) (SND p)) ∧ init_stateMAP FST z = x ∧ init_stateMAP SND z = y) -/
/- HOL4: init_stateREL =
  (λR x y. ∃z. (∀p. p ∈ init_stateSET z ⇒ R (FST p) (SND p)) ∧ init_stateMAP FST z = x ∧ init_stateMAP SND z = y) -/
def init_stateREL (r : α → β → Prop) (x : init_state α) (y : init_state β) := LIST_REL r (init_state_REP x) (init_state_REP y)

/- HOL4: ∀ l n e x . (Msub e n l = M_success x) ⇔ n < LENGTH l ∧ (x = EL n l) -/
theorem Msub_Success [Nonempty α] :
    ∀ (l : List α) n (e : β) x,
      Msub e n l = M_success x ↔ n < l.length ∧ x = EL n l := by
  intro xs n e x
  induction xs generalizing n with
  | nil => simp [Msub]
  | cons y ys ih =>
    cases n <;> simp [Msub,EL,HD,TL,ih,eq_comm]

/- HOL4: ∀ l n x e res . (Mupdate e x n l = M_success res)
  ⇔ (n < LENGTH l ∧ (res = LUPDATE x n l)) -/
theorem Mupdate_Success :
    ∀ (l : List α) n x (e : β) res,
      Mupdate e x n l = M_success res ↔ n < l.length ∧ res = LUPDATE x n l := by
  intro xs n x e
  induction xs generalizing n with
  | nil => simp [Mupdate]
  | cons y ys ih =>
    cases n with
    | zero => simp [Mupdate,LUPDATE,eq_comm]
    | succ n =>
      intro r
      rw [Mupdate]
      cases h : Mupdate e x n ys with
      | M_success z =>
        obtain ⟨hl,rfl⟩ := (ih _ _).mp h
        simp [LUPDATE,hl,eq_comm]
      | M_failure z =>
        have hn : ¬ n < ys.length := by
          intro t
          have g := (ih n _).mpr ⟨t,rfl⟩
          rw [h] at g
          contradiction
        simp [hn]

/- HOL4: ∀ r . strict_weak_order r ⇔
    (∀ x y. r x y ⇒ ¬ r y x) ∧
    transitive (λ x y. ¬ r y x) -/
theorem strict_weak_order_alt :
    ∀ r : α → α → Prop, strict_weak_order r ↔
      (∀ x y, r x y → ¬ r y x) ∧ transitive (fun x y => ¬ r y x) := by
  intro r
  unfold strict_weak_order transitive
  constructor
  · rintro ⟨t,a,k⟩
    refine ⟨a,?_⟩
    intro x y z hy hz g
    by_cases h : r x y
    · exact hz (t _ _ _ g h)
    by_cases e : r y z
    · exact hy (t _ _ _ e g)
    exact (k x y z ⟨h,hy⟩ ⟨e,hz⟩).2 g
  · rintro ⟨a,t⟩
    refine ⟨?_,a,?_⟩
    · intro x y z h g
      apply Classical.byContradiction
      intro hn
      exact t y z x (a _ _ g) hn h
    · rintro x y z ⟨h,g⟩ ⟨k,l⟩
      exact ⟨t z y x k h,t x y z g l⟩

/- HOL4: ∀ r . strict_weak_order r ⇒ irreflexive r -/
theorem strict_weak_order_irreflexive :
    ∀ r : α → α → Prop, strict_weak_order r → irreflexive r := by
  exact fun _ h x g => h.2.1 x x g g

/- HOL4: ∀ n l new . n < LENGTH l ⇒
    (TAKE (n + 1) (LUPDATE new n l) = TAKE n l ++ [new]) -/
theorem TAKE_LUPDATE_LAST :
    ∀ n (l : List α) new, n < l.length →
      TAKE (n + 1) (LUPDATE new n l) = TAKE n l ++ [new] := by
  intro n l x h
  induction n generalizing l with
  | zero => cases l <;> simp_all [TAKE,LUPDATE]
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons y ys =>
      simp only [TAKE,LUPDATE,List.take_succ_cons,List.cons_append,List.cons.injEq,true_and]
      exact ih ys (by simpa using h)

/- HOL4: ∀ middle a b . PERM ([a] ++ middle ++ [b]) ([b] ++ middle ++ [a]) -/
theorem PERM_SWAP_FIRST_LAST :
    ∀ (middle : List α) a b, PERM ([a] ++ middle ++ [b]) ([b] ++ middle ++ [a]) := by
  intro m a b
  rw [Aux.PERM_iff]
  simp only [List.singleton_append,List.cons_append]
  exact (List.Perm.cons a (List.perm_append_comm (l₁ := m) (l₂ := [b]))).trans
    ((List.Perm.swap b a m).trans (List.Perm.cons b (List.perm_append_comm (l₁ := [a]) (l₂ := m))))

/- HOL4: ∀ l n m . n ≤ m ∧ m ≤ LENGTH l ⇒
        (DROP n (TAKE m l) = TAKE (m - n) (DROP n l)) -/
theorem drop_take :
    ∀ (l : List α) n m, n ≤ m ∧ m ≤ l.length →
      DROP n (TAKE m l) = TAKE (m - n) (DROP n l) := by
  intro l n m _
  exact List.drop_take

/- HOL4: ∀ l1 l2 n1 n2 .
    n1 < LENGTH l1 ∧ n2 < LENGTH l1 ∧ n1 ≤ n2 ⇒
    (PERM l1 l2 ⇔ PERM (LUPDATE (EL n1 l1) n2 (LUPDATE (EL n2 l1) n1 l1)) l2) -/
theorem PERM_LUPDATE_SWAP [Nonempty α] :
    ∀ (l1 l2 : List α) n1 n2, n1 < l1.length ∧ n2 < l1.length ∧ n1 ≤ n2 →
      (PERM l1 l2 ↔ PERM (LUPDATE (EL n1 l1) n2 (LUPDATE (EL n2 l1) n1 l1)) l2) := by
  intro xs ys i j h
  rw [Aux.PERM_iff, Aux.PERM_iff]
  suffices xs.Perm (LUPDATE (EL i xs) j (LUPDATE (EL j xs) i xs)) from
    ⟨fun g => this.symm.trans g,fun g => this.trans g⟩
  induction xs generalizing i j with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [LUPDATE,EL,HD]
      | succ j =>
        simp only [LUPDATE,EL,HD,TL]
        have hj : j < xs.length := by simpa using h.2.1
        clear h ih
        induction xs generalizing j with
        | nil => simp at hj
        | cons y ys ih =>
          cases j with
          | zero => simpa [LUPDATE,EL,HD] using List.Perm.swap y x ys
          | succ j =>
            simp only [LUPDATE,EL,TL]
            exact (List.Perm.swap y x _).trans
              ((List.Perm.cons y (ih j (by simpa using hj))).trans (List.Perm.swap _ y _))
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [LUPDATE,EL,TL]
        exact List.Perm.cons x (ih i j (by simpa using h))

/- HOL4: ∀ l n . n < LENGTH l ∧ n ≠ 0 ⇒
    (LAST (TAKE n l) = EL (n - 1) l) -/
theorem LAST_TAKE [Nonempty α] :
    ∀ (l : List α) n, n < l.length ∧ n ≠ 0 → LAST (TAKE n l) = EL (n - 1) l := by
  intro l n h
  induction l generalizing n with
  | nil => simp at h
  | cons a xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp [TAKE,LAST,EL,HD]
      | succ n =>
        have t := ih (n+1) ⟨by simpa using h.1,by omega⟩
        cases xs <;> simp_all [TAKE,LAST,EL,TL]

/- HOL4: ∀ n m l l' .
    n ≤ m ∧ m ≤ LENGTH l ∧
    (∀ k . k < n ⇒ (EL k l = EL k l')) ∧
    (∀ k . k ≥ m ∧ k < LENGTH l ⇒ (EL k l = EL k l')) ∧
    PERM l l'
  ⇒ PERM (DROP n (TAKE m l)) (DROP n (TAKE m l')) -/
theorem PERM_narrow_lemma [Nonempty α] :
    ∀ n m (l l' : List α),
      n ≤ m ∧ m ≤ l.length ∧ (∀ k, k < n → EL k l = EL k l') ∧
      (∀ k, k ≥ m ∧ k < l.length → EL k l = EL k l') ∧ PERM l l' →
      PERM (DROP n (TAKE m l)) (DROP n (TAKE m l')) := by
  rintro n m l r ⟨h,k,a,b,p⟩
  have get (xs : List α) (i : Nat) (h : i < xs.length) : xs.get ⟨i,h⟩ = EL i xs := by
    induction i generalizing xs with
    | zero => cases xs with
      | nil => simp at h
      | cons => rfl
    | succ i ih =>
      cases xs with
      | nil => simp at h
      | cons x xs => exact ih xs (by simpa using h)
  rw [Aux.PERM_iff] at p ⊢
  have le := p.length_eq
  have left : l.take n = r.take n := by
    apply List.ext_getElem
    · simp [le]
    · intro i g t
      simp only [List.length_take] at g t
      rw [List.getElem_take,List.getElem_take]
      exact (get l i _).trans ((a i (by omega)).trans (get r i _).symm)
  have right : l.drop m = r.drop m := by
    apply List.ext_getElem
    · simp [le]
    · intro i g t
      simp only [List.length_drop] at g t
      rw [List.getElem_drop,List.getElem_drop]
      exact (get l _ _).trans ((b (m+i) (by omega)).trans (get r _ _).symm)
  have dec (s : List α) : s.take n ++ (s.take m).drop n ++ s.drop m = s := by
    have e := List.take_append_drop n (s.take m)
    rw [List.take_take,Nat.min_eq_left h] at e
    rw [e,List.take_append_drop]
  have pp : (l.take n ++ (l.take m).drop n ++ l.drop m).Perm
      (r.take n ++ (r.take m).drop n ++ r.drop m) := by rw [dec,dec]; exact p
  rw [left,right,List.perm_append_right_iff,List.perm_append_left_iff] at pp
  exact pp

/- HOL4: ∀ n m l l' .
    n ≤ m ∧ m ≤ LENGTH l ∧
    (∀ k . k < n ⇒ (EL k l = EL k l')) ∧
    (∀ k . k ≥ m ∧ k < LENGTH l ⇒ (EL k l = EL k l')) ∧
    PERM l l'
  ⇒ (∀ k . k ≥ n ∧ k < m ⇒ ∃ k' . k' ≥ n ∧ k' < m ∧ (EL k l = EL k' l')) -/
theorem PERM_narrow_EL [Nonempty α] :
    ∀ n m (l l' : List α),
      n ≤ m ∧ m ≤ l.length ∧ (∀ k, k < n → EL k l = EL k l') ∧
      (∀ k, k ≥ m ∧ k < l.length → EL k l = EL k l') ∧ PERM l l' →
      ∀ k, k ≥ n ∧ k < m → ∃ k', k' ≥ n ∧ k' < m ∧ EL k l = EL k' l' := by
  intro n m l r h i g
  have get (xs : List α) (i : Nat) (h : i < xs.length) : xs.get ⟨i,h⟩ = EL i xs := by
    induction i generalizing xs with
    | zero => cases xs with
      | nil => simp at h
      | cons => rfl
    | succ i ih =>
      cases xs with
      | nil => simp at h
      | cons x xs => exact ih xs (by simpa using h)
  have p := (Aux.PERM_iff _ _).mp (PERM_narrow_lemma n m l r h)
  have e := ((Aux.PERM_iff _ _).mp h.2.2.2.2).length_eq
  obtain ⟨hn,hm,_⟩ := h
  have mem : EL i l ∈ (l.take m).drop n := by
    have b : i-n < ((l.take m).drop n).length := by simp; omega
    have t := List.getElem_mem b
    rw [List.getElem_drop,List.getElem_take] at t
    have hi : i < l.length := by omega
    rw [← get l i hi]
    simpa only [Nat.add_sub_of_le g.1,List.get_eq_getElem] using t
  obtain ⟨j,hj,t⟩ := List.getElem_of_mem (p.mem_iff.mp mem)
  unfold DROP TAKE at hj t
  simp only [List.length_drop,List.length_take] at hj
  rw [List.getElem_drop,List.getElem_take] at t
  exact ⟨n+j,by omega,by omega,t.symm.trans (get r _ _)⟩

/- HOL4: ∀ cmp pivot lb s new_lb s' .
    (scan_lower cmp pivot lb s = (M_success new_lb, s'))
  ⇒ lb < LENGTH s.arr ∧ lb ≤ new_lb ∧ new_lb < LENGTH s.arr -/
theorem scan_lower_index :
    ∀ (cmp : α → α → Prop) pivot lb s new_lb s',
      scan_lower cmp pivot lb s = (M_success new_lb, s') →
      lb < s.arr.length ∧ lb ≤ new_lb ∧ new_lb < s.arr.length := by
  intro c p l s r t h
  generalize hd : s.arr.length - l = d
  induction d using Nat.strongRecOn generalizing l with
  | ind d ih =>
    rw [scan_lower] at h
    split at h
    · split at h
      · have := ih (s.arr.length - (l+1)) (by omega) _ h rfl
        omega
      · cases h; omega
    · cases h

/- HOL4: ∀ cmp pivot lb s new_lb s' .
    (scan_lower cmp pivot lb s = (M_success new_lb, s'))
  ⇒ (s = s') ∧ ¬ cmp (EL new_lb s.arr) pivot ∧
    (∀ index . lb ≤ index ∧ index < new_lb ⇒ cmp (EL index s.arr) pivot) -/
theorem scan_lower_state [Nonempty α] :
    ∀ (cmp : α → α → Prop) pivot lb s new_lb s',
      scan_lower cmp pivot lb s = (M_success new_lb, s') →
      s = s' ∧ ¬ cmp (EL new_lb s.arr) pivot ∧
      ∀ index, lb ≤ index ∧ index < new_lb → cmp (EL index s.arr) pivot := by
  intro c p l s r t h
  have get (xs : List α) (i : Nat) (h : i < xs.length) : xs.get ⟨i,h⟩ = EL i xs := by
    induction i generalizing xs with
    | zero => cases xs with
      | nil => simp at h
      | cons => rfl
    | succ i ih =>
      cases xs with
      | nil => simp at h
      | cons x xs => exact ih xs (by simpa using h)
  generalize hd : s.arr.length - l = d
  induction d using Nat.strongRecOn generalizing l with
  | ind d ih =>
    rw [scan_lower] at h
    split at h
    · next hl =>
        rw [get _ _ hl] at h
        split at h
        · next g =>
            obtain ⟨e,n,k⟩ := ih (s.arr.length - (l+1)) (by omega) _ h rfl
            refine ⟨e,n,?_⟩
            intro i hi
            by_cases eq : i = l
            · exact eq.symm ▸ g
            · exact k i (by omega)
        · next g =>
            cases h
            exact ⟨rfl,g,fun i hi => by omega⟩
    · cases h

/- HOL4: ∀ cmp pivot ub s new_ub s' .
    (scan_upper cmp pivot ub s = (M_success new_ub, s'))
  ⇒ (new_ub < ub ∨ ((new_ub = 0) ∧ (ub = 0))) ∧ new_ub ≤ LENGTH s.arr -/
theorem scan_upper_index :
    ∀ (cmp : α → α → Prop) pivot ub s new_ub s',
      scan_upper cmp pivot ub s = (M_success new_ub, s') →
      (new_ub < ub ∨ new_ub = 0 ∧ ub = 0) ∧ new_ub ≤ s.arr.length := by
  intro c p u s r t h
  letI : Nonempty α := ⟨p⟩
  induction u with
  | zero =>
    rw [scan_upper] at h
    cases h
    exact ⟨Or.inr ⟨rfl,rfl⟩,Nat.zero_le _⟩
  | succ u ih =>
    rw [scan_upper] at h
    simp only [st_ex_bind, arr_sub, Marray_sub] at h
    cases e : Msub Subscript u s.arr with
    | M_failure x => simp [e] at h
    | M_success x =>
      have hu := ((Msub_Success _ _ _ _).mp e).1
      simp only [e] at h
      split at h
      · have := ih h
        omega
      · cases h
        omega

/- HOL4: ∀ cmp pivot ub s new_ub s'.
    (scan_upper cmp pivot ub s = (M_success new_ub, s'))
  ⇒ (s = s') ∧ (new_ub ≠ 0 ⇒ ¬ cmp pivot (EL new_ub s.arr)) ∧
    (∀ index . new_ub < index ∧ index < ub ⇒ cmp pivot (EL index s.arr)) -/
theorem scan_upper_state [Nonempty α] :
    ∀ (cmp : α → α → Prop) pivot ub s new_ub s',
      scan_upper cmp pivot ub s = (M_success new_ub, s') →
      s = s' ∧ (new_ub ≠ 0 → ¬ cmp pivot (EL new_ub s.arr)) ∧
      ∀ index, new_ub < index ∧ index < ub → cmp pivot (EL index s.arr) := by
  intro c p u s r t h
  induction u with
  | zero =>
    rw [scan_upper] at h
    cases h
    exact ⟨rfl,by simp,by intros; omega⟩
  | succ u ih =>
    rw [scan_upper] at h
    simp only [st_ex_bind, arr_sub, Marray_sub] at h
    cases e : Msub Subscript u s.arr with
    | M_failure x => simp [e] at h
    | M_success x =>
      obtain ⟨hu,rfl⟩ := (Msub_Success _ _ _ _).mp e
      simp only [e] at h
      split at h
      · next g =>
          obtain ⟨a,b,d⟩ := ih h
          refine ⟨a,b,?_⟩
          intro i hi
          by_cases eq : i = u
          · exact eq.symm ▸ g
          · exact d i (by omega)
      · next g =>
          cases h
          exact ⟨rfl,fun _ => g,fun i hi => by omega⟩

/- HOL4: ∀ cmp pivot lb ub s result s'.
    strict_weak_order cmp ∧
    ub ≤ LENGTH s.arr ∧ lb < ub ∧
    (∃ index . index ≥ lb ∧ index < ub ∧ ¬ cmp pivot (EL index s.arr)) ∧
    (partition_helper cmp pivot lb ub s = (M_success result, s'))
  ⇒ result ≥ lb ∧ result < ub ∧
    ¬ (cmp pivot (EL result s'.arr)) -/
theorem partition_helper_index [Nonempty α] :
    ∀ cmp pivot lb ub (s : state_refs α) result s',
      strict_weak_order cmp ∧ ub ≤ s.arr.length ∧ lb < ub ∧
      (∃ index, index ≥ lb ∧ index < ub ∧ ¬ cmp pivot (EL index s.arr)) ∧
      partition_helper cmp pivot lb ub s = (M_success result, s') →
      result ≥ lb ∧ result < ub ∧ ¬ cmp pivot (EL result s'.arr) := by
  rintro c p l u s r t ⟨hc,hu,hl,⟨k,kl,ku,nk⟩,h⟩
  induction u using Nat.strongRecOn generalizing l s k with
  | ind u ih =>
    rw [partition_helper,if_neg (by omega)] at h
    unfold st_ex_bind at h
    generalize ei : scan_lower c p l s = a at h
    rcases a with ⟨i|e,v⟩
    case M_failure => cases h
    obtain ⟨rfl,ni,low⟩ := scan_lower_state _ _ _ _ _ _ ei
    dsimp only at h
    generalize ej : scan_upper c p u s = b at h
    rcases b with ⟨j|e,v⟩
    case M_failure => cases h
    obtain ⟨rfl,nj,high⟩ := scan_upper_state _ _ _ _ _ _ ej
    dsimp only at h
    have hi := scan_lower_index _ _ _ _ _ _ ei
    have hj := scan_upper_index _ _ _ _ _ _ ej
    have kj : k ≤ j := Nat.le_of_not_lt fun lt => nk (high k ⟨lt,ku⟩)
    have gj : ¬c p (EL j s.arr) := by
      by_cases e : j = k
      · exact e.symm ▸ nk
      · exact nj (by omega)
    split at h
    case isFalse =>
      cases h
      exact ⟨by omega,by omega,gj⟩
    let x := EL i s.arr
    let y := EL j s.arr
    let z := LUPDATE y i s.arr
    let w : state_refs α := ⟨LUPDATE x j z⟩
    have len (a : α) (l : List α) (k : Nat) : (LUPDATE a k l).length = l.length := by
      induction l generalizing k with
      | nil => simp [LUPDATE]
      | cons b l ih => cases k <;> simp [LUPDATE,ih]
    have ew : w.arr.length = s.arr.length := by simp [w,z,len]
    have xi := (Msub_Success s.arr i Subscript x).mpr ⟨by omega,rfl⟩
    have yj := (Msub_Success s.arr j Subscript y).mpr ⟨by omega,rfl⟩
    have ui := (Mupdate_Success s.arr i y Subscript z).mpr ⟨by omega,rfl⟩
    have uj := (Mupdate_Success z j x Subscript w.arr).mpr ⟨by simp [z,len]; omega,rfl⟩
    simp only [arr_sub,Marray_sub,st_ex_ignore_bind,st_ex_bind,update_arr,Marray_update,xi,yj,ui,uj] at h
    have atw (k : Nat) :
        EL k w.arr = if k = j then x else if k = i then y else EL k s.arr := by
      have upd (a : α) (l : List α) (m k : Nat) (h : m < l.length) :
          EL k (LUPDATE a m l) = if k = m then a else EL k l := by
        induction l generalizing k m with
        | nil => simp at h
        | cons b l ih =>
          cases m <;> cases k <;> simp [EL,HD,TL,LUPDATE]
          exact ih _ _ (by simpa using h)
      rw [show w.arr = LUPDATE x j z from rfl,upd _ _ _ _ (by simp [z,len]; omega)]
      unfold z
      rw [upd _ _ _ _ (by omega)]
    have gw : ¬ c p (EL i w.arr) := by simpa [atw,show i ≠ j by omega,y] using gj
    obtain ⟨a,b,g⟩ := ih j (by omega) i w (by omega) (by omega) h i
      (by omega) (by omega) gw
    exact ⟨by omega,by omega,g⟩

/- HOL4: ∀ cmp pivot lb ub s result s' .
    strict_weak_order cmp ∧
    ub ≤ LENGTH s.arr ∧
    (partition_helper cmp pivot lb ub s = (M_success result, s'))
  ⇒ (∀ k . k > result ∧ k < ub ⇒ ¬ cmp (EL k s'.arr) pivot) ∧
    (∀ k . k ≥ lb ∧ k < result ⇒ cmp (EL k s'.arr) pivot) ∧
    (∀ k . k < lb ∨ k ≥ ub ⇒ (EL k s'.arr = EL k s.arr)) ∧
    (PERM s.arr s'.arr) -/
theorem partition_helper_result [Nonempty α] :
    ∀ cmp pivot lb ub (s : state_refs α) result s',
      strict_weak_order cmp ∧ ub ≤ s.arr.length ∧
      partition_helper cmp pivot lb ub s = (M_success result, s') →
      (∀ k, k > result ∧ k < ub → ¬ cmp (EL k s'.arr) pivot) ∧
      (∀ k, k ≥ lb ∧ k < result → cmp (EL k s'.arr) pivot) ∧
      (∀ k, k < lb ∨ k ≥ ub → EL k s'.arr = EL k s.arr) ∧ PERM s.arr s'.arr := by
  rintro c p l u s r t ⟨hc,hu,h⟩
  induction u using Nat.strongRecOn generalizing l s with
  | ind u ih =>
    rw [partition_helper] at h
    split at h
    · cases h
      exact ⟨fun _ _ => by omega, fun _ _ => by omega,fun _ _ => rfl,fun _ => rfl⟩
    unfold st_ex_bind at h
    generalize ei : scan_lower c p l s = a at h
    rcases a with ⟨i|e,v⟩
    case M_failure => cases h
    obtain ⟨rfl,ni,low⟩ := scan_lower_state _ _ _ _ _ _ ei
    dsimp only at h
    generalize ej : scan_upper c p u s = b at h
    rcases b with ⟨j|e,v⟩
    case M_failure => cases h
    obtain ⟨rfl,nj,high⟩ := scan_upper_state _ _ _ _ _ _ ej
    dsimp only at h
    have hi := scan_lower_index _ _ _ _ _ _ ei
    have hj := scan_upper_index _ _ _ _ _ _ ej
    split at h
    case isFalse =>
      cases h
      exact ⟨fun k hk => hc.2.1 _ _ (high k hk), fun k hk => low k (by omega),
        fun _ _ => rfl,fun _ => rfl⟩
    let x := EL i s.arr
    let y := EL j s.arr
    let z := LUPDATE y i s.arr
    let w : state_refs α := ⟨LUPDATE x j z⟩
    have len (a : α) (l : List α) (k : Nat) : (LUPDATE a k l).length = l.length := by
      induction l generalizing k with
      | nil => simp [LUPDATE]
      | cons b l ih => cases k <;> simp [LUPDATE,ih]
    have ew : w.arr.length = s.arr.length := by simp [w,z,len]
    have xi := (Msub_Success s.arr i Subscript x).mpr ⟨by omega,rfl⟩
    have yj := (Msub_Success s.arr j Subscript y).mpr ⟨by omega,rfl⟩
    have ui := (Mupdate_Success s.arr i y Subscript z).mpr ⟨by omega,rfl⟩
    have uj := (Mupdate_Success z j x Subscript w.arr).mpr ⟨by simp [z,len]; omega,rfl⟩
    simp only [arr_sub,Marray_sub,st_ex_ignore_bind,st_ex_bind,update_arr,Marray_update,xi,yj,ui,uj] at h
    have atw (k : Nat) :
        EL k w.arr = if k = j then x else if k = i then y else EL k s.arr := by
      have upd (a : α) (l : List α) (m k : Nat) (h : m < l.length) :
          EL k (LUPDATE a m l) = if k = m then a else EL k l := by
        induction l generalizing k m with
        | nil => simp at h
        | cons b l ih =>
          cases m <;> cases k <;> simp [EL,HD,TL,LUPDATE]
          exact ih _ _ (by simpa using h)
      rw [show w.arr = LUPDATE x j z from rfl,upd _ _ _ _ (by simp [z,len]; omega)]
      unfold z
      rw [upd _ _ _ _ (by omega)]
    have gw : ¬ c p (EL i w.arr) := by
      rw [atw,if_neg (by omega),if_pos rfl]
      exact nj (by omega)
    obtain ⟨ri,rj,_⟩ := partition_helper_index c p i j w r t
      ⟨hc,by omega,by omega,⟨i,by omega,by omega,gw⟩,h⟩
    obtain ⟨a,b,d,perm⟩ := ih j (by omega) i w (by omega) h
    refine ⟨?_,?_,?_,?_⟩
    · intro k hk
      by_cases e : k < j
      · exact a k (by omega)
      rw [d k (by omega),atw]
      split
      · exact ni
      · rw [if_neg (by omega)]
        exact hc.2.1 _ _ (high k (by omega))
    · intro k hk
      by_cases e : i ≤ k
      · exact b k (by omega)
      rw [d k (by omega),atw,if_neg (by omega),if_neg (by omega)]
      exact low k (by omega)
    · intro k hk
      rw [d k (by omega),atw,if_neg (by omega),if_neg (by omega)]
    · exact (PERM_LUPDATE_SWAP s.arr t.arr i j (by omega)).mpr perm

/- HOL4: ∀ cmp pivot lb ub s result s'.
    strict_weak_order cmp ∧
    ub ≤ LENGTH s.arr ∧ lb < ub ∧
    (∃ index . index ≥ lb ∧ index < ub - 1 ∧ (EL index s.arr = pivot)) ∧
    (partition_helper cmp pivot lb ub s = (M_success result, s'))
  ⇒ (result ≥ lb ∧ result < ub - 1) -/
theorem partition_helper_range_shrink_upper [Nonempty α] :
    ∀ cmp pivot lb ub (s : state_refs α) result s',
      strict_weak_order cmp ∧ ub ≤ s.arr.length ∧ lb < ub ∧
      (∃ index, index ≥ lb ∧ index < ub - 1 ∧ EL index s.arr = pivot) ∧
      partition_helper cmp pivot lb ub s = (M_success result, s') →
      result ≥ lb ∧ result < ub - 1 := by
  rintro c p l u s r t ⟨hc,hu,hl,⟨k,kl,ku,nk⟩,h⟩
  have irr := strict_weak_order_irreflexive c hc p
  have nk' : ¬c p (EL k s.arr) := by rw [nk]; exact irr
  have hr := partition_helper_index c p l u s r t ⟨hc,hu,hl,⟨k,kl,by omega,nk'⟩,h⟩
  refine ⟨hr.1,?_⟩
  rw [partition_helper,if_neg (by omega)] at h
  unfold st_ex_bind at h
  generalize ei : scan_lower c p l s = a at h
  rcases a with ⟨i|e,v⟩
  case M_failure => cases h
  obtain ⟨rfl,ni,low⟩ := scan_lower_state _ _ _ _ _ _ ei
  dsimp only at h
  generalize ej : scan_upper c p u s = b at h
  rcases b with ⟨j|e,v⟩
  case M_failure => cases h
  obtain ⟨rfl,nj,high⟩ := scan_upper_state _ _ _ _ _ _ ej
  dsimp only at h
  have hi := scan_lower_index _ _ _ _ _ _ ei
  have hj := scan_upper_index _ _ _ _ _ _ ej
  have ik : i ≤ k := Nat.le_of_not_lt fun g => irr (by simpa [nk] using low k ⟨kl,g⟩)
  split at h
  case isFalse => cases h; omega
  let x := EL i s.arr
  let y := EL j s.arr
  let z := LUPDATE y i s.arr
  let w : state_refs α := ⟨LUPDATE x j z⟩
  have len (a : α) (l : List α) (k : Nat) : (LUPDATE a k l).length = l.length := by
    induction l generalizing k with
    | nil => simp [LUPDATE]
    | cons b l ih => cases k <;> simp [LUPDATE,ih]
  have ew : w.arr.length = s.arr.length := by simp [w,z,len]
  have xi := (Msub_Success s.arr i Subscript x).mpr ⟨by omega,rfl⟩
  have yj := (Msub_Success s.arr j Subscript y).mpr ⟨by omega,rfl⟩
  have ui := (Mupdate_Success s.arr i y Subscript z).mpr ⟨by omega,rfl⟩
  have uj := (Mupdate_Success z j x Subscript w.arr).mpr ⟨by simp [z,len]; omega,rfl⟩
  simp only [arr_sub,Marray_sub,st_ex_ignore_bind,st_ex_bind,update_arr,Marray_update,xi,yj,ui,uj] at h
  have atw (k : Nat) :
      EL k w.arr = if k = j then x else if k = i then y else EL k s.arr := by
    have upd (a : α) (l : List α) (m k : Nat) (h : m < l.length) :
        EL k (LUPDATE a m l) = if k = m then a else EL k l := by
      induction l generalizing k m with
      | nil => simp at h
      | cons b l ih =>
        cases m <;> cases k <;> simp [EL,HD,TL,LUPDATE]
        exact ih _ _ (by simpa using h)
    rw [show w.arr = LUPDATE x j z from rfl,upd _ _ _ _ (by simp [z,len]; omega)]
    unfold z
    rw [upd _ _ _ _ (by omega)]
  have gw : ¬ c p (EL i w.arr) := by
    rw [atw,if_neg (by omega),if_pos rfl]
    exact nj (by omega)
  have a := partition_helper_index c p i j w r t ⟨hc,by omega,by omega,⟨i,by omega,by omega,gw⟩,h⟩
  omega

/- HOL4: ∀ l n s . (LENGTH (DROP n s.arr) = LENGTH l)
  ⇒ ∃ result . (array_set_aux n l s = (M_success (), result)) ∧
    (DROP n result.arr = l) ∧
    (TAKE n s.arr = TAKE n result.arr) ∧
    (LENGTH s.arr = LENGTH result.arr) -/
theorem array_set_aux_Success :
    ∀ (l : List α) n (s : state_refs α), (DROP n s.arr).length = l.length →
      ∃ result, array_set_aux n l s = (M_success (), result) ∧ DROP n result.arr = l ∧
        TAKE n s.arr = TAKE n result.arr ∧ s.arr.length = result.arr.length := by
  intro xs n s h
  induction xs generalizing n s with
  | nil =>
    refine ⟨s,rfl,?_,rfl,rfl⟩
    exact List.eq_nil_of_length_eq_zero h
  | cons x xs ih =>
    have hn : n < s.arr.length := by simp [DROP] at h; omega
    have h1 := (Mupdate_Success s.arr n x Subscript _).mpr ⟨hn,rfl⟩
    have splitUpd (l : List α) (k : Nat) (hl : k < l.length) :
        LUPDATE x k l = l.take k ++ x :: l.drop (k+1) := by
      induction l generalizing k with
      | nil => simp at hl
      | cons a l ih =>
        cases k with
        | zero => simp [LUPDATE]
        | succ k => simp [LUPDATE,ih k (by simpa using hl)]
    let t : state_refs α := ⟨LUPDATE x n s.arr⟩
    have et : t.arr = s.arr.take n ++ x :: s.arr.drop (n+1) := splitUpd _ _ hn
    have lt : t.arr.length = s.arr.length := by rw [et]; simp; omega
    obtain ⟨u,hu,du,tu,lu⟩ := ih (n+1) t (by simp [DROP,lt] at h ⊢; omega)
    refine ⟨u,?_,?_,?_,lt.symm.trans lu⟩
    · simp only [array_set_aux, st_ex_ignore_bind,update_arr,Marray_update,h1,st_ex_bind]
      exact hu
    · have e := List.take_append_drop (n+1) u.arr
      unfold TAKE at tu
      unfold DROP at du
      rw [← tu,du] at e
      rw [← e, show List.take (n+1) t.arr = s.arr.take n ++ [x] from TAKE_LUPDATE_LAST _ _ _ hn]
      have l : (s.arr.take n).length = n := by simp [Nat.min_eq_left (Nat.le_of_lt hn)]
      simp only [List.append_assoc,List.singleton_append,DROP]
      exact List.drop_append_of_le_length (by omega) |>.trans (by simp [l])
    · have e := congrArg (List.take n) tu
      simp [TAKE,List.take_take,Nat.min_eq_left (show n ≤ n+1 by omega)] at e
      unfold TAKE
      rw [← e,et]
      simp [TAKE,List.take_take,List.take_append, Nat.min_eq_left (Nat.le_of_lt hn)]

/- HOL4: ∀ l s . (LENGTH l = LENGTH s.arr)
  ⇒ ∃ s' . (array_set l s = (M_success (), s')) ∧ (s'.arr = l) -/
theorem array_set_Success :
    ∀ (l : List α) (s : state_refs α), l.length = s.arr.length →
      ∃ s', array_set l s = (M_success (), s') ∧ s'.arr = l := by
  intro xs s h
  obtain ⟨t,g,k,_⟩ := array_set_aux_Success xs 0 s (by simpa [DROP] using h.symm)
  exact ⟨t,g,by simpa [DROP] using k⟩

/- HOL4: ∀ length n s . (LENGTH s.arr = length)
  ⇒ ∃ result . (array_get_aux length n s = (M_success result, s)) ∧
    (result = DROP n s.arr) -/
theorem array_get_aux_Success :
    ∀ length n (s : state_refs α), s.arr.length = length →
      ∃ result, array_get_aux length n s = (M_success result, s) ∧ result = DROP n s.arr := by
  intro n i s h
  generalize hd : n-i = d
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    rw [array_get_aux]
    split
    · exact ⟨[],rfl,(List.drop_eq_nil_of_le (by omega)).symm⟩
    · have hlt : i < s.arr.length := by omega
      letI : Nonempty α := ⟨s.arr[i]⟩
      obtain ⟨xs,g,rfl⟩ := ih (n-(i+1)) (by omega) (i+1) rfl
      have e := (Msub_Success s.arr i Subscript _).mpr ⟨hlt,rfl⟩
      have de (l : List α) (j : Nat) (hj : j < l.length) :
          EL j l :: DROP (j+1) l = DROP j l := by
        induction j generalizing l with
        | zero => cases l <;> simp_all [DROP, EL,HD]
        | succ j ih =>
          cases l with
          | nil => simp at hj
          | cons a l => simpa [EL,TL,DROP] using ih l (by simpa using hj)
      refine ⟨_,?_,rfl⟩
      simp only [st_ex_bind,g,arr_sub,Marray_sub,e,st_ex_return,de _ _ hlt]

/- HOL4: ∀ s . array_get () s = (M_success s.arr, s) -/
theorem array_get_Success :
    ∀ s : state_refs α, array_get () s = (M_success s.arr, s) := by
  intro s
  obtain ⟨_,h,rfl⟩ := array_get_aux_Success _ 0 s rfl
  exact h

/- HOL4: ∀ cmp lower upper s result s' .
    upper ≥ lower ∧
    strict_weak_order cmp ∧ upper < LENGTH s.arr ∧
    (∃index. index ≥ lower ∧ index < upper + 1 ∧
      ¬cmp (EL lower s.arr) (EL index s.arr)) ∧
    (quicksort_aux cmp lower upper s = (M_success result, s'))
  ⇒ PERM s.arr s'.arr ∧
    (∀ k . k < lower ⇒ (EL k s.arr = EL k s'.arr)) ∧
    (∀ k . k > upper ∧ k < LENGTH s.arr ⇒ (EL k s.arr = EL k s'.arr)) ∧
    SORTED (λ x y . ¬ cmp y x) (DROP lower (TAKE (upper + 1) s'.arr)) -/
theorem quicksort_aux_result [Nonempty α] :
    ∀ cmp lower upper (s : state_refs α) result s',
      upper ≥ lower ∧ strict_weak_order cmp ∧ upper < s.arr.length ∧
      (∃ index, index ≥ lower ∧ index < upper + 1 ∧ ¬ cmp (EL lower s.arr) (EL index s.arr)) ∧
      quicksort_aux cmp lower upper s = (M_success result, s') →
      PERM s.arr s'.arr ∧ (∀ k, k < lower → EL k s.arr = EL k s'.arr) ∧
      (∀ k, k > upper ∧ k < s.arr.length → EL k s.arr = EL k s'.arr) ∧
      SORTED (fun x y => ¬ cmp y x) (DROP lower (TAKE (upper + 1) s'.arr)) := by
  rintro c l u s r t ⟨hl,hc,hu,hx,h⟩
  clear hx
  have get (xs : List α) (i : Nat) (h : i < xs.length) : xs.get ⟨i,h⟩ = EL i xs := by
    induction i generalizing xs with
    | zero => cases xs with
      | nil => simp at h
      | cons => rfl
    | succ i ih =>
      cases xs with
      | nil => simp at h
      | cons x xs => exact ih xs (by simpa using h)
  have adj (xs : List α) :
      SORTED (fun a b => ¬ c b a) xs ↔ ∀ i, i+1 < xs.length → ¬c (EL (i+1) xs) (EL i xs) := by
    induction xs with
    | nil => simp [SORTED]
    | cons x xs ih =>
      cases xs with
      | nil => simp [SORTED]
      | cons y ys =>
        rw [SORTED,ih]
        constructor
        · rintro ⟨a,b⟩ (_|i) e
          · exact a
          · exact b i (by simpa using e)
        · intro a
          exact ⟨a 0 (by simp), fun i e => a (i+1) (by simpa using e)⟩
  have slice (xs : List α) (a b : Nat) (hb : b < xs.length) :
      SORTED (fun x y => ¬c y x) (DROP a (TAKE (b+1) xs)) ↔
        ∀ i, a ≤ i → i < b → ¬c (EL (i+1) xs) (EL i xs) := by
    rw [adj]
    let ys := DROP a (TAKE (b+1) xs)
    have len : ys.length = b+1-a := by simp [ys,DROP,TAKE,Nat.min_eq_left hb]
    have ee (i : Nat) (g : i < ys.length) : EL i ys = EL (a+i) xs := by
      rw [← get ys i g]
      unfold ys DROP TAKE
      rw [List.get_eq_getElem,List.getElem_drop,List.getElem_take]
      exact get _ _ _
    constructor
    · intro f i ha hi
      have h1 : i-a+1 < ys.length := by omega
      have e := f (i-a) h1
      change ¬ c (EL (i-a+1) ys) (EL (i-a) ys) at e
      rw [ee _ h1,ee _ (by omega),← Nat.add_assoc,Nat.add_sub_of_le ha] at e
      exact e
    · intro f i hi
      change i+1 < ys.length at hi
      change ¬ c (EL (i+1) ys) (EL i ys)
      rw [ee _ hi,ee _ (by omega),← Nat.add_assoc]
      exact f _ (by omega) (by omega)
  generalize e : u-l = d
  induction d using Nat.strongRecOn generalizing l u s r t with
  | ind d ih =>
    rw [quicksort_aux] at h
    split at h
    · cases h
      exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,(slice _ _ _ hu).mpr (by intros; omega)⟩
    let p := EL l s.arr
    have ep := (Msub_Success s.arr l Subscript p).mpr ⟨by omega,rfl⟩
    simp only [st_ex_bind,arr_sub,Marray_sub,ep] at h
    generalize hp : partition_helper c p l (u+1) s = z at h
    rcases z with ⟨j|err,v⟩
    case M_failure => cases h
    have irr := strict_weak_order_irreflexive c hc
    obtain ⟨jl,ju⟩ := partition_helper_range_shrink_upper c p l (u+1) s j v
      ⟨hc,hu,by omega,⟨l,by omega,by omega,rfl⟩,hp⟩
    obtain ⟨_,_,gj⟩ := partition_helper_index c p l (u+1) s j v
      ⟨hc,hu,by omega,⟨l,by omega,by omega,irr p⟩,hp⟩
    obtain ⟨right,left,out,perm⟩ := partition_helper_result c p l (u+1) s j v ⟨hc,hu,hp⟩
    have eq := ((Aux.PERM_iff _ _).mp perm).length_eq
    simp only [if_pos (show j ≥ l ∧ j < u by omega),st_ex_ignore_bind,st_ex_bind] at h
    generalize h1 : quicksort_aux c l j v = b at h
    rcases b with ⟨x|err,w⟩
    case M_failure => cases h
    obtain ⟨p1,a1,b1,s1⟩ := ih (j-l) (by omega) l j v x w jl (by omega) h1 rfl
    have e1 := ((Aux.PERM_iff _ _).mp p1).length_eq
    obtain ⟨p2,a2,b2,s2⟩ := ih (u-(j+1)) (by omega) (j+1) u w r t (by omega) (by omega) h rfl
    have e2 := ((Aux.PERM_iff _ _).mp p2).length_eq
    refine ⟨fun k => (perm k).trans ((p1 k).trans (p2 k)),?_,?_,?_⟩
    · intro k hk
      exact (out k (.inl hk)).symm.trans ((a1 k hk).trans (a2 k (by omega)))
    · intro k hk
      exact (out k (.inr (by omega))).symm.trans ((b1 k (by omega)).trans (b2 k (by omega)))
    · apply (slice _ _ _ (by omega)).mpr
      intro i g k
      by_cases lt : i < j
      · rw [← a2 _ (by omega),← a2 _ (by omega)]
        exact (slice _ _ _ (by omega)).mp s1 i g lt
      by_cases gt : j < i
      · exact (slice _ _ _ (by omega)).mp s2 i gt k
      have ej : i = j := by omega
      subst i
      obtain ⟨m,ma,mb,em⟩ := PERM_narrow_EL l (j+1) w.arr v.arr
        ⟨by omega,by omega,fun n hn => (a1 n hn).symm,fun n hn => (b1 n (by omega)).symm,
          fun n => (p1 n).symm⟩ j (by omega)
      obtain ⟨n,na,nb,en⟩ := PERM_narrow_EL (j+1) (u+1) t.arr w.arr
        ⟨by omega,by omega,fun n hn => (a2 n hn).symm,fun n hn => (b2 n (by omega)).symm,
          fun n => (p2 n).symm⟩ (j+1) (by omega)
      rw [en,← b1 n (by omega),← a2 j (by omega),em]
      have mp : ¬c p (EL m v.arr) := by
        by_cases e : m = j
        · exact e.symm ▸ gj
        · exact hc.2.1 _ _ (left m (by omega))
      exact ((strict_weak_order_alt c).mp hc).2 _ p _ mp (right n (by omega))

/- HOL4: ∀ l l' cmp s s' .
    strict_weak_order cmp ∧
    (quicksort cmp l s = (M_success l', s'))
  ⇒ PERM l l' ∧ SORTED (λ x y . ¬ cmp y x) l' -/
theorem quicksort_result :
    ∀ (l l' : List α) cmp s s',
      strict_weak_order cmp ∧ quicksort cmp l s = (M_success l', s') →
      PERM l l' ∧ SORTED (fun x y => ¬ cmp y x) l' := by
  rintro l r c s u ⟨hc,h⟩
  cases l with
  | nil =>
    cases h
    exact ⟨fun _ => rfl,trivial⟩
  | cons x xs =>
    letI : Nonempty α := ⟨x⟩
    let t : state_refs α := ⟨List.replicate (xs.length+1) x⟩
    have le : (x::xs).length = t.arr.length := by
      simp [t]
    obtain ⟨v,hv,ev⟩ := array_set_Success _ _ le
    rw [quicksort] at h
    change st_ex_ignore_bind (array_set (x::xs))
      (st_ex_ignore_bind (quicksort_aux c 0 xs.length) (array_get ())) t = _ at h
    simp only [st_ex_ignore_bind,st_ex_bind,hv] at h
    generalize eq : quicksort_aux c 0 xs.length v = a at h
    rcases a with ⟨b|e,w⟩
    case M_failure => cases h
    simp only [array_get_Success] at h
    cases h
    obtain ⟨p,_,_,g⟩ := quicksort_aux_result _ _ _ _ _ _ ⟨Nat.zero_le _,hc,by simp [ev],
      ⟨0,by omega,by omega,strict_weak_order_irreflexive c hc _⟩,eq⟩
    rw [ev] at p
    have el := ((Aux.PERM_iff _ _).mp p).length_eq
    exact ⟨p,by simpa [TAKE,DROP,show xs.length+1 = _ from el] using g⟩

/- HOL4: ∀ cmp pivot lb s .
    strict_weak_order cmp ∧ lb < LENGTH s.arr ∧
    (∃ index . index ≥ lb ∧ index < LENGTH s.arr ∧ (EL index s.arr = pivot))
  ⇒ ∃ result s' . (scan_lower cmp pivot lb s = (M_success result, s')) -/
theorem scan_lower_Success [Nonempty α] :
    ∀ cmp pivot lb (s : state_refs α),
      strict_weak_order cmp ∧ lb < s.arr.length ∧
      (∃ index, index ≥ lb ∧ index < s.arr.length ∧ EL index s.arr = pivot) →
      ∃ result s', scan_lower cmp pivot lb s = (M_success result, s') := by
  rintro c p l s ⟨h,g,i,k,t,e⟩
  have get (xs : List α) (i : Nat) (h : i < xs.length) : xs.get ⟨i,h⟩ = EL i xs := by
    induction i generalizing xs with
    | zero => cases xs with
      | nil => simp at h
      | cons => rfl
    | succ i ih =>
      cases xs with
      | nil => simp at h
      | cons x xs => exact ih xs (by simpa using h)
  generalize hd : i - l = d
  induction d using Nat.strongRecOn generalizing l with
  | ind d ih =>
    rw [scan_lower,dif_pos g,get]
    split
    · next hc =>
        have ne : i ≠ l := by
          intro he
          subst i
          rw [e] at hc
          exact strict_weak_order_irreflexive c h p hc
        exact ih (i-(l+1)) (by omega) (l+1) (by omega) (by omega) rfl
    · exact ⟨_,_,rfl⟩

/- HOL4: ∀ cmp pivot ub s .
    ub ≤ LENGTH s.arr
  ⇒ ∃ result s' . (scan_upper cmp pivot ub s = (M_success result, s')) -/
theorem scan_upper_Success :
    ∀ cmp pivot ub (s : state_refs α), ub ≤ s.arr.length →
      ∃ result s', scan_upper cmp pivot ub s = (M_success result, s') := by
  intro c p u s h
  letI : Nonempty α := ⟨p⟩
  induction u with
  | zero => exact ⟨0,s,rfl⟩
  | succ u ih =>
    have e := (Msub_Success s.arr u Subscript _).mpr ⟨by omega,rfl⟩
    rw [scan_upper]
    simp only [st_ex_bind,arr_sub,Marray_sub,e]
    split
    · exact ih (by omega)
    · exact ⟨_,_,rfl⟩

/- HOL4: ∀ cmp pivot lb ub s .
    strict_weak_order cmp ∧
    ub ≤ LENGTH s.arr ∧
    (∃ index . index ≥ lb ∧ index < LENGTH s.arr ∧ (EL index s.arr = pivot))
  ⇒ ∃ result s' . partition_helper cmp pivot lb ub s = (M_success result, s') -/
theorem partition_helper_Success [Nonempty α] :
    ∀ cmp pivot lb ub (s : state_refs α),
      strict_weak_order cmp ∧ ub ≤ s.arr.length ∧
      (∃ index, index ≥ lb ∧ index < s.arr.length ∧ EL index s.arr = pivot) →
      ∃ result s', partition_helper cmp pivot lb ub s = (M_success result, s') := by
  rintro c p l u s ⟨hc,hu,k,hk,kt,ke⟩
  induction u using Nat.strongRecOn generalizing l s k with
  | ind u ih =>
    rw [partition_helper]
    split
    · exact ⟨u,s,rfl⟩
    obtain ⟨i,t,ei⟩ := scan_lower_Success c p l s ⟨hc,by omega,k,hk,kt,ke⟩
    obtain ⟨rfl,_,low⟩ := scan_lower_state _ _ _ _ _ _ ei
    obtain ⟨j,t,ej⟩ := scan_upper_Success c p u s hu
    obtain ⟨rfl,_⟩ := scan_upper_state _ _ _ _ _ _ ej
    simp only [st_ex_bind,ei,ej]
    split
    case isFalse => exact ⟨j,s,rfl⟩
    have hi : i ≤ k := by
      apply Nat.le_of_not_lt
      intro h
      have g := low k ⟨hk,h⟩
      rw [ke] at g
      exact strict_weak_order_irreflexive _ hc p g
    let x := EL i s.arr
    let y := EL j s.arr
    let z := LUPDATE y i s.arr
    let w : state_refs α := ⟨LUPDATE x j z⟩
    have len (a : α) (l : List α) (k : Nat) : (LUPDATE a k l).length = l.length := by
      induction l generalizing k with
      | nil => simp [LUPDATE]
      | cons b l ih => cases k <;> simp [LUPDATE,ih]
    have ew : w.arr.length = s.arr.length := by simp [w,z,len]
    have xi := (Msub_Success s.arr i Subscript x).mpr ⟨by omega,rfl⟩
    have yj := (Msub_Success s.arr j Subscript y).mpr ⟨by omega,rfl⟩
    have ui := (Mupdate_Success s.arr i y Subscript z).mpr ⟨by omega,rfl⟩
    have uj := (Mupdate_Success z j x Subscript w.arr).mpr ⟨by simp [z,len]; omega,rfl⟩
    simp only [arr_sub,Marray_sub,st_ex_ignore_bind,st_ex_bind,update_arr,Marray_update,xi,yj,ui,uj]
    have atw (k : Nat) :
        EL k w.arr = if k = j then x else if k = i then y else EL k s.arr := by
      have upd (a : α) (l : List α) (m k : Nat) (h : m < l.length) :
          EL k (LUPDATE a m l) = if k = m then a else EL k l := by
        induction l generalizing k m with
        | nil => simp at h
        | cons b l ih =>
          cases m <;> cases k <;> simp [EL,HD,TL,LUPDATE]
          exact ih _ _ (by simpa using h)
      rw [show w.arr = LUPDATE x j z from rfl,upd _ _ _ _ (by simp [z,len]; omega)]
      unfold z
      rw [upd _ _ _ _ (by omega)]
    have witness : ∃ n, n ≥ i ∧ n < w.arr.length ∧ EL n w.arr = p := by
      by_cases e : k = i
      · exact ⟨j,by omega,by omega,by simp [atw,x,← e,ke]⟩
      by_cases f : k = j
      · exact ⟨i,by omega,by omega,by simp [atw,show i ≠ j by omega,y,Ne.symm e,← f,ke]⟩
      exact ⟨k,hi,by omega,by simp [atw,e,f,ke]⟩
    obtain ⟨n,a,b,d⟩ := witness
    exact ih j (by omega) i w (by omega) n a b d

/- HOL4: ∀ cmp pivot lb ub s result s'.
    (partition_helper cmp pivot lb ub s = (M_success result, s'))
  ⇒ (LENGTH s'.arr = LENGTH s.arr) -/
theorem partition_helper_state_LENGTH :
    ∀ cmp pivot lb ub (s : state_refs α) result s',
      partition_helper cmp pivot lb ub s = (M_success result, s') →
      s'.arr.length = s.arr.length := by
  intro c p l u s r t h
  letI : Nonempty α := ⟨p⟩
  induction u using Nat.strongRecOn generalizing l s with
  | ind u ih =>
    rw [partition_helper] at h
    split at h
    · cases h; rfl
    unfold st_ex_bind at h
    generalize ei : scan_lower c p l s = a at h
    rcases a with ⟨i|e,v⟩
    case M_failure => cases h
    obtain ⟨rfl,_⟩ := scan_lower_state _ _ _ _ _ _ ei
    dsimp only at h
    generalize ej : scan_upper c p u s = b at h
    rcases b with ⟨j|e,v⟩
    case M_failure => cases h
    obtain ⟨rfl,_⟩ := scan_upper_state _ _ _ _ _ _ ej
    dsimp only at h
    split at h
    case isFalse => cases h; rfl
    have hi := scan_lower_index _ _ _ _ _ _ ei
    have hj := scan_upper_index _ _ _ _ _ _ ej
    have hj' : j < s.arr.length := by
      cases u with
      | zero => omega
      | succ n =>
          rw [scan_upper] at ej
          simp only [st_ex_bind,arr_sub,Marray_sub] at ej
          cases e : Msub Subscript n s.arr with
          | M_failure => simp [e] at ej
          | M_success x =>
            have := (Msub_Success _ _ _ _).mp e
            omega
    let x := EL i s.arr
    let y := EL j s.arr
    let z := LUPDATE y i s.arr
    let w : state_refs α := ⟨LUPDATE x j z⟩
    have len (a : α) (l : List α) (k : Nat) : (LUPDATE a k l).length = l.length := by
      induction l generalizing k with
      | nil => simp [LUPDATE]
      | cons b l ih => cases k <;> simp [LUPDATE,ih]
    have ew : w.arr.length = s.arr.length := by simp [w,z,len]
    have xi := (Msub_Success s.arr i Subscript x).mpr ⟨by omega,rfl⟩
    have yj := (Msub_Success s.arr j Subscript y).mpr ⟨by omega,rfl⟩
    have ui := (Mupdate_Success s.arr i y Subscript z).mpr ⟨by omega,rfl⟩
    have uj := (Mupdate_Success z j x Subscript w.arr).mpr ⟨by simp [z,len]; omega,rfl⟩
    simp only [arr_sub,Marray_sub,st_ex_ignore_bind,st_ex_bind,update_arr,Marray_update,xi,yj,ui,uj] at h
    exact (ih j (by omega) i w h).trans ew

/- HOL4: ∀ cmp lower upper s .
    strict_weak_order cmp ∧
    upper < LENGTH s.arr
  ⇒ ∃ result s' . (quicksort_aux cmp lower upper s = (M_success result, s')) ∧
    (LENGTH s'.arr = LENGTH s.arr) -/
theorem quicksort_aux_Success :
    ∀ cmp lower upper (s : state_refs α), strict_weak_order cmp ∧ upper < s.arr.length →
      ∃ result s', quicksort_aux cmp lower upper s = (M_success result, s') ∧
        s'.arr.length = s.arr.length := by
  rintro c l u s ⟨hc,h⟩
  generalize e : u-l = d
  induction d using Nat.strongRecOn generalizing l u s with
  | ind d ih =>
    rw [quicksort_aux]
    split
    · exact ⟨(),s,rfl,rfl⟩
    have hl : l < s.arr.length := by omega
    letI : Nonempty α := ⟨s.arr[l]⟩
    have ep := (Msub_Success s.arr l Subscript _).mpr ⟨hl,rfl⟩
    obtain ⟨i,t,hi⟩ := partition_helper_Success c (EL l s.arr) l (u+1) s
      ⟨hc,h,l,by omega,hl,rfl⟩
    have ht := partition_helper_state_LENGTH _ _ _ _ _ _ _ hi
    simp only [st_ex_bind,arr_sub,Marray_sub,ep,hi]
    split
    · obtain ⟨_,w,hw,ew⟩ := ih (i-l) (by omega) l i t (by omega) rfl
      obtain ⟨_,z,hz,ez⟩ := ih (u-(i+1)) (by omega) (i+1) u w (by omega) rfl
      simp only [st_ex_ignore_bind,st_ex_bind,hw,hz]
      exact ⟨_,_,rfl,by omega⟩
    · exact ⟨(),t,rfl,ht⟩

/- HOL4: ∀ cmp l s .
    strict_weak_order cmp
  ⇒ ∃ l' s' . quicksort cmp l s = (M_success l', s') -/
theorem quicksort_Success :
    ∀ (cmp : α → α → Prop) l s, strict_weak_order cmp →
      ∃ l' s', quicksort cmp l s = (M_success l', s') := by
  intro c l s hc
  cases l with
  | nil => exact ⟨[],s,rfl⟩
  | cons x xs =>
    let t : state_refs α := ⟨List.replicate (xs.length+1) x⟩
    have le : (x::xs).length = t.arr.length := by
      simp [t]
    obtain ⟨v,hv,ev⟩ := array_set_Success _ _ le
    obtain ⟨_,w,hw,_⟩ := quicksort_aux_Success c 0 xs.length v ⟨hc,by simp [ev]⟩
    rw [quicksort]
    change ∃ a b, st_ex_ignore_bind (array_set (x::xs))
      (st_ex_ignore_bind (quicksort_aux c 0 xs.length) (array_get ())) t = (M_success a,b)
    simp only [st_ex_ignore_bind,st_ex_bind,hv,hw,array_get_Success]
    exact ⟨_,_,rfl⟩

/- HOL4: ∀ cmp l . strict_weak_order cmp
  ⇒ ∃ l' .
    (run_quicksort l cmp = (M_success l')) ∧
    PERM l l' ∧ SORTED (λ x y . ¬ cmp y x) l' -/
theorem run_quicksort_Success :
    ∀ (cmp : α → α → Prop) l, strict_weak_order cmp →
      ∃ l', run_quicksort l cmp = M_success l' ∧ PERM l l' ∧ SORTED (fun x y => ¬ cmp y x) l' := by
  intro c l h
  obtain ⟨ys,t,e⟩ := quicksort_Success c l ⟨[]⟩ h
  exact ⟨ys,congrArg Prod.fst e,quicksort_result _ _ _ _ _ ⟨h,e⟩⟩

/- HOL4: ∀ cmp l . strict_weak_order cmp ⇒ qsort_side cmp l -/
theorem qsort_v_precond :
    ∀ (cmp : α → α → Prop) l, strict_weak_order cmp → qsort_side cmp l := by
  intro c l h
  obtain ⟨ys,e,_⟩ := run_quicksort_Success c l h
  exact ⟨ys,e.symm⟩

end poly_array_sortProg

namespace Aux.M6PartC
open poly_array_sortProg evaluate Aux.M5PartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase
open ml_monad_translator (handle_all)
open ml_monad_translatorBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}


def env0 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "arr") (Loc True (r.length+1)) (write (mlit "v1_l_") bv
    (write (mlit "v2_cmp_") av (merge_env poly_array_sortProg_env_10 init_env)))

def code0 (r : store v) (av bv : v) : v :=
  Recclosure (env0 r av bv) [(mlit "scan_lower",mlit "v2",
    ast.Fun (mlit "v4") (ast.Fun (mlit "v3") (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v3"))]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v1"))], ast.Var (Short (mlit "v4"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "scan_lower")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v3")), ast.Lit (ast.IntLit 1)]]) (ast.Var (Short (mlit "v3")))))))] (mlit "scan_lower")

def env1 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "scan_lower") (code0 r av bv) (env0 r av bv)

def code1 (r : store v) (av bv : v) : v :=
  Recclosure (env1 r av bv) [(mlit "scan_upper",mlit "v2",
    ast.Fun (mlit "v3") (ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test ast.Equal IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "v4"))) (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]) (ast.If (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v1"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "scan_upper")), ast.Var (Short (mlit "v2"))], ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]) (ast.App (ast.Arith ast.Sub IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]))))))] (mlit "scan_upper")

def env2 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "scan_upper") (code1 r av bv) (env1 r av bv)

def code2 (r : store v) (av bv : v) : v :=
  Recclosure (env2 r av bv) [(mlit "partition_helper",mlit "v8",
    ast.Fun (mlit "v10") (ast.Fun (mlit "v9") (ast.Fun (mlit "v7") (ast.If (ast.App (ast.Test (ast.Compare ast.Leq) IntT) [ast.Var (Short (mlit "v7")), ast.Var (Short (mlit "v9"))]) (ast.Var (Short (mlit "v7"))) (ast.Let (some (mlit "v6")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "scan_lower")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v9"))]) (ast.Let (some (mlit "v5")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "scan_upper")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v7"))]) (ast.If (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v4")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v6"))]) (ast.Let (some (mlit "v3")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v2")) (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v6")), ast.Var (Short (mlit "v3"))]) (ast.Let (some (mlit "v1")) (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "partition_helper")), ast.Var (Short (mlit "v8"))], ast.Var (Short (mlit "v10"))], ast.Var (Short (mlit "v6"))], ast.Var (Short (mlit "v5"))]))))) (ast.Var (Short (mlit "v5"))))))))))] (mlit "partition_helper")

def env3 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "partition_helper") (code2 r av bv) (env2 r av bv)

def code3 (r : store v) (av bv : v) : v :=
  Recclosure (env3 r av bv) [(mlit "quicksort_aux",mlit "v4",
    ast.Fun (mlit "v5") (ast.Fun (mlit "v6") (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v6"))]) (ast.Con none []) (ast.Let (some (mlit "v3")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v5"))]) (ast.Let (some (mlit "v2")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "partition_helper")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v3"))], ast.Var (Short (mlit "v5"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v6")), ast.Lit (ast.IntLit 1)]]) (ast.If (ast.Log Andalso (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v5"))]) (ast.App (ast.Test (ast.Compare ast.Lt) IntT) [ast.Var (Short (mlit "v2")), ast.Var (Short (mlit "v6"))])) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "quicksort_aux")), ast.Var (Short (mlit "v4"))], ast.Var (Short (mlit "v5"))], ast.Var (Short (mlit "v2"))]) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "quicksort_aux")), ast.Var (Short (mlit "v4"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v2")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v6"))])) (ast.Con none [])))))))] (mlit "quicksort_aux")

def env4 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "quicksort_aux") (code3 r av bv) (env3 r av bv)

def code4 (r : store v) (av bv : v) : v :=
  Recclosure (env4 r av bv) [(mlit "array_get_aux",mlit "v3",
    ast.Fun (mlit "v4") (ast.If (ast.App (ast.Test (ast.Compare ast.Geq) IntT) [ast.Var (Short (mlit "v4")), ast.Var (Short (mlit "v3"))]) (ast.Con (some (Short (mlit "[]"))) []) (ast.Let (some (mlit "v2")) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array_get_aux")), ast.Var (Short (mlit "v3"))], ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v4")), ast.Lit (ast.IntLit 1)]]) (ast.Let (some (mlit "v1")) (ast.App Asub [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v4"))]) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v1")), ast.Var (Short (mlit "v2"))])))))] (mlit "array_get_aux")

def env5 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "array_get_aux") (code4 r av bv) (env4 r av bv)

def code5 (r : store v) (av bv : v) : v :=
  Closure (env5 r av bv) (mlit "v2")
    (ast.Let (some (mlit "v1")) (ast.App Alength [ast.App Opderef [ast.Var (Short (mlit "arr"))]]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array_get_aux")), ast.Var (Short (mlit "v1"))], ast.Lit (ast.IntLit 0)]))

def env6 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "array_get") (code5 r av bv) (env5 r av bv)

def code6 (r : store v) (av bv : v) : v :=
  Recclosure (env6 r av bv) [(mlit "array_set_aux",mlit "v5",
    ast.Fun (mlit "v4") (ast.Mat (ast.Var (Short (mlit "v4"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Con none []), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v3"), (mlit "v2")]), ast.Let (some (mlit "v1")) (ast.App Aupdate [ast.App Opderef [ast.Var (Short (mlit "arr"))], ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v3"))]) (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array_set_aux")), ast.App (ast.Arith ast.Add IntT) [ast.Var (Short (mlit "v5")), ast.Lit (ast.IntLit 1)]], ast.Var (Short (mlit "v2"))]))]))] (mlit "array_set_aux")

def env7 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "array_set_aux") (code6 r av bv) (env6 r av bv)

def code7 (r : store v) (av bv : v) : v :=
  Closure (env7 r av bv) (mlit "v1")
    (ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "array_set_aux")), ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "v1"))])

def env8 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "array_set") (code7 r av bv) (env7 r av bv)

def code8 (r : store v) (av bv : v) : v :=
  Closure (env8 r av bv) (mlit "v6")
    (ast.Fun (mlit "v7") (ast.Mat (ast.Var (Short (mlit "v7"))) [(ast.Pcon (some (Short (mlit "[]"))) (MAP ast.Pvar []),ast.Con (some (Short (mlit "[]"))) []), (ast.Pcon (some (Short (mlit "::"))) (MAP ast.Pvar [(mlit "v5"), (mlit "v4")]), ast.Let (some (mlit "v3")) (ast.App Opassign [ast.Var (Short (mlit "arr")), ast.App Aalloc [ast.App Opapp [ast.Var (Short (mlit "length")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]], ast.Var (Short (mlit "v5"))]]) (ast.Let (some (mlit "v2")) (ast.App Opapp [ast.Var (Short (mlit "array_set")), ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "v5")), ast.Var (Short (mlit "v4"))]]) (ast.Let (some (mlit "v1")) (ast.App Opapp [ast.App Opapp [ast.App Opapp [ast.Var (Short (mlit "quicksort_aux")), ast.Var (Short (mlit "v6"))], ast.Lit (ast.IntLit 0)], ast.App Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "v4"))]]) (ast.App Opapp [ast.Var (Short (mlit "array_get")), ast.Con none []]))))]))

def env9 (r : store v) (av bv : v) : sem_env v :=
  write (mlit "quicksort") (code8 r av bv) (env8 r av bv)


variable {r : store v} {av bv cv pv : v} {A : α → v → Prop} {c : α → α → Prop} {p : α}
  {s t : state_refs α} {i j n : Nat}

abbrev HA (r : store v) (A : α → v → Prop) (s : state_refs α) := heapArr r A s.arr

theorem getEl [Nonempty α] (xs : List α) (i : Nat) (h : i < xs.length) : xs.get ⟨i,h⟩ = EL i xs := by
  induction i generalizing xs with
  | zero => cases xs <;> first | rfl | simp at h
  | succ i ih => cases xs with
    | nil => simp at h
    | cons a xs => exact ih xs (by simpa using h)

theorem lowerCode [Nonempty α] (hc : Arrow A (Arrow A BOOL) c cv) (hp : A p pv)
    (h : scan_lower c p i s = (M_success n,t)) :
    Y (HA r A s) (HA r A s) (Y (HA r A s) (HA r A s)
      (Y (HA r A s) (HA r A t) (NUM n) (NUM_v i)) pv) cv (code0 r av bv) := by
  induction i using WellFounded.induction (_root_.measure (fun i => s.arr.length-i)).wf with
  | h i ih =>
    rw [scan_lower] at h
    split at h
    · next hi =>
      rw [getEl] at h
      apply yRec; apply xFun; apply yFun; apply xFun; apply yFun
      refine xLet (arrRead (m := i) rfl (numSee rfl) hi) ?_
      intro x hx
      refine xIf (compareX hc hx hp rfl rfl rfl) ?_ ?_
      · intro ht
        rw [if_pos ht] at h
        have hrec := ih (i+1) (by change s.arr.length-(i+1) < s.arr.length-i; omega) h
        exact xApp (xApp (xApp (xVar hrec rfl) (xArg rfl)) (xArg rfl))
          (liftX (Eval_NUM_ADD _ _ _ i 1 (numSee rfl) (Eval_Val_NUM _ 1)) stableArr)
      · intro ht
        rw [if_neg ht] at h
        cases h
        exact xVar (x := NUM_v n) rfl rfl
    · cases h


theorem upperCode [Nonempty α] (hc : Arrow A (Arrow A BOOL) c cv) (hp : A p pv)
    (h : scan_upper c p i s = (M_success n,t)) :
    Y (HA r A s) (HA r A s) (Y (HA r A s) (HA r A s)
      (Y (HA r A s) (HA r A t) (NUM n) (NUM_v i)) pv) cv (code1 r av bv) := by
  induction i with
  | zero =>
    rw [scan_upper] at h
    cases h
    apply yRec; apply xFun; apply yFun; apply xFun; apply yFun
    refine xIf (liftX (Eval_NUM_EQ_0 _ _ 0 (numSee rfl)) stableArr) ?_ (fun h => (h rfl).elim)
    intro _
    exact xVar (x := NUM_v 0) rfl rfl
  | succ i ih =>
    rw [scan_upper] at h
    simp only [st_ex_bind,arr_sub,Marray_sub] at h
    cases e : Msub Subscript i s.arr with
    | M_failure u => simp [e] at h
    | M_success x =>
      obtain ⟨hi,rfl⟩ := (Msub_Success _ _ _ _).mp e
      simp only [e] at h
      apply yRec; apply xFun; apply yFun; apply xFun; apply yFun
      refine xIf (liftX (Eval_NUM_EQ_0 _ _ (i+1) (numSee rfl)) stableArr) (by intro k; omega) ?_
      intro _
      refine xLet (arrRead (m := i) rfl
        (Eval_NUM_SUB _ _ _ 1 (i+1) (numSee rfl) (Eval_Val_NUM _ 1) (Nat.le_add_left _ _)) hi) ?_
      intro x hx
      refine xIf (compareX hc hp hx rfl rfl rfl) ?_ ?_
      · intro ht
        rw [if_pos ht] at h
        exact xApp (xApp (xApp (xVar (ih h) rfl) (xArg rfl)) (xArg rfl))
          (liftX (Eval_NUM_SUB _ _ _ 1 (i+1) (numSee rfl) (Eval_Val_NUM _ 1) (Nat.le_add_left _ _)) stableArr)
      · intro ht
        rw [if_neg ht] at h
        cases h
        exact liftX (Eval_NUM_SUB _ _ _ 1 (n+1) (numSee rfl) (Eval_Val_NUM _ 1) (Nat.le_add_left _ _)) stableArr


theorem partCode [Nonempty α] {l u : Nat} (hc : Arrow A (Arrow A BOOL) c cv) (hp : A p pv)
    (h : partition_helper c p l u s = (M_success n,t)) :
    Y (HA r A s) (HA r A s) (Y (HA r A s) (HA r A s) (Y (HA r A s) (HA r A s)
      (Y (HA r A s) (HA r A t) (NUM n) (NUM_v u)) (NUM_v l)) pv) cv (code2 r av bv) := by
  induction u using Nat.strongRecOn generalizing l s with
  | ind u ih =>
    apply yRec; apply xFun; apply yFun; apply xFun; apply yFun; apply xFun; apply yFun
    rw [partition_helper] at h
    refine xIf (liftX (Eval_NUM_LESS_EQ _ _ _ u l (numSee rfl) (numSee rfl)) stableArr) ?_ ?_
    · intro he
      rw [if_pos he] at h
      cases h
      exact xVar (x := NUM_v n) rfl rfl
    intro he
    rw [if_neg he] at h
    unfold st_ex_bind at h
    generalize ei : scan_lower c p l s = a at h
    rcases a with ⟨i|e,v⟩
    case M_failure => cases h
    obtain ⟨rfl,_⟩ := scan_lower_state _ _ _ _ _ _ ei
    dsimp only at h
    generalize ej : scan_upper c p u s = b at h
    rcases b with ⟨j|e,v⟩
    case M_failure => cases h
    obtain ⟨rfl,_⟩ := scan_upper_state _ _ _ _ _ _ ej
    dsimp only at h
    refine xLet (xApp (xApp (xApp (xVar (lowerCode (r := r) (av := av) (bv := bv) hc hp ei) rfl)
      (xArg rfl)) (xArg rfl)) (xArg rfl)) ?_
    rintro _ rfl
    refine xLet (xApp (xApp (xApp (xVar (upperCode (r := r) (av := av) (bv := bv) hc hp ej) rfl)
      (xArg rfl)) (xArg rfl)) (xArg rfl)) ?_
    rintro _ rfl
    refine xIf (liftX (Eval_NUM_LESS _ _ _ i j (numSee rfl) (numSee rfl)) stableArr) ?_ ?_
    case refine_2 =>
      intro hno
      rw [if_neg (fun h => hno h.1)] at h
      cases h
      exact xVar (x := NUM_v n) rfl rfl
    intro hij
    have hi := scan_lower_index _ _ _ _ _ _ ei
    have hj := scan_upper_index _ _ _ _ _ _ ej
    have ju : j < u := by omega
    rw [if_pos ⟨hij,ju⟩] at h
    have hj' : j < s.arr.length := by
      cases u with
      | zero => omega
      | succ n =>
          rw [scan_upper] at ej
          simp only [st_ex_bind,arr_sub,Marray_sub] at ej
          cases e : Msub Subscript n s.arr with
          | M_failure => simp [e] at ej
          | M_success x =>
            have := (Msub_Success _ _ _ _).mp e
            omega
    let x := EL i s.arr
    let y := EL j s.arr
    let z := LUPDATE y i s.arr
    let w : state_refs α := ⟨LUPDATE x j z⟩
    have len (a : α) (l : List α) (k : Nat) : (LUPDATE a k l).length = l.length := by
      induction l generalizing k with
      | nil => simp [LUPDATE]
      | cons b l ih => cases k <;> simp [LUPDATE,ih]
    have ew : w.arr.length = s.arr.length := by simp [w,z,len]
    have xi := (Msub_Success s.arr i Subscript x).mpr ⟨by omega,rfl⟩
    have yj := (Msub_Success s.arr j Subscript y).mpr ⟨by omega,rfl⟩
    have ui := (Mupdate_Success s.arr i y Subscript z).mpr ⟨by omega,rfl⟩
    have uj := (Mupdate_Success z j x Subscript w.arr).mpr ⟨by simp [z,len]; omega,rfl⟩
    simp only [arr_sub,Marray_sub,st_ex_ignore_bind,st_ex_bind,update_arr,Marray_update,xi,yj,ui,uj] at h
    refine xLet (arrRead (m := i) rfl (numSee rfl) (by omega)) ?_
    intro xv hx
    refine xLet (arrRead (m := j) rfl (numSee rfl) hj') ?_
    intro yv hy
    refine xLet (arrWrite (m := i) rfl (numSee rfl) (xArg rfl) hy (by omega)) ?_
    intro _ _
    have hjz : j < z.length := by simp [z,len,hj']
    refine xLet (arrWrite (m := j) ?_ (numSee ?_) (xArg ?_) hx hjz) ?_
    · rfl
    · rfl
    · rfl
    intro _ _
    exact xApp (xApp (xApp (xApp (xVar (@ih j ju w i h) rfl) (xArg rfl)) (xArg rfl))
      (xArg rfl)) (xArg rfl)


theorem sortCode [Nonempty α] {l u : Nat} (hc : Arrow A (Arrow A BOOL) c cv)
    (ho : strict_weak_order c) (hu : u < s.arr.length)
    (h : quicksort_aux c l u s = (M_success (),t)) :
    Y (HA r A s) (HA r A s) (Y (HA r A s) (HA r A s)
      (Y (HA r A s) (HA r A t) (UNIT_TYPE ()) (NUM_v u)) (NUM_v l)) cv (code3 r av bv) := by
  generalize e : u-l = d
  induction d using Nat.strongRecOn generalizing l u s t with
  | ind d ih =>
    apply yRec; apply xFun; apply yFun; apply xFun; apply yFun
    rw [quicksort_aux] at h
    refine xIf (liftX (Eval_NUM_GREATER_EQ _ _ _ l u (numSee rfl) (numSee rfl)) stableArr) ?_ ?_
    · intro hle
      rw [if_pos hle] at h
      cases h; exact xUnit
    intro hle
    rw [if_neg hle] at h
    have hl : l < s.arr.length := by omega
    have ep := (Msub_Success s.arr l Subscript _).mpr ⟨hl,rfl⟩
    obtain ⟨k,v,hk⟩ := partition_helper_Success c (EL l s.arr) l (u+1) s
      ⟨ho,hu,l,by omega,hl,rfl⟩
    have hv := partition_helper_state_LENGTH _ _ _ _ _ _ _ hk
    simp only [st_ex_bind,arr_sub,Marray_sub,ep,hk] at h
    refine xLet (arrRead (m := l) rfl (numSee rfl) hl) ?_
    intro x hx
    have hh := partCode (r := r) (av := av) (bv := bv) hc hx hk
    refine xLet (xApp (xApp (xApp (xApp (xVar hh rfl) (xArg rfl)) (xArg rfl)) (xArg rfl))
      (liftX (Eval_NUM_ADD _ _ _ u 1 (numSee rfl) (Eval_Val_NUM _ 1)) stableArr)) ?_
    rintro _ rfl
    refine xIf (liftX (xAnd (Eval_NUM_GREATER_EQ _ _ _ k l (numSee rfl) (numSee rfl))
      (Eval_NUM_LESS _ _ _ k u (numSee rfl) (numSee rfl))) stableArr) ?_ ?_
    · intro he
      obtain ⟨⟨⟩,w,hw,ew⟩ := quicksort_aux_Success c l k v ⟨ho,by omega⟩
      simp only [if_pos he,st_ex_ignore_bind,st_ex_bind,hw] at h
      have hy := @ih (k-l) (by omega) v w l k (by omega) hw rfl
      refine xLet (xApp (xApp (xApp (xVar hy rfl) (xArg rfl)) (xArg rfl)) (xArg rfl)) ?_
      intro _ _
      have hz := @ih (u-(k+1)) (by omega) w t (k+1) u (by omega) h rfl
      refine xApp (xApp (xApp (xVar hz ?_) (xArg ?_))
        (liftX (Eval_NUM_ADD _ _ _ k 1 (numSee ?_) (Eval_Val_NUM _ 1)) stableArr)) (xArg ?_) <;> rfl
    · intro he
      rw [if_neg he] at h
      cases h; exact xUnit


theorem lenCode {l : List α} {x : v} {S : Stores} (h : LIST_TYPE A l x) :
    Y S S (NUM l.length) x length_v := by
  induction l generalizing x with
  | nil =>
    rw [LIST_TYPE] at h; subst x
    apply yRec
    exact matNil ⟨rfl,rfl⟩ rfl (by intro k; cases k) (xLit 0)
  | cons a l ih =>
    obtain ⟨y,z,rfl,_,hz⟩ := h
    apply yRec
    refine matCons (y := y) (z := z) ⟨rfl,rfl⟩ rfl (by intro k; cases k) ?_
    exact xNumAdd (xApp (xVar (ih hz) rfl) (xArg rfl)) (xLit 1)

theorem setCode {l : List α} {x : v} (hx : LIST_TYPE A l x)
    (hl : (DROP i s.arr).length = l.length)
    (h : array_set_aux i l s = (M_success (),t)) :
    Y (HA r A s) (HA r A s) (Y (HA r A s) (HA r A t) (UNIT_TYPE ()) x)
      (NUM_v i) (code6 r av bv) := by
  induction l generalizing s x i with
  | nil =>
    rw [LIST_TYPE] at hx; subst x
    rw [array_set_aux] at h; cases h
    apply yRec; apply xFun; apply yFun
    exact matNil ⟨rfl,rfl⟩ rfl (by intro k; cases k) xUnit
  | cons a l ih =>
    obtain ⟨y,z,rfl,hy,hz⟩ := hx
    simp [DROP] at hl
    have hi : i < s.arr.length := by omega
    let w : state_refs α := ⟨LUPDATE a i s.arr⟩
    have hw : w.arr.length = s.arr.length := by
      have len (a : α) (l : List α) (k : Nat) : (LUPDATE a k l).length = l.length := by
        induction l generalizing k with
        | nil => simp [LUPDATE]
        | cons b l ih => cases k <;> simp [LUPDATE,ih]
      exact len _ _ _
    have hu := (Mupdate_Success s.arr i a Subscript w.arr).mpr ⟨hi,rfl⟩
    rw [array_set_aux] at h
    simp only [update_arr,Marray_update,st_ex_ignore_bind,st_ex_bind,hu] at h
    apply yRec; apply xFun; apply yFun
    refine matCons (y := y) (z := z) ⟨rfl,rfl⟩ rfl (by intro k; cases k) ?_
    refine xLet (arrWrite rfl (numSee rfl) (xArg rfl) hy hi) ?_
    intro _ _
    have hr := ih (s := w) (i := i+1) hz (by simp [DROP,hw]; omega) h
    exact xApp (xApp (xVar hr rfl)
      (liftX (Eval_NUM_ADD _ _ _ i 1 (numSee rfl) (Eval_Val_NUM _ 1)) stableArr)) (xArg rfl)


theorem readCode [Nonempty α] (r : store v) (av bv : v) (A : α → v → Prop) (s : state_refs α)
    (i : Nat) :
    Y (HA r A s) (HA r A s)
      (Y (HA r A s) (HA r A s) (LIST_TYPE A (DROP i s.arr)) (NUM_v i))
      (NUM_v s.arr.length) (code4 r av bv) := by
  induction i using WellFounded.induction (_root_.measure (fun i => s.arr.length-i)).wf with
  | h i ih =>
    apply yRec; apply xFun; apply yFun
    refine xIf (liftX (Eval_NUM_GREATER_EQ _ _ _ i s.arr.length (numSee rfl) (numSee rfl)) stableArr) ?_ ?_
    · intro hi
      rw [show DROP i s.arr = [] from List.drop_eq_nil_of_le hi]
      exact xNil ⟨rfl,rfl⟩ rfl
    intro hi
    have lt : i < s.arr.length := by omega
    have hh := ih (i+1) (by change s.arr.length-(i+1) < s.arr.length-i; omega)
    refine xLet (xApp (xApp (xVar hh rfl) (xArg rfl))
      (liftX (Eval_NUM_ADD _ _ _ i 1 (numSee rfl) (Eval_Val_NUM _ 1)) stableArr)) ?_
    intro z hz
    refine xLet (arrRead rfl (numSee rfl) lt) ?_
    intro x hx
    have ed (l : List α) (i : Nat) (h : i < l.length) :
        DROP i l = EL i l :: DROP (i+1) l := by
      induction i generalizing l with
      | zero => cases l <;> first | rfl | simp at h
      | succ i ih => cases l with
        | nil => simp at h
        | cons a l => exact ih l (by simpa using h)
    rw [ed _ _ lt]
    exact xCons (y := x) (z := z) ⟨rfl,rfl⟩ ⟨x,z,rfl,hx,hz⟩ rfl rfl

theorem readAll [Nonempty α] (r : store v) (av bv : v) (A : α → v → Prop) (s : state_refs α) :
    Y (HA r A s) (HA r A s) (LIST_TYPE A s.arr) (UNIT_v ()) (code5 r av bv) := by
  apply yFun
  refine xLet (arrLength rfl) ?_
  rintro _ rfl
  have hr := readCode r av bv A s 0
  rw [show DROP 0 s.arr = s.arr by simp [DROP]] at hr
  exact xApp (xApp (xVar hr rfl) (xArg rfl)) (xLit 0)

def extendsStore (r : store v) : Stores := fun t => ∃ m, t = r ++ m

theorem quickCode {l : List α} {x : v} (hc : Arrow A (Arrow A BOOL) c cv)
    (ho : strict_weak_order c) (hx : LIST_TYPE A l x) :
    Y (sameStore (before r)) (sameStore (before r))
      (Y (sameStore (before r)) (extendsStore r) (LIST_TYPE A (qsort c l)) x) cv (code8 r av bv) := by
  apply yFun; apply xFun; apply yFun
  cases l with
  | nil =>
    rw [LIST_TYPE] at hx; subst x
    refine matNil ⟨rfl,rfl⟩ rfl (by intro k; cases k) ?_
    refine xMono (xNil (S := sameStore (before r)) ⟨rfl,rfl⟩ ?_) ?_
    · rfl
    · rintro _ rfl; exact ⟨_,rfl⟩
  | cons a l =>
    letI : Nonempty α := ⟨a⟩
    obtain ⟨y,z,rfl,hy,hz⟩ := hx
    have hl : LIST_TYPE A (a::l) (consV y z) := ⟨y,z,rfl,hy,hz⟩
    refine matCons (y := y) (z := z) ⟨rfl,rfl⟩ rfl (by intro k; cases k) ?_
    refine xLet (makeArr (m := (a::l).length) rfl rfl hy
      (xApp (xVar (lenCode hl) rfl) (xCons (y := y) (z := z) ⟨rfl,rfl⟩ rfl rfl rfl))) ?_
    intro _ _
    have rep (n : Nat) : REPLICATE n a = List.replicate n a := by
      induction n <;> simp [REPLICATE,List.replicate_succ, *]
    rw [rep]
    let s : state_refs α := ⟨List.replicate (l.length+1) a⟩
    have le : (a::l).length = s.arr.length := by simp [s]
    obtain ⟨v,hv,ev⟩ := array_set_Success _ _ le
    obtain ⟨⟨⟩,w,hw,_⟩ := quicksort_aux_Success c 0 l.length v ⟨ho,by simp [ev]⟩
    have main : qsort c (a::l) = w.arr := by
      have h : quicksort c (a::l) (state_refs.mk []) = (M_success w.arr,w) := by
        rw [quicksort]
        change st_ex_ignore_bind (array_set (a::l))
          (st_ex_ignore_bind (quicksort_aux c 0 l.length) (array_get ())) s = _
        simp only [st_ex_ignore_bind,st_ex_bind,hv,hw,array_get_Success]
      unfold qsort run_quicksort run_init_state
      simp [ml_monadBase.run,h]
    rw [main]
    have set : Y (HA r A s) (HA r A v) (UNIT_TYPE ()) (consV y z) (code7 r av bv) := by
      apply yFun
      have hh := setCode (i := 0) (s := s) (r := r) (av := av) (bv := bv) hl
        (by simp [DROP,← le]) hv
      exact xApp (xApp (xVar hh rfl) (xLit 0)) (xArg rfl)
    refine xLet (xApp (xVar set rfl) (xCons (y := y) (z := z) ⟨rfl,rfl⟩ rfl rfl rfl)) ?_
    intro _ _
    have sort := sortCode (r := r) (av := av) (bv := bv) hc ho (by simp [ev] : l.length < v.arr.length) hw
    refine xLet (xApp (xApp (xApp (xVar sort rfl) (xArg rfl)) (xLit 0))
      (xApp (xVar (lenCode hz) rfl) (xArg rfl))) ?_
    intro _ _
    refine xMono (xApp (xVar (readAll r av bv A w) rfl) xUnit) ?_
    rintro _ ⟨vs,t,_,rfl⟩; exact ⟨_,rfl⟩


theorem runCode {l : List α} {x : v} (hc : Arrow A (Arrow A BOOL) c cv)
    (ho : strict_weak_order c) (hx : LIST_TYPE A l x) (r : store v) :
    Y (sameStore r) (sameStore r)
      (Y (sameStore r) (extendsStore r)
        (fun z => ∃ y, z = successV y ∧ LIST_TYPE A (qsort c l) y) cv) x run_quicksort_v := by
  apply yFun; apply xFun; apply yFun
  refine xLet (newArr r) ?_
  rintro _ rfl
  apply xRec; apply xRec; apply xRec; apply xRec; apply xRec
  refine xLet (xFun (P := fun z => z = code5 r x cv) rfl) ?_
  rintro _ rfl
  apply xRec
  refine xLet (xFun (P := fun z => z = code7 r x cv) rfl) ?_
  rintro _ rfl
  refine xLet (xFun (P := fun z => z = code8 r x cv) rfl) ?_
  rintro _ rfl
  apply xHandle
  apply xSuccess (by rfl)
  have h := quickCode (r := r) (av := x) (bv := cv) hc ho hx
  exact xApp (xApp (xVar h rfl) (xArg rfl)) (xArg rfl)

theorem twoArg {e : sem_env v} {i j : mlstring} {b : exp} {α β γ : Type}
    {a : α → v → Prop} {d : β → v → Prop} {g : γ → v → Prop} {f : α → β → γ}
    (h : ∀ p x q y, a p x → d q y → ∀ r, X (write j y (write i x e)) b (sameStore r)
      (extendsStore r) (g (f p q))) : Arrow a (Arrow d g) f (Closure e i (Fun j b)) := by
  intro p x hx rs po
  refine ⟨write i x e,Fun j b,[],po,Closure (write i x e) j b,rfl,?_,?_⟩
  · rw [List.append_nil]
    exact ⟨rfl,0,0,evaluate_def.2.2.2.2.2.2.2.1 _ _ _ _⟩
  intro q y hy r po
  obtain ⟨v,t,o,he,⟨m,rfl⟩,hv⟩ := h p x q y hx hy r r po rfl
  exact ⟨_,_,m,o,v,rfl,he,hv⟩

end Aux.M6PartC

namespace poly_array_sortProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase
open ml_monad_translator (handle_all)
open ml_monad_translatorBase
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}


/- HOL4: strict_weak_order cmp ⇒ (Eq (a --> a --> BOOL) cmp --> Eq (LIST_TYPE a) l --> LIST_TYPE a) qsort qsort_v -/
theorem qsort_v_thm (cmp : α → α → Prop) (a : α → v → Prop) (l : List α) :
    strict_weak_order cmp →
    Arrow (ml_translator.Eq (Arrow a (Arrow a BOOL)) cmp)
      (Arrow (ml_translator.Eq (LIST_TYPE a) l) (LIST_TYPE a)) qsort qsort_v := by
  intro ho
  apply Aux.M6PartC.twoArg
  rintro _ cv _ lv ⟨rfl,hc⟩ ⟨rfl,hl⟩ r
  apply Aux.M6PartC.xResult (by rfl)
  exact Aux.M6PartC.xApp (Aux.M6PartC.xApp
    (Aux.M6PartC.xVar (Aux.M6PartC.runCode hc ho hl r) rfl) (Aux.M6PartC.xArg rfl))
    (Aux.M6PartC.xArg rfl)

/- HOL4: ∀ cmp l l' . strict_weak_order cmp ∧ (qsort cmp l = l')
  ⇒ PERM l l' ∧ SORTED (λ x y . ¬ cmp y x) l' -/
theorem qsort_thm :
    ∀ (cmp : α → α → Prop) l l', strict_weak_order cmp ∧ qsort cmp l = l' →
      PERM l l' ∧ SORTED (fun x y => ¬ cmp y x) l' := by
  rintro c l _ ⟨h,rfl⟩
  obtain ⟨ys,e,g⟩ := run_quicksort_Success c l h
  simpa only [qsort,e] using g

end poly_array_sortProg
