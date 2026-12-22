/-
  Translation of CakeML `semantics/semanticPrimitivesScript.sml` (milestone 1).
  Everything of HOL4 theory `semanticPrimitives` is in namespace `semanticPrimitives`;
  constructors are exported. Ancestors: misc ast machine_ieee namespace ffi fpSem mlstring.
  Notes:
  * bool fields (e.g. the first argument of `Loc`) are `Prop`.
  * The constructor `Thunk` of `store_v` clashes with Lean's `Thunk`; write `.Thunk` or
    `store_v.Thunk`. Constructors of `ast` that clash with Lean names are written with a dot.
  * `num_cmp`, `int_cmp`, `str_cmp` of this theory are `semanticPrimitives.num_cmp` etc.
    (HOL.num_cmp from the toto library is a different constant).
  * The constant `thunk_op` has the same short name as the type `ast.thunk_op`.
  * HOL4 local overloads `w64lit`, `f64lit` are not exported by HOL4 and not translated.
  * `opn_lookup`, `opb_lookup`, `opw8_lookup`, `opw64_lookup` are inside a comment in the
    HOL4 source and are not HOL4 constants; not translated.
-/
import CakeML.Misc.Misc
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.FpSem
import CakeML.Basis.Pure.Mlstring
open Classical

noncomputable section

namespace semanticPrimitives
open HOL misc ast «namespace» ffi fpSem mlstring

/- HOL4: Datatype:
 stamp =
    TypeStamp conN num num
  | ExnStamp num -/
inductive stamp where
  | TypeStamp : conN → Nat → Nat → stamp
  | ExnStamp : Nat → stamp
  deriving Inhabited

export stamp (TypeStamp ExnStamp)

/- HOL4: Datatype:
  sem_env =
  <| v : (modN, varN, 'v) namespace
   ; c : (modN, conN, (num # stamp)) namespace
   |> -/
structure sem_env (α : Type) where
  v : «namespace» modN varN α
  c : «namespace» modN conN (Nat × stamp)

instance {α : Type} : Inhabited (sem_env α) := ⟨⟨Bind [] [], Bind [] []⟩⟩

/- HOL4: Datatype:
 v =
    Litv lit
  | Conv (stamp option) (v list)
  | Closure (v sem_env) varN exp
  | Recclosure (v sem_env) ((varN # varN # exp) list) varN
  | Loc bool num
  | Vectorv (v list)
  | Env (v sem_env) (num # num) -/
inductive v where
  | Litv : lit → v
  | Conv : Option stamp → List v → v
  | Closure : sem_env v → varN → exp → v
  | Recclosure : sem_env v → List (varN × varN × exp) → varN → v
  | Loc : Prop → Nat → v
  | Vectorv : List v → v
  | Env : sem_env v → Nat × Nat → v

export v (Litv Conv Closure Recclosure Loc Vectorv Env)

instance : Inhabited v := ⟨Litv (IntLit 0)⟩

/- HOL4: Type env_ctor = ``: (modN, conN, (num # stamp)) namespace`` -/
abbrev env_ctor : Type := «namespace» modN conN (Nat × stamp)
/- HOL4: Type env_val = ``: (modN, varN, v) namespace`` -/
abbrev env_val : Type := «namespace» modN varN v

/- HOL4: Definition bind_stamp_def: bind_stamp = ExnStamp 0 -/
def bind_stamp : stamp := ExnStamp 0
/- HOL4: Definition chr_stamp_def: chr_stamp = ExnStamp 1 -/
def chr_stamp : stamp := ExnStamp 1
/- HOL4: Definition div_stamp_def: div_stamp = ExnStamp 2 -/
def div_stamp : stamp := ExnStamp 2
/- HOL4: Definition subscript_stamp_def: subscript_stamp = ExnStamp 3 -/
def subscript_stamp : stamp := ExnStamp 3

/- HOL4: Definition bind_exn_v_def: bind_exn_v = Conv (SOME bind_stamp) [] -/
def bind_exn_v : v := Conv (some bind_stamp) []
/- HOL4: Definition chr_exn_v_def: chr_exn_v = Conv (SOME chr_stamp) [] -/
def chr_exn_v : v := Conv (some chr_stamp) []
/- HOL4: Definition div_exn_v_def: div_exn_v = Conv (SOME div_stamp) [] -/
def div_exn_v : v := Conv (some div_stamp) []
/- HOL4: Definition sub_exn_v_def: sub_exn_v = Conv (SOME subscript_stamp) [] -/
def sub_exn_v : v := Conv (some subscript_stamp) []

/- HOL4: Definition bool_type_num_def: bool_type_num   = 0 -/
def bool_type_num : Nat := 0
/- HOL4: Definition list_type_num_def: list_type_num   = 1 -/
def list_type_num : Nat := 1
/- HOL4: Definition option_type_num_def: option_type_num = 2 -/
def option_type_num : Nat := 2
/- HOL4: Definition lit_type_num_def: lit_type_num    = 3 -/
def lit_type_num : Nat := 3
/- HOL4: Definition id_type_num_def: id_type_num     = 4 -/
def id_type_num : Nat := 4
/- HOL4: Definition ast_t_type_num_def: ast_t_type_num  = 5 -/
def ast_t_type_num : Nat := 5
/- HOL4: Definition pat_type_num_def: pat_type_num    = 6 -/
def pat_type_num : Nat := 6
/- HOL4: Definition lop_type_num_def: lop_type_num    = 7 -/
def lop_type_num : Nat := 7
/- HOL4: Definition opn_type_num_def: opn_type_num    = 8 -/
def opn_type_num : Nat := 8
/- HOL4: Definition opb_type_num_def: opb_type_num    = 9 -/
def opb_type_num : Nat := 9
/- HOL4: Definition opw_type_num_def: opw_type_num    = 10 -/
def opw_type_num : Nat := 10
/- HOL4: Definition shift_type_num_def: shift_type_num  = 11 -/
def shift_type_num : Nat := 11
/- HOL4: Definition word_size_type_num_def: word_size_type_num = 12 -/
def word_size_type_num : Nat := 12
/- HOL4: Definition fp_uop_type_num_def: fp_uop_type_num = 13 -/
def fp_uop_type_num : Nat := 13
/- HOL4: Definition fp_bop_type_num_def: fp_bop_type_num = 14 -/
def fp_bop_type_num : Nat := 14
/- HOL4: Definition fp_top_type_num_def: fp_top_type_num = 15 -/
def fp_top_type_num : Nat := 15
/- HOL4: Definition fp_cmp_type_num_def: fp_cmp_type_num = 16 -/
def fp_cmp_type_num : Nat := 16
/- HOL4: Definition op_type_num_def: op_type_num     = 20 -/
def op_type_num : Nat := 20
/- HOL4: Definition locn_type_num_def: locn_type_num   = 21 -/
def locn_type_num : Nat := 21
/- HOL4: Definition locs_type_num_def: locs_type_num   = 22 -/
def locs_type_num : Nat := 22
/- HOL4: Definition exp_type_num_def: exp_type_num    = 24 -/
def exp_type_num : Nat := 24
/- HOL4: Definition dec_type_num_def: dec_type_num    = 25 -/
def dec_type_num : Nat := 25

/- HOL4: Datatype:
  abort =
     Rtype_error
   | Rtimeout_error
   | Rffi_error final_event -/
inductive abort where
  | Rtype_error : abort
  | Rtimeout_error : abort
  | Rffi_error : final_event → abort
  deriving Inhabited

export abort (Rtype_error Rtimeout_error Rffi_error)

/- HOL4: Datatype:
  error_result =
     Rraise 'a
   | Rabort abort -/
inductive error_result (α : Type) where
  | Rraise : α → error_result α
  | Rabort : abort → error_result α

export error_result (Rraise Rabort)

instance {α : Type} : Inhabited (error_result α) := ⟨Rabort Rtype_error⟩

/- HOL4: Datatype:
  result =
     Rval 'a
   | Rerr ('b error_result) -/
inductive result (α β : Type) where
  | Rval : α → result α β
  | Rerr : error_result β → result α β

export result (Rval Rerr)

instance {α β : Type} : Inhabited (result α β) := ⟨Rerr default⟩

/- HOL4: Datatype:
 store_v =
    Refv 'a
  | W8array (word8 list)
  | Varray ('a list)
  | Thunk thunk_mode 'a -/
inductive store_v (α : Type) where
  | Refv : α → store_v α
  | W8array : List word8 → store_v α
  | Varray : List α → store_v α
  | Thunk : thunk_mode → α → store_v α

export store_v (Refv W8array Varray Thunk)

instance {α : Type} : Inhabited (store_v α) := ⟨W8array []⟩

/- HOL4: Definition store_v_same_type_def:
  store_v_same_type v1 v2 =
    case (v1:'a store_v, v2:'a store_v) of
    | (Refv _,    Refv _   ) => T
    | (W8array _, W8array _) => T
    | (Varray _,  Varray _ ) => T
    | (Thunk NotEvaluated _, Thunk _ _) => T
    | _ => F -/
def store_v_same_type {α : Type} (v1 v2 : store_v α) : Prop :=
  match v1, v2 with
  | .Refv _, .Refv _ => True
  | .W8array _, .W8array _ => True
  | .Varray _, .Varray _ => True
  | .Thunk NotEvaluated _, .Thunk _ _ => True
  | _, _ => False

/- HOL4: Type store = “:('a store_v) list” -/
abbrev store (α : Type) : Type := List (store_v α)

/- HOL4: Definition empty_store_def:
  empty_store = []:α store_v list -/
def empty_store {α : Type} : List (store_v α) := []

/- HOL4: Definition store_lookup_def:
  store_lookup l (st:('a store_v) list) =
    if l < LENGTH st then SOME (EL l st) else NONE -/
def store_lookup {α : Type} (l : Nat) (st : List (store_v α)) : Option (store_v α) :=
  if l < LENGTH st then some (EL l st) else none

/- HOL4: Definition store_alloc_def:
  store_alloc (v:'a store_v) st = (st ++ [v],LENGTH st) -/
def store_alloc {α : Type} (x : store_v α) (st : List (store_v α)) : List (store_v α) × Nat :=
  (st ++ [x], LENGTH st)

/- HOL4: Definition store_assign_def:
  store_assign n (v:'a store_v) st =
    if n < LENGTH st ∧ store_v_same_type (EL n st) v then
      SOME (LUPDATE v n st)
    else NONE -/
def store_assign {α : Type} (n : Nat) (x : store_v α) (st : List (store_v α)) :
    Option (List (store_v α)) :=
  if n < LENGTH st ∧ store_v_same_type (EL n st) x then some (LUPDATE x n st) else none

/- HOL4: Datatype:
  source_eval_state =
  <|
    decode_decs : v -> (dec list) option ;
    env_id_counter : (num # num # num) ;
    init_ok : v -> v -> bool ;
    initialised : bool ;
    closure : v ;
    history : ((num # num) # v) list
  |> -/
structure source_eval_state where
  decode_decs : v → Option (List dec)
  env_id_counter : Nat × Nat × Nat
  init_ok : v → v → Prop
  initialised : Prop
  closure : v
  history : List ((Nat × Nat) × v)

instance : Inhabited source_eval_state :=
  ⟨⟨fun _ => none, (0, 0, 0), fun _ _ => False, False, default, []⟩⟩

/- HOL4: Datatype:
  state =
  <| clock : num
   ; refs  : v store
   ; ffi : 'ffi ffi_state
   ; next_type_stamp : num
   ; next_exn_stamp : num
   ; eval_state : source_eval_state option
   ; ptr_eq_oracle : num -> num -> bool
   ; eval_oracle : bool # ((num # num) # v) list # ((num # num) # v) ->
                   bool # (v -> v store -> (num -> num -> bool) -> num)
   |> -/
structure state (φ : Type) where
  clock : Nat
  refs : store v
  ffi : ffi_state φ
  next_type_stamp : Nat
  next_exn_stamp : Nat
  eval_state : Option source_eval_state
  ptr_eq_oracle : Nat → Nat → Prop
  eval_oracle : Prop × List ((Nat × Nat) × v) × ((Nat × Nat) × v) →
    Prop × (v → store v → (Nat → Nat → Prop) → Nat)

/- HOL4: Definition do_con_check_def:
  do_con_check (cenv:((mlstring),(mlstring),(num#stamp))namespace) n_opt l ⇔
    case n_opt of
      NONE => T
    | SOME n => case nsLookup cenv n of NONE => F | SOME (l',v2) => l = l' -/
def do_con_check (cenv : «namespace» mlstring mlstring (Nat × stamp)) (n_opt : Option (id mlstring mlstring))
    (l : Nat) : Prop :=
  match n_opt with
  | none => True
  | some n =>
    match nsLookup cenv n with
    | none => False
    | some (l', _) => l = l'

/- HOL4: Definition one_con_check_def[simp]:
  one_con_check envc (Con cn es) = do_con_check envc cn (LENGTH es) ∧
  one_con_check envc _ = T -/
def one_con_check (envc : «namespace» mlstring mlstring (Nat × stamp)) : exp → Prop
  | Con cn es => do_con_check envc cn (LENGTH es)
  | _ => True

/- HOL4: Definition check_exp_constructors_def:
  check_exp_constructors envc (Raise e) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Handle e pes) =
    (check_exp_constructors envc e ∧
     EVERY (λ(p,e). check_exp_constructors envc e) pes) ∧
  check_exp_constructors envc (Lit l) = T ∧
  check_exp_constructors envc (Con cn es) =
    (do_con_check envc cn (LENGTH es) ∧
     EVERY (check_exp_constructors envc) es) ∧
  check_exp_constructors envc (Var n) = T ∧
  check_exp_constructors envc (Fun n e) = check_exp_constructors envc e ∧
  check_exp_constructors envc (App op es) =
    EVERY (check_exp_constructors envc) es ∧
  check_exp_constructors envc (Log op e1 e2) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2) ∧
  check_exp_constructors envc (If e1 e2 e3) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2 ∧
     check_exp_constructors envc e3) ∧
  check_exp_constructors envc (Mat e pes) =
    (check_exp_constructors envc e ∧
     EVERY (λ(p,e). check_exp_constructors envc e) pes) ∧
  check_exp_constructors envc (Let n e1 e2) =
    (check_exp_constructors envc e1 ∧ check_exp_constructors envc e2) ∧
  check_exp_constructors envc (Letrec funs e) =
    (EVERY (λ(f,n,e). check_exp_constructors envc e) funs ∧
     check_exp_constructors envc e) ∧
  check_exp_constructors envc (Tannot e t) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Lannot e l) = check_exp_constructors envc e ∧
  check_exp_constructors envc (Open path e) =
    (case nsOpen path envc of
       NONE => F
     | SOME opened => check_exp_constructors (nsAppend opened envc) e) ∧
  check_exp_constructors envc (Assert e sa) = check_exp_constructors envc e -/
def check_exp_constructors : «namespace» mlstring mlstring (Nat × stamp) → exp → Prop
  | envc, Raise e => check_exp_constructors envc e
  | envc, Handle e pes =>
    check_exp_constructors envc e ∧ EVERY (fun pe => check_exp_constructors envc pe.2) pes
  | _, Lit _ => True
  | envc, Con cn es => do_con_check envc cn (LENGTH es) ∧ EVERY (check_exp_constructors envc) es
  | _, Ident _ => True
  | envc, Fun _ e => check_exp_constructors envc e
  | envc, App _ es => EVERY (check_exp_constructors envc) es
  | envc, Log _ e1 e2 => check_exp_constructors envc e1 ∧ check_exp_constructors envc e2
  | envc, If e1 e2 e3 =>
    check_exp_constructors envc e1 ∧ check_exp_constructors envc e2 ∧ check_exp_constructors envc e3
  | envc, Mat e pes =>
    check_exp_constructors envc e ∧ EVERY (fun pe => check_exp_constructors envc pe.2) pes
  | envc, Let _ e1 e2 => check_exp_constructors envc e1 ∧ check_exp_constructors envc e2
  | envc, Letrec funs e =>
    EVERY (fun f => check_exp_constructors envc f.2.2) funs ∧ check_exp_constructors envc e
  | envc, Tannot e _ => check_exp_constructors envc e
  | envc, Lannot e _ => check_exp_constructors envc e
  | envc, Open path e =>
    match nsOpen path envc with
    | none => False
    | some opened => check_exp_constructors (nsAppend opened envc) e
  | envc, Assert e _ => check_exp_constructors envc e
termination_by _ e => sizeOf e
decreasing_by all_goals hol_decr

/- HOL4: Theorem check_exp_constructors_open:
  check_exp_constructors envc (Open path e) ⇔
  ∃opened. nsOpen path envc = SOME opened ∧
    check_exp_constructors (nsAppend opened envc) e -/
theorem check_exp_constructors_open :
    ∀ (envc : «namespace» mlstring mlstring (Nat × stamp)) (path : List modN) (e : exp),
      check_exp_constructors envc (Open path e) ↔
        ∃ opened, nsOpen path envc = some opened ∧ check_exp_constructors (nsAppend opened envc) e := by
  intro envc path e
  rw [check_exp_constructors]
  cases h : nsOpen path envc with
  | none => simp
  | some o => simp

/- HOL4: Definition build_conv_def:
  build_conv (envC:((mlstring),(mlstring),(num#stamp))namespace) cn vs =
  case cn of
    NONE => SOME (Conv NONE vs)
  | SOME id =>
      case nsLookup envC id of
        NONE => NONE
      | SOME (len,stamp) => SOME (Conv (SOME stamp) vs) -/
def build_conv (envC : «namespace» mlstring mlstring (Nat × stamp)) (cn : Option (id mlstring mlstring))
    (vs : List v) : Option v :=
  match cn with
  | none => some (Conv none vs)
  | some i =>
    match nsLookup envC i with
    | none => none
    | some (_, st) => some (Conv (some st) vs)

/- HOL4: Definition lit_same_type_def:
  lit_same_type l1 l2 ⇔
     case (l1,l2) of
     | (IntLit _, IntLit _) => T
     | (Char   _, Char   _) => T
     | (StrLit _, StrLit _) => T
     | (Word8  _, Word8  _) => T
     | (Word64 _, Word64 _) => T
     | (Float64 _, Float64 _) => T
     | _ => F -/
def lit_same_type (l1 l2 : lit) : Prop :=
  match l1, l2 with
  | .IntLit _, .IntLit _ => True
  | .Char _, .Char _ => True
  | .StrLit _, .StrLit _ => True
  | .Word8 _, .Word8 _ => True
  | .Word64 _, .Word64 _ => True
  | .Float64 _, .Float64 _ => True
  | _, _ => False

/- HOL4: Datatype:
  match_result =
     No_match
   | Match_type_error
   | Match 'a -/
inductive match_result (α : Type) where
  | No_match : match_result α
  | Match_type_error : match_result α
  | Match : α → match_result α
  deriving Inhabited

export match_result (No_match Match_type_error Match)

/- HOL4: Definition same_type_def:
  (same_type (TypeStamp v0 n1 pos1) (TypeStamp v1 n2 pos2) ⇔ n1 = n2) ∧
  (same_type (ExnStamp v2) (ExnStamp v3) ⇔ T) ∧
  (same_type _ _ ⇔ F) -/
def same_type : stamp → stamp → Prop
  | TypeStamp _ n1 _, TypeStamp _ n2 _ => n1 = n2
  | ExnStamp _, ExnStamp _ => True
  | _, _ => False

/- HOL4: Definition same_ctor_def:
  same_ctor stamp1 stamp2 ⇔ stamp1 = (stamp2:stamp) -/
def same_ctor (stamp1 stamp2 : stamp) : Prop := stamp1 = stamp2

/- HOL4: Definition ctor_same_type_def:
  ctor_same_type c1 c2 ⇔
   case (c1,c2) of
     (NONE,NONE) => T
   | (SOME stamp1,SOME stamp2) => same_type stamp1 stamp2
   | _ => F -/
def ctor_same_type (c1 c2 : Option stamp) : Prop :=
  match c1, c2 with
  | none, none => True
  | some stamp1, some stamp2 => same_type stamp1 stamp2
  | _, _ => False

/- HOL4: Definition Boolv_def:
  Boolv b =
    if b then Conv (SOME (TypeStamp «True» bool_type_num 1)) []
         else Conv (SOME (TypeStamp «False» bool_type_num 0)) [] -/
def Boolv (b : Prop) : v :=
  if b then Conv (some (TypeStamp (mlit "True") bool_type_num 1)) []
  else Conv (some (TypeStamp (mlit "False") bool_type_num 0)) []

/- HOL4: Definition pmatch_def:
  pmatch envC s Pany v' env = Match env ∧
  pmatch envC s (Pvar x) v' env = Match ((x,v')::env) ∧
  pmatch envC s (Plit l) (Litv l') env =
  (if l = l' then Match env
   else if lit_same_type l l' then No_match
   else Match_type_error) ∧
  pmatch envC s (Pcon (SOME n) ps) (Conv (SOME stamp') vs) env =
  (case nsLookup envC n of
     NONE => Match_type_error
   | SOME (l,stamp) =>
       if same_type stamp stamp' ∧ LENGTH ps = l then
         if same_ctor stamp stamp' then
           if LENGTH vs = l then pmatch_list envC s ps vs env
           else Match_type_error
         else No_match
       else Match_type_error) ∧
  pmatch envC s (Pcon NONE ps) (Conv NONE vs) env =
  (if LENGTH ps = LENGTH vs then pmatch_list envC s ps vs env
   else Match_type_error) ∧
  pmatch envC s (Pref p) (Loc _ lnum) env =
  (case store_lookup lnum s of
     NONE => Match_type_error
   | SOME (Refv v) => pmatch envC s p v env
   | SOME _ => Match_type_error) ∧
  pmatch envC s (Pas p i) v env = pmatch envC s p v ((i,v)::env) ∧
  pmatch envC s (Ptannot p t) v env = pmatch envC s p v env ∧
  pmatch envC s _ _ env = Match_type_error ∧
  pmatch_list envC s [] [] env = Match env ∧
  pmatch_list envC s (p::ps) (v::vs) env =
  (case pmatch envC s p v env of
     No_match =>
       (case pmatch_list envC s ps vs env of
          No_match => No_match
        | Match_type_error => Match_type_error
        | Match v1 => No_match)
   | Match_type_error => Match_type_error
   | Match env' => pmatch_list envC s ps vs env') ∧
  pmatch_list envC s _ _ env = Match_type_error -/
mutual
def pmatch (envC : «namespace» mlstring mlstring (Nat × stamp)) (s : List (store_v v)) :
    pat → v → List (varN × v) → match_result (List (varN × v))
  | Pany, _, env => Match env
  | Pvar x, v', env => Match ((x, v') :: env)
  | Plit l, Litv l', env =>
    if l = l' then Match env
    else if lit_same_type l l' then No_match
    else Match_type_error
  | Pcon (some n) ps, Conv (some stamp') vs, env =>
    match nsLookup envC n with
    | none => Match_type_error
    | some (l, st) =>
      if same_type st stamp' ∧ LENGTH ps = l then
        if same_ctor st stamp' then
          if LENGTH vs = l then pmatch_list envC s ps vs env
          else Match_type_error
        else No_match
      else Match_type_error
  | Pcon none ps, Conv none vs, env =>
    if LENGTH ps = LENGTH vs then pmatch_list envC s ps vs env
    else Match_type_error
  | Pref p, Loc _ lnum, env =>
    match store_lookup lnum s with
    | none => Match_type_error
    | some (Refv x) => pmatch envC s p x env
    | some _ => Match_type_error
  | Pas p i, x, env => pmatch envC s p x ((i, x) :: env)
  | Ptannot p _, x, env => pmatch envC s p x env
  | _, _, _ => Match_type_error
def pmatch_list (envC : «namespace» mlstring mlstring (Nat × stamp)) (s : List (store_v v)) :
    List pat → List v → List (varN × v) → match_result (List (varN × v))
  | [], [], env => Match env
  | p :: ps, x :: xs, env =>
    match pmatch envC s p x env with
    | No_match =>
      match pmatch_list envC s ps xs env with
      | No_match => No_match
      | Match_type_error => Match_type_error
      | Match _ => No_match
    | Match_type_error => Match_type_error
    | Match env' => pmatch_list envC s ps xs env'
  | _, _, _ => Match_type_error
end

/- HOL4: Definition can_pmatch_all_def:
  (can_pmatch_all envC refs [] v ⇔ T) ∧
  (can_pmatch_all envC refs (p::ps) v ⇔
     if pmatch envC refs p v [] = Match_type_error then F
     else can_pmatch_all envC refs ps v) -/
def can_pmatch_all (envC : «namespace» mlstring mlstring (Nat × stamp)) (refs : List (store_v v)) :
    List pat → v → Prop
  | [], _ => True
  | p :: ps, x =>
    if pmatch envC refs p x [] = Match_type_error then False
    else can_pmatch_all envC refs ps x

/- HOL4: Definition build_rec_env_def:
  (build_rec_env:(varN#varN#exp)list ->(v)sem_env ->((mlstring),(mlstring),(v))namespace
                 ->((mlstring),(mlstring),(v))namespace) funs cl_env add_to_env =
  FOLDR (λ(f,x,e) env'. nsBind f (Recclosure cl_env funs f) env')
        add_to_env funs -/
def build_rec_env (funs : List (varN × varN × exp)) (cl_env : sem_env v)
    (add_to_env : «namespace» mlstring mlstring v) : «namespace» mlstring mlstring v :=
  FOLDR (fun (f, _x, _e) env' => nsBind f (Recclosure cl_env funs f) env') add_to_env funs

/- HOL4: Definition find_recfun_def:
  (find_recfun:mlstring ->(mlstring#'a#'b)list ->('a#'b)option) n funs =
  case funs of
    [] => NONE
  | (f,x,e)::funs' => if f = n then SOME (x,e) else find_recfun n funs' -/
def find_recfun {α β : Type} (n : mlstring) : List (mlstring × α × β) → Option (α × β)
  | [] => none
  | (f, x, e) :: funs' => if f = n then some (x, e) else find_recfun n funs'

/- HOL4: Datatype:
  eq_result =
     Eq_val bool
   | Eq_type_error -/
inductive eq_result where
  | Eq_val : Prop → eq_result
  | Eq_type_error : eq_result
  deriving Inhabited

export eq_result (Eq_val Eq_type_error)

/- HOL4: Definition do_eq_def:
  do_eq (Litv l1) (Litv l2) =
    (if lit_same_type l1 l2 then Eq_val (l1 = l2) else Eq_type_error) ∧
  do_eq (Loc b1 l1) (Loc b2 l2) =
    (if b1 ∧ b2 then Eq_val (l1 = l2) else Eq_type_error) ∧
  do_eq (Conv cn1 vs1) (Conv cn2 vs2) =
    (if cn1 = cn2 ∧ LENGTH vs1 = LENGTH vs2 then do_eq_list vs1 vs2
     else if ctor_same_type cn1 cn2 then Eq_val F
     else Eq_type_error) ∧
  do_eq (Vectorv vs1) (Vectorv vs2) =
    (if LENGTH vs1 = LENGTH vs2 then do_eq_list vs1 vs2 else Eq_val F) ∧
  do_eq (Closure v0 v3 v4) (Closure v5 v6 v7) = Eq_val T ∧
  do_eq (Closure v8 v9 v10) (Recclosure v11 v12 v13) = Eq_val T ∧
  do_eq (Recclosure v14 v15 v16) (Closure v17 v18 v19) = Eq_val T ∧
  do_eq (Recclosure v20 v21 v22) (Recclosure v23 v24 v25) = Eq_val T ∧
  do_eq (Env v26 (gen1,id1)) (Env v27 (gen2,id2)) =
    Eq_val (gen1 = gen2 ∧ id1 = id2) ∧
  do_eq _ _ = Eq_type_error ∧
  do_eq_list [] [] = Eq_val T ∧
  do_eq_list (v1::vs1) (v2::vs2) =
    (case do_eq v1 v2 of
       Eq_val r => if ¬r then Eq_val F else do_eq_list vs1 vs2
     | Eq_type_error => Eq_type_error) ∧
  do_eq_list _ _ = Eq_val F -/
mutual
def do_eq : v → v → eq_result
  | Litv l1, Litv l2 => if lit_same_type l1 l2 then Eq_val (l1 = l2) else Eq_type_error
  | Loc b1 l1, Loc b2 l2 => if b1 ∧ b2 then Eq_val (l1 = l2) else Eq_type_error
  | Conv cn1 vs1, Conv cn2 vs2 =>
    if cn1 = cn2 ∧ LENGTH vs1 = LENGTH vs2 then do_eq_list vs1 vs2
    else if ctor_same_type cn1 cn2 then Eq_val False
    else Eq_type_error
  | Vectorv vs1, Vectorv vs2 =>
    if LENGTH vs1 = LENGTH vs2 then do_eq_list vs1 vs2 else Eq_val False
  | Closure _ _ _, Closure _ _ _ => Eq_val True
  | Closure _ _ _, Recclosure _ _ _ => Eq_val True
  | Recclosure _ _ _, Closure _ _ _ => Eq_val True
  | Recclosure _ _ _, Recclosure _ _ _ => Eq_val True
  | Env _ (gen1, id1), Env _ (gen2, id2) => Eq_val (gen1 = gen2 ∧ id1 = id2)
  | _, _ => Eq_type_error
def do_eq_list : List v → List v → eq_result
  | [], [] => Eq_val True
  | v1 :: vs1, v2 :: vs2 =>
    match do_eq v1 v2 with
    | Eq_val r => if ¬ r then Eq_val False else do_eq_list vs1 vs2
    | Eq_type_error => Eq_type_error
  | _, _ => Eq_val False
end

/- HOL4: Datatype:
  cmp_result =
     Cmp_val int
   | Cmp_type_error -/
inductive cmp_result where
  | Cmp_val : Int → cmp_result
  | Cmp_type_error : cmp_result
  deriving Inhabited

export cmp_result (Cmp_val Cmp_type_error)

/- HOL4: Definition compare_int_def:
  compare_int (i:int) j = if i < j then -1 else if j < i then 1 else 0 -/
def compare_int (i j : Int) : Int := if i < j then -1 else if j < i then 1 else 0

/- HOL4: Theorem compare_int_eq_zero:
  compare_int i j = 0 ⇔ i = j -/
theorem compare_int_eq_zero : ∀ (i j : Int), compare_int i j = 0 ↔ i = j := by
  intro i j
  unfold compare_int
  by_cases h1 : i < j
  · rw [if_pos h1]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · rw [if_neg h1]
    by_cases h2 : j < i
    · rw [if_pos h2]; constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · rw [if_neg h2]; constructor
      · intro _; omega
      · intro _; rfl

theorem _root_.Aux.PD_Eq_val_congr {p q : Prop} (h : p ↔ q) : Eq_val p = Eq_val q := by
  rw [propext h]

theorem _root_.Aux.PD_str_cmp_zero (s t : mlstring) :
    (if mlstring_lt s t then (-1 : Int) else if mlstring_lt t s then 1 else 0) = 0 ↔ s = t := by
  by_cases h1 : mlstring_lt s t
  · rw [if_pos h1]; constructor
    · intro h; exact absurd h (by decide)
    · intro h; subst h; exact absurd h1 (mlstring_lt_nonrefl s)
  · rw [if_neg h1]
    by_cases h2 : mlstring_lt t s
    · rw [if_pos h2]; constructor
      · intro h; exact absurd h (by decide)
      · intro h; subst h; exact absurd h2 (mlstring_lt_nonrefl s)
    · rw [if_neg h2]; constructor
      · intro _
        rcases mlstring_lt_cases s t with c | c | c
        · exact c
        · exact absurd c h1
        · exact absurd c h2
      · intro _; rfl

/- HOL4: Definition compare_lit_def:
  compare_lit (IntLit i) (IntLit j) = Cmp_val (compare_int i j) ∧
  compare_lit (Char c) (Char d) = Cmp_val (compare_int (&ORD c) (&ORD d)) ∧
  compare_lit (StrLit s) (StrLit t) =
    Cmp_val (if mlstring_lt s t then -1 else if mlstring_lt t s then 1 else 0) ∧
  compare_lit (Word8 w) (Word8 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit (Word64 w) (Word64 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit (Float64 w) (Float64 v) = Cmp_val (compare_int (&w2n w) (&w2n v)) ∧
  compare_lit _ _ = Cmp_type_error -/
def compare_lit : lit → lit → cmp_result
  | .IntLit i, .IntLit j => Cmp_val (compare_int i j)
  | .Char c, .Char d => Cmp_val (compare_int (ORD c : Int) (ORD d : Int))
  | .StrLit s, .StrLit t => Cmp_val (if mlstring_lt s t then -1 else if mlstring_lt t s then 1 else 0)
  | .Word8 w, .Word8 x => Cmp_val (compare_int (w2n w : Int) (w2n x : Int))
  | .Word64 w, .Word64 x => Cmp_val (compare_int (w2n w : Int) (w2n x : Int))
  | .Float64 w, .Float64 x => Cmp_val (compare_int (w2n w : Int) (w2n x : Int))
  | _, _ => Cmp_type_error

/- HOL4: Theorem compare_lit_eq:
  ∀l1 l2.
    (case compare_lit l1 l2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) =
    if lit_same_type l1 l2 then Eq_val (l1 = l2) else Eq_type_error -/
theorem compare_lit_eq :
    ∀ (l1 l2 : lit),
      (match compare_lit l1 l2 with
        | Cmp_val n => Eq_val (n = 0)
        | Cmp_type_error => Eq_type_error) =
      if lit_same_type l1 l2 then Eq_val (l1 = l2) else Eq_type_error := by
  intro l1 l2
  cases l1 <;> cases l2
  all_goals simp only [compare_lit, lit_same_type, if_false, if_pos trivial]
  all_goals try rfl
  all_goals apply Aux.PD_Eq_val_congr
  all_goals simp only [compare_int_eq_zero, lit.IntLit.injEq, lit.Char.injEq, lit.StrLit.injEq,
    lit.Word8.injEq, lit.Word64.injEq, lit.Float64.injEq, Int.natCast_inj, w2n,
    BitVec.toNat_inj, Aux.PD_str_cmp_zero]
  all_goals exact (Aux.PD_char_eq_iff _ _).symm

/- HOL4: Definition compare_stamp_def:
  compare_stamp (SOME (TypeStamp cn1 ty1 pos1)) (SOME (TypeStamp cn2 ty2 pos2)) =
    (if ty1 ≠ ty2 then Cmp_type_error
     else Cmp_val (if pos1 = pos2 ∧ cn1 ≠ cn2 then 1
                   else compare_int (&pos1) (&pos2))) ∧
  compare_stamp (SOME (ExnStamp n1)) (SOME (ExnStamp n2)) =
    Cmp_val (if n1 = n2 then 0 else 1) ∧
  compare_stamp NONE NONE = Cmp_val 0 ∧
  compare_stamp _ _ = Cmp_type_error -/
def compare_stamp : Option stamp → Option stamp → cmp_result
  | some (TypeStamp cn1 ty1 pos1), some (TypeStamp cn2 ty2 pos2) =>
    if ty1 ≠ ty2 then Cmp_type_error
    else Cmp_val (if pos1 = pos2 ∧ cn1 ≠ cn2 then 1 else compare_int (pos1 : Int) (pos2 : Int))
  | some (ExnStamp n1), some (ExnStamp n2) => Cmp_val (if n1 = n2 then 0 else 1)
  | none, none => Cmp_val 0
  | _, _ => Cmp_type_error

/- HOL4: Theorem compare_stamp_eq[local]:
  ∀cn1 cn2.
    (case compare_stamp cn1 cn2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) =
    if ctor_same_type cn1 cn2 then Eq_val (cn1 = cn2) else Eq_type_error -/
theorem compare_stamp_eq :
    ∀ (cn1 cn2 : Option stamp),
      (match compare_stamp cn1 cn2 with
        | Cmp_val n => Eq_val (n = 0)
        | Cmp_type_error => Eq_type_error) =
      if ctor_same_type cn1 cn2 then Eq_val (cn1 = cn2) else Eq_type_error := by
  intro cn1 cn2
  rcases cn1 with _ | ⟨c1, t1, p1⟩ | n1 <;> rcases cn2 with _ | ⟨c2, t2, p2⟩ | n2
  all_goals simp only [compare_stamp, ctor_same_type, same_type, if_false, if_pos trivial]
  all_goals try rfl
  · by_cases ht : t1 = t2
    · subst ht
      rw [if_neg (fun h => h rfl), if_pos rfl]
      apply Aux.PD_Eq_val_congr
      simp only [Option.some.injEq, stamp.TypeStamp.injEq, true_and]
      by_cases hp : p1 = p2
      · subst hp
        by_cases hc : c1 = c2
        · subst hc
          simp [compare_int]
        · rw [if_pos ⟨rfl, hc⟩]
          constructor
          · intro h; exact absurd h (by decide)
          · intro h; exact absurd h.1 hc
      · rw [if_neg (fun h => hp h.1), compare_int_eq_zero]
        constructor
        · intro h; exact absurd (Int.ofNat_inj.mp h) hp
        · intro h; exact absurd h.2 hp
    · rw [if_pos ht, if_neg ht]
  · apply Aux.PD_Eq_val_congr
    simp only [Option.some.injEq, stamp.ExnStamp.injEq]
    by_cases h : n1 = n2
    · simp [h]
    · simp [h]

/- HOL4: Definition do_compare_def:
  do_compare (Litv l1) (Litv l2) = compare_lit l1 l2 ∧
  do_compare (Loc b1 l1) (Loc b2 l2) =
    (if b1 ∧ b2 then Cmp_val (if l1 = l2 then 0 else 1) else Cmp_type_error) ∧
  do_compare (Conv cn1 vs1) (Conv cn2 vs2) =
    (if ¬ctor_same_type cn1 cn2 then Cmp_type_error
     else if cn1 = cn2 then
       if LENGTH vs1 = LENGTH vs2 then do_compare_list vs1 vs2
       else Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))
     else if ctor_same_type cn1 (SOME (ExnStamp 0)) then Cmp_val 1
     else if NULL vs1 ∧ ¬NULL vs2 then Cmp_val (-1)
     else if ¬NULL vs1 ∧ NULL vs2 then Cmp_val 1
     else compare_stamp cn1 cn2) ∧
  do_compare (Vectorv vs1) (Vectorv vs2) =
    (if LENGTH vs1 = LENGTH vs2 then do_compare_list vs1 vs2
     else Cmp_val (compare_int (&LENGTH vs1) (&LENGTH vs2))) ∧
  do_compare (Closure env1 n1 e1) (Closure env2 n2 e2) = Cmp_val 0 ∧
  do_compare (Closure env1 n1 e1) (Recclosure env2 funs2 n2) = Cmp_val 0 ∧
  do_compare (Recclosure env1 funs1 n1) (Closure env2 n2 e2) = Cmp_val 0 ∧
  do_compare (Recclosure env1 funs1 n1) (Recclosure env2 funs2 n2) = Cmp_val 0 ∧
  do_compare (Env env1 (gen1,id1)) (Env env2 (gen2,id2)) =
    Cmp_val (if gen1 = gen2 then compare_int (&id1) (&id2)
             else compare_int (&gen1) (&gen2)) ∧
  do_compare _ _ = Cmp_type_error ∧
  do_compare_list [] [] = Cmp_val 0 ∧
  do_compare_list [] (_::ys) = Cmp_val (-1) ∧
  do_compare_list (_::xs) [] = Cmp_val 1 ∧
  do_compare_list (x::xs) (y::ys) =
    (case do_compare x y of
       Cmp_val n => if n = 0 then do_compare_list xs ys else Cmp_val n
     | Cmp_type_error => Cmp_type_error) -/
mutual
def do_compare : v → v → cmp_result
  | Litv l1, Litv l2 => compare_lit l1 l2
  | Loc b1 l1, Loc b2 l2 => if b1 ∧ b2 then Cmp_val (if l1 = l2 then 0 else 1) else Cmp_type_error
  | Conv cn1 vs1, Conv cn2 vs2 =>
    if ¬ ctor_same_type cn1 cn2 then Cmp_type_error
    else if cn1 = cn2 then
      if LENGTH vs1 = LENGTH vs2 then do_compare_list vs1 vs2
      else Cmp_val (compare_int (LENGTH vs1 : Int) (LENGTH vs2 : Int))
    else if ctor_same_type cn1 (some (ExnStamp 0)) then Cmp_val 1
    else if NULL vs1 ∧ ¬ NULL vs2 then Cmp_val (-1)
    else if ¬ NULL vs1 ∧ NULL vs2 then Cmp_val 1
    else compare_stamp cn1 cn2
  | Vectorv vs1, Vectorv vs2 =>
    if LENGTH vs1 = LENGTH vs2 then do_compare_list vs1 vs2
    else Cmp_val (compare_int (LENGTH vs1 : Int) (LENGTH vs2 : Int))
  | Closure _ _ _, Closure _ _ _ => Cmp_val 0
  | Closure _ _ _, Recclosure _ _ _ => Cmp_val 0
  | Recclosure _ _ _, Closure _ _ _ => Cmp_val 0
  | Recclosure _ _ _, Recclosure _ _ _ => Cmp_val 0
  | Env _ (gen1, id1), Env _ (gen2, id2) =>
    Cmp_val (if gen1 = gen2 then compare_int (id1 : Int) (id2 : Int)
             else compare_int (gen1 : Int) (gen2 : Int))
  | _, _ => Cmp_type_error
def do_compare_list : List v → List v → cmp_result
  | [], [] => Cmp_val 0
  | [], _ :: _ => Cmp_val (-1)
  | _ :: _, [] => Cmp_val 1
  | x :: xs, y :: ys =>
    match do_compare x y with
    | Cmp_val n => if n = 0 then do_compare_list xs ys else Cmp_val n
    | Cmp_type_error => Cmp_type_error
end

/- HOL4: Theorem do_compare_eq:
  (∀v1 v2.
    (case do_compare v1 v2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = do_eq v1 v2) ∧
  (∀vs1 vs2.
    (case do_compare_list vs1 vs2 of
       Cmp_val n => Eq_val (n = 0)
     | Cmp_type_error => Eq_type_error) = do_eq_list vs1 vs2) -/
theorem do_compare_eq :
    (∀ (v1 v2 : v),
      (match do_compare v1 v2 with
        | Cmp_val n => Eq_val (n = 0)
        | Cmp_type_error => Eq_type_error) = do_eq v1 v2) ∧
    (∀ (vs1 vs2 : List v),
      (match do_compare_list vs1 vs2 with
        | Cmp_val n => Eq_val (n = 0)
        | Cmp_type_error => Eq_type_error) = do_eq_list vs1 vs2) := by
  have refl : ∀ c, ctor_same_type c c := by
    intro c; rcases c with _ | ⟨_, _, _⟩ | _ <;> simp [ctor_same_type, same_type]
  have ne0 : ∀ (n : Int), n ≠ 0 → Eq_val (n = 0) = Eq_val False :=
    fun n hn => Aux.PD_Eq_val_congr ⟨fun e => hn e, False.elim⟩
  apply do_compare.mutual_induct
  · intro l1 l2; rw [do_compare, do_eq]; exact compare_lit_eq l1 l2
  · intro b1 l1 b2 l2 h; rw [do_compare, do_eq, if_pos h, if_pos h]
    apply Aux.PD_Eq_val_congr; by_cases e : l1 = l2 <;> simp [e]
  · intro b1 l1 b2 l2 h; rw [do_compare, do_eq, if_neg h, if_neg h]
  · intro cn1 vs1 cn2 vs2 h
    rw [do_compare, do_eq, if_pos h,
      if_neg (fun h' : cn1 = cn2 ∧ LENGTH vs1 = LENGTH vs2 => h (h'.1 ▸ refl cn1)), if_neg h]
  · intro vs1 cn2 vs2 hl hns ih
    rw [do_compare, do_eq, if_neg hns, if_pos rfl, if_pos hl, if_pos ⟨rfl, hl⟩]; exact ih
  · intro vs1 cn2 vs2 hl hns
    rw [do_compare, do_eq, if_neg hns, if_pos rfl, if_neg hl, if_neg (fun h => hl h.2),
      if_pos (refl cn2)]
    apply ne0; intro e; rw [compare_int_eq_zero] at e; exact hl (Int.ofNat_inj.mp e)
  · intro cn1 vs1 cn2 vs2 h1 hne hexn
    rw [do_compare, do_eq, if_neg h1, if_neg hne, if_pos hexn, if_neg (fun h => hne h.1),
      if_pos (Classical.not_not.mp h1)]
    exact ne0 1 (by decide)
  · intro cn1 vs1 cn2 vs2 h1 hne hexn hn
    rw [do_compare, do_eq, if_neg h1, if_neg hne, if_neg hexn, if_pos hn, if_neg (fun h => hne h.1),
      if_pos (Classical.not_not.mp h1)]
    exact ne0 (-1) (by decide)
  · intro cn1 vs1 cn2 vs2 h1 hne hexn hn hn2
    rw [do_compare, do_eq, if_neg h1, if_neg hne, if_neg hexn, if_neg hn, if_pos hn2,
      if_neg (fun h => hne h.1), if_pos (Classical.not_not.mp h1)]
    exact ne0 1 (by decide)
  · intro cn1 vs1 cn2 vs2 h1 hne hexn hn hn2
    rw [do_compare, do_eq, if_neg h1, if_neg hne, if_neg hexn, if_neg hn, if_neg hn2,
      if_neg (fun h => hne h.1), if_pos (Classical.not_not.mp h1)]
    rw [compare_stamp_eq, if_pos (Classical.not_not.mp h1)]
    exact Aux.PD_Eq_val_congr ⟨fun e => hne e, False.elim⟩
  · intro vs1 vs2 hl ih; rw [do_compare, do_eq, if_pos hl, if_pos hl]; exact ih
  · intro vs1 vs2 hl
    rw [do_compare, do_eq, if_neg hl, if_neg hl]
    apply ne0; intro e; rw [compare_int_eq_zero] at e; exact hl (Int.ofNat_inj.mp e)
  · intros; rw [do_compare, do_eq]; exact Aux.PD_Eq_val_congr ⟨fun _ => trivial, fun _ => rfl⟩
  · intros; rw [do_compare, do_eq]; exact Aux.PD_Eq_val_congr ⟨fun _ => trivial, fun _ => rfl⟩
  · intros; rw [do_compare, do_eq]; exact Aux.PD_Eq_val_congr ⟨fun _ => trivial, fun _ => rfl⟩
  · intros; rw [do_compare, do_eq]; exact Aux.PD_Eq_val_congr ⟨fun _ => trivial, fun _ => rfl⟩
  · intro a g1 i1 b g2 i2
    rw [do_compare, do_eq]
    apply Aux.PD_Eq_val_congr
    by_cases hg : g1 = g2
    · subst hg; rw [if_pos rfl, compare_int_eq_zero]; simp only [true_and]; exact Int.ofNat_inj
    · rw [if_neg hg, compare_int_eq_zero]
      constructor
      · intro e; exact absurd (Int.ofNat_inj.mp e) hg
      · intro e; exact absurd e.1 hg
  · intro t x h1 h2 h3 h4 h5 h6 h7 h8 h9
    cases t <;> cases x
    all_goals first
      | (exfalso; first
          | exact h1 _ _ rfl rfl | exact h2 _ _ _ _ rfl rfl | exact h3 _ _ _ _ rfl rfl
          | exact h4 _ _ rfl rfl | exact h5 _ _ _ _ _ _ rfl rfl | exact h6 _ _ _ _ _ _ rfl rfl
          | exact h7 _ _ _ _ _ _ rfl rfl | exact h8 _ _ _ _ _ _ rfl rfl
          | exact h9 _ _ _ _ _ _ rfl rfl)
      | simp [do_compare, do_eq]
  · rw [do_compare_list, do_eq_list]; exact Aux.PD_Eq_val_congr ⟨fun _ => trivial, fun _ => rfl⟩
  · intros; rw [do_compare_list, do_eq_list] <;> first | exact ne0 (-1) (by decide) | simp
  · intros; rw [do_compare_list, do_eq_list] <;> first | exact ne0 1 (by decide) | simp
  · intro x xs y ys h ih1 ih2
    rw [do_compare_list, do_eq_list, ← ih1, h]
    simp only []
    rw [if_pos trivial, if_neg (fun h => h trivial)]; exact ih2
  · intro x xs y ys n h hn ih1
    rw [do_compare_list, do_eq_list, ← ih1, h]
    simp only []
    rw [if_neg hn, if_pos hn]; exact ne0 n hn
  · intro x xs y ys h ih1
    rw [do_compare_list, do_eq_list, ← ih1, h]

/- HOL4: Theorem do_compare_eq_iff:
  ∀v1 v2.
    (do_eq v1 v2 = Eq_type_error ⇔ do_compare v1 v2 = Cmp_type_error) ∧
    (do_eq v1 v2 = Eq_val T ⇔ do_compare v1 v2 = Cmp_val 0) -/
theorem do_compare_eq_iff :
    ∀ (v1 v2 : v),
      (do_eq v1 v2 = Eq_type_error ↔ do_compare v1 v2 = Cmp_type_error) ∧
      (do_eq v1 v2 = Eq_val True ↔ do_compare v1 v2 = Cmp_val 0) := by
  intro v1 v2
  have h := do_compare_eq.1 v1 v2
  rw [← h]
  cases do_compare v1 v2 with
  | Cmp_val n =>
    simp only [reduceCtorEq, true_and, eq_result.Eq_val.injEq,
      cmp_result.Cmp_val.injEq]
    constructor
    · intro e; exact of_eq_true e
    · intro e; exact eq_true e
  | Cmp_type_error => simp

/- HOL4: Definition do_opapp_def:
  do_opapp vs =
     case vs of
     | [Closure env n e; v] => SOME (env with v := nsBind n v env.v,e)
     | [Recclosure env' funs n'; v] =>
       if ALL_DISTINCT (MAP (λ(f,x,e). f) funs) then
         case find_recfun n' funs of
           NONE => NONE
         | SOME (n,e) =>
           SOME
             (env' with v := nsBind n v (build_rec_env funs env' env'.v),e)
       else NONE
     | _ => NONE -/
def do_opapp (vs : List v) : Option (sem_env v × exp) :=
  match vs with
  | [Closure env n e, x] => some ({ env with v := nsBind n x env.v }, e)
  | [Recclosure env' funs n', x] =>
    if ALL_DISTINCT (MAP (fun (f, _x, _e) => f) funs) then
      match find_recfun n' funs with
      | none => none
      | some (n, e) => some ({ env' with v := nsBind n x (build_rec_env funs env' env'.v) }, e)
    else none
  | _ => none

/- HOL4: Definition v_to_list_def:
  v_to_list (Conv (SOME stamp) []) =
    (if stamp = TypeStamp «[]» list_type_num 0 then SOME [] else NONE) ∧
  v_to_list (Conv (SOME stamp) [v1; v2]) =
    (if stamp = TypeStamp «::» list_type_num 1 then
       case v_to_list v2 of NONE => NONE | SOME vs => SOME (v1::vs)
     else NONE) ∧
  v_to_list _ = NONE -/
def v_to_list : v → Option (List v)
  | Conv (some st) [] => if st = TypeStamp (mlit "[]") list_type_num 0 then some [] else none
  | Conv (some st) [v1, v2] =>
    if st = TypeStamp (mlit "::") list_type_num 1 then
      match v_to_list v2 with
      | none => none
      | some vs => some (v1 :: vs)
    else none
  | _ => none

/- HOL4: Definition list_to_v_def:
  list_to_v [] = Conv (SOME (TypeStamp «[]» list_type_num 0)) [] ∧
  list_to_v (x::xs) = Conv (SOME (TypeStamp «::» list_type_num 1)) [x; list_to_v xs] -/
def list_to_v : List v → v
  | [] => Conv (some (TypeStamp (mlit "[]") list_type_num 0)) []
  | x :: xs => Conv (some (TypeStamp (mlit "::") list_type_num 1)) [x, list_to_v xs]

/- HOL4: Definition v_to_char_list_def:
  v_to_char_list (Conv (SOME stamp) []) =
    (if stamp = TypeStamp «[]» list_type_num 0 then SOME "" else NONE) ∧
  v_to_char_list (Conv (SOME stamp) [Litv (Char c); v]) =
    (if stamp = TypeStamp «::» list_type_num 1 then
       case v_to_char_list v of NONE => NONE | SOME cs => SOME (STRING c cs)
     else NONE) ∧
  v_to_char_list _ = NONE -/
def v_to_char_list : v → Option string
  | Conv (some st) [] => if st = TypeStamp (mlit "[]") list_type_num 0 then some (lit "") else none
  | Conv (some st) [Litv (.Char c), x] =>
    if st = TypeStamp (mlit "::") list_type_num 1 then
      match v_to_char_list x with
      | none => none
      | some cs => some (STRING c cs)
    else none
  | _ => none

/- HOL4: Definition vs_to_string_def:
  vs_to_string [] = SOME «»  ∧
  vs_to_string (Litv (StrLit s1)::vs) =
    (case vs_to_string vs of NONE => NONE | SOME s2 => SOME (strcat s1 s2)) ∧
  vs_to_string (_::v1) = NONE -/
def vs_to_string : List v → Option mlstring
  | [] => some (mlit "")
  | Litv (StrLit s1) :: vs =>
    match vs_to_string vs with
    | none => none
    | some s2 => some (strcat s1 s2)
  | _ :: _ => none

/- HOL4: Definition maybe_to_v_def:
  maybe_to_v NONE = Conv (SOME (TypeStamp «None» option_type_num 0)) [] ∧
  maybe_to_v (SOME v) = Conv (SOME (TypeStamp «Some» option_type_num 1)) [v] -/
def maybe_to_v : Option v → v
  | none => Conv (some (TypeStamp (mlit "None") option_type_num 0)) []
  | some x => Conv (some (TypeStamp (mlit "Some") option_type_num 1)) [x]

/- HOL4: Definition v_to_id_def:
  v_to_id (Conv (SOME stamp) [Litv (StrLit s)]) =
     (if stamp = TypeStamp «Short» id_type_num 0 then
        SOME (Short s)
      else NONE) ∧
  v_to_id (Conv (SOME stamp) [Litv (StrLit s); v]) =
     (if stamp = TypeStamp «Long» id_type_num 1 then
        case v_to_id v of NONE => NONE | SOME id => SOME (Long s id)
      else NONE) ∧
  v_to_id _ = NONE -/
def v_to_id : v → Option (id mlstring mlstring)
  | Conv (some st) [Litv (StrLit s)] =>
    if st = TypeStamp (mlit "Short") id_type_num 0 then some (Short s) else none
  | Conv (some st) [Litv (StrLit s), x] =>
    if st = TypeStamp (mlit "Long") id_type_num 1 then
      match v_to_id x with
      | none => none
      | some i => some (Long s i)
    else none
  | _ => none

/- HOL4: Definition nat_to_v_def:
  nat_to_v n = Litv (IntLit (&n)) -/
def nat_to_v (n : Nat) : v := Litv (IntLit (n : Int))

/- HOL4: Definition maybe_all_list_def:
  maybe_all_list v =
    case v of
      [] => SOME []
    | NONE::vs => NONE
    | SOME x::vs =>
        case maybe_all_list vs of NONE => NONE | SOME xs => SOME (x::xs) -/
def maybe_all_list {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: vs =>
    match maybe_all_list vs with
    | none => none
    | some xs => some (x :: xs)

/- HOL4: Definition v_to_word64_def:
  v_to_word64 v =
    case v of
    | Litv (Word64 w) => SOME w
    | _ => NONE -/
def v_to_word64 (x : v) : Option word64 :=
  match x with
  | Litv (Word64 w) => some w
  | _ => none

/- HOL4: Definition v_to_word64_list_def:
  v_to_word64_list v =
    case v_to_list v of
    | NONE => NONE
    | SOME xs => maybe_all_list (MAP v_to_word64 xs) -/
def v_to_word64_list (x : v) : Option (List word64) :=
  match v_to_list x with
  | none => none
  | some xs => maybe_all_list (MAP v_to_word64 xs)

/- HOL4: Definition v_to_mlstring_def:
  v_to_mlstring v =
    case v of
    | Litv (StrLit s) => SOME s
    | _ => NONE -/
def v_to_mlstring (x : v) : Option mlstring :=
  match x with
  | Litv (StrLit s) => some s
  | _ => none

/- HOL4: Definition declare_env_def:
  declare_env (es:source_eval_state option) env =
    case es of
    | NONE => NONE
    | SOME s =>
      (case s.env_id_counter of
         (cur_gen,next_id,next_gen) =>
           SOME
             (Env env (cur_gen,next_id),
              SOME
                (s with
                 env_id_counter := (cur_gen,next_id + 1,next_gen)))) -/
def declare_env (es : Option source_eval_state) (env : sem_env v) :
    Option (v × Option source_eval_state) :=
  match es with
  | none => none
  | some s =>
    match s.env_id_counter with
    | (cur_gen, next_id, next_gen) =>
      some (Env env (cur_gen, next_id),
        some { s with env_id_counter := (cur_gen, next_id + 1, next_gen) })

/- HOL4: Definition data_v_def:
  (data_v v ⇔
     case v of
     | Litv _ => T
     | Conv v_ vs => data_v_list vs
     | Vectorv vs => data_v_list vs
     | _ => F) ∧
  (data_v_list [] ⇔ T) ∧
  (data_v_list (v::vs) ⇔ data_v v ∧ data_v_list vs) -/
mutual
def data_v : v → Prop
  | Litv _ => True
  | Conv _ vs => data_v_list vs
  | Vectorv vs => data_v_list vs
  | _ => False
def data_v_list : List v → Prop
  | [] => True
  | x :: xs => data_v x ∧ data_v_list xs
end

/- HOL4: Definition do_eval_def:
  do_eval vs (es:source_eval_state option) =
    case es of
    | NONE => NONE
    | SOME s =>
      case vs of
      | [Env env id; decs_v] =>
        (case s.decode_decs decs_v of
           NONE => NONE
         | SOME decs =>
           if data_v decs_v then
             (case s.env_id_counter of
                (cur_gen,next_id,next_gen) =>
                  SOME (env,decs,
                        SOME (s with <| env_id_counter :=
                                          (next_gen,0,next_gen + 1);
                                        history :=
                                          s.history ++ [(id,decs_v)] |>)))
           else NONE)
      | _ => NONE -/
def do_eval (vs : List v) (es : Option source_eval_state) :
    Option (sem_env v × List dec × Option source_eval_state) :=
  match es with
  | none => none
  | some s =>
    match vs with
    | [Env env i, decs_v] =>
      match s.decode_decs decs_v with
      | none => none
      | some decs =>
        if data_v decs_v then
          match s.env_id_counter with
          | (_cur_gen, _next_id, next_gen) =>
            some (env, decs,
              some { s with env_id_counter := (next_gen, 0, next_gen + 1),
                            history := s.history ++ [(i, decs_v)] })
        else none
    | _ => none

/- HOL4: Definition do_eval_init_def:
  do_eval_init vs (es:source_eval_state option) =
    case es of
    | NONE => NONE
    | SOME s =>
      case vs of
      | [Conv NONE [st_v; cl]] =>
          if ¬s.initialised ∧ s.init_ok st_v cl
          then SOME (s with <| initialised := T; closure := cl |>) else NONE
      | _ => NONE -/
def do_eval_init (vs : List v) (es : Option source_eval_state) : Option source_eval_state :=
  match es with
  | none => none
  | some s =>
    match vs with
    | [Conv none [st_v, cl]] =>
      if ¬ s.initialised ∧ s.init_ok st_v cl
      then some { s with initialised := True, closure := cl } else none
    | _ => none

/- HOL4: Definition reset_env_generation_def:
  reset_env_generation (prior_es:source_eval_state option) es =
    case (prior_es,es) of
    | (SOME prior_s',SOME s') =>
      (case (prior_s'.env_id_counter,s'.env_id_counter) of
         ((cur_gen,next_id,v5),v6,v8,next_gen) =>
           SOME (s' with env_id_counter := (cur_gen,next_id,next_gen)))
    | _ => es -/
def reset_env_generation (prior_es es : Option source_eval_state) : Option source_eval_state :=
  match prior_es, es with
  | some prior_s', some s' =>
    match prior_s'.env_id_counter, s'.env_id_counter with
    | (cur_gen, next_id, _v5), (_v6, _v8, next_gen) =>
      some { s' with env_id_counter := (cur_gen, next_id, next_gen) }
  | _, _ => es

/- HOL4: Definition copy_array_def:
  copy_array (src,srcoff) len d =
    if
      srcoff < 0 ∨ len < 0 ∨ LENGTH src < Num (ABS (I (srcoff + len)))
    then
      NONE
    else
      (let
         copied =
           TAKE (Num (ABS (I len))) (DROP (Num (ABS (I srcoff))) src)
       in
         case d of
           NONE => SOME copied
         | SOME (dst,dstoff) =>
           if dstoff < 0 ∨ LENGTH dst < Num (ABS (I (dstoff + len))) then
             NONE
           else
             SOME
               (TAKE (Num (ABS (I dstoff))) dst ⧺ copied ⧺
                DROP (Num (ABS (I (dstoff + len)))) dst)) -/
def copy_array {α : Type} : List α × Int → Int → Option (List α × Int) → Option (List α)
  | (src, srcoff), len, d =>
    if srcoff < 0 ∨ len < 0 ∨ LENGTH src < Num (ABS (I (srcoff + len))) then none
    else
      let copied := TAKE (Num (ABS (I len))) (DROP (Num (ABS (I srcoff))) src)
      match d with
      | none => some copied
      | some (dst, dstoff) =>
        if dstoff < 0 ∨ LENGTH dst < Num (ABS (I (dstoff + len))) then none
        else some (TAKE (Num (ABS (I dstoff))) dst ++ copied ++ DROP (Num (ABS (I (dstoff + len)))) dst)

/- HOL4: Definition ws_to_chars_def:
  ws_to_chars (ws:word8 list) = MAP (λw. CHR (w2n w)) ws -/
def ws_to_chars (ws : List word8) : List char := MAP (fun w => CHR (w2n w)) ws

/- HOL4: Definition chars_to_ws_def:
  chars_to_ws cs = MAP (λc. i2w (&ORD c)) cs :word8 list -/
def chars_to_ws (cs : List char) : List word8 := MAP (fun c => i2w (ORD c : Int)) cs

/- HOL4: Definition shift8_lookup_def:
  shift8_lookup sh =
    case sh of
    |  Lsl => word_lsl
    | Lsr => word_lsr
    | Asr => word_asr
    | Ror => word_ror : word8 -> num -> word8 -/
def shift8_lookup (sh : shift) : word8 → Nat → word8 :=
  match sh with
  | Lsl => word_lsl
  | Lsr => word_lsr
  | Asr => word_asr
  | Ror => word_ror

/- HOL4: Definition shift64_lookup_def:
  shift64_lookup sh =
    case sh of
    | Lsl => word_lsl
    | Lsr => word_lsr
    | Asr => word_asr
    | Ror => word_ror : word64 -> num -> word64 -/
def shift64_lookup (sh : shift) : word64 → Nat → word64 :=
  match sh with
  | Lsl => word_lsl
  | Lsr => word_lsr
  | Asr => word_asr
  | Ror => word_ror

/- HOL4: Datatype:
  exp_or_val = Exp exp | Val v -/
inductive exp_or_val where
  | Exp : exp → exp_or_val
  | Val : v → exp_or_val
  deriving Inhabited

export exp_or_val (Exp Val)

/- HOL4: Type store_ffi = “: 'v store # 'ffi ffi_state” -/
abbrev store_ffi (φ α : Type) : Type := store α × ffi_state φ

/- HOL4: Definition xor_bytes_def:
  xor_bytes [] bs2 = SOME (bs2:word8 list) ∧
  xor_bytes bs1 [] = NONE ∧
  xor_bytes (b1::bs1) (b2::bs2) =
    case xor_bytes bs1 bs2 of
    | NONE => NONE
    | SOME rest => SOME (word_xor b1 b2 :: rest) -/
def xor_bytes : List word8 → List word8 → Option (List word8)
  | [], bs2 => some bs2
  | _, [] => none
  | b1 :: bs1, b2 :: bs2 =>
    match xor_bytes bs1 bs2 with
    | none => none
    | some rest => some (word_xor b1 b2 :: rest)

/- HOL4: Datatype:
  dest_thunk_ret
    = BadRef
    | NotThunk
    | IsThunk thunk_mode v -/
inductive dest_thunk_ret where
  | BadRef : dest_thunk_ret
  | NotThunk : dest_thunk_ret
  | IsThunk : thunk_mode → v → dest_thunk_ret
  deriving Inhabited

export dest_thunk_ret (BadRef NotThunk IsThunk)

/- HOL4: Definition dest_thunk_def:
  dest_thunk [Loc b n] st =
    (case store_lookup n st of
     | NONE => BadRef
     | SOME (Thunk Evaluated v) =>
         if b then BadRef else IsThunk Evaluated v
     | SOME (Thunk NotEvaluated v) =>
         if b then BadRef else IsThunk NotEvaluated v
     | SOME _ => NotThunk) ∧
  dest_thunk vs st = NotThunk -/
def dest_thunk : List v → List (store_v v) → dest_thunk_ret
  | [Loc b n], st =>
    match store_lookup n st with
    | none => BadRef
    | some (.Thunk Evaluated x) => if b then BadRef else IsThunk Evaluated x
    | some (.Thunk NotEvaluated x) => if b then BadRef else IsThunk NotEvaluated x
    | some _ => NotThunk
  | _, _ => NotThunk

/- HOL4: Definition update_thunk_def:
  update_thunk [Loc F n] st [v] =
    (case dest_thunk [v] st of
     | NotThunk => store_assign n (Thunk Evaluated v) st
     | _ => NONE) ∧
  update_thunk _ st _ = NONE
  Lean: the boolean `F` in the pattern becomes the test `¬ b` (bool is Prop). -/
def update_thunk : List v → List (store_v v) → List v → Option (List (store_v v))
  | [Loc b n], st, [x] =>
    if b then none
    else
      match dest_thunk [x] st with
      | NotThunk => store_assign n (.Thunk Evaluated x) st
      | _ => none
  | _, _, _ => none

/- HOL4: Definition bad_thunk_update_def:
  bad_thunk_update m v st ⇔
    m = Evaluated ∧ dest_thunk [v] st ≠ NotThunk -/
def bad_thunk_update (m : thunk_mode) (x : v) (st : List (store_v v)) : Prop :=
  m = Evaluated ∧ dest_thunk [x] st ≠ NotThunk

/- HOL4: Definition thunk_op_def:
  thunk_op (s: v store_v list, t: 'ffi ffi_state) th_op vs =
    case (th_op,vs) of
    | (AllocThunk m, [v]) =>
        (if bad_thunk_update m v s then NONE else
         let (s',n) = store_alloc (Thunk m v) s in
           SOME ((s',t), Rval (Loc F n)))
    | (UpdateThunk m, [Loc F lnum; v]) =>
        (if bad_thunk_update m v s then NONE else
         case store_assign lnum (Thunk m v) s of
         | SOME s' => SOME ((s',t), Rval (Conv NONE []))
         | NONE => NONE)
    | _ => NONE
  Lean: the boolean `F` in the pattern `Loc F lnum` becomes the test `¬ b`. -/
def thunk_op {φ ε : Type} : List (store_v v) × ffi_state φ → ast.thunk_op → List v →
    Option ((List (store_v v) × ffi_state φ) × result v ε)
  | (s, t), th_op, vs =>
    match th_op, vs with
    | AllocThunk m, [x] =>
      if bad_thunk_update m x s then none
      else
        let (s', n) := store_alloc (.Thunk m x) s
        some ((s', t), Rval (Loc False n))
    | UpdateThunk m, [Loc b lnum, x] =>
      if b then none
      else if bad_thunk_update m x s then none
      else
        match store_assign lnum (.Thunk m x) s with
        | some s' => some ((s', t), Rval (Conv none []))
        | none => none
    | _, _ => none

/- HOL4: Definition check_type_def:
  check_type BoolT v = (v = Boolv T ∨ v = Boolv F) ∧
  check_type IntT v = (∃i. v = Litv (IntLit i)) ∧
  check_type CharT v = (∃c. v = Litv (Char c)) ∧
  check_type StrT v = (∃s. v = Litv (StrLit s)) ∧
  check_type (WordT W8) v = (∃w. v = Litv (Word8 w)) ∧
  check_type (WordT W64) v = (∃w. v = Litv (Word64 w)) ∧
  check_type Float64T v = (∃w. v = Litv (Float64 w)) -/
def check_type : prim_type → v → Prop
  | BoolT, x => x = Boolv True ∨ x = Boolv False
  | IntT, x => ∃ i, x = Litv (IntLit i)
  | CharT, x => ∃ c, x = Litv (.Char c)
  | StrT, x => ∃ s, x = Litv (StrLit s)
  | WordT W8, x => ∃ w, x = Litv (Word8 w)
  | WordT W64, x => ∃ w, x = Litv (Word64 w)
  | Float64T, x => ∃ w, x = Litv (.Float64 w)

/- HOL4: Definition con_arity_def:
  con_arity envC cn =
    case nsLookup envC cn of
    | NONE => 0
    | SOME (n:num,stamp:stamp) => n -/
def con_arity {α β : Type} (envC : «namespace» α β (Nat × stamp)) (cn : id α β) : Nat :=
  match nsLookup envC cn with
  | none => 0
  | some (n, _) => n

/- HOL4: Definition check_shape_def:
  check_shape envC AnyA v = T ∧
  check_shape envC (PrimA ty) v = check_type ty v ∧
  check_shape envC (ConsA cn) v =
    (pmatch envC [] (Pcon (SOME cn) (REPLICATE (con_arity envC cn) Pany)) v [] ≠
     Match_type_error) ∧
  check_shape envC (TupleA sas) v =
    (case v of
     | Conv NONE vs => check_shapes envC sas vs
     | _ => F) ∧
  check_shape envC (ListA sa) v =
    (case v_to_list v of
     | NONE => F
     | SOME vs => EVERY (check_shape envC sa) vs) ∧
  check_shapes envC [] [] = T ∧
  check_shapes envC (sa::sas) (v::vs) =
    (check_shape envC sa v ∧ check_shapes envC sas vs) ∧
  check_shapes envC _ _ = F -/
mutual
def check_shape (envC : «namespace» mlstring mlstring (Nat × stamp)) : shape_assert → v → Prop
  | AnyA, _ => True
  | PrimA ty, x => check_type ty x
  | ConsA cn, x =>
    pmatch envC [] (Pcon (some cn) (REPLICATE (con_arity envC cn) Pany)) x [] ≠ Match_type_error
  | TupleA sas, x =>
    match x with
    | Conv none vs => check_shapes envC sas vs
    | _ => False
  | ListA sa, x =>
    match v_to_list x with
    | none => False
    | some vs => EVERY (check_shape envC sa) vs
def check_shapes (envC : «namespace» mlstring mlstring (Nat × stamp)) :
    List shape_assert → List v → Prop
  | [], [] => True
  | sa :: sas, x :: xs => check_shape envC sa x ∧ check_shapes envC sas xs
  | _, _ => False
end

/- HOL4: Definition dest_Litv_def[simp]:
  dest_Litv (Litv v) = SOME v ∧
  dest_Litv _ = NONE -/
def dest_Litv : v → Option lit
  | Litv l => some l
  | _ => none

/- HOL4: Definition the_Litv_IntLit_def[simp]:
  the_Litv_IntLit (Litv (IntLit i)) = i
  (unspecified (ARB) on other values) -/
def the_Litv_IntLit : v → Int
  | Litv (IntLit i) => i
  | _ => ARB

/- HOL4: Definition the_Litv_Word8_def[simp]:
  the_Litv_Word8 (Litv (Word8 w)) = w -/
def the_Litv_Word8 : v → word8
  | Litv (Word8 w) => w
  | _ => ARB

/- HOL4: Definition the_Litv_Word64_def[simp]:
  the_Litv_Word64 (Litv (Word64 w)) = w -/
def the_Litv_Word64 : v → word64
  | Litv (Word64 w) => w
  | _ => ARB

/- HOL4: Definition the_Litv_Float64_def[simp]:
  the_Litv_Float64 (Litv (Float64 w)) = w -/
def the_Litv_Float64 : v → word64
  | Litv (.Float64 w) => w
  | _ => ARB

/- HOL4: Definition the_Litv_Char_def[simp]:
  the_Litv_Char (Litv (Char c)) = c -/
def the_Litv_Char : v → char
  | Litv (.Char c) => c
  | _ => ARB

/- HOL4: Definition the_Boolv_def[simp]:
  the_Boolv v = (v = Boolv T) -/
def the_Boolv (x : v) : Prop := x = Boolv True

/- HOL4: Definition num_cmp_def[simp]:
  num_cmp Lt  i j = (i <  j:num) ∧
  num_cmp Leq i j = (i <= j) ∧
  num_cmp Gt  i j = (i >  j) ∧
  num_cmp Geq i j = (i >= j) -/
def num_cmp : opb → Nat → Nat → Prop
  | Lt, i, j => i < j
  | Leq, i, j => i ≤ j
  | Gt, i, j => i > j
  | Geq, i, j => i ≥ j

/- HOL4: Definition int_cmp_def[simp]:
  int_cmp Lt  i j = (i <  j:int) ∧
  int_cmp Leq i j = (i <= j) ∧
  int_cmp Gt  i j = (i >  j) ∧
  int_cmp Geq i j = (i >= j) -/
def int_cmp : opb → Int → Int → Prop
  | Lt, i, j => i < j
  | Leq, i, j => i ≤ j
  | Gt, i, j => i > j
  | Geq, i, j => i ≥ j

/- HOL4: Definition str_cmp_def[simp]:
  str_cmp F Lt  i j = mlstring$mlstring_lt i j ∧
  str_cmp F Leq i j = mlstring$mlstring_le i j ∧
  str_cmp F Gt  i j = mlstring$mlstring_gt i j ∧
  str_cmp F Geq i j = mlstring$mlstring_ge i j ∧
  str_cmp T Lt  i j = mlstring$fast_lt i j ∧
  str_cmp T Leq i j = mlstring$fast_le i j ∧
  str_cmp T Gt  i j = mlstring$fast_gt i j ∧
  str_cmp T Geq i j = mlstring$fast_ge i j
  Lean: the boolean first argument is a Prop, so the case split is an `if`. -/
def str_cmp (b : Prop) (cmp : opb) (i j : mlstring) : Prop :=
  if b then
    match cmp with
    | Lt => fast_lt i j
    | Leq => fast_le i j
    | Gt => fast_gt i j
    | Geq => fast_ge i j
  else
    match cmp with
    | Lt => mlstring_lt i j
    | Leq => mlstring_le i j
    | Gt => mlstring_gt i j
    | Geq => mlstring_ge i j

/- HOL4: Definition do_test_def:
  do_test Equal ty v1 v2 =
    (if check_type ty v1 ∧ check_type ty v2 then
       (if ty = Float64T
        then Eq_val (fp64_equal (the_Litv_Float64 v1) (the_Litv_Float64 v2))
        else do_eq v1 v2)
     else Eq_type_error) ∧
  do_test (Compare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (IntT,     SOME (IntLit i),  SOME (IntLit j))  => Eq_val (int_cmp cmp i j)
     | (CharT,    SOME (Char c),    SOME (Char d))    => Eq_val (num_cmp cmp (ORD c) (ORD d))
     | (WordT W8, SOME (Word8 w),   SOME (Word8 v))   => Eq_val (num_cmp cmp (w2n w) (w2n v))
     | (Float64T, SOME (Float64 w), SOME (Float64 v)) => Eq_val (fp_cmp cmp w v)
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp F cmp s t)
     | _ => Eq_type_error) ∧
  do_test (AltCompare cmp) ty v1 v2 =
    (case (ty, dest_Litv v1, dest_Litv v2) of
     | (StrT,     SOME (StrLit s),  SOME (StrLit t))  => Eq_val (str_cmp T cmp s t)
     | _ => Eq_type_error) -/
def do_test : test → prim_type → v → v → eq_result
  | .Equal, ty, v1, v2 =>
    if check_type ty v1 ∧ check_type ty v2 then
      (if ty = Float64T then Eq_val (fp64_equal (the_Litv_Float64 v1) (the_Litv_Float64 v2))
       else do_eq v1 v2)
    else Eq_type_error
  | Compare cmp, ty, v1, v2 =>
    match ty, dest_Litv v1, dest_Litv v2 with
    | IntT, some (IntLit i), some (IntLit j) => Eq_val (semanticPrimitives.int_cmp cmp i j)
    | CharT, some (.Char c), some (.Char d) => Eq_val (semanticPrimitives.num_cmp cmp (ORD c) (ORD d))
    | WordT W8, some (Word8 w), some (Word8 x) => Eq_val (semanticPrimitives.num_cmp cmp (w2n w) (w2n x))
    | Float64T, some (.Float64 w), some (.Float64 x) => Eq_val (fp_cmp cmp w x)
    | StrT, some (StrLit s), some (StrLit t) => Eq_val (semanticPrimitives.str_cmp False cmp s t)
    | _, _, _ => Eq_type_error
  | AltCompare cmp, ty, v1, v2 =>
    match ty, dest_Litv v1, dest_Litv v2 with
    | StrT, some (StrLit s), some (StrLit t) => Eq_val (semanticPrimitives.str_cmp True cmp s t)
    | _, _, _ => Eq_type_error

/- HOL4: Definition do_arith_def:
  (do_arith a Float64T vals =
     case (a, MAP the_Litv_Float64 vals) of
     | (Absolute, [v1])   => SOME (INR $ Litv $ Float64 $ fp64_abs v1)
     | (Neg,  [v1])       => SOME (INR $ Litv $ Float64 $ fp64_negate v1)
     | (Sqrt, [v1])       => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_sqrt roundTiesToEven v1)
     | (Add,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_add roundTiesToEven v1 v2)
     | (Sub,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_sub roundTiesToEven v1 v2)
     | (Mul,  [v1;v2])    => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_mul roundTiesToEven v1 v2)
     | (Div _, [v1;v2])   => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_div roundTiesToEven v1 v2)
     | (FMA,  [v1;v2;v3]) => SOME (INR $ Litv $ Float64 $ fix_NaN $ fp64_mul_add roundTiesToEven v2 v3 v1)
     | _ => NONE) ∧
  (do_arith a IntT vals =
     case (a, MAP the_Litv_IntLit vals) of
     | (Add,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 + v2)
     | (Sub,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 - v2)
     | (Mul,  [v1;v2]) => SOME (INR $ Litv $ IntLit $ v1 * v2)
     | (Div RoundDown,   [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 / v2))
     | (Mod RoundDown,   [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 % v2))
     | (Div TowardsZero, [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 quot v2))
     | (Mod TowardsZero, [v1;v2]) => SOME (if v2 = 0 then INL div_exn_v else
                                           INR (Litv $ IntLit $ v1 rem v2))
     | _ => NONE) ∧
  (do_arith a (WordT W8) vals =
     case (a, MAP the_Litv_Word8 vals) of
     | (Add, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_add v1 v2)
     | (Sub, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_sub v1 v2)
     | (And, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_and v1 v2)
     | (Or,  [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_or v1 v2)
     | (Xor, [v1;v2]) => SOME (INR $ Litv $ Word8 $ word_xor v1 v2)
     | (Shift sh, [v1;v2]) =>
         SOME (INR $ Litv $ Word8 $ shift8_lookup sh v1 (w2n v2))
     | _ => NONE) ∧
  (do_arith a (WordT W64) vals =
     case (a, MAP the_Litv_Word64 vals) of
     | (Add, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_add v1 v2)
     | (Sub, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_sub v1 v2)
     | (And, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_and v1 v2)
     | (Or,  [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_or v1 v2)
     | (Xor, [v1;v2]) => SOME (INR $ Litv $ Word64 $ word_xor v1 v2)
     | (Shift sh, [v1;v2]) =>
         SOME (INR $ Litv $ Word64 $ shift64_lookup sh v1 (w2n v2))
     | _ => NONE) ∧
  (do_arith a BoolT vals =
     case (a, vals) of
     | (Not, [v1]) => SOME (INR $ Boolv (¬ (the_Boolv v1)))
     | _ => NONE) ∧
  (do_arith a _ vals = NONE) -/
def do_arith : arith → prim_type → List v → Option (Sum v v)
  | a, Float64T, vals =>
    match a, MAP the_Litv_Float64 vals with
    | .Absolute, [v1] => some (Sum.inr (Litv (.Float64 (fp64_abs v1))))
    | .Neg, [v1] => some (Sum.inr (Litv (.Float64 (fp64_negate v1))))
    | .Sqrt, [v1] => some (Sum.inr (Litv (.Float64 (fix_NaN (fp64_sqrt roundTiesToEven v1)))))
    | .Add, [v1, v2] => some (Sum.inr (Litv (.Float64 (fix_NaN (fp64_add roundTiesToEven v1 v2)))))
    | .Sub, [v1, v2] => some (Sum.inr (Litv (.Float64 (fix_NaN (fp64_sub roundTiesToEven v1 v2)))))
    | .Mul, [v1, v2] => some (Sum.inr (Litv (.Float64 (fix_NaN (fp64_mul roundTiesToEven v1 v2)))))
    | .Div _, [v1, v2] => some (Sum.inr (Litv (.Float64 (fix_NaN (fp64_div roundTiesToEven v1 v2)))))
    | .FMA, [v1, v2, v3] =>
      some (Sum.inr (Litv (.Float64 (fix_NaN (fp64_mul_add roundTiesToEven v2 v3 v1)))))
    | _, _ => none
  | a, IntT, vals =>
    match a, MAP the_Litv_IntLit vals with
    | .Add, [v1, v2] => some (Sum.inr (Litv (IntLit (v1 + v2))))
    | .Sub, [v1, v2] => some (Sum.inr (Litv (IntLit (v1 - v2))))
    | .Mul, [v1, v2] => some (Sum.inr (Litv (IntLit (v1 * v2))))
    | .Div RoundDown, [v1, v2] =>
      some (if v2 = 0 then Sum.inl div_exn_v else Sum.inr (Litv (IntLit (int_div v1 v2))))
    | .Mod RoundDown, [v1, v2] =>
      some (if v2 = 0 then Sum.inl div_exn_v else Sum.inr (Litv (IntLit (int_mod v1 v2))))
    | .Div TowardsZero, [v1, v2] =>
      some (if v2 = 0 then Sum.inl div_exn_v else Sum.inr (Litv (IntLit (int_quot v1 v2))))
    | .Mod TowardsZero, [v1, v2] =>
      some (if v2 = 0 then Sum.inl div_exn_v else Sum.inr (Litv (IntLit (int_rem v1 v2))))
    | _, _ => none
  | a, WordT W8, vals =>
    match a, MAP the_Litv_Word8 vals with
    | .Add, [v1, v2] => some (Sum.inr (Litv (Word8 (word_add v1 v2))))
    | .Sub, [v1, v2] => some (Sum.inr (Litv (Word8 (word_sub v1 v2))))
    | .And, [v1, v2] => some (Sum.inr (Litv (Word8 (word_and v1 v2))))
    | .Or, [v1, v2] => some (Sum.inr (Litv (Word8 (word_or v1 v2))))
    | .Xor, [v1, v2] => some (Sum.inr (Litv (Word8 (word_xor v1 v2))))
    | .Shift sh, [v1, v2] => some (Sum.inr (Litv (Word8 (shift8_lookup sh v1 (w2n v2)))))
    | _, _ => none
  | a, WordT W64, vals =>
    match a, MAP the_Litv_Word64 vals with
    | .Add, [v1, v2] => some (Sum.inr (Litv (Word64 (word_add v1 v2))))
    | .Sub, [v1, v2] => some (Sum.inr (Litv (Word64 (word_sub v1 v2))))
    | .And, [v1, v2] => some (Sum.inr (Litv (Word64 (word_and v1 v2))))
    | .Or, [v1, v2] => some (Sum.inr (Litv (Word64 (word_or v1 v2))))
    | .Xor, [v1, v2] => some (Sum.inr (Litv (Word64 (word_xor v1 v2))))
    | .Shift sh, [v1, v2] => some (Sum.inr (Litv (Word64 (shift64_lookup sh v1 (w2n v2)))))
    | _, _ => none
  | a, BoolT, vals =>
    match a, vals with
    | .Not, [v1] => some (Sum.inr (Boolv (¬ the_Boolv v1)))
    | _, _ => none
  | _, _, _ => none

/- HOL4: Definition index_in_bounds_def:
  index_in_bounds NONE (i:int) =
    (-(2 ** 30) <= i /\ i < 2 ** 30) /\
  index_in_bounds (SOME limit) i =
    (-&limit <= i /\ i <= &limit) -/
def index_in_bounds : Option Nat → Int → Prop
  | none, i => -(2 ^ 30 : Int) ≤ i ∧ i < 2 ^ 30
  | some limit, i => -(limit : Int) ≤ i ∧ i ≤ (limit : Int)

/- HOL4: Definition index_witness_length_def:
  index_witness_length s (Vectorv vs) = SOME (256 * LENGTH vs) /\
  index_witness_length s (Litv (StrLit str)) = SOME (32 * strlen str) /\
  index_witness_length s (Loc _ n) =
    (case store_lookup n s of
       SOME (Varray vs) => SOME (256 * LENGTH vs)
     | SOME (W8array ws) => SOME (32 * LENGTH ws)
     | _ => NONE) /\
  index_witness_length s v = NONE -/
def index_witness_length {α : Type} (s : List (store_v α)) : v → Option Nat
  | Vectorv vs => some (256 * LENGTH vs)
  | Litv (StrLit str) => some (32 * strlen str)
  | Loc _ n =>
    match store_lookup n s with
    | some (Varray vs) => some (256 * LENGTH vs)
    | some (W8array ws) => some (32 * LENGTH ws)
    | _ => none
  | _ => none

/- HOL4: Definition unsafe_index_bound_def:
  unsafe_index_bound s [] = SOME NONE /\
  unsafe_index_bound s [witness] =
    OPTION_MAP SOME (index_witness_length s witness) /\
  unsafe_index_bound s _ = NONE -/
def unsafe_index_bound {α : Type} (s : List (store_v α)) : List v → Option (Option Nat)
  | [] => some none
  | [witness] => OPTION_MAP some (index_witness_length s witness)
  | _ => none

/- HOL4: Definition do_unsafe_index_arith_def:
  do_unsafe_index_arith s a vs =
    case vs of
      Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
        (case unsafe_index_bound s witnesses of
           NONE => NONE
         | SOME bound =>
             if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
               case do_arith a IntT [Litv (IntLit i1); Litv (IntLit i2)] of
                 SOME (INR (Litv (IntLit result))) =>
                   if index_in_bounds bound result then
                     SOME (INR (Litv (IntLit result))) else NONE
               | SOME (INL exn) => SOME (INL exn)
               | _ => NONE
             else NONE)
    | _ => NONE -/
def do_unsafe_index_arith {α : Type} (s : List (store_v α)) (a : arith) (vs : List v) : Option (Sum v v) :=
  match vs with
  | Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
    match unsafe_index_bound s witnesses with
    | none => none
    | some bound =>
      if index_in_bounds bound i1 ∧ index_in_bounds bound i2 then
        match do_arith a IntT [Litv (IntLit i1), Litv (IntLit i2)] with
        | some (Sum.inr (Litv (IntLit res))) =>
          if index_in_bounds bound res then some (Sum.inr (Litv (IntLit res))) else none
        | some (Sum.inl exn) => some (Sum.inl exn)
        | _ => none
      else none
  | _ => none

/- HOL4: Definition do_unsafe_index_test_def:
  do_unsafe_index_test s test vs =
    case vs of
      Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
        (case unsafe_index_bound s witnesses of
           NONE => NONE
         | SOME bound =>
             if index_in_bounds bound i1 /\ index_in_bounds bound i2 then
               case do_test test IntT (Litv (IntLit i1)) (Litv (IntLit i2)) of
                 Eq_val result => SOME result
               | Eq_type_error => NONE
             else NONE)
    | _ => NONE -/
def do_unsafe_index_test {α : Type} (s : List (store_v α)) (tst : test) (vs : List v) : Option Prop :=
  match vs with
  | Litv (IntLit i1) :: Litv (IntLit i2) :: witnesses =>
    match unsafe_index_bound s witnesses with
    | none => none
    | some bound =>
      if index_in_bounds bound i1 ∧ index_in_bounds bound i2 then
        match do_test tst IntT (Litv (IntLit i1)) (Litv (IntLit i2)) with
        | Eq_val res => some res
        | Eq_type_error => none
      else none
  | _ => none

/- HOL4: Definition do_conversion_def:
  (do_conversion v (WordT W8) IntT =
     SOME (INR $ Litv $ IntLit $ & (w2n (the_Litv_Word8 v)))) ∧
  (do_conversion v (WordT W64) IntT =
     SOME (INR $ Litv $ IntLit $ & (w2n (the_Litv_Word64 v)))) ∧
  (do_conversion v IntT (WordT W8) =
     SOME (INR $ Litv $ Word8 $ i2w (the_Litv_IntLit v))) ∧
  (do_conversion v IntT (WordT W64) =
     SOME (INR $ Litv $ Word64 $ i2w (the_Litv_IntLit v))) ∧
  (do_conversion v CharT IntT =
     SOME (INR $ Litv $ IntLit $ & (ORD (the_Litv_Char v)))) ∧
  (do_conversion v IntT CharT =
     let i = the_Litv_IntLit v in
       if i < 0 ∨ i > 255 then SOME (INL chr_exn_v)
       else SOME (INR $ Litv $ Char $ CHR (Num (ABS i)))) ∧
  (do_conversion v CharT (WordT W8) =
     SOME (INR $ Litv $ Word8 $ char_to_word8 (the_Litv_Char v))) ∧
  (do_conversion v (WordT W8) CharT =
     SOME (INR $ Litv $ Char $ word8_to_char (the_Litv_Word8 v))) ∧
  (do_conversion v Float64T (WordT W64) =
     SOME (INR $ Litv $ Word64 $ the_Litv_Float64 v)) ∧
  (do_conversion v (WordT W64) Float64T =
     SOME (INR $ Litv $ Float64 $ the_Litv_Word64 v)) ∧
  (do_conversion _ _ _ = NONE)
  (comments of the HOL4 source omitted) -/
def do_conversion : v → prim_type → prim_type → Option (Sum v v)
  | x, WordT W8, IntT => some (Sum.inr (Litv (IntLit (w2n (the_Litv_Word8 x) : Int))))
  | x, WordT W64, IntT => some (Sum.inr (Litv (IntLit (w2n (the_Litv_Word64 x) : Int))))
  | x, IntT, WordT W8 => some (Sum.inr (Litv (Word8 (i2w (the_Litv_IntLit x)))))
  | x, IntT, WordT W64 => some (Sum.inr (Litv (Word64 (i2w (the_Litv_IntLit x)))))
  | x, CharT, IntT => some (Sum.inr (Litv (IntLit (ORD (the_Litv_Char x) : Int))))
  | x, IntT, CharT =>
    let i := the_Litv_IntLit x
    if i < 0 ∨ i > 255 then some (Sum.inl chr_exn_v)
    else some (Sum.inr (Litv (.Char (CHR (Num (ABS i))))))
  | x, CharT, WordT W8 => some (Sum.inr (Litv (Word8 (char_to_word8 (the_Litv_Char x)))))
  | x, WordT W8, CharT => some (Sum.inr (Litv (.Char (word8_to_char (the_Litv_Word8 x)))))
  | x, Float64T, WordT W64 => some (Sum.inr (Litv (Word64 (the_Litv_Float64 x))))
  | x, WordT W64, Float64T => some (Sum.inr (Litv (.Float64 (the_Litv_Word64 x))))
  | _, _, _ => none

/- HOL4: Definition do_app_def:
  do_app (s: v store_v list, t: 'ffi ffi_state) op vs =
    case (op, vs) of
      (ListAppend, [x1; x2]) =>
      (case (v_to_list x1, v_to_list x2) of
          (SOME xs, SOME ys) => SOME ((s,t), Rval (list_to_v (xs ++ ys)))
        | _ => NONE
      )
    | (Equality, [v1; v2]) =>
        (case do_eq v1 v2 of
            Eq_type_error => NONE
          | Eq_val b => SOME ((s,t), Rval (Boolv b))
        )
    | (PolyCompare, [v1; v2]) =>
        (case do_compare v1 v2 of
            Cmp_type_error => NONE
          | Cmp_val n => SOME ((s,t), Rval (Litv (IntLit n)))
        )
    | (Opassign, [Loc b lnum; v]) =>
        (case store_assign lnum (Refv v) s of
            SOME s' => SOME ((s',t), Rval (Conv NONE []))
          | NONE => NONE
        )
    | (Opref, [v]) =>
        let (s',n) = (store_alloc (Refv v) s) in
          SOME ((s',t), Rval (Loc T n))
    | (Opderef, [Loc b n]) =>
        (case store_lookup n s of
            SOME (Refv v) => SOME ((s,t),Rval v)
          | _ => NONE
        )
    | (Aw8alloc, [Litv (IntLit n); Litv (Word8 w)]) =>
        if n <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let (s',lnum) =
            (store_alloc (W8array (REPLICATE (Num (ABS (I n))) w)) s)
          in
            SOME ((s',t), Rval (Loc T lnum))
    | (Aw8sub, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if i <( 0 : int) then
                SOME ((s,t), Rerr (Rraise sub_exn_v))
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH ws then
                    SOME ((s,t), Rerr (Rraise sub_exn_v))
                  else
                    SOME ((s,t), Rval (Litv (Word8 (EL n ws))))
          | _ => NONE
        )
    | (Aw8sub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if i <( 0 : int) then
                NONE
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH ws then
                    NONE
                  else
                    SOME ((s,t), Rval (Litv (Word8 (EL n ws))))
          | _ => NONE
        )
    | (Aw8ScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME ((s,t), Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x = w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME ((s,t), Rerr (Rraise sub_exn_v))
          | _ => NONE
        )
    | (Aw8ScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc _ lnum]) =>
        (case store_lookup lnum s of
            SOME (W8array ws) =>
              if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
                SOME ((s,t), Rval (Litv (IntLit
                  (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (\x. x ≠ w)
                      (DROP (Num start) (TAKE (Num end) ws)))))))))
              else SOME ((s,t), Rerr (Rraise sub_exn_v))
          | _ => NONE
        )
    | (Aw8length, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (W8array ws) =>
              SOME ((s,t),Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
          | _ => NONE
         )
    | (Aw8update, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if i <( 0 : int) then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH ws then
                  SOME ((s,t), Rerr (Rraise sub_exn_v))
                else
                  (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aw8update_unsafe, [Loc _ lnum; Litv(IntLit i); Litv(Word8 w)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if i <( 0 : int) then
              NONE
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH ws then
                  NONE
                else
                  (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aw8subBit, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              SOME ((s,t), Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
            else SOME ((s,t), Rerr (Rraise sub_exn_v))
        | _ => NONE
      )
    | (Aw8updateBit, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if ¬(v = Boolv T ∨ v = Boolv F) then NONE else
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              (case store_assign lnum
                      (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                         (EL (Num i DIV 8) ws))
                                        (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE []))
              )
            else SOME ((s,t), Rerr (Rraise sub_exn_v))
        | _ => NONE
      )
    | (Aw8subBit_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws then
              SOME ((s,t), Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
            else NONE
        | _ => NONE
      )
    | (Aw8updateBit_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            if 0 ≤ i ∧ i < 8 * &LENGTH ws ∧ (v = Boolv T ∨ v = Boolv F) then
              (case store_assign lnum
                      (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T))
                                         (EL (Num i DIV 8) ws))
                                        (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE []))
              )
            else NONE
        | _ => NONE
      )
    | (CopyStrStr, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len)]) =>
        SOME ((s,t),
        (case copy_array (explode str,off) len NONE of
          NONE => Rerr (Rraise sub_exn_v)
        | SOME cs => Rval (Litv(StrLit(implode(cs))))
        ))
    | (CopyStrAw8, [Litv(StrLit str);Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
        (case store_lookup dst s of
          SOME (W8array ws) =>
            (case copy_array (explode str,off) len (SOME(ws_to_chars ws,dstoff)) of
              NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
            | SOME cs =>
              (case store_assign dst (W8array (chars_to_ws cs)) s of
                SOME s' =>  SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
            )
        | _ => NONE
        )
    | (CopyAw8Str, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
      (case store_lookup src s of
        SOME (W8array ws) =>
        SOME ((s,t),
              (case copy_array (ws,off) len NONE of
                 NONE => Rerr (Rraise sub_exn_v)
               | SOME ws => Rval (Litv(StrLit(implode(ws_to_chars ws))))
              ))
       | _ => NONE
      )
    | (CopyAw8Aw8, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
      (case (store_lookup src s, store_lookup dst s) of
        (SOME (W8array ws), SOME (W8array ds)) =>
          (case copy_array (ws,off) len (SOME(ds,dstoff)) of
            NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
          | SOME ws =>
              (case store_assign dst (W8array ws) s of
                SOME s' => SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
          )
      | _ => NONE
      )
    | (CopyVecVec, [Vectorv vs;Litv(IntLit off);Litv(IntLit len)]) =>
        SOME ((s,t),
        (case copy_array (vs,off) len NONE of
          NONE => Rerr (Rraise sub_exn_v)
        | SOME cs => Rval (Vectorv cs)
        ))
    | (CopyVecArr, [Vectorv vs;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
        (case store_lookup dst s of
          SOME (Varray ws) =>
            (case copy_array (vs,off) len (SOME(ws,dstoff)) of
              NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
            | SOME cs =>
              (case store_assign dst (Varray cs) s of
                SOME s' =>  SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
            )
        | _ => NONE
        )
    | (CopyArrVec, [Loc _ src;Litv(IntLit off);Litv(IntLit len)]) =>
      (case store_lookup src s of
        SOME (Varray ws) =>
        SOME ((s,t),
              (case copy_array (ws,off) len NONE of
                 NONE => Rerr (Rraise sub_exn_v)
               | SOME ws => Rval (Vectorv ws)
              ))
       | _ => NONE
      )
    | (CopyArrArr, [Loc _ src;Litv(IntLit off);Litv(IntLit len);
                    Loc _ dst;Litv(IntLit dstoff)]) =>
      (case (store_lookup src s, store_lookup dst s) of
        (SOME (Varray ws), SOME (Varray ds)) =>
          (case copy_array (ws,off) len (SOME(ds,dstoff)) of
            NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
          | SOME ws =>
              (case store_assign dst (Varray ws) s of
                SOME s' => SOME ((s',t), Rval (Conv NONE []))
              | _ => NONE
              )
          )
      | _ => NONE
      )
    | (XorAw8Str_unsafe, [Loc _ dst; Litv (StrLit str_arg)]) =>
        (case store_lookup dst s of
          SOME (W8array bs) =>
            (case xor_bytes (MAP (n2w o ORD) (explode str_arg)) bs of
             | NONE => NONE
             | SOME new_bs =>
                case store_assign dst (W8array new_bs) s of
                | NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE [])))
        | _ => NONE
        )
    | (Implode, [v]) =>
          (case v_to_char_list v of
            SOME ls =>
              SOME ((s,t), Rval (Litv (StrLit (implode ls))))
          | NONE => NONE
          )
    | (Explode, [v]) =>
          (case v of
            Litv (StrLit str) =>
              SOME ((s,t), Rval (list_to_v (MAP (\ c .  Litv (Char c)) (explode str))))
          | _ => NONE
          )
    | (Strsub, [Litv (StrLit str); Litv (IntLit i)]) =>
        if i <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let n = (Num (ABS (I i))) in
            if n >= strlen str then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              SOME ((s,t), Rval (Litv (Char (EL n (explode str)))))
    | (Strsub_unsafe, [Litv (StrLit str); Litv (IntLit i)]) =>
        if (0:int) ≤ i ∧ Num i < strlen str then
          SOME ((s,t), Rval (Litv (Char (EL (Num i) (explode str)))))
        else
          NONE
    | (StrScanEq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME ((s,t), Rval (Litv (IntLit (&scan_eq (Num start) (Num end) c str))))
        else SOME ((s,t), Rerr (Rraise sub_exn_v))
    | (StrScanNeq, [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)]) =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME ((s,t), Rval (Litv (IntLit (&scan_neq (Num start) (Num end) c str))))
        else SOME ((s,t), Rerr (Rraise sub_exn_v))
    | (Strlen, [Litv (StrLit str)]) =>
        SOME ((s,t), Rval (Litv(IntLit(int_of_num(strlen str)))))
    | (Strcat, [v]) =>
        (case v_to_list v of
          SOME vs =>
            (case vs_to_string vs of
              SOME str =>
                SOME ((s,t), Rval (Litv(StrLit str)))
            | _ => NONE
            )
        | _ => NONE
        )
    | (VfromList, [v]) =>
          (case v_to_list v of
              SOME vs =>
                SOME ((s,t), Rval (Vectorv vs))
            | NONE => NONE
          )
    | (Vsub_unsafe, [Vectorv vs; Litv (IntLit i)]) =>
        if (0:int) ≤ i ∧ Num i < LENGTH vs then
          SOME ((s,t), Rval (EL (Num i) vs))
        else
          NONE
    | (Vsub, [Vectorv vs; Litv (IntLit i)]) =>
        if i <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let n = (Num (ABS (I i))) in
            if n >= LENGTH vs then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              SOME ((s,t), Rval (EL n vs))
    | (Vlength, [Vectorv vs]) =>
        SOME ((s,t), Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
    | (Aalloc, [Litv (IntLit n); v]) =>
        if n <( 0 : int) then
          SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let (s',lnum) =
            (store_alloc (Varray (REPLICATE (Num (ABS (I n))) v)) s)
          in
            SOME ((s',t), Rval (Loc T lnum))
    | (AallocEmpty, [Conv NONE []]) =>
        let (s',lnum) = (store_alloc (Varray []) s) in
          SOME ((s',t), Rval (Loc T lnum))
    | (AallocFixed, vs) =>
        let (s',lnum) =
          (store_alloc (Varray vs) s)
        in
          SOME ((s',t), Rval (Loc T lnum))
    | (Asub, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (Varray vs) =>
              if i <( 0 : int) then
                SOME ((s,t), Rerr (Rraise sub_exn_v))
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH vs then
                    SOME ((s,t), Rerr (Rraise sub_exn_v))
                  else
                    SOME ((s,t), Rval (EL n vs))
          | _ => NONE
        )
    | (Asub_unsafe, [Loc _ lnum; Litv (IntLit i)]) =>
        (case store_lookup lnum s of
            SOME (Varray vs) =>
              if i <( 0 : int) then
                NONE
              else
                let n = (Num (ABS (I i))) in
                  if n >= LENGTH vs then
                    NONE
                  else
                    SOME ((s,t), Rval (EL n vs))
          | _ => NONE
        )
    | (Alength, [Loc _ n]) =>
        (case store_lookup n s of
            SOME (Varray ws) =>
              SOME ((s,t),Rval (Litv(IntLit(int_of_num(LENGTH ws)))))
          | _ => NONE
         )
    | (Aupdate, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (Varray vs) =>
            if i <( 0 : int) then
              SOME ((s,t), Rerr (Rraise sub_exn_v))
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH vs then
                  SOME ((s,t), Rerr (Rraise sub_exn_v))
                else
                  (case store_assign lnum (Varray (LUPDATE v n vs)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (Aupdate_unsafe, [Loc _ lnum; Litv (IntLit i); v]) =>
        (case store_lookup lnum s of
          SOME (Varray vs) =>
            if i <( 0 : int) then
              NONE
            else
              let n = (Num (ABS (I i))) in
                if n >= LENGTH vs then
                  NONE
                else
                  (case store_assign lnum (Varray (LUPDATE v n vs)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE []))
                  )
        | _ => NONE
      )
    | (ConfigGC, [Litv (IntLit i); Litv (IntLit j)]) =>
        SOME ((s,t), Rval (Conv NONE []))
    | (FFI n, [Litv(StrLit conf); Loc _ lnum]) =>
        (case store_lookup lnum s of
          SOME (W8array ws) =>
            (case call_FFI t (ExtCall n) (MAP (n2w o ORD) (explode conf)) ws of
              FFI_return t' ws' =>
               (case store_assign lnum (W8array ws') s of
                 SOME s' => SOME ((s', t'), Rval (Conv NONE []))
               | NONE => NONE
               )
            | FFI_final outcome =>
               SOME ((s, t), Rerr (Rabort (Rffi_error outcome)))
            )
        | _ => NONE
        )
    | (Env_id, [Env env (gen, id)]) => SOME ((s, t),
          Rval (Conv NONE [nat_to_v gen; nat_to_v id]))
    | (Env_id, [Conv NONE [gen; id]]) => SOME ((s, t),
          Rval (Conv NONE [gen; id]))
    | (ThunkOp th_op, vs) => thunk_op (s,t) th_op vs
    | (Arith a ty, vs) =>
      (if EVERY (check_type ty) vs then
         (case do_arith a ty vs of
          | SOME (INR res) => SOME ((s, t), Rval res)
          | SOME (INL exn) => SOME ((s, t), Rerr (Rraise exn))
          | NONE           => NONE)
       else NONE)
    | (UnsafeIndexArith a, vs) =>
      (case do_unsafe_index_arith s a vs of
         SOME (INR res) => SOME ((s,t), Rval res)
       | SOME (INL exn) => SOME ((s,t), Rerr (Rraise exn))
       | NONE => NONE)
    | (UnsafeIndexTest test, vs) =>
      (case do_unsafe_index_test s test vs of
         SOME result => SOME ((s,t), Rval (Boolv result))
       | NONE => NONE)
    | (FromTo ty1 ty2, [v]) =>
      (if check_type ty1 v then
         (case do_conversion v ty1 ty2 of
          | SOME (INR res) => SOME ((s, t), Rval res)
          | SOME (INL exn) => SOME ((s, t), Rerr (Rraise exn))
          | NONE           => NONE)
       else NONE)
    | (Test test test_ty, [v1; v2]) =>
      (case do_test test test_ty v1 v2 of
          Eq_type_error => NONE
        | Eq_val b => SOME ((s,t), Rval (Boolv b))
      )
    | _ => NONE
  Lean: `w ' i` is `fcp_index w i`, `(i :+ b) w` is `FCP_UPDATE i b w`, `Loc T` is `Loc True`. -/
def do_app {φ : Type} : List (store_v v) × ffi_state φ → op → List v →
    Option ((List (store_v v) × ffi_state φ) × result v v)
  | (s, t), o, vs =>
    match o, vs with
    | ListAppend, [x1, x2] =>
      match v_to_list x1, v_to_list x2 with
      | some xs, some ys => some ((s, t), Rval (list_to_v (xs ++ ys)))
      | _, _ => none
    | Equality, [v1, v2] =>
      match do_eq v1 v2 with
      | Eq_type_error => none
      | Eq_val b => some ((s, t), Rval (Boolv b))
    | PolyCompare, [v1, v2] =>
      match do_compare v1 v2 with
      | Cmp_type_error => none
      | Cmp_val n => some ((s, t), Rval (Litv (IntLit n)))
    | Opassign, [Loc _ lnum, x] =>
      match store_assign lnum (Refv x) s with
      | some s' => some ((s', t), Rval (Conv none []))
      | none => none
    | Opref, [x] =>
      let (s', n) := store_alloc (Refv x) s
      some ((s', t), Rval (Loc True n))
    | Opderef, [Loc _ n] =>
      match store_lookup n s with
      | some (Refv x) => some ((s, t), Rval x)
      | _ => none
    | Aw8alloc, [Litv (IntLit n), Litv (Word8 w)] =>
      if n < (0 : Int) then some ((s, t), Rerr (Rraise sub_exn_v))
      else
        let (s', lnum) := store_alloc (W8array (REPLICATE (Num (ABS (I n))) w)) s
        some ((s', t), Rval (Loc True lnum))
    | Aw8sub, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if i < (0 : Int) then some ((s, t), Rerr (Rraise sub_exn_v))
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH ws then some ((s, t), Rerr (Rraise sub_exn_v))
          else some ((s, t), Rval (Litv (Word8 (EL n ws))))
      | _ => none
    | Aw8sub_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if i < (0 : Int) then none
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH ws then none
          else some ((s, t), Rval (Litv (Word8 (EL n ws))))
      | _ => none
    | Aw8ScanEq, [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w), Loc _ lnum] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (LENGTH ws : Int) then
          some ((s, t), Rval (Litv (IntLit
            ((if Num «end» ≤ Num start then Num «end» else Num start +
              LENGTH (SPLITP (fun x => x = w) (DROP (Num start) (TAKE (Num «end») ws))).1 : Nat) : Int))))
        else some ((s, t), Rerr (Rraise sub_exn_v))
      | _ => none
    | Aw8ScanNeq, [Litv (IntLit start), Litv (IntLit «end»), Litv (Word8 w), Loc _ lnum] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if 0 ≤ start ∧ start ≤ (LENGTH ws : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (LENGTH ws : Int) then
          some ((s, t), Rval (Litv (IntLit
            ((if Num «end» ≤ Num start then Num «end» else Num start +
              LENGTH (SPLITP (fun x => x ≠ w) (DROP (Num start) (TAKE (Num «end») ws))).1 : Nat) : Int))))
        else some ((s, t), Rerr (Rraise sub_exn_v))
      | _ => none
    | Aw8length, [Loc _ n] =>
      match store_lookup n s with
      | some (W8array ws) => some ((s, t), Rval (Litv (IntLit (int_of_num (LENGTH ws)))))
      | _ => none
    | Aw8update, [Loc _ lnum, Litv (IntLit i), Litv (Word8 w)] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if i < (0 : Int) then some ((s, t), Rerr (Rraise sub_exn_v))
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH ws then some ((s, t), Rerr (Rraise sub_exn_v))
          else
            match store_assign lnum (W8array (LUPDATE w n ws)) s with
            | none => none
            | some s' => some ((s', t), Rval (Conv none []))
      | _ => none
    | Aw8update_unsafe, [Loc _ lnum, Litv (IntLit i), Litv (Word8 w)] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if i < (0 : Int) then none
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH ws then none
          else
            match store_assign lnum (W8array (LUPDATE w n ws)) s with
            | none => none
            | some s' => some ((s', t), Rval (Conv none []))
      | _ => none
    | Aw8subBit, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
          some ((s, t), Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8))))
        else some ((s, t), Rerr (Rraise sub_exn_v))
      | _ => none
    | Aw8updateBit, [Loc _ lnum, Litv (IntLit i), x] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if ¬ (x = Boolv True ∨ x = Boolv False) then none
        else if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
          match store_assign lnum
              (W8array (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) ws))
                (Num i / 8) ws)) s with
          | none => none
          | some s' => some ((s', t), Rval (Conv none []))
        else some ((s, t), Rerr (Rraise sub_exn_v))
      | _ => none
    | Aw8subBit_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
          some ((s, t), Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8))))
        else none
      | _ => none
    | Aw8updateBit_unsafe, [Loc _ lnum, Litv (IntLit i), x] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) ∧ (x = Boolv True ∨ x = Boolv False) then
          match store_assign lnum
              (W8array (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) ws))
                (Num i / 8) ws)) s with
          | none => none
          | some s' => some ((s', t), Rval (Conv none []))
        else none
      | _ => none
    | CopyStrStr, [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len)] =>
      some ((s, t),
        match copy_array (explode str, off) len none with
        | none => Rerr (Rraise sub_exn_v)
        | some cs => Rval (Litv (StrLit (implode cs))))
    | CopyStrAw8, [Litv (StrLit str), Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
      match store_lookup dst s with
      | some (W8array ws) =>
        match copy_array (explode str, off) len (some (ws_to_chars ws, dstoff)) with
        | none => some ((s, t), Rerr (Rraise sub_exn_v))
        | some cs =>
          match store_assign dst (W8array (chars_to_ws cs)) s with
          | some s' => some ((s', t), Rval (Conv none []))
          | _ => none
      | _ => none
    | CopyAw8Str, [Loc _ src, Litv (IntLit off), Litv (IntLit len)] =>
      match store_lookup src s with
      | some (W8array ws) =>
        some ((s, t),
          match copy_array (ws, off) len none with
          | none => Rerr (Rraise sub_exn_v)
          | some ws => Rval (Litv (StrLit (implode (ws_to_chars ws)))))
      | _ => none
    | CopyAw8Aw8, [Loc _ src, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
      match store_lookup src s, store_lookup dst s with
      | some (W8array ws), some (W8array ds) =>
        match copy_array (ws, off) len (some (ds, dstoff)) with
        | none => some ((s, t), Rerr (Rraise sub_exn_v))
        | some ws =>
          match store_assign dst (W8array ws) s with
          | some s' => some ((s', t), Rval (Conv none []))
          | _ => none
      | _, _ => none
    | CopyVecVec, [Vectorv vs, Litv (IntLit off), Litv (IntLit len)] =>
      some ((s, t),
        match copy_array (vs, off) len none with
        | none => Rerr (Rraise sub_exn_v)
        | some cs => Rval (Vectorv cs))
    | CopyVecArr, [Vectorv vs, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
      match store_lookup dst s with
      | some (Varray ws) =>
        match copy_array (vs, off) len (some (ws, dstoff)) with
        | none => some ((s, t), Rerr (Rraise sub_exn_v))
        | some cs =>
          match store_assign dst (Varray cs) s with
          | some s' => some ((s', t), Rval (Conv none []))
          | _ => none
      | _ => none
    | CopyArrVec, [Loc _ src, Litv (IntLit off), Litv (IntLit len)] =>
      match store_lookup src s with
      | some (Varray ws) =>
        some ((s, t),
          match copy_array (ws, off) len none with
          | none => Rerr (Rraise sub_exn_v)
          | some ws => Rval (Vectorv ws))
      | _ => none
    | CopyArrArr, [Loc _ src, Litv (IntLit off), Litv (IntLit len), Loc _ dst, Litv (IntLit dstoff)] =>
      match store_lookup src s, store_lookup dst s with
      | some (Varray ws), some (Varray ds) =>
        match copy_array (ws, off) len (some (ds, dstoff)) with
        | none => some ((s, t), Rerr (Rraise sub_exn_v))
        | some ws =>
          match store_assign dst (Varray ws) s with
          | some s' => some ((s', t), Rval (Conv none []))
          | _ => none
      | _, _ => none
    | XorAw8Str_unsafe, [Loc _ dst, Litv (StrLit str_arg)] =>
      match store_lookup dst s with
      | some (W8array bs) =>
        match xor_bytes (MAP (n2w ∘ ORD) (explode str_arg)) bs with
        | none => none
        | some new_bs =>
          match store_assign dst (W8array new_bs) s with
          | none => none
          | some s' => some ((s', t), Rval (Conv none []))
      | _ => none
    | Implode, [x] =>
      match v_to_char_list x with
      | some ls => some ((s, t), Rval (Litv (StrLit (implode ls))))
      | none => none
    | Explode, [x] =>
      match x with
      | Litv (StrLit str) => some ((s, t), Rval (list_to_v (MAP (fun c => Litv (.Char c)) (explode str))))
      | _ => none
    | Strsub, [Litv (StrLit str), Litv (IntLit i)] =>
      if i < (0 : Int) then some ((s, t), Rerr (Rraise sub_exn_v))
      else
        let n := Num (ABS (I i))
        if n ≥ strlen str then some ((s, t), Rerr (Rraise sub_exn_v))
        else some ((s, t), Rval (Litv (.Char (EL n (explode str)))))
    | Strsub_unsafe, [Litv (StrLit str), Litv (IntLit i)] =>
      if (0 : Int) ≤ i ∧ Num i < strlen str then
        some ((s, t), Rval (Litv (.Char (EL (Num i) (explode str)))))
      else none
    | StrScanEq, [Litv (IntLit start), Litv (IntLit «end»), Litv (.Char c), Litv (StrLit str)] =>
      if 0 ≤ start ∧ start ≤ (strlen str : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (strlen str : Int) then
        some ((s, t), Rval (Litv (IntLit (scan_eq (Num start) (Num «end») c str : Int))))
      else some ((s, t), Rerr (Rraise sub_exn_v))
    | StrScanNeq, [Litv (IntLit start), Litv (IntLit «end»), Litv (.Char c), Litv (StrLit str)] =>
      if 0 ≤ start ∧ start ≤ (strlen str : Int) ∧ 0 ≤ «end» ∧ «end» ≤ (strlen str : Int) then
        some ((s, t), Rval (Litv (IntLit (scan_neq (Num start) (Num «end») c str : Int))))
      else some ((s, t), Rerr (Rraise sub_exn_v))
    | Strlen, [Litv (StrLit str)] => some ((s, t), Rval (Litv (IntLit (int_of_num (strlen str)))))
    | Strcat, [x] =>
      match v_to_list x with
      | some vs =>
        match vs_to_string vs with
        | some str => some ((s, t), Rval (Litv (StrLit str)))
        | _ => none
      | _ => none
    | VfromList, [x] =>
      match v_to_list x with
      | some vs => some ((s, t), Rval (Vectorv vs))
      | none => none
    | Vsub_unsafe, [Vectorv vs, Litv (IntLit i)] =>
      if (0 : Int) ≤ i ∧ Num i < LENGTH vs then some ((s, t), Rval (EL (Num i) vs))
      else none
    | Vsub, [Vectorv vs, Litv (IntLit i)] =>
      if i < (0 : Int) then some ((s, t), Rerr (Rraise sub_exn_v))
      else
        let n := Num (ABS (I i))
        if n ≥ LENGTH vs then some ((s, t), Rerr (Rraise sub_exn_v))
        else some ((s, t), Rval (EL n vs))
    | Vlength, [Vectorv vs] => some ((s, t), Rval (Litv (IntLit (int_of_num (LENGTH vs)))))
    | Aalloc, [Litv (IntLit n), x] =>
      if n < (0 : Int) then some ((s, t), Rerr (Rraise sub_exn_v))
      else
        let (s', lnum) := store_alloc (Varray (REPLICATE (Num (ABS (I n))) x)) s
        some ((s', t), Rval (Loc True lnum))
    | AallocEmpty, [Conv none []] =>
      let (s', lnum) := store_alloc (Varray []) s
      some ((s', t), Rval (Loc True lnum))
    | AallocFixed, vs =>
      let (s', lnum) := store_alloc (Varray vs) s
      some ((s', t), Rval (Loc True lnum))
    | Asub, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s with
      | some (Varray vs) =>
        if i < (0 : Int) then some ((s, t), Rerr (Rraise sub_exn_v))
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH vs then some ((s, t), Rerr (Rraise sub_exn_v))
          else some ((s, t), Rval (EL n vs))
      | _ => none
    | Asub_unsafe, [Loc _ lnum, Litv (IntLit i)] =>
      match store_lookup lnum s with
      | some (Varray vs) =>
        if i < (0 : Int) then none
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH vs then none
          else some ((s, t), Rval (EL n vs))
      | _ => none
    | Alength, [Loc _ n] =>
      match store_lookup n s with
      | some (Varray ws) => some ((s, t), Rval (Litv (IntLit (int_of_num (LENGTH ws)))))
      | _ => none
    | Aupdate, [Loc _ lnum, Litv (IntLit i), x] =>
      match store_lookup lnum s with
      | some (Varray vs) =>
        if i < (0 : Int) then some ((s, t), Rerr (Rraise sub_exn_v))
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH vs then some ((s, t), Rerr (Rraise sub_exn_v))
          else
            match store_assign lnum (Varray (LUPDATE x n vs)) s with
            | none => none
            | some s' => some ((s', t), Rval (Conv none []))
      | _ => none
    | Aupdate_unsafe, [Loc _ lnum, Litv (IntLit i), x] =>
      match store_lookup lnum s with
      | some (Varray vs) =>
        if i < (0 : Int) then none
        else
          let n := Num (ABS (I i))
          if n ≥ LENGTH vs then none
          else
            match store_assign lnum (Varray (LUPDATE x n vs)) s with
            | none => none
            | some s' => some ((s', t), Rval (Conv none []))
      | _ => none
    | ConfigGC, [Litv (IntLit _), Litv (IntLit _)] => some ((s, t), Rval (Conv none []))
    | FFI n, [Litv (StrLit conf), Loc _ lnum] =>
      match store_lookup lnum s with
      | some (W8array ws) =>
        match call_FFI t (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) ws with
        | FFI_return t' ws' =>
          match store_assign lnum (W8array ws') s with
          | some s' => some ((s', t'), Rval (Conv none []))
          | none => none
        | FFI_final outcome => some ((s, t), Rerr (Rabort (Rffi_error outcome)))
      | _ => none
    | Env_id, [Env _ (gen, i)] => some ((s, t), Rval (Conv none [nat_to_v gen, nat_to_v i]))
    | Env_id, [Conv none [gen, i]] => some ((s, t), Rval (Conv none [gen, i]))
    | ThunkOp th_op, vs => semanticPrimitives.thunk_op (s, t) th_op vs
    | Arith a ty, vs =>
      if EVERY (check_type ty) vs then
        match do_arith a ty vs with
        | some (Sum.inr res) => some ((s, t), Rval res)
        | some (Sum.inl exn) => some ((s, t), Rerr (Rraise exn))
        | none => none
      else none
    | UnsafeIndexArith a, vs =>
      match do_unsafe_index_arith s a vs with
      | some (Sum.inr res) => some ((s, t), Rval res)
      | some (Sum.inl exn) => some ((s, t), Rerr (Rraise exn))
      | none => none
    | UnsafeIndexTest tst, vs =>
      match do_unsafe_index_test s tst vs with
      | some res => some ((s, t), Rval (Boolv res))
      | none => none
    | FromTo ty1 ty2, [x] =>
      if check_type ty1 x then
        match do_conversion x ty1 ty2 with
        | some (Sum.inr res) => some ((s, t), Rval res)
        | some (Sum.inl exn) => some ((s, t), Rerr (Rraise exn))
        | none => none
      else none
    | Test tst test_ty, [v1, v2] =>
      match do_test tst test_ty v1 v2 with
      | Eq_type_error => none
      | Eq_val b => some ((s, t), Rval (Boolv b))
    | _, _ => none

/- HOL4: Definition do_log_def:
  do_log l v e =
    if l = Andalso ∧ v = Boolv T ∨ l = Orelse ∧ v = Boolv F then SOME (Exp e)
    else if l = Andalso ∧ v = Boolv F ∨ l = Orelse ∧ v = Boolv T then SOME (Val v)
    else NONE -/
def do_log (l : lop) (x : v) (e : exp) : Option exp_or_val :=
  if l = Andalso ∧ x = Boolv True ∨ l = Orelse ∧ x = Boolv False then some (Exp e)
  else if l = Andalso ∧ x = Boolv False ∨ l = Orelse ∧ x = Boolv True then some (Val x)
  else none

/- HOL4: Definition do_if_def:
  do_if v e1 e2 =
    if v = Boolv T then SOME e1 else if v = Boolv F then SOME e2 else NONE -/
def do_if {α : Type} (x : v) (e1 e2 : α) : Option α :=
  if x = Boolv True then some e1 else if x = Boolv False then some e2 else none

/- HOL4: Definition build_constrs_def:
  build_constrs stamp condefs =
    MAPi (λpos (conN,ts). (conN,LENGTH ts,TypeStamp conN stamp pos)) condefs -/
def build_constrs {α : Type} (st : Nat) (condefs : List (conN × List α)) : List (conN × Nat × stamp) :=
  MAPi (fun pos (cn, ts) => (cn, LENGTH ts, TypeStamp cn st pos)) condefs

/- HOL4: Definition build_tdefs_def:
  build_tdefs next_stamp ([]:(tvarN list # mlstring # (mlstring # ast_t list) list) list) =
    ((alist_to_ns []):((mlstring),(mlstring),(num#stamp))namespace) ∧
  build_tdefs next_stamp ((tvs,tn,condefs)::tds) =
    nsAppend (build_tdefs (next_stamp + 1) tds)
      (alist_to_ns (REVERSE (build_constrs next_stamp condefs))) -/
def build_tdefs : Nat → List (List tvarN × mlstring × List (mlstring × List ast_t)) →
    «namespace» mlstring mlstring (Nat × stamp)
  | _, [] => alist_to_ns []
  | next_stamp, (_tvs, _tn, condefs) :: tds =>
    nsAppend (build_tdefs (next_stamp + 1) tds) (alist_to_ns (REVERSE (build_constrs next_stamp condefs)))

/- HOL4: Definition check_dup_ctors_def:
  check_dup_ctors ((tvs,tn,condefs):(tvarN)list#mlstring#(mlstring#(ast_t)list)list) ⇔
    ALL_DISTINCT
      (let x2 = [] in
         FOLDR (λ(n,ts) x2. if T then n::x2 else x2) x2 condefs) -/
def check_dup_ctors : List tvarN × mlstring × List (mlstring × List ast_t) → Prop
  | (_tvs, _tn, condefs) =>
    ALL_DISTINCT
      (let x2 : List mlstring := []
       FOLDR (fun (n, _ts) x2 => if True then n :: x2 else x2) x2 condefs)

/- HOL4: Definition combine_dec_result_def:
  combine_dec_result env (r:((v sem_env),'a)result) =
    case r of
    | Rval env' => Rval <|v := nsAppend env'.v env.v; c := nsAppend env'.c env.c|>
    | Rerr e => Rerr e -/
def combine_dec_result {α : Type} (env : sem_env v) (r : result (sem_env v) α) : result (sem_env v) α :=
  match r with
  | Rval env' => Rval { v := nsAppend env'.v env.v, c := nsAppend env'.c env.c }
  | Rerr e => Rerr e

/- HOL4: Definition extend_dec_env_def:
  extend_dec_env new_env (env: v sem_env) =
    <|c := nsAppend new_env.c env.c; v := nsAppend new_env.v env.v|> -/
def extend_dec_env (new_env env : sem_env v) : sem_env v :=
  { c := nsAppend new_env.c env.c, v := nsAppend new_env.v env.v }

/- HOL4: Definition open_dec_env_def:
  open_dec_env path (env:v sem_env) =
    case nsOpen path env.v of
    | NONE => NONE
    | SOME env_v =>
      case nsOpen path env.c of
      | NONE => NONE
      | SOME env_c => SOME <|v := env_v; c := env_c|> -/
def open_dec_env (path : List mlstring) (env : sem_env v) : Option (sem_env v) :=
  match nsOpen path env.v with
  | none => none
  | some env_v =>
    match nsOpen path env.c with
    | none => none
    | some env_c => some { v := env_v, c := env_c }

/- HOL4: val _ = set_fixity "+++" (Infixl 480);
  Overload "+++" = “extend_dec_env”;
  Lean: scoped infix `+++` (left associative) in namespace semanticPrimitives. -/
scoped infixl:65 " +++ " => extend_dec_env

end semanticPrimitives

end
