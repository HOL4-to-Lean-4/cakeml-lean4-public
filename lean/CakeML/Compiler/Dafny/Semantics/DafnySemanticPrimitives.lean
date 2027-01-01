import CakeML.Prelude.M23Library
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Dafny.DafnyAst

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_semanticPrimitives
open HOL
open dafny_ast (bin_op exp member_decl program statement type un_op)
open integer (ediv emod)
open mlstring (implode mlstring)

structure sem_env where
  prog : program
  deriving Inhabited

/- HOL4: ∀program. mk_env program = <|prog := program|> -/
def mk_env (program : dafny_ast.program) : sem_env := { prog := program : sem_env }

/- HOL4: (∀name. get_member_aux name [] = NONE) ∧
  ∀name member members.
    get_member_aux name (member::members) =
    case member of
      Method name'' v1 v2 v3 v4 v5 v6 v7 v8 => if name'' = name then SOME member else get_member_aux name members
    | Function name' v10 v11 v12 v13 v14 v15 => if name' = name then SOME member else get_member_aux name members -/
def get_member_aux : mlstring → List member_decl → Option member_decl
  | name, [] => none
  | name, member :: members =>
    match member with
    | .Method name'' _ _ _ _ _ _ _ _ => if name'' = name then some member else get_member_aux name members
    | .Function name' _ _ _ _ _ _ => if name' = name then some member else get_member_aux name members

/- HOL4: ∀name members. get_member name (Program members) = get_member_aux name members -/
def get_member : mlstring → program → Option member_decl
  | name, program.Program members => get_member_aux name members

inductive value where
  | IntV (_ : Int)
  | BoolV (_ : Prop)
  | StrV (_ : mlstring)
  | ArrV (_ : Nat) (_ : Nat) (_ : type)
  deriving Inhabited

inductive heap_value where
  | HArr (_ : List value) (_ : type)
  deriving Inhabited

structure state where
  clock : Nat
  locals : List (mlstring × Option value)
  heap : List heap_value
  locals_old : List (mlstring × Option value)
  heap_old : List heap_value
  locals_prev : List (mlstring × Option value)
  heap_prev : List heap_value
  deriving Inhabited

/- HOL4: ∀ck.
    init_state ck =
    <|clock := ck; locals := []; heap := []; locals_old := []; heap_old := []; locals_prev := []; heap_prev := []|> -/
def init_state (ck : Nat) : state :=
  { clock := ck, locals := [], heap := [], locals_old := [], heap_old := [], locals_prev := [], heap_prev := [] :
    state }

/- HOL4: ∀xs ys. safe_zip xs ys = if LENGTH xs ≠ LENGTH ys then NONE else SOME (ZIP (xs,ys)) -/
def safe_zip {α β : Type} (xs : List α) (ys : List β) : Option (List (α × β)) :=
  if ¬LENGTH xs = LENGTH ys then none else some (ZIP (xs, ys))

/- HOL4: ∀st in_ns in_vs outs.
    set_up_call st in_ns in_vs outs =
    if ¬ALL_DISTINCT (in_ns ++ outs) then NONE
    else
      case safe_zip in_ns (MAP SOME in_vs) of
        NONE => NONE
      | SOME params =>
        (let
           new_locals = params ++ ZIP (outs,REPLICATE (LENGTH outs) NONE)
         in
           SOME
             (st with
              <|locals := REVERSE new_locals; locals_old := REVERSE new_locals; locals_prev := REVERSE new_locals;
                heap_old := st.heap; heap_prev := st.heap|>)) -/
def set_up_call (st : state) (in_ns : List mlstring) (in_vs : List value) (outs : List mlstring) : Option state :=
  if ¬ALL_DISTINCT (APPEND in_ns outs) then none
  else
    match safe_zip in_ns (MAP some in_vs) with
    | none => none
    | some params =>
      let new_locals := APPEND params (ZIP (outs, REPLICATE (LENGTH outs) none));
      some
        { st with
          locals := REVERSE new_locals, locals_old := REVERSE new_locals, heap_old := state.heap st,
          locals_prev := REVERSE new_locals, heap_prev := state.heap st }

/- HOL4: ∀cur prev.
    restore_caller cur prev =
    cur with
    <|locals := prev.locals; locals_old := prev.locals_old; locals_prev := prev.locals_prev; heap_old := prev.heap_old;
      heap_prev := prev.heap_prev|> -/
def restore_caller (cur : state) (prev : state) : state :=
  { cur with
    locals := state.locals prev, locals_old := state.locals_old prev, heap_old := state.heap_old prev,
    locals_prev := state.locals_prev prev, heap_prev := state.heap_prev prev }

/- HOL4: ∀st. use_old st = st with <|locals := st.locals_old; heap := st.heap_old|> -/
def use_old (st : state) : state := { st with locals := state.locals_old st, heap := state.heap_old st }

/- HOL4: ∀cur prev. unuse_old cur prev = cur with <|locals := prev.locals; heap := prev.heap|> -/
def unuse_old (cur : state) (prev : state) : state :=
  { cur with locals := state.locals prev, heap := state.heap prev }

/- HOL4: ∀st. use_old_heap st = st with heap := st.heap_old -/
def use_old_heap (st : state) : state := { st with heap := state.heap_old st }

/- HOL4: ∀cur prev. unuse_old_heap cur prev = cur with heap := prev.heap -/
def unuse_old_heap (cur : state) (prev : state) : state := { cur with heap := state.heap prev }

/- HOL4: ∀st. use_prev st = st with <|locals := st.locals_prev; heap := st.heap_prev|> -/
def use_prev (st : state) : state := { st with locals := state.locals_prev st, heap := state.heap_prev st }

/- HOL4: ∀cur prev. unuse_prev cur prev = cur with <|locals := prev.locals; heap := prev.heap|> -/
def unuse_prev (cur : state) (prev : state) : state :=
  { cur with locals := state.locals prev, heap := state.heap prev }

/- HOL4: ∀st. use_prev_heap st = st with heap := st.heap_prev -/
def use_prev_heap (st : state) : state := { st with heap := state.heap_prev st }

/- HOL4: ∀cur prev. unuse_prev_heap cur prev = cur with heap := prev.heap -/
def unuse_prev_heap (cur : state) (prev : state) : state := { cur with heap := state.heap prev }

/- HOL4: ∀st. set_prev st = st with <|locals_prev := st.locals; heap_prev := st.heap|> -/
def set_prev (st : state) : state := { st with locals_prev := state.locals st, heap_prev := state.heap st }

/- HOL4: ∀cur prev. unset_prev cur prev = cur with <|locals_prev := prev.locals_prev; heap_prev := prev.heap_prev|> -/
def unset_prev (cur : state) (prev : state) : state :=
  { cur with locals_prev := state.locals_prev prev, heap_prev := state.heap_prev prev }

/- HOL4: ∀locals var. read_local locals var = case ALOOKUP locals var of NONE => NONE | SOME ov => ov -/
def read_local {α β : Type} (locals : List (β × Option α)) (var : β) : Option α :=
  match ALOOKUP locals var with
  | none => none
  | some ov => ov

inductive sc_res where
  | Done (_ : value)
  | Continue
  | Abort
  deriving Inhabited

/- HOL4: do_sc And v = (if v = BoolV F then Done v else if v = BoolV T then Continue else Abort) ∧
  do_sc Or v = (if v = BoolV T then Done v else if v = BoolV F then Continue else Abort) ∧
  do_sc Imp v = (if v = BoolV F then Done (BoolV T) else if v = BoolV T then Continue else Abort) ∧
  do_sc Lt v1 = Continue ∧ do_sc Le v1 = Continue ∧ do_sc Ge v1 = Continue ∧ do_sc Eq v1 = Continue ∧
  do_sc Neq v1 = Continue ∧ do_sc Sub v1 = Continue ∧ do_sc Add v1 = Continue ∧ do_sc Mul v1 = Continue ∧
  do_sc Div v1 = Continue ∧ do_sc Mod v1 = Continue -/
def do_sc : bin_op → value → sc_res
  | bin_op.And, v =>
    if v = value.BoolV False then sc_res.Done v else if v = value.BoolV True then sc_res.Continue else sc_res.Abort
  | bin_op.Or, v =>
    if v = value.BoolV True then sc_res.Done v else if v = value.BoolV False then sc_res.Continue else sc_res.Abort
  | bin_op.Imp, v =>
    if v = value.BoolV False then sc_res.Done (value.BoolV True)
    else if v = value.BoolV True then sc_res.Continue else sc_res.Abort
  | bin_op.Lt, v1 => sc_res.Continue
  | bin_op.Le, v1 => sc_res.Continue
  | bin_op.Ge, v1 => sc_res.Continue
  | bin_op.Eq, v1 => sc_res.Continue
  | bin_op.Neq, v1 => sc_res.Continue
  | bin_op.Sub, v1 => sc_res.Continue
  | bin_op.Add, v1 => sc_res.Continue
  | bin_op.Mul, v1 => sc_res.Continue
  | bin_op.Div, v1 => sc_res.Continue
  | bin_op.Mod, v1 => sc_res.Continue

/- HOL4: ∀v. do_uop Not v =
      case v of IntV v6 => NONE | BoolV b => SOME (BoolV (¬b)) | StrV v8 => NONE | ArrV v9 v10 v11 => NONE -/
def do_uop : un_op → value → Option value
  | un_op.Not, v =>
    match v with
    | .BoolV b => some (value.BoolV ¬b)
    | _ => none

/- HOL4: (value_same_type (IntV v0) (IntV v1) ⇔ T) ∧ (value_same_type (BoolV v2) (BoolV v3) ⇔ T) ∧
  (value_same_type (StrV v4) (StrV v5) ⇔ T) ∧ (value_same_type (ArrV v6 v7 ty) (ArrV v8 v9 ty') ⇔ ty' = ty) ∧
  (value_same_type (IntV v13) (BoolV v26) ⇔ F) ∧ (value_same_type (IntV v13) (StrV v27) ⇔ F) ∧
  (value_same_type (IntV v13) (ArrV v28 v29 v30) ⇔ F) ∧ (value_same_type (BoolV v14) (IntV v37) ⇔ F) ∧
  (value_same_type (BoolV v14) (StrV v39) ⇔ F) ∧ (value_same_type (BoolV v14) (ArrV v40 v41 v42) ⇔ F) ∧
  (value_same_type (StrV v15) (IntV v49) ⇔ F) ∧ (value_same_type (StrV v15) (BoolV v50) ⇔ F) ∧
  (value_same_type (StrV v15) (ArrV v52 v53 v54) ⇔ F) ∧ (value_same_type (ArrV v16 v17 v18) (IntV v61) ⇔ F) ∧
  (value_same_type (ArrV v16 v17 v18) (BoolV v62) ⇔ F) ∧ (value_same_type (ArrV v16 v17 v18) (StrV v63) ⇔ F) -/
def value_same_type : value → value → Prop
  | value.IntV v0, value.IntV v1 => True
  | value.BoolV v2, value.BoolV v3 => True
  | value.StrV v4, value.StrV v5 => True
  | value.ArrV v6 v7 ty, value.ArrV v8 v9 ty' => ty' = ty
  | value.IntV v13, value.BoolV v26 => False
  | value.IntV v13, value.StrV v27 => False
  | value.IntV v13, value.ArrV v28 v29 v30 => False
  | value.BoolV v14, value.IntV v37 => False
  | value.BoolV v14, value.StrV v39 => False
  | value.BoolV v14, value.ArrV v40 v41 v42 => False
  | value.StrV v15, value.IntV v49 => False
  | value.StrV v15, value.BoolV v50 => False
  | value.StrV v15, value.ArrV v52 v53 v54 => False
  | value.ArrV v16 v17 v18, value.IntV v61 => False
  | value.ArrV v16 v17 v18, value.BoolV v62 => False
  | value.ArrV v16 v17 v18, value.StrV v63 => False

/- HOL4: (value_has_type IntT (IntV v0) ⇔ T) ∧ (value_has_type BoolT (BoolV v1) ⇔ T) ∧ (value_has_type StrT (StrV v2) ⇔ T) ∧
  (value_has_type (ArrT ty) (ArrV v3 v4 ty') ⇔ ty' = ty) ∧ (value_has_type BoolT (IntV v8) ⇔ F) ∧
  (value_has_type StrT (IntV v8) ⇔ F) ∧ (value_has_type (ArrT v20) (IntV v8) ⇔ F) ∧
  (value_has_type IntT (BoolV v9) ⇔ F) ∧ (value_has_type StrT (BoolV v9) ⇔ F) ∧
  (value_has_type (ArrT v22) (BoolV v9) ⇔ F) ∧ (value_has_type BoolT (StrV v10) ⇔ F) ∧
  (value_has_type IntT (StrV v10) ⇔ F) ∧ (value_has_type (ArrT v24) (StrV v10) ⇔ F) ∧
  (value_has_type BoolT (ArrV v11 v12 v13) ⇔ F) ∧ (value_has_type IntT (ArrV v11 v12 v13) ⇔ F) ∧
  (value_has_type StrT (ArrV v11 v12 v13) ⇔ F) -/
def value_has_type : type → value → Prop
  | type.IntT, value.IntV v0 => True
  | type.BoolT, value.BoolV v1 => True
  | type.StrT, value.StrV v2 => True
  | type.ArrT ty, value.ArrV v3 v4 ty' => ty' = ty
  | type.BoolT, value.IntV v8 => False
  | type.StrT, value.IntV v8 => False
  | type.ArrT v20, value.IntV v8 => False
  | type.IntT, value.BoolV v9 => False
  | type.StrT, value.BoolV v9 => False
  | type.ArrT v22, value.BoolV v9 => False
  | type.BoolT, value.StrV v10 => False
  | type.IntT, value.StrV v10 => False
  | type.ArrT v24, value.StrV v10 => False
  | type.BoolT, value.ArrV v11 v12 v13 => False
  | type.IntT, value.ArrV v11 v12 v13 => False
  | type.StrT, value.ArrV v11 v12 v13 => False

/- HOL4: (∀v₀ v₁. do_bop Eq v₀ v₁ = if value_same_type v₀ v₁ then SOME (BoolV (v₀ = v₁)) else NONE) ∧
  (∀v₀ v₁. do_bop Neq v₀ v₁ = if value_same_type v₀ v₁ then SOME (BoolV (v₀ ≠ v₁)) else NONE) ∧
  (∀v₀ v₁.
     do_bop And v₀ v₁ =
     case (v₀,v₁) of
       (IntV v10,v3) => NONE
     | (BoolV b₀,IntV v22) => NONE
     | (BoolV b₀,BoolV b₁) => SOME (BoolV (b₀ ∧ b₁))
     | (BoolV b₀,StrV v24) => NONE
     | (BoolV b₀,ArrV v25 v26 v27) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Imp v₀ v₁ =
     case (v₀,v₁) of
       (IntV v10,v3) => NONE
     | (BoolV b₀,IntV v22) => NONE
     | (BoolV b₀,BoolV b₁) => SOME (BoolV (b₀ ⇒ b₁))
     | (BoolV b₀,StrV v24) => NONE
     | (BoolV b₀,ArrV v25 v26 v27) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Or v₀ v₁ =
     case (v₀,v₁) of
       (IntV v10,v3) => NONE
     | (BoolV b₀,IntV v22) => NONE
     | (BoolV b₀,BoolV b₁) => SOME (BoolV (b₀ ∨ b₁))
     | (BoolV b₀,StrV v24) => NONE
     | (BoolV b₀,ArrV v25 v26 v27) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Lt v₀ v₁ =
     case (v₀,v₁) of
       (IntV i₀,IntV i₁) => SOME (BoolV (i₀ < i₁))
     | (IntV i₀,BoolV v23) => NONE
     | (IntV i₀,StrV v24) => NONE
     | (IntV i₀,ArrV v25 v26 v27) => NONE
     | (BoolV v11,v3) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Le v₀ v₁ =
     case (v₀,v₁) of
       (IntV i₀,IntV i₁) => SOME (BoolV (i₀ ≤ i₁))
     | (IntV i₀,BoolV v23) => NONE
     | (IntV i₀,StrV v24) => NONE
     | (IntV i₀,ArrV v25 v26 v27) => NONE
     | (BoolV v11,v3) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Ge v₀ v₁ =
     case (v₀,v₁) of
       (IntV i₀,IntV i₁) => SOME (BoolV (i₀ ≥ i₁))
     | (IntV i₀,BoolV v23) => NONE
     | (IntV i₀,StrV v24) => NONE
     | (IntV i₀,ArrV v25 v26 v27) => NONE
     | (BoolV v11,v3) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Sub v₀ v₁ =
     case (v₀,v₁) of
       (IntV i₀,IntV i₁) => SOME (IntV (i₀ − i₁))
     | (IntV i₀,BoolV v23) => NONE
     | (IntV i₀,StrV v24) => NONE
     | (IntV i₀,ArrV v25 v26 v27) => NONE
     | (BoolV v11,v3) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Add v₀ v₁ =
     case (v₀,v₁) of
       (IntV i₀,IntV i₁) => SOME (IntV (i₀ + i₁))
     | (IntV i₀,BoolV v23) => NONE
     | (IntV i₀,StrV v24) => NONE
     | (IntV i₀,ArrV v25 v26 v27) => NONE
     | (BoolV v11,v3) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Mul v₀ v₁ =
     case (v₀,v₁) of
       (IntV i₀,IntV i₁) => SOME (IntV (i₀ * i₁))
     | (IntV i₀,BoolV v23) => NONE
     | (IntV i₀,StrV v24) => NONE
     | (IntV i₀,ArrV v25 v26 v27) => NONE
     | (BoolV v11,v3) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  (∀v₀ v₁.
     do_bop Div v₀ v₁ =
     case (v₀,v₁) of
       (IntV i₀,IntV 0) => NONE
     | (IntV i₀,IntV i₁) => SOME (IntV (ediv i₀ i₁))
     | (IntV i₀,BoolV v23) => NONE
     | (IntV i₀,StrV v24) => NONE
     | (IntV i₀,ArrV v25 v26 v27) => NONE
     | (BoolV v11,v3) => NONE
     | (StrV v12,v3) => NONE
     | (ArrV v13 v14 v15,v3) => NONE) ∧
  ∀v₀ v₁.
    do_bop Mod v₀ v₁ =
    case (v₀,v₁) of
      (IntV i₀,IntV 0) => NONE
    | (IntV i₀,IntV i₁) => SOME (IntV (emod i₀ i₁))
    | (IntV i₀,BoolV v23) => NONE
    | (IntV i₀,StrV v24) => NONE
    | (IntV i₀,ArrV v25 v26 v27) => NONE
    | (BoolV v11,v3) => NONE
    | (StrV v12,v3) => NONE
    | (ArrV v13 v14 v15,v3) => NONE -/
def do_bop : bin_op → value → value → Option value
  | bin_op.Eq, v₀, v₁ => if value_same_type v₀ v₁ then some (value.BoolV (v₀ = v₁)) else none
  | bin_op.Neq, v₀, v₁ => if value_same_type v₀ v₁ then some (value.BoolV ¬v₀ = v₁) else none
  | bin_op.And, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .BoolV b₀ =>
        (match v3 with
        | .BoolV b₁ => some (value.BoolV (b₀ ∧ b₁))
        | _ => none)
      | _ => none
  | bin_op.Imp, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .BoolV b₀ =>
        (match v3 with
        | .BoolV b₁ => some (value.BoolV (b₀ → b₁))
        | _ => none)
      | _ => none
  | bin_op.Or, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .BoolV b₀ =>
        (match v3 with
        | .BoolV b₁ => some (value.BoolV (b₀ ∨ b₁))
        | _ => none)
      | _ => none
  | bin_op.Lt, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .IntV i₀ =>
        (match v3 with
        | .IntV i₁ => some (value.BoolV (i₀ < i₁))
        | _ => none)
      | _ => none
  | bin_op.Le, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .IntV i₀ =>
        (match v3 with
        | .IntV i₁ => some (value.BoolV (i₀ ≤ i₁))
        | _ => none)
      | _ => none
  | bin_op.Ge, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .IntV i₀ =>
        (match v3 with
        | .IntV i₁ => some (value.BoolV (i₀ ≥ i₁))
        | _ => none)
      | _ => none
  | bin_op.Sub, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .IntV i₀ =>
        (match v3 with
        | .IntV i₁ => some (value.IntV (i₀ - i₁))
        | _ => none)
      | _ => none
  | bin_op.Add, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .IntV i₀ =>
        (match v3 with
        | .IntV i₁ => some (value.IntV (i₀ + i₁))
        | _ => none)
      | _ => none
  | bin_op.Mul, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .IntV i₀ =>
        (match v3 with
        | .IntV i₁ => some (value.IntV (i₀ * i₁))
        | _ => none)
      | _ => none
  | bin_op.Div, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .IntV i₀ =>
        (match v3 with
        | .IntV i₁ => if i₁ = int_of_num 0 then none else some (value.IntV (ediv i₀ i₁))
        | _ => none)
      | _ => none
  | bin_op.Mod, v₀, v₁ =>
    match (v₀, v₁) with
    | (v2, v3) =>
      match v2 with
      | .IntV i₀ =>
        (match v3 with
        | .IntV i₁ => if i₁ = int_of_num 0 then none else some (value.IntV (emod i₀ i₁))
        | _ => none)
      | _ => none

/- HOL4: (∀i. lit_to_val (IntL i) = IntV i) ∧ (∀b. lit_to_val (BoolL b) = BoolV b) ∧ ∀s. lit_to_val (StrL s) = StrV s -/
def lit_to_val : dafny_ast.lit → value
  | dafny_ast.lit.IntL i => value.IntV i
  | dafny_ast.lit.BoolL b => value.BoolV b
  | dafny_ast.lit.StrL s => value.StrV s

/- HOL4: get_array_len (ArrV len v0 v1) = SOME len ∧ get_array_len (IntV v) = NONE ∧ get_array_len (BoolV v3) = NONE ∧
  get_array_len (StrV v4) = NONE -/
def get_array_len : value → Option Nat
  | value.ArrV len v0 v1 => some len
  | value.IntV v => none
  | value.BoolV v3 => none
  | value.StrV v4 => none

/- HOL4: val_to_num (IntV i) = (if i < 0 then NONE else SOME (Num i)) ∧ val_to_num (BoolV v1) = NONE ∧
  val_to_num (StrV v2) = NONE ∧ val_to_num (ArrV v3 v4 v5) = NONE -/
def val_to_num : value → Option Nat
  | value.IntV i => if i < int_of_num 0 then none else some (Num i)
  | value.BoolV v1 => none
  | value.StrV v2 => none
  | value.ArrV v3 v4 v5 => none

/- HOL4: ∀st arr idx.
    index_array st arr idx =
    case (arr,val_to_num idx) of
      (IntV v12,v5) => NONE
    | (BoolV v13,v5) => NONE
    | (StrV v14,v5) => NONE
    | (ArrV len loc v17,NONE) => NONE
    | (ArrV len loc v17,SOME idx) => case LLOOKUP st.heap loc of NONE => NONE | SOME (HArr arr v2) => LLOOKUP arr idx -/
def index_array (st : state) (arr : value) (idx : value) : Option value :=
  match (arr, val_to_num idx) with
  | (v4, v5) =>
    match v4 with
    | .ArrV _ loc _ =>
      (match v5 with
      | none => none
      | some idx =>
        match oEL loc (state.heap st) with
        | none => none
        | some v =>
          match v with
          | .HArr arr _ => oEL idx arr)
    | _ => none

/- HOL4: do_cond (BoolV b) thn els = SOME (if b then thn else els) ∧ do_cond (IntV v4) v1 v2 = NONE ∧
  do_cond (StrV v6) v1 v2 = NONE ∧ do_cond (ArrV v7 v8 v9) v1 v2 = NONE -/
def do_cond {α : Type} : value → α → α → Option α
  | value.BoolV b, thn, els => some (if b then thn else els)
  | value.IntV v4, v1, v2 => none
  | value.StrV v6, v1, v2 => none
  | value.ArrV v7 v8 v9, v1, v2 => none

/- HOL4: ∀st len init ty.
    alloc_array st len init ty =
    case val_to_num len of
      NONE => NONE
    | SOME len =>
      (let arr = HArr (REPLICATE len init) ty in SOME (st with heap := SNOC arr st.heap,ArrV len (LENGTH st.heap) ty)) -/
def alloc_array (st : state) (len : value) (init : value) (ty : type) : Option (state × value) :=
  match val_to_num len with
  | none => none
  | some len =>
    let arr := heap_value.HArr (REPLICATE len init) ty;
    some ({ st with heap := SNOC arr (state.heap st) }, value.ArrV len (LENGTH (state.heap st)) ty)

/- HOL4: (∀var val. update_local_aux [] var val = NONE) ∧
  ∀xs x w var val.
    update_local_aux ((x,w)::xs) var val =
    if x ≠ var then case update_local_aux xs var val of NONE => NONE | SOME xs' => SOME ((x,w)::xs')
    else SOME ((x,SOME val)::xs) -/
def update_local_aux {α β : Type} : List (α × Option β) → α → β → Option (List (α × Option β))
  | [], var, val => none
  | (x, w) :: xs, var, val =>
    if ¬x = var then
      match update_local_aux xs var val with
      | none => none
      | some xs' => some ((x, w) :: xs')
    else some ((x, some val) :: xs)

/- HOL4: ∀st var val.
    update_local st var val =
    case update_local_aux st.locals var val of NONE => NONE | SOME new_locals => SOME (st with locals := new_locals) -/
def update_local (st : state) (var : mlstring) (val : value) : Option state :=
  match update_local_aux (state.locals st) var val with
  | none => none
  | some new_locals => some { st with locals := new_locals }

/- HOL4: ∀st arr idx val.
    update_array st arr idx val =
    case (arr,val_to_num idx) of
      (IntV v11,v4) => NONE
    | (BoolV v12,v4) => NONE
    | (StrV v13,v4) => NONE
    | (ArrV len loc v16,NONE) => NONE
    | (ArrV len loc v16,SOME idx) =>
      case LLOOKUP st.heap loc of
        NONE => NONE
      | SOME (HArr arr ty) =>
        if idx ≥ LENGTH arr then NONE
        else
          (let new_arr = arr❲idx ↦ val❳; new_heap = st.heap❲loc ↦ HArr new_arr ty❳ in SOME (st with heap := new_heap)) -/
def update_array (st : state) (arr : value) (idx : value) (val : value) : Option state :=
  match (arr, val_to_num idx) with
  | (v3, v4) =>
    match v3 with
    | .ArrV _ loc _ =>
      (match v4 with
      | none => none
      | some idx =>
        match oEL loc (state.heap st) with
        | none => none
        | some v =>
          match v with
          | .HArr arr ty =>
            if idx ≥ LENGTH arr then none
            else
              let new_arr := LUPDATE val idx arr;
              let new_heap := LUPDATE (heap_value.HArr new_arr ty) loc (state.heap st);
              some { st with heap := new_heap })
    | _ => none

/- HOL4: all_values IntT = {IntV i | i ∈ 𝕌(:int)} ∧ all_values BoolT = {BoolV T; BoolV F} ∧
  all_values StrT = {StrV s | s ∈ 𝕌(:mlstring)} ∧
  ∀ty. all_values (ArrT ty) = {ArrV len loc ty | len ∈ 𝕌(:num) ∧ loc ∈ 𝕌(:num)} -/
def all_values : type → value → Prop
  | type.IntT => GSPEC fun i => (value.IntV i, IN i UNIV)
  | type.BoolT => INSERT (value.BoolV True) (INSERT (value.BoolV False) EMPTY)
  | type.StrT => GSPEC fun s => (value.StrV s, IN s UNIV)
  | type.ArrT ty => GSPEC fun (len, loc) => (value.ArrV len loc ty, IN len UNIV ∧ IN loc UNIV)

/- HOL4: ∀st n. declare_local st n = st with locals := (n,NONE)::st.locals -/
def declare_local (st : state) (n : mlstring) : state := { st with locals := (n, none) :: state.locals st }

/- HOL4: ∀st var val. push_local st var val = st with locals := (var,SOME val)::st.locals -/
def push_local (st : state) (var : mlstring) (val : value) : state :=
  { st with locals := (var, some val) :: state.locals st }

/- HOL4: ∀st binds.
    push_locals st binds =
    (let binds = MAP (λ(var,val). (var,SOME val)) binds in st with locals := REVERSE binds ++ st.locals) -/
def push_locals (st : state) (binds : List (mlstring × value)) : state :=
  let binds := MAP (fun (var, val) => (var, some val)) binds;
  { st with locals := APPEND (REVERSE binds) (state.locals st) }

/- HOL4: ∀n xs. safe_drop n xs = if n ≤ LENGTH xs then SOME (DROP n xs) else NONE -/
def safe_drop {α : Type} (n : Nat) (xs : List α) : Option (List α) :=
  if n ≤ LENGTH xs then some (DROP n xs) else none

/- HOL4: ∀n st. pop_locals n st = case safe_drop n st.locals of NONE => NONE | SOME rest => SOME (st with locals := rest) -/
def pop_locals (n : Nat) (st : state) : Option state :=
  match safe_drop n (state.locals st) with
  | none => none
  | some rest => some { st with locals := rest }

inductive error_result where | Rfail | Rtimeout
  deriving Inhabited

inductive exp_result (α : Type) where
  | Rval (_ : α)
  | Rerr (_ : error_result)
  deriving Inhabited

/- HOL4: ∀dom eval.
    eval_forall dom eval =
    if ∃v. v ∈ dom ∧ SND (eval v) = Rerr Rfail then Rerr Rfail
    else if ∃v. v ∈ dom ∧ SND (eval v) = Rerr Rtimeout then Rerr Rtimeout
    else if ∀v. v ∈ dom ⇒ SND (eval v) = Rval (BoolV T) then Rval (BoolV T)
    else Rval (BoolV F) -/
def eval_forall {α β : Type} (dom : α → Prop) (eval : α → β × exp_result value) : exp_result value :=
  if ∃ v, IN v dom ∧ Prod.snd (eval v) = exp_result.Rerr error_result.Rfail then exp_result.Rerr error_result.Rfail
  else
    if ∃ v, IN v dom ∧ Prod.snd (eval v) = exp_result.Rerr error_result.Rtimeout then
      exp_result.Rerr error_result.Rtimeout
    else
      if ∀ (v : α), IN v dom → Prod.snd (eval v) = exp_result.Rval (value.BoolV True) then
        exp_result.Rval (value.BoolV True)
      else exp_result.Rval (value.BoolV False)

/- HOL4: ∀heap v.
    value_inv heap v ⇔ ∀len loc ty. v = ArrV len loc ty ⇒ ∃arr. LLOOKUP heap loc = SOME (HArr arr ty) ∧ LENGTH arr = len -/
def value_inv (heap : List heap_value) (v : value) : Prop :=
  ∀ (len loc : Nat) (ty : type),
    v = value.ArrV len loc ty → ∃ arr, oEL loc heap = some (heap_value.HArr arr ty) ∧ LENGTH arr = len

/- HOL4: ∀heap.
    heap_inv heap ⇔
    ∀loc arr ty.
      LLOOKUP heap loc = SOME (HArr arr ty) ⇒ ∀i v. LLOOKUP arr i = SOME v ⇒ value_inv heap v ∧ value_has_type ty v -/
def heap_inv (heap : List heap_value) : Prop :=
  ∀ (loc : Nat) (arr : List value) (ty : type),
    oEL loc heap = some (heap_value.HArr arr ty) →
      ∀ (i : Nat) (v : value), oEL i arr = some v → value_inv heap v ∧ value_has_type ty v

/- HOL4: ∀h locs h'.
    valid_mod h locs h' ⇔
    (∀loc hv. ¬MEM loc locs ∧ LLOOKUP h loc = SOME hv ⇒ LLOOKUP h' loc = SOME hv) ∧
    (∀loc arr ty.
       LLOOKUP h loc = SOME (HArr arr ty) ⇒ ∃arr1. LLOOKUP h' loc = SOME (HArr arr1 ty) ∧ LENGTH arr1 = LENGTH arr) ∧
    heap_inv h' -/
def valid_mod (h : List heap_value) (locs : List Nat) (h' : List heap_value) : Prop :=
  (∀ (loc : Nat) (hv : heap_value), ¬MEM loc locs ∧ oEL loc h = some hv → oEL loc h' = some hv) ∧
    (∀ (loc : Nat) (arr : List value) (ty : type),
        oEL loc h = some (heap_value.HArr arr ty) →
          ∃ arr1, oEL loc h' = some (heap_value.HArr arr1 ty) ∧ LENGTH arr1 = LENGTH arr) ∧
      heap_inv h'

/- HOL4: get_loc (ArrV v0 loc v1) = SOME loc ∧ get_loc (IntV v) = NONE ∧ get_loc (BoolV v3) = NONE ∧ get_loc (StrV v4) = NONE -/
def get_loc : value → Option Nat
  | value.ArrV v0 loc v1 => some loc
  | value.IntV v => none
  | value.BoolV v3 => none
  | value.StrV v4 => none

/- HOL4: ∀vs. get_locs vs = OPT_MMAP get_loc vs -/
def get_locs (vs : List value) : Option (List Nat) := OPT_MMAP get_loc vs

/- HOL4: ∀prog.
    has_main prog ⇔
    ∃name reqs ens reads decrs mods body.
      get_member «Main» prog = SOME (Method name [] reqs ens reads decrs [] mods body) -/
def has_main (prog : program) : Prop :=
  ∃ name reqs ens reads decrs mods body,
    get_member (implode (lit "Main")) prog = some (member_decl.Method name [] reqs ens reads decrs [] mods body)

inductive stop where
  | Sret
  | Serr (_ : error_result)
  deriving Inhabited

inductive stmt_result where
  | Rcont
  | Rstop (_ : stop)
  deriving Inhabited

end dafny_semanticPrimitives
