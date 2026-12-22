import CakeML.Basis.Pure.Mlint
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TypeSystem

noncomputable section
open Classical
namespace infer_t
open HOL mlstring typeSystem

/- HOL4: infer_t =
    Infer_Tvar_db num
  | Infer_Tapp (infer_t list) type_ident
  | Infer_Tuvar num -/
inductive infer_t where
  | Infer_Tvar_db : Nat → infer_t
  | Infer_Tapp : List infer_t → type_ident → infer_t
  | Infer_Tuvar : Nat → infer_t
  deriving Inhabited

export infer_t (Infer_Tvar_db Infer_Tapp Infer_Tuvar)

/- HOL4: infer_t$infer_t_CONS, the constructor on the datatype functor
  num + (infer_t list # type_ident) + num. -/
opaque infer_t_CONS : Sum Nat (Sum (List infer_t × type_ident) Nat) → infer_t

/- HOL4: (id_to_string (Short s) = s) ∧
  (id_to_string (Long x id) =
    concat [x; implode "."; id_to_string id]) -/
def id_to_string : «namespace».id mlstring mlstring → mlstring
  | .Short s => s
  | .Long x i => concat [x, mlit ".", id_to_string i]

/- HOL4: get_tyname n (Bind [] []) = NONE /\
  get_tyname n (Bind [] ((m,ys)::xs)) =
    (case get_tyname n ys of
     | NONE => get_tyname n (Bind [] xs)
     | SOME x => SOME (m ^ «.» ^ x)) /\
  get_tyname n (Bind ((tyname,_,t)::xs) m) =
    if (case t of Tapp _ m => m = n | _ => F) then
      SOME tyname
    else get_tyname n (Bind xs m) -/
def get_tyname {α : Type} (n : Nat) : «namespace».«namespace» mlstring mlstring (α × t) → Option mlstring
  | .Bind [] [] => none
  | .Bind [] ((m, ys) :: xs) =>
    match get_tyname n ys with
    | none => get_tyname n (.Bind [] xs)
    | some x => some (strcat m (strcat (mlit ".") x))
  | .Bind ((name, _, ty) :: xs) ms =>
    if (match ty with | .Tapp _ k => k = n | _ => False) then some name
    else get_tyname n (.Bind xs ms)
termination_by env => sizeOf env
decreasing_by all_goals hol_decr

/- HOL4: type_ident_to_string tys ti =
  if ti = Tarray_num then
    «Array.array»
  else if ti = Tbool_num then
    «bool»
  else if ti = Tchar_num then
    «char»
  else if ti = Texn_num then
    «exn»
  else if ti = Tint_num then
    «int»
  else if ti = Tlist_num then
    «list»
  else if ti = Tref_num then
    «ref»
  else if ti = Tstring_num then
    «string»
  else if ti = Tvector_num then
    «Vector.vector»
  else if ti = Tword64_num then
    «Word64.word»
  else if ti = Tword8_num then
    «Word8.word»
  else if ti = Tword8array_num then
    «byte_array»
  else if ti = Tdouble_num then
    «Double.double»
  else
    case get_tyname ti tys of
    | NONE => mlint$toString (&ti)
    | SOME s => s -/
def type_ident_to_string {α : Type} (tys : «namespace».«namespace» mlstring mlstring (α × t)) (ti : Nat) : mlstring :=
  if ti = Tarray_num then mlit "Array.array" else
  if ti = Tbool_num then mlit "bool" else
  if ti = Tchar_num then mlit "char" else
  if ti = Texn_num then mlit "exn" else
  if ti = Tint_num then mlit "int" else
  if ti = Tlist_num then mlit "list" else
  if ti = Tref_num then mlit "ref" else
  if ti = Tstring_num then mlit "string" else
  if ti = Tvector_num then mlit "Vector.vector" else
  if ti = Tword64_num then mlit "Word64.word" else
  if ti = Tword8_num then mlit "Word8.word" else
  if ti = Tword8array_num then mlit "byte_array" else
  if ti = Tdouble_num then mlit "Double.double" else
  (get_tyname ti tys).getD (mlint.toString (ti : Int))

/- HOL4: ty_var_name n =
    if n < 28 then implode ("'" ++ [CHR (n + ORD #"a")]) else
                   concat [implode "'"; mlint$toString (&n)] -/
def ty_var_name (n : Nat) : mlstring :=
  if n < 28 then implode (lit "'" ++ [CHR (n + ORD (chr 'a'))])
  else concat [mlit "'", mlint.toString (n : Int)]

/- HOL4: commas c [] = [] /\
  commas c [x] = [x] /\
  commas c (x::ys) = x :: c :: commas c ys -/
def commas {α : Type} (c : α) (xs : List α) := xs.intersperse c

/- HOL4: add_parens threshold (x,n) =
    if threshold < n:num then concat [«(»; x; «)»] else x -/
def add_parens (threshold : Nat) (p : mlstring × Nat) :=
  if threshold < p.2 then concat [mlit "(", p.1, mlit ")"] else p.1

/- HOL4: (inf_type_to_string_rec tys (Infer_Tuvar n) =
    (concat [«_»; mlint$toString (&n)],0)) ∧
  (inf_type_to_string_rec tys (Infer_Tvar_db n) =
    (concat [ty_var_name n],0n)) ∧
  (inf_type_to_string_rec tys (Infer_Tapp ts ti) =
    if ti = Tfn_num then
     (case ts of
      | [t1; t2] =>
        (concat [add_parens 2 (inf_type_to_string_rec tys t1); « -> »;
                 add_parens 3 (inf_type_to_string_rec tys t2)],3)
      | _ => (implode "<bad function type>",0))
    else if ti = Ttup_num then
     (case ts of
      | [] => («unit»,0)
      | [t] => inf_type_to_string_rec tys t
      | _ => (concat (commas « * »
               (MAP (add_parens 1) (inf_type_to_string_rec_list tys ts))),2n))
    else
      case ts of
      | [] => (type_ident_to_string tys ti,0)
      | [t] =>
        (concat [add_parens 1 (inf_type_to_string_rec tys t); « »;
                 type_ident_to_string tys ti],1)
      | _ =>
        (concat ([«(»] ++
                 commas «, »
                   (MAP (add_parens 5) (inf_type_to_string_rec_list tys ts)) ++
                 [«) »; type_ident_to_string tys ti]),1)) ∧
  inf_type_to_string_rec_list tys [] = [] ∧
  inf_type_to_string_rec_list tys (t::ts) =
    inf_type_to_string_rec tys t ::
    inf_type_to_string_rec_list tys ts -/
mutual
def inf_type_to_string_rec {α : Type} (tys : «namespace».«namespace» mlstring mlstring (α × t)) : infer_t → mlstring × Nat
  | .Infer_Tuvar n => (concat [mlit "_", mlint.toString (n : Int)], 0)
  | .Infer_Tvar_db n => (concat [ty_var_name n], 0)
  | .Infer_Tapp ts ti =>
    let args := inf_type_to_string_rec_list tys ts
    if ti = Tfn_num then
      match args with
      | [a, b] => (concat [add_parens 2 a, mlit " -> ", add_parens 3 b], 3)
      | _ => (mlit "<bad function type>", 0)
    else if ti = Ttup_num then
      match args with
      | [] => (mlit "unit", 0)
      | [a] => a
      | _ => (concat (commas (mlit " * ") (args.map (add_parens 1))), 2)
    else
      match args with
      | [] => (type_ident_to_string tys ti, 0)
      | [a] => (concat [add_parens 1 a, mlit " ", type_ident_to_string tys ti], 1)
      | _ => (concat ([mlit "("] ++ commas (mlit ", ") (args.map (add_parens 5)) ++
              [mlit ") ", type_ident_to_string tys ti]), 1)

def inf_type_to_string_rec_list {α : Type} (tys : «namespace».«namespace» mlstring mlstring (α × t)) : List infer_t → List (mlstring × Nat)
  | [] => []
  | x :: xs => inf_type_to_string_rec tys x :: inf_type_to_string_rec_list tys xs
end

/- HOL4: inf_type_to_string tys t = FST (inf_type_to_string_rec tys t) -/
def inf_type_to_string {α : Type} (tys : «namespace».«namespace» mlstring mlstring (α × t)) (ty : infer_t) := (inf_type_to_string_rec tys ty).1

/- HOL4: (∀a0. infer_t_size (Infer_Tvar_db a0) = 1 + a0) ∧
  (∀a0 a1. infer_t_size (Infer_Tapp a0 a1) = 1 + (list_size infer_t_size a0 + a1)) ∧
  ∀a0. infer_t_size (Infer_Tuvar a0) = 1 + a0 -/
mutual
def infer_t_size : infer_t → Nat
  | .Infer_Tvar_db n | .Infer_Tuvar n => 1 + n
  | .Infer_Tapp ts k => 1 + (Aux.infer_ts_size ts + k)

def Aux.infer_ts_size : List infer_t → Nat
  | [] => 0
  | t :: ts => 1 + infer_t_size t + Aux.infer_ts_size ts
end

/- HOL4: (∀a0 f f0 f1. infer_t_CASE (Infer_Tvar_db a0) f f0 f1 = f a0) ∧
  (∀a0 a1 f f0 f1. infer_t_CASE (Infer_Tapp a0 a1) f f0 f1 = f0 a0 a1) ∧
  ∀a0 f f0 f1. infer_t_CASE (Infer_Tuvar a0) f f0 f1 = f1 a0 -/
def infer_t_CASE (ty : infer_t) (db : Nat → α) (app : List infer_t → Nat → α) (uv : Nat → α) : α :=
  match ty with
  | .Infer_Tvar_db n => db n
  | .Infer_Tapp ts k => app ts k
  | .Infer_Tuvar n => uv n

end infer_t

end
