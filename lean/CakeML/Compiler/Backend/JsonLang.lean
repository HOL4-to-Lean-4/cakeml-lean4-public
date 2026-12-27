import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlstring
import CakeML.Prelude.SemanticsSizes

noncomputable section
open Classical

namespace jsonLang
open HOL mlstring
open misc (app_list)

/- HOL4: Datatype:
  obj =
     Object ((mlstring # obj ) list)
   | Array (obj list)
   | String mlstring
   | Int int
   | Bool bool
   | Null
End -/
inductive obj where
  | Object : List (mlstring × obj) → obj
  | Array : List obj → obj
  | String : mlstring → obj
  | Int : _root_.Int → obj
  | Bool : Prop → obj
  | Null
  deriving Inhabited

export obj (Object Array String Int Bool Null)

/- HOL4: jsonLang$obj_CONS, the representation constructor generated for obj. -/
opaque obj_CONS :
    List (mlstring × obj) ⊕ List obj ⊕ mlstring ⊕ _root_.Int ⊕ Prop ⊕ Unit → obj

/- HOL4:
  (∀a0 f f0 f1 f2 f3 v. obj_CASE (Object a0) f f0 f1 f2 f3 v = f a0) ∧
  (∀a0 f f0 f1 f2 f3 v. obj_CASE (Array a0) f f0 f1 f2 f3 v = f0 a0) ∧
  (∀a0 f f0 f1 f2 f3 v. obj_CASE (String a0) f f0 f1 f2 f3 v = f1 a0) ∧
  (∀a0 f f0 f1 f2 f3 v. obj_CASE (Int a0) f f0 f1 f2 f3 v = f2 a0) ∧
  (∀a0 f f0 f1 f2 f3 v. obj_CASE (Bool a0) f f0 f1 f2 f3 v = f3 a0) ∧
  ∀f f0 f1 f2 f3 v. obj_CASE Null f f0 f1 f2 f3 v = v -/
def obj_CASE {α : Type} (x : obj) (f : List (mlstring × obj) → α) (f0 : List obj → α)
    (f1 : mlstring → α) (f2 : _root_.Int → α) (f3 : Prop → α) (v : α) : α :=
  match x with
  | .Object mems => f mems
  | .Array obs => f0 obs
  | .String s => f1 s
  | .Int i => f2 i
  | .Bool b => f3 b
  | .Null => v

/- HOL4:
  (∀a0. obj_size (Object a0) = 1 + list_size (pair_size mlstring_size obj_size) a0) ∧
  (∀a0. obj_size (Array a0) = 1 + list_size obj_size a0) ∧
  (∀a0. obj_size (String a0) = 1 + mlstring_size a0) ∧
  (∀a0. obj_size (Int a0) = 1) ∧ (∀a0. obj_size (Bool a0) = 1 + bool_size a0) ∧
  obj_size Null = 0 -/
def obj_size : obj → Nat
  | .Object mems => 1 + (mems.map (fun p => 1 + (1 + (mlstring_size p.1 + obj_size p.2)))).sum
  | .Array obs => 1 + (obs.map (fun x => 1 + obj_size x)).sum
  | .String s => 1 + mlstring_size s
  | .Int _ => 1
  | .Bool b => 1 + bool_size b
  | .Null => 0
termination_by x => sizeOf x
decreasing_by
  · have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
    cases p
    simp at h ⊢
    omega
  · decreasing_tactic

/- HOL4: Overload "++"[local] = ``Append`` -/
open misc.app_list (Append)

/- HOL4: Definition concat_with_def:
  (concat_with [] c = List []) /\
  (concat_with [s] c = s) /\
  (concat_with (s::ss) c = s ++ (c ++ concat_with ss c))
End -/
def concat_with {α : Type} : List (app_list α) → app_list α → app_list α
  | [], _ => .List []
  | [s], _ => s
  | s :: t :: ts, c => Append s (Append c (concat_with (t :: ts) c))

/- HOL4: Definition printable_def:
  printable c <=> ORD c >= 32 /\ ORD c < 127 /\ c <> #"\"" /\ c <> #"\\"
End -/
def printable (c : char) : Prop :=
  ORD c ≥ 32 ∧ ORD c < 127 ∧ c ≠ chr '"' ∧ c ≠ chr '\\'

/- HOL4: Definition num_to_hex_digit_def:
  num_to_hex_digit n =
    if n < 10 then [CHR (48 + n)] else
    if n < 16 then [CHR (55 + n)] else []
End -/
def num_to_hex_digit (n : Nat) : string :=
  if n < 10 then [CHR (48 + n)] else
  if n < 16 then [CHR (55 + n)] else []

/- HOL4: Definition n_rev_hex_digs:
  n_rev_hex_digs 0 x = [] /\
  n_rev_hex_digs (SUC n) x = (num_to_hex_digit (x MOD 16) ++
    n_rev_hex_digs n (x DIV 16))
End -/
def n_rev_hex_digs : Nat → Nat → string
  | 0, _ => []
  | n + 1, x => num_to_hex_digit (x % 16) ++ n_rev_hex_digs n (x / 16)

/- HOL4: Definition encode_str_def:
  encode_str unicode s =
  let s2 = explode s in
  if EVERY printable s2 then s
  else concat (MAP (\c. if printable c then implode [c]
    else if unicode then implode ("\\u" ++ REVERSE (n_rev_hex_digs 4 (ORD c)))
    else concat [«\\»; toString (ORD c)]) s2)
End -/
def encode_str (unicode : Prop) (s : mlstring) : mlstring :=
  let s2 := explode s
  if EVERY printable s2 then s
  else concat (MAP (fun c =>
    if printable c then implode [c]
    else if unicode then implode (lit "\\u" ++ REVERSE (n_rev_hex_digs 4 (ORD c)))
    else concat [mlit "\\", mlint.num_to_str (ORD c)]) s2)

mutual
/- HOL4: Definition json_to_mlstring_def:
  (json_to_mlstring obj =
    case obj of
        | Object mems => List [«{»] ++
                concat_with (MAP mem_to_string mems) (List [«,»]) ++
                List [«}»]
        | Array obs => List [«[»] ++
                concat_with (MAP json_to_mlstring obs) (List [«,»]) ++
                List [«]»]
       | String s => List ([strlit "\""; encode_str T s; strlit "\""])
       | Int i => List [toString i]
       | Bool b => if b then List [«true»] else List [«false»]
       | Null => List [«null»]) -/
def json_to_mlstring : obj → app_list mlstring
  | .Object mems =>
      Append (Append (.List [mlit "{"])
        (concat_with (MAP mem_to_string mems) (.List [mlit ","]))) (.List [mlit "}"])
  | .Array obs =>
      Append (Append (.List [mlit "["])
        (concat_with (MAP json_to_mlstring obs) (.List [mlit ","]))) (.List [mlit "]"])
  | .String s => .List [mlit "\"", encode_str True s, mlit "\""]
  | .Int i => .List [mlint.toString i]
  | .Bool b => if b then .List [mlit "true"] else .List [mlit "false"]
  | .Null => .List [mlit "null"]
termination_by x => sizeOf x

/- HOL4:
  (mem_to_string n_obj = let (n, obj) = n_obj in
        List [strlit "\""; n; strlit "\":"] ++ json_to_mlstring obj)
End -/
def mem_to_string : mlstring × obj → app_list mlstring
  | (n, x) => Append (.List [mlit "\"", n, mlit "\":"]) (json_to_mlstring x)
termination_by p => sizeOf p
end

end jsonLang
end
