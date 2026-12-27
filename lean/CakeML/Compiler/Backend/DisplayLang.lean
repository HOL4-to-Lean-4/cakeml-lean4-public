import CakeML.Compiler.Backend.JsonLang
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Basis.Pure.Mlsexp

noncomputable section
namespace displayLang
open HOL mlstring backend_common mlsexp

/- HOL4: Datatype:
  sExp =
    | Item (tra option) mlstring (sExp list)
    | String mlstring
    | Tuple (sExp list)
    | List (sExp list)
End -/
inductive sExp where
  | Item : Option tra → mlstring → List sExp → sExp
  | String : mlstring → sExp
  | Tuple : List sExp → sExp
  | List : List sExp → sExp
  deriving Inhabited

export sExp (Item String Tuple List)

/- HOL4: displayLang$sExp_CONS (generated representation constructor) -/
opaque sExp_CONS :
    (Option tra × mlstring × _root_.List sExp) ⊕ mlstring ⊕ _root_.List sExp ⊕ _root_.List sExp → sExp

/- HOL4:
  (∀a0 a1 a2 f f0 f1 f2. sExp_CASE (Item a0 a1 a2) f f0 f1 f2 = f a0 a1 a2) ∧
  (∀a0 f f0 f1 f2. sExp_CASE (String a0) f f0 f1 f2 = f0 a0) ∧
  (∀a0 f f0 f1 f2. sExp_CASE (Tuple a0) f f0 f1 f2 = f1 a0) ∧ ∀a0 f f0 f1 f2. sExp_CASE (List a0) f f0 f1 f2 = f2 a0 -/
def sExp_CASE {α : Type} (x : sExp) (f : Option tra → mlstring → _root_.List sExp → α)
    (f0 : mlstring → α) (f1 f2 : _root_.List sExp → α) : α :=
  match x with
  | .Item t name es => f t name es
  | .String s => f0 s
  | .Tuple es => f1 es
  | .List es => f2 es

/- HOL4:
  (∀a0 a1 a2. sExp_size (Item a0 a1 a2) = 1 + (option_size tra_size a0 + (mlstring_size a1 + list_size sExp_size a2))) ∧
  (∀a0. sExp_size (String a0) = 1 + mlstring_size a0) ∧ (∀a0. sExp_size (Tuple a0) = 1 + list_size sExp_size a0) ∧
  ∀a0. sExp_size (List a0) = 1 + list_size sExp_size a0 -/
def sExp_size : sExp → Nat
  | .Item t name es =>
      1 + (option_size tra_size t + (mlstring_size name + (es.map (fun e => 1 + sExp_size e)).sum))
  | .String s => 1 + mlstring_size s
  | .Tuple es | .List es => 1 + (es.map (fun e => 1 + sExp_size e)).sum
termination_by x => sizeOf x

/- HOL4:
  (trace_to_json (backend_common$Cons tra num) =
    Object [(«name», String «Cons»);
      («num», String (toString num));
      («trace», trace_to_json tra)])
  /\
  (trace_to_json (Union tra1 tra2) =
    Object [(«name», String «Union»);
      («trace1», trace_to_json tra1);
      («trace2», trace_to_json tra2)])
  /\
  (trace_to_json (SourceLoc sr scc er ec) =
    let arr = MAP Int (MAP (&)  [ sr; scc; er; ec ]) in
      Object [(«name», String «SourcePos»);
        («pos», Array arr)])
  /\
  (trace_to_json None = Null) -/
def trace_to_json : tra → jsonLang.obj
  | .Cons t n => .Object [(mlit "name", .String (mlit "Cons")),
      (mlit "num", .String (mlint.num_to_str n)), (mlit "trace", trace_to_json t)]
  | .Union t u => .Object [(mlit "name", .String (mlit "Union")),
      (mlit "trace1", trace_to_json t), (mlit "trace2", trace_to_json u)]
  | .SourceLoc sr sc er ec =>
      let arr := [sr, sc, er, ec].map (fun n => jsonLang.Int (Int.ofNat n))
      .Object [(mlit "name", .String (mlit "SourcePos")), (mlit "pos", .Array arr)]
  | .None => .Null

/- HOL4:
  (display_to_json (Item tra name es) =
    let es' = MAP display_to_json es in
    let props = [(«name», String name); («args», Array es')] in
    let props' = case tra of
                   | NONE => props
                   | SOME t => («trace», trace_to_json t)::props in
      Object props')
   /\
  (display_to_json (String s : sExp) = String s) /\
  (display_to_json (Tuple es) =
    let es' = MAP display_to_json es in
      Object [(«isTuple», Bool T); («elements», Array es')])
  /\
   (display_to_json (List es) = Array (MAP display_to_json es)) -/
def display_to_json : sExp → jsonLang.obj
  | .Item t name es =>
      let props : _root_.List (mlstring × jsonLang.obj) :=
        [(mlit "name", .String name), (mlit "args", .Array (es.map display_to_json))]
      .Object (match t with
        | none => props
        | some tr => (mlit "trace", trace_to_json tr) :: props)
  | .String s => .String s
  | .Tuple es => .Object [(mlit "isTuple", .Bool True), (mlit "elements", .Array (es.map display_to_json))]
  | .List es => .Array (es.map display_to_json)
termination_by x => sizeOf x

mutual
/- HOL4:
  (display_to_str_tree (Item tra name es) =
     Trees (Str name :: display_to_str_tree_list es)) ∧
  (display_to_str_tree (String s : sExp) = Str s) /\
  (display_to_str_tree (Tuple es) =
     if NULL es then Str «()»
     else Trees (display_to_str_tree_list es)) ∧
  (display_to_str_tree (List es) =
     if NULL es then Str «()»
     else Trees (MAP GrabLine (display_to_str_tree_list es))) -/
def display_to_str_tree : sExp → str_tree
  | .Item _ name es => .Trees (.Str name :: display_to_str_tree_list es)
  | .String s => .Str s
  | .Tuple es => if es.isEmpty then .Str (mlit "()") else .Trees (display_to_str_tree_list es)
  | .List es => if es.isEmpty then .Str (mlit "()") else .Trees ((display_to_str_tree_list es).map GrabLine)

/- HOL4:
  (display_to_str_tree_list [] = []) ∧
  (display_to_str_tree_list (x::xs) =
    display_to_str_tree x :: display_to_str_tree_list xs) -/
def display_to_str_tree_list : _root_.List sExp → _root_.List str_tree
  | [] => []
  | x :: xs => display_to_str_tree x :: display_to_str_tree_list xs
end

end displayLang
