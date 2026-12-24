import CakeML.Prelude.FiniteMap
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.PatternMatching.PatternCommon

/-! Translation of CakeML `compiler/backend/pattern_matching/pattern_semanticsScript.sml`: input syntax
(patterns), output syntax (decision trees), semantic values and the two semantics of the pattern match
compiler. The constructors `dGuard.Not`, `dGuard.True`, `pat.Or`, `dTree.If` and `term.Other` are not
exported. The HOL4 constant `match` is `pattern_semantics.match` (declared as `«match»`). -/

open Classical
noncomputable section
namespace pattern_semantics
open HOL pattern_common

/- HOL4: Type kind[local] = ``:num`` -/
/- HOL4: Type tag[local] = ``:num`` -/
abbrev tag := Nat
/- HOL4: Type siblings[local] = ``:((num # num) list) option`` -/
abbrev siblings := Option (List (Nat × Nat))

/- HOL4: pat =
    Any
  | Cons ((tag # siblings) option) (pat list)
  | Or pat pat
  | Lit ast$lit
  | Ref pat -/
inductive pat where
  | Any
  | Cons : Option (tag × siblings) → List pat → pat
  | Or : pat → pat → pat
  | Lit : ast.lit → pat
  | Ref : pat → pat
export pat (Any Cons Lit Ref)
instance : Inhabited pat := ⟨.Any⟩

/- HOL4: dTest = TagLenEq num num | LitEq ast$lit -/
inductive dTest where
  | TagLenEq : Nat → Nat → dTest
  | LitEq : ast.lit → dTest
export dTest (TagLenEq LitEq)
instance : Inhabited dTest := ⟨.TagLenEq 0 0⟩

/- HOL4: dGuard = PosTest position dTest
         | Not dGuard | Conj dGuard dGuard | Disj dGuard dGuard | True -/
inductive dGuard where
  | PosTest : position → dTest → dGuard
  | Not : dGuard → dGuard
  | Conj : dGuard → dGuard → dGuard
  | Disj : dGuard → dGuard → dGuard
  | True
export dGuard (PosTest Conj Disj)
instance : Inhabited dGuard := ⟨.True⟩

/- HOL4: dTree =
    Leaf num
  | Fail
  | TypeFail
  | If dGuard dTree dTree -/
inductive dTree where
  | Leaf : Nat → dTree
  | Fail
  | TypeFail
  | If : dGuard → dTree → dTree → dTree
export dTree (Leaf Fail TypeFail)
instance : Inhabited dTree := ⟨.Fail⟩

/- HOL4: term = Term (tag option) (term list)
       | Litv ast$lit
       | RefPtr num
       | Other -/
inductive term where
  | Term : Option tag → List term → term
  | Litv : ast.lit → term
  | RefPtr : Nat → term
  | Other
export term (Term Litv RefPtr)
instance : Inhabited term := ⟨.Other⟩

/- HOL4: is_sibling x NONE = T /\
  is_sibling x (SOME l) = MEM x l -/
def is_sibling {α : Type} (x : α) : Option (List α) → Prop
  | none => _root_.True
  | some l => MEM x l

/- HOL4: (pmatch refs Any t = PMatchSuccess) /\
  (pmatch refs (Lit l) (Litv l') =
     if ~lit_same_type l l' then PTypeFailure else
     if l = l' then PMatchSuccess else PMatchFailure) /\
  (pmatch refs (Cons (SOME (tag,siblings)) pargs) (Term (SOME t) targs) =
    if tag = t /\ LENGTH pargs = LENGTH targs then pmatch_list refs pargs targs else
    if is_sibling (t,LENGTH targs) siblings
    then PMatchFailure else PTypeFailure) /\
  (pmatch refs (Cons NONE pargs) (Term NONE targs) =
    pmatch_list refs pargs targs) /\
  (pmatch refs (Ref p) (RefPtr r) =
    case FLOOKUP refs r of
    | NONE => PTypeFailure
    | SOME v => pmatch refs p v) /\
  (pmatch refs (Or p1 p2) t =
    case pmatch refs p1 t of
       PMatchSuccess => (case pmatch refs p2 t of
                           PTypeFailure => PTypeFailure
                         | _ => PMatchSuccess)
     | PMatchFailure => pmatch refs p2 t
     | PTypeFailure => PTypeFailure) /\
  (pmatch refs _ _ = PTypeFailure) /\
  (pmatch_list refs [] [] = PMatchSuccess) /\
  (pmatch_list refs [] ts = PTypeFailure) /\
  (pmatch_list refs ps [] = PTypeFailure) /\
  (pmatch_list refs (p::ps) (t::ts) =
    case pmatch refs p t of
      PMatchSuccess => pmatch_list refs ps ts
    | PMatchFailure => (case pmatch_list refs ps ts of
                           PTypeFailure => PTypeFailure
                         | _ => PMatchFailure)
    | PTypeFailure => PTypeFailure) -/
mutual
def pmatch (refs : fmap Nat term) : pat → term → pmatchResult
  | .Any, _ => PMatchSuccess
  | .Lit l, .Litv l' =>
      if ¬ semanticPrimitives.lit_same_type l l' then PTypeFailure else
      if l = l' then PMatchSuccess else PMatchFailure
  | .Cons (some (tag, siblings)) pargs, .Term (some t) targs =>
      if tag = t ∧ LENGTH pargs = LENGTH targs then pmatch_list refs pargs targs else
      if is_sibling (t, LENGTH targs) siblings then PMatchFailure else PTypeFailure
  | .Cons none pargs, .Term none targs => pmatch_list refs pargs targs
  | .Ref p, .RefPtr r =>
      match FLOOKUP refs r with
      | none => PTypeFailure
      | some v => pmatch refs p v
  | .Or p1 p2, t =>
      match pmatch refs p1 t with
      | .PMatchSuccess =>
          match pmatch refs p2 t with
          | .PTypeFailure => PTypeFailure
          | _ => PMatchSuccess
      | .PMatchFailure => pmatch refs p2 t
      | .PTypeFailure => PTypeFailure
  | _, _ => PTypeFailure

def pmatch_list (refs : fmap Nat term) : List pat → List term → pmatchResult
  | [], [] => PMatchSuccess
  | [], _ => PTypeFailure
  | _, [] => PTypeFailure
  | p :: ps, t :: ts =>
      match pmatch refs p t with
      | .PMatchSuccess => pmatch_list refs ps ts
      | .PMatchFailure =>
          match pmatch_list refs ps ts with
          | .PTypeFailure => PTypeFailure
          | _ => PMatchFailure
      | .PTypeFailure => PTypeFailure
end

/- HOL4: (match refs [] v = SOME MatchFailure) /\
  (match refs ((p,e)::rows) v =
    case pmatch refs p v of
       PMatchSuccess =>
         (case match refs rows v of
           NONE => NONE
         | SOME _ => SOME (MatchSuccess e))
     | PMatchFailure => match refs rows v
     | PTypeFailure => NONE) -/
def «match» (refs : fmap Nat term) : List (pat × Nat) → term → Option matchResult
  | [], _ => some MatchFailure
  | (p, e) :: rows, v =>
      match pmatch refs p v with
      | .PMatchSuccess =>
          match «match» refs rows v with
          | none => none
          | some _ => some (MatchSuccess e)
      | .PMatchFailure => «match» refs rows v
      | .PTypeFailure => none

/- HOL4: dt_test (TagLenEq t l) (Term (SOME c) args) =
    SOME (t = c /\ l = LENGTH args) /\
  dt_test (LitEq l1) (Litv l2) =
    (if lit_same_type l1 l2 then SOME (l1 = l2) else NONE) /\
  dt_test _ _ = NONE -/
def dt_test : dTest → term → Option Prop
  | .TagLenEq t l, .Term (some c) args => some (t = c ∧ l = LENGTH args)
  | .LitEq l1, .Litv l2 => if semanticPrimitives.lit_same_type l1 l2 then some (l1 = l2) else none
  | _, _ => none

/- HOL4: (app_pos refs EmptyPos v = SOME v) /\
  (app_pos refs (Pos 0 pos) (RefPtr r) =
     case FLOOKUP refs r of
     | NONE => NONE
     | SOME v => app_pos refs pos v) /\
  (app_pos refs (Pos 0 pos) (Term c (x::xs)) = app_pos refs pos x) /\
  (app_pos refs (Pos (SUC n) pos) (Term c (x::xs)) =
    app_pos refs (Pos n pos) (Term c xs)) /\
  (app_pos refs (Pos _ _) _ = NONE) -/
def app_pos (refs : fmap Nat term) : position → term → Option term
  | .EmptyPos, v => some v
  | .Pos 0 pos, .RefPtr r =>
      match FLOOKUP refs r with
      | none => none
      | some v => app_pos refs pos v
  | .Pos 0 pos, .Term _ (x :: _) => app_pos refs pos x
  | .Pos (n + 1) pos, .Term c (_ :: xs) => app_pos refs (.Pos n pos) (.Term c xs)
  | .Pos _ _, _ => none
termination_by p => sizeOf p

/- HOL4: (dt_eval_guard refs v True =
     SOME T) /\
  (dt_eval_guard refs v (PosTest pos test) =
     case app_pos refs pos v of
     | NONE => NONE
     | SOME x => dt_test test x) /\
  (dt_eval_guard refs v (Not g) =
     case dt_eval_guard refs v g of
     | NONE => NONE
     | SOME b => SOME (~b)) /\
  (dt_eval_guard refs v (Conj g1 g2) =
     case dt_eval_guard refs v g1 of
     | NONE => NONE
     | SOME T => dt_eval_guard refs v g2
     | SOME F => SOME F) /\
  (dt_eval_guard refs v (Disj g1 g2) =
     case dt_eval_guard refs v g1 of
     | NONE => NONE
     | SOME T => SOME T
     | SOME F => dt_eval_guard refs v g2) -/
def dt_eval_guard (refs : fmap Nat term) (v : term) : dGuard → Option Prop
  | .True => some _root_.True
  | .PosTest pos test =>
      match app_pos refs pos v with
      | none => none
      | some x => dt_test test x
  | .Not g =>
      match dt_eval_guard refs v g with
      | none => none
      | some b => some (¬ b)
  | .Conj g1 g2 =>
      match dt_eval_guard refs v g1 with
      | none => none
      | some b => if b then dt_eval_guard refs v g2 else some False
  | .Disj g1 g2 =>
      match dt_eval_guard refs v g1 with
      | none => none
      | some b => if b then some _root_.True else dt_eval_guard refs v g2

/- HOL4: (dt_eval refs _ (Leaf k) = SOME (MatchSuccess k)) /\
  (dt_eval refs _ Fail = SOME (MatchFailure)) /\
  (dt_eval refs _ TypeFail = NONE) /\
  (dt_eval refs v (If guard dt1 dt2) =
     case dt_eval_guard refs v guard of
     | NONE => NONE
     | SOME b => dt_eval refs v (if b then dt1 else dt2)) -/
def dt_eval (refs : fmap Nat term) (v : term) : dTree → Option matchResult
  | .Leaf k => some (MatchSuccess k)
  | .Fail => some MatchFailure
  | .TypeFail => none
  | .If guard dt1 dt2 =>
      match dt_eval_guard refs v guard with
      | none => none
      | some b => if b then dt_eval refs v dt1 else dt_eval refs v dt2

end pattern_semantics
