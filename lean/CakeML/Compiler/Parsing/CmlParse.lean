import CakeML.Compiler.Parsing.CmlPEG
import CakeML.Semantics.CmlPtreeConversion
import CakeML.Prelude.PegExec

noncomputable section
open Classical
namespace cmlParse
open HOL peg pegexec location gram tokens cmlPEG cmlPtreeConversion

/- HOL4: Overload cmlpegexec = ``λn t. peg_exec cmlPEG (pnt n) t [] NONE [] done failed`` -/
abbrev Input := List (token × locs)
abbrev cmlpegexec (n : MMLnonT) (ts : Input) := peg_exec cmlPEG.cmlPEG (pnt n) ts [] none [] done failed

/- HOL4: Definition destResult_def:
  destResult (Result (Success [] x eo)) = Success [] x eo ∧
  destResult (Result (Success ((_,l)::_) _ _)) =
  Failure l "Expected to be at EOF" ∧
  destResult (Result (Failure fl fe)) = Failure fl fe ∧
  destResult _ = Failure unknown_loc "Something catastrophic happened"
End -/
def destResult {α β γ δ : Type} : evalcase α β γ string →
    pegresult (List δ) γ string
  | .Result (.Success [] x eo) => .Success [] x eo
  | .Result (.Success ((_,l)::_) _ _) => .Failure l (HOL.lit "Expected to be at EOF")
  | .Result (.Failure fl fe) => .Failure fl fe
  | _ => .Failure unknown_loc (HOL.lit "Something catastrophic happened")

/- HOL4: Type M[local,pp] = “:(token # location$locs) list -> ((token # location$locs) list, α, string) pegresult” -/
abbrev M (α : Type) := Input → pegresult Input α string

/- HOL4: Definition pegresult_bind_def:
  pegresult_bind (f:α M) (g:α -> β M) : β M =
  λtoks.
    case f toks of
      Success toks' x eo => g x toks'
    | Failure fl fe => Failure fl fe
End -/
def pegresult_bind {α β : Type} (f : M α) (g : α → M β) : M β := fun ts =>
  match f ts with
  | .Success ts' x _ => g x ts'
  | .Failure fl fe => .Failure fl fe

/- HOL4: Definition pegresult_choice_def:
  pegresult_choice (f : α M) (g : α M) : α M =
  λtoks.
    case f toks of
      Success toks' x eo => Success toks' x eo
    | _ => g toks
End -/
def pegresult_choice {α : Type} (f g : M α) : M α := fun ts =>
  match f ts with
  | .Success ts' x eo => .Success ts' x eo
  | _ => g ts

/- HOL4: Definition toks_to_loc_def:
  toks_to_loc [] = unknown_loc ∧
  toks_to_loc ((h,L) :: _ ) = L
End -/
def toks_to_loc {α : Type} : List (α × locs) → locs
  | [] => unknown_loc
  | (_,l)::_ => l

/- HOL4: Definition pegresult_guard_def:
  pegresult_guard b : unit M =
  λtoks. if b then Success toks () NONE
         else Failure (toks_to_loc toks) "Assert failure"
End -/
def pegresult_guard (b : Prop) : M Unit := fun ts =>
  if b then .Success ts () none else .Failure (toks_to_loc ts) (HOL.lit "Assert failure")

/- HOL4: Definition optlift_def:
  optlift NONE : α M = (λtoks. Failure (toks_to_loc toks) "Option = NONE") ∧
  optlift (SOME a) = λtoks. Success toks a NONE
End -/
def optlift {α : Type} : Option α → M α
  | none => fun ts => .Failure (toks_to_loc ts) (HOL.lit "Option = NONE")
  | some x => fun ts => .Success ts x none

/- HOL4: Definition cmlParseExpr_def:
  cmlParseExpr = do
    pts <- destResult o cmlpegexec nE;
    pt <- optlift $ oHD pts;
    ast <- optlift $ ptree_Expr nE pt;
    return ast
  od
End -/
def cmlParseExpr : M ast.exp :=
  pegresult_bind (destResult ∘ cmlpegexec nE) fun pts =>
  pegresult_bind (optlift (oHD pts)) fun pt => optlift (ptree_Expr nE pt)

/- HOL4: Definition cml_parse_nTopLevelDecs_def:
  cml_parse_nTopLevelDecs toks =
  destResult (cmlpegexec nTopLevelDecs toks)
End -/
def cml_parse_nTopLevelDecs {δ : Type} (ts : Input) :=
  destResult (δ := δ) (cmlpegexec nTopLevelDecs ts)

/- HOL4: Definition parse_prog_def:
  parse_prog =
    do
      pts <- cml_parse_nTopLevelDecs;
      pt <- optlift $ oHD pts;
      optlift $ ptree_TopLevelDecs pt;
    od
End -/
def parse_prog : M (List ast.dec) :=
  pegresult_bind cml_parse_nTopLevelDecs fun pts =>
  pegresult_bind (optlift (oHD pts)) fun pt => optlift (ptree_TopLevelDecs pt)

end cmlParse
