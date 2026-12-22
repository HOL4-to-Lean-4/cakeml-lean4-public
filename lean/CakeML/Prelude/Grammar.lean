/-
  HOL4 example theory grammar (examples/formal-languages/context-free/grammarScript.sml).
  Everything is in namespace `grammar`. Ancestors: list pred_set finite_map location relation.
  Note: `grammar.symbol` (TOK/NT) is a different type from `lexer_fun.symbol`, and
  `grammar.destTOK` (on pairs) is a different constant from `tokenUtils.destTOK`.
-/
import CakeML.Prelude.Location
import CakeML.Prelude.FiniteMap
open Classical

noncomputable section

namespace grammar
open HOL location

/- HOL4: val _ = type_abbrev("inf", ``:'a + num``) -/
abbrev inf (α : Type) : Type := Sum α Nat

/- HOL4: Datatype: symbol = TOK 'a | NT ('b inf) -/
inductive symbol (α β : Type) where
  | TOK : α → symbol α β
  | NT : inf β → symbol α β
  deriving Inhabited

export symbol (TOK NT)

/- HOL4: Definition isTOK_def[simp]:
  (isTOK (TOK tok) = T) ∧ (isTOK (NT n) = F) -/
def isTOK {α β : Type} : symbol α β → Prop
  | TOK _ => True
  | NT _ => False

/- HOL4: Definition destTOK_def[simp]:
  (destTOK (TOK tk, _) = SOME tk) ∧
  (destTOK _ = NONE) -/
def destTOK {α β γ : Type} : symbol α β × γ → Option α
  | (TOK tk, _) => some tk
  | _ => none

/- HOL4: Datatype:
  grammar = <|
   start : 'b inf;
   rules : 'b inf |-> ('a,'b)symbol list set
  |> -/
structure grammar (α β : Type) where
  start : inf β
  rules : fmap (inf β) (set (List (symbol α β)))

instance {α β : Type} : Nonempty (grammar α β) := ⟨⟨Sum.inr 0, FEMPTY⟩⟩

/- HOL4: Datatype:
  parsetree = Lf (('a,'b) symbol # 'locs)
            | Nd ('b inf # 'locs) (parsetree list) -/
inductive parsetree (α β γ : Type) where
  | Lf : symbol α β × γ → parsetree α β γ
  | Nd : inf β × γ → List (parsetree α β γ) → parsetree α β γ

export parsetree (Lf Nd)

instance {α β γ : Type} [Inhabited α] [Inhabited γ] : Inhabited (parsetree α β γ) :=
  ⟨Lf (default, default)⟩

/- HOL4: Definition ptree_loc_def:
  ptree_loc (Lf(_,l)) = l ∧
  ptree_loc (Nd(_,l) _) = l -/
def ptree_loc {α β γ : Type} : parsetree α β γ → γ
  | Lf (_, l) => l
  | Nd (_, l) _ => l

/- HOL4: Definition ptree_list_loc_def:
  ptree_list_loc l = merge_list_locs (MAP ptree_loc l) -/
def ptree_list_loc {α β : Type} (l : List (parsetree α β locs)) : locs :=
  merge_list_locs (MAP ptree_loc l)

/- HOL4: Definition ptree_head_def[simp]:
  (ptree_head (Lf (tok,l)) = tok) ∧
  (ptree_head (Nd (nt,l) children) = NT nt) -/
def ptree_head {α β γ : Type} : parsetree α β γ → symbol α β
  | Lf (tok, _) => tok
  | Nd (nt, _) _ => NT nt

/- HOL4: Definition valid_ptree_def[simp,nocompute]:
  (valid_ptree G (Lf _) ⇔ T) ∧
  (valid_ptree G (Nd (nt,l) children) ⇔
    nt ∈ FDOM G.rules ∧ MAP ptree_head children ∈ G.rules ' nt ∧
    ∀pt. pt ∈ set children ⇒ valid_ptree G pt) -/
def valid_ptree {α β γ : Type} (G : grammar α β) : parsetree α β γ → Prop
  | Lf _ => True
  | Nd (nt, _) children =>
    IN nt (FDOM G.rules) ∧ IN (MAP ptree_head children) (FAPPLY G.rules nt) ∧
    ∀ pt (_ : pt ∈ children), valid_ptree G pt
termination_by pt => sizeOf pt
decreasing_by
  have := List.sizeOf_lt_of_mem ‹pt ∈ children›
  simp_wf; omega

/- HOL4: Definition ptree_fringe_def:
  (ptree_fringe (Lf (t,_)) = [t]) ∧
  (ptree_fringe (Nd _ children) = FLAT (MAP ptree_fringe children)) -/
def ptree_fringe {α β γ : Type} : parsetree α β γ → List (symbol α β)
  | Lf (t, _) => [t]
  | Nd _ children => FLAT (MAP ptree_fringe children)
termination_by pt => sizeOf pt
decreasing_by hol_decr

/- HOL4: Definition complete_ptree_def:
  complete_ptree G pt ⇔
    valid_ptree G pt ∧ ptree_head pt = NT G.start ∧
    ∀t. t ∈ set (ptree_fringe pt) ⇒ isTOK t -/
def complete_ptree {α β γ : Type} (G : grammar α β) (pt : parsetree α β γ) : Prop :=
  valid_ptree G pt ∧ ptree_head pt = NT G.start ∧
  ∀ t, IN t (LIST_TO_SET (ptree_fringe pt)) → isTOK t

/- HOL4: Type lfptree = “:(α,β,one) parsetree” -/
abbrev lfptree (α β : Type) : Type := parsetree α β Unit

/- HOL4: Definition real_fringe_def[simp]:
  (real_fringe (Lf t) = [t]) ∧
  (real_fringe (Nd n ptl) = FLAT (MAP real_fringe ptl)) -/
def real_fringe {α β γ : Type} : parsetree α β γ → List (symbol α β × γ)
  | Lf t => [t]
  | Nd _ ptl => FLAT (MAP real_fringe ptl)
termination_by pt => sizeOf pt
decreasing_by hol_decr

/- HOL4: Definition valid_locs_def[simp]:
  (valid_locs (Lf _) ⇔ T) ∧
  (valid_locs (Nd (_, l) children) ⇔
     l = merge_list_locs (MAP ptree_loc children) ∧
     ∀pt. MEM pt children ⇒ valid_locs pt) -/
def valid_locs {α β : Type} : parsetree α β locs → Prop
  | Lf _ => True
  | Nd (_, l) children =>
    l = merge_list_locs (MAP ptree_loc children) ∧
    ∀ pt (_ : pt ∈ children), valid_locs pt
termination_by pt => sizeOf pt
decreasing_by
  have := List.sizeOf_lt_of_mem ‹pt ∈ children›
  simp_wf; omega

/- HOL4: Definition valid_lptree_def:
  valid_lptree G pt ⇔ valid_locs pt ∧ valid_ptree G pt -/
def valid_lptree {α β : Type} (G : grammar α β) (pt : parsetree α β locs) : Prop :=
  valid_locs pt ∧ valid_ptree G pt

/- HOL4: Definition language_def:
  language G =
   { ts |
     ∃pt:(α,β)lfptree. complete_ptree G pt ∧ ptree_fringe pt = MAP TOK ts } -/
def language {α β : Type} (G : grammar α β) : set (List α) :=
  fun ts => ∃ pt : lfptree α β, complete_ptree G pt ∧ ptree_fringe pt = MAP TOK ts

/- HOL4: Definition derive_def:
  derive G sf1 sf2 ⇔
    ∃p sym rhs s. sf1 = p ++ [NT sym] ++ s ∧ sf2 = p ++ rhs ++ s ∧
                  sym ∈ FDOM G.rules ∧ rhs ∈ G.rules ' sym -/
def derive {α β : Type} (G : grammar α β) (sf1 sf2 : List (symbol α β)) : Prop :=
  ∃ p sym rhs s, sf1 = p ++ [NT sym] ++ s ∧ sf2 = p ++ rhs ++ s ∧
    IN sym (FDOM G.rules) ∧ IN rhs (FAPPLY G.rules sym)

/- HOL4: Overload derives = “λG. RTC (derive G)” -/
abbrev derives {α β : Type} (G : grammar α β) : List (symbol α β) → List (symbol α β) → Prop :=
  RTC (derive G)

end grammar

end
