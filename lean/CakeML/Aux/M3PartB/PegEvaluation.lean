import CakeML.Compiler.Parsing.CmlPEG

noncomputable section
namespace Aux.M3PartB
open HOL peg grammar gram cmlPEG tokens location

abbrev Parser := pegsym token MMLnonT (List mlptree) HOL.string
abbrev Fringe := List (symbol token MMLnonT × locs)
abbrev Forest := List mlptree
abbrev tagged (i : List (token × locs)) := MAP (PAIR_MAP TK I) i

def TreeResult (n : gram.NT) (ts : Forest) (w : Fringe) :=
  ∃ t, ts = [t] ∧ ptree_head t = grammar.NT n ∧ valid_lptree cmlG t ∧ real_fringe t = w

inductive Repeated (P : Forest → Fringe → Prop) : List Forest → Fringe → Prop where
  | nil : Repeated P [] []
  | cons : P t a → Repeated P ts b → Repeated P (t :: ts) (a ++ b)

-- Interpret a rule body with nonterminal calls replaced by their tree specification.
def produces : Parser → Forest → Fringe → Prop
  | .empty v, ts, w => ts = v ∧ w = []
  | .any f, ts, w => ∃ t l, ts = f (t,l) ∧ w = [(TK t,l)]
  | .tok p f, ts, w => ∃ t l, p t ∧ ts = f (t,l) ∧ w = [(TK t,l)]
  | .nt n f, ts, w => ∃ t, ptree_head t = grammar.NT n ∧ valid_lptree cmlG t ∧
                              ts = f [t] ∧ w = real_fringe t
  | .seq a b f, ts, w => ∃ x u y v, produces a x u ∧ produces b y v ∧ ts = f x y ∧ w = u ++ v
  | .choice a b f, ts, w => (∃ x, produces a x w ∧ ts = f (.inl x)) ∨
                             (∃ y, produces b y w ∧ ts = f (.inr y))
  | .rpt p f, ts, w => ∃ vs, Repeated (produces p) vs w ∧ ts = f vs
  | .not e c, ts, w => (∀ v, e ≠ .empty v) ∧ ts = c ∧ w = []
  | .error _, _, _ => False

def Checks (p : Parser) (Q : Forest → Fringe → Prop) :=
  ∀ ts w, produces p ts w → Q ts w

theorem evalProduces
    (rules : ∀ n e, FLOOKUP cmlPEG.rules n = some e → Checks e (TreeResult n))
    (p r) (h : peg_eval cmlPEG p r) :
    match r with
    | .Failure .. => True
    | .Success j ts _ => ∃ w, produces p.2 ts w ∧ tagged p.1 = w ++ tagged j := by
  induction h using peg_eval.rec
    (motive_2 := fun p r _ => ∃ w, Repeated (produces p.2) r.2.1 w ∧ tagged p.1 = w ++ tagged r.1)
  case empty => exact ⟨[], ⟨rfl,rfl⟩, rfl⟩
  case nt n s f e r lookup _ ih =>
    cases r with
    | Failure => trivial
    | Success j ts o =>
      obtain ⟨w,hw,eq⟩ := ih
      obtain ⟨t,rfl,head,valid,rfl⟩ := rules _ _ lookup _ _ hw
      exact ⟨_,⟨t,head,valid,rfl,rfl⟩,eq⟩
  case any_success => exact ⟨_,⟨_,_,rfl,rfl⟩,rfl⟩
  case tok_success h => exact ⟨_,⟨_,_,h,rfl,rfl⟩,rfl⟩
  case not_success he hf ih =>
    refine ⟨[],⟨?_,rfl,rfl⟩,rfl⟩
    rintro v rfl
    cases he
    exact hf.elim
  case seq_success ih₁ ih₂ =>
    obtain ⟨a,ha,ea⟩ := ih₁
    obtain ⟨b,hb,eb⟩ := ih₂
    exact ⟨_,⟨_,_,_,_,ha,hb,rfl,rfl⟩,ea.trans (by rw [eb, List.append_assoc])⟩
  case choice_success1 ih =>
    obtain ⟨w,h,e⟩ := ih
    exact ⟨_,Or.inl ⟨_,h,rfl⟩,e⟩
  case choice_success2 ih =>
    obtain ⟨w,h,e⟩ := ih
    exact ⟨_,Or.inr ⟨_,h,rfl⟩,e⟩
  case rpt ih =>
    obtain ⟨w,h,e⟩ := ih
    exact ⟨_,⟨_,h,rfl⟩,e⟩
  case nil => exact ⟨[],.nil,rfl⟩
  case cons ih₁ ih₂ =>
    obtain ⟨a,ha,ea⟩ := ih₁
    obtain ⟨b,hb,eb⟩ := ih₂
    exact ⟨_,.cons ha hb,ea.trans (by rw [eb, List.append_assoc])⟩
  all_goals trivial

theorem checksEmpty (x Q) : Checks (.empty x) Q ↔ Q x [] := by
  simp [Checks,produces]

theorem checksToken (P f Q) : Checks (.tok P f) Q ↔ ∀ t l, P t → Q (f (t,l)) [(TK t,l)] := by
  unfold Checks
  simp only [produces]
  grind

theorem checksNT (n f Q) : Checks (.nt n f) Q ↔
    ∀ t, ptree_head t = grammar.NT n → valid_lptree cmlG t → Q (f [t]) (real_fringe t) := by
  unfold Checks
  simp only [produces]
  grind

theorem checksSeq (a b f Q) : Checks (.seq a b f) Q ↔
    Checks a (fun x u => Checks b (fun y v => Q (f x y) (u ++ v))) := by
  unfold Checks
  simp only [produces]
  grind

theorem checksChoice (a b f Q) : Checks (.choice a b f) Q ↔
    Checks a (fun x => Q (f (.inl x))) ∧ Checks b (fun y => Q (f (.inr y))) := by
  unfold Checks
  simp only [produces]
  grind

theorem checksRpt (a f Q) : Checks (.rpt a f) Q ↔ ∀ vs w, Repeated (produces a) vs w → Q (f vs) w := by
  unfold Checks
  simp only [produces]
  grind

theorem checksNoChoice (Q) : Checks (cmlPEG.choicel []) Q := by
  rintro _ _ ⟨h,_,_⟩
  exact (h [] rfl).elim

end Aux.M3PartB
