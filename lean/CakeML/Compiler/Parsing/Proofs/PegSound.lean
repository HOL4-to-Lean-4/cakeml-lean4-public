import CakeML.Compiler.Parsing.CmlPEG
import CakeML.Semantics.Proofs.GramProps
import CakeML.Aux.M3PartB.PegRules

noncomputable section
open Classical

namespace Aux.M3PartB

theorem pegDeterm {α β γ ε : Type} (G : peg.peg α β γ ε) (p) (r)
    (h : peg.peg_eval G p r) : ∀ r', peg.peg_eval G p r' → r = r' := by
  induction h using peg.peg_eval.rec
    (motive_2 := fun p r _ => ∀ r', peg.peg_eval_list G p r' → r = r') <;>
    (first | intro r' h' | rename_i r' h') <;> cases h' <;>
    grind [peg.isFailure, peg.isSuccess, cases peg.pegresult]

theorem pegMapEval {α β γ ε : Type} (G : peg.peg α β (List γ) ε) (i p f x) :
    peg.peg_eval G (i, cmlPEG.pegf p f) x ↔
      (∃ l e, peg.peg_eval G (i,p) (.Failure l e) ∧ x = .Failure l e) ∨
      ∃ j v o, peg.peg_eval G (i,p) (.Success j v o) ∧ x = .Success j (f v) none := by
  constructor
  · intro h
    cases h with
    | seq_fail1 h => exact Or.inl ⟨_,_,h,rfl⟩
    | seq_fail2 _ h => cases h
    | seq_success h he => cases he; exact Or.inr ⟨_,_,_,h,rfl⟩
  · rintro (⟨_,_,h,rfl⟩ | ⟨_,_,_,h,rfl⟩)
    · exact .seq_fail1 h
    · exact .seq_success h .empty

theorem seqEval {α β γ ε : Type} (G : peg.peg α β γ ε) (i a b f x) :
    peg.peg_eval G (i, peg.seq a b f) x ↔
      (∃ l e, peg.peg_eval G (i,a) (.Failure l e) ∧ x = .Failure l e) ∨
      (∃ j v o l e, peg.peg_eval G (i,a) (.Success j v o) ∧
        peg.peg_eval G (j,b) (.Failure l e) ∧ x = .Failure l e) ∨
      ∃ j v o k w q, peg.peg_eval G (i,a) (.Success j v o) ∧
        peg.peg_eval G (j,b) (.Success k w q) ∧ x = .Success k (f v w) q := by
  constructor
  · intro h
    cases h with
    | seq_fail1 h => exact Or.inl ⟨_,_,h,rfl⟩
    | seq_fail2 h h' => exact Or.inr (Or.inl ⟨_,_,_,_,_,h,h',rfl⟩)
    | seq_success h h' => exact Or.inr (Or.inr ⟨_,_,_,_,_,_,h,h',rfl⟩)
  · rintro (⟨_,_,h,rfl⟩ | ⟨_,_,_,_,_,h,h',rfl⟩ | ⟨_,_,_,_,_,_,h,h',rfl⟩)
    · exact .seq_fail1 h
    · exact .seq_fail2 h h'
    · exact .seq_success h h'

open peg

def rejects (G : peg.peg α β (List γ) ε) (i) (p) :=
  ∀ j v o, ¬ peg_eval G (i,p) (Success j v o)

theorem rejectsNt {G : peg.peg α β (List γ) ε} {i n f p}
    (rule : HOL.FAPPLY G.rules n = p) (h : rejects G i p) : rejects G i (.nt n f) := by
  intro j v o he
  generalize hr : Success j v o = res at he
  cases he with
  | nt hl hp =>
    have heq := (Aux.FAPPLY_of_look _ _ _ hl).symm.trans rule
    rw [← heq] at h
    rename_i r
    cases r <;> simp [resultmap] at hr
    exact h _ _ _ hp

theorem rejectsSeq {G : peg.peg α β (List γ) ε} {i a b f}
    (h : rejects G i a) : rejects G i (.seq a b f) := by
  intro j v o he
  cases he with | seq_success ha _ => exact h _ _ _ ha

theorem rejectsSeqList {G : peg.peg α β (List γ) ε} {i a bs f}
    (h : rejects G i a) : rejects G i (cmlPEG.seql (a :: bs) f) :=
  rejectsSeq (rejectsSeq h)

theorem rejectsChoice {G : peg.peg α β (List γ) ε} {i a bs}
    (ha : rejects G i a) (hb : rejects G i (cmlPEG.choicel bs)) :
    rejects G i (cmlPEG.choicel (a :: bs)) := by
  intro j v o he
  generalize hr : Success j v o = res at he
  cases he with
  | choice_success1 hh => exact ha _ _ _ hh
  | choice_success2 _ hh => exact hb _ _ _ hh
  | choice_fail => contradiction

theorem rejectsNil {G : peg.peg α β (List γ) ε} {i} : rejects G i (cmlPEG.choicel []) := by
  intro j v o he
  cases he with | not_success hh hf => cases hh; contradiction

theorem rejectsTok {G : peg.peg α β (List γ) ε} {tk i P f} (h : ¬ P tk.1) :
    rejects G (tk :: i) (.tok P f) := by
  intro j v o he
  cases he with | tok_success hp => exact h hp

end Aux.M3PartB

namespace pegSound
open HOL peg gram grammar cmlPEG tokens location

/- HOL4: choicel = cmlPEG$choicel -/
abbrev choicel {α β γ ε : Type} := @cmlPEG.choicel α β γ ε

/- HOL4: (pegsym_to_sym (tok P f) = if f = mktokLf then { TK t | P t } else ∅) ∧
  pegsym_to_sym (nt N f) = { NT N } ∧ pegsym_to_sym _ = {} -/
def pegsym_to_sym : pegsym token MMLnonT (List mlptree) ε → set (symbol token MMLnonT)
  | .tok p f => if f = mktokLf then IMAGE TK p else EMPTY
  | .nt n _ => INSERT (grammar.NT n) EMPTY
  | _ => EMPTY

/- HOL4: Success i r opt ≠ if P then Failure fl1 fe1 else Failure fl2 fe2 -/
theorem Success_COND_Failure {α β ε : Type} :
    ∀ (i : α) (r : β) opt (P : Prop) fl1 (fe1 : ε) fl2 fe2, peg.Success i r opt ≠ (if P then peg.Failure fl1 fe1 else peg.Failure fl2 fe2) := by
  intro i r o P l e l' e'
  by_cases h : P <;> simp [h]

/- HOL4: peg_eval G (i0, choicel []) x ⇔ x = Failure (sloc i0) G.notFAIL -/
theorem peg_eval_choicel_NIL {α β γ ε : Type} :
    ∀ (G : peg.peg α β (List γ) ε) i0 x, peg.peg_eval G (i0, pegSound.choicel []) x
    ↔ x = peg.Failure (peg.sloc i0) G.notFAIL := by
  intro G i x
  constructor
  · intro h
    cases h with
    | not_failure he _ => cases he; rfl
    | not_success he hf => cases he; contradiction
  · rintro rfl
    exact .not_failure .empty trivial

/- HOL4: (∃i' r eopt. peg_eval G (i,e) (Success i' r eopt))  ⇒
  ¬peg_eval G (i,e) (Failure fl fe) -/
theorem peg_TF {α β γ ε : Type} :
    ∀ (G : peg.peg α β γ ε) i e fl fe, (∃ i' r eopt, peg.peg_eval G (i, e) (peg.Success i' r eopt))
    → ¬ peg.peg_eval G (i, e) (peg.Failure fl fe) := by
  rintro G i e fl fe ⟨_,_,_,hs⟩ hf
  cases Aux.M3PartB.pegDeterm G _ _ hs _ hf

/- HOL4: (∃fl fe. peg_eval G (i,e) (Failure fl fe)) ⇒
  ¬peg_eval G (i,e) (Success i' r eopt) -/
theorem peg_FT {α β γ ε : Type} :
    ∀ (G : peg.peg α β γ ε) i e i' r eopt, (∃ fl fe, peg.peg_eval G (i, e) (peg.Failure fl fe))
    → ¬ peg.peg_eval G (i, e) (peg.Success i' r eopt) := by
  rintro G i e i' r eo ⟨fl,fe,h⟩ hs
  exact peg_TF G i e fl fe ⟨i',r,eo,hs⟩ h

/- HOL4: ∀x. peg_eval G (i0, choicel (h::t)) x ⇔
        (∃i r eopt.
           peg_eval G (i0, h) (Success i r eopt) ∧ x = Success i r eopt) ∨
        (∃res2 fl1 fe1 i r eopt fl2 fe2.
           peg_eval G (i0,h) (Failure fl1 fe1) ∧
           peg_eval G (i0,choicel t) res2 ∧
           (res2 = Success i r eopt ∧
            x = Success i r (optmax MAXerr (SOME (fl1,fe1)) eopt) ∨
            res2 = Failure fl2 fe2 ∧
            x = UNCURRY Failure (MAXerr (fl1, fe1) (fl2,fe2)))) -/
theorem peg_eval_choicel_CONS {α β γ ε : Type} :
    ∀ (G : peg.peg α β (List γ) ε) i0 h t, ∀ x, peg.peg_eval G (i0, pegSound.choicel (h :: t)) x
    ↔ (∃ i r eopt, peg.peg_eval G (i0, h) (peg.Success i r eopt) ∧ x = peg.Success i r eopt)
    ∨ (∃ res2 fl1 fe1 i r eopt fl2 fe2, peg.peg_eval G (i0, h) (peg.Failure fl1 fe1)
    ∧ peg.peg_eval G (i0, pegSound.choicel t) res2 ∧ (res2 = peg.Success i r eopt
    ∧ x = peg.Success i r (peg.optmax peg.MAXerr (Option.some (fl1, fe1)) eopt) ∨ res2 = peg.Failure fl2 fe2
    ∧ x = HOL.UNCURRY peg.Failure (peg.MAXerr (fl1, fe1) (fl2, fe2)))) := by
  intro G i h t x
  constructor
  · intro hx
    cases hx with
    | choice_success1 hh => exact Or.inl ⟨_,_,_,hh,rfl⟩
    | choice_success2 hh ht => exact Or.inr ⟨_,_,_,_,_,_,peg.sloc i,G.notFAIL,hh,ht,Or.inl ⟨rfl,rfl⟩⟩
    | choice_fail hh ht => exact Or.inr ⟨_,_,_,[],[],none,_,_,hh,ht,Or.inr ⟨rfl,rfl⟩⟩
  · rintro (⟨_,_,_,hh,rfl⟩ | ⟨_,_,_,_,_,_,_,_,hh,ht,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · exact .choice_success1 hh
    · exact .choice_success2 hh ht
    · exact .choice_fail hh ht

/- HOL4: peg_eval G (i0, seql [] f) x ⇔ x = Success i0 (f []) NONE -/
theorem peg_eval_seql_NIL {α β γ ε : Type} :
    ∀ (G : peg.peg α β (List γ) ε) i0 f x, peg.peg_eval G (i0, cmlPEG.seql [] f) x
    ↔ x = peg.Success i0 (f []) Option.none := by
  intro G i f x
  constructor
  · intro h
    cases h with
    | seq_fail1 h => cases h
    | seq_fail2 h h' => cases h'
    | seq_success h h' => cases h; cases h'; rfl
  · rintro rfl
    exact .seq_success .empty .empty

/- HOL4: ∀x. peg_eval G (i0, try s) x ⇔
        (∃fl fe. peg_eval G (i0, s) (Failure fl fe) ∧
                 x = Success i0 [] (optmax MAXerr (SOME (fl,fe)) NONE)) ∨
        ∃i r eo. peg_eval G (i0, s) (Success i r eo) ∧ x = Success i r eo -/
theorem peg_eval_try {α β γ ε : Type} :
    ∀ (G : peg.peg α β (List γ) ε) i0 s, ∀ x, peg.peg_eval G (i0, cmlPEG.«try» s) x
    ↔ (∃ fl fe, peg.peg_eval G (i0, s) (peg.Failure fl fe)
    ∧ x = peg.Success i0 [] (peg.optmax peg.MAXerr (Option.some (fl, fe)) Option.none))
    ∨ (∃ i r eo, peg.peg_eval G (i0, s) (peg.Success i r eo) ∧ x = peg.Success i r eo) := by
  intro G i s x
  constructor
  · intro h
    cases h with
    | choice_success1 h => exact Or.inr ⟨_,_,_,h,rfl⟩
    | choice_success2 h h' =>
      cases h' with
      | choice_success1 he => cases he; exact Or.inl ⟨_,_,h,rfl⟩
      | choice_success2 he _ => cases he
    | choice_fail h h' => cases h' with | choice_fail he _ => cases he
  · rintro (⟨_,_,h,rfl⟩ | ⟨_,_,_,h,rfl⟩)
    · exact .choice_success2 h (.choice_success1 .empty)
    · exact .choice_success1 h

/- HOL4: ∀x. peg_eval G (i0, seql (h::t) f) x ⇔
        (∃fl fe. peg_eval G (i0, h) (Failure fl fe) ∧ x = Failure fl fe) ∨
        (∃rh i1 fl fe eopt.
           peg_eval G (i0,h) (Success i1 rh eopt) ∧
           peg_eval G (i1, seql t I) (Failure fl fe) ∧ x = Failure fl fe) ∨
        (∃rh i1 i rt eopt1 eopt2.
           peg_eval G (i0, h) (Success i1 rh eopt1) ∧
           peg_eval G (i1, seql t I) (Success i rt eopt2) ∧
           x = Success i (f(rh ++ rt)) eopt2) -/
theorem peg_eval_seql_CONS {α β γ ε : Type} :
    ∀ (G : peg.peg α β (List γ) ε) i0 h t f, ∀ x, peg.peg_eval G (i0, cmlPEG.seql (h :: t) f) x
    ↔ (∃ fl fe, peg.peg_eval G (i0, h) (peg.Failure fl fe) ∧ x = peg.Failure fl fe)
    ∨ (∃ rh i1 fl fe eopt, peg.peg_eval G (i0, h) (peg.Success i1 rh eopt)
    ∧ peg.peg_eval G (i1, cmlPEG.seql t HOL.I) (peg.Failure fl fe) ∧ x = peg.Failure fl fe)
    ∨ (∃ rh i1 i rt eopt1 eopt2, peg.peg_eval G (i0, h) (peg.Success i1 rh eopt1)
    ∧ peg.peg_eval G (i1, cmlPEG.seql t HOL.I) (peg.Success i rt eopt2) ∧ x = peg.Success i (f (rh ++ rt)) eopt2) := by
  intros
  simp only [cmlPEG.seql, List.foldr_cons, Aux.M3PartB.pegMapEval, Aux.M3PartB.seqEval, peg.pegresult.noConfusion, peg.pegresult.Success.injEq, peg.pegresult.Failure.injEq, HOL.I]
  grind

/- HOL4: (peg_eval G (i0,choicel [sym]) (Success i r eo) ⇔ peg_eval G (i0,sym) (Success i r eo)) ∧
  (peg_eval G (i0,choicel [sym]) (Failure fl fe) ⇔
   ∃fl1 fe1.
     peg_eval G (i0,sym) (Failure fl1 fe1) ∧ Failure fl fe = UNCURRY Failure (MAXerr (fl1,fe1) (sloc i0,G.notFAIL))) -/
theorem peg_eval_choicel_SING {α β γ ε : Type} :
    ∀ (G : peg.peg α β (List γ) ε) i0 sym i r eo fl fe, (peg.peg_eval G (i0, pegSound.choicel [sym]) (peg.Success i r eo)
    ↔ peg.peg_eval G (i0, sym) (peg.Success i r eo))
    ∧ (peg.peg_eval G (i0, pegSound.choicel [sym]) ((@peg.Failure (List (α × location.locs)) (List γ) ε) fl fe)
    ↔ (∃ fl1 fe1, peg.peg_eval G (i0, sym) ((@peg.Failure (List (α × location.locs)) (List γ) ε) fl1 fe1)
    ∧ (@peg.Failure (List (α × location.locs)) (List γ) ε) fl fe = HOL.UNCURRY (@peg.Failure (List (α × location.locs)) (List γ) ε) (peg.MAXerr (fl1, fe1) (peg.sloc i0, G.notFAIL)))) := by
  intros
  simp [peg_eval_choicel_CONS, peg_eval_choicel_NIL, HOL.UNCURRY] <;> grind

/- HOL4: ¬peg0 G s ⇒ peg_eval G (i0, s) (Success i r eo) ⇒ LENGTH i < LENGTH i0 -/
theorem not_peg0_LENGTH_decreases {α β γ ε : Type} :
    ∀ (G : peg.peg α β γ ε) s i0 i r eo, ¬ peg.peg0 G s → peg.peg_eval G (i0, s) (peg.Success i r eo)
    → HOL.LENGTH i < HOL.LENGTH i0 := by
  intro G s i₀ i r eo hn he
  let P := fun (p : List (α × locs) × pegsym α β γ ε) (res : pegresult (List (α × locs)) γ ε) => match res with
    | .Failure _ _ => pegfail G p.2
    | .Success j _ _ => (j.length = p.1.length ∧ peg0 G p.2) ∨ (j.length < p.1.length ∧ peggt0 G p.2)
  have aux (p res) (h : peg_eval G p res) : P p res := by
    induction h using peg_eval.rec
      (motive_2 := fun p r _ => (r.1.length = p.1.length ∧ pegfail G p.2) ∨ (r.1.length < p.1.length ∧ peggt0 G p.2)) <;>
      simp_all [P, isFailure, isSuccess, peg.resultmap] <;>
      grind [cases peg.pegresult, peg.resultmap, peg.isSuccess, peg.isFailure, peg0.empty, peg0.nt, peg0.rpt, peg0.seq, peg0.choiceL, peg0.choiceR, peg0.not, peggt0.any, peggt0.tok, peggt0.rpt, peggt0.nt, peggt0.seqL, peggt0.seqR, peggt0.seqBoth, peggt0.choiceL, peggt0.choiceR, pegfail.any, pegfail.tok, pegfail.nt, pegfail.seqL, pegfail.seqR0, pegfail.seqRgt, pegfail.choice, pegfail.not0, pegfail.notGt, pegfail.error]
  rcases aux _ _ he with ⟨_,h⟩ | ⟨h,_⟩
  · exact (hn h).elim
  · exact h

/- HOL4: peg_eval G (i0, tokSymP P) (Success i r eo) ⇔
  ∃h s. FST h = SymbolT s ∧ P s ∧ i0 = h::i ∧ r = mktokLf h ∧ eo = NONE -/
theorem peg_eval_tokSymP {β ε : Type} :
    ∀ (G : peg.peg tokens.token β (List gram.mlptree) ε) i0 P i r eo, peg.peg_eval G (i0, cmlPEG.tokSymP P) (peg.Success i r eo)
    ↔ (∃ h s, Prod.fst h = tokens.SymbolT s ∧ P s ∧ i0 = h :: i ∧ r = cmlPEG.mktokLf h ∧ eo = Option.none) := by
  intro G i0 P i r eo
  constructor
  · intro h
    cases h with
    | tok_success hp =>
      obtain ⟨s,hs,hp⟩ := hp
      refine ⟨_,s,?_,hp,rfl,rfl,rfl⟩
      unfold tokenUtils.destSymbolT at hs
      split at hs <;> simp_all [tokenUtils.destSymbolT]
  · rintro ⟨h,s,ht,hp,rfl,rfl,rfl⟩
    exact .tok_success ⟨s,by simp [ht,tokenUtils.destSymbolT],hp⟩

/- HOL4: ((∀x. P x) ∨ Q ⇔ ∀x. ~P x ⇒ Q) ∧
  ((Q ∨ ∀x. P x) ⇔ ∀x. ~P x ⇒ Q) -/
theorem FADISJ_EQ_IMP' {α : Type} :
    ∀ (P : α → Prop) Q, ((∀ x, P x) ∨ Q ↔ (∀ x, ¬ P x → Q)) ∧ (Q ∨ (∀ x, P x) ↔ (∀ x, ¬ P x → Q)) := by
  intro P Q
  by_cases h : Q <;> simp [h]

/- HOL4: FST tk ≠ DatatypeT ⇒
   ¬peg_eval cmlPEG (tk::i, nt (mkNT nTypeDec) f) (Success i' r eo) -/
theorem peg_eval_TypeDec_wrongtok :
    ∀ tk i f i' r eo, Prod.fst tk ≠ tokens.DatatypeT
    → ¬ peg.peg_eval cmlPEG.cmlPEG (tk :: i, peg.nt (gram.mkNT gram.nTypeDec) f) (peg.Success i' r eo) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.2.2.2.2.2.2.1 ?_ j r o
  exact Aux.M3PartB.rejectsSeq (Aux.M3PartB.rejectsTok (fun he => h he.symm))

/- HOL4: FST tk ≠ TypeT ⇒
   ¬peg_eval cmlPEG (tk::i, nt (mkNT nTypeAbbrevDec) f) (Success i' r eo) -/
theorem peg_eval_TypeAbbrevDec_wrongtok :
    ∀ tk i f i' r eo, Prod.fst tk ≠ tokens.TypeT
    → ¬ peg.peg_eval cmlPEG.cmlPEG (tk :: i, peg.nt (gram.mkNT gram.nTypeAbbrevDec) f) (peg.Success i' r eo) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.2.2.2.2.2.2.2.1 ?_ j r o
  exact Aux.M3PartB.rejectsSeqList (Aux.M3PartB.rejectsTok (fun he => h he.symm))

/- HOL4: FST tk ≠ StructureT ⇒
  ¬peg_eval cmlPEG (tk::i, nt (mkNT nStructure) f) (Success i' r e0) -/
theorem peg_eval_Structure_wrongtok :
    ∀ tk i f i' r e0, Prod.fst tk ≠ tokens.StructureT
    → ¬ peg.peg_eval cmlPEG.cmlPEG (tk :: i, peg.nt (gram.mkNT gram.nStructure) f) (peg.Success i' r e0) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_ j r o
  exact Aux.M3PartB.rejectsSeqList (Aux.M3PartB.rejectsTok (fun he => h he.symm))

/- HOL4: FST tk = SemicolonT ⇒
   ¬peg_eval cmlPEG (tk::i, nt (mkNT nLetDec) f) (Success i' r eo) -/
theorem peg_eval_LetDec_wrongtok :
    ∀ tk i f i' r eo, Prod.fst tk = tokens.SemicolonT
    → ¬ peg.peg_eval cmlPEG.cmlPEG (tk :: i, peg.nt (gram.mkNT gram.nLetDec) f) (peg.Success i' r eo) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_ j r o
  apply Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsSeqList (Aux.M3PartB.rejectsTok ?_)) (Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsSeqList (Aux.M3PartB.rejectsTok ?_)) (Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsSeqList (Aux.M3PartB.rejectsTok ?_)) Aux.M3PartB.rejectsNil)) <;> simp [h]

/- HOL4: (∀s. FST t ≠ AlphaT s) ⇒
    ¬peg_eval cmlPEG (t::i, nt (mkNT nUQConstructorName) f) (Success i' r eo) -/
theorem peg_eval_nUQConstructor_wrongtok :
    ∀ t i f i' r eo, (∀ s, Prod.fst t ≠ tokens.AlphaT s)
    → ¬ peg.peg_eval cmlPEG.cmlPEG (t :: i, peg.nt (gram.mkNT gram.nUQConstructorName) f) (peg.Success i' r eo) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.2.1 ?_ j r o
  apply Aux.M3PartB.rejectsTok
  rintro ⟨s, hs, _⟩
  exact h s ((tokenUtils.destAlphaT_EQ_SOME _ _).mp hs)

/- HOL4: (∀s. FST t ≠ AlphaT s) ∧ (∀s1 s2. FST t ≠ LongidT s1 s2) ⇒
   ¬peg_eval cmlPEG (t::i, nt (mkNT nConstructorName) f) (Success i' r eo) -/
theorem peg_eval_nConstructor_wrongtok :
    ∀ t i f i' r eo, (∀ s, Prod.fst t ≠ tokens.AlphaT s) ∧ (∀ s1 s2, Prod.fst t ≠ tokens.LongidT s1 s2)
    → ¬ peg.peg_eval cmlPEG.cmlPEG (t :: i, peg.nt (gram.mkNT gram.nConstructorName) f) (peg.Success i' r eo) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_ j r o
  apply Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsSeq ?_) (Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsTok ?_) Aux.M3PartB.rejectsNil)
  · exact fun _ _ _ => peg_eval_nUQConstructor_wrongtok _ _ _ _ _ _ h.1
  · have hn : tokenUtils.destLongidT tk.1 = none := by
      cases he : tokenUtils.destLongidT tk.1 with
      | none => rfl
      | some p => obtain ⟨x,y,hxy,_⟩ := (tokenUtils.destLongidT_EQ_SOME _ _).mp he; exact (h.2 x y hxy).elim
    simp [hn,HOL.OPTION_BIND]

/- HOL4: (∀s. FST t ≠ AlphaT s) ∧ (∀s. FST t ≠ SymbolT s) ⇒
    ¬peg_eval cmlPEG (t::i, nt (mkNT nV) f) (Success i' r eo) -/
theorem peg_eval_nV_wrongtok :
    ∀ t i f i' r eo, (∀ s, Prod.fst t ≠ tokens.AlphaT s) ∧ (∀ s, Prod.fst t ≠ tokens.SymbolT s)
    → ¬ peg.peg_eval cmlPEG.cmlPEG (t :: i, peg.nt (gram.mkNT gram.nV) f) (peg.Success i' r eo) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.1 ?_ j r o
  apply Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsTok ?_) (Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsSeq (Aux.M3PartB.rejectsTok ?_)) Aux.M3PartB.rejectsNil)
  · rintro ⟨s,hs,_⟩; exact h.1 s ((tokenUtils.destAlphaT_EQ_SOME _ _).mp hs)
  · rintro ⟨s,hs,_⟩; exact h.2 s ((tokenUtils.destSymbolT_EQ_SOME _ _).mp hs)

/- HOL4: (∀s. FST t ≠ AlphaT s) ∧ (∀s. FST t ≠ SymbolT s) ∧
  (∀s1 s2. FST t ≠ LongidT s1 s2) ⇒
  ¬peg_eval cmlPEG (t::i, nt (mkNT nFQV) f) (Success i' r eo) -/
theorem peg_eval_nFQV_wrongtok :
    ∀ t i f i' r eo, (∀ s, Prod.fst t ≠ tokens.AlphaT s) ∧ (∀ s, Prod.fst t ≠ tokens.SymbolT s)
    ∧ (∀ s1 s2, Prod.fst t ≠ tokens.LongidT s1 s2)
    → ¬ peg.peg_eval cmlPEG.cmlPEG (t :: i, peg.nt (gram.mkNT gram.nFQV) f) (peg.Success i' r eo) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_ j r o
  apply Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsSeq ?_) (Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsTok ?_) Aux.M3PartB.rejectsNil)
  · exact fun _ _ _ => peg_eval_nV_wrongtok _ _ _ _ _ _ ⟨h.1,h.2.1⟩
  · rintro ⟨p,s,hs,_⟩
    obtain ⟨x,y,hxy,_⟩ := (tokenUtils.destLongidT_EQ_SOME _ _).mp hs
    exact h.2.2 x y hxy

/- HOL4: ¬peg_eval G (i, rpt sym f) (Failure fl fe) -/
theorem peg_eval_rpt_never_NONE {α β γ ε : Type} :
    ∀ (G : peg.peg α β γ ε) i sym f fl fe, ¬ peg.peg_eval G (i, peg.rpt sym f) (peg.Failure fl fe) := by
  intros G i sym f fl fe h
  cases h

/- HOL4: valid_ptree G (mkNd N subs) ⇔
     N ∈ FDOM G.rules ∧ MAP ptree_head subs ∈ G.rules ' N ∧
     ∀pt. MEM pt subs ⇒ valid_ptree G pt -/
theorem valid_ptree_mkNd {α β : Type} :
    ∀ (G : grammar.grammar α β) N subs, grammar.valid_ptree G (cmlPEG.mkNd N subs) ↔ HOL.FDOM G.rules N
    ∧ HOL.FAPPLY G.rules N (HOL.MAP grammar.ptree_head subs) ∧ (∀ pt, HOL.MEM pt subs → grammar.valid_ptree G pt) := by
  intros
  simp [cmlPEG.mkNd, grammar.valid_ptree, HOL.IN, HOL.MEM]

/- HOL4: ptree_head (mkNd N subs) = NT N -/
theorem ptree_head_mkNd {α β : Type} :
    ∀ N (subs : List (grammar.parsetree α β location.locs)), grammar.ptree_head (cmlPEG.mkNd N subs) = grammar.NT N := by
  intros
  rfl

/- HOL4: ptree_list_loc [pt] = ptree_loc pt -/
theorem ptree_list_loc_SING {α β : Type} :
    ∀ (pt : grammar.parsetree α β location.locs), grammar.ptree_list_loc [pt] = grammar.ptree_loc pt := by
  intro pt
  simp [grammar.ptree_list_loc,HOL.MAP,location.merge_list_locs]

/- HOL4: ptree_fringe (mkNd N subs) = FLAT (MAP ptree_fringe subs) -/
theorem ptree_fringemkNd {α β : Type} :
    ∀ N (subs : List (grammar.parsetree α β location.locs)), grammar.ptree_fringe (cmlPEG.mkNd N subs) = HOL.FLAT (HOL.MAP grammar.ptree_fringe subs) := by
  intros
  simp [cmlPEG.mkNd, grammar.ptree_fringe]

/- HOL4: valid_locs (mkNd N subs) ⇔ ∀pt. MEM pt subs ⇒ valid_locs pt -/
theorem valid_locs_mkNd {α β : Type} :
    ∀ N (subs : List (grammar.parsetree α β location.locs)), grammar.valid_locs (cmlPEG.mkNd N subs)
    ↔ (∀ pt, HOL.MEM pt subs → grammar.valid_locs pt) := by
  intros
  simp [cmlPEG.mkNd, grammar.valid_locs, grammar.ptree_list_loc, HOL.MEM]

/- HOL4: ∀G s. ¬nullable G [s] ⇒
         ∀pt. ptree_head pt = s ⇒ valid_lptree G pt ⇒
              0 < LENGTH (real_fringe pt) -/
theorem rfringe_length_not_nullable {α β : Type} :
    ∀ (G : grammar.grammar α β) s, ¬ NTproperties.nullable G [s] → (∀ pt, grammar.ptree_head pt = s
    → grammar.valid_lptree G pt → 0 < HOL.LENGTH (grammar.real_fringe pt)) := by
  intro G s hn pt hh hv
  have fringe (p : grammar.parsetree α β locs) : (grammar.real_fringe p).map Prod.fst = grammar.ptree_fringe p := by
    induction p using grammar.ptree_fringe.induct with
    | case1 => simp [grammar.real_fringe, grammar.ptree_fringe]
    | case2 root cs ih =>
      simp [grammar.real_fringe,grammar.ptree_fringe,Aux.FLAT_eq,HOL.MAP,List.map_flatten,List.map_map,Function.comp_def,ih,List.map_congr_left]
      exact congrArg List.flatten (List.map_congr_left ih)
  have h := gramProps.fringe_length_not_nullable G s hn pt hh hv.2
  rw [← fringe] at h
  simpa [HOL.LENGTH] using h

/- HOL4: valid_lptree G (mkNd n children) ⇔
      n ∈ FDOM G.rules ∧ MAP ptree_head children ∈ G.rules ' n ∧
      ∀pt. MEM pt children ⇒ valid_lptree G pt -/
theorem valid_lptree_mkNd {α β : Type} :
    ∀ (G : grammar.grammar α β) n children, grammar.valid_lptree G (cmlPEG.mkNd n children) ↔ HOL.FDOM G.rules n
    ∧ HOL.FAPPLY G.rules n (HOL.MAP grammar.ptree_head children) ∧ (∀ pt, HOL.MEM pt children
    → grammar.valid_lptree G pt) := by
  intros
  simp only [grammar.valid_lptree, valid_locs_mkNd, valid_ptree_mkNd]
  grind

/- HOL4: real_fringe (mkNd n subs) = FLAT (MAP real_fringe subs) -/
theorem real_fringe_mkNd {α β : Type} :
    ∀ n (subs : List (grammar.parsetree α β location.locs)), grammar.real_fringe (cmlPEG.mkNd n subs) = HOL.FLAT (HOL.MAP grammar.real_fringe subs) := by
  intros
  simp [cmlPEG.mkNd, grammar.real_fringe]

/- HOL4: ptree_head pt = NN n ∧ valid_lptree cmlG pt ∧
   real_fringe pt = MAP (TK ## I) pf ⇒
   ∃subs. pt = mkNd (mkNT n) subs -/
theorem ptree_head_NT_mkNd :
    ∀ pt n pf, grammar.ptree_head pt = gram.NN n ∧ grammar.valid_lptree gram.cmlG pt
    ∧ grammar.real_fringe pt = HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) pf
    → (∃ subs, pt = cmlPEG.mkNd (gram.mkNT n) subs) := by
  rintro pt n pf ⟨hh, hv, hf⟩
  cases pt with
  | Lf p =>
    rcases p with ⟨sym,l⟩
    change sym = _ at hh
    subst sym
    cases pf <;> simp [grammar.real_fringe, HOL.MAP, HOL.PAIR_MAP, gram.TK, gram.NN] at hf
  | Nd p sub =>
    rcases p with ⟨nt,l⟩
    change grammar.NT nt = grammar.NT _ at hh
    injection hh with he
    obtain ⟨hl, _⟩ := (show l = _ ∧ _ from (by simpa [grammar.valid_locs] using hv.1))
    exact ⟨sub, by simp [cmlPEG.mkNd, grammar.ptree_list_loc, hl, he]⟩

/- HOL4: mkNd n1 sub1 = mkNd n2 sub2 ⇔ n1 = n2 ∧ sub1 = sub2 -/
theorem mkNd_11 {α β : Type} :
    ∀ n1 (sub1 : List (grammar.parsetree α β location.locs)) n2 sub2, cmlPEG.mkNd n1 sub1 = cmlPEG.mkNd n2 sub2
    ↔ n1 = n2 ∧ sub1 = sub2 := by
  intros
  simp [cmlPEG.mkNd] <;> grind

/- HOL4: ∀UpperN sym sepsym i0 i pts eo.
      peg_eval cmlPEG (i0, peg_linfix UpperN sym sepsym) (Success i pts eo) ⇒
      (∀i0' i pts s eo.
         s ∈ {sym;sepsym} ⇒
         LENGTH i0' < LENGTH i0 ⇒
         peg_eval cmlPEG (i0',s) (Success i pts eo) ⇒
         ∃pt. pts = [pt] ∧ ptree_head pt ∈ pegsym_to_sym s ∧
              valid_lptree cmlG pt ∧
              MAP (TK ## I) i0' = real_fringe pt ++ MAP (TK ## I) i) ∧
      (∀i pts s eo.
         s ∈ {sym; sepsym} ⇒
         peg_eval cmlPEG (i0, s) (Success i pts eo) ⇒
         ∃pt. pts = [pt] ∧ ptree_head pt ∈ pegsym_to_sym s ∧
              valid_lptree cmlG pt ∧
              MAP (TK ## I) i0 = real_fringe pt ++ MAP (TK ## I) i) ∧
      ¬peg0 cmlPEG sym ∧
      UpperN ∈ FDOM cmlG.rules ∧
      {[gsym] | gsym ∈ pegsym_to_sym sym } ⊆ cmlG.rules ' UpperN ∧
      {[NT UpperN; gsep; gsym] |
          gsep ∈ pegsym_to_sym sepsym ∧ gsym ∈ pegsym_to_sym sym } ⊆
        cmlG.rules ' UpperN ⇒
      ∃pt. pts = [pt] ∧ ptree_head pt = NT UpperN ∧ valid_lptree cmlG pt ∧
           MAP (TK ## I) i0 = real_fringe pt ++ MAP (TK ## I) i -/
theorem peg_linfix_correct_lemma :
    ∀ UpperN sym sepsym i0 i pts eo, peg.peg_eval cmlPEG.cmlPEG (i0, cmlPEG.peg_linfix UpperN sym sepsym) (peg.Success i pts eo)
    → (∀ i0' i pts s eo, (HOL.INSERT sym (HOL.INSERT sepsym HOL.EMPTY)) s → HOL.LENGTH i0' < HOL.LENGTH i0
    → peg.peg_eval cmlPEG.cmlPEG (i0', s) (peg.Success i pts eo) → (∃ pt, pts = [pt]
    ∧ pegSound.pegsym_to_sym s (grammar.ptree_head pt) ∧ grammar.valid_lptree gram.cmlG pt
    ∧ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i0' = grammar.real_fringe pt ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i))
    ∧ (∀ i pts s eo, (HOL.INSERT sym (HOL.INSERT sepsym HOL.EMPTY)) s
    → peg.peg_eval cmlPEG.cmlPEG (i0, s) (peg.Success i pts eo) → (∃ pt, pts = [pt]
    ∧ pegSound.pegsym_to_sym s (grammar.ptree_head pt) ∧ grammar.valid_lptree gram.cmlG pt
    ∧ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i0 = grammar.real_fringe pt ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i))
    ∧ ¬ peg.peg0 cmlPEG.cmlPEG sym ∧ HOL.FDOM gram.cmlG.rules UpperN ∧ HOL.SUBSET (fun rule => ∃ gsym, rule = [gsym]
    ∧ pegSound.pegsym_to_sym sym gsym) (HOL.FAPPLY gram.cmlG.rules UpperN)
    ∧ HOL.SUBSET (fun rule => ∃ gsep gsym, rule = [grammar.NT UpperN, gsep, gsym]
    ∧ (pegSound.pegsym_to_sym sepsym gsep ∧ pegSound.pegsym_to_sym sym gsym)) (HOL.FAPPLY gram.cmlG.rules UpperN)
    → (∃ pt, pts = [pt] ∧ grammar.ptree_head pt = grammar.NT UpperN ∧ grammar.valid_lptree gram.cmlG pt
    ∧ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i0 = grammar.real_fringe pt ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i) := by
  rintro N sym sep i0 i pts eo ev ⟨short,first,hpos,dom,one,three⟩
  rw [peg_linfix] at ev
  cases ev with
  | seq_success ha hr =>
    obtain ⟨p,rfl,hp,vp,fa⟩ := first _ _ _ _ (by simp [INSERT]) ha
    have hlen := not_peg0_LENGTH_decreases _ _ _ _ _ _ hpos ha
    cases hr with
    | rpt reps =>
      have fold (ps j err acc) (reps : peg_eval_list cmlPEG (j,peg.seq sep sym (· ++ ·)) (i,ps,err))
          (hj : LENGTH j < LENGTH i0) (head : ptree_head acc = grammar.NT N) (valid : valid_lptree cmlG acc) :
          let out := mk_linfix N acc (FLAT ps)
          ptree_head out = grammar.NT N ∧ valid_lptree cmlG out ∧
            real_fringe acc ++ MAP (PAIR_MAP TK I) j = real_fringe out ++ MAP (PAIR_MAP TK I) i := by
        induction ps generalizing j acc with
        | nil =>
          cases reps
          exact ⟨head,valid,rfl⟩
        | cons pair ps ih =>
          cases reps with
          | cons hpair tail =>
            cases hpair with
            | seq_success hsep hsym =>
              obtain ⟨op,rfl,hop,vop,fop⟩ := short _ _ _ _ _ (by simp [INSERT]) hj hsep
              have lens := congrArg List.length fop
              simp only [MAP,List.length_map,List.length_append] at lens
              obtain ⟨v,rfl,hv,vv,fv⟩ := short _ _ _ _ _ (by simp [INSERT]) (by unfold LENGTH at *; omega) hsym
              let a := mkNd N [acc,op,v]
              have va : valid_lptree cmlG a := (valid_lptree_mkNd ..).mpr
                ⟨dom,three _ ⟨_,_,by simp [MAP,head],hop,hv⟩,by simp [MEM,valid,vop,vv]⟩
              have afi : real_fringe a = real_fringe acc ++ real_fringe op ++ real_fringe v := by
                simp [a,real_fringe_mkNd,MAP,Aux.FLAT_eq,List.append_assoc]
              have dec := not_peg0_LENGTH_decreases _ _ _ _ _ _ hpos hsym
              obtain ⟨ho,vo,fo⟩ := ih _ a tail (by unfold LENGTH at *; omega) rfl va
              refine ⟨ho,vo,?_⟩
              change _ = real_fringe (mk_linfix N a (FLAT ps)) ++ _
              rw [fop,fv,← fo,afi]
              simp [List.append_assoc]
      let a := mkNd N [p]
      have va : valid_lptree cmlG a := (valid_lptree_mkNd ..).mpr
        ⟨dom,one _ ⟨_,by simp [MAP],hp⟩,by simpa [MEM] using vp⟩
      obtain ⟨hout,vout,fout⟩ := fold _ _ _ a reps hlen rfl va
      refine ⟨_,rfl,hout,vout,?_⟩
      rw [← fout]
      simpa [a,real_fringe_mkNd,MAP,Aux.FLAT_eq] using fa

/- HOL4: peg_eval G (i0, sym) (Success i r eo) ⇒ LENGTH i ≤ LENGTH i0 -/
theorem length_no_greater {α β γ ε : Type} :
    ∀ (G : peg.peg α β γ ε) i0 sym i r eo, peg.peg_eval G (i0, sym) (peg.Success i r eo)
    → HOL.LENGTH i ≤ HOL.LENGTH i0 := by
  intro G i0 s i r eo h
  let P := fun (p : List (α × location.locs) × peg.pegsym α β γ ε) (res : peg.pegresult (List (α × location.locs)) γ ε) => ∀ j v o, res = peg.Success j v o → j.length ≤ p.1.length
  have hp (p r) (he : peg.peg_eval G p r) : P p r := by
    induction he using peg.peg_eval.rec
      (motive_2 := fun p r _ => r.1.length ≤ p.1.length) <;>
      simp_all [P, peg.resultmap, peg.isFailure, peg.isSuccess] <;> grind [cases peg.pegresult]
  exact hp _ _ h _ _ _ rfl

/- HOL4: MAP TK x = MAP TK y ⇔ x = y -/
theorem MAP_TK_11 :
    ∀ x y, HOL.MAP gram.TK x = HOL.MAP gram.TK y ↔ x = y := by
  intro x y
  induction x generalizing y with
  | nil => cases y <;> simp [HOL.MAP]
  | cons a x ih => cases y <;> simp_all [HOL.MAP, gram.TK]

/- HOL4: FST tk = LparT ⇒
   ¬peg_eval cmlPEG (tk::i, nt (mkNT nTyOp) f) (Success i' r eo) -/
theorem peg_eval_nTyOp_wrongtok :
    ∀ tk i f i' r eo, Prod.fst tk = tokens.LparT
    → ¬ peg.peg_eval cmlPEG.cmlPEG (tk :: i, peg.nt (gram.mkNT gram.nTyOp) f) (peg.Success i' r eo) := by
  intro tk i f j r o h
  apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.1 ?_ j r o
  apply Aux.M3PartB.rejectsSeq (Aux.M3PartB.rejectsChoice ?_ (Aux.M3PartB.rejectsChoice (Aux.M3PartB.rejectsTok ?_) Aux.M3PartB.rejectsNil))
  · apply Aux.M3PartB.rejectsNt cmlPEG.cmlpeg_rules_applied.2.1
    apply Aux.M3PartB.rejectsSeq (Aux.M3PartB.rejectsTok ?_)
    simp [h,tokenUtils.isAlphaSym]
  · simp [h,tokenUtils.isLongidT]

/- HOL4: ∀i0 i pts eo.
      peg_eval cmlPEG (i0, peg_EbaseParen) (Success i pts eo) ⇒
      (∀i0' N i pts eo.
        LENGTH i0' < LENGTH i0 ∧
        peg_eval cmlPEG (i0', nt (mkNT N) I) (Success i pts eo) ⇒
        ∃pt.
           pts = [pt] ∧ ptree_head pt = NT (mkNT N) ∧
           valid_lptree cmlG pt ∧
           MAP (TOK ## I) i0' = real_fringe pt ++ MAP (TOK ## I) i) ⇒
      ∃pt.
        pts = [pt] ∧ ptree_head pt = NT (mkNT nEbase) ∧
        valid_lptree cmlG pt ∧
        MAP (TOK ## I) i0 = real_fringe pt ++ MAP (TOK ## I) i -/
end pegSound

namespace Aux.M3PartB
open HOL peg gram grammar cmlPEG tokens location
theorem seqConsOk {G : peg.peg α β (List γ) ε} {i j a bs f pts o}
    (h : peg_eval G (i,seql (a::bs) f) (Success j pts o)) :
    ∃ k xs ys e, peg_eval G (i,a) (Success k xs e) ∧ peg_eval G (k,seql bs I) (Success j ys o) ∧ pts = f (xs++ys) := by
  have hh := (pegSound.peg_eval_seql_CONS ..).mp h
  simp only [reduceCtorEq,false_and,and_false,exists_false,false_or,pegresult.Success.injEq] at hh
  grind
theorem seqThree {G : peg.peg α β (List γ) ε} {i j a b c f pts o}
    (h : peg_eval G (i,seql [a,b,c] f) (Success j pts o)) :
    ∃ k m xs ys zs e e' e'', peg_eval G (i,a) (Success k xs e) ∧
      peg_eval G (k,b) (Success m ys e') ∧ peg_eval G (m,c) (Success j zs e'') ∧ pts = f (xs++ys++zs) := by
  obtain ⟨k,x,_,e,ha,tailB,rfl⟩ := seqConsOk h
  obtain ⟨m,y,_,e',hb,tailC,rfl⟩ := seqConsOk tailB
  obtain ⟨j',z,_,e'',hc,hn,rfl⟩ := seqConsOk tailC
  have heq := (pegSound.peg_eval_seql_NIL ..).mp hn
  cases heq
  exact ⟨_,_,_,_,_,_,_,_,ha,hb,hc,by simp [I,List.append_assoc]⟩
theorem choiceMember {G : peg.peg α β (List γ) ε} {i j bs pts o}
    (h : peg_eval G (i,choicel bs) (Success j pts o)) :
    ∃ b ∈ bs, ∃ e, peg_eval G (i,b) (Success j pts e) := by
  induction bs generalizing o with
  | nil => cases (pegSound.peg_eval_choicel_NIL ..).mp h
  | cons x xs ih =>
    have hh := (pegSound.peg_eval_choicel_CONS ..).mp h
    rcases hh with ⟨_,_,_,hx,eq⟩ | ⟨_,_,_,_,_,_,_,_,_,hx,⟨rfl,eq⟩ | ⟨rfl,eq⟩⟩
    · cases eq; exact ⟨x,by simp,_,hx⟩
    · cases eq
      obtain ⟨a,ha,e,he⟩ := ih hx
      exact ⟨a,by simp [ha],e,he⟩
    · cases eq
theorem tokenEqOk {i j t pts o} (h : peg_eval cmlPEG (i,tokeq t) (Success j pts o)) :
    ∃ l, i = (t,l)::j ∧ pts = [Lf (TK t,l)] := by
  cases h with
  | tok_success h =>
    rename_i hd
    rcases hd with ⟨x,l⟩
    cases h
    exact ⟨l,rfl,rfl⟩
end Aux.M3PartB

namespace pegSound
open HOL peg gram grammar cmlPEG tokens location

theorem peg_EbaseParen_sound :
    ∀ i0 i pts eo, peg.peg_eval cmlPEG.cmlPEG (i0, cmlPEG.peg_EbaseParen) (peg.Success i pts eo)
    → (∀ i0' N i pts eo, HOL.LENGTH i0' < HOL.LENGTH i0
    ∧ peg.peg_eval cmlPEG.cmlPEG (i0', peg.nt (gram.mkNT N) HOL.I) (peg.Success i pts eo) → (∃ pt, pts = [pt]
    ∧ grammar.ptree_head pt = gram.NN N ∧ grammar.valid_lptree gram.cmlG pt
    ∧ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i0' = grammar.real_fringe pt ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i))
    → (∃ pt, pts = [pt] ∧ grammar.ptree_head pt = gram.NN gram.nEbase ∧ grammar.valid_lptree gram.cmlG pt
    ∧ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i0 = grammar.real_fringe pt ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i) := by
  intro i0 i pts eo h sound
  have nodeDom (n : MMLnonT) (hn : n ∈ [nEbase,nElist2,nEtuple,nEseq]) : FDOM cmlG.rules (mkNT n) := by
    rw [gramProps.cmlG_FDOM]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> simp [LIST_TO_SET]
  have headLf (t : token) (l : locs) : ptree_head (Lf (TK t,l)) = TK t := rfl
  have lf (t : token) (l : locs) : valid_lptree cmlG (Lf (TK t,l)) := by simp [valid_lptree,valid_locs,valid_ptree]
  have Ebase := gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have Elist2 := gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have Etuple := gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have Eseq := gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨k,m,xs,ys,zs,e,e',e'',hop,hex,hc,rfl⟩ := Aux.M3PartB.seqThree h
  obtain ⟨lp,rfl,rfl⟩ := Aux.M3PartB.tokenEqOk hop
  obtain ⟨e0,rfl,hd,ve,fr⟩ := sound k nE _ _ _ ⟨by simp [LENGTH],hex⟩
  have len := length_no_greater _ _ _ _ _ _ hex
  obtain ⟨alt,hm,_,hrest⟩ := Aux.M3PartB.choiceMember hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · obtain ⟨rp,rfl,rfl⟩ := Aux.M3PartB.tokenEqOk hrest
    refine ⟨_,rfl,rfl,?_,?_⟩
    · simp [valid_lptree_mkNd,nodeDom _ (by simp : nEbase ∈ _),nodeDom _ (by simp : nEseq ∈ _),
        Ebase,Eseq,MAP,ptree_head_mkNd,headLf,hd,LIST_TO_SET,MEM,ve,lf]
    · simpa [real_fringe_mkNd,real_fringe,MAP,Aux.FLAT_eq,PAIR_MAP,I,List.append_assoc] using congrArg (List.cons (TK LparT,lp)) fr
  all_goals obtain ⟨j,m',_,_,_,_,_,_,hs,hn,hr,rfl⟩ := Aux.M3PartB.seqThree hrest
  all_goals obtain ⟨sp,rfl,rfl⟩ := Aux.M3PartB.tokenEqOk hs
  all_goals obtain ⟨v,rfl,hv,vv,fv⟩ := sound j _ _ _ _ ⟨by simp [LENGTH] at len ⊢; omega,hn⟩
  all_goals obtain ⟨rp,rfl,rfl⟩ := Aux.M3PartB.tokenEqOk hr
  all_goals simp only [I,List.cons_append,List.nil_append,peg_EbaseParenFn,tokenUtils.destLf,tokenUtils.destTOK,Option.bind_some,
    if_true,reduceCtorEq,if_false,↓reduceIte]
  all_goals refine ⟨_,rfl,rfl,?_,?_⟩
  all_goals first
  | (solve | simp [valid_lptree_mkNd,nodeDom _ (by simp : nEbase ∈ _),nodeDom _ (by simp : nElist2 ∈ _),nodeDom _ (by simp : nEtuple ∈ _),nodeDom _ (by simp : nEseq ∈ _),Ebase,Elist2,Etuple,Eseq,MAP,ptree_head_mkNd,headLf,hd,hv,LIST_TO_SET,MEM,ve,vv,lf])
  | (simp only [real_fringe_mkNd,MAP,List.map_cons,List.map_nil,Aux.FLAT_eq,List.flatten_cons,List.flatten_nil,
      List.append_nil,real_fringe,PAIR_MAP,I,List.append_assoc] at fr fv ⊢; grind [List.append_assoc])

/- HOL4: (f ## I) x = (f (FST x), SND x) ⇔ T -/
theorem PAIR_MAP_I {α β γ : Type} :
    ∀ (f : α → β) (x : α × γ), HOL.PAIR_MAP f HOL.I x = (f (Prod.fst x), Prod.snd x) ↔ True := by
  intros
  simp [HOL.PAIR_MAP, HOL.I]

/- HOL4: ∀ntnm l. bindNT0 ntnm l = mkNd (mkNT ntnm) l -/
theorem bindNT0_lemma {α : Type} :
    ∀ ntnm (l : List (grammar.parsetree α gram.MMLnonT location.locs)), cmlPEG.bindNT0 ntnm l = cmlPEG.mkNd (gram.mkNT ntnm) l := by
  intros
  rfl

/- HOL4: ∀limit.
     (∀i0 i pts eo.
       LENGTH i0 < limit ⇒
       peg_eval cmlPEG (i0, nt (mkNT nPbase) I) (Success i pts eo) ⇒
       ∃pt. pts = [pt] ∧ ptree_head pt = NN nPbase ∧ valid_lptree cmlG pt ∧
            MAP (TK ## I) i0 = real_fringe pt ++ MAP (TK ## I) i) ⇒
     ∀ptlist pt0 acc i0 err.
       peg_eval_list cmlPEG (i0, nt (mkNT nPbase) I) (i, ptlist, err) ∧
       ptree_head pt0 = NN nPbase ∧ valid_lptree cmlG pt0 ∧
       ptree_head acc = NN nPConApp ∧ valid_lptree cmlG acc ∧
       LENGTH i0 < limit ⇒
       ∃pt. ptPapply0 acc (pt0 :: FLAT ptlist) = [pt] ∧
            ptree_head pt = NN nPapp ∧ valid_lptree cmlG pt ∧
            real_fringe acc ++ real_fringe pt0 ++ MAP (TK ## I) i0 =
            real_fringe pt ++ MAP (TK ## I) i -/
open gram grammar cmlPEG HOL in
theorem ptPapply_lemma :
    ∀ i, ∀ limit, (∀ i0 i pts eo, HOL.LENGTH i0 < limit
    → peg.peg_eval cmlPEG.cmlPEG (i0, peg.nt (gram.mkNT gram.nPbase) HOL.I) (peg.Success i pts eo)
    → (∃ pt, pts = [pt] ∧ grammar.ptree_head pt = gram.NN gram.nPbase ∧ grammar.valid_lptree gram.cmlG pt
    ∧ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i0 = grammar.real_fringe pt ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i))
    → (∀ ptlist pt0 acc i0 err, peg.peg_eval_list cmlPEG.cmlPEG (i0, peg.nt (gram.mkNT gram.nPbase) HOL.I) (i, ptlist, err)
    ∧ grammar.ptree_head pt0 = gram.NN gram.nPbase ∧ grammar.valid_lptree gram.cmlG pt0
    ∧ grammar.ptree_head acc = gram.NN gram.nPConApp ∧ grammar.valid_lptree gram.cmlG acc ∧ HOL.LENGTH i0 < limit
    → (∃ pt, cmlPEG.ptPapply0 acc (pt0 :: HOL.FLAT ptlist) = [pt] ∧ grammar.ptree_head pt = gram.NN gram.nPapp
    ∧ grammar.valid_lptree gram.cmlG pt
    ∧ grammar.real_fringe acc ++ grammar.real_fringe pt0 ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i0 = grammar.real_fringe pt ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i)) := by
  intro i limit sound
  have node (n : MMLnonT) (hn : n = nPapp ∨ n = nPConApp) (a b)
      (ha : ptree_head a = NN nPConApp) (hb : ptree_head b = NN nPbase)
      (va : valid_lptree cmlG a) (vb : valid_lptree cmlG b) :
      valid_lptree cmlG (bindNT0 n [a,b]) := by
    apply (valid_lptree_mkNd ..).mpr
    refine ⟨?_,?_,by simpa [MEM] using And.intro va vb⟩
    · rw [gramProps.cmlG_FDOM]
      rcases hn with rfl | rfl <;> simp [LIST_TO_SET]
    · simp only [MAP,List.map_cons,List.map_nil,ha,hb]
      rcases hn with rfl | rfl
      · rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simp [LIST_TO_SET]
      · rw [gramProps.cmlG_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simp [LIST_TO_SET]
  have fringe (n : MMLnonT) (a b : parsetree tokens.token MMLnonT location.locs) :
      real_fringe (bindNT0 n [a,b]) = real_fringe a ++ real_fringe b := by
    simp [bindNT0,real_fringe_mkNd,Aux.FLAT_eq,MAP]
  intro pts
  induction pts with
  | nil =>
    rintro base acc i0 err ⟨h,hb,vb,ha,va,hlen⟩
    cases h
    exact ⟨bindNT0 nPapp [acc,base],rfl,rfl,node _ (Or.inl rfl) _ _ ha hb va vb,by rw [fringe]⟩
  | cons xs rest ih =>
    rintro base acc i0 err ⟨h,hb,vb,ha,va,hlen⟩
    cases h with
    | cons he hl =>
      obtain ⟨p,rfl,hp,vp,eqf⟩ := sound _ _ _ _ hlen he
      have hm := length_no_greater _ _ _ _ _ _ he
      obtain ⟨q,eq,head,valid,fr⟩ := ih p (bindNT0 nPConApp [acc,base]) _ _ ⟨hl,hp,vp,rfl,
        node _ (Or.inr rfl) _ _ ha hb va vb,Nat.lt_of_le_of_lt hm hlen⟩
      refine ⟨q,?_,head,valid,?_⟩
      · simpa only [FLAT,List.append,List.flatten_cons,List.nil_append,cmlPEG.ptPapply0] using eq
      · rw [fringe] at fr
        rw [eqf]
        simpa only [List.append_assoc] using fr

/- HOL4: (f ## g) p = (a,b) ⇔ ∃c d. p = (c,d) ∧ f c = a ∧ g d = b -/
theorem pmap_EQ_pair {α β γ δ : Type} :
    ∀ (f : α → β) (g : γ → δ) p a b, HOL.PAIR_MAP f g p = (a, b) ↔ (∃ c d, p = (c, d) ∧ f c = a ∧ g d = b) := by
  rintro f g ⟨c,d⟩ a b
  simp [HOL.PAIR_MAP] <;> grind

/- HOL4: (p = (x,SND p) ⇔ FST p = x) ∧
  ((x,SND p) = p ⇔ FST p = x) ∧
  (p = (FST p,y) ⇔ SND p = y) ∧
  ((FST p,y) = p ⇔ SND p = y) -/
theorem pair_EQ_components {α β : Type} :
    ∀ (p : α × β) x y, (p = (x, Prod.snd p) ↔ Prod.fst p = x) ∧ ((x, Prod.snd p) = p ↔ Prod.fst p = x)
    ∧ (p = (Prod.fst p, y) ↔ Prod.snd p = y) ∧ ((Prod.fst p, y) = p ↔ Prod.snd p = y) := by
  rintro ⟨a,b⟩ x y
  simp [eq_comm]

/- HOL4: ∀N i0 i pts eo.
       peg_eval cmlPEG (i0,nt N I) (Success i pts eo) ⇒
       ∃pt. pts = [pt] ∧ ptree_head pt = NT N ∧
            valid_lptree cmlG pt ∧
            MAP (TOK ## I) i0 = real_fringe pt ++ MAP (TOK ## I) i -/
theorem peg_sound :
    ∀ N i0 i pts eo, peg.peg_eval cmlPEG.cmlPEG (i0, peg.nt N HOL.I) (peg.Success i pts eo) → (∃ pt, pts = [pt]
    ∧ grammar.ptree_head pt = grammar.NT N ∧ grammar.valid_lptree gram.cmlG pt
    ∧ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i0 = grammar.real_fringe pt ++ HOL.MAP (HOL.PAIR_MAP gram.TK HOL.I) i) := by
  intro n i0 i pts eo h
  obtain ⟨w, out, fringe⟩ :=
    Aux.M3PartB.evalProduces Aux.M3PartB.parserRulesChecked _ _ h
  obtain ⟨pt, head, valid, rfl, rfl⟩ := out
  exact ⟨pt, rfl, head, valid, fringe⟩

end pegSound
