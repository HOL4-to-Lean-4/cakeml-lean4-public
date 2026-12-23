import CakeML.Semantics.Semantics
import CakeML.Compiler.Parsing.CmlParse
import CakeML.Compiler.Parsing.Proofs.PegComplete
import CakeML.Compiler.Parsing.Proofs.PegSound

noncomputable section
open Classical
namespace Aux.M8PartB
open HOL peg pegexec location Aux.M3PartA

def runsTo (G : peg.peg α β γ δ) (Q : pegresult (List (α × locs)) γ δ → Prop)
    (s : evalcase α β γ δ) := ∃ r, Q r ∧ coreloop G s = some (.Result r)

theorem evStep {G : peg.peg α β γ δ} {Q : pegresult (List (α × locs)) γ δ → Prop} (e i r eo errs k fk) :
    runsTo G Q (coreloop.step G (.EV e i r eo errs k fk)) → runsTo G Q (.EV e i r eo errs k fk) := by
  rintro ⟨v,hq,h⟩
  refine ⟨v,hq,?_⟩
  unfold coreloop
  exact (owhile_step _ _ _ (by trivial)).trans h

theorem apStep {G : peg.peg α β γ δ} {Q : pegresult (List (α × locs)) γ δ → Prop} (k i r eo errs) :
    runsTo G Q (coreloop.step G (.AP k i r eo errs)) → runsTo G Q (.AP k i r eo errs) := by
  rintro ⟨v,hq,h⟩
  refine ⟨v,hq,?_⟩
  unfold coreloop
  exact (owhile_step _ _ _ (by trivial)).trans h

def parsePost (G : peg.peg α β γ δ) (Q : pegresult (List (α × locs)) γ δ → Prop) (i : List (α × locs)) (r : List (Option γ))
    (errs : List (locs × δ)) (k fk : kont α β γ δ) : pegresult (List (α × locs)) γ δ → Prop
  | .Success j v _ => ∀ eo, runsTo G Q (.AP k j (some v :: r) eo errs)
  | .Failure .. => ∀ err eo, runsTo G Q (.AP fk i r eo (err :: errs))

def parseSafe (G : peg.peg α β γ δ) (Q : pegresult (List (α × locs)) γ δ → Prop) (p : List (α × locs) × pegsym α β γ δ) (z : pegresult (List (α × locs)) γ δ) :=
  ∀ r eo errs k fk, parsePost G Q p.1 r errs k fk z → runsTo G Q (.EV p.2 p.1 r eo errs k fk)

def manySafe (G : peg.peg α β γ δ) (Q : pegresult (List (α × locs)) γ δ → Prop) (p : List (α × locs) × pegsym α β γ δ) (z : List (α × locs) × List γ × (locs × δ)) :=
  ∀ (acc : List γ) r eo errs (f : List γ → γ) k,
    (∀ o, runsTo G Q (.AP k z.1 (some (f (acc.reverse ++ z.2.1)) :: r) o errs)) →
    runsTo G Q (.EV p.2 p.1 (acc.map some ++ none :: r) eo errs (.restoreEO eo (.listsym p.2 f k)) (.poplist f k))

theorem popAcc (acc : List γ) (r : List (Option γ)) (f : List γ → γ) :
    poplistval f (acc.map some ++ none :: r) = some (f acc.reverse) :: r := by
  have he (l a : List γ) : poplist_aux a (l.map some ++ none :: r) = (l.reverse ++ a,r) := by
    induction l generalizing a with
    | nil => rfl
    | cons h t ih => simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih (h::a)
  simp [poplistval,he]

theorem evalExec (Q : pegresult (List (α × locs)) γ δ → Prop) {G : peg.peg α β γ δ} {p z} (h : peg_eval G p z) : parseSafe G Q p z := by
  apply peg_eval.rec (motive_1 := fun p z _ => parseSafe G Q p z)
    (motive_2 := fun p z _ => manySafe G Q p z) (t := h)
  case empty | any_success | any_failure | tok_failureEOF | error =>
    repeat' intro
    rename_i post
    apply evStep
    first | exact post _ | exact post _ _
  case tok_success =>
    intro _ _ _ _ hp r eo errs k fk post
    apply evStep
    simpa only [coreloop.step,if_pos hp] using post _
  case tok_failureF =>
    intro _ _ _ _ hp r eo errs k fk post
    apply evStep
    simpa only [coreloop.step,if_neg hp] using post _ _
  case nt =>
    intro _ _ _ _ z hl _ ih r eo errs k fk post
    apply evStep
    simp only [coreloop.step,hl]
    apply ih
    cases z with
    | Success => intro o; apply apStep; exact post _
    | Failure => exact post
  case not_success =>
    intro _ _ _ z _ hf ih r eo errs k fk post
    cases z with
    | Success => cases hf
    | Failure =>
      apply evStep; apply ih
      intro er o
      apply apStep; apply apStep; apply apStep
      exact post _
  case not_failure =>
    intro _ _ _ z _ hs ih r eo errs k fk post
    cases z with
    | Failure => cases hs
    | Success =>
      apply evStep; apply ih
      intro o
      apply apStep; apply apStep; apply apStep
      exact post _ _
  case seq_fail1 =>
    intros _ _ _ _ _ _ _ ih r eo errs k fk post
    apply evStep; apply ih; exact post
  case seq_fail2 =>
    intros _ _ _ _ _ _ _ _ _ _ _ ia ib r eo errs k fk post
    apply evStep; apply ia
    intro o
    apply apStep; apply apStep; apply ib
    intro er o'
    apply apStep; apply apStep
    exact post _ _
  case seq_success =>
    intros _ _ _ _ _ _ _ _ _ _ _ _ ia ib r eo errs k fk post
    apply evStep; apply ia
    intro o
    apply apStep; apply apStep; apply ib
    intro o'
    apply apStep
    exact post _
  case choice_fail =>
    intros _ _ _ _ _ _ _ _ _ _ ia ib r eo errs k fk post
    apply evStep; apply ia
    intro er o
    apply apStep; apply apStep; apply ib
    intro er' o'
    apply apStep
    exact post _ _
  case choice_success1 =>
    intros _ _ _ _ _ _ _ _ ia r eo errs k fk post
    apply evStep; apply ia
    intro o
    apply apStep
    exact post _
  case choice_success2 =>
    intros _ _ _ _ _ _ _ _ _ _ _ ia ib r eo errs k fk post
    apply evStep; apply ia
    intro er o
    apply apStep; apply apStep; apply ib
    intro o'
    apply apStep; apply apStep
    exact post _
  case rpt =>
    intros _ _ _ _ _ _ _ ih r eo errs k fk post
    apply evStep
    apply ih [] r eo errs _ k
    simpa only [List.reverse_nil, List.nil_append] using post
  case nil =>
    intros _ _ _ _ _ ih acc r eo errs f k post
    apply ih
    intro er o
    apply apStep
    simpa only [coreloop.step, popAcc, List.append_nil] using post _
  case cons =>
    intros _ _ _ _ _ _ _ _ _ _ ia ib acc r eo errs f k post
    apply ia
    intro o
    apply apStep; apply apStep
    apply ib (_::acc) r eo errs f k
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using post

theorem resultRuns (G : peg.peg α β γ δ) (Q : pegresult (List (α × locs)) γ δ → Prop)
    (v) (hv : Q v) : runsTo G Q (.Result v) := by
  refine ⟨v,hv,?_⟩
  let P := fun n => ¬ (match FUNPOW (coreloop.step G) n (.Result v) with | .Result _ => False | _ => True)
  have h : P 0 := by simp [P,FUNPOW]
  have least : LEAST P = 0 := by apply Aux.LEAST_eq; exact ⟨h,by omega⟩
  change (OLEAST P).map _ = _
  simp [OLEAST,show ∃ n, P n from ⟨0,h⟩,least,FUNPOW]

theorem execMatches {G : peg.peg α β γ δ} {i e z} (h : peg_eval G (i,e) z) :
    match z with
    | .Success j v _ => ∃ o, peg_exec G e i [] none [] done failed = .Result (.Success j v o)
    | .Failure .. => ∃ l err, peg_exec G e i [] none [] done failed = .Result (.Failure l err) := by
  cases z with
  | Success j v o =>
    let Q := fun z : pegresult (List (α × locs)) γ δ => ∃ o, z = peg.Success j v o
    have hp := evalExec Q h [] none [] done failed
    obtain ⟨_,⟨o',rfl⟩,hc⟩ := hp (by
      intro err
      apply apStep
      exact resultRuns _ _ (.Success j v err) ⟨_,rfl⟩)
    exact ⟨o',by simp only [peg_exec,hc,Option.getD_some]⟩
  | Failure l err =>
    let Q := fun z : pegresult (List (α × locs)) γ δ => ∃ l err, z = peg.Failure l err
    have hp := evalExec Q h [] none [] done failed
    obtain ⟨_,⟨l',err',rfl⟩,hc⟩ := hp (by
      rintro ⟨loc,msg⟩ o
      apply apStep
      exact resultRuns _ _ (.Failure loc msg) ⟨_,_,rfl⟩)
    exact ⟨l',err',by simp only [peg_exec,hc,Option.getD_some]⟩

end Aux.M8PartB

namespace parserProof



open HOL peg cmlParse semantics gram grammar cmlPtreeConversion

/- HOL4: (parse_prog s = Failure fl fe ⇒ parse s = NONE) ∧
  (parse_prog s = Success s' a eo ⇒ parse s = SOME a ∧ s' = []) -/
theorem parse_prog_correct0 (s : Input) (a : List ast.dec) (fl : location.locs) (fe : string) (s' : Input) (eo : Option (location.locs × string)) :
    (parse_prog s = Failure fl fe → parse s = none) ∧
      (parse_prog s = Success s' a eo → parse s = some a ∧ s' = []) := by
  let G := cmlPEG.cmlPEG
  let P := fun pt : mlptree => valid_lptree cmlG pt ∧ ptree_head pt = grammar.NT (mkNT nTopLevelDecs) ∧
    real_fringe pt = MAP (PAIR_MAP grammar.TOK HOL.I) s
  unfold parse
  change (parse_prog s = Failure fl fe → (match option_some P with | none => none | some p => ptree_TopLevelDecs p) = none) ∧
    (parse_prog s = Success s' a eo → (match option_some P with | none => none | some p => ptree_TopLevelDecs p) = some a ∧ s' = [])
  by_cases h : ∃ pt, P pt
  · let pt := @Classical.epsilon _ ⟨h.choose⟩ P
    have hp : P pt := Classical.epsilon_spec h
    have hd : mkNT nTopLevelDecs ∈ FDOM G.rules := by
      change FDOM cmlPEG.cmlPEG.rules _
      rw [cmlPEG.FDOM_cmlPEG]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    obtain ⟨o,he⟩ := pegComplete.completeness pt nTopLevelDecs s []
      ⟨hp.1,hp.2.1,hd,fun h => (h rfl).elim,hp.2.2⟩
    rw [List.append_nil] at he
    obtain ⟨o',hex⟩ := Aux.M8PartB.execMatches he
    have hh : option_some P = some pt := by simp only [option_some,dif_pos h,pt]
    change cmlpegexec nTopLevelDecs s = _ at hex
    cases hx : ptree_TopLevelDecs pt <;>
      simp [parse_prog,pegresult_bind,cml_parse_nTopLevelDecs,hex,destResult,oHD,optlift,hh,hx] <;> grind
  · have hh : option_some P = none := by simp only [option_some,dif_neg h]
    have cl : Aux.M3PartA.closedExpr G G.start := fun x hx => ⟨_,⟨_,rfl,Or.inl rfl⟩,hx⟩
    have wf : wfG G := cmlPEG.PEG_wellformed
    obtain ⟨z,hz,_⟩ := Aux.M3PartA.has_parse G wf s G.start (wf _ (cl _ (Aux.M3PartA.sub_self _))) cl
    change peg_eval G (s,peg.nt (mkNT nTopLevelDecs) HOL.I) z at hz
    cases z with
    | Failure l e =>
      obtain ⟨l',e',hex⟩ := Aux.M8PartB.execMatches hz
      change cmlpegexec nTopLevelDecs s = _ at hex
      simp [parse_prog,pegresult_bind,cml_parse_nTopLevelDecs,hex,destResult,hh]
    | Success rest pts o =>
      obtain ⟨o',hex⟩ := Aux.M8PartB.execMatches hz
      change cmlpegexec nTopLevelDecs s = _ at hex
      cases rest with
      | cons t ts => simp [parse_prog,pegresult_bind,cml_parse_nTopLevelDecs,hex,destResult,hh]
      | nil =>
        obtain ⟨pt,_,head,valid,fringe⟩ := pegSound.peg_sound _ _ _ _ _ hz
        exact (h ⟨pt,valid,head,by simpa using fringe.symm⟩).elim


/- HOL4: (parse s = NONE ⇔ ∃fl fe. parse_prog s = Failure fl fe) ∧
  (parse s = SOME a ⇔ ∃eo. parse_prog s = Success [] a eo) -/
theorem parse_prog_correct (s : Input) (a : List ast.dec) :
    (parse s = none ↔ ∃ fl fe, parse_prog s = Failure fl fe) ∧
      (parse s = some a ↔ ∃ eo, parse_prog s = Success [] a eo) := by
  cases h : parse_prog s with
  | Failure l e =>
    have hp := (parse_prog_correct0 s a l e [] none).1 h
    simp [hp]
  | Success rest ds eo =>
    obtain ⟨hp,rfl⟩ := (parse_prog_correct0 s ds location.unknown_loc [] rest eo).2 h
    simp [hp]

end parserProof
