import CakeML.Compiler.Parsing.Proofs.PegSound
import CakeML.Aux.M3PartD.FirstML

namespace Aux.M3PartD
open peg

theorem peg_unique {G : peg.peg α β γ ε} {input r} (h : peg_eval G input r) :
    ∀ other, peg_eval G input other → other = r := by
  apply peg_eval.rec
    (motive_1 := fun inp res _ => ∀ other, peg_eval G inp other → other = res)
    (motive_2 := fun inp res _ => ∀ other, peg_eval_list G inp other → other = res) (t := h) <;>
    intros <;> intro other h₂ <;> cases h₂ <;> try rfl
  all_goals have disjoint (z : pegresult (List (α × location.locs)) γ ε) : isFailure z → ¬ isSuccess z := by cases z <;> simp [isFailure,isSuccess]
  all_goals grind


open HOL cmlPEG gram tokens location

def appendResult (xs : List α) : pegresult (List α) γ ε → pegresult (List α) γ ε
  | .Success i v eo => .Success (i ++ xs) v eo
  | .Failure l e => .Failure l e

def stable (G : peg.peg α β γ ε) (e : pegsym α β γ ε) : Prop :=
  ∀ h t r xs, peg_eval G (h :: t,e) r → peg_eval G (h :: (t ++ xs),e) (appendResult xs r)

theorem stable_tok {G : peg.peg α β γ ε} {p f} : stable G (.tok p f) := by
  intro h t r xs he
  cases he with
  | tok_success hp => exact .tok_success hp
  | tok_failureF hp => exact .tok_failureF hp

theorem stable_nt {G : peg.peg α β γ ε} {n f e} (hl : FLOOKUP G.rules n = some e)
    (he : stable G e) : stable G (.nt n f) := by
  intro hd tl r xs h
  cases h with
  | nt hh hp =>
    rw [hl] at hh
    cases hh
    rename_i res
    have h' := he hd tl res xs hp
    cases res <;> exact peg_eval.nt hl h'

theorem stable_choice {G : peg.peg α β γ ε} {a b f} (ha : stable G a) (hb : stable G b) :
    stable G (.choice a b f) := by
  intro hd tl r xs h
  cases h with
  | choice_fail p q => exact .choice_fail (ha _ _ _ xs p) (hb _ _ _ xs q)
  | choice_success1 p => exact .choice_success1 (ha _ _ _ xs p)
  | choice_success2 p q => exact .choice_success2 (ha _ _ _ xs p) (hb _ _ _ xs q)

theorem stable_map {G : peg.peg α β (List γ) ε} {a f} (ha : stable G a) : stable G (pegf a f) := by
  intro hd tl r xs h
  cases h with
  | seq_fail1 p => exact .seq_fail1 (ha _ _ _ xs p)
  | seq_fail2 _ q => cases q
  | seq_success p q => cases q; exact .seq_success (ha _ _ _ xs p) .empty

theorem stable_end {G : peg.peg α β (List γ) ε} : stable G (choicel []) := by
  intro hd tl r xs h
  cases h with
  | not_success p q => cases p; contradiction
  | not_failure _ _ => exact .not_failure .empty True.intro

theorem stable_rule {n : MMLnonT} {f : List mlptree → List mlptree}
    (hd : FDOM cmlPEG.cmlPEG.rules (mkNT n))
    (hs : stable cmlPEG.cmlPEG (FAPPLY cmlPEG.cmlPEG.rules (mkNT n))) :
    stable cmlPEG.cmlPEG (.nt (mkNT n) f) := by
  apply stable_nt _ hs
  cases h : cmlPEG.cmlPEG.rules.look (mkNT n) <;> simp_all [FLOOKUP,FDOM,FAPPLY]

theorem stable_nUQConstructorName {f : List mlptree → List mlptree} : stable cmlPEG.cmlPEG (.nt (mkNT nUQConstructorName) f) := by
  apply stable_rule FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [cmlpeg_rules_applied.2.2.1]
  exact stable_tok

theorem stable_nUQTyOp {f : List mlptree → List mlptree} : stable cmlPEG.cmlPEG (.nt (mkNT nUQTyOp) f) := by
  apply stable_rule FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [cmlpeg_rules_applied.2.1]
  exact stable_map stable_tok

theorem stable_nV {f : List mlptree → List mlptree} : stable cmlPEG.cmlPEG (.nt (mkNT nV) f) := by
  apply stable_rule FDOM_cmlPEG_nts.1
  rw [cmlpeg_rules_applied.1]
  repeat first | apply stable_choice | apply stable_map | exact stable_tok | exact stable_end | exact stable_nUQConstructorName | exact stable_nUQTyOp

theorem stable_nConstructorName {f : List mlptree → List mlptree} : stable cmlPEG.cmlPEG (.nt (mkNT nConstructorName) f) := by
  apply stable_rule FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  repeat first | apply stable_choice | apply stable_map | exact stable_tok | exact stable_end | exact stable_nUQConstructorName | exact stable_nUQTyOp

theorem stable_nTyOp {f : List mlptree → List mlptree} : stable cmlPEG.cmlPEG (.nt (mkNT nTyOp) f) := by
  apply stable_rule FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.1]
  repeat first | apply stable_choice | apply stable_map | exact stable_tok | exact stable_end | exact stable_nUQConstructorName | exact stable_nUQTyOp

theorem stable_nOpID {f : List mlptree → List mlptree} : stable cmlPEG.cmlPEG (.nt (mkNT nOpID) f) := by
  apply stable_rule FDOM_cmlPEG_nts.2.2.2.2.2.2.2.2.2.2.1
  rw [cmlpeg_rules_applied.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  repeat first | apply stable_choice | apply stable_map | exact stable_tok | exact stable_end | exact stable_nUQConstructorName | exact stable_nUQTyOp


theorem sub_self (e : pegsym α β γ ε) : subexprs e e := by cases e <;> exact Or.inl rfl

theorem sub_nested (top : pegsym α β γ ε) {e sub} (he : subexprs top e) (hs : subexprs e sub) :
    subexprs top sub := by
  induction top with
  | seq a b f ia ib | choice a b f ia ib =>
    rcases he with rfl | ha | hb
    · exact hs
    · exact Or.inr (Or.inl (ia ha))
    · exact Or.inr (Or.inr (ib hb))
  | rpt a f ih | not a f ih =>
    rcases he with rfl | ha
    · exact hs
    · exact Or.inr (ih ha)
  | _ =>
    rcases he with rfl | h
    · exact hs
    · contradiction

theorem eval_total (G : peg.peg α β γ ε) (wf : wfG G) (e : pegsym α β γ ε)
    (he : Gexprs G e) (input : List (α × locs)) : ∃ r, peg_eval G (input,e) r := by
  let good (p : pegsym α β γ ε) := ∀ q, subexprs p q → wfpeg G q
  have descend {a b} (ha : good a) (hm : subexprs a b) : good b :=
    fun q hq => ha q (sub_nested a hm hq)
  have allRules {n p} (h : FLOOKUP G.rules n = some p) : good p :=
    fun q hq => wf q ⟨subexprs p,⟨p,rfl,Or.inr ⟨n,h⟩⟩,hq⟩
  have go (k : Nat) : ∀ p, good p → ∀ i : List (α × locs), i.length ≤ k → ∃ r, peg_eval G (i,p) r := by
    induction k using Nat.strongRecOn with
    | ind k smaller =>
      intro p hg
      have wp := hg p (sub_self p)
      induction wp with
      | nt hl _ ih =>
        intro i hi
        obtain ⟨r,h⟩ := ih (allRules hl) i hi
        exact ⟨_,.nt hl h⟩
      | empty => intros; exact ⟨_,.empty⟩
      | error => intros; exact ⟨_,.error⟩
      | any =>
        intro i _
        cases i with
        | nil => exact ⟨_,.any_failure⟩
        | cons => exact ⟨_,.any_success⟩
      | tok =>
        rename_i p f
        intro i _
        cases i with
        | nil => exact ⟨_,.tok_failureEOF⟩
        | cons hd tl =>
          by_cases yes : p hd.1
          · exact ⟨_,.tok_success yes⟩
          · exact ⟨_,.tok_failureF yes⟩
      | not _ ih =>
        intro i hl
        obtain ⟨r,hr⟩ := ih (descend hg (Or.inr (sub_self _))) i hl
        cases r with
        | Success => exact ⟨_,.not_failure hr True.intro⟩
        | Failure => exact ⟨_,.not_success hr True.intro⟩
      | choice _ _ ia ib =>
        intro i hl
        obtain ⟨r,ha⟩ := ia (descend hg (Or.inr (Or.inl (sub_self _)))) i hl
        cases r with
        | Success => exact ⟨_,.choice_success1 ha⟩
        | Failure =>
          obtain ⟨r,hb⟩ := ib (descend hg (Or.inr (Or.inr (sub_self _)))) i hl
          cases r with
          | Failure => exact ⟨_,.choice_fail ha hb⟩
          | Success => exact ⟨_,.choice_success2 ha hb⟩
      | @seq a b f _ _ ia ib =>
        intro i hl
        have gb : good b := descend hg (Or.inr (Or.inr (sub_self b)))
        obtain ⟨r,ha⟩ := ia (descend hg (Or.inr (Or.inl (sub_self a)))) i hl
        cases r with
        | Failure => exact ⟨_,.seq_fail1 ha⟩
        | Success j v eo =>
          have tail : ∃ r, peg_eval G (j,b) r := by
            by_cases hz : peg0 G a
            · exact ib hz gb j (Nat.le_trans (pegSound.length_no_greater _ _ _ _ _ _ ha) hl)
            · exact smaller j.length (Nat.lt_of_lt_of_le (pegSound.not_peg0_LENGTH_decreases _ _ _ _ _ _ hz ha) hl) b gb j (Nat.le_refl _)
          obtain ⟨r,hb⟩ := tail
          cases r with
          | Failure => exact ⟨_,.seq_fail2 ha hb⟩
          | Success => exact ⟨_,.seq_success ha hb⟩
      | rpt _ hz ia =>
        intro i hl
        obtain ⟨r,ha⟩ := ia (descend hg (Or.inr (sub_self _))) i hl
        cases r with
        | Failure => exact ⟨_,.rpt (.nil ha)⟩
        | Success j v eo =>
          obtain ⟨_,hr⟩ := smaller j.length (Nat.lt_of_lt_of_le (pegSound.not_peg0_LENGTH_decreases _ _ _ _ _ _ hz ha) hl) _ hg j (Nat.le_refl _)
          cases hr with
          | rpt hs => exact ⟨_,.rpt (.cons ha hs)⟩
  obtain ⟨_,⟨p,rfl,hr⟩,hm⟩ := he
  exact go input.length e (fun q hq => wf q ⟨subexprs p,⟨p,rfl,hr⟩,sub_nested p hm hq⟩) input (Nat.le_refl _)


open grammar NTproperties

theorem fringe_first {α β : Type} (G : grammar.grammar α β) :
    ∀ pt t l rest,
         real_fringe pt = (TOK t, l) :: rest ∧ valid_lptree G pt →
         t ∈ firstSet G [ptree_head pt] := by 
  have join {a b c d : List (symbol α β)} (hab : derives G a b) (hcd : derives G c d) :
      derives G (a ++ c) (b ++ d) := by
    have right : derives G (b ++ c) (b ++ d) := by
      induction hcd with
      | refl => exact .refl _
      | step x y z h _ ih => exact .step _ _ _ (Aux.M3PartD.prepend_derive b h) ih
    have left := Aux.M3PartD.derives_append_right hab c
    have trans {x y z} (h : derives G x y) (h' : derives G y z) : derives G x z := by
      induction h with
      | refl => exact h'
      | step a b c hab _ ih => exact .step _ _ _ hab (ih h')
    exact trans left right
  have derives_tree (pt : parsetree α β locs) : valid_ptree G pt →
      derives G [ptree_head pt] ((real_fringe pt).map Prod.fst) := by
    induction pt using parsetree.rec (motive_2 := fun trees => (∀ pt ∈ trees, valid_ptree G pt) →
        derives G (MAP ptree_head trees) ((FLAT (MAP real_fringe trees)).map Prod.fst)) with
    | Lf p => cases p; intro _; simp [ptree_head,real_fringe]; exact .refl _
    | Nd p children ih =>
      cases p with
      | mk n l =>
        rw [valid_ptree,real_fringe,ptree_head]
        rintro ⟨hd,hr,hc⟩
        exact .step _ _ _ ⟨[],n,_,[],rfl,by simp,hd,hr⟩ (ih hc)
    | nil => exact .refl _
    | cons h ts ih it =>
      rename_i hv
      simpa [MAP,FLAT,List.map_append] using join (ih (hv h (by simp))) (it (fun p hp => hv p (by simp [hp])))
  rintro pt t l rest ⟨hf,hv⟩
  have hd := derives_tree pt hv.2
  rw [hf] at hd
  exact ⟨rest.map Prod.fst,hd⟩

theorem fails_outside {n : MMLnonT} (mem : Gexprs cmlPEG.cmlPEG (nt (mkNT n) I))
    (hn : ¬ nullableNT cmlG (mkNT n)) (xs : List (token × locs))
    (outside : ∀ t l tl, xs = (t,l)::tl → ¬ firstSet cmlG [NN n] t) :
    ∃ fl fe, peg_eval cmlPEG.cmlPEG (xs,nt (mkNT n) I) (Failure fl fe) := by
  obtain ⟨r,hr⟩ := eval_total _ PEG_wellformed _ mem xs
  cases r with
  | Failure => exact ⟨_,_,hr⟩
  | Success =>
    obtain ⟨pt,_,hh,hv,hf⟩ := pegSound.peg_sound _ _ _ _ _ hr
    have len := pegSound.rfringe_length_not_nullable _ _ hn pt hh hv
    cases he : real_fringe pt with
    | nil => simp [he,LENGTH] at len
    | cons p ps =>
      rw [he] at hf
      cases xs with
      | nil => simp [MAP] at hf
      | cons hd tl =>
        obtain ⟨t,l⟩ := hd
        have ht := (List.cons.inj hf).1
        rw [← ht] at he
        have hf' := fringe_first _ _ t l _ ⟨he,hv⟩
        rw [hh] at hf'
        exact False.elim (outside _ _ _ rfl hf')

end Aux.M3PartD
