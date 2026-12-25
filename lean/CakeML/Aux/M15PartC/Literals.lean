/-
  Auxiliary (part M15C): matching with string literals.  The matcher `pickO` does not compare a string of the value with
  a literal of the pattern: it takes the outcome from a list of Booleans, and collects the conditions on the strings.
-/
import CakeML.Aux.M15PartC.Rules

noncomputable section
open Classical
namespace Aux.M15PartC
open HOL semanticPrimitives mlstring ast «namespace» ml_prog
open _root_.Aux.M7PartE

inductive ResO where
  | err : ResO
  | more : mlstring → mlstring → ResO
  | no : List Bool → Prop → ResO
  | ok : List (varN × v) → List Bool → Prop → ResO

mutual
def pmO (c : «namespace» mlstring mlstring (Nat × stamp)) : pat → v → List (varN × v) → List Bool → Prop → ResO
  | .Pany, _, bs, os, o => .ok bs os o
  | .Pvar x, u, bs, os, o => .ok ((x,u) :: bs) os o
  | .Plit l, .Litv k, bs, os, o =>
    match l, k with
    | .StrLit a, .StrLit b =>
      match os with
      | [] => .more a b
      | t :: os => bif t then .ok bs os ((a = b ↔ t = true) ∧ o) else .no os ((a = b ↔ t = true) ∧ o)
    | l, k =>
      match litEq l k with
      | none => .err
      | some b => bif b then .ok bs os o else .no os o
  | .Pcon (some n) ps, .Conv (some t) vs, bs, os, o =>
    match getName c n with
    | none => .err
    | some (l,s) =>
      bif stTy s t && Nat.beq ps.length l then
        bif stEq s t then
          bif Nat.beq vs.length l then pmLO c ps vs bs os o else .err
        else .no os o
      else .err
  | .Pcon none ps, .Conv none vs, bs, os, o =>
    bif Nat.beq ps.length vs.length then pmLO c ps vs bs os o else .err
  | _, _, _, _, _ => .err
def pmLO (c : «namespace» mlstring mlstring (Nat × stamp)) :
    List pat → List v → List (varN × v) → List Bool → Prop → ResO
  | [], [], bs, os, o => .ok bs os o
  | p :: ps, x :: xs, bs, os, o =>
    match pmO c p x bs os o with
    | .ok b os o => pmLO c ps xs b os o
    | .no os o =>
      match pmLO c ps xs bs os o with
      | .err => .err
      | .more l k => .more l k
      | .ok _ os o => .no os o
      | .no os o => .no os o
    | .err => .err
    | .more l k => .more l k
  | _, _, _, _, _ => .err
end

def SoundO (o : Prop) (q : Res) : ResO → Prop
  | .ok b _ o' => o' → o ∧ q = .ok b
  | .no _ o' => o' → o ∧ q = .no
  | _ => True

mutual
theorem pmO_ok (c : «namespace» mlstring mlstring (Nat × stamp)) :
    ∀ (p : pat) (u : v) (bs : List (varN × v)) (os : List Bool) (o : Prop),
      SoundO o (pm c p u bs) (pmO c p u bs os o)
  | .Pany, u, bs, os, o => by simp [pm, pmO, SoundO]
  | .Pvar x, u, bs, os, o => by simp [pm, pmO, SoundO]
  | .Plit l, u, bs, os, o => by
    cases u with
    | Litv k =>
      rw [pm, pmO.eq_def]
      cases l <;> cases k
      case StrLit.StrLit a b =>
        cases os with
        | nil => trivial
        | cons t os =>
          have he : litEq (ast.lit.StrLit a) (ast.lit.StrLit b) = some (eqs a b) := rfl
          rw [he]
          cases t with
          | true =>
            rintro ⟨h1,h2⟩
            have h3 : eqs a b = true := (eqs_iff a b).mpr (h1.mpr rfl)
            exact ⟨h2,by rw [h3]; rfl⟩
          | false =>
            rintro ⟨h1,h2⟩
            have h3 : eqs a b = false := by
              cases h4 : eqs a b with
              | false => rfl
              | true => cases h1.mp ((eqs_iff a b).mp h4)
            exact ⟨h2,by rw [h3]; rfl⟩
      all_goals
        dsimp only
        generalize litEq _ _ = r
        rcases r with _ | b
        · trivial
        · cases b <;> exact fun h => ⟨h,rfl⟩
    | _ => simp [pmO, SoundO]
  | .Pcon (some n) ps, u, bs, os, o => by
    cases u with
    | Conv t vs =>
      cases t with
      | none => simp [pmO, SoundO]
      | some t =>
        rw [pm, pmO]
        cases getName c n with
        | none => trivial
        | some q =>
          obtain ⟨l,s⟩ := q
          dsimp only
          cases (stTy s t && Nat.beq ps.length l) with
          | false => trivial
          | true =>
            cases stEq s t with
            | false => exact fun h => ⟨h,rfl⟩
            | true =>
              cases Nat.beq vs.length l with
              | false => trivial
              | true => exact pmLO_ok c ps vs bs os o
    | _ => simp [pmO, SoundO]
  | .Pcon none ps, u, bs, os, o => by
    cases u with
    | Conv t vs =>
      cases t with
      | some t => simp [pmO, SoundO]
      | none =>
        rw [pm, pmO]
        cases Nat.beq ps.length vs.length with
        | false => trivial
        | true => exact pmLO_ok c ps vs bs os o
    | _ => simp [pmO, SoundO]
  | .Pas p x, u, bs, os, o => by simp [pmO, SoundO]
  | .Pref p, u, bs, os, o => by simp [pmO, SoundO]
  | .Ptannot p t, u, bs, os, o => by simp [pmO, SoundO]
theorem pmLO_ok (c : «namespace» mlstring mlstring (Nat × stamp)) :
    ∀ (ps : List pat) (us : List v) (bs : List (varN × v)) (os : List Bool) (o : Prop),
      SoundO o (pmL c ps us bs) (pmLO c ps us bs os o)
  | [], us, bs, os, o => by cases us <;> simp [pmL, pmLO, SoundO]
  | p :: ps, [], bs, os, o => by simp [pmLO, SoundO]
  | p :: ps, x :: xs, bs, os, o => by
    rw [pmL, pmLO]
    have h1 := pmO_ok c p x bs os o
    cases hp : pmO c p x bs os o with
    | err => trivial
    | more => trivial
    | ok b os' o' =>
      rw [hp] at h1
      have h2 := pmLO_ok c ps xs b os' o'
      dsimp only
      cases hq : pmLO c ps xs b os' o' with
      | err => trivial
      | more => trivial
      | ok b2 os2 o2 =>
        rw [hq] at h2
        intro h
        obtain ⟨h3,h4⟩ := h2 h
        obtain ⟨h5,h6⟩ := h1 h3
        exact ⟨h5,by rw [h6]; exact h4⟩
      | no os2 o2 =>
        rw [hq] at h2
        intro h
        obtain ⟨h3,h4⟩ := h2 h
        obtain ⟨h5,h6⟩ := h1 h3
        exact ⟨h5,by rw [h6]; exact h4⟩
    | no os' o' =>
      rw [hp] at h1
      have h2 := pmLO_ok c ps xs bs os' o'
      dsimp only
      cases hq : pmLO c ps xs bs os' o' with
      | err => trivial
      | more => trivial
      | ok b2 os2 o2 =>
        rw [hq] at h2
        intro h
        obtain ⟨h3,h4⟩ := h2 h
        obtain ⟨h5,h6⟩ := h1 h3
        exact ⟨h5,by rw [h6]; dsimp only; rw [h4]⟩
      | no os2 o2 =>
        rw [hq] at h2
        intro h
        obtain ⟨h3,h4⟩ := h2 h
        obtain ⟨h5,h6⟩ := h1 h3
        exact ⟨h5,by rw [h6]; dsimp only; rw [h4]⟩
end

inductive PickO where
  | fail : PickO
  | more : mlstring → mlstring → PickO
  | ok : List (varN × v) → exp → Prop → PickO

/-- the later patterns; the match itself is known -/
def fineO (c : «namespace» mlstring mlstring (Nat × stamp)) (w : v) (bs : List (varN × v)) (e : exp) :
    List (pat × exp) → List Bool → Prop → PickO
  | [], _, o => .ok bs e o
  | (p,_) :: ps, os, o =>
    match pmO c p w [] os o with
    | .err => .fail
    | .more l k => .more l k
    | .no os o => fineO c w bs e ps os o
    | .ok _ os o => fineO c w bs e ps os o

def pickO (c : «namespace» mlstring mlstring (Nat × stamp)) (w : v) : List (pat × exp) → List Bool → Prop → PickO
  | [], _, _ => .fail
  | (p,e) :: ps, os, o =>
    bif nodup (pat_bindings p) then
      match pmO c p w [] os o with
      | .err => .fail
      | .more l k => .more l k
      | .no os o => pickO c w ps os o
      | .ok bs os o => fineO c w bs e ps os o
    else .fail

theorem fineO_ok (c : «namespace» mlstring mlstring (Nat × stamp)) (w : v) (bs : List (varN × v)) (e : exp)
    {bs' : List (varN × v)} {e' : exp} {o' : Prop} : ∀ (ps : List (pat × exp)) (os : List Bool) (o : Prop),
      fineO c w bs e ps os o = .ok bs' e' o' → o' → o ∧ bs' = bs ∧ e' = e ∧ allFine c w ps = true
  | [], os, o, h, ho => by cases h; exact ⟨ho,rfl,rfl,rfl⟩
  | (p,d) :: ps, os, o, h, ho => by
    rw [fineO] at h
    have h1 := pmO_ok c p w [] os o
    cases hp : pmO c p w [] os o with
    | err => rw [hp] at h; cases h
    | more => rw [hp] at h; cases h
    | no os2 o2 =>
      rw [hp] at h h1
      obtain ⟨h2,h3,h4,h5⟩ := fineO_ok c w bs e ps os2 o2 h ho
      obtain ⟨h6,h7⟩ := h1 h2
      exact ⟨h6,h3,h4,by rw [allFine, h7, h5]; rfl⟩
    | ok b os2 o2 =>
      rw [hp] at h h1
      obtain ⟨h2,h3,h4,h5⟩ := fineO_ok c w bs e ps os2 o2 h ho
      obtain ⟨h6,h7⟩ := h1 h2
      exact ⟨h6,h3,h4,by rw [allFine, h7, h5]; rfl⟩

theorem pickO_ok (c : «namespace» mlstring mlstring (Nat × stamp)) (w : v) {bs : List (varN × v)} {e : exp} {o' : Prop} :
    ∀ (ps : List (pat × exp)) (os : List Bool) (o : Prop),
      pickO c w ps os o = .ok bs e o' → o' → o ∧ pick c w ps = some (bs,e)
  | [], os, o, h, ho => by cases h
  | (p,d) :: ps, os, o, h, ho => by
    rw [pickO] at h
    rw [pick]
    cases hn : nodup (pat_bindings p) with
    | false => rw [hn] at h; cases h
    | true =>
      rw [hn] at h
      dsimp only [cond_true] at h ⊢
      have h1 := pmO_ok c p w [] os o
      cases hp : pmO c p w [] os o with
      | err => rw [hp] at h; cases h
      | more => rw [hp] at h; cases h
      | no os2 o2 =>
        rw [hp] at h h1
        obtain ⟨h2,h3⟩ := pickO_ok c w ps os2 o2 h ho
        obtain ⟨h4,h5⟩ := h1 h2
        exact ⟨h4,by rw [h5]; exact h3⟩
      | ok b os2 o2 =>
        rw [hp] at h h1
        obtain ⟨h2,h3,h4,h5⟩ := fineO_ok c w b d ps os2 o2 h ho
        obtain ⟨h6,h7⟩ := h1 h2
        subst h3 h4
        exact ⟨h6,by rw [h7]; dsimp only; rw [h5]; rfl⟩

theorem pick_lit {c : «namespace» mlstring mlstring (Nat × stamp)} {w : v} {ps : List (pat × exp)}
    {bs : List (varN × v)} {e : exp} {o : Prop} (os : List Bool)
    (h : pickO c w ps os True = .ok bs e o) (ho : o) : pick c w ps = some (bs,e) := (pickO_ok c w ps os True h ho).2

theorem litT {a b : mlstring} {o : Prop} (h : a = b) (ho : o) : (a = b ↔ true = true) ∧ o := ⟨by simp [h],ho⟩
theorem litF {a b : mlstring} {o : Prop} (h : a ≠ b) (ho : o) : (a = b ↔ false = true) ∧ o := ⟨by simp [h],ho⟩

theorem cmpT {a b : mlstring} (h : eqs a b = true) : a = b := (eqs_iff a b).mp h
theorem cmpF {a b : mlstring} (h : eqs a b = false) : ¬ a = b := fun e => by
  rw [(eqs_iff a b).mpr e] at h; cases h

theorem symT {a b : mlstring} (h : b = a) : a = b := h.symm
theorem symF {a b : mlstring} (h : ¬ b = a) : ¬ a = b := fun e => h e.symm

/-- the value of a string, as an inductive predicate -/
inductive StringV : mlstring → v → Prop
  | mk {n : mlstring} : StringV n (Litv (StrLit n))
theorem inv_STRING_TYPE {x : mlstring} {u : v} (h : ml_translator.STRING_TYPE x u) : StringV x u := by
  cases h; exact .mk
end Aux.M15PartC
end
