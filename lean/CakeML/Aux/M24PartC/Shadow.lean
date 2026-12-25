/-
  Auxiliary (kernel functions, part C): pattern matching on values that contain a string which is known to
  differ from the string literal of the pattern.  `SV` is a value with such marks; `picks` computes on it.
-/
import CakeML.Aux.MCUPartC.Tactic

noncomputable section
open Classical
namespace Aux.M24PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open _root_.Aux.M7PartE

mutual
inductive SV where
  | val (u : v) : SV
  | ne (x l : mlstring) : SV
  | con (o : Option stamp) (xs : SVs) : SV
inductive SVs where
  | nil : SVs
  | cons (x : SV) (xs : SVs) : SVs
end

mutual
def den : SV → v
  | .val u => u
  | .ne x _ => Litv (StrLit x)
  | .con o xs => Conv o (dens xs)
def dens : SVs → List v
  | .nil => []
  | .cons x xs => den x :: dens xs
end

mutual
def good : SV → Prop
  | .val _ => True
  | .ne x l => x ≠ l
  | .con _ xs => goods xs
def goods : SVs → Prop
  | .nil => True
  | .cons x xs => good x ∧ goods xs
end

def SVs.len : SVs → Nat
  | .nil => 0
  | .cons _ xs => xs.len + 1

theorem len_ok : ∀ xs : SVs, xs.len = (dens xs).length
  | .nil => rfl
  | .cons _ xs => by simp [SVs.len, dens, len_ok xs]

mutual
def pms (c : «namespace» mlstring mlstring (Nat × stamp)) : pat → SV → List (varN × v) → Res
  | .Pany, _, bs => .ok bs
  | .Pvar x, s, bs => .ok ((x,den s) :: bs)
  | .Plit l, s, bs =>
    match s with
    | .val u => pm c (.Plit l) u bs
    | .ne _ k =>
      match l with
      | .StrLit m => bif eqs m k then .no else .err
      | _ => .err
    | .con _ _ => .err
  | .Pcon (some n) ps, s, bs =>
    match s with
    | .val u => pm c (.Pcon (some n) ps) u bs
    | .con (some t) vs =>
      match getName c n with
      | none => .err
      | some (l,s) =>
        bif stTy s t && Nat.beq ps.length l then
          bif stEq s t then
            bif Nat.beq vs.len l then pmsL c ps vs bs else .err
          else .no
        else .err
    | _ => .err
  | .Pcon none ps, s, bs =>
    match s with
    | .val u => pm c (.Pcon none ps) u bs
    | .con none vs => bif Nat.beq ps.length vs.len then pmsL c ps vs bs else .err
    | _ => .err
  | _, _, _ => .err
def pmsL (c : «namespace» mlstring mlstring (Nat × stamp)) : List pat → SVs → List (varN × v) → Res
  | [], .nil, bs => .ok bs
  | p :: ps, .cons x xs, bs =>
    match pms c p x bs with
    | .ok b => pmsL c ps xs b
    | .no =>
      match pmsL c ps xs bs with
      | .err => .err
      | _ => .no
    | .err => .err
  | _, _, _ => .err
end

def Agree (r r' : Res) : Prop := r = .err ∨ r = r'

theorem agree_err (r : Res) : Agree .err r := .inl rfl
theorem agree_rfl (r : Res) : Agree r r := .inr rfl

mutual
theorem pms_ok (c : «namespace» mlstring mlstring (Nat × stamp)) :
    ∀ (p : pat) (s : SV) (bs : List (varN × v)), good s → Agree (pms c p s bs) (pm c p (den s) bs)
  | .Pany, s, bs, _ => by simp only [pms, pm]; exact agree_rfl _
  | .Pvar x, s, bs, _ => by simp only [pms, pm]; exact agree_rfl _
  | .Plit l, s, bs, h => by
    cases s with
    | val u => simp only [pms, den]; exact agree_rfl _
    | con => simp only [pms]; exact agree_err _
    | ne x k =>
      cases l with
      | StrLit m =>
        simp only [pms, den, pm, litEq]
        cases hm : eqs m k with
        | false => exact agree_err _
        | true =>
          have e := (eqs_iff m k).mp hm
          subst e
          have h : x ≠ m := by simpa only [good] using h
          rw [(eqs_false m x).mpr (Ne.symm h)]
          exact agree_rfl _
      | _ => simp only [pms]; exact agree_err _
  | .Pcon (some n) ps, s, bs, h => by
    cases s with
    | val u => simp only [pms, den]; exact agree_rfl _
    | ne => simp only [pms]; exact agree_err _
    | con o vs =>
      cases o with
      | none => simp only [pms]; exact agree_err _
      | some t =>
        simp only [pms, den, pm]
        cases getName c n with
        | none => exact agree_err _
        | some q =>
          obtain ⟨l, st⟩ := q
          dsimp only
          rw [← len_ok]
          cases (stTy st t && Nat.beq ps.length l) with
          | false => exact agree_err _
          | true =>
            cases stEq st t with
            | false => exact agree_rfl _
            | true =>
              cases Nat.beq vs.len l with
              | false => exact agree_err _
              | true => exact pmsL_ok c ps vs bs (by simpa only [good] using h)
  | .Pcon none ps, s, bs, h => by
    cases s with
    | val u => simp only [pms, den]; exact agree_rfl _
    | ne => simp only [pms]; exact agree_err _
    | con o vs =>
      cases o with
      | some t => simp only [pms]; exact agree_err _
      | none =>
        simp only [pms, den, pm]
        rw [← len_ok]
        cases Nat.beq ps.length vs.len with
        | false => exact agree_err _
        | true => exact pmsL_ok c ps vs bs (by simpa only [good] using h)
  | .Pref p, s, bs, _ => by simp only [pms]; exact agree_err _
  | .Pas p i, s, bs, _ => by simp only [pms]; exact agree_err _
  | .Ptannot p t, s, bs, _ => by simp only [pms]; exact agree_err _
theorem pmsL_ok (c : «namespace» mlstring mlstring (Nat × stamp)) :
    ∀ (ps : List pat) (xs : SVs) (bs : List (varN × v)), goods xs → Agree (pmsL c ps xs bs) (pmL c ps (dens xs) bs)
  | [], .nil, bs, _ => by simp only [pmsL, dens, pmL]; exact agree_rfl _
  | [], .cons _ _, bs, _ => by simp only [pmsL]; exact agree_err _
  | _ :: _, .nil, bs, _ => by simp only [pmsL]; exact agree_err _
  | p :: ps, .cons x xs, bs, h => by
    have h : good x ∧ goods xs := by simpa only [goods] using h
    have h1 := pms_ok c p x bs h.1
    simp only [pmsL, dens, pmL]
    cases e1 : pms c p x bs with
    | err => exact agree_err _
    | ok b =>
      rw [e1] at h1
      rcases h1 with h1 | h1
      · cases h1
      · rw [← h1]
        exact pmsL_ok c ps xs b h.2
    | no =>
      rw [e1] at h1
      rcases h1 with h1 | h1
      · cases h1
      · rw [← h1]
        dsimp only
        have h2 := pmsL_ok c ps xs bs h.2
        cases e2 : pmsL c ps xs bs with
        | err => exact agree_err _
        | ok b =>
          rw [e2] at h2
          rcases h2 with h2 | h2
          · cases h2
          · rw [← h2]; exact agree_rfl _
        | no =>
          rw [e2] at h2
          rcases h2 with h2 | h2
          · cases h2
          · rw [← h2]; exact agree_rfl _
end

def allFines (c : «namespace» mlstring mlstring (Nat × stamp)) (w : SV) : List (pat × exp) → Bool
  | [] => true
  | (p,_) :: ps => fine (pms c p w []) && allFines c w ps

def picks (c : «namespace» mlstring mlstring (Nat × stamp)) (w : SV) :
    List (pat × exp) → Option (List (varN × v) × exp)
  | [] => none
  | (p,e) :: ps =>
    bif nodup (pat_bindings p) then
      match pms c p w [] with
      | .err => none
      | .no => picks c w ps
      | .ok bs => bif allFines c w ps then some (bs,e) else none
    else none

theorem allFines_ok (c : «namespace» mlstring mlstring (Nat × stamp)) (s : SV) (hs : good s) :
    ∀ ps, allFines c s ps = true → allFine c (den s) ps = true
  | [], _ => rfl
  | (p,e) :: ps, h => by
    simp only [allFines, Bool.and_eq_true] at h
    simp only [allFine, Bool.and_eq_true]
    refine ⟨?_, allFines_ok c s hs ps h.2⟩
    rcases pms_ok c p s [] hs with h1 | h1
    · rw [h1] at h; cases h.1
    · rw [← h1]; exact h.1

theorem picks_ok (c : «namespace» mlstring mlstring (Nat × stamp)) (s : SV) (hs : good s) {r} :
    ∀ ps, picks c s ps = some r → pick c (den s) ps = some r
  | [], h => by cases h
  | (p,e) :: ps, h => by
    simp only [picks] at h
    simp only [pick]
    cases hn : nodup (pat_bindings p) with
    | false => rw [hn, cond_false] at h; cases h
    | true =>
      rw [hn, cond_true] at h
      rw [cond_true]
      rcases pms_ok c p s [] hs with h1 | h1
      · rw [h1] at h; cases h
      · rw [← h1]
        cases e1 : pms c p s [] with
        | err => rw [e1] at h; cases h
        | no => rw [e1] at h; exact picks_ok c s hs ps h
        | ok bs =>
          rw [e1] at h
          dsimp only at h ⊢
          cases ha : allFines c s ps with
          | false => rw [ha] at h; cases h
          | true =>
            rw [ha] at h
            rw [allFines_ok c s hs ps ha]
            exact h

theorem pickX {c : «namespace» mlstring mlstring (Nat × stamp)} {w : v} {ps : List (pat × exp)}
    {P : List (varN × v) → exp → Prop} (bs : List (varN × v)) (d : exp)
    (h : pick c w ps = some (bs,d)) (g : P bs d) : ∃ bs d, pick c w ps = some (bs,d) ∧ P bs d := ⟨bs,d,h,g⟩

theorem pickS {c : «namespace» mlstring mlstring (Nat × stamp)} {ps : List (pat × exp)}
    {P : List (varN × v) → exp → Prop} (s : SV) (hs : good s) (bs : List (varN × v)) (d : exp)
    (h : picks c s ps = some (bs,d)) (g : P bs d) : ∃ bs d, pick c (den s) ps = some (bs,d) ∧ P bs d :=
  ⟨bs,d,picks_ok c s hs ps h,g⟩

theorem good_val (u : v) : good (.val u) := by simp only [good]
theorem good_ne {x l : mlstring} (h : x ≠ l) : good (.ne x l) := by simpa only [good] using h
theorem good_con {o : Option stamp} {xs : SVs} (h : goods xs) : good (.con o xs) := by simpa only [good] using h
theorem goods_nil : goods .nil := by simp only [goods]
theorem goods_cons {x : SV} {xs : SVs} (h : good x) (g : goods xs) : goods (.cons x xs) := by
  simp only [goods]; exact ⟨h, g⟩

end Aux.M24PartC
