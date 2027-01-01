/-
  HOL4 library: finite_map (type 'a |-> 'b) and alist.
  `fmap α β` is a partial function α → Option β with finite support; equality is extensional
  (same domain, same values), as for HOL4 finite maps.
-/
import CakeML.Prelude.PredSet
open Classical

noncomputable section

namespace HOL

/- HOL4: finite_map$fmap (type 'a |-> 'b): functions 'a -> 'b + one with finitely many INL values -/
structure fmap (α β : Type) where
  look : α → Option β
  finite : ∃ l : List α, ∀ x, (look x).isSome → x ∈ l

instance {α β : Type} : Nonempty (fmap α β) := ⟨⟨fun _ => none, ⟨[], by intro x h; simp at h⟩⟩⟩

/-- Unspecified value of `f ' x` for `x ∉ FDOM f` (HOL4: `OUTL (INR one)`, the same for every map and key). -/
def FAPPLY_unspec {β : Type} [Nonempty β] : β := OUTL (Sum.inr ())

/- HOL4: finite_map$FEMPTY: FEMPTY = fmap_ABS (\a. INR one) -/
def FEMPTY {α β : Type} : fmap α β := ⟨fun _ => none, ⟨[], by intro x h; simp at h⟩⟩
/- HOL4: finite_map$FDOM: FDOM f x = ISL (fmap_REP f x) -/
def FDOM {α β : Type} (f : fmap α β) : set α := fun x => (f.look x).isSome
/- HOL4: finite_map$FAPPLY (written f ' x): FAPPLY f x = OUTL (fmap_REP f x) -/
def FAPPLY {α β : Type} [Nonempty β] (f : fmap α β) (x : α) : β :=
  match f.look x with
  | some y => y
  | none => FAPPLY_unspec
/- HOL4: finite_map$FUPDATE (written f |+ (x,y)): FUPDATE f (x,y) = fmap_ABS (\a. if a = x then INL y else fmap_REP f a) -/
def FUPDATE {α β : Type} (f : fmap α β) (p : α × β) : fmap α β :=
  ⟨fun a => if a = p.1 then some p.2 else f.look a, by
    obtain ⟨l, hl⟩ := f.finite
    refine ⟨p.1 :: l, fun x hx => ?_⟩
    by_cases h : x = p.1
    · simp [h]
    · simp [h] at hx; exact List.mem_cons_of_mem _ (hl x hx)⟩
/- HOL4: finite_map$FLOOKUP: FLOOKUP f x = if x IN FDOM f then SOME (f ' x) else NONE -/
def FLOOKUP {α β : Type} (f : fmap α β) (x : α) : Option β := f.look x
/- HOL4: finite_map$FUPDATE_LIST (written f |++ l): FUPDATE_LIST = FOLDL FUPDATE -/
def FUPDATE_LIST {α β : Type} (f : fmap α β) (l : List (α × β)) : fmap α β := l.foldl FUPDATE f
/- HOL4: finite_map$SUBMAP (written f ⊑ g): !x. x IN FDOM f ==> x IN FDOM g /\ (f ' x = g ' x) -/
def SUBMAP {α β : Type} [Nonempty β] (f g : fmap α β) : Prop :=
  ∀ x, FDOM f x → FDOM g x ∧ FAPPLY f x = FAPPLY g x
/- HOL4: finite_map$FRANGE: FRANGE f = {y | ?x. x IN FDOM f /\ (f ' x = y)} -/
def FRANGE {α β : Type} [Nonempty β] (f : fmap α β) : set β := fun y => ∃ x, FDOM f x ∧ FAPPLY f x = y
/- HOL4: finite_map$FEVERY: FEVERY P f = !x. x IN FDOM f ==> P (x, f ' x) -/
def FEVERY {α β : Type} [Nonempty β] (P : α × β → Prop) (f : fmap α β) : Prop :=
  ∀ x, FDOM f x → P (x, FAPPLY f x)
/- HOL4: finite_map$DRESTRICT (specification): FDOM (DRESTRICT f r) = FDOM f INTER r /\
     !x. DRESTRICT f r ' x = if x IN FDOM f INTER r then f ' x else FEMPTY ' x -/
def DRESTRICT {α β : Type} (f : fmap α β) (r : set α) : fmap α β :=
  ⟨fun x => if r x then f.look x else none, by
    obtain ⟨l, hl⟩ := f.finite
    refine ⟨l, fun x hx => ?_⟩
    by_cases h : r x
    · simp [h] at hx; exact hl x hx
    · simp [h] at hx⟩
/- HOL4: finite_map$fdomsub (written f \\ k): fdomsub fm k = DRESTRICT fm (COMPL {k}) -/
def fdomsub {α β : Type} (fm : fmap α β) (k : α) : fmap α β := DRESTRICT fm (COMPL (INSERT k EMPTY))
/- HOL4: finite_map$FUNION (written f ⊌ g; specification): FDOM (FUNION f g) = FDOM f UNION FDOM g /\
     !x. FUNION f g ' x = if x IN FDOM f then f ' x else g ' x -/
def FUNION {α β : Type} (f g : fmap α β) : fmap α β :=
  ⟨fun x => match f.look x with | some y => some y | none => g.look x, by
    obtain ⟨l1, h1⟩ := f.finite
    obtain ⟨l2, h2⟩ := g.finite
    refine ⟨l1 ++ l2, fun x hx => ?_⟩
    cases hf : f.look x with
    | some y => exact List.mem_append_left _ (h1 x (by simp [hf]))
    | none => simp [hf] at hx; exact List.mem_append_right _ (h2 x hx)⟩
/- HOL4: finite_map$o_f (written f o_f g; specification): FDOM (f o_f g) = FDOM g /\
     !x. x IN FDOM (f o_f g) ==> ((f o_f g) ' x = f (g ' x)) -/
def o_f {α β γ : Type} (f : β → γ) (g : fmap α β) : fmap α γ :=
  ⟨fun x => (g.look x).map f, by
    obtain ⟨l, hl⟩ := g.finite
    exact ⟨l, fun x hx => hl x (by cases h : g.look x <;> simp_all)⟩⟩
/- HOL4: finite_map$FDIFF: FDIFF f1 s = DRESTRICT f1 (COMPL s) -/
def FDIFF {α β : Type} (f1 : fmap α β) (s : set α) : fmap α β := DRESTRICT f1 (COMPL s)
/- HOL4: finite_map$FCARD: FCARD fm = CARD (FDOM fm) -/
def FCARD {α β : Type} (fm : fmap α β) : Nat := CARD (FDOM fm)
/- HOL4: finite_map$fmap_rel -/
def fmap_rel {α β γ : Type} [Nonempty β] [Nonempty γ] (R : β → γ → Prop) (f1 : fmap α β) (f2 : fmap α γ) : Prop :=
  FDOM f2 = FDOM f1 ∧ ∀ x, FDOM f1 x → R (FAPPLY f1 x) (FAPPLY f2 x)
/-- Unspecified `FUN_FMAP f P` for infinite `P`. -/
opaque FUN_FMAP_unspec {α β : Type} : (α → β) → set α → fmap α β
/- HOL4: finite_map$FUN_FMAP (specification): FINITE P ==> FDOM (FUN_FMAP f P) = P /\
     !x. x IN P ==> FUN_FMAP f P ' x = f x -/
def FUN_FMAP {α β : Type} (f : α → β) (P : set α) : fmap α β :=
  if h : FINITE P then
    ⟨fun x => if P x then some (f x) else none, by
      have key : ∀ s : set α, FINITE s → ∃ l : List α, ∀ x, s x → x ∈ l := by
        intro s hs
        induction hs with
        | empty => exact ⟨[], fun x hx => False.elim hx⟩
        | insert e s _ ih =>
          obtain ⟨l, hl⟩ := ih
          exact ⟨e :: l, fun x hx => by
            rcases hx with hx | hx
            · simp [hx]
            · exact List.mem_cons_of_mem _ (hl x hx)⟩
      obtain ⟨l, hl⟩ := key P h
      exact ⟨l, fun x hx => by
        by_cases hp : P x
        · exact hl x hp
        · simp [hp] at hx⟩⟩
  else FUN_FMAP_unspec f P
/-- Unspecified values of `MAP_KEYS f fm` when `f` is not injective on `FDOM fm`. -/
opaque MAP_KEYS_unspec {α β γ : Type} [Nonempty γ] : (α → β) → fmap α γ → β → γ
/- HOL4: finite_map$MAP_KEYS (specification): FDOM (MAP_KEYS f fm) = IMAGE f (FDOM fm) /\
     (INJ f (FDOM fm) UNIV ==> !x. x IN FDOM fm ==> (MAP_KEYS f fm ' (f x) = fm ' x)) -/
def MAP_KEYS {α β γ : Type} [Nonempty α] [Nonempty γ] (f : α → β) (fm : fmap α γ) : fmap β γ :=
  ⟨fun y => if IMAGE f (FDOM fm) y then
      (if INJ f (FDOM fm) UNIV then some (FAPPLY fm (Classical.epsilon (fun x => FDOM fm x ∧ f x = y)))
       else some (MAP_KEYS_unspec f fm y))
    else none, by
    obtain ⟨l, hl⟩ := fm.finite
    refine ⟨l.map f, fun y hy => ?_⟩
    by_cases h : IMAGE f (FDOM fm) y
    · obtain ⟨x, hx1, hx2⟩ := h
      subst hx1
      exact List.mem_map_of_mem (hl x hx2)
    · simp [h] at hy⟩
/- HOL4: finite_map$fmap_size: fmap_size kz vz fm = SIGMA (\k. kz k + vz (fm ' k)) (FDOM fm) -/
def fmap_size {α β : Type} [Nonempty β] (kz : α → Nat) (vz : β → Nat) (fm : fmap α β) : Nat :=
  SUM_IMAGE (fun k => kz k + vz (FAPPLY fm k)) (FDOM fm)

/-! alist -/

/- HOL4: alist$ALOOKUP: ALOOKUP [] q = NONE /\ ALOOKUP ((x,y)::t) q = if x = q then SOME y else ALOOKUP t q -/
def ALOOKUP {α β : Type} : List (α × β) → α → Option β
  | [], _ => none
  | (x, y) :: t, q => if x = q then some y else ALOOKUP t q
/- HOL4: alist$alist_to_fmap: alist_to_fmap s = FOLDR (\(k,v) f. f |+ (k,v)) FEMPTY s -/
def alist_to_fmap {α β : Type} (s : List (α × β)) : fmap α β := s.foldr (fun kv f => FUPDATE f kv) FEMPTY
/- HOL4: alist$AFUPDKEY -/
def AFUPDKEY {α β : Type} (k : α) (f : β → β) : List (α × β) → List (α × β)
  | [] => []
  | (k', v) :: rest => if k = k' then (k, f v) :: rest else (k', v) :: AFUPDKEY k f rest
/- HOL4: alist$ADELKEY: ADELKEY k alist = FILTER (\p. FST p <> k) alist -/
def ADELKEY {α β : Type} (k : α) (alist : List (α × β)) : List (α × β) := FILTER (fun p => p.1 ≠ k) alist
/- HOL4: alist$alist_range: alist_range m = { v | ?k. ALOOKUP m k = SOME v } -/
def alist_range {α β : Type} (m : List (α × β)) : set β := fun v => ∃ k, ALOOKUP m k = some v

end HOL

end
