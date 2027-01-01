import CakeML.Hol4.Lists
open scoped Hol4

/-! Facts about finite maps, updates and lookups in lists, and prefixes of given strings, under their HOL4 names. Only theories that import this file see them. -/
open Classical HOL
set_option autoImplicit false
namespace Hol4Facts

theorem EL_APPEND {α : Type} [Nonempty α] (l₁ l₂ : List α) (n : Nat) :
    EL n (APPEND l₁ l₂) = if n < LENGTH l₁ then EL n l₁ else EL (n - LENGTH l₁) l₂ := by
  induction l₁ generalizing n with
  | nil => simp [APPEND]
  | cons h t ih => cases n with
    | zero => simp [EL, HD, APPEND]
    | succ n => simpa [EL, TL, APPEND] using ih n
theorem EL_REPLICATE {α : Type} [Nonempty α] (m n : Nat) (x : α) : n < m → EL n (REPLICATE m x) = x := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => cases n with
    | zero => simp [REPLICATE, List.replicate_succ, EL, HD]
    | succ n => intro h; simpa [REPLICATE, List.replicate_succ, EL, TL] using ih n (by omega)
theorem EL_LUPDATE {α : Type} [Nonempty α] (ys : List α) (x : α) (i k : Nat) :
    EL i (LUPDATE x k ys) = if i = k ∧ k < LENGTH ys then x else EL i ys := by
  induction ys generalizing i k with
  | nil => cases k <;> simp [LUPDATE]
  | cons h t ih => cases k <;> cases i <;> simp [LUPDATE, EL, TL, HD, ih]
theorem MAP_GENLIST {α β : Type} (f : α → β) (g : Nat → α) (n : Nat) : MAP f (GENLIST g n) = GENLIST (f ∘ g) n := by
  have s : ∀ (x : α) l, MAP f (SNOC x l) = SNOC (f x) (MAP f l) := by intro x l; induction l <;> simp_all [SNOC]
  induction n <;> simp_all [GENLIST]
theorem MEM_GENLIST {α : Type} (f : Nat → α) (n : Nat) (x : α) : MEM x (GENLIST f n) = ∃ m, m < n ∧ x = f m := by
  have s : ∀ (y : α) l, (x ∈ SNOC y l) = (x = y ∨ x ∈ l) := by
    intro y l; induction l with | nil => simp [SNOC] | cons h t ih => simp [SNOC, ih, or_left_comm]
  induction n with
  | zero => simp [GENLIST]
  | succ n ih =>
    simp only [MEM] at *; simp only [GENLIST, s, ih, eq_iff_iff]
    constructor
    · rintro (h | ⟨m, h, e⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨m, by omega, e⟩
    · rintro ⟨m, h, e⟩; by_cases q : m = n
      · exact .inl (q ▸ e)
      · exact .inr ⟨m, by omega, e⟩
theorem ZIP_APPEND {α β : Type} (a c : List α) (b d : List β) :
    LENGTH a = LENGTH b → ZIP (APPEND a c, APPEND b d) = APPEND (ZIP (a, b)) (ZIP (c, d)) := by
  induction a generalizing b with
  | nil => cases b <;> simp [ZIP, APPEND]
  | cons h t ih => cases b with
    | nil => simp
    | cons h' t' => intro e; simpa [ZIP, APPEND] using ih t' (by simpa using e)
theorem ZIP_SNOC {α β : Type} (l₁ : List α) (l₂ : List β) (x₁ : α) (x₂ : β) :
    LENGTH l₁ = LENGTH l₂ → ZIP (SNOC x₁ l₁, SNOC x₂ l₂) = SNOC (x₁, x₂) (ZIP (l₁, l₂)) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [ZIP, SNOC]
  | cons h t ih => cases l₂ with
    | nil => simp
    | cons h' t' => intro e; simpa [ZIP, SNOC] using ih t' (by simpa using e)
theorem REVERSE_SNOC_DEF {α : Type} : REVERSE ([] : List α) = [] ∧ ∀ (x : α) l, REVERSE (x :: l) = SNOC x (REVERSE l) := by
  have s : ∀ (x : α) l, SNOC x l = l ++ [x] := by intro x l; induction l <;> simp_all [SNOC]
  exact ⟨rfl, fun x l => by simp [s]⟩
theorem MEM_TL {α : Type} (l : List α) (x : α) : MEM x (TL l) → MEM x l := by cases l <;> simp [TL]; exact Or.inr
theorem LENGTH_EQ_1 {α : Type} (l : List α) : (LENGTH l = 1) = ∃ x, l = [x] := propext List.length_eq_one_iff
theorem LAST_REVERSE {α : Type} [Nonempty α] (l : List α) : ¬l = [] → LAST (REVERSE l) = HD l := by
  have s : ∀ (x : α) l, LAST (l ++ [x]) = x := by
    intro x l; induction l with
    | nil => simp [LAST]
    | cons h t ih => cases t <;> simp_all [LAST]
  cases l <;> simp [s, HD]
theorem MAPi_CONG {α β : Type} (l₁ l₂ : List α) (f₁ f₂ : Nat → α → β) :
    (l₁ = l₂ ∧ ∀ x n, MEM x l₂ → f₁ n x = f₂ n x) → MAPi f₁ l₁ = MAPi f₂ l₂ := by
  rintro ⟨rfl, h⟩
  induction l₁ generalizing f₁ f₂ with
  | nil => simp [MAPi]
  | cons a t ih => simp only [MAPi]; rw [h a 0 (by simp)]; congr 1; exact ih _ _ fun x n m => h x _ (by simp_all)
theorem IS_SOME_EQ_NOT_NONE {α : Type} (x : Option α) : IS_SOME x = ¬x = none := by cases x <;> simp [IS_SOME]
theorem ALOOKUP_app {α β : Type} (l₁ l₂ : List (α × β)) (k : α) :
    ALOOKUP (l₁ ++ l₂) k = match ALOOKUP l₁ k with | none => ALOOKUP l₂ k | some v => some v := by
  induction l₁ with
  | nil => simp [ALOOKUP]
  | cons h t ih => obtain ⟨a, b⟩ := h; simp only [List.cons_append, ALOOKUP]; split <;> simp_all
theorem alookup_distinct_reverse {α β : Type} (l : List (α × β)) (k : α) :
    ALL_DISTINCT (MAP Prod.fst l) → ALOOKUP (REVERSE l) k = ALOOKUP l k := by
  have n : ∀ l : List (α × β), ¬MEM k (MAP Prod.fst l) → ALOOKUP l k = none := by
    intro l h; induction l with
    | nil => rfl
    | cons a t ih => obtain ⟨a, b⟩ := a; simp only [MEM, MAP, List.map_cons, List.mem_cons, not_or] at *; simp [ALOOKUP, ih h.2, Ne.symm h.1]
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨a, b⟩ := a
    intro h; simp only [ALL_DISTINCT, MAP, List.map_cons] at h
    simp only [REVERSE, List.reverse_cons, ALOOKUP_app, ALOOKUP] at *; rw [ih h.2]
    by_cases e : a = k
    · subst e; rw [n t h.1]
    · simp [e]; cases ALOOKUP t k <;> rfl
theorem FLOOKUP_FUPD {α β : Type} (f : fmap α β) (p : α × β) (k : α) : FLOOKUP (FUPDATE f p) k = if k = p.1 then some p.2 else FLOOKUP f k := rfl
theorem flookup_fupdate_list {α β : Type} (l : List (α × β)) (k : α) (m : fmap α β) :
    FLOOKUP (FUPDATE_LIST m l) k = match ALOOKUP (REVERSE l) k with | none => FLOOKUP m k | some v => some v := by
  induction l generalizing m with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨a, b⟩ := a
    have := ih (FUPDATE m (a, b)); simp only [FUPDATE_LIST, REVERSE, List.foldl_cons, List.reverse_cons, ALOOKUP_app, ALOOKUP] at *
    rw [this, FLOOKUP_FUPD]; cases ALOOKUP t.reverse k <;> by_cases e : a = k <;> simp [e, Ne.symm, eq_comm]
theorem flookup_update_list_some {α β : Type} (m : fmap α β) (l : List (α × β)) (k : α) (v : β) :
    (FLOOKUP (FUPDATE_LIST m l) k = some v) =
      (ALOOKUP (REVERSE l) k = some v ∨ ALOOKUP (REVERSE l) k = none ∧ FLOOKUP m k = some v) := by
  rw [flookup_fupdate_list]; cases ALOOKUP (REVERSE l) k <;> simp
theorem FUPDATE_LIST_APPEND {α β : Type} (fm : fmap α β) (l₁ l₂ : List (α × β)) :
    FUPDATE_LIST fm (APPEND l₁ l₂) = FUPDATE_LIST (FUPDATE_LIST fm l₁) l₂ := by simp [FUPDATE_LIST, APPEND]
theorem FUPDATE_LIST_THM {α β : Type} (f : fmap α β) :
    FUPDATE_LIST f [] = f ∧ ∀ h t, FUPDATE_LIST f (h :: t) = FUPDATE_LIST (FUPDATE f h) t := ⟨rfl, fun _ _ => rfl⟩
theorem look_app {α β : Type} [Nonempty β] {f : fmap α β} {x : α} {y : β} : f.look x = some y ↔ FDOM f x ∧ FAPPLY f x = y := by
  cases h : f.look x <;> simp [FDOM, FAPPLY, h]
theorem TO_FLOOKUP {α β : Type} [Nonempty β] :
    (∀ (f : fmap α β) x, IN x (FDOM f) = IS_SOME (FLOOKUP f x)) ∧ ∀ (f : fmap α β) y, IN y (FRANGE f) = ∃ x, FLOOKUP f x = some y := by
  refine ⟨fun f x => ?_, fun f y => ?_⟩
  · simp only [IN, FDOM, FLOOKUP]; cases f.look x <;> simp [IS_SOME]
  · simp only [IN, FRANGE, FLOOKUP, look_app]
theorem FRANGE_FLOOKUP {α β : Type} [Nonempty β] (f : fmap α β) (v : β) : IN v (FRANGE f) = ∃ k, FLOOKUP f k = some v := TO_FLOOKUP.2 f v
theorem FINITE_MAP_LOOKUP_RANGE {α β : Type} [Nonempty β] (f : fmap α β) (x : α) (y : β) : FLOOKUP f x = some y → IN y (FRANGE f) :=
  fun h => (FRANGE_FLOOKUP f y).mpr ⟨x, h⟩
theorem SUBMAP_FLOOKUP_EQN {α β : Type} [Nonempty β] (f g : fmap α β) :
    SUBMAP f g = ∀ x y, FLOOKUP f x = some y → FLOOKUP g x = some y := by
  simp only [SUBMAP, FLOOKUP, look_app, eq_iff_iff]
  exact ⟨fun h x y ⟨a, b⟩ => ⟨(h x a).1, (h x a).2 ▸ b⟩, fun h x a => ⟨(h x _ ⟨a, rfl⟩).1, (h x _ ⟨a, rfl⟩).2.symm⟩⟩
theorem SUBSET_THM {α : Type} (P Q : HOL.set α) : SUBSET P Q → ∀ x, IN x P → IN x Q := fun h x => h x
theorem FRANGE_DOMSUB_SUBSET {α β : Type} [Nonempty β] (f : fmap α β) (k : α) : SUBSET (FRANGE (fdomsub f k)) (FRANGE f) := by
  intro y hy; have hy := (FRANGE_FLOOKUP _ y).mp hy; refine (FRANGE_FLOOKUP f y).mpr ?_
  obtain ⟨x, h⟩ := hy; refine ⟨x, ?_⟩; revert h
  simp only [fdomsub, DRESTRICT, FLOOKUP]; split <;> simp
@[hol_ss] theorem FRANGE_FUPDATE_DOMSUB {α β : Type} [Nonempty β] (f : fmap α β) (k : α) (v : β) : FRANGE (FUPDATE f (k, v)) = INSERT v (FRANGE (fdomsub f k)) := FRANGE_FUPDATE f k v
end Hol4Facts

namespace Hol4
theorem pre_ne (x y : HOL.string) (n : Nat) (s t : HOL.string) (h : @decide _ (litDec (x.take n) (y.take n)) = false)
    (a : Nat.ble n x.length = true) (b : Nat.ble n y.length = true) : (x ++ s = y ++ t) = False :=
  eq_false fun e => (@of_decide_eq_false _ (litDec _ _) h) (by
    have := congrArg (List.take n) e
    rwa [List.take_append_of_le_length (Nat.le_of_ble_eq_true a), List.take_append_of_le_length (Nat.le_of_ble_eq_true b)] at this)
theorem isPREFIX_iff {α : Type} (x y : List α) : HOL.isPREFIX x y ↔ ∃ s, y = x ++ s := by
  induction x generalizing y with
  | nil => simp [HOL.isPREFIX]
  | cons h t ih => cases y <;> simp [HOL.isPREFIX, ih, eq_comm]
theorem pre_not (x y : HOL.string) (n : Nat) (t : HOL.string) (h : @decide _ (litDec (x.take n) (y.take n)) = false)
    (a : Nat.ble n x.length = true) (b : Nat.ble n y.length = true) : HOL.isPREFIX x (y ++ t) = False :=
  eq_false fun e => by obtain ⟨s, e⟩ := (isPREFIX_iff _ _).mp e; exact (pre_ne x y n s t h a b).mp e.symm
theorem pre_not' (x y : HOL.string) (n : Nat) (h : @decide _ (litDec (x.take n) (y.take n)) = false)
    (a : Nat.ble n x.length = true) (b : Nat.ble n y.length = true) : HOL.isPREFIX x y = False := by
  have := pre_not x y n [] h a b; rwa [List.append_nil] at this
theorem ne_app (x y : HOL.string) (n : Nat) (s : HOL.string) (h : @decide _ (litDec (x.take n) (y.take n)) = false)
    (a : Nat.ble n x.length = true) (b : Nat.ble n y.length = true) : (x ++ s = y) = False ∧ (y = x ++ s) = False := by
  have := pre_ne x y n s [] h a b; rw [List.append_nil] at this; exact ⟨this, eq_false fun e => this.mp e.symm⟩
@[hol_ss] theorem isPREFIX_same {α : Type} (x t : List α) : HOL.isPREFIX x (x ++ t) = True := eq_true ((isPREFIX_iff _ _).mpr ⟨t, rfl⟩)
open Lean Meta in
/-- `lit "abc"`, alone or before `++`: the text and what follows it -/
def litPrefix? (e : Expr) : Option (String × Expr × Option Expr) :=
  let l? (e : Expr) : Option String := if e.isAppOfArity ``HOL.lit 1 then match e.appArg!.consumeMData with | .lit (.strVal s) => some s | _ => none else none
  match l? e with
  | some s => some (s, e, none)
  | none =>
    if e.isAppOfArity ``HAppend.hAppend 6 then (l? e.appFn!.appArg!).map fun s => (s, e.appFn!.appArg!, some e.appArg!)
    else if e.isAppOfArity ``List.append 3 then (l? e.appFn!.appArg!).map fun s => (s, e.appFn!.appArg!, some e.appArg!) else none
/-- the length of the part that shows the difference, if there is one -/
def differAt? (x y : String) : Option Nat := Id.run do
  let a := x.toList; let b := y.toList
  unless (a ++ b).all fun c => c.toNat < 256 do return none
  for i in [0:min a.length b.length] do if a[i]! != b[i]! then return some (i + 1)
  return none
open Lean Meta in
def boolRfl (b : Bool) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst (if b then ``true else ``false))
open Lean Meta in
/-- `"dfy_" ++ s = "v" ++ t` is false, as HOL4 finds by comparing the characters -/
simproc [hol_ss] litAppEq (@Eq (List HOL.char) _ _) := fun e => do
  let some (x, a, s?) := litPrefix? e.appFn!.appArg! | return .continue
  let some (y, b, t?) := litPrefix? e.appArg! | return .continue
  let some n := differAt? x y | return .continue
  let n := mkNatLit n; let f := boolRfl false; let t := boolRfl true
  match s?, t? with
  | some s, some r => return .done { expr := mkConst ``False, proof? := some (mkAppN (mkConst ``pre_ne) #[a, b, n, s, r, f, t, t]) }
  | some s, none => return .done { expr := mkConst ``False, proof? := some (← mkAppM ``And.left #[mkAppN (mkConst ``ne_app) #[a, b, n, s, f, t, t]]) }
  | none, some s => return .done { expr := mkConst ``False, proof? := some (← mkAppM ``And.right #[mkAppN (mkConst ``ne_app) #[b, a, n, s, f, t, t]]) }
  | none, none => return .continue
open Lean Meta in
/-- `isPREFIX "v" ("dfy_" ++ s)` is false -/
simproc [hol_ss] litIsPrefix (HOL.isPREFIX _ _) := fun e => do
  let some (x, a, none) := litPrefix? e.appFn!.appArg! | return .continue
  let some (y, b, t?) := litPrefix? e.appArg! | return .continue
  let some n := differAt? x y | return .continue
  let n := mkNatLit n; let f := boolRfl false; let t := boolRfl true
  match t? with
  | some s => return .done { expr := mkConst ``False, proof? := some (mkAppN (mkConst ``pre_not) #[a, b, n, s, f, t, t]) }
  | none => return .done { expr := mkConst ``False, proof? := some (mkAppN (mkConst ``pre_not') #[a, b, n, f, t, t]) }
example (s t : HOL.string) : ¬(HOL.lit "dfy_" ++ s = HOL.lit "v" ++ t) ∧ ¬HOL.isPREFIX (HOL.lit "v") (HOL.lit "dfy_" ++ s) ∧ ¬HOL.isPREFIX (HOL.lit "v") (HOL.lit " arr") ∧ ¬HOL.lit " a" = HOL.lit "v" ++ t ∧ HOL.isPREFIX (HOL.lit "v") (HOL.lit "v" ++ s) := by
  simp only [hol_ss]; try simp
end Hol4
