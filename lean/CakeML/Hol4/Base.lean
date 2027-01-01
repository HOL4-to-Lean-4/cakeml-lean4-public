import CakeML.Hol4.Library
import CakeML.Aux.PartA.Basic
import CakeML.Misc.Misc
open scoped Hol4
/-! HOL4's simplifier uses these facts of its basic theories by itself -/
open HOL
attribute [hol_ss] FUNPOW FRONT LAST MAPi UNZIP ALL_DISTINCT ALOOKUP GENLIST
namespace Hol4Base
variable {α β γ δ : Type}
@[hol_ss] theorem IS_SOME_some (x : α) : IS_SOME (some x) = True := rfl
@[hol_ss] theorem IS_SOME_none : IS_SOME (none : Option α) = False := rfl
@[hol_ss] theorem MAP_some (f : α → β) (x : α) : OPTION_MAP f (some x) = some (f x) := rfl
@[hol_ss] theorem MAP_none (f : α → β) : OPTION_MAP f none = none := rfl
@[hol_ss] theorem MAP2_some (f : α → β → γ) (x : α) (y : β) : OPTION_MAP2 f (some x) (some y) = some (f x y) := rfl
@[hol_ss] theorem MAP2_none (f : α → β → γ) (y : Option β) : OPTION_MAP2 f none y = none := rfl
@[hol_ss] theorem MAP2_none' (f : α → β → γ) (x : Option α) : OPTION_MAP2 f x none = none := by cases x <;> rfl
@[hol_ss] theorem BIND_some (x : α) (f : α → Option β) : OPTION_BIND (some x) f = f x := rfl
@[hol_ss] theorem BIND_none (f : α → Option β) : OPTION_BIND none f = none := rfl
@[hol_ss] theorem JOIN_some (x : Option α) : OPTION_JOIN (some x) = x := rfl
@[hol_ss] theorem JOIN_none : OPTION_JOIN (none : Option (Option α)) = none := rfl
@[hol_ss] theorem ALL_some (P : α → Prop) (x : α) : OPTION_ALL P (some x) = P x := rfl
@[hol_ss] theorem ALL_none (P : α → Prop) : OPTION_ALL P none = True := rfl
@[hol_ss] theorem REL_some (R : α → β → Prop) (x : α) (y : β) : OPTREL R (some x) (some y) = R x y := rfl
@[hol_ss] theorem REL_none (R : α → β → Prop) (y : Option β) : OPTREL R none y = (y = none) := by cases y <;> simp [OPTREL]
@[hol_ss] theorem REL_none' (R : α → β → Prop) (x : Option α) : OPTREL R x none = (x = none) := by cases x <;> simp [OPTREL]
@[hol_ss] theorem ISL_l (x : α) : ISL (.inl x : α ⊕ β) = True := rfl
@[hol_ss] theorem ISL_r (x : β) : ISL (.inr x : α ⊕ β) = False := rfl
@[hol_ss] theorem ISR_l (x : α) : ISR (.inl x : α ⊕ β) = False := rfl
@[hol_ss] theorem ISR_r (x : β) : ISR (.inr x : α ⊕ β) = True := rfl
@[hol_ss] theorem OUTL_l [Nonempty α] (x : α) : OUTL (.inl x : α ⊕ β) = x := rfl
@[hol_ss] theorem OUTR_r [Nonempty β] (x : β) : OUTR (.inr x : α ⊕ β) = x := rfl
@[hol_ss] theorem LIST_TO_SET_cons (x : α) (l : List α) : LIST_TO_SET (x :: l) = INSERT x (LIST_TO_SET l) := by funext y; simp [LIST_TO_SET, INSERT]
@[hol_ss] theorem HD_cons [Nonempty α] (x : α) (l : List α) : HD (x :: l) = x := rfl
@[hol_ss] theorem TL_cons (x : α) (l : List α) : TL (x :: l) = l := rfl
@[hol_ss] theorem TL_nil : TL ([] : List α) = [] := rfl
@[hol_ss] theorem the_some (d x : α) : misc.the d (some x) = x := rfl
@[hol_ss] theorem the_none (d : α) : misc.the d none = d := rfl
@[hol_ss] theorem I_THM (x : α) : I x = x := rfl
@[hol_ss] theorem I_o (f : α → β) : (I ∘ f) = f := rfl
@[hol_ss] theorem o_I (f : α → β) : (f ∘ I) = f := rfl
@[hol_ss] theorem K_o (x : γ) (f : α → β) : (K x ∘ f) = K x := rfl
@[hol_ss] theorem C_THM (f : α → β → γ) (x : β) (y : α) : C f x y = f y x := rfl
@[hol_ss] theorem W_THM (f : α → α → β) (x : α) : W f x = f x x := rfl
@[hol_ss] theorem S_THM (f : α → β → γ) (g : α → β) (x : α) : S f g x = f x (g x) := rfl
@[hol_ss] theorem PRE_0 : PRE 0 = 0 := rfl
@[hol_ss] theorem PRE_SUC (n : Nat) : PRE (n + 1) = n := rfl
@[hol_ss] theorem SWAP_def (x : α) (y : β) : SWAP (x, y) = (y, x) := rfl
@[hol_ss] theorem OPTION_CHOICE_none (x : Option α) : OPTION_CHOICE none x = x := by cases x <;> rfl
@[hol_ss] theorem OPTION_CHOICE_none' (x : Option α) : OPTION_CHOICE x none = x := by cases x <;> rfl
@[hol_ss] theorem OPTION_CHOICE_some (x : α) (y : Option α) : OPTION_CHOICE (some x) y = some x := by cases y <;> rfl
@[hol_ss] theorem OPTION_MAP_EQ_NONE (f : α → β) (x : Option α) : (OPTION_MAP f x = none) = (x = none) := by cases x <;> simp [OPTION_MAP]
@[hol_ss] theorem OPTION_MAP_EQ_NONE' (f : α → β) (x : Option α) : (none = OPTION_MAP f x) = (x = none) := by cases x <;> simp [OPTION_MAP]
@[hol_ss] theorem OPTION_MAP_EQ_SOME (f : α → β) (x : Option α) (y : β) : (OPTION_MAP f x = some y) = ∃ z, x = some z ∧ y = f z := by cases x <;> simp [OPTION_MAP, eq_comm]
@[hol_ss] theorem OPTION_MAP_id (x : Option α) : OPTION_MAP (fun x => x) x = x := by cases x <;> rfl
@[hol_ss] theorem OPTION_MAP_I (x : Option α) : OPTION_MAP I x = x := by cases x <;> rfl
@[hol_ss] theorem IS_SOME_MAP (f : α → β) (x : Option α) : IS_SOME (OPTION_MAP f x) = IS_SOME x := by cases x <;> rfl
@[hol_ss] theorem NOT_IS_SOME (x : Option α) : (¬IS_SOME x) = (x = none) := by cases x <;> simp [IS_SOME]
@[hol_ss] theorem IS_NONE_EQ (x : Option α) : IS_NONE x = (x = none) := by cases x <;> simp [IS_NONE]
@[hol_ss] theorem OPTION_BIND_EQ_NONE (x : Option α) (f : α → Option β) : (OPTION_BIND x f = none) = (x = none ∨ ∃ y, x = some y ∧ f y = none) := by cases x <;> simp [OPTION_BIND]
@[hol_ss] theorem OPTION_BIND_EQ_SOME (x : Option α) (f : α → Option β) (y : β) : (OPTION_BIND x f = some y) = ∃ z, x = some z ∧ f z = some y := by cases x <;> simp [OPTION_BIND]
@[hol_ss] theorem RTC_REFL (R : α → α → Prop) (x : α) : RTC R x x := by constructor
@[hol_ss] theorem UNIV_app (x : α) : UNIV x = True := by simp [UNIV]
@[hol_ss] theorem INSERT_app (x y : α) (s : HOL.set α) : INSERT x s y = (y = x ∨ s y) := rfl
@[hol_ss] theorem EMPTY_app (x : α) : (EMPTY : HOL.set α) x = False := rfl
@[hol_ss] theorem EMPTY_SUBSET (s : HOL.set α) : SUBSET EMPTY s = True := by simp [SUBSET, EMPTY]
@[hol_ss] theorem SUBSET_UNIV (s : HOL.set α) : SUBSET s UNIV = True := by simp [SUBSET, UNIV]
@[hol_ss] theorem SUBSET_EMPTY (s : HOL.set α) : SUBSET s EMPTY = (s = EMPTY) := by
  simp only [SUBSET, EMPTY, eq_iff_iff]; exact ⟨fun h => funext fun x => by simpa [EMPTY] using h x, fun h x hx => by rw [h] at hx; exact hx⟩
@[hol_ss] theorem INSERT_SUBSET (x : α) (s t : HOL.set α) : SUBSET (INSERT x s) t = (t x ∧ SUBSET s t) := by simp [SUBSET, INSERT, or_imp, forall_and]
@[hol_ss] theorem UNION_SUBSET (s t u : HOL.set α) : SUBSET (UNION s t) u = (SUBSET s u ∧ SUBSET t u) := by simp [SUBSET, UNION, or_imp, forall_and]
@[hol_ss] theorem IMAGE_EMPTY (f : α → β) : IMAGE f EMPTY = EMPTY := by funext x; simp [IMAGE, EMPTY]
@[hol_ss] theorem INSERT_ne (x : α) (s : HOL.set α) : (INSERT x s = EMPTY) = False := by
  simp only [eq_iff_iff, iff_false]; intro h; have := congrFun h x; simp [INSERT, EMPTY] at this
@[hol_ss] theorem DISJOINT_EMPTY (s : HOL.set α) : DISJOINT EMPTY s = True := by simp only [DISJOINT, eq_iff_iff, iff_true]; funext x; simp [INTER, EMPTY]
@[hol_ss] theorem DISJOINT_EMPTY' (s : HOL.set α) : DISJOINT s EMPTY = True := by simp only [DISJOINT, eq_iff_iff, iff_true]; funext x; simp [INTER, EMPTY]
@[hol_ss] theorem FLOOKUP_FEMPTY (k : α) : FLOOKUP (FEMPTY : fmap α β) k = none := rfl
@[hol_ss] theorem FDOM_FEMPTY : FDOM (FEMPTY : fmap α β) = EMPTY := by funext x; simp [FDOM, FEMPTY, EMPTY]
@[hol_ss] theorem FDOM_FUPDATE (f : fmap α β) (k : α) (v : β) : FDOM (FUPDATE f (k, v)) = INSERT k (FDOM f) := by
  funext x; simp only [FDOM, FUPDATE, INSERT, eq_iff_iff]; by_cases h : x = k <;> simp [h]
@[hol_ss] theorem FAPPLY_FUPDATE [Nonempty β] (f : fmap α β) (k : α) (v : β) : FAPPLY (FUPDATE f (k, v)) k = v := by simp [FAPPLY, FUPDATE]
@[hol_ss] theorem FUNION_FEMPTY_1 (f : fmap α β) : FUNION FEMPTY f = f := by cases f; rfl
@[hol_ss] theorem FUNION_FEMPTY_2 (f : fmap α β) : FUNION f FEMPTY = f := by
  cases f with | mk l h => simp only [FUNION, FEMPTY, fmap.mk.injEq]; funext x; cases l x <;> rfl
@[hol_ss] theorem SNOC_eq (x : α) (l : List α) : SNOC x l = l ++ [x] := by induction l <;> simp_all [SNOC]
@[hol_ss] theorem NULL_EQ (l : List α) : NULL l = (l = []) := by cases l <;> simp [NULL]
@[hol_ss] theorem LAST_APPEND [Nonempty α] (l : List α) (x : α) : LAST (l ++ [x]) = x := by
  induction l with | nil => rfl | cons h t ih => cases t <;> simp_all [LAST]
@[hol_ss] theorem FRONT_APPEND (l : List α) (x : α) : FRONT (l ++ [x]) = l := by
  induction l with | nil => rfl | cons h t ih => cases t <;> simp_all [FRONT]
@[hol_ss] theorem LENGTH_GENLIST (f : Nat → α) (n : Nat) : (GENLIST f n).length = n := by induction n <;> simp_all [GENLIST, SNOC_eq]
@[hol_ss] theorem LE_MAX (a b c : Nat) : (a ≤ MAX b c) = (a ≤ b ∨ a ≤ c) := by simp only [MAX, eq_iff_iff]; split <;> omega
@[hol_ss] theorem MAX_LE (a b c : Nat) : (MAX b c ≤ a) = (b ≤ a ∧ c ≤ a) := by simp only [MAX, eq_iff_iff]; split <;> omega
@[hol_ss] theorem LT_MAX (a b c : Nat) : (a < MAX b c) = (a < b ∨ a < c) := by simp only [MAX, eq_iff_iff]; split <;> omega
@[hol_ss] theorem MAX_LT (a b c : Nat) : (MAX b c < a) = (b < a ∧ c < a) := by simp only [MAX, eq_iff_iff]; split <;> omega
@[hol_ss] theorem MAX_0 (a : Nat) : MAX a 0 = a := by simp [MAX]
@[hol_ss] theorem MAX_0' (a : Nat) : MAX 0 a = a := by simp only [MAX]; split <;> omega
@[hol_ss] theorem T_and (x : word α) : (-1#(dimindex α)) &&& x = x := by rw [BitVec.neg_one_eq_allOnes]; simp
@[hol_ss] theorem and_T (x : word α) : x &&& (-1#(dimindex α)) = x := by rw [BitVec.neg_one_eq_allOnes]; simp
@[hol_ss] theorem w2n_n2w_0 : w2n (n2w 0 : word α) = 0 := by simp [w2n, n2w]
@[hol_ss] theorem n2w_w2n (x : word α) : n2w (w2n x) = x := by simp [w2n, n2w]
@[hol_ss] theorem w2w_id (x : word α) : w2w x = x := by simp [w2w, w2n, n2w]
@[hol_ss] theorem w2n_11 (x y : word α) : (w2n x = w2n y) = (x = y) := by simp [w2n, BitVec.toNat_inj]
@[hol_ss] theorem FINITE_EMPTY : FINITE (EMPTY : HOL.set α) = True := eq_true .empty
theorem FINITE_sub {s : HOL.set α} (h : FINITE s) : ∀ t, SUBSET t s → FINITE t := by
  induction h with
  | empty => intro t h; rw [SUBSET_EMPTY] at h; rw [h]; exact .empty
  | insert e s _ ih =>
    intro t h
    by_cases he : t e
    · have h1 := ih (DELETE t e) fun x hx => by
        rcases h x hx.1 with h' | h'
        · exact absurd h' hx.2
        · exact h'
      have : t = INSERT e (DELETE t e) := by
        funext x; simp only [INSERT, DELETE, DIFF, EMPTY, eq_iff_iff]; by_cases hx : x = e <;> simp_all
      rw [this]; exact .insert _ _ h1
    · exact ih t fun x hx => by
        rcases h x hx with h' | h'
        · subst h'; exact absurd hx he
        · exact h'
@[hol_ss] theorem FINITE_INSERT (x : α) (s : HOL.set α) : FINITE (INSERT x s) = FINITE s :=
  propext ⟨fun h => FINITE_sub h s fun _ hx => Or.inr hx, .insert x s⟩
@[hol_ss] theorem FINITE_LIST_TO_SET (l : List α) : FINITE (LIST_TO_SET l) = True := by
  refine eq_true ?_
  induction l with
  | nil => exact FINITE_sub .empty _ fun x hx => by simp [LIST_TO_SET] at hx
  | cons h t ih => exact FINITE_sub (.insert h _ ih) _ fun x hx => by simpa [INSERT, LIST_TO_SET] using hx
attribute [hol_ss] Aux.dimindex_8 Aux.dimindex_32 Aux.dimindex_64
end Hol4Base

namespace Hol4
instance litDec : DecidableEq HOL.string := inferInstance
theorem lit_ne (x y : String) (h : @decide _ (litDec (HOL.lit x) (HOL.lit y)) = false) : (HOL.lit x = HOL.lit y) = False :=
  eq_false (@of_decide_eq_false _ (litDec _ _) h)
open Lean Meta in
/-- two different strings, as HOL4's `EVAL` decides them: `"k" = "ts"` is false -/
simproc [hol_ss] litEq (HOL.lit _ = HOL.lit _) := fun e => do
  let .lit (.strVal x) := e.appFn!.appArg!.appArg!.consumeMData | return .continue
  let .lit (.strVal y) := e.appArg!.appArg!.consumeMData | return .continue
  if x == y || !(x ++ y).toList.all (fun (c : Char) => c.toNat < 256) then return .continue
  let r := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false)
  return .done { expr := mkConst ``False, proof? := some (mkApp3 (mkConst ``lit_ne) (mkStrLit x) (mkStrLit y) r) }
end Hol4
