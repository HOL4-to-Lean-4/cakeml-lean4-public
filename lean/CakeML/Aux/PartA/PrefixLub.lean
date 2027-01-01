import CakeML.Prelude.PrefixLub
import CakeML.Semantics.Proofs.SemanticsProps

/-! `build_lprefix_lub` builds the least upper bound position by position, as HOL4 does. For a chain it is the least upper bound
    (HOL4 `build_lprefix_lub_thm`); two sets that extend each other have the same one, also when they are no chains. -/

open Classical HOL
noncomputable section
namespace Aux.PrefixLub
open Aux.M5PartC
variable {α β : Type}

theorem tlCons (a : α) (b : llist α) : LTL (LCONS a b) = some b := by
  unfold LTL LHD llist_rep
  simp only [consRep, if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  unfold llist_abs
  rw [dif_pos b.ok]

theorem nthRep (n : Nat) (xs : llist α) : LNTH n xs = xs.rep n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [LNTH]
    rcases splitLL xs with rfl | ⟨a,b,rfl⟩
    · have h : LTL (LNIL : llist α) = none := by simp [LTL,LHD,llist_rep,nilRep]
      rw [h,nilRep]; rfl
    · rw [tlCons, OPTION_MAP, OPTION_JOIN, ih, consRep]
      simp

theorem unfoldRep (f : β → Option (β × α)) (x : β) (n : Nat) :
    (LUNFOLD f x).rep n =
    OPTION_MAP Prod.snd (FUNPOW (fun m => OPTION_BIND m (fun p => f p.1)) n (f x)) := by
  unfold LUNFOLD llist_abs
  rw [dif_pos]
  · intro k
    generalize f x = a
    induction k generalizing a with
    | zero => cases a <;> simp [FUNPOW, OPTION_MAP, OPTION_BIND]
    | succ k ih => exact ih _

theorem lprefix_chain_nth_spec {α : Type} {ls : set (llist α)} {n : Nat} {x : α}
    (h : lprefix_chain_nth n ls = some x) : ∃ l, ls l ∧ HOL.LNTH n l = some x := by
  unfold lprefix_chain_nth HOL.option_some at h
  split at h
  · cases h
    exact Classical.epsilon_spec ‹∃ y, ∃ l, ls l ∧ HOL.LNTH n l = some y›
  · contradiction

theorem nth_none_no_witness {α : Type} {ls : set (llist α)} {n : Nat}
    (h : lprefix_chain_nth n ls = none) :
    ¬ ∃ l, ls l ∧ l.rep n ≠ none := by
  intro e
  obtain ⟨l, hl, hn⟩ := e
  cases he : l.rep n with
  | none => contradiction
  | some x =>
    have hex : ∃ x, ∃ l, ls l ∧ HOL.LNTH n l = some x :=
      ⟨x, l, hl, (nthRep n l).trans he⟩
    unfold lprefix_chain_nth HOL.option_some at h
    rw [dif_pos hex] at h
    contradiction

theorem nth_some_witness {α : Type} {ls : set (llist α)} {n : Nat} {x : α}
    (h : lprefix_chain_nth n ls = some x) :
    ∃ l, ls l ∧ l.rep n = some x := by
  obtain ⟨l, hl, hn⟩ := lprefix_chain_nth_spec h
  exact ⟨l, hl, (nthRep n l).symm.trans hn⟩

theorem nth_none_next {α : Type} {ls : set (llist α)} {n : Nat}
    (h : lprefix_chain_nth n ls = none) : lprefix_chain_nth (n+1) ls = none := by
  cases e : lprefix_chain_nth (n+1) ls with
  | none => rfl
  | some a =>
    obtain ⟨l,hl,he⟩ := nth_some_witness e
    exact (nth_none_no_witness h ⟨l,hl,fun hn => by rw [l.ok n hn] at he; contradiction⟩).elim

/-- At position k the step stores k+1. A missing value persists at every later step. -/
theorem build_lprefix_lub_lem {α : Type} (ls : set (llist α)) (start n : Nat) :
    LNTH n (LUNFOLD (build_lprefix_lub_f ls) start) = lprefix_chain_nth (start+n) ls := by
  let f := build_lprefix_lub_f ls
  let step := fun m => OPTION_BIND m (fun p : Nat × α => f p.1)
  have next (k : Nat) : step (f k) = f (k+1) := by
    unfold step f build_lprefix_lub_f
    cases e : lprefix_chain_nth k ls with
    | none => rw [nth_none_next e]; rfl
    | some a => rfl
  have iter (k m : Nat) : FUNPOW step m (f k) = f (k+m) := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih => rw [FUNPOW, next, ih, show k+1+m = k+m.succ by omega]
  have rep : (fun m => OPTION_MAP Prod.snd (FUNPOW step m (f start))) =
      (fun m => lprefix_chain_nth (start+m) ls) := by
    funext m
    rw [iter]
    unfold f build_lprefix_lub_f
    cases lprefix_chain_nth (start+m) ls <;> rfl
  rw [nthRep, LUNFOLD]
  change (llist_abs (fun m => OPTION_MAP Prod.snd (FUNPOW step m (f start)))).rep n = _
  rw [rep, llist_abs, dif_pos]
  exact fun _ h => nth_none_next h

theorem build_lprefix_lub_rep {α : Type} (ls : set (llist α)) (n : Nat) :
    (build_lprefix_lub ls).rep n = lprefix_chain_nth n ls := by
  rw [← nthRep, build_lprefix_lub, build_lprefix_lub_lem, Nat.zero_add]

theorem build_lprefix_lub_thm {α : Type} {ls : set (llist α)}
    (hc : lprefix_chain ls) : lprefix_lub ls (build_lprefix_lub ls) := by
  constructor
  · intro l hl
    apply (belowIff _ _).mpr
    intro n x hx
    rw [build_lprefix_lub_rep]
    cases e : lprefix_chain_nth n ls with
    | none => exact (nth_none_no_witness e ⟨l, hl, by simp [hx]⟩).elim
    | some y =>
      obtain ⟨m,hm,hy⟩ := nth_some_witness e
      rcases hc l m hl hm with p | p
      · exact hy.symm.trans ((belowIff _ _).mp p n x hx)
      · exact ((belowIff _ _).mp p n y hy).symm.trans hx
  · intro ub hub
    apply (belowIff _ _).mpr
    intro n x hx
    rw [build_lprefix_lub_rep] at hx
    obtain ⟨l,hl,he⟩ := nth_some_witness hx
    exact (belowIff _ _).mp (hub l hl) n x he

theorem lprefix_lub_unique {α : Type} {ls : set (llist α)} {a b : llist α}
    (ha : lprefix_lub ls a) (hb : lprefix_lub ls b) : a = b := by
  have ab := (belowIff _ _).mp (ha.2 _ hb.1)
  have ba := (belowIff _ _).mp (hb.2 _ ha.1)
  apply lext
  intro n
  cases e : a.rep n with
  | some x => exact (ab n x e).symm
  | none =>
    cases h : b.rep n with
    | none => rfl
    | some y => exact e.symm.trans (ba n y h)

/-- Mutual prefix extension preserves the entire predicate passed to choice.
    Neither set needs to be a chain. -/
theorem build_lprefix_lub_congr {α : Type} {a b : set (llist α)}
    (ab : ∀ x, a x → ∃ y, b y ∧ LPREFIX x y)
    (ba : ∀ x, b x → ∃ y, a y ∧ LPREFIX x y) :
    build_lprefix_lub a = build_lprefix_lub b := by
  apply lext
  intro n
  rw [build_lprefix_lub_rep, build_lprefix_lub_rep]
  have mono {s t : set (llist α)} (st : ∀ x, s x → ∃ y, t y ∧ LPREFIX x y)
      (v : α) : (∃ x, s x ∧ LNTH n x = some v) → ∃ y, t y ∧ LNTH n y = some v := by
    rintro ⟨x,hx,e⟩
    obtain ⟨y,hy,p⟩ := st x hx
    simp only [nthRep] at e ⊢
    exact ⟨y,hy,(belowIff _ _).mp p n v e⟩
  exact congrArg HOL.option_some (funext fun v => propext ⟨mono ab v, mono ba v⟩)

end Aux.PrefixLub
