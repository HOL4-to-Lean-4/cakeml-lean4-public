import CakeML.Aux.M4PartA.Monotone
open HOL Classical
namespace Aux.M4PartA
variable {α : Type}

theorem cons_rep (x : α) (t : llist α) (n : Nat) :
    (LCONS x t).rep n = if n = 0 then some x else t.rep (n-1) := by
  unfold LCONS llist_abs llist_rep
  rw [dif_pos]
  · intro i
    cases i with
    | zero => simp
    | succ i => simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; exact t.ok i

theorem cons_hd (x : α) (t : llist α) : LHD (LCONS x t) = some x := by
  simp [LHD,llist_rep,cons_rep]

theorem cons_tl (x : α) (t : llist α) : LTL (LCONS x t) = some t := by
  simp only [LTL,cons_hd,llist_rep,cons_rep, Nat.succ_ne_zero, if_false,Nat.add_sub_cancel]
  unfold llist_abs
  rw [dif_pos t.ok]

theorem from_length (xs : List α) (n : Nat) :
    llength_rel (llist.fromList xs) n ↔ n = xs.length := by
  have hn : LHD (LNIL : llist α) = none := by simp [LHD,llist_rep,LNIL,llist_abs]
  constructor
  · intro h
    generalize he : llist.fromList xs = l at h
    induction h generalizing xs with
    | nil =>
      cases xs with
      | nil => rfl
      | cons x xs => have := congrArg LHD he; simp [llist.fromList,cons_hd,hn] at this
    | cons x n t h ih =>
      cases xs with
      | nil => have := congrArg LHD he; simp [llist.fromList,cons_hd,hn] at this
      | cons y ys =>
        have ht := congrArg LTL he
        simp only [llist.fromList,cons_tl,Option.some.injEq] at ht
        rw [ih ys ht]; rfl
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons x _ _ ih

theorem to_from (xs : List α) : llist.toList (llist.fromList xs) = some xs := by
  have hf : LFINITE (llist.fromList xs) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons x _ ih
  have h := (from_length xs _).mp (Classical.epsilon_spec
    (show ∃ n, llength_rel (llist.fromList xs) n from ⟨_,(from_length xs _).mpr rfl⟩))
  simp only [llist.toList,LLENGTH,hf,if_true,h]
  change LTAKE xs.length (llist.fromList xs) = some xs
  clear h hf
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,llist.fromList,LTAKE,cons_hd,cons_tl]
    change (match LTAKE xs.length (llist.fromList xs) with
      | none => none | some tl => some (x :: tl)) = _
    rw [ih]

theorem take_prefix (xs ys : List α) (l : llist α)
    (h : LTAKE (xs ++ ys).length l = some (xs ++ ys)) :
    LTAKE xs.length l = some xs := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,LTAKE] at h ⊢
    split at h <;> try contradiction
    rename_i a ha
    split at h <;> try contradiction
    rename_i t ht
    simp only [Option.some.injEq,List.cons.injEq] at h
    rw [ih _ (ht.trans (congrArg some h.2)),h.1]

theorem bounded_prefix {xs ys : List α} {l : llist α} (p : isPREFIX xs ys)
    (h : LPREFIX (llist.fromList ys) l) : LPREFIX (llist.fromList xs) l := by
  simp only [LPREFIX,to_from] at h ⊢
  cases e : llist.toList l with
  | none =>
    rw [e] at h
    obtain ⟨zs,rfl⟩ := (evaluateProps.Aux.isPREFIX_iff _ _).mp p
    exact take_prefix xs zs l h
  | some zs =>
    rw [e] at h
    exact evaluateProps.Aux.isPREFIX_trans p h

theorem lub_eq (f g : Nat → List α)
    (fg : ∀ n, ∃ m, isPREFIX (f n) (g m)) (gf : ∀ n, ∃ m, isPREFIX (g n) (f m)) :
    build_lprefix_lub (IMAGE (fun k => llist.fromList (f k)) UNIV) =
    build_lprefix_lub (IMAGE (fun k => llist.fromList (g k)) UNIV) := by
  have bounds (u : Nat → List α) (l : llist α) :
      (∀ x, IMAGE (fun k => llist.fromList (u k)) UNIV x → LPREFIX x l) ↔
      ∀ n, LPREFIX (llist.fromList (u n)) l := by
    simp [IMAGE,UNIV]
  have same (l : llist α) :
      (∀ n, LPREFIX (llist.fromList (f n)) l) ↔ ∀ n, LPREFIX (llist.fromList (g n)) l := by
    constructor
    · intro h n
      obtain ⟨m,p⟩ := gf n
      exact bounded_prefix p (h m)
    · intro h n
      obtain ⟨m,p⟩ := fg n
      exact bounded_prefix p (h m)
  unfold build_lprefix_lub
  congr 1
  funext l
  simp only [lprefix_lub,bounds,same]

open flatLang flatSem ffi
open semanticPrimitives (abort error_result Rabort Rraise Rtype_error Rtimeout_error Rffi_error)
variable {κ κ' φ : Type}

def sameAbort (x y : Option (error_result v)) : Prop :=
  ∀ a, x = some (Rabort a) ↔ y = some (Rabort a)

def finishes (r : Option (error_result v)) (oc : outcome) : Prop :=
  match r, oc with
  | some (Rabort (Rffi_error e)), o => o = FFI_outcome e
  | some (Rabort _), _ => False
  | _, o => o = Success

theorem finishes_equiv {r q : Option (error_result v)} (h : sameAbort r q) (oc : outcome) :
    finishes r oc ↔ finishes q oc := by
  rcases r with _ | (x | a) <;> rcases q with _ | (y | b) <;> try rfl
  all_goals unfold sameAbort at h; grind

def terminal (f : Nat → state κ φ × Option (error_result v)) (res : behaviour) : Prop :=
  ∃ k s r oc, f k = (s,r) ∧ finishes r oc ∧ res = Terminate oc s.ffi.io_events

theorem semantics_runs (ec : install_config κ) (ec' : install_config κ') (io : ffi_state φ)
    (pe : Nat → Nat → Prop) (p q : List exp)
    (f : Nat → state κ φ × Option (error_result v))
    (g : Nat → state κ' φ × Option (error_result v))
    (hf : f = fun k => evaluate_decs (initial_state io k ec pe) p)
    (hg : g = fun k => evaluate_decs (initial_state io k ec' pe) q)
    (sim : ∀ k, ∃ j, (f k).1.ffi = (g (k+j)).1.ffi ∧ sameAbort (f k).2 (g (k+j)).2)
    (stable : ∀ k j, (g k).2 ≠ some (Rabort Rtimeout_error) →
      (g (k+j)).1.ffi = (g k).1.ffi ∧ (g (k+j)).2 = (g k).2)
    (mono : ∀ k j, isPREFIX (g k).1.ffi.io_events (g (k+j)).1.ffi.io_events) :
    semantics ec io pe p = semantics ec' io pe q := by
  have back (k : Nat) (h : (g k).2 ≠ some (Rabort Rtimeout_error)) :
      (f k).1.ffi = (g k).1.ffi ∧ sameAbort (f k).2 (g k).2 := by
    obtain ⟨j,e,a⟩ := sim k
    rw [(stable k j h).1] at e
    rw [(stable k j h).2] at a
    exact ⟨e,a⟩
  have fail : (∃ k, (f k).2 = some (Rabort Rtype_error)) ↔
      ∃ k, (g k).2 = some (Rabort Rtype_error) := by
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨j,_,a⟩ := sim k
      exact ⟨k+j,(a _).mp h⟩
    · rintro ⟨k,h⟩
      exact ⟨k,((back k (by rw [h]; simp)).2 _).mpr h⟩
  have terms : terminal f = terminal g := by
    funext b
    apply propext
    constructor
    · rintro ⟨k,s,r,oc,he,ho,rfl⟩
      obtain ⟨j,e,a⟩ := sim k
      rw [he] at e a
      exact ⟨k+j,_,_,oc,rfl,(finishes_equiv a oc).mp ho,by rw [show s.ffi = _ from e]⟩
    · rintro ⟨k,s,r,oc,he,ho,rfl⟩
      obtain ⟨e,a⟩ := back k (by rw [he]; intro h; change r = _ at h; subst r; exact ho)
      rw [he] at e a
      exact ⟨k,_,_,oc,rfl,(finishes_equiv a oc).mpr ho,by rw [e]⟩
  have limit := lub_eq (fun k => (f k).1.ffi.io_events) (fun k => (g k).1.ffi.io_events)
    (by
      intro k
      obtain ⟨j,e,_⟩ := sim k
      exact ⟨k+j,by dsimp only; rw [e]; exact evaluateProps.Aux.isPREFIX_refl _⟩)
    (by
      intro k
      obtain ⟨j,e,_⟩ := sim k
      exact ⟨k,by dsimp only; rw [e]; exact mono k j⟩)
  subst f g
  unfold semantics
  rw [fail,limit]
  unfold terminal finishes at terms
  dsimp only at terms
  congr 1
  congr 1
  exact congrArg option_some terms

end Aux.M4PartA
