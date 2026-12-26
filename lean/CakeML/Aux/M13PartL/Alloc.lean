import CakeML.Aux.M13PartL.Frames
import CakeML.Aux.M12PartA.Trees

/-! `gc` and `alloc` of wordSem and stackSem. -/

open Classical
noncomputable section
namespace Aux.M13PartL
open HOL

theorem gc_locals {α C F : Type} (s : wordSem.state α C F) (l : num_map (wordSem.word_loc α)) (n : Option Nat) :
    wordSem.gc { s with locals := l, locals_size := n } =
      (wordSem.gc s).map (fun x => { x with locals := l, locals_size := n }) := by
  rw [Aux.M12PartC.gc_eq, Aux.M12PartC.gc_eq]
  dsimp only
  cases s.gc_fun (wordSem.enc_stack s.stack, s.memory, s.mdomain, s.store) with
  | none => rfl
  | some p =>
    obtain ⟨wl, m, st⟩ := p
    dsimp only
    cases wordSem.dec_stack wl s.stack <;> rfl

theorem pop_locals {α C F : Type} (s : wordSem.state α C F) (l : num_map (wordSem.word_loc α)) (n : Option Nat) :
    wordSem.pop_env { s with locals := l, locals_size := n } = wordSem.pop_env s := by
  cases hs : s.stack with
  | nil => exact (Aux.M12PartC.pop_nil _ rfl).trans (Aux.M12PartC.pop_nil s hs).symm
  | cons f xs =>
    refine (Aux.M12PartC.pop_cons f xs _ rfl).trans (Eq.trans ?_ (Aux.M12PartC.pop_cons f xs s hs).symm)
    cases f; rfl

theorem gc_empty_frame {α C F : Type} (n : Option Nat) (s x y : wordSem.state α C F)
    (hg : wordSem.gc {s with stack := .StackFrame n [] [] none :: s.stack} = some x)
    (hp : wordSem.pop_env x = some y) :
      y.locals = LN ∧ y.locals_size = n ∧
        wordSem.gc s = some {y with locals := s.locals, locals_size := s.locals_size} := by
  rw [Aux.M12PartC.gc_eq] at hg ⊢
  dsimp only at hg
  have he : wordSem.enc_stack (.StackFrame n [] [] none :: s.stack) = wordSem.enc_stack s.stack := rfl
  rw [he] at hg
  cases hf : s.gc_fun (wordSem.enc_stack s.stack, s.memory, s.mdomain, s.store) with
  | none => rw [hf] at hg; cases hg
  | some p =>
    obtain ⟨wl, m, st⟩ := p
    rw [hf] at hg
    dsimp only at hg ⊢
    rw [Aux.M12PartC.dec_cons, if_neg (by simp)] at hg
    simp only [List.length_nil, List.drop_zero, List.take_zero, List.map_nil, List.zip_nil_left] at hg
    cases hd : wordSem.dec_stack wl s.stack with
    | none => rw [hd] at hg; cases hg
    | some stk =>
      rw [hd] at hg
      cases hg
      rw [Aux.M12PartC.pop_cons (.StackFrame n [] [] none) stk _ rfl] at hp
      cases hp
      exact ⟨rfl, rfl, rfl⟩

theorem space_eq {α β C F : Type} (y : wordSem.state α C F) (T : fmap stackLang.store_name (wordSem.word_loc α))
    (h : y.store = fdomsub T stackLang.store_name.Handler) (w : wordSem.word_loc β) :
    wordSem.has_space w y = (stackSem.has_space w T).map (fun b => b = true) := by
  unfold wordSem.has_space stackSem.has_space wordSem.get_store
  rw [h, fl_domsub, fl_domsub, if_neg (by intro h; cases h), if_neg (by intro h; cases h)]
  cases w with
  | Loc => rfl
  | Word w =>
    cases FLOOKUP T stackLang.store_name.NextFree with
    | none => rfl
    | some a =>
      cases a with
      | Loc => rfl
      | Word a =>
        cases FLOOKUP T stackLang.store_name.TriggerGC with
        | none => rfl
        | some b =>
          cases b with
          | Loc => rfl
          | Word b => simp

theorem alloc_fin {α C D F : Type} (c : word α) (t5 t2 : stackSem.state α C F)
    (y s1 : wordSem.state α D F) (res : Option (wordSem.result α))
    (g1 : stackSem.gc (stackSem.set_store stackLang.store_name.AllocSize (.Word c) t5) = some t2)
    (hs : y.store = fdomsub t2.store stackLang.store_name.Handler)
    (hck : y.clock = t2.clock) (hffi : t2.ffi = y.ffi)
    (h0 : wordSem.get_store stackLang.store_name.AllocSize y = none → res = some .Error)
    (h1 : ∀ w, wordSem.get_store stackLang.store_name.AllocSize y = some w → wordSem.has_space w y = none →
      res = some .Error)
    (h2 : ∀ w h, wordSem.get_store stackLang.store_name.AllocSize y = some w → wordSem.has_space w y = some h →
      (res,s1) = if h then (none,y) else (some .NotEnoughSpace, wordSem.flush_state True y))
    (hne : res ≠ some .Error) :
    ∃ t1 res1, stackSem.alloc c t5 = (res1,t1) ∧ (res = none → res1 = none ∧ s1 = y ∧ t1 = t2) ∧
      (res ≠ none → res = some .NotEnoughSpace ∧ res1 = some (.Halt (wordSem.Word 1)) ∧
        s1.clock = t1.clock ∧ s1.ffi = t1.ffi) := by
  have hgs : wordSem.get_store stackLang.store_name.AllocSize y = FLOOKUP t2.store stackLang.store_name.AllocSize := by
    unfold wordSem.get_store
    rw [hs, fl_domsub, if_neg (by intro h; cases h)]
  unfold stackSem.alloc
  rw [g1]
  dsimp only
  cases hw : FLOOKUP t2.store stackLang.store_name.AllocSize with
  | none => exact absurd (h0 (hgs.trans hw)) hne
  | some w =>
    dsimp only
    have hsp := space_eq y t2.store hs w
    cases hb : stackSem.has_space w t2.store with
    | none => rw [hb] at hsp; exact absurd (h1 w (hgs.trans hw) hsp) hne
    | some b =>
      rw [hb] at hsp
      have h3 := h2 w _ (hgs.trans hw) hsp
      cases b with
      | true =>
        rw [if_pos rfl] at h3
        cases h3
        exact ⟨_, _, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
      | false =>
        rw [if_neg (by simp)] at h3
        cases h3
        refine ⟨_, _, rfl, (fun h => by cases h), fun _ => ⟨rfl, rfl, ?_, ?_⟩⟩
        · unfold wordSem.flush_state
          rw [if_pos trivial]
          exact hck
        · unfold wordSem.flush_state
          rw [if_pos trivial]
          exact hffi.symm

end Aux.M13PartL
