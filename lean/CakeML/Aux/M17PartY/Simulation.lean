import CakeML.Aux.M17PartY.Calls
import CakeML.Aux.M17PartY.Operations

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error result abort)
open dataLang (prog)
namespace Aux.M17PartY

variable {α β : Type} {s t u w : state α β} {x y : Out α β}

theorem step (c : prog) (ih : Smaller c s) (h : Same s t) : Sim c s t := by
  cases c with
  | Seq _ _ => exact ih.seq h
  | Force _ _ _ => exact ih.force h
  | Call _ _ _ _ => exact ih.call h
  | Assign _ _ _ _ => exact assign _ _ _ _ h
  | Skip =>
    unfold Sim
    rw [evaluate.eq_1, evaluate.eq_1]
    exact .done h.stable
  | Move dest src =>
    unfold Sim
    rw [evaluate.eq_2, evaluate.eq_2, ← h.loc]
    cases get_var src s.locals with
    | none => exact .bad
    | some z => exact .done (h.set dest z)
  | Tick =>
    unfold Sim
    rw [evaluate.eq_4, evaluate.eq_4, ← h.clock]
    split
    · exact h.stop _
    · exact .done h.tick
  | MakeSpace k names =>
    unfold Sim
    rw [evaluate.eq_5, evaluate.eq_5, ← h.loc]
    cases cut_env names s.locals with
    | none => exact .bad
    | some e =>
      have g := h.locals e
      have he := g.trans (g.toSame.space k)
      exact .done he
  | Raise n =>
    unfold Sim
    rw [evaluate.eq_6, evaluate.eq_6, ← h.loc]
    cases get_var n s.locals with
    | none => exact .bad
    | some z => exact h.jump z
  | Return ns =>
    unfold Sim
    rw [evaluate.eq_7, evaluate.eq_7, ← h.loc]
    cases get_vars ns s.locals with
    | none => exact .bad
    | some zs => exact .ret h.flush
  | If n p q =>
    unfold Sim
    rw [evaluate.eq_9, evaluate.eq_9, ← h.loc]
    cases get_var n s.locals with
    | none => exact .bad
    | some z =>
      simp only
      split
      · exact ih.sub (q := p) (by simp; omega) _ _ (Nat.le_refl _) h
      split
      · exact ih.sub (q := q) (by simp; omega) _ _ (Nat.le_refl _) h
      · exact .bad

theorem simulate (c : prog) (s t : state α β) (h : Same s t) : Sim c s t := by
  apply step c _ h
  intro q a b lt g
  exact simulate q a b g
termination_by (s.clock, sizeOf c)
decreasing_by exact lt


abbrev Result := Option (result (List v) v)

variable {r : Result} {c : prog} {a : abort} {z : v}

theorem paired (he : evaluate (c, s) = (r, u)) (xs : List stack) (lsz : Option Nat)
    (hl : LENGTH s.stack = LENGTH xs) :
    let t := { s with stack := xs, locals_size := lsz }
    Post s t (r, u) (evaluate (c, t)) := by
  intro t
  rw [← he]
  exact simulate c s t ⟨rfl, rfl, rfl, hl⟩

theorem Post.normal (p : Post s t (r, u) y) (hr : r = none ∨ ∃ vs, r = some (Rval vs)) :
    ∃ w, y = (r, w) ∧ Stable s t u w := by
  cases p with
  | done g | ret g => exact ⟨_, rfl, g⟩
  | bad | stop | raised => simp at hr

theorem Post.aborted (p : Post s t (some (Rerr (Rabort a)), u) y) (ha : a ≠ Rtype_error) :
    ∃ w, y = (some (Rerr (Rabort a)), w) ∧ Same u w ∧ u.stack = [] ∧ w.stack = [] := by
  cases p with
  | bad => exact False.elim (ha rfl)
  | stop g l r => exact ⟨_, rfl, g, l, r⟩

theorem Post.exception (p : Post s t (some (Rerr (Rraise z)), u) y) :
    targetOf s = some (frame u) ∧
      ∀ f, targetOf t = some f →
        ∃ w, y = (some (Rerr (Rraise z)), w) ∧ frame w = f ∧ core u = core w := by
  cases p with
  | raised l g => exact ⟨l, g⟩

theorem normal (he : evaluate (c, s) = (r, u)) (hr : r = none ∨ ∃ vs, r = some (Rval vs)) :
    u.stack = s.stack ∧ u.handler = s.handler ∧
      ∀ (xs : List stack) (lsz : Option Nat), LENGTH s.stack = LENGTH xs →
        ∃ lss sfs smx phl, evaluate (c, { s with locals_size := lsz, stack := xs }) =
          (r, { u with locals_size := lss, stack := xs, stack_max := smx,
                       safe_for_space := sfs, peak_heap_length := phl }) := by
  obtain ⟨_, _, g⟩ := (paired he s.stack s.locals_size rfl).normal hr
  refine ⟨g.left, g.lh, ?_⟩
  intro xs lsz hl
  obtain ⟨w, hw, eq⟩ := (paired he xs lsz hl).normal hr
  refine ⟨w.locals_size, w.safe_for_space, w.stack_max, w.peak_heap_length, ?_⟩
  have hrw := eq.toSame.replace
  rw [eq.right] at hrw
  exact hw.trans (congrArg (fun b => (r, b)) hrw.symm)

theorem aborted (he : evaluate (c, s) = (some (Rerr (Rabort a)), u)) (ha : a ≠ Rtype_error) :
    u.stack = [] ∧
      ∀ (xs : List stack) (lsz : Option Nat), LENGTH s.stack = LENGTH xs →
        ∃ lss sfs smx phl, evaluate (c, { s with locals_size := lsz, stack := xs }) =
          (some (Rerr (Rabort a)), { u with
            locals_size := lss, stack_max := smx, safe_for_space := sfs, peak_heap_length := phl }) := by
  obtain ⟨_, _, _, hu, _⟩ := (paired he s.stack s.locals_size rfl).aborted ha
  refine ⟨hu, ?_⟩
  intro xs lsz hl
  obtain ⟨w, hw, eq, _, hst⟩ := (paired he xs lsz hl).aborted ha
  refine ⟨w.locals_size, w.safe_for_space, w.stack_max, w.peak_heap_length, ?_⟩
  have hrw := eq.replace
  rw [hst, ← hu] at hrw
  rw [hw]
  exact Prod.ext rfl hrw.symm

theorem exception (he : evaluate (c, s) = (some (Rerr (Rraise z)), u)) :
    ∃ s2, jump_exc s = some s2 ∧ s2.locals = u.locals ∧ s2.stack = u.stack ∧
      s2.handler = u.handler ∧
      ∀ (xs : List stack) (s7 : state α β) (lsz : Option Nat),
        jump_exc { s with locals_size := lsz, stack := xs } = some s7 ∧
          LENGTH s.stack = LENGTH xs →
        ∃ lss sfs smx phl, evaluate (c, { s with locals_size := lsz, stack := xs }) =
          (some (Rerr (Rraise z)), { u with
            locals := s7.locals, locals_size := lss, stack := s7.stack, stack_max := smx,
            handler := s7.handler, safe_for_space := sfs, peak_heap_length := phl }) := by
  have h := (paired he s.stack s.locals_size rfl).exception.1
  rw [target_jump] at h
  cases hj : jump_exc s with
  | none => simp [hj] at h
  | some b =>
    simp only [hj, Option.map_some, Option.some.injEq, frame, Prod.mk.injEq] at h
    refine ⟨b, rfl, h.1, h.2.1, h.2.2, ?_⟩
    rintro xs s7 lsz ⟨hj', hl⟩
    obtain ⟨w, hw, hf, hc⟩ := (paired he xs lsz hl).exception.2 (frame s7)
      (by rw [target_jump, hj']; rfl)
    refine ⟨w.locals_size, w.safe_for_space, w.stack_max, w.peak_heap_length, ?_⟩
    have hrw := restore hc
    simp only [frame, Prod.mk.injEq] at hf
    rw [hf.1, hf.2.1, hf.2.2] at hrw
    rw [hw]
    exact Prod.ext rfl hrw.symm

end Aux.M17PartY
