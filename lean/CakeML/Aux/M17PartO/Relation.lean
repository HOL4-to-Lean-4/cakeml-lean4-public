import CakeML.Aux.M17PartO.App

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr)
namespace Aux.M17PartO

def alter {α β : Type} (fl : Bool) (s : state α β)
    (smx : Option Nat) (safe : Prop) (peak : Nat) : state α β :=
  {s with
    stack_max := if fl then smx else s.stack_max,
    safe_for_space := safe, peak_heap_length := peak}

def Rel {α β : Type} (fl : Bool) (s t : state α β) : Prop :=
  ∃ smx safe peak, t = alter fl s smx safe peak

def EvalRel {α β : Type} (fl : Bool)
    (x y : Option (semanticPrimitives.result (List v) v) × state α β) : Prop :=
  x.1 = y.1 ∧ Rel fl x.2 y.2

theorem EvalRel.decompose {α β : Type} {fl : Bool}
    {x y : Option (semanticPrimitives.result (List v) v) × state α β}
    (h : EvalRel fl x y) :
    ∃ r s t, x = (r, s) ∧ y = (r, t) ∧ Rel fl s t := by
  obtain ⟨r, s⟩ := x
  obtain ⟨r', t⟩ := y
  obtain ⟨he, hr⟩ := h
  cases he
  exact ⟨r, s, t, rfl, rfl, hr⟩

inductive OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop where
  | none : OptRel R none none
  | some {a b} : R a b → OptRel R (some a) (some b)

inductive AppRel {α β : Type} (fl : Bool) :
    semanticPrimitives.result (v × state α β) v →
    semanticPrimitives.result (v × state α β) v → Prop where
  | err (e) : AppRel fl (Rerr e) (Rerr e)
  | val {q s t} : Rel fl s t → AppRel fl (Rval (q, s)) (Rval (q, t))

theorem Rel.refl {α β : Type} (fl : Bool) (s : state α β) : Rel fl s s := by
  exact ⟨s.stack_max, s.safe_for_space, s.peak_heap_length, by cases fl <;> rfl⟩

theorem Rel.locals {α β : Type} {fl : Bool} {s t : state α β} (h : Rel fl s t) :
    t.locals = s.locals := by obtain ⟨_, _, _, rfl⟩ := h; rfl

theorem Rel.refs {α β : Type} {fl : Bool} {s t : state α β} (h : Rel fl s t) :
    t.refs = s.refs := by obtain ⟨_, _, _, rfl⟩ := h; rfl

theorem Rel.code {α β : Type} {fl : Bool} {s t : state α β} (h : Rel fl s t) :
    t.code = s.code := by obtain ⟨_, _, _, rfl⟩ := h; rfl

theorem Rel.frames {α β : Type} {fl : Bool} {s t : state α β} (h : Rel fl s t) :
    t.stack_frame_sizes = s.stack_frame_sizes := by obtain ⟨_, _, _, rfl⟩ := h; rfl

theorem Rel.clock {α β : Type} {fl : Bool} {s t : state α β} (h : Rel fl s t) :
    t.clock = s.clock := by obtain ⟨_, _, _, rfl⟩ := h; rfl

theorem Rel.set_var {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (n : Nat) (q : v) : Rel fl (set_var n q s) (set_var n q t) := by
  obtain ⟨m, b, p, rfl⟩ := h
  exact ⟨m, b, p, rfl⟩

theorem Rel.set_vars {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (ns : List Nat) (qs : List v) : Rel fl (set_vars ns qs s) (set_vars ns qs t) := by
  obtain ⟨m, b, p, rfl⟩ := h
  exact ⟨m, b, p, rfl⟩

theorem Rel.with_locals {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (env : spt v) : Rel fl {s with locals := env} {t with locals := env} := by
  obtain ⟨m, b, p, rfl⟩ := h
  exact ⟨m, b, p, rfl⟩

theorem Rel.clear {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) : Rel fl {s with locals := LN, stack := []}
      {t with locals := LN, stack := []} := by
  obtain ⟨m, b, p, rfl⟩ := h
  exact ⟨m, b, p, rfl⟩

theorem Rel.dec {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) : Rel fl (dec_clock s) (dec_clock t) := by
  obtain ⟨m, b, p, rfl⟩ := h
  exact ⟨m, b, p, rfl⟩

theorem Rel.flush {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (b : Prop) : Rel fl (flush_state b s) (flush_state b t) := by
  obtain ⟨m, safe, p, rfl⟩ := h
  unfold flush_state
  split <;> exact ⟨m, safe, p, rfl⟩

theorem Rel.install {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (op : closLang.op) : Rel fl (install_sfs op s) (install_sfs op t) := by
  obtain ⟨m, safe, p, rfl⟩ := h
  exact ⟨m, ¬op = .Install ∧ safe, p, rfl⟩

theorem Rel.add_space {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (k : Nat) : Rel fl (add_space s k) (add_space t k) := by
  obtain ⟨m, safe, p, rfl⟩ := h
  unfold dataSem.add_space
  cases fl with
  | false => exact ⟨m, _, _, rfl⟩
  | true => exact ⟨_, _, _, rfl⟩

theorem Rel.call {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (args : List v) (size : Option Nat) :
    Rel fl (call_env args size s) (call_env args size t) := by
  obtain ⟨m, safe, p, rfl⟩ := h
  unfold call_env
  cases fl with
  | false => exact ⟨m, _, p, rfl⟩
  | true => exact ⟨_, _, p, rfl⟩

theorem Rel.push {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (env : spt v) (b : Prop) :
    Rel fl (push_env env b s) (push_env env b t) := by
  obtain ⟨m, safe, p, rfl⟩ := h
  unfold push_env
  split <;> cases fl
  all_goals first
    | exact ⟨m, _, p, rfl⟩
    | exact ⟨_, _, p, rfl⟩

theorem Rel.pop {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) : OptRel (Rel fl) (pop_env s) (pop_env t) := by
  obtain ⟨m, safe, p, rfl⟩ := h
  cases fl
  all_goals
    unfold pop_env
    simp only [alter, Bool.false_eq_true, ite_false, ite_true]
    repeat' split
    all_goals first
      | exact .none
      | exact .some ⟨m, safe, p, rfl⟩

theorem Rel.jump {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) : OptRel (Rel fl) (jump_exc s) (jump_exc t) := by
  obtain ⟨m, safe, p, rfl⟩ := h
  cases fl
  all_goals
    unfold jump_exc
    simp only [alter, Bool.false_eq_true, ite_false, ite_true]
    repeat' split
    all_goals first
      | exact .none
      | exact .some ⟨m, safe, p, rfl⟩

theorem Rel.cut {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (names : Option (spt Unit)) :
    OptRel (Rel fl) (cut_state_opt names s) (cut_state_opt names t) := by
  obtain ⟨m, safe, p, rfl⟩ := h
  cases fl
  all_goals
    unfold cut_state_opt cut_state
    simp only [alter, Bool.false_eq_true, ite_false, ite_true]
    repeat' split
    all_goals first
      | exact .none
      | exact .some ⟨m, safe, p, rfl⟩

theorem Rel.app {α β : Type} {fl : Bool} {s t : state α β}
    (h : Rel fl s t) (op : closLang.op) (vs : List v) :
    AppRel fl (do_app op vs s) (do_app op vs t) := by
  obtain ⟨m, safe, peak, rfl⟩ := h
  cases he : do_app op vs s with
  | Rerr e =>
    have hx := app_error op vs s e s.locals_size (if fl then m else s.stack_max)
      s.stack s.stack_frame_sizes s.limits safe peak he
    change do_app op vs (alter fl s m safe peak) = Rerr e at hx
    rw [hx]
    exact .err e
  | Rval p =>
    obtain ⟨q, s'⟩ := p
    obtain ⟨hl, hs, hf, hi, hm⟩ := app_frame op vs s q s' he
    obtain ⟨safe', peak', m', hx⟩ := app_success op vs s q s'
      s.locals_size (if fl then m else s.stack_max) s.stack s.stack_frame_sizes
      s.limits safe peak he
    have hm' := (app_frame op vs _ q _ hx).2.2.2.2
    cases fl
    · change m' = app_max op vs s at hm'
      have hmax : m' = s'.stack_max := hm'.trans hm.symm
      have hh : do_app op vs (alter false s m safe peak) =
          Rval (q, alter false s' m' safe' peak') := by
        simpa only [alter, edit, Bool.false_eq_true, ite_false, hl, hs, hf, hi, hmax] using hx
      rw [hh]
      exact .val ⟨m', safe', peak', rfl⟩
    · have hh : do_app op vs (alter true s m safe peak) =
          Rval (q, alter true s' m' safe' peak') := by
        simpa only [alter, edit, ite_true, hl, hs, hf, hi] using hx
      rw [hh]
      exact .val ⟨m', safe', peak', rfl⟩

end Aux.M17PartO
