import CakeML.Aux.M17PartY.StackSwap

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Rffi_error result abort)
open dataLang (prog)
namespace Aux.M17PartY

variable {α β : Type} {s t u w : state α β} {x y : Out α β}

inductive App (s t : state α β) :
    result (v × state α β) v → result (v × state α β) v → Prop where
  | ok {z a b} : Stable s t a b → App s t (Rval (z, a)) (Rval (z, b))
  | err {e} : App s t (Rerr (Rabort e)) (Rerr (Rabort e))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem appAux (op : closLang.op) (vs : List v) (h : Same s t) :
    App s t (do_app_aux op vs s) (do_app_aux op vs t) := by
  rw [← h.replace]
  unfold do_app_aux with_fresh_ts
  dsimp only
  repeat' first
    | exact App.err
    | exact App.ok ⟨⟨rfl, rfl, rfl, h.len⟩, rfl, rfl, rfl, rfl⟩
    | split


theorem Stable.app {l r} (h : Stable s t u w) (g : App u w l r) : App s t l r := by
  cases g with
  | err => exact .err
  | ok p => exact .ok (h.trans p)

theorem install (vs : List v) (h : Same s t) :
    App s t (do_install vs { s with stack_max := none, stack_frame_sizes := .LN })
      (do_install vs { t with stack_max := none, stack_frame_sizes := .LN }) := by
  rw [← h.replace]
  unfold do_install
  dsimp only
  repeat' first
    | exact App.err
    | exact App.ok ⟨⟨rfl, rfl, rfl, h.len⟩, rfl, rfl, rfl, rfl⟩
    | split

inductive Cut (s t : state α β) : Option (state α β) → Option (state α β) → Prop where
  | fail : Cut s t none none
  | keep {a b} : Stable s t a b → Cut s t (some a) (some b)

theorem cut (names : Option (spt _root_.Unit)) (h : Same s t) :
    Cut s t (cut_state_opt names s) (cut_state_opt names t) := by
  cases names with
  | none => exact .keep h.stable
  | some ns =>
    simp only [cut_state_opt, cut_state, ← h.loc]
    cases cut_env ns s.locals with
    | none => exact .fail
    | some e => exact .keep (h.locals e)

theorem space (op : closLang.op) (vs : List v) (h : Same s t) :
    Cut s t (do_space op vs s) (do_space op vs t) := by
  rw [← h.replace]
  unfold do_space consume_space
  dsimp only
  repeat' first
    | exact Cut.fail
    | exact Cut.keep ⟨⟨rfl, rfl, rfl, h.len⟩, rfl, rfl, rfl, rfl⟩
    | split

theorem app (op : closLang.op) (vs : List v) (h : Same s t) :
    App s t (do_app op vs s) (do_app op vs t) := by
  unfold do_app
  split
  · exact install vs h
  split
  · exact .err
  have sp := space op vs h
  generalize do_space op vs s = a, do_space op vs t = b at sp ⊢
  cases sp with
  | fail => exact .err
  | @keep u w g =>
    have eq : Stable s t (do_stack op vs (do_lim_safe u op vs))
        (do_stack op vs (do_lim_safe w op vs)) :=
      ⟨⟨g.rest, g.loc, g.hand, g.len⟩, g.left, g.right, g.lh, g.rh⟩
    exact eq.app (appAux op vs eq.toSame)


theorem assign (dest : Nat) (op : closLang.op) (args : List Nat) (names : Option num_set)
    (h : Same s t) :
    Post s t (evaluate (.Assign dest op args names, s)) (evaluate (.Assign dest op args names, t)) := by
  rw [evaluate.eq_3, evaluate.eq_3, ← h.loc]
  split
  · exact .bad
  cases get_vars args s.locals with
  | none => exact .bad
  | some vs =>
    have hc := cut names h
    generalize cut_state_opt names s = a, cut_state_opt names t = b at hc ⊢
    cases hc with
    | fail => exact .bad
    | @keep u w g =>
      simp only
      have ha := app op vs g.toSame
      generalize do_app op vs u = l, do_app op vs w = r at ha ⊢
      cases ha with
      | err =>
        have hi : Same (install_sfs op u) (install_sfs op w) := ⟨g.rest, g.loc, g.hand, g.len⟩
        exact hi.stop _
      | @ok z a b eq =>
        have hi : Stable u w (install_sfs op a) (install_sfs op b) :=
          ⟨⟨eq.rest, eq.loc, eq.hand, eq.len⟩, eq.left, eq.right, eq.lh, eq.rh⟩
        have he := g.trans (hi.trans (hi.toSame.set dest z))
        exact .done he

end Aux.M17PartY
