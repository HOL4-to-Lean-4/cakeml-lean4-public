import CakeML.Aux.M17PartO.Space

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr)
namespace Aux.M17PartO

theorem app_success {α β : Type} (op : closLang.op) (vs : List v)
    (s : state α β) (q : v) (s' : state α β)
    (lss smx : Option Nat) (stk : List stack) (stfrm : spt Nat)
    (lim : limits) (safe : Prop) (peak : Nat)
    (h : do_app op vs s = Rval (q, s')) :
    ∃ safe' peak' smx', do_app op vs (edit s lss smx stk stfrm lim safe peak) =
      Rval (q, edit s' lss smx' stk (if op = .Install then LN else stfrm)
        lim safe' peak') := by
  unfold do_app at h ⊢
  by_cases hi : op = .Install
  · simp only [hi, ite_true] at h ⊢
    obtain ⟨safe', hs⟩ := install_success vs
      {s with stack_max := none, stack_frame_sizes := LN}
      q s' lss none stk LN lim safe peak h
    exact ⟨safe', peak, none, hs⟩
  · simp only [hi, ite_false] at h ⊢
    split at h
    · cases h
    next hn =>
      rw [if_neg hn]
      cases hsp : do_space op vs s with
      | none => simp only [hsp] at h; cases h
      | some s1 =>
        simp only [hsp] at h
        obtain ⟨safe1, peak1, h1⟩ := space_success op vs s s1 lss smx stk stfrm lim safe peak hsp
        rw [h1]
        dsimp only
        let t1 := do_stack op vs (do_lim_safe (edit s1 lss smx stk stfrm lim safe1 peak1) op vs)
        obtain ⟨safe', hs⟩ := aux_success op vs (do_stack op vs (do_lim_safe s1 op vs)) q s'
          lss t1.stack_max stk stfrm lim t1.safe_for_space peak1 h
        exact ⟨safe', peak1, t1.stack_max, hs⟩

theorem app_error {α β : Type} (op : closLang.op) (vs : List v)
    (s : state α β) (e : semanticPrimitives.error_result v)
    (lss smx : Option Nat) (stk : List stack) (stfrm : spt Nat)
    (lim : limits) (safe : Prop) (peak : Nat)
    (h : do_app op vs s = Rerr e) :
    do_app op vs (edit s lss smx stk stfrm lim safe peak) = Rerr e := by
  unfold do_app at h ⊢
  by_cases hi : op = .Install
  · simp only [hi, ite_true] at h ⊢
    exact install_error vs {s with stack_max := none, stack_frame_sizes := LN}
      e lss none stk LN lim safe peak h
  · simp only [hi, ite_false] at h ⊢
    split at h
    next hm => rw [if_pos hm]; exact h
    next hn =>
      rw [if_neg hn]
      cases hsp : do_space op vs s with
      | none =>
        simp only [hsp] at h
        rw [space_error op vs s lss smx stk stfrm lim safe peak hsp]
        exact h
      | some s1 =>
        simp only [hsp] at h
        obtain ⟨safe1, peak1, h1⟩ := space_success op vs s s1 lss smx stk stfrm lim safe peak hsp
        rw [h1]
        dsimp only
        let t1 := do_stack op vs (do_lim_safe (edit s1 lss smx stk stfrm lim safe1 peak1) op vs)
        exact aux_error op vs (do_stack op vs (do_lim_safe s1 op vs)) e
          lss t1.stack_max stk stfrm lim t1.safe_for_space peak1 h

theorem space_frame {α β : Type} (op : closLang.op) (vs : List v)
    (s s' : state α β) (h : do_space op vs s = some s') :
    s'.locals_size = s.locals_size ∧ s'.stack = s.stack ∧
    s'.stack_frame_sizes = s.stack_frame_sizes ∧ s'.limits = s.limits ∧
    s'.stack_max = s.stack_max := by
  unfold do_space consume_space at h
  repeat' split at h
  all_goals cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def app_max {α β : Type} (op : closLang.op) (vs : List v) (s : state α β) : Option Nat :=
  if op = .Install then none else (do_stack op vs s).stack_max

theorem app_frame {α β : Type} (op : closLang.op) (vs : List v)
    (s : state α β) (q : v) (s' : state α β) (h : do_app op vs s = Rval (q, s')) :
    s'.locals_size = s.locals_size ∧ s'.stack = s.stack ∧
    s'.stack_frame_sizes = (if op = .Install then LN else s.stack_frame_sizes) ∧
    s'.limits = s.limits ∧ s'.stack_max = app_max op vs s := by
  unfold do_app at h
  split at h
  next hi =>
    unfold do_install at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simp only [hi, app_max, ite_true, and_self])
  next hi =>
    split at h
    · cases h
    next hn =>
      cases hsp : do_space op vs s with
      | none => simp only [hsp] at h; cases h
      | some s1 =>
        simp only [hsp] at h
        obtain ⟨hl, hm, hs, hf, hi', hp⟩ := aux_frame op vs _ q s' h
        obtain ⟨sl, ss, sf, si, sm⟩ := space_frame op vs s s1 hsp
        simp only [do_stack, do_lim_safe] at hl hm hs hf hi'
        simp only [app_max, hi, ite_false, do_stack]
        exact ⟨hl.trans sl, hs.trans ss, hf.trans sf, hi'.trans si,
          hm.trans (by rw [sm, sf, si, ss, sl])⟩

end Aux.M17PartO
