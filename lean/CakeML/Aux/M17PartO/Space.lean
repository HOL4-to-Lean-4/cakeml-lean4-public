import CakeML.Aux.M17PartO.Transport

noncomputable section
open Classical HOL dataSem
open semanticPrimitives (Rval Rerr)
namespace Aux.M17PartO

theorem install_success {α β : Type} (vs : List v)
    (s : state α β) (q : v) (s' : state α β)
    (lss smx : Option Nat) (stk : List stack) (stfrm : spt Nat)
    (lim : limits) (safe : Prop) (peak : Nat)
    (h : do_install (α := v) vs s = Rval (q, s')) :
    ∃ safe', do_install (α := v) vs (edit s lss smx stk stfrm lim safe peak) =
      Rval (q, edit s' lss smx stk stfrm lim safe' peak) := by
  unfold do_install at h ⊢
  dsimp only [edit] at h ⊢
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, rfl⟩)
    | (cases h; simp_all only [ite_true, ite_false]; exact ⟨_, rfl⟩)

theorem install_error {α β : Type} (vs : List v)
    (s : state α β) (e : semanticPrimitives.error_result v)
    (lss smx : Option Nat) (stk : List stack) (stfrm : spt Nat)
    (lim : limits) (safe : Prop) (peak : Nat)
    (h : do_install vs s = Rerr e) :
    do_install vs (edit s lss smx stk stfrm lim safe peak) = Rerr e := by
  unfold do_install at h ⊢
  dsimp only [edit] at h ⊢
  repeat' split at h
  all_goals first
    | (cases h <;> rfl)
    | (cases h <;> simp_all only [ite_true, ite_false, not_false_eq_true, not_true_eq_false])

theorem space_success {α β : Type} (op : closLang.op) (vs : List v)
    (s s' : state α β) (lss smx : Option Nat) (stk : List stack) (stfrm : spt Nat)
    (lim : limits) (safe : Prop) (peak : Nat)
    (h : do_space op vs s = some s') :
    ∃ safe' peak', do_space op vs (edit s lss smx stk stfrm lim safe peak) =
      some (edit s' lss smx stk stfrm lim safe' peak') := by
  unfold do_space consume_space at h ⊢
  dsimp only [edit] at h ⊢
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, _, rfl⟩)
    | (cases h; simp_all only [ite_true, ite_false]; exact ⟨_, _, rfl⟩)

theorem space_error {α β : Type} (op : closLang.op) (vs : List v)
    (s : state α β) (lss smx : Option Nat) (stk : List stack) (stfrm : spt Nat)
    (lim : limits) (safe : Prop) (peak : Nat)
    (h : do_space op vs s = none) :
    do_space op vs (edit s lss smx stk stfrm lim safe peak) = none := by
  unfold do_space consume_space at h ⊢
  dsimp only [edit] at h ⊢
  repeat' split at h
  all_goals first
    | (cases h <;> rfl)
    | (simp_all only [ite_true, ite_false])

end Aux.M17PartO
