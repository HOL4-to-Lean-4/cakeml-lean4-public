import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.Semantics.BvlProps

open Classical
noncomputable section
namespace Aux.M11PartD
open HOL
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxHeartbeats 8000000

/-- A BVL primitive that does not look at code or globals only depends on refs, ffi and
the pointer-equality oracle. -/
theorem bvlSwap {κ μ φ : Type} (op : closLang.op) (args : List bvlSem.v)
    (s : bvlSem.state κ φ) (t : bvlSem.state μ φ)
    (hI : op ≠ .Install) (hL : ∀ n, op ≠ .Label n) (hG : ∀ g, op ≠ .GlobOp g)
    (hr : t.refs = s.refs) (hf : t.ffi = s.ffi) (hp : t.ptr_eq_oracle = s.ptr_eq_oracle) :
    (∀ x s', bvlSem.do_app op args s = Rval (x,s') → bvlSem.do_app op args t =
      Rval (x,{t with refs := s'.refs, ffi := s'.ffi, ptr_eq_oracle := s'.ptr_eq_oracle})) ∧
    (∀ e, bvlSem.do_app op args s = Rerr e → bvlSem.do_app op args t = Rerr e) := by
  obtain ⟨tg,tr,tc,tcc,tco,tcode,tf,tp⟩ := t
  simp only at hr hf hp
  subst hr hf hp
  constructor
  · intro x s' h
    cases op <;> first | (exfalso; exact hI rfl) | (exfalso; exact hL _ rfl) | (exfalso; exact hG _ rfl) | skip
    all_goals simp only [bvlSem.do_app,bvlSem.Error] at h ⊢
    all_goals
      repeat' first | contradiction | split at h
    all_goals
      cases h
      first | rfl | (simp only [*,ite_true,ite_false,and_self,true_and,and_true,false_and,and_false]; done) | (simp_all <;> grind)
  · intro e h
    cases op <;> first | (exfalso; exact hI rfl) | (exfalso; exact hL _ rfl) | (exfalso; exact hG _ rfl) | skip
    all_goals simp only [bvlSem.do_app,bvlSem.Error] at h ⊢
    all_goals
      repeat' first | contradiction | split at h
    all_goals
      cases h
      first | rfl | (simp_all; done)

end Aux.M11PartD
