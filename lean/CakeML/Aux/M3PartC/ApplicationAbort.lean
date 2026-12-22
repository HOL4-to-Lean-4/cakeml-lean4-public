import CakeML.Semantics.AltSemantics.Proofs.SmallStepProps

namespace Aux.M3PartC
open HOL ast semanticPrimitives smallStep Classical

theorem application_abort {φ : Type} (op : ast.op) (en : sem_env v) (st : state φ)
    (xs : List v) (cs : List ctxt) (a : abort)
    (h : application op en (st.refs,st.ffi,st.ptr_eq_oracle) xs cs = Eabort a)
    (P : abort → Prop)
    (call : op = Opapp → do_opapp xs = none → P Rtype_error)
    (force : op = ThunkOp ForceThunk →
      (dest_thunk xs st.refs = BadRef ∨ dest_thunk xs st.refs = NotThunk) → P Rtype_error)
    (ptr : op = PtrEq → (xs.length ≠ 2 ∨ ∃ x y, xs = [x,y] ∧ do_eq x y = Eq_type_error) → P Rtype_error)
    (missing : op ≠ Opapp → op ≠ ThunkOp ForceThunk → op ≠ PtrEq →
      do_app (st.refs,st.ffi) op xs = none → P Rtype_error)
    (prim : op ≠ Opapp → op ≠ ThunkOp ForceThunk → op ≠ PtrEq → op ≠ Eval →
      do_app (st.refs,st.ffi) op xs = some ((st.refs,st.ffi),Rerr (Rabort a)) → P a) : P a := by
  rw [smallStepProps.application_thm] at h
  by_cases hop : op = Opapp
  · rw [if_pos hop] at h
    split at h <;> try contradiction
    cases h; exact call hop ‹_›
  rw [if_neg hop] at h
  by_cases hf : op = ThunkOp ForceThunk
  · rw [if_pos hf] at h
    repeat' split at h
    all_goals cases h
    all_goals first | exact force hf (.inr rfl) | exact force hf (.inl ‹_›) | exact force hf (.inr ‹_›)
  rw [if_neg hf] at h
  by_cases hp : op = PtrEq
  · rw [if_pos hp] at h
    repeat' split at h
    all_goals cases h
    all_goals first | exact ptr hp (.inr ⟨_,_,rfl,by assumption⟩) | exact ptr hp (.inl (by simp))
  rw [if_neg hp] at h
  split at h
  · cases h; exact missing hop hf hp ‹_›
  · rename_i rs ff r he
    rcases r with x | (x | err) <;> try contradiction
    cases h
    have same := semanticPrimitivesProps.do_app_type_error _ _ _ _ _ he
    cases same
    exact prim hop hf hp (by rintro rfl; change none = some _ at he; cases he) he

end Aux.M3PartC
