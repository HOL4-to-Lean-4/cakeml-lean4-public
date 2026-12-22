import CakeML.Semantics.SemanticPrimitives
import CakeML.Aux.PartC.DoApp

namespace Aux.M3PartC
open HOL ast semanticPrimitives Classical evaluateProps

def operand_limit (op : ast.op) (actual : Nat) : Nat :=
  match op with
  | AallocFixed => actual
  | CopyVecArr | CopyArrArr | CopyStrAw8 | CopyAw8Aw8 => 5
  | Aw8ScanEq | Aw8ScanNeq | StrScanEq | StrScanNeq => 4
  | _ => 3

theorem arith_many (a : arith) (ty : prim_type) (xs : List v) (h : xs.length > 3) : do_arith a ty xs = none := by
  obtain ⟨x,y,z,w,tl,rfl⟩ : ∃ x y z w tl, xs = x::y::z::w::tl := by
    cases xs with | nil => simp at h | cons x xs =>
      cases xs with | nil => simp at h | cons y xs =>
        cases xs with | nil => simp at h | cons z xs =>
          cases xs with | nil => simp at h | cons w tl => exact ⟨_,_,_,_,_,rfl⟩
  cases ty <;> cases a <;> try rfl
  all_goals first | (rename_i wd; cases wd <;> rfl) | (rename_i wd mode; cases wd <;> cases mode <;> rfl)

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
theorem do_app_over_limit {φ : Type} (s : List (store_v v) × ffi.ffi_state φ) (op : ast.op) (xs : List v)
    (hn : operand_limit op xs.length < xs.length) : do_app s op xs = none := by
  rcases s with ⟨rs,ff⟩
  cases h : do_app (rs,ff) op xs with
  | none => rfl
  | some val =>
    exfalso
    rw [do_app.eq_def] at h
    dsimp only at h
    delta do_app.match_37 at h
    dsimp only at h
    cases op <;> unfold do_app._sparseCasesOn_37 at h <;> dsimp only at h
    all_goals try (cases h; done)
    all_goals simp only [operand_limit] at hn
    case Arith =>
      rw [arith_many _ _ _ hn] at h
      split at h <;> cases h
    case ThunkOp =>
      rw [semanticPrimitives.thunk_op.eq_def] at h
      dsimp only at h
      sc_elim
      all_goals first | (simp at hn) | (cases h)
    case UnsafeIndexArith a =>
      have bad : do_unsafe_index_arith rs a xs = none := by
        unfold do_unsafe_index_arith
        split <;> try rfl
        rename_i ws
        cases ws with
        | nil => simp at hn
        | cons w ws => cases ws <;> first | (simp at hn; done) | rfl
      rw [bad] at h
      cases h
    case UnsafeIndexTest t =>
      have bad : do_unsafe_index_test rs t xs = none := by
        unfold do_unsafe_index_test
        split <;> try rfl
        rename_i ws
        cases ws with
        | nil => simp at hn
        | cons w ws => cases ws <;> first | (simp at hn; done) | rfl
      rw [bad] at h
      cases h
    all_goals sc_elim
    all_goals first | (simp at hn; done) | (cases h; done)

end Aux.M3PartC
