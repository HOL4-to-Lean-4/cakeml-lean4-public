/-
  Auxiliary (milestone 7, part E): arrow certificates of list functions of `ListProg`.
-/
import CakeML.Aux.M7PartE.Cert
import CakeML.Basis.ListProg

noncomputable section
open Classical
namespace Aux.M7PartE
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog ListProg
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β : Type}

theorem rev_acc (A : α → v → Prop) : ∀ xs ys : List α,
    Ap (LIST_TYPE A xs) (Ap (LIST_TYPE A ys) (LIST_TYPE A (xs.reverse ++ ys))) rev_v := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    unfold rev_v
    refine recE rfl rfl fun u hu => funE fun w hw => ?_
    obtain rfl : u = Conv (some (TypeStamp (mlit "[]") 1 0)) [] := hu
    cert_go []
    rfl
  | cons x xs ih =>
    intro ys
    unfold rev_v
    refine recE rfl rfl fun u hu => funE fun w hw => ?_
    obtain ⟨u1, u2, rfl, h1, h2⟩ := hu
    cert_go [ih _]
    simp

theorem reverse_cert (A : α → v → Prop) : Arrow (LIST_TYPE A) (LIST_TYPE A) REVERSE reverse_v := by
  unfold reverse_v
  refine clA fun xs u hu => ?_
  cert_go [rev_acc A _ _]
  simp

end Aux.M7PartE
