/-
  Auxiliary (part D): the certificates of the comparisons of pairs and lists.
-/
import CakeML.Aux.MCUPartD.PreludeCerts
import CakeML.Basis.SetProg

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
variable {α β γ δ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {D : δ → v → Prop}

/-- lexicographic comparison of pairs -/
def pairCmp (c : α → β → ordering) (f : γ → δ → ordering) (p : α × γ) (q : β × δ) : ordering :=
  match c p.1 q.1 with
  | .EQUAL => f p.2 q.2
  | res => res

theorem c_mlbasicsProg_pair_compare_v :
    Arrow (Arrow A (Arrow B ORDERING_TYPE)) (Arrow (Arrow C (Arrow D ORDERING_TYPE))
      (Arrow (PAIR_TYPE A C) (Arrow (PAIR_TYPE B D) ORDERING_TYPE))) pairCmp mlbasicsProg.pair_compare_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => funA fun _ _ h4 => ?_
  mcf []
  all_goals simp [pairCmp, *]

theorem c_ListProg_list_compare_v_0 {c : α → β → ordering} {l : List α} {m : List β} :
    Ap (Arrow A (Arrow B ORDERING_TYPE) c) (Ap (LIST_TYPE A l) (Ap (LIST_TYPE B m)
      (ORDERING_TYPE (list_compare c l m)))) ListProg.list_compare_v_0 := by
  unfold ListProg.list_compare_v_0
  induction l generalizing m with
  | nil =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcf []
    all_goals rfl
  | cons x l ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcf [ih]
    all_goals simp [list_compare, *]

end Aux.MCUPartD
