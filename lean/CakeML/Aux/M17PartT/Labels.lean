import CakeML.Aux.M17PartT.Trees
import CakeML.Compiler.Backend.Proofs.DataLiveProof
import CakeML.Compiler.Backend.Proofs.DataSpaceProof
import CakeML.Compiler.Backend.Proofs.DataSimpProof
namespace Aux.M17PartT
open HOL
theorem labels_list (xs : List bvi.exp) :
    BIGUNION (LIST_TO_SET (MAP bviProps.get_code_labels xs)) = bviProps.get_code_labels_list xs := by
  funext k
  induction xs with
  | nil => simp [BIGUNION, LIST_TO_SET, MAP, bviProps.get_code_labels_list, EMPTY]
  | cons x xs ih =>
    simp [BIGUNION, LIST_TO_SET, MAP, bviProps.get_code_labels_list, UNION] at ih ⊢
    rw [← ih]
theorem ticks_labels (n : Nat) (p : dataLang.prog) :
    dataProps.get_code_labels (dataLang.mk_ticks n p) = dataProps.get_code_labels p := by
  unfold dataLang.mk_ticks
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [FUNPOW]
    funext k
    simpa [dataProps.get_code_labels, UNION, EMPTY] using congrFun (ih (dataLang.Tick.Seq p)) k
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem compile_labels
    (hi : ∀ a b c d e, dataProps.get_code_labels (bvi_to_data.iAssign a b c d e) =
      closLang.assign_get_code_label b) (a : Nat) (b : List Nat) (c : Prop) (d : List Nat) (e : List bvi.exp) :
    SUBSET (dataProps.get_code_labels (bvi_to_data.compile a b c d e).1)
      (bviProps.get_code_labels_list e) := by
  induction a, b, c, d, e using bvi_to_data.compile.induct <;>
    rw [bvi_to_data.compile.eq_def] <;>
    simp_all only [Prod.fst, hi, ticks_labels, dataProps.get_code_labels,
      bviProps.get_code_labels_list, bviProps.get_code_labels]
  all_goals
    simp_all only [SUBSET, UNION, EMPTY, INSERT, ↓reduceIte, Prod.fst,
      hi, ticks_labels, dataProps.get_code_labels]
    try split <;>
      simp_all only [apply_ite, ↓reduceIte, Prod.fst, hi, ticks_labels, dataProps.get_code_labels,
        bviProps.get_code_labels, UNION, EMPTY, INSERT]
  all_goals grind (splits := 15) only [dataProps.get_code_labels, bviProps.get_code_labels,
    ticks_labels, UNION, EMPTY, INSERT]
end Aux.M17PartT
namespace Aux.M17PartT
open HOL
theorem optimise_labels (p : dataLang.prog) :
    SUBSET (dataProps.get_code_labels (bvi_to_data.optimise p)) (dataProps.get_code_labels p) := by
  intro k hk
  unfold bvi_to_data.optimise at hk
  rw [data_spaceProof.get_code_labels_compile] at hk
  have h := data_simpProof.get_code_labels_simp (data_live.compile p LN).1 dataLang.Skip k hk
  rcases h with h | h
  · exact data_liveProof.get_code_labels_compile p LN k h
  · exact h.elim
end Aux.M17PartT
