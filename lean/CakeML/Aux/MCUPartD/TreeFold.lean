/-
  Auxiliary (part D): the certificates of `SetProg` for folds, submaps, `every`, `exists`, comparison and `filterWithKey`.
-/
import CakeML.Aux.MCUPartD.TreeCerts
import CakeML.Aux.MCUPartD.TreeLink
import CakeML.Aux.MCUPartD.CompareCerts

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
open balanced_map (balanced_map Tree)
open balanced_map.balanced_map (Bin Tip)
open MapProg (BALANCED_MAP_TYPE)
open SetProg
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
variable {α β γ δ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {D : δ → v → Prop}

theorem link2_bin [Nonempty α] [Nonempty β] (n m : Nat) (y z : α) (b d : β) (s t u w : Tree α β) :
    balanced_map.link2 (Bin n y b s t) (Bin m z d u w) =
      if balanced_map.delta * n < m then balanced_map.balanceL z d (balanced_map.link2 (Bin n y b s t) u) w
      else if balanced_map.delta * m < n then balanced_map.balanceR y b s (balanced_map.link2 t (Bin m z d u w))
      else balanced_map.glue (Bin n y b s t) (Bin m z d u w) := by
  rw [balanced_map.link2]

theorem link2_cert [Nonempty α] [Nonempty β] : ∀ l r : Tree α β,
    Ap (BALANCED_MAP_TYPE A B l) (Ap (BALANCED_MAP_TYPE A B r)
      (BALANCED_MAP_TYPE A B (balanced_map.link2 l r))) link2_v := by
  intro l
  unfold link2_v
  induction l with
  | Tip =>
    intro r
    refine recE rfl rfl fun _ h3 => funE fun _ h4 => ?_
    mcx_tip h3
    mcf []
    all_goals simp [balanced_map.link2]
  | Bin n y b s t _ iht =>
    intro r
    induction r with
    | Tip =>
      refine recE rfl rfl fun _ h3 => funE fun _ h4 => ?_
      mcx_bin h3
      mcx_tip h4
      mcf []
      all_goals simp [balanced_map.link2]
    | Bin m z d u w ihu _ =>
      refine recE rfl rfl fun _ h3 => funE fun _ h4 => ?_
      mcx_bin h3
      mcx_bin h4
      mcf [ihu, iht (Bin m z d u w)]
      all_goals first
        | rw [link2_bin, if_pos (by assumption)]
        | rw [link2_bin, if_neg (by assumption), if_pos (by assumption)]
        | rw [link2_bin, if_neg (by assumption), if_neg (by assumption)]

theorem c_SetProg_link2_v [Nonempty α] [Nonempty β] {l r : Tree α β} :
    Ap (BALANCED_MAP_TYPE A B l) (Ap (BALANCED_MAP_TYPE A B r)
      (BALANCED_MAP_TYPE A B (balanced_map.link2 l r))) link2_v := link2_cert l r

theorem c_SetProg_delete_1_v [Nonempty α] [Nonempty β] {f : γ → α → ordering} {x : γ} {t : Tree α β} :
    Ap (Arrow C (Arrow A ORDERING_TYPE) f) (Ap (C x) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.delete f x t)))) delete_1_v := by
  unfold delete_1_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ihl, ihr]
    all_goals simp [balanced_map.delete, *]

theorem c_SetProg_filterwithkey_v [Nonempty α] [Nonempty β] {p : α → β → Prop} {t : Tree α β} :
    Ap (Arrow A (Arrow B BOOL) p) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.filterWithKey p t))) filterwithkey_v := by
  unfold filterwithkey_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => ?_
    mcx_tip h2
    mcf []
    all_goals rfl
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => ?_
    mcx_bin h2
    mcf [ihl, ihr]
    all_goals simp [balanced_map.filterWithKey, *]

theorem c_SetProg_foldrwithkey_v {f : β → γ → α → α} {z : α} {t : Tree β γ} :
    Ap (Arrow B (Arrow C (Arrow A A)) f) (Ap (A z) (Ap (BALANCED_MAP_TYPE B C t)
      (A (balanced_map.foldrWithKey f z t)))) foldrwithkey_v := by
  unfold foldrwithkey_v
  induction t generalizing z with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ihl, ihr]
    all_goals rfl

theorem c_SetProg_toasclist_v :
    Arrow (BALANCED_MAP_TYPE A B) (LIST_TYPE (PAIR_TYPE A B)) balanced_map.toAscList toasclist_v := by
  refine clA fun t _ h1 => ?_
  refine congrE (T := LIST_TYPE (PAIR_TYPE A B)) (x := balanced_map.foldrWithKey (fun k v l => (k, v) :: l) [] t) ?_ rfl
  mcx [c_SetProg_foldrwithkey_v (B := A) (C := B)]

theorem asc_fold (t : Tree α β) : ∀ z : List (α × β),
    balanced_map.foldrWithKey (fun k v l => (k, v) :: l) z t = balanced_map.toAscList t ++ z := by
  induction t with
  | Tip => intro z; rfl
  | Bin n k v l r hl hr =>
    intro z
    unfold balanced_map.toAscList
    simp only [balanced_map.foldrWithKey, hl, hr, List.append_nil, List.append_assoc, List.cons_append]

theorem asc_bin {n : Nat} {k : α} {x : β} {l r : Tree α β} :
    balanced_map.toAscList (Bin n k x l r) = balanced_map.toAscList l ++ (k, x) :: balanced_map.toAscList r := by
  unfold balanced_map.toAscList
  simp only [balanced_map.foldrWithKey, asc_fold, List.append_nil]

theorem every_bin {p : α → β → Prop} {n : Nat} {k : α} {x : β} {l r : Tree α β} :
    balanced_map.every p (Bin n k x l r) ↔ p k x ∧ balanced_map.every p l ∧ balanced_map.every p r := by
  simp only [balanced_map.every, asc_bin, List.mem_append, List.mem_cons]
  constructor
  · exact fun h => ⟨h _ (.inr (.inl rfl)), fun z hz => h z (.inl hz), fun z hz => h z (.inr (.inr hz))⟩
  · rintro ⟨h1, h2, h3⟩ z (hz | rfl | hz)
    · exact h2 z hz
    · exact h1
    · exact h3 z hz

theorem exists_bin {p : α → β → Prop} {n : Nat} {k : α} {x : β} {l r : Tree α β} :
    balanced_map.exists p (Bin n k x l r) ↔ p k x ∨ balanced_map.exists p l ∨ balanced_map.exists p r := by
  simp only [balanced_map.exists, asc_bin, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨z, hz | rfl | hz, h⟩
    · exact .inr (.inl ⟨z, hz, h⟩)
    · exact .inl h
    · exact .inr (.inr ⟨z, hz, h⟩)
  · rintro (h | ⟨z, hz, h⟩ | ⟨z, hz, h⟩)
    · exact ⟨_, .inr (.inl rfl), h⟩
    · exact ⟨z, .inl hz, h⟩
    · exact ⟨z, .inr (.inr hz), h⟩

theorem c_SetProg_every_1_v {p : α → β → Prop} {t : Tree α β} :
    Ap (Arrow A (Arrow B BOOL) p) (Ap (BALANCED_MAP_TYPE A B t) (BOOL (balanced_map.every p t))) every_1_v := by
  unfold every_1_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => ?_
    mcx_tip h2
    mcf []
    all_goals exact (eq_true fun _ h => nomatch h).symm
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => ?_
    mcx_bin h2
    mcf [ihl, ihr]
    all_goals simp [every_bin, *]

theorem c_SetProg_exists_1_v {p : α → β → Prop} {t : Tree α β} :
    Ap (Arrow A (Arrow B BOOL) p) (Ap (BALANCED_MAP_TYPE A B t) (BOOL (balanced_map.exists p t))) exists_1_v := by
  unfold exists_1_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => ?_
    mcx_tip h2
    mcf []
    all_goals exact (eq_false fun ⟨_, h, _⟩ => nomatch h).symm
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => ?_
    mcx_bin h2
    mcf [ihl, ihr]
    all_goals simp [exists_bin, *]

theorem «c_SetProg_submap'_v» {c : α → β → ordering} {f : γ → δ → Prop} {s : Tree α γ} {t : Tree β δ} :
    Ap (Arrow A (Arrow B ORDERING_TYPE) c) (Ap (Arrow C (Arrow D BOOL) f) (Ap (BALANCED_MAP_TYPE A C s)
      (Ap (BALANCED_MAP_TYPE B D t) (BOOL (balanced_map.submap' c f s t))))) submap'_v := by
  unfold submap'_v
  induction s generalizing t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf []
    all_goals simp [balanced_map.submap']
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    cases t with
    | Tip =>
      mcf []
      all_goals simp [balanced_map.submap', balanced_map.splitLookup]
    | Bin m z d u w =>
      mcf [ihl, ihr]
      all_goals simp [balanced_map.submap', *, and_assoc]

theorem c_SetProg_issubmapofby_v :
    Arrow (Arrow A (Arrow B ORDERING_TYPE)) (Arrow (Arrow C (Arrow D BOOL)) (Arrow (BALANCED_MAP_TYPE A C)
      (Arrow (BALANCED_MAP_TYPE B D) BOOL))) balanced_map.isSubmapOfBy issubmapofby_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => funA fun _ _ h4 => ?_
  mcf []
  all_goals rfl

theorem c_SetProg_issubmapof_v (hC : EqualityType C) :
    Arrow (Arrow A (Arrow B ORDERING_TYPE)) (Arrow (BALANCED_MAP_TYPE A C)
      (Arrow (BALANCED_MAP_TYPE B C) BOOL)) balanced_map.isSubmapOf issubmapof_v := by
  refine clA fun c _ h1 => funA fun s _ h2 => funA fun t _ h3 => ?_
  refine congrE (T := BOOL) (x := balanced_map.isSubmapOfBy c Eq s t) ?_ rfl
  refine apE (apE (apE (apE (varE rfl (arr4 (c_SetProg_issubmapofby_v (A := A) (B := B) (C := C) (D := C)))) ?_) ?_) ?_) ?_ <;> mcx []

theorem c_SetProg_compare_1_v :
    Arrow (Arrow A (Arrow B ORDERING_TYPE)) (Arrow (Arrow C (Arrow D ORDERING_TYPE)) (Arrow (BALANCED_MAP_TYPE A C)
      (Arrow (BALANCED_MAP_TYPE B D) ORDERING_TYPE))) balanced_map.compare compare_1_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => funA fun _ _ h4 => ?_
  mcf []
  all_goals rfl

end Aux.MCUPartD
