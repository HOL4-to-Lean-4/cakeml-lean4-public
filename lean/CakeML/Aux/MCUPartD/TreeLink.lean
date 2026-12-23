/-
  Auxiliary (part D): the certificates of `insertMin`, `insertMax`, `bin`, `link`, `filterLt` and `filterGt` of `SetProg`.
-/
import CakeML.Aux.MCUPartD.TreeBalanceL
import CakeML.Aux.MCUPartD.TreeBalanceR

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
variable {α β γ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop}

theorem c_SetProg_insertmin_v {x : α} {a : β} {t : Tree α β} :
    Ap (A x) (Ap (B a) (Ap (BALANCED_MAP_TYPE A B t) (BALANCED_MAP_TYPE A B (balanced_map.insertMin x a t))))
      insertmin_v := by
  unfold insertmin_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n y b l r ih _ =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ih]
    all_goals rfl

theorem c_SetProg_insertmax_v {x : α} {a : β} {t : Tree α β} :
    Ap (A x) (Ap (B a) (Ap (BALANCED_MAP_TYPE A B t) (BALANCED_MAP_TYPE A B (balanced_map.insertMax x a t))))
      insertmax_v := by
  unfold insertmax_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n y b l r _ ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ih]
    all_goals rfl

theorem c_SetProg_bin_v :
    Arrow A (Arrow B (Arrow (BALANCED_MAP_TYPE A B) (Arrow (BALANCED_MAP_TYPE A B) (BALANCED_MAP_TYPE A B))))
      balanced_map.bin bin_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => funA fun _ _ h4 => ?_
  mcf []
  all_goals (simp only [balanced_map.bin]; congr 1; omega)

theorem link_bin (x : α) (a : β) (n m : Nat) (y z : α) (b d : β) (s t u w : Tree α β) :
    balanced_map.link x a (Bin n y b s t) (Bin m z d u w) =
      if balanced_map.delta * n < m then balanced_map.balanceL z d (balanced_map.link x a (Bin n y b s t) u) w
      else if balanced_map.delta * m < n then balanced_map.balanceR y b s (balanced_map.link x a t (Bin m z d u w))
      else balanced_map.bin x a (Bin n y b s t) (Bin m z d u w) := by
  rw [balanced_map.link]

theorem link_cert{x : α} {a : β} : ∀ l r : Tree α β,
    Ap (A x) (Ap (B a) (Ap (BALANCED_MAP_TYPE A B l) (Ap (BALANCED_MAP_TYPE A B r)
      (BALANCED_MAP_TYPE A B (balanced_map.link x a l r))))) link_v := by
  intro l
  unfold link_v
  induction l with
  | Tip =>
    intro r
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcx_tip h3
    mcf []
    all_goals simp [balanced_map.link]
  | Bin n y b s t _ iht =>
    intro r
    induction r with
    | Tip =>
      refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
      mcx_bin h3
      mcx_tip h4
      mcf []
      all_goals simp [balanced_map.link]
    | Bin m z d u w ihu _ =>
      refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
      mcx_bin h3
      mcx_bin h4
      mcf [ihu, iht (Bin m z d u w)]
      all_goals first
        | rw [link_bin, if_pos (by assumption)]
        | rw [link_bin, if_neg (by assumption), if_pos (by assumption)]
        | rw [link_bin, if_neg (by assumption), if_neg (by assumption)]

theorem c_SetProg_link_v {x : α} {a : β} {l r : Tree α β} :
    Ap (A x) (Ap (B a) (Ap (BALANCED_MAP_TYPE A B l) (Ap (BALANCED_MAP_TYPE A B r)
      (BALANCED_MAP_TYPE A B (balanced_map.link x a l r))))) link_v := link_cert l r

theorem c_SetProg_filterlt_help_v {f : α → γ → ordering} {a : γ} {t : Tree α β} :
    Ap (Arrow A (Arrow C ORDERING_TYPE) f) (Ap (C a) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.filterLt_help f a t)))) filterlt_help_v := by
  unfold filterlt_help_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n x b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ihl, ihr]
    all_goals simp [balanced_map.filterLt_help, balanced_map.filterLt, *]

theorem filterLt_none {f : α → γ → ordering} (t : Tree α β) : balanced_map.filterLt f none t = t := by
  cases t <;> simp [balanced_map.filterLt]

theorem c_SetProg_filterlt_v :
    Arrow (Arrow A (Arrow C ORDERING_TYPE)) (Arrow (OPTION_TYPE C) (Arrow (BALANCED_MAP_TYPE A B)
      (BALANCED_MAP_TYPE A B))) balanced_map.filterLt filterlt_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals first | rfl | exact (filterLt_none _).symm

theorem c_SetProg_filtergt_help_v {f : γ → α → ordering} {a : γ} {t : Tree α β} :
    Ap (Arrow C (Arrow A ORDERING_TYPE) f) (Ap (C a) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.filterGt_help f a t)))) filtergt_help_v := by
  unfold filtergt_help_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n x b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ihl, ihr]
    all_goals simp [balanced_map.filterGt_help, balanced_map.filterGt, *]

theorem filterGt_none {f : γ → α → ordering} (t : Tree α β) : balanced_map.filterGt f none t = t := by
  cases t <;> simp [balanced_map.filterGt]

theorem c_SetProg_filtergt_v :
    Arrow (Arrow C (Arrow A ORDERING_TYPE)) (Arrow (OPTION_TYPE C) (Arrow (BALANCED_MAP_TYPE A B)
      (BALANCED_MAP_TYPE A B))) balanced_map.filterGt filtergt_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals first | rfl | exact (filterGt_none _).symm

theorem c_SetProg_insertr_v {f : α → α → ordering} {x : α} {a : β} {t : Tree α β} :
    Ap (Arrow A (Arrow A ORDERING_TYPE) f) (Ap (A x) (Ap (B a) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.insertR f x a t))))) insertr_v := by
  unfold insertr_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h0 => funE fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h0 => funE fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ihl, ihr]
    all_goals simp [balanced_map.insertR, *]

theorem c_SetProg_insert_1_v {f : α → α → ordering} {x : α} {a : β} {t : Tree α β} :
    Ap (Arrow A (Arrow A ORDERING_TYPE) f) (Ap (A x) (Ap (B a) (Ap (BALANCED_MAP_TYPE A B t)
      (BALANCED_MAP_TYPE A B (balanced_map.insert f x a t))))) insert_1_v := by
  unfold insert_1_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h0 => funE fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals rfl
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h0 => funE fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ihl, ihr]
    all_goals simp [balanced_map.insert, *]

theorem c_SetProg_lookup_1_v {f : γ → α → ordering} {x : γ} {t : Tree α β} :
    Ap (Arrow C (Arrow A ORDERING_TYPE) f) (Ap (C x) (Ap (BALANCED_MAP_TYPE A B t)
      (OPTION_TYPE B (balanced_map.lookup f x t)))) lookup_1_v := by
  unfold lookup_1_v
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
    all_goals simp [balanced_map.lookup, *]

theorem c_SetProg_member_1_v {f : γ → α → ordering} {x : γ} {t : Tree α β} :
    Ap (Arrow C (Arrow A ORDERING_TYPE) f) (Ap (C x) (Ap (BALANCED_MAP_TYPE A B t)
      (BOOL (balanced_map.member f x t)))) member_1_v := by
  unfold member_1_v
  induction t with
  | Tip =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_tip h3
    mcf []
    all_goals simp [balanced_map.member, balanced_map.lookup]
  | Bin n y b l r ihl ihr =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
    mcx_bin h3
    mcf [ihl, ihr]
    all_goals simp [balanced_map.member, balanced_map.lookup, *]

theorem c_SetProg_splitlookup_v {f : γ → α → ordering} {x : γ} {t : Tree α β} :
    Ap (Arrow C (Arrow A ORDERING_TYPE) f) (Ap (C x) (Ap (BALANCED_MAP_TYPE A B t)
      (PAIR_TYPE (BALANCED_MAP_TYPE A B) (PAIR_TYPE (OPTION_TYPE B) (BALANCED_MAP_TYPE A B))
        (balanced_map.splitLookup f x t)))) splitlookup_v := by
  unfold splitlookup_v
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
    all_goals simp [balanced_map.splitLookup, *]

end Aux.MCUPartD
