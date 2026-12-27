import CakeML.Compiler.Backend.RegAlloc.LinearScan
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace reg_allocProg
open HOL
open linear_scan (colors_sub linear_scan_hidden_state)
open ml_monadBase (exc st_ex_bind st_ex_return)
open reg_alloc (state_exn)

/- HOL4: map_colors_sub [] = st_ex_return [] ∧
  ∀x xs. map_colors_sub (x::xs) = do fx <- colors_sub x; fxs <- map_colors_sub xs; st_ex_return (fx::fxs) od -/
def map_colors_sub : List Nat → linear_scan_hidden_state → exc (List Nat) state_exn × linear_scan_hidden_state
  | [] => st_ex_return []
  | x :: xs =>
    st_ex_bind (colors_sub x) fun fx => st_ex_bind (map_colors_sub xs) fun fxs => st_ex_return (fx :: fxs)

end reg_allocProg

namespace reg_allocProg
open HOL
open linear_scan (colors_sub linear_scan_hidden_state)
open ml_monadBase (exc)
open reg_alloc (Atemp adj_ls_sub algorithm clash_tree considered_var deg_or_inf degrees_sub do_reg_alloc ira_state move_related_sub node_tag_sub ra_state reg_alloc_aux run_ira_state st_ex_FILTER st_ex_MAP st_ex_PARTITION state_exn tag)

/- HOL4: st_ex_MAP adj_ls_sub = st_ex_MAP (λv. adj_ls_sub v) ∧ st_ex_MAP node_tag_sub = st_ex_MAP (λv. node_tag_sub v) ∧
  st_ex_PARTITION move_related_sub = st_ex_PARTITION (λv. move_related_sub v) ∧ st_ex_MAP degrees_sub = st_ex_MAP (λv. degrees_sub v) ∧
  st_ex_FILTER (considered_var k) xs ys = st_ex_FILTER (λv. considered_var k v) xs ys ∧ st_ex_MAP (deg_or_inf kk) xs = st_ex_MAP (λx. deg_or_inf kk x) xs -/
theorem rewrite_subs (k : Nat) (xs : List Nat) (ys : List Nat) (kk : Nat) :
    (st_ex_MAP adj_ls_sub = st_ex_MAP fun v => adj_ls_sub v) ∧
      (st_ex_MAP node_tag_sub = st_ex_MAP fun v => node_tag_sub v) ∧
        (st_ex_PARTITION move_related_sub = st_ex_PARTITION fun v => move_related_sub v) ∧
          (st_ex_MAP degrees_sub = st_ex_MAP fun v => degrees_sub v) ∧
            st_ex_FILTER (considered_var k) xs ys = st_ex_FILTER (fun v => considered_var k v) xs ys ∧
              st_ex_MAP (deg_or_inf kk) xs = st_ex_MAP (fun x => deg_or_inf kk x) xs := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: ∀k mtable ct forced fs x.
    reg_alloc_aux alg scost k mtable ct forced fs x =
    run_ira_state (do_reg_alloc alg scost k mtable ct forced fs x)
      <|adj_ls := (SND (SND x),[]); node_tag := (SND (SND x),Atemp); degrees := (SND (SND x),0); dim := SND (SND x); simp_wl := []; spill_wl := [];
        freeze_wl := []; avail_moves_wl := []; unavail_moves_wl := []; coalesced := (... ,... ); move_related := ... ; stack := []|> -/
theorem reg_alloc_aux_trans_def (alg : algorithm) (scost : Option (spt Nat)) (k : Nat) (mtable : List (Nat × Nat × Nat)) (ct : clash_tree) (forced : List (Nat × Nat)) (fs : spt Unit) (x : spt Nat × spt Nat × Nat) :
    reg_alloc_aux alg scost k mtable ct forced fs x =
      run_ira_state (do_reg_alloc alg scost k mtable ct forced fs x)
        {
          adj_ls := (Prod.snd (Prod.snd x), []), node_tag := (Prod.snd (Prod.snd x), Atemp),
          degrees := (Prod.snd (Prod.snd x), 0), dim := Prod.snd (Prod.snd x), simp_wl := [], spill_wl := [],
          freeze_wl := [], avail_moves_wl := [], unavail_moves_wl := [], coalesced := (Prod.snd (Prod.snd x), 0),
          move_related := (Prod.snd (Prod.snd x), False), stack := [] : ira_state } := by
  rfl

/- HOL4: map_colors_sub = st_ex_MAP colors_sub -/
theorem map_colors_sub_eq : map_colors_sub = st_ex_MAP colors_sub := by
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [map_colors_sub, st_ex_MAP, ih]

end reg_allocProg
