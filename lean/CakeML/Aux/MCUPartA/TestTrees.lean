/-
  Auxiliary (certificates of the translated programs, part A): functions on tree types of the translator test.
-/
import CakeML.Aux.MCUPartA.TestLists

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
open ml_translator_test (rose_tree rose_flatten rose_flatten_v rose_label rose_label_v list_data list_data_length1
  list_data_length2 list_data_length1_v list_data_length2_v pexp pexp_count pexp_counts pexp_count_pes pexp_count_v
  pexp_counts_v pexp_count_pes_v induction_tree induction_fold induction_fold_v dest_A2 dest_a2_v dest_Var dest_var_v
  test3 test3_v tt
  ML_TRANSLATOR_TEST_ROSE_TREE_TYPE ML_TRANSLATOR_TEST_LIST_DATA_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE
  ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE ML_TRANSLATOR_TEST_B_TY_TYPE ML_TRANSLATOR_TEST_A_TY_TYPE
  ML_TRANSLATOR_TEST_EXPDECAST_TYPE ML_TRANSLATOR_TEST_TYAST_TYPE ML_TRANSLATOR_TEST_TT_TYPE)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type}

/-! rose trees -/

theorem roseList : ∀ (ts : List rose_tree) (u : v), ml_translator_test.Aux.ML_TRANSLATOR_TEST_ROSE_TREE_TYPE_aux_1 ts u →
    LIST_TYPE ML_TRANSLATOR_TEST_ROSE_TREE_TYPE ts u
  | [], u, h => by
    simp only [ml_translator_test.Aux.ML_TRANSLATOR_TEST_ROSE_TREE_TYPE_aux_1] at h
    exact h
  | t :: ts, u, h => by
    simp only [ml_translator_test.Aux.ML_TRANSLATOR_TEST_ROSE_TREE_TYPE_aux_1] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    exact ⟨y0, y1, rfl, h0, roseList ts y1 h1⟩

theorem flatEq : ∀ xs : List (List α), FLAT xs = xs.flatten
  | [] => rfl
  | x :: xs => by rw [FLAT, flatEq xs]; rfl

theorem t_rose_flatten : ∀ t : rose_tree, Ap (ML_TRANSLATOR_TEST_ROSE_TREE_TYPE t) (LIST_TYPE NUM (rose_flatten t)) rose_flatten_v
  | .RoseLeaf n => by
    unfold rose_flatten_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_ROSE_TREE_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    rw [rose_flatten]
    exact matV rfl rfl (consE rfl (varE rfl h0) (nilE rfl))
  | .RoseNode n ts => by
    have ih : ∀ t ∈ ts, Ap (ML_TRANSLATOR_TEST_ROSE_TREE_TYPE t) (LIST_TYPE NUM (rose_flatten t)) rose_flatten_v :=
      fun t _ => t_rose_flatten t
    unfold rose_flatten_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_ROSE_TREE_TYPE] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    have h1 := roseList _ _ h1
    rw [rose_flatten, ← flatEq]
    exact matV rfl rfl (consE rfl (varE rfl h0) (apE (varE rfl (t_flat NUM _))
      (apE (apE (varE rfl (t_map ML_TRANSLATOR_TEST_ROSE_TREE_TYPE (LIST_TYPE NUM) rose_flatten ts))
        (funV fun t ht => clE fun _ g => apE (varE (w := rose_flatten_v) rfl (ih t ht)) (varE rfl g))) (varE rfl h1))))
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  simp_wf; omega

theorem t_rose_label : ∀ (t : rose_tree) (k : Nat), Ap (NUM k) (Ap (ML_TRANSLATOR_TEST_ROSE_TREE_TYPE t)
    (LIST_TYPE NUM (rose_label k t))) rose_label_v
  | .RoseLeaf n, k => by
    unfold rose_label_v
    refine recE rfl rfl fun w g => funE fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_ROSE_TREE_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    rw [rose_label]
    exact matV rfl rfl (consE rfl (numAdd (varE rfl g) (varE rfl h0)) (nilE rfl))
  | .RoseNode n ts, k => by
    have ih : ∀ t ∈ ts, Ap (NUM (k + 1)) (Ap (ML_TRANSLATOR_TEST_ROSE_TREE_TYPE t)
        (LIST_TYPE NUM (rose_label (k + 1) t))) rose_label_v :=
      fun t _ => t_rose_label t (k + 1)
    unfold rose_label_v
    refine recE rfl rfl fun w g => funE fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_ROSE_TREE_TYPE] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    have h1 := roseList _ _ h1
    rw [rose_label, ← flatEq]
    exact matV rfl rfl (consE rfl (numAdd (varE rfl g) (varE rfl h0)) (apE (varE rfl (t_flat NUM _))
      (apE (apE (varE rfl (t_map ML_TRANSLATOR_TEST_ROSE_TREE_TYPE (LIST_TYPE NUM) (rose_label (k + 1)) ts))
        (funV fun t ht => clE fun _ f => apE (apE (varE (w := rose_label_v) rfl (ih t ht)) (succE (varE rfl g)))
          (varE rfl f))) (varE rfl h1))))
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  simp_wf; omega

/-! list_data -/

theorem dataList : ∀ (ts : List list_data) (u : v), ml_translator_test.Aux.ML_TRANSLATOR_TEST_LIST_DATA_TYPE_aux_1 ts u →
    LIST_TYPE ML_TRANSLATOR_TEST_LIST_DATA_TYPE ts u
  | [], u, h => by
    simp only [ml_translator_test.Aux.ML_TRANSLATOR_TEST_LIST_DATA_TYPE_aux_1] at h
    exact h
  | t :: ts, u, h => by
    simp only [ml_translator_test.Aux.ML_TRANSLATOR_TEST_LIST_DATA_TYPE_aux_1] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    exact ⟨y0, y1, rfl, h0, dataList ts y1 h1⟩

theorem t_data2_of : ∀ ds : List list_data,
    (∀ d ∈ ds, Ap (ML_TRANSLATOR_TEST_LIST_DATA_TYPE d) (NUM (list_data_length1 d)) list_data_length1_v) →
    Ap (LIST_TYPE ML_TRANSLATOR_TEST_LIST_DATA_TYPE ds) (NUM (list_data_length2 ds)) list_data_length2_v := by
  unfold list_data_length2_v
  intro ds
  induction ds with
  | nil =>
    intro _
    refine recE rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    rw [list_data_length2]
    exact matV rfl rfl zeroE
  | cons d ds ih =>
    intro hd
    have ih := ih fun d h => hd d (List.mem_cons_of_mem _ h)
    refine recE rfl rfl fun u h => ?_
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    rw [list_data_length2]
    exact matV rfl rfl (numAdd (apE (varE (w := list_data_length1_v) rfl (hd d List.mem_cons_self)) (varE rfl h0))
      (apE (varE rfl ih) (varE rfl h1)))

theorem t_data1 : ∀ d : list_data, Ap (ML_TRANSLATOR_TEST_LIST_DATA_TYPE d) (NUM (list_data_length1 d)) list_data_length1_v
  | .LeafData n => by
    unfold list_data_length1_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_LIST_DATA_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    rw [list_data_length1]
    exact matV rfl rfl (varE rfl h0)
  | .ListData ds => by
    have ih := t_data2_of ds fun d _ => t_data1 d
    unfold list_data_length1_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_LIST_DATA_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    rw [list_data_length1]
    exact matV rfl rfl (apE (varE (w := list_data_length2_v) rfl ih) (varE rfl (dataList _ _ h0)))
termination_by d => sizeOf d
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  simp_wf; omega

/-! pexp -/

theorem pexpList : ∀ (ts : List pexp) (u : v), ml_translator_test.Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_1 ts u →
    LIST_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE ts u
  | [], u, h => by
    simp only [ml_translator_test.Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_1] at h
    exact h
  | t :: ts, u, h => by
    simp only [ml_translator_test.Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_1] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    exact ⟨y0, y1, rfl, h0, pexpList ts y1 h1⟩

theorem pesList : ∀ (ts : List (Nat × pexp)) (u : v), ml_translator_test.Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_2 ts u →
    LIST_TYPE (PAIR_TYPE NUM ML_TRANSLATOR_TEST_PEXP_TYPE) ts u
  | [], u, h => by
    simp only [ml_translator_test.Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_2] at h
    exact h
  | (n,t) :: ts, u, h => by
    simp only [ml_translator_test.Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_2,
      ml_translator_test.Aux.ML_TRANSLATOR_TEST_PEXP_TYPE_aux_3] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    exact ⟨y0, y1, rfl, h0, pesList ts y1 h1⟩

theorem t_counts_of : ∀ es : List pexp,
    (∀ d ∈ es, Ap (ML_TRANSLATOR_TEST_PEXP_TYPE d) (NUM (pexp_count d)) pexp_count_v) →
    Ap (LIST_TYPE ML_TRANSLATOR_TEST_PEXP_TYPE es) (NUM (pexp_counts es)) pexp_counts_v := by
  unfold pexp_counts_v
  intro es
  induction es with
  | nil =>
    intro _
    refine recE rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    rw [pexp_counts]
    exact matV rfl rfl zeroE
  | cons d ds ih =>
    intro hd
    have ih := ih fun d h => hd d (List.mem_cons_of_mem _ h)
    refine recE rfl rfl fun u h => ?_
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    rw [pexp_counts]
    exact matV rfl rfl (numAdd (apE (varE (w := pexp_count_v) rfl (hd d List.mem_cons_self)) (varE rfl h0))
      (apE (varE rfl ih) (varE rfl h1)))

theorem t_pes_of : ∀ ps : List (Nat × pexp),
    (∀ p ∈ ps, Ap (ML_TRANSLATOR_TEST_PEXP_TYPE p.2) (NUM (pexp_count p.2)) pexp_count_v) →
    Ap (LIST_TYPE (PAIR_TYPE NUM ML_TRANSLATOR_TEST_PEXP_TYPE) ps) (NUM (pexp_count_pes ps)) pexp_count_pes_v := by
  unfold pexp_count_pes_v
  intro ps
  induction ps with
  | nil =>
    intro _
    refine recE rfl rfl fun u h => ?_
    obtain rfl : u = _ := h
    rw [pexp_count_pes]
    exact matV rfl rfl zeroE
  | cons p ps ih =>
    intro hd
    have ih := ih fun d h => hd d (List.mem_cons_of_mem _ h)
    have hp := hd p List.mem_cons_self
    obtain ⟨n, e⟩ := p
    refine recE rfl rfl fun u h => ?_
    obtain ⟨y0, y1, rfl, ⟨y2, y3, rfl, h2, h3⟩, h1⟩ := h
    rw [pexp_count_pes]
    exact matV rfl rfl (matV rfl rfl (numAdd (numAdd (varE rfl h2) (apE (varE (w := pexp_count_v) rfl hp) (varE rfl h3)))
      (apE (varE rfl ih) (varE rfl h1))))

theorem t_count : ∀ e : pexp, Ap (ML_TRANSLATOR_TEST_PEXP_TYPE e) (NUM (pexp_count e)) pexp_count_v
  | .PLit n => by
    unfold pexp_count_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_PEXP_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    rw [pexp_count]
    exact matV rfl rfl (varE rfl h0)
  | .PCon o es => by
    have ih := t_counts_of es fun d _ => t_count d
    unfold pexp_count_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_PEXP_TYPE] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    rw [pexp_count]
    exact matV rfl rfl (apE (varE (w := pexp_counts_v) rfl ih) (varE rfl (pexpList _ _ h1)))
  | .PMat e ps => by
    have ih := t_pes_of ps fun d _ => t_count d.2
    have ih0 := t_count e
    unfold pexp_count_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_PEXP_TYPE] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    rw [pexp_count]
    exact matV rfl rfl (numAdd (apE (varE (w := pexp_count_v) rfl ih0) (varE rfl h0))
      (apE (varE (w := pexp_count_pes_v) rfl ih) (varE rfl (pesList _ _ h1))))
termination_by e => sizeOf e
decreasing_by
  · have := List.sizeOf_lt_of_mem ‹_ ∈ _›
    simp_wf; omega
  · have := List.sizeOf_lt_of_mem ‹_ ∈ _›
    have h2 : sizeOf d.2 < sizeOf d := by obtain ⟨n, e⟩ := d; simp; omega
    simp_wf; omega
  · simp_wf; omega

/-! a tree with recursion in an accumulator -/

theorem t_ind_fold (A : α → v → Prop) : ∀ (t : induction_tree α) (n : Nat),
    Ap (NUM n) (Ap (ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE A t) (NUM (induction_fold n t))) induction_fold_v
  | .IndTip x, n => by
    unfold induction_fold_v
    refine recE rfl rfl fun w g => funE fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    exact matV rfl rfl (congrE (varE rfl g) (by simp [induction_fold]))
  | .IndLink x, n => by
    unfold induction_fold_v
    refine recE rfl rfl fun w g => funE fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    exact matV rfl rfl (congrE (varE rfl g) (by simp [induction_fold]))
  | .IndBranch l r, n => by
    have ihr := t_ind_fold A r n
    have ihl := t_ind_fold A l (induction_fold n r)
    unfold induction_fold_v
    refine recE rfl rfl fun w g => funE fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_INDUCTION_TREE_TYPE] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    exact matV rfl rfl (congrE (apE (apE (varE (w := induction_fold_v) rfl ihl)
      (apE (apE (varE (w := induction_fold_v) rfl ihr) (varE rfl g)) (varE rfl h1))) (varE rfl h0))
      (by simp [induction_fold]))
termination_by t => sizeOf t
decreasing_by all_goals (simp_wf; omega)

/-! partial destructors -/

theorem t_dest_A2 : Arrow ML_TRANSLATOR_TEST_B_TY_TYPE (ml_translator_test.OPTION_TYPE ML_TRANSLATOR_TEST_A_TY_TYPE)
    dest_A2 dest_a2_v := by
  refine clA fun x u h => ?_
  cases x with
  | B2 =>
    simp only [ML_TRANSLATOR_TEST_B_TY_TYPE] at h
    subst h
    exact matV rfl rfl (tNone rfl)
  | A2 a =>
    simp only [ML_TRANSLATOR_TEST_B_TY_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    exact matV rfl rfl (tSome rfl (varE rfl h0))

theorem t_dest_Var : Arrow ML_TRANSLATOR_TEST_EXPDECAST_TYPE
    (ml_translator_test.OPTION_TYPE (PAIR_TYPE (LIST_TYPE CHAR) ML_TRANSLATOR_TEST_TYAST_TYPE)) dest_Var dest_var_v := by
  refine clA fun x u h => ?_
  cases x with
  | expdecTysig a b =>
    simp only [ML_TRANSLATOR_TEST_EXPDECAST_TYPE] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    exact matV rfl rfl (tSome rfl (pairE (varE rfl h0) (varE rfl h1)))
  | expdecPatbind a b =>
    simp only [ML_TRANSLATOR_TEST_EXPDECAST_TYPE] at h
    obtain ⟨y0, y1, rfl, h0, h1⟩ := h
    exact matV rfl rfl (tNone rfl)
  | expdecFunbind a b c =>
    simp only [ML_TRANSLATOR_TEST_EXPDECAST_TYPE] at h
    obtain ⟨y0, y1, y2, rfl, h0, h1, h2⟩ := h
    exact matV rfl rfl (tNone rfl)

/-! nested recursion through options, lists and pairs -/

theorem t_test3 : ∀ x : tt, Ap (ML_TRANSLATOR_TEST_TT_TYPE x) (LIST_TYPE UNIT_TYPE (test3 x)) test3_v
  | .AA1 => by
    unfold test3_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_TT_TYPE] at h
    subst h
    rw [test3]
    exact matV rfl rfl (consE rfl unitE (nilE rfl))
  | .BB1 x => by
    have ih := t_test3 x
    unfold test3_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_TT_TYPE] at h
    obtain ⟨y0, rfl, h0⟩ := h
    rw [test3]
    exact matV rfl rfl (appendE (apE (varE (w := test3_v) rfl ih) (varE rfl h0)) (consE rfl unitE (nilE rfl)))
  | .CC1 none => by
    unfold test3_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_TT_TYPE, ml_translator_test.Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_1] at h
    obtain ⟨y0, rfl, rfl⟩ := h
    rw [test3]
    exact matV rfl rfl (matV rfl rfl (nilE rfl))
  | .CC1 (some x) => by
    have ih := t_test3 x
    unfold test3_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_TT_TYPE, ml_translator_test.Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_1] at h
    obtain ⟨y0, rfl, y1, rfl, h1⟩ := h
    rw [test3]
    exact matV rfl rfl (matV rfl rfl (appendE (apE (varE (w := test3_v) rfl ih) (varE rfl h1))
      (apE (varE rfl (t_reverse UNIT_TYPE _)) (apE (varE (w := test3_v) rfl ih) (varE rfl h1)))))
  | .DD1 [] => by
    unfold test3_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_TT_TYPE, ml_translator_test.Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_2] at h
    obtain ⟨y0, rfl, rfl⟩ := h
    rw [test3]
    exact matV rfl rfl (matV rfl rfl (consE rfl unitE (consE rfl unitE (nilE rfl))))
  | .DD1 (x :: xs) => by
    have ih := t_test3 x
    have ihs := t_test3 (.DD1 xs)
    unfold test3_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_TT_TYPE, ml_translator_test.Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_2] at h
    obtain ⟨y0, rfl, y1, y2, rfl, h1, h2⟩ := h
    rw [test3]
    refine matV rfl rfl (matV rfl rfl (appendE (apE (varE (w := test3_v) rfl ihs) (con1 rfl (varE rfl h2) fun z k => ?_))
      (apE (varE (w := test3_v) rfl ih) (varE rfl h1))))
    simp only [ML_TRANSLATOR_TEST_TT_TYPE]
    exact ⟨z, rfl, k⟩
  | .EE1 (x,y) => by
    have ih := t_test3 x
    have ihs := t_test3 y
    unfold test3_v
    refine recE rfl rfl fun u h => ?_
    simp only [ML_TRANSLATOR_TEST_TT_TYPE, ml_translator_test.Aux.ML_TRANSLATOR_TEST_TT_TYPE_aux_3] at h
    obtain ⟨y0, rfl, y1, y2, rfl, h1, h2⟩ := h
    rw [test3]
    exact matV rfl rfl (matV rfl rfl (appendE (apE (varE rfl (t_reverse UNIT_TYPE _))
      (apE (varE (w := test3_v) rfl ih) (varE rfl h1))) (apE (varE (w := test3_v) rfl ihs) (varE rfl h2))))
termination_by x => sizeOf x
decreasing_by all_goals (simp_wf; try omega)

end Aux.MCUPartA
