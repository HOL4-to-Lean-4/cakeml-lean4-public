/-
  Auxiliary (part D): certificates of the functions of `VectorProg` (and of the list functions that they use).
-/
import CakeML.Aux.MCUPartD.Tactic
import CakeML.Basis.VectorProg

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog std_prelude
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop}

/-! list functions -/

section
open ListProg

theorem snoc_append (x : α) : ∀ l m : List α, SNOC x l ++ m = l ++ x :: m
  | [], _ => rfl
  | y :: l, m => congrArg (y :: ·) (snoc_append x l m)

theorem genlist_aux_cert{f : Nat → α} : ∀ (n : Nat) (l : List α),
    Ap (Arrow NUM A f) (Ap (NUM n) (Ap (LIST_TYPE A l) (LIST_TYPE A (GENLIST f n ++ l)))) genlist_aux_v := by
  intro n
  unfold genlist_aux_v
  induction n with
  | zero =>
    intro l
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    intro l
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    mcf [ih (f n :: l)]
    all_goals exact (snoc_append _ _ _).symm

theorem c_ListProg_genlist_aux_v {f : Nat → α} {n : Nat} {l : List α} :
    Ap (Arrow NUM A f) (Ap (NUM n) (Ap (LIST_TYPE A l) (LIST_TYPE A (GENLIST f n ++ l)))) genlist_aux_v :=
  genlist_aux_cert n l

theorem c_ListProg_genlist_v : Arrow (Arrow NUM A) (Arrow NUM (LIST_TYPE A)) GENLIST genlist_v := by
  refine clA fun f _ h1 => funA fun n _ h2 => ?_
  mcf []
  exact List.append_nil _

theorem c_ListProg_flat_v {l : List (List α)} : Ap (LIST_TYPE (LIST_TYPE A) l) (LIST_TYPE A (FLAT l)) flat_v := by
  unfold flat_v
  induction l with
  | nil =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain rfl : u1 = _ := h1
    mcf []
    all_goals rfl
  | cons x l ih =>
    refine recE rfl rfl fun u1 h1 => ?_
    obtain ⟨w, z, rfl, g1, g2⟩ := h1
    mcf [ih]
    all_goals rfl

theorem c_ListProg_map_1_v {f : β → α} {l : List β} :
    Ap (Arrow B A f) (Ap (LIST_TYPE B l) (LIST_TYPE A (l.map f))) map_1_v := by
  unfold map_1_v
  induction l with
  | nil =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain rfl : u2 = _ := h2
    mcf []
    all_goals rfl
  | cons x l ih =>
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    obtain ⟨w, z, rfl, g1, g2⟩ := h2
    mcf [ih]
    all_goals rfl

theorem mapi_cert {f : Nat → β → α} : ∀ (l : List β) (n : Nat),
    Ap (Arrow NUM (Arrow B A) f) (Ap (NUM n) (Ap (LIST_TYPE B l) (LIST_TYPE A (MAPi (fun k => f (n + k)) l)))) mapi_v := by
  intro l
  unfold mapi_v
  induction l with
  | nil =>
    intro n
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain rfl : u3 = _ := h3
    mcf []
    all_goals rfl
  | cons x l ih =>
    intro n
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain ⟨w, z, rfl, g1, g2⟩ := h3
    mcf [ih (n + 1)]
    all_goals simp [MAPi, Nat.add_assoc, Nat.add_comm 1]

theorem c_ListProg_mapi_1_v : Arrow (Arrow NUM (Arrow B A)) (Arrow (LIST_TYPE B) (LIST_TYPE A)) MAPi mapi_1_v := by
  refine clA fun f _ h1 => funA fun l _ h2 => ?_
  mcf [mapi_cert l 0]
  all_goals simp

theorem lupdate_cert {x : α} : ∀ (l : List α) (n : Nat),
    Ap (A x) (Ap (NUM n) (Ap (LIST_TYPE A l) (LIST_TYPE A (LUPDATE x n l)))) lupdate_v := by
  intro l
  unfold lupdate_v
  induction l with
  | nil =>
    intro n
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain rfl : u3 = _ := h3
    mcf []
    all_goals (cases n <;> rfl)
  | cons y l ih =>
    intro n
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => funE fun u3 h3 => ?_
    obtain ⟨w, z, rfl, g1, g2⟩ := h3
    cases n with
    | zero => mcf []; all_goals rfl
    | succ n => mcf [ih n]; all_goals rfl

theorem c_ListProg_lupdate_v {x : α} {l : List α} {n : Nat} :
    Ap (A x) (Ap (NUM n) (Ap (LIST_TYPE A l) (LIST_TYPE A (LUPDATE x n l)))) lupdate_v := lupdate_cert l n
end

/-! operators -/
section
open regexp_compiler
variable {env : sem_env v} {a b c : exp}

theorem op_Vlength {x : vector α} (h : Eval env a (VECTOR_TYPE A x)) :
    Eval env (ast.App ast.Vlength [a]) (NUM (length x)) := Eval_length (β := Unit) (γ := Unit) _ _ () A () _ h
theorem op_Vsub [Nonempty α] {x : vector α} {n : Nat} (h : Eval env a (VECTOR_TYPE A x)) (g : Eval env b (NUM n))
    (hn : n < length x) : Eval env (ast.App ast.Vsub [a, b]) (A (sub x n)) := Eval_sub _ _ _ A n x h g hn
theorem op_VfromList {x : List α} (h : Eval env a (LIST_TYPE A x)) :
    Eval env (ast.App ast.VfromList [a]) (VECTOR_TYPE A (Vector x)) := Eval_vector _ _ A _ h
theorem op_CopyVecVec {x : vector α} {n m : Nat} (h : Eval env a (VECTOR_TYPE A x)) (g : Eval env b (NUM n))
    (f : Eval env c (NUM m)) (hn : n + m ≤ length x) :
    Eval env (ast.App ast.CopyVecVec [a, b, c]) (VECTOR_TYPE A (mlvector.subvector x n m)) :=
  Eval_subvector _ _ _ _ A _ _ _ h g f hn
end

/-! vectors -/
section
open VectorProg regexp_compiler mlvector

theorem c_VectorProg_vector_subvector_v {x : vector α} {n m : Nat} (h : n + m ≤ length x) :
    Ap (VECTOR_TYPE A x) (Ap (NUM n) (Ap (NUM m) (VECTOR_TYPE A (subvector x n m)))) vector_subvector_v := by
  refine clE fun _ h1 => funE fun _ h2 => funE fun _ h3 => ?_
  mcx []

theorem c_VectorProg_vector_sub_v [Nonempty α] {x : vector α} {n : Nat} (h : n < length x) :
    Ap (VECTOR_TYPE A x) (Ap (NUM n) (A (sub x n))) vector_sub_v := by
  refine clE fun _ h1 => funE fun _ h2 => ?_
  mcx []

theorem c_VectorProg_vector_length_v : Arrow (VECTOR_TYPE A) NUM length vector_length_v := by
  refine clA fun _ _ h1 => ?_
  mcx []

theorem c_VectorProg_vector_fromlist_v : Arrow (LIST_TYPE A) (VECTOR_TYPE A) Vector vector_fromlist_v := by
  refine clA fun _ _ h1 => ?_
  mcx []

theorem c_VectorProg_tabulate_1_v : Arrow NUM (Arrow (Arrow NUM A) (VECTOR_TYPE A)) tabulate tabulate_1_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcx []

theorem tolist_end {x : vector α} {n : Nat} (hn : length x ≤ n) :
    Ap (VECTOR_TYPE A x) (Ap (NUM n) (LIST_TYPE A (toList_aux x n))) tolist_aux_v := by
  unfold tolist_aux_v
  refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
  refine ifE (p := length x ≤ n) (by mcx []) (fun _ => ?_) (fun e => absurd hn e)
  rw [show toList_aux x n = [] by cases x with | Vector l => exact List.drop_eq_nil_of_le hn]
  mcx []

theorem aux_list_cert [Nonempty α] {x : vector α} : ∀ (k n : Nat), length x ≤ n + k →
    Ap (VECTOR_TYPE A x) (Ap (NUM n) (LIST_TYPE A (toList_aux x n))) tolist_aux_v := by
  intro k
  induction k with
  | zero => exact fun n hn => tolist_end hn
  | succ k ih =>
    unfold tolist_aux_v at ih ⊢
    intro n hn
    refine recE rfl rfl fun u1 h1 => funE fun u2 h2 => ?_
    mcf [ih (n + 1) (by omega)]
    · cases x with | Vector l => exact (List.drop_eq_nil_of_le (by assumption)).symm
    · cases x with | Vector l => exact (Aux.M3PartD.drop_step (Vector l) n (by omega)).symm

theorem c_VectorProg_tolist_aux_v {x : vector α} {n : Nat} :
    Ap (VECTOR_TYPE A x) (Ap (NUM n) (LIST_TYPE A (toList_aux x n))) tolist_aux_v := by
  by_cases h : Nonempty α
  · exact aux_list_cert (length x) n (by omega)
  · refine tolist_end ?_
    cases x with
    | Vector l =>
      cases l with
      | nil => exact Nat.zero_le _
      | cons y _ => exact (h ⟨y⟩).elim

theorem c_VectorProg_tolist_v : Arrow (VECTOR_TYPE A) (LIST_TYPE A) toList tolist_v := by
  refine clA fun _ _ h1 => ?_
  mcf []
  all_goals rfl

theorem c_VectorProg_update_1_v [Nonempty α] :
    Arrow (VECTOR_TYPE A) (Arrow NUM (Arrow A (VECTOR_TYPE A))) update update_1_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => funA fun _ _ h3 => ?_
  mcf []
  all_goals rfl

theorem flat_eq : ∀ l : List (vector α), FLAT (l.map toList) = l.flatMap toList
  | [] => rfl
  | x :: l => by rw [List.map_cons, FLAT, flat_eq l, List.flatMap_cons]

theorem c_VectorProg_concat_1_v [Nonempty α] :
    Arrow (LIST_TYPE (VECTOR_TYPE A)) (VECTOR_TYPE A) mlvector.concat concat_1_v := by
  refine clA fun l _ h1 => ?_
  mcf []
  all_goals simp [mlvector.concat, flat_eq]

theorem c_VectorProg_map_1_v [Nonempty β] :
    Arrow (VECTOR_TYPE B) (Arrow (Arrow B A) (VECTOR_TYPE A)) mlvector.map map_1_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

theorem c_VectorProg_mapi_1_v [Nonempty β] :
    Arrow (VECTOR_TYPE B) (Arrow (Arrow NUM (Arrow B A)) (VECTOR_TYPE A)) mlvector.mapi mapi_1_v := by
  refine clA fun _ _ h1 => funA fun _ _ h2 => ?_
  mcf []
  all_goals rfl

variable [Nonempty β]

theorem foldli_aux_cert {f : Nat → β → α → α} {x : vector β} : ∀ (n i : Nat) (e : α), n = 0 ∨ i + n ≤ length x →
    Ap (Arrow NUM (Arrow B (Arrow A A)) f) (Ap (A e) (Ap (VECTOR_TYPE B x) (Ap (NUM i) (Ap (NUM n)
      (A (foldli_aux f e x i n)))))) foldli_aux_v := by
  intro n
  unfold foldli_aux_v
  induction n with
  | zero =>
    intro i e _
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    intro i e h
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 => ?_
    mcf [ih (i + 1) (f i (sub x i) e) (by omega)]
    all_goals rfl

theorem c_VectorProg_foldli_aux_v {f : Nat → β → α → α} {x : vector β} {n i : Nat} {e : α}
    (h : foldli_aux_side f e x i n) :
    Ap (Arrow NUM (Arrow B (Arrow A A)) f) (Ap (A e) (Ap (VECTOR_TYPE B x) (Ap (NUM i) (Ap (NUM n)
      (A (foldli_aux f e x i n)))))) foldli_aux_v := foldli_aux_cert n i e h

theorem c_VectorProg_foldli_1_v :
    Arrow (Arrow NUM (Arrow B (Arrow A A))) (Arrow A (Arrow (VECTOR_TYPE B) A)) foldli foldli_1_v := by
  refine clA fun f _ h1 => funA fun e _ h2 => funA fun x _ h3 => ?_
  mcf [foldli_aux_cert (B := B) (A := A) (f := f) (x := x) (length x) 0 e (by omega)]
  all_goals rfl

theorem foldl_aux_cert {f : α → β → α} {x : vector β} : ∀ (n i : Nat) (e : α), n = 0 ∨ i + n ≤ length x →
    Ap (Arrow A (Arrow B A) f) (Ap (A e) (Ap (VECTOR_TYPE B x) (Ap (NUM i) (Ap (NUM n)
      (A (foldl_aux f e x i n)))))) foldl_aux_v := by
  intro n
  unfold foldl_aux_v
  induction n with
  | zero =>
    intro i e _
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    intro i e h
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 => ?_
    mcf [ih (i + 1) (f e (sub x i)) (by omega)]
    all_goals rfl

theorem c_VectorProg_foldl_aux_v {f : α → β → α} {x : vector β} {n i : Nat} {e : α}
    (h : foldl_aux_side f e x i n) :
    Ap (Arrow A (Arrow B A) f) (Ap (A e) (Ap (VECTOR_TYPE B x) (Ap (NUM i) (Ap (NUM n)
      (A (foldl_aux f e x i n)))))) foldl_aux_v := foldl_aux_cert n i e h

theorem c_VectorProg_foldl_1_v :
    Arrow (Arrow A (Arrow B A)) (Arrow A (Arrow (VECTOR_TYPE B) A)) foldl foldl_1_v := by
  refine clA fun f _ h1 => funA fun e _ h2 => funA fun x _ h3 => ?_
  mcf [foldl_aux_cert (B := B) (A := A) (f := f) (x := x) (length x) 0 e (by omega)]
  all_goals rfl

theorem foldri_aux_cert {f : Nat → β → α → α} {x : vector β} : ∀ (n : Nat) (e : α), n ≤ length x →
    Ap (Arrow NUM (Arrow B (Arrow A A)) f) (Ap (A e) (Ap (VECTOR_TYPE B x) (Ap (NUM n)
      (A (foldri_aux f e x n))))) foldri_aux_v := by
  intro n
  unfold foldri_aux_v
  induction n with
  | zero =>
    intro e _
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    intro e h
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf [ih (f n (sub x n) e) (by omega)]
    all_goals rfl

theorem c_VectorProg_foldri_aux_v {f : Nat → β → α → α} {x : vector β} {n : Nat} {e : α}
    (h : foldri_aux_side f e x n) :
    Ap (Arrow NUM (Arrow B (Arrow A A)) f) (Ap (A e) (Ap (VECTOR_TYPE B x) (Ap (NUM n)
      (A (foldri_aux f e x n))))) foldri_aux_v := foldri_aux_cert n e h

theorem c_VectorProg_foldri_1_v :
    Arrow (Arrow NUM (Arrow B (Arrow A A))) (Arrow A (Arrow (VECTOR_TYPE B) A)) foldri foldri_1_v := by
  refine clA fun f _ h1 => funA fun e _ h2 => funA fun x _ h3 => ?_
  mcf [foldri_aux_cert (B := B) (A := A) (f := f) (x := x) (length x) e (by omega)]
  all_goals rfl

theorem foldr_aux_cert {f : β → α → α} {x : vector β} : ∀ (n : Nat) (e : α), n ≤ length x →
    Ap (Arrow B (Arrow A A) f) (Ap (A e) (Ap (VECTOR_TYPE B x) (Ap (NUM n)
      (A (foldr_aux f e x n))))) foldr_aux_v := by
  intro n
  unfold foldr_aux_v
  induction n with
  | zero =>
    intro e _
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    intro e h
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf [ih (f (sub x n) e) (by omega)]
    all_goals rfl

theorem c_VectorProg_foldr_aux_v {f : β → α → α} {x : vector β} {n : Nat} {e : α}
    (h : foldr_aux_side f e x n) :
    Ap (Arrow B (Arrow A A) f) (Ap (A e) (Ap (VECTOR_TYPE B x) (Ap (NUM n)
      (A (foldr_aux f e x n))))) foldr_aux_v := foldr_aux_cert n e h

theorem c_VectorProg_foldr_1_v :
    Arrow (Arrow B (Arrow A A)) (Arrow A (Arrow (VECTOR_TYPE B) A)) foldr foldr_1_v := by
  refine clA fun f _ h1 => funA fun e _ h2 => funA fun x _ h3 => ?_
  mcf [foldr_aux_cert (B := B) (A := A) (f := f) (x := x) (length x) e (by omega)]
  all_goals rfl

end

section
open VectorProg regexp_compiler mlvector
variable [Nonempty α]

theorem c_VectorProg_findi_aux_v {p : Nat → α → Prop} {x : vector α} {i n : Nat} (h : findi_aux_side p x i n) :
    Ap (Arrow NUM (Arrow A BOOL) p) (Ap (VECTOR_TYPE A x) (Ap (NUM i) (Ap (NUM n)
      (OPTION_TYPE (PAIR_TYPE NUM A) (findi_aux p x i n))))) findi_aux_v := by
  unfold findi_aux_v
  induction n generalizing i with
  | zero =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    obtain ⟨hi, hr⟩ := h
    refine ifE (by mcx []) (fun e => absurd e (Nat.succ_ne_zero n)) fun _ => ?_
    refine ifE (by mcx []) (fun e => ?_) fun e => ?_
    · rw [findi_aux, if_pos e]
      mcx []
    · rw [findi_aux, if_neg e]
      mcx [ih (hr e)]

theorem c_VectorProg_findi_v :
    Arrow (Arrow NUM (Arrow A BOOL)) (Arrow (VECTOR_TYPE A) (OPTION_TYPE (PAIR_TYPE NUM A))) findi findi_v := by
  refine clA fun p _ h1 => funA fun x _ h2 => ?_
  mcf [c_VectorProg_findi_aux_v (findi_aux_side_thm p x 0 (length x) (by omega))]
  all_goals rfl

theorem c_VectorProg_find_aux_v {p : α → Prop} {x : vector α} {i n : Nat} (h : find_aux_side p x i n) :
    Ap (Arrow A BOOL p) (Ap (VECTOR_TYPE A x) (Ap (NUM i) (Ap (NUM n)
      (OPTION_TYPE A (find_aux p x i n))))) find_aux_v := by
  unfold find_aux_v
  induction n generalizing i with
  | zero =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    obtain ⟨hi, hr⟩ := h
    refine ifE (by mcx []) (fun e => absurd e (Nat.succ_ne_zero n)) fun _ => ?_
    refine ifE (by mcx []) (fun e => ?_) fun e => ?_
    · rw [find_aux, if_pos e]
      mcx []
    · rw [find_aux, if_neg e]
      mcx [ih (hr e)]

theorem c_VectorProg_find_1_v :
    Arrow (Arrow A BOOL) (Arrow (VECTOR_TYPE A) (OPTION_TYPE A)) find find_1_v := by
  refine clA fun p _ h1 => funA fun x _ h2 => ?_
  mcf [c_VectorProg_find_aux_v (find_aux_side_thm p x 0 (length x) (by omega))]
  all_goals rfl

theorem c_VectorProg_exists_aux_v {p : α → Prop} {x : vector α} {i n : Nat} (h : exists_aux_side p x i n) :
    Ap (Arrow A BOOL p) (Ap (VECTOR_TYPE A x) (Ap (NUM i) (Ap (NUM n)
      (BOOL (exists_aux p x i n))))) exists_aux_v := by
  unfold exists_aux_v
  induction n generalizing i with
  | zero =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    obtain ⟨hi, hr⟩ := h
    refine ifE (by mcx []) (fun e => absurd e (Nat.succ_ne_zero n)) fun _ => ?_
    refine ifE (by mcx []) (fun e => ?_) fun e => ?_
    · rw [show exists_aux p x i (n + 1) = True from eq_true (.inl e)]
      mcx []
    · rw [show exists_aux p x i (n + 1) = exists_aux p x (i + 1) n from
        propext ⟨fun h => h.resolve_left e, .inr⟩]
      mcx [ih (hr e)]

theorem c_VectorProg_exists_1_v : Arrow (Arrow A BOOL) (Arrow (VECTOR_TYPE A) BOOL) mlvector.exists exists_1_v := by
  refine clA fun p _ h1 => funA fun x _ h2 => ?_
  mcf [c_VectorProg_exists_aux_v (exists_aux_side_thm p x 0 (length x) (by omega))]
  all_goals rfl

theorem c_VectorProg_all_aux_v {p : α → Prop} {x : vector α} {i n : Nat} (h : all_aux_side p x i n) :
    Ap (Arrow A BOOL p) (Ap (VECTOR_TYPE A x) (Ap (NUM i) (Ap (NUM n)
      (BOOL (all_aux p x i n))))) all_aux_v := by
  unfold all_aux_v
  induction n generalizing i with
  | zero =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => ?_
    obtain ⟨hi, hr⟩ := h
    refine ifE (by mcx []) (fun e => absurd e (Nat.succ_ne_zero n)) fun _ => ?_
    refine ifE (by mcx []) (fun e => ?_) fun e => ?_
    · rw [show all_aux p x i (n + 1) = all_aux p x (i + 1) n from propext ⟨And.right, fun h => ⟨e, h⟩⟩]
      mcx [ih (hr e)]
    · rw [show all_aux p x i (n + 1) = False from eq_false fun h => e h.1]
      mcx []

theorem c_VectorProg_all_1_v : Arrow (Arrow A BOOL) (Arrow (VECTOR_TYPE A) BOOL) all all_1_v := by
  refine clA fun p _ h1 => funA fun x _ h2 => ?_
  mcf [c_VectorProg_all_aux_v (all_aux_side_thm p x 0 (length x) (by omega))]
  all_goals rfl

variable [Nonempty β]

theorem c_VectorProg_collate_aux_v {f : α → β → ordering} {x : vector α} {y : vector β} {i n : Nat} {o : ordering}
    (h : collate_aux_side f x y i o n) :
    Ap (Arrow A (Arrow B ORDERING_TYPE) f) (Ap (VECTOR_TYPE A x) (Ap (VECTOR_TYPE B y) (Ap (NUM i)
      (Ap (ORDERING_TYPE o) (Ap (NUM n) (ORDERING_TYPE (collate_aux f x y i o n))))))) collate_aux_v := by
  unfold collate_aux_v
  induction n generalizing i with
  | zero =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 =>
      funE fun _ h6 => ?_
    mcf []
    all_goals rfl
  | succ n ih =>
    refine recE rfl rfl fun _ h1 => funE fun _ h2 => funE fun _ h3 => funE fun _ h4 => funE fun _ h5 =>
      funE fun _ h6 => ?_
    obtain ⟨hj, hi, hr⟩ := h
    refine ifE (by mcx []) (fun e => absurd e (Nat.succ_ne_zero n)) fun _ => ?_
    refine ifE (p := f (sub x i) (sub y i) = .EQUAL) (by mcx []) (fun e => ?_) fun e => ?_
    · rw [show mlvector.collate_aux f x y i o (n + 1) = mlvector.collate_aux f x y (i + 1) o n by
        rw [mlvector.collate_aux, e]]
      mcx [ih (hr e)]
    · rw [show mlvector.collate_aux f x y i o (n + 1) = f (sub x i) (sub y i) by
        rw [mlvector.collate_aux]; revert e; cases f (sub x i) (sub y i) <;> simp]
      mcx []

theorem c_VectorProg_collate_1_v :
    Arrow (Arrow A (Arrow B ORDERING_TYPE)) (Arrow (VECTOR_TYPE A) (Arrow (VECTOR_TYPE B) ORDERING_TYPE))
      collate collate_1_v := by
  refine clA fun f _ h1 => funA fun x _ h2 => funA fun y _ h3 => ?_
  have side : ∀ (k i : Nat) (o : ordering), i + k ≤ length x → i + k ≤ length y → collate_aux_side f x y i o k := by
    intro k
    induction k with
    | zero => intros; trivial
    | succ k ih => intro i o hx hy; exact ⟨by omega, by omega, fun _ => ih (i + 1) o (by omega) (by omega)⟩
  refine ifE (p := length x < length y) (by mcx []) (fun e => ?_) fun e => ?_
  · rw [mlvector.collate, if_pos e]
    mcx [c_VectorProg_collate_aux_v (side (length x) 0 .LESS (by omega) (by omega))]
  · rw [mlvector.collate, if_neg e]
    refine ifE (p := length y < length x) (by mcx []) (fun e => ?_) fun e => ?_
    · rw [if_pos e]
      mcx [c_VectorProg_collate_aux_v (side (length y) 0 .GREATER (by omega) (by omega))]
    · rw [if_neg e]
      mcx [c_VectorProg_collate_aux_v (side (length y) 0 .EQUAL (by omega) (by omega))]

end
end Aux.MCUPartD
