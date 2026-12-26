import CakeML.Aux.M11PartB.Basic
import CakeML.Compiler.Backend.BvlToBvi

open Classical
noncomputable section
namespace Aux.M11PartB
open HOL misc bvl_to_bvi backend_common

theorem bvl_list_size_eq (xs : List bvl.exp) :
    HOL.list_size bvl.exp_size xs = bvl.Aux.exps_size xs := by
  induction xs <;> simp_all [HOL.list_size,bvl.Aux.exps_size]

def GoodAux (n : Nat) (aux : app_list (Nat × Nat × bvi.exp)) (m : Nat) : Prop :=
  n ≤ m ∧ ((append aux).map Prod.fst).Pairwise (· < ·) ∧
    ∀ k ∈ (append aux).map Prod.fst,
      ∃ i, n ≤ i ∧ i < m ∧ k = bvl_num_stubs + bvl_to_bvi_namespaces * i + 1

theorem append_aux_eq {α : Type} (a : app_list α) (xs : List α) :
    append_aux a xs = append a ++ xs := by
  induction a generalizing xs with
  | Nil => rfl
  | List ys => simp [append,append_aux]
  | Append a b ia ib =>
    change append_aux a (append_aux b xs) = append_aux a (append_aux b []) ++ xs
    rw [ia,ib,ia,ib]
    simp [List.append_assoc]

theorem append_smart {α : Type} (a b : app_list α) :
    append (SmartAppend a b) = append a ++ append b := by
  cases a <;> cases b
  all_goals first
    | exact append_aux_eq _ _
    | simp [SmartAppend,append,append_aux]
  all_goals simp only [append_aux_eq, List.append_nil, List.append_assoc]

theorem good_nil (n : Nat) : GoodAux n .Nil n := by
  simp [GoodAux,append,append_aux]

theorem good_append {n m k : Nat} {a b : app_list (Nat × Nat × bvi.exp)}
    (ha : GoodAux n a m) (hb : GoodAux m b k) : GoodAux n (SmartAppend a b) k := by
  rcases ha with ⟨hnm,hpa,ha⟩
  rcases hb with ⟨hmk,hpb,hb⟩
  simp only [GoodAux,append_smart,List.map_append]
  refine ⟨Nat.le_trans hnm hmk,?_,?_⟩
  · rw [List.pairwise_append]
    refine ⟨hpa,hpb,?_⟩
    intro x hx y hy
    obtain ⟨i,hni,him,rfl⟩ := ha x hx
    obtain ⟨j,hmj,hjk,rfl⟩ := hb y hy
    simp only [bvl_to_bvi_namespaces]
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i,hni,him,he⟩ := ha x hx
      exact ⟨i,hni,Nat.lt_of_lt_of_le him hmk,he⟩
    · obtain ⟨i,hmi,hik,he⟩ := hb x hx
      exact ⟨i,Nat.le_trans hnm hmi,hik,he⟩

theorem good_one (n arity : Nat) (e : bvi.exp) :
    GoodAux n (compile_aux (n,arity,e)) (n+1) := by
  simp [GoodAux,compile_aux,append,append_aux]
  exact ⟨n,by omega,by omega,rfl⟩

theorem compiler_good (fuel : Nat) :
    (∀ n e, GoodAux n (compileE fuel n e).2.1 (compileE fuel n e).2.2) ∧
    (∀ n es, GoodAux n (compileL fuel n es).2.1 (compileL fuel n es).2.2) := by
  induction fuel with
  | zero =>
    constructor
    · intro n e
      exact good_nil n
    · intro n es
      cases es <;> exact good_nil n
  | succ fuel ih =>
    rcases ih with ⟨ihe,ihl⟩
    constructor
    · intro n e
      cases e with
      | Var v => exact good_nil n
      | Force l v => exact good_nil n
      | Raise e => exact ihe n e
      | Tick e => exact ihe n e
      | Op op xs => exact ihl n xs
      | Call ticks dest xs => exact ihl n xs
      | If a b c =>
        exact good_append (good_append (ihe n a) (ihe _ b)) (ihe _ c)
      | Let xs e =>
        simp only [compileE]
        split
        · exact good_append (good_append (ihl n (destLet e).1) (ihe _ (destLet e).2))
            (good_one _ _ _)
        · exact good_append (ihl n xs) (ihe _ e)
      | Handle a b =>
        exact good_append (good_append (good_append (ihl n (destLet a).1)
          (ihe _ (destLet a).2)) (ihe _ b)) (good_one _ _ _)
    · intro n es
      cases es with
      | nil => exact good_nil n
      | cons e es => exact good_append (ihe n e) (ihl _ es)

theorem sorted_of_pairwise (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    HOL.SORTED (· < ·) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      exact ⟨(List.pairwise_cons.1 h).1 y (by simp),ih h.tail⟩

end Aux.M11PartB
