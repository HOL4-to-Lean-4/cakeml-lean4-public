import CakeML.Candle.Prover.Compute.ComputeEval

noncomputable section
namespace Aux.M15PartC
open HOL ml_monadBase holKernel

theorem map_preservation {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → holKernel.M β) (R : α → β → Prop)
    (hf : ∀ a s res s', f a s = (res,s') →
      s = s' ∧ (∀ tm, res ≠ M_failure (Clash tm)) ∧
      ∀ b, res = M_success b → R a b) :
    ∀ xs s res s', compute_eval.map f xs s = (res,s') →
      s = s' ∧ (∀ tm, res ≠ M_failure (Clash tm)) ∧
      ∀ ys, res = M_success ys → LIST_REL R xs ys := by
  intro xs
  induction xs with
  | nil =>
    intro s res s' he
    cases he
    exact ⟨rfl,(fun _ h => nomatch h),fun ys h => by cases h; trivial⟩
  | cons a xs ih =>
    intro s res s' he
    rcases ht : f a s with ⟨r,t⟩
    obtain ⟨hst,hn,hr⟩ := hf a s r t ht
    subst t
    simp only [compute_eval.map, st_ex_bind, ht] at he
    cases r with
    | M_failure e =>
      cases he
      exact ⟨rfl,(fun tm he => by cases he; exact hn tm rfl),fun _ h => nomatch h⟩
    | M_success b =>
      rcases ht : compute_eval.map f xs s with ⟨r,t⟩
      obtain ⟨hst,hn,hrs⟩ := ih s r t ht
      subst t
      simp only [st_ex_bind, ht] at he
      cases r with
      | M_failure e =>
        cases he
        exact ⟨rfl,hn,fun _ h => nomatch h⟩
      | M_success bs =>
        cases he
        refine ⟨rfl,(fun _ h => nomatch h),?_⟩
        intro ys hy
        cases hy
        exact ⟨hr b rfl,hrs bs rfl⟩

theorem list_rel_mem_left {α β : Type} (R : α → β → Prop) (xs : List α) (ys : List β)
    (h : LIST_REL R xs ys) : ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction xs generalizing ys with
  | nil => intro x hx; contradiction
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,List.mem_cons_self,h.1⟩
      · obtain ⟨y,hy,hr⟩ := ih ys h.2 x hx
        exact ⟨y,List.mem_cons_of_mem _ hy,hr⟩

end Aux.M15PartC
