import CakeML.Aux.M20PartF.Basic

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

def valid (n l : Nat) (xs : List (Nat × Nat)) :=
  xs.Nodup ∧ ∀ x ∈ xs, x.1 = n ∧ 2 ≤ x.2 ∧ x.2 < l

def preserves (n l h : Nat) (xs ys : List (Nat × Nat)) :=
  2 ≤ l → valid n l xs →
  valid n h ys ∧ (∀ x ∈ ys, x ∈ xs ∨ l ≤ x.2) ∧ l ≤ h

theorem same (n l : Nat) (xs : List (Nat × Nat)) : preserves n l l xs xs :=
  fun _ hv => ⟨hv,fun _ hx => .inl hx, Nat.le_refl _⟩

theorem fresh (n l : Nat) : preserves n l (l+1) [] [(n,l)] := by
  simp [preserves, valid]

theorem combine {n l m h : Nat} {xs ys us vs : List (Nat × Nat)}
    (a : preserves n l m xs us) (b : preserves n m h ys vs) :
    preserves n l h (xs ++ ys) (us ++ vs) := by
  rintro hl ⟨hd,hv⟩
  rw [List.nodup_append] at hd
  obtain ⟨⟨du,vu⟩,fu,lm⟩ := a hl ⟨hd.1, fun x hx => hv x (List.mem_append_left _ hx)⟩
  obtain ⟨⟨dv,vv⟩,fv,mh⟩ := b (Nat.le_trans hl lm) ⟨hd.2.1, fun x hx => by
    have := hv x (List.mem_append_right _ hx)
    exact ⟨this.1,this.2.1,by omega⟩⟩
  refine ⟨⟨List.nodup_append.mpr ⟨du,dv,?_⟩,?_⟩,?_,by omega⟩
  · intro x hu y hv' he
    subst y
    have := vu x hu
    have hx : x ∈ ys := (fv x hv').resolve_right (by omega)
    have := hv x (List.mem_append_right _ hx)
    exact hd.2.2 x ((fu x hu).resolve_right (by omega)) x hx rfl
  · intro x hx
    rcases List.mem_append.mp hx with hu | hv'
    · have := vu x hu
      exact ⟨this.1,this.2.1,by omega⟩
    · exact vv x hv'
  · intro x hx
    simp only [List.mem_append] at *
    grind

theorem keepHead {n l h : Nat} (x : Nat × Nat) {xs ys : List (Nat × Nat)}
    (a : preserves n l h xs ys) : preserves n l h (x::xs) (x::ys) :=
  combine (same n l [x]) a

theorem labels_preserved (n m : Nat) (p : prog) :
    preserves n m (comp n m p).2 (extract_labels p) (extract_labels (comp n m p).1) := by
  fun_induction comp n m p
  case case1 ih₁ ih₂ | case2 ih₁ ih₂ =>
    simp_all only [extract_labels]
    exact combine ih₁ ih₂
  case case3 ih => simp_all only [extract_labels]
  case case4 => simp only [extract_labels]; exact same _ _ _
  case case5 ih =>
    simp_all only [extract_labels]
    exact keepHead _ ih
  case case6 ih₁ ih₂ =>
    simp_all only [extract_labels,List.cons_append]
    exact keepHead _ (keepHead _ (combine ih₁ ih₂))
  case case7 | case8 =>
    simp only [extract_labels]
    exact fresh _ _
  case case9 => exact same _ _ _

end Aux.M20PartF
