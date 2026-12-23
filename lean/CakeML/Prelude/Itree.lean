import CakeML.Prelude.Core

noncomputable section
open Classical
namespace itree
variable {A E R S X B : Type}

/- HOL4: itree$itree_el -/
inductive itree_el (E R : Type) where
  | Event : E → itree_el E R
  | Return : R → itree_el E R
  | Stuck : itree_el E R

/- HOL4: itree$Stuck -/
instance : Nonempty (itree_el E R) := ⟨.Stuck⟩

/- HOL4: itree$itree, itree_rep_ok. Every bad path leads to Return ARB. -/
structure itree (A E R : Type) [Nonempty R] where
  obs : List A → itree_el E R
  valid : ∀ p a q, (∀ e, obs p ≠ .Event e) → obs (p ++ a :: q) = .Return HOL.ARB

variable [Nonempty R]

/- HOL4: itree$Ret -/
def Ret (r : R) : itree A E R :=
  ⟨fun p => match p with | [] => .Return r | _ => .Return HOL.ARB,
   by intro p a q h; cases p <;> rfl⟩

/- HOL4: itree$Div -/
def Div : itree A E R := ⟨fun p => match p with | [] => .Stuck | _ => .Return HOL.ARB,
   by intro p a q h; cases p <;> rfl⟩

/- HOL4: itree$Div inhabits every interaction tree type. -/
instance : Nonempty (itree A E R) := ⟨Div⟩

/- HOL4: itree$Vis -/
def Vis (e : E) (g : A → itree A E R) : itree A E R :=
  ⟨fun p => match p with | [] => .Event e | a :: q => (g a).obs q, by
    intro p a q h
    cases p with
    | nil => exact False.elim (h e rfl)
    | cons b p => exact (g b).valid p a q h⟩

/- HOL4: itree$itree_CASE -/
def itree_CASE (t : itree A E R) (ret : R → B) (div : B)
    (vis : E → (A → itree A E R) → B) : B :=
  match t.obs [] with
  | .Return r => ret r
  | .Stuck => div
  | .Event e => vis e fun a => ⟨fun p => t.obs (a :: p), fun p => t.valid (a :: p)⟩

/- HOL4: itree$itree_next -/
inductive itree_next (A E R S : Type) where
  | Ret' : R → itree_next A E R S
  | Div' : itree_next A E R S
  | Vis' : E → (A → S) → itree_next A E R S
export itree_next (Ret' Div' Vis')

/- HOL4: itree$Div' -/
instance : Nonempty (itree_next A E R S) := ⟨Div'⟩

/- HOL4-unspecified helper used to implement itree_unfold. -/
private def aux_unfold_path (f : S → itree_next A E R S) (s : S) : List A → itree_el E R
  | [] => match f s with
    | .Ret' r => .Return r
    | .Div' => .Stuck
    | .Vis' e _ => .Event e
  | a :: p => match f s with
    | .Vis' _ g => aux_unfold_path f (g a) p
    | _ => .Return HOL.ARB

/- HOL4: itree$itree_unfold_path -/
opaque itree_unfold_path (f : S → itree_next A E R S) (s : S) : List A → itree_el E R :=
  aux_unfold_path f s

/- HOL4: itree$itree_unfold -/
def itree_unfold (f : S → itree_next A E R S) (s : S) : itree A E R :=
  ⟨aux_unfold_path f s, by
    intro p a q
    induction p generalizing s with
    | nil => cases h : f s <;> simp [aux_unfold_path, h]
    | cons b p ih => cases h : f s <;> simp [aux_unfold_path, h]; apply ih⟩

/- HOL4-unspecified helper used to implement itree_unfold_err. -/
private def aux_unfold_err_path (f : S → itree_next A E R S)
    (err : (E → A → Prop) × (E → X → R) × (E → R)) (s : S) :
    List (Sum X A) → itree_el E R
  | [] => match f s with
    | .Ret' r => .Return r
    | .Div' => .Stuck
    | .Vis' e _ => .Event e
  | a :: p => match f s with
    | .Ret' _ | .Div' => .Return HOL.ARB
    | .Vis' e g => match a with
      | .inl x => if p = [] then .Return (err.2.1 e x) else .Return HOL.ARB
      | .inr y =>
        if err.1 e y then aux_unfold_err_path f err (g y) p
        else if p = [] then .Return (err.2.2 e) else .Return HOL.ARB

/- HOL4: itree$itree_unfold_err_path -/
opaque itree_unfold_err_path (f : S → itree_next A E R S)
    (err : (E → A → Prop) × (E → X → R) × (E → R)) (s : S) :
    List (Sum X A) → itree_el E R := aux_unfold_err_path f err s

/- HOL4: itree$itree_unfold_err -/
def itree_unfold_err (f : S → itree_next A E R S)
    (err : (E → A → Prop) × (E → X → R) × (E → R)) (s : S) : itree (Sum X A) E R :=
  ⟨aux_unfold_err_path f err s, by
    intro p a q
    induction p generalizing s with
    | nil => cases h : f s <;> simp [aux_unfold_err_path, h]
    | cons b p ih =>
      cases h : f s with
      | Ret' | Div' => simp [aux_unfold_err_path, h]
      | Vis' e g =>
        cases b with
        | inl => simp [aux_unfold_err_path, h]
        | inr y =>
          by_cases hy : err.1 e y
          · simpa only [List.cons_append, aux_unfold_err_path, h, if_pos hy] using ih (g y)
          · simp [aux_unfold_err_path, h, hy]⟩

/- HOL4: itree$itree_rep -/
opaque itree_rep (t : itree A E R) : List A → itree_el E R := t.obs
end itree
