/-
  Auxiliary (part M15E): an equational calculus for closed sequents `(thy,[]) |- a === b`,
  and facts about `num2bit` and `list_dest_comb`.
-/
import CakeML.Candle.Prover.Compute.ComputeSyntaxProof
import CakeML.Aux.M15PartC.Lookup

noncomputable section
open Classical
namespace Aux.M15PartE
open HOL mlstring holSyntax holSyntaxLib holSyntaxExtra compute_syntax compute_eval

variable {thy : holSyntax.thy} {sg : holSyntax.sig} {a b c f g x y p q p' q' : term} {s t ty : type}

theorem ok_comb (hf : term_ok sg f) (hx : term_ok sg x)
    (tf : has_type f (Fun s t)) (tx : has_type x s) : term_ok sg (Comb f x) :=
  (term_ok.eq_3 ..).mpr ⟨hf,hx,⟨t,.comb tf tx⟩⟩

theorem eqv_ok (h : proves (thy,[]) (a === b)) :
    term_ok (sigof thy) a ∧ term_ok (sigof thy) b ∧ typeof b = typeof a :=
  (term_ok_equation _ _ _ (proves_theory_ok _ _ h).2.2).mp (proves_term_ok _ _ h).2.1.1

theorem eqv_refl (ht : theory_ok thy) (h : term_ok (sigof thy) a) : proves (thy,[]) (a === a) :=
  .REFL ht h

theorem eqv_sym (h : proves (thy,[]) (a === b)) : proves (thy,[]) (b === a) := sym_equation _ _ _ h

theorem eqv_trans (h : proves (thy,[]) (a === b)) (k : proves (thy,[]) (b === c)) :
    proves (thy,[]) (a === c) := by
  simpa [term_union_thm.1] using trans_equation thy [] [] a b b c k h (ACONV_REFL b)

theorem eqv_comb (h : proves (thy,[]) (f === g)) (k : proves (thy,[]) (x === y))
    (w : welltyped (Comb f x)) : proves (thy,[]) (Comb f x === Comb g y) := by
  simpa [term_union_thm.1] using proves.MK_COMB h k w

/-- rewriting the argument -/
theorem eqv_arg (k : proves (thy,[]) (x === y)) (w : term_ok (sigof thy) (Comb f x)) :
    proves (thy,[]) (Comb f x === Comb f y) :=
  eqv_comb (eqv_refl (proves_theory_ok _ _ k) ((term_ok.eq_3 ..).mp w).1) k (term_ok_welltyped _ _ w)

/-- rewriting both arguments of a binary function -/
theorem eqv_two (h : proves (thy,[]) (p === p')) (k : proves (thy,[]) (q === q'))
    (w : term_ok (sigof thy) (Comb (Comb f p) q)) :
    proves (thy,[]) (Comb (Comb f p) q === Comb (Comb f p') q') :=
  eqv_comb (eqv_arg h ((term_ok.eq_3 ..).mp w).1) k (term_ok_welltyped _ _ w)

theorem eqv_three (h : proves (thy,[]) (p === p')) (k : proves (thy,[]) (q === q'))
    (l : proves (thy,[]) (x === y)) (w : term_ok (sigof thy) (Comb (Comb (Comb f p) q) x)) :
    proves (thy,[]) (Comb (Comb (Comb f p) q) x === Comb (Comb (Comb f p') q') y) :=
  eqv_comb (eqv_two h k ((term_ok.eq_3 ..).mp w).1) l (term_ok_welltyped _ _ w)

theorem eqv_bop {op : binop} (h : proves (thy,[]) (p === p')) (k : proves (thy,[]) (q === q'))
    (w : term_ok (sigof thy) (bop2term op p q)) :
    proves (thy,[]) (bop2term op p q === bop2term op p' q') := by
  cases op <;> exact eqv_two h k w

theorem eqv_uop {op : uop} (h : proves (thy,[]) (p === p'))
    (w : term_ok (sigof thy) (uop2term op p)) :
    proves (thy,[]) (uop2term op p === uop2term op p') := by
  cases op <;> exact eqv_arg h w

theorem fold_head {xs : List term} : ∀ {f}, term_ok sg (FOLDL Comb f xs) → term_ok sg f := by
  induction xs with
  | nil => exact id
  | cons x xs ih => exact fun h => (ih h).1

theorem eqv_fold (xs : List term) : ∀ {ys : List term} {f g : term},
    LIST_REL (fun x y => proves (thy,[]) (x === y)) xs ys → proves (thy,[]) (f === g) →
    term_ok (sigof thy) (FOLDL Comb f xs) → proves (thy,[]) (FOLDL Comb f xs === FOLDL Comb g ys) := by
  induction xs with
  | nil =>
    intro ys f g hr h w
    cases ys with
    | nil => exact h
    | cons => exact hr.elim
  | cons x xs ih =>
    intro ys f g hr h w
    cases ys with
    | nil => exact hr.elim
    | cons y ys =>
      have w' : term_ok (sigof thy) (FOLDL Comb (Comb f x) xs) := w
      have := ih hr.2 (eqv_comb h hr.1 (term_ok_welltyped _ _ (fold_head w'))) w'
      exact this

theorem eqv_inst {l : List (term × term)}
    (hl : ∀ s s', MEM (s',s) l → ∃ x ty, s = holSyntax.Var x ty ∧ has_type s' ty ∧ term_ok (sigof thy) s')
    (h : proves (thy,[]) (a === b)) : proves (thy,[]) (VSUBST l a === VSUBST l b) := by
  have hp := proves.INST hl h
  have ht : typeof (VSUBST l a) = typeof a := WELLTYPED_LEMMA _ _ (VSUBST_HAS_TYPE a _ l
    ⟨(WELLTYPED a).mp (term_ok_welltyped _ _ (eqv_ok h).1),
      fun s s' hm => by obtain ⟨x,ty,h1,h2,_⟩ := hl s s' hm; exact ⟨x,ty,h1,h2⟩⟩)
  simpa [term_image_nil, equation, VSUBST, ht] using hp

theorem has_of (h : term_ok sg a) (e : typeof a = ty) : has_type a ty :=
  e ▸ (WELLTYPED a).mp (term_ok_welltyped _ _ h)

/-- the free variables of a numeral -/
theorem num2bit_closed (v : mlstring) (ty : type) : ∀ n, ¬ VFREE_IN (holSyntax.Var v ty) (num2bit n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [num2bit]
    split
    · simp [VFREE_IN]
    · have := ih (n/2) (by omega)
      split <;> simp [VFREE_IN, this]

theorem num2bit_zero : num2bit 0 = _0 := by rw [num2bit]; rfl

theorem list_dest_comb_append : ∀ (tm : term) (acc : List term),
    list_dest_comb acc tm = list_dest_comb [] tm ++ acc := by
  intro tm
  induction tm with
  | Comb f x ih _ =>
    intro acc
    rw [list_dest_comb, list_dest_comb, ih (x::acc), ih [x], List.append_assoc]
    rfl
  | _ => intro acc; rfl

/-- the head and the arguments give the term back -/
theorem list_dest_comb_fold : ∀ (tm : term) {h : term} {xs : List term},
    list_dest_comb [] tm = h :: xs → FOLDL Comb h xs = tm := by
  intro tm
  induction tm with
  | Comb f x ih _ =>
    intro h xs he
    rw [list_dest_comb, list_dest_comb_append] at he
    cases hf : list_dest_comb [] f with
    | nil => cases f <;> simp [list_dest_comb] at hf; rw [list_dest_comb_append] at hf; simp at hf
    | cons k ys =>
      rw [hf] at he
      cases he
      simp [ih hf]
  | _ => intro h xs he; cases he; rfl

end Aux.M15PartE
