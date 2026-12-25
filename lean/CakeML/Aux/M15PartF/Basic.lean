import CakeML.Candle.Prover.Compute.ComputeSyntax

/-! Typed equations of the Candle inference system without hypotheses, used for the compute proofs.
`TEq thy ty a b` says that `a === b` is provable and that `a` has type `ty`. -/

noncomputable section
open Classical
namespace Aux.M15PartF
open HOL mlstring holSyntax compute_syntax

/-- `a === b` is a theorem of `thy` without hypotheses, and `a` has type `ty`. -/
structure TEq (thy : holSyntax.thy) (ty : type) (a b : term) : Prop where
  prf : proves (thy,[]) (a === b)
  hty : has_type a ty

theorem has_type_unique {t : term} {a b : type} (h : has_type t a) (h' : has_type t b) : a = b :=
  (holSyntaxExtra.WELLTYPED_LEMMA _ _ h).symm.trans (holSyntaxExtra.WELLTYPED_LEMMA _ _ h')

theorem eq_ok {thy : holSyntax.thy} {a b : term} (h : proves (thy,[]) (a === b)) :
    term_ok (sigof thy) a ∧ term_ok (sigof thy) b ∧ typeof b = typeof a := by
  have hth := holSyntaxExtra.proves_theory_ok _ _ h
  exact (holSyntaxExtra.term_ok_equation _ _ _ hth.2.2).mp (holSyntaxExtra.proves_term_ok _ _ h).2.1.1

section
variable {thy : holSyntax.thy} {ty s t : type} {a b c d f g : term}

theorem TEq.thok (h : TEq thy ty a b) : theory_ok thy := holSyntaxExtra.proves_theory_ok _ _ h.prf

theorem TEq.okl (h : TEq thy ty a b) : term_ok (sigof thy) a := (eq_ok h.prf).1

theorem TEq.okr (h : TEq thy ty a b) : term_ok (sigof thy) b := (eq_ok h.prf).2.1

theorem TEq.htr (h : TEq thy ty a b) : has_type b ty := by
  have h1 := (holSyntaxExtra.WELLTYPED b).mp (holSyntaxExtra.term_ok_welltyped _ _ h.okr)
  rwa [(eq_ok h.prf).2.2, holSyntaxExtra.WELLTYPED_LEMMA _ _ h.hty] at h1

theorem TEq.refl (hth : theory_ok thy) (h : term_ok (sigof thy) a) (ha : has_type a ty) :
    TEq thy ty a a := ⟨proves.REFL hth h, ha⟩

theorem TEq.symm (h : TEq thy ty a b) : TEq thy ty b a :=
  ⟨holSyntaxExtra.sym_equation _ _ _ h.prf, h.htr⟩

theorem TEq.trans (h : TEq thy ty a b) (h' : TEq thy ty b c) : TEq thy ty a c := by
  refine ⟨?_, h.hty⟩
  simpa [term_union] using
    holSyntaxExtra.trans_equation thy [] [] a b b c h'.prf h.prf (holSyntaxExtra.ACONV_REFL _)

theorem TEq.app (h : TEq thy (Fun s t) f g) (h' : TEq thy s a b) : TEq thy t (Comb f a) (Comb g b) := by
  have ht : has_type (Comb f a) t := .comb h.hty h'.hty
  refine ⟨?_, ht⟩
  simpa [term_union] using proves.MK_COMB h.prf h'.prf ⟨_, ht⟩

theorem okEqual (hth : theory_ok thy) (h : term_ok (sigof thy) a) (ha : has_type a ty) :
    term_ok (sigof thy) (holSyntax.Equal ty) := by
  have h1 := (holSyntaxExtra.term_ok_equation _ _ _ hth.2.2).mpr ⟨h, h, rfl⟩
  have h2 := h1.1.1
  rwa [holSyntaxExtra.WELLTYPED_LEMMA _ _ ha] at h2

theorem eq_unfold (ha : has_type a ty) : (a === b) = Comb (Comb (holSyntax.Equal ty) a) b := by
  rw [equation, holSyntaxExtra.WELLTYPED_LEMMA _ _ ha]

theorem TEq.eq (h : TEq thy ty a b) (h' : TEq thy ty c d) :
    TEq thy holSyntax.Bool (a === c) (b === d) := by
  rw [eq_unfold h.hty, eq_unfold h.htr]
  exact ((TEq.refl h.thok (okEqual h.thok h.okl h.hty) .const).app h).app h'

end

/-- The variable names of the theory equations are different. -/
theorem names :
    (mlit "m" ≠ mlit "n" ∧ mlit "n" ≠ mlit "m") ∧
    (mlit "m" ≠ mlit "p1" ∧ mlit "p1" ≠ mlit "m" ∧ mlit "m" ≠ mlit "q1" ∧ mlit "q1" ≠ mlit "m") ∧
    (mlit "n" ≠ mlit "p1" ∧ mlit "p1" ≠ mlit "n" ∧ mlit "n" ≠ mlit "q1" ∧ mlit "q1" ≠ mlit "n") ∧
    (mlit "p1" ≠ mlit "q1" ∧ mlit "q1" ≠ mlit "p1" ∧ mlit "p1" ≠ mlit "p2" ∧ mlit "p2" ≠ mlit "p1") ∧
    (mlit "p1" ≠ mlit "q2" ∧ mlit "q2" ≠ mlit "p1" ∧ mlit "q1" ≠ mlit "p2" ∧ mlit "p2" ≠ mlit "q1") ∧
    (mlit "q1" ≠ mlit "q2" ∧ mlit "q2" ≠ mlit "q1" ∧ mlit "p2" ≠ mlit "q2" ∧ mlit "q2" ≠ mlit "p2") ∧
    (mlit "f" ≠ mlit "p1" ∧ mlit "p1" ≠ mlit "f") := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    (intro h; cases h)

theorem inst (thy : holSyntax.thy) (il : List (term × term)) (c : term)
    (h : ∀ p ∈ il, ∃ x ty, p.2 = Var x ty ∧ has_type p.1 ty ∧ term_ok (sigof thy) p.1)
    (p : proves (thy,[]) c) : proves (thy,[]) (VSUBST il c) := by
  have hi := proves.INST (th:=thy) (h:=[]) (c:=c) (ilist := il)
    (fun s s' hm => by
      obtain ⟨x, ty, h1, h2, h3⟩ := h _ hm
      exact ⟨x, ty, h1, h2, h3⟩) p
  simpa [term_image] using hi

theorem app_type_zero : app_type 0 = Cexp := rfl

theorem funpow_succ {α : Type} (f : α → α) : ∀ (n : Nat) (x : α), FUNPOW f (n+1) x = f (FUNPOW f n x)
  | 0, _ => rfl
  | n+1, x => funpow_succ f n (f x)

theorem app_type_succ (n : Nat) : app_type (n+1) = Fun Cexp (app_type n) := funpow_succ _ n _

theorem foldl_type : ∀ (l : List term) (f : term), has_type f (app_type l.length) →
    (∀ a ∈ l, has_type a Cexp) → has_type (l.foldl Comb f) Cexp
  | [], _, hf, _ => hf
  | a :: l, f, hf, h => by
    rw [List.length_cons, app_type_succ] at hf
    exact foldl_type l _ (.comb hf (h a (by simp))) (fun b hb => h b (by simp [hb]))

theorem foldl_ok (sg : holSyntax.sig) : ∀ (l : List term) (f : term), has_type f (app_type l.length) →
    term_ok sg f → (∀ a ∈ l, has_type a Cexp ∧ term_ok sg a) → term_ok sg (l.foldl Comb f)
  | [], _, _, h, _ => h
  | a :: l, f, hf, hk, h => by
    rw [List.length_cons, app_type_succ] at hf
    have ha := h a (by simp)
    exact foldl_ok sg l _ (.comb hf ha.1) ⟨hk, ha.2, _, .comb hf ha.1⟩ (fun b hb => h b (by simp [hb]))

theorem cexp_type (cv : compute_exp) : has_type (cexp2term cv) Cexp := by
  cases cv with
  | Pair p q =>
    rw [cexp2term]; exact .comb (.comb .const (cexp_type p)) (cexp_type q)
  | Num n =>
    rw [cexp2term]
    refine .comb .const (.comb (dty := NumTy) .const ?_)
    induction n using Nat.strongRecOn with
    | _ n ih =>
      rw [num2bit]
      split
      · exact .const
      · split
        · exact .comb .const (ih _ (by omega))
        · exact .comb .const (ih _ (by omega))
  | Var s => rw [cexp2term]; exact .var
  | App s cs =>
    rw [cexp2term]
    refine foldl_type _ _ (by rw [List.length_map]; exact .const) ?_
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact cexp_type c
  | If p q r =>
    rw [cexp2term]; exact .comb (.comb (.comb .const (cexp_type p)) (cexp_type q)) (cexp_type r)
  | Let s p q =>
    rw [cexp2term]; exact .comb (.comb .const (.abs (cexp_type q))) (cexp_type p)
  | Uop u p =>
    rw [cexp2term]; cases u <;> exact .comb .const (cexp_type p)
  | Binop b p q =>
    rw [cexp2term]; cases b <;> exact .comb (.comb .const (cexp_type p)) (cexp_type q)

theorem inst1 {thy : holSyntax.thy} {a c : term} {x : mlstring} {s : type}
    (ha : term_ok (sigof thy) a) (ta : has_type a s) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(a, Var x s)] c) := by
  refine inst thy _ c ?_ p
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact ⟨_, _, rfl, ta, ha⟩

theorem inst2 {thy : holSyntax.thy} {a b c : term} {x y : mlstring} {s t : type}
    (ha : term_ok (sigof thy) a) (ta : has_type a s) (hb : term_ok (sigof thy) b) (tb : has_type b t)
    (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(a, Var x s), (b, Var y t)] c) := by
  refine inst thy _ c ?_ p
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨_, _, rfl, ta, ha⟩
  · exact ⟨_, _, rfl, tb, hb⟩

theorem inst3 {thy : holSyntax.thy} {a b d c : term} {x y z : mlstring} {s t u : type}
    (ha : term_ok (sigof thy) a) (ta : has_type a s) (hb : term_ok (sigof thy) b) (tb : has_type b t)
    (hd : term_ok (sigof thy) d) (td : has_type d u) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(a, Var x s), (b, Var y t), (d, Var z u)] c) := by
  refine inst thy _ c ?_ p
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨_, _, rfl, ta, ha⟩
  · exact ⟨_, _, rfl, tb, hb⟩
  · exact ⟨_, _, rfl, td, hd⟩

theorem inst4 {thy : holSyntax.thy} {a b d e c : term} {x y z w : mlstring} {s t u v : type}
    (ha : term_ok (sigof thy) a) (ta : has_type a s) (hb : term_ok (sigof thy) b) (tb : has_type b t)
    (hd : term_ok (sigof thy) d) (td : has_type d u) (he : term_ok (sigof thy) e) (te : has_type e v)
    (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(a, Var x s), (b, Var y t), (d, Var z u), (e, Var w v)] c) := by
  refine inst thy _ c ?_ p
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨_, _, rfl, ta, ha⟩
  · exact ⟨_, _, rfl, tb, hb⟩
  · exact ⟨_, _, rfl, td, hd⟩
  · exact ⟨_, _, rfl, te, he⟩

/-! Instances for the variables of the theory equations -/

section
variable {thy : holSyntax.thy} {c f m n p1 q1 p2 q2 : term}

theorem instM (hm : term_ok (sigof thy) m) (tm : has_type m NumTy) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(m,_M)] c) := inst1 hm tm p

theorem instMN (hm : term_ok (sigof thy) m) (hn : term_ok (sigof thy) n) (tm : has_type m NumTy)
    (tn : has_type n NumTy) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(m,_M),(n,_N)] c) := inst2 hm tm hn tn p

theorem instPQ (hp : term_ok (sigof thy) p1) (hq : term_ok (sigof thy) q1) (tp : has_type p1 Cexp)
    (tq : has_type q1 Cexp) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(p1,_P1),(q1,_Q1)] c) := inst2 hp tp hq tq p

theorem instFP (hf : term_ok (sigof thy) f) (hp : term_ok (sigof thy) p1)
    (tf : has_type f (Fun Cexp Cexp)) (tp : has_type p1 Cexp) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(f,_F),(p1,_P1)] c) := inst2 hf tf hp tp p

theorem instMP (hm : term_ok (sigof thy) m) (hp : term_ok (sigof thy) p1) (hq : term_ok (sigof thy) q1)
    (tm : has_type m NumTy) (tp : has_type p1 Cexp) (tq : has_type q1 Cexp) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(m,_M),(p1,_P1),(q1,_Q1)] c) := inst3 hm tm hp tp hq tq p

theorem instNP (hn : term_ok (sigof thy) n) (hp : term_ok (sigof thy) p1) (hq : term_ok (sigof thy) q1)
    (tn : has_type n NumTy) (tp : has_type p1 Cexp) (tq : has_type q1 Cexp) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(n,_N),(p1,_P1),(q1,_Q1)] c) := inst3 hn tn hp tp hq tq p

theorem instPP (hp : term_ok (sigof thy) p1) (hq : term_ok (sigof thy) q1)
    (hp' : term_ok (sigof thy) p2) (hq' : term_ok (sigof thy) q2) (tp : has_type p1 Cexp)
    (tq : has_type q1 Cexp) (tp' : has_type p2 Cexp) (tq' : has_type q2 Cexp) (p : proves (thy,[]) c) :
    proves (thy,[]) (VSUBST [(p1,_P1),(q1,_Q1),(p2,_P2),(q2,_Q2)] c) :=
  inst4 hp tp hq tq hp' tp' hq' tq' p

end

theorem drop4 {a b c d r : Prop} (h : a ∧ b ∧ c ∧ d ∧ r) : r := h.2.2.2.2
theorem drop8 {a b c d a' b' c' d' r : Prop} (h : a ∧ b ∧ c ∧ d ∧ a' ∧ b' ∧ c' ∧ d' ∧ r) : r :=
  drop4 (drop4 h)

theorem TEq.ofr {thy : holSyntax.thy} {ty : type} {a b : term} (h : proves (thy,[]) (a === b))
    (hb : has_type b ty) : TEq thy ty a b :=
  (TEq.mk (holSyntaxExtra.sym_equation _ _ _ h) hb).symm

theorem b2t_true {p : Prop} (h : p) : bool2term p = _TRUE := if_pos h

theorem b2t_false {p : Prop} (h : ¬ p) : bool2term p = _FALSE := if_neg h

theorem b2t_type (p : Prop) : has_type (bool2term p) holSyntax.Bool := by
  unfold bool2term; split <;> exact .const

end Aux.M15PartF
