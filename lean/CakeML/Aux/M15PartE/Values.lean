/-
  Auxiliary (part M15E): the operations of the evaluator on values are provable equations.
-/
import CakeML.Aux.M15PartE.Calc

noncomputable section
open Classical
namespace Aux.M15PartE
open HOL mlstring holSyntax holSyntaxExtra compute_syntax compute_syntaxProof compute_eval ml_monadBase

variable {thy : holSyntax.thy}

theorem ok_numeral (h : numeral_thy_ok thy) (k : Nat) : term_ok (sigof thy) (_NUMERAL (num2bit k)) :=
  (term_ok_NUMERAL thy _ h).mpr ⟨num2bit_term_ok thy k h,num2bit_has_type k⟩

theorem ty_numeral (k : Nat) : has_type (_NUMERAL (num2bit k)) NumTy :=
  (NUMERAL_has_type _).mpr (num2bit_has_type k)

theorem eqv_numeral (h : numeral_thy_ok thy) (k : Nat) :
    proves (thy,[]) (_NUMERAL (num2bit k) === num2bit k) :=
  NUMERAL_eqn thy _ ⟨h,num2bit_term_ok thy k h,num2bit_has_type k⟩

theorem num_zero : cexp2term (.Num 0) = _CEXP_NUM (_NUMERAL _0) := by rw [cexp2term, num2bit_zero]

theorem ok_cexp_num (h : compute_thy_ok thy) {x : term} (hx : term_ok (sigof thy) x) (tx : has_type x NumTy) :
    term_ok (sigof thy) (_CEXP_NUM x) := by
  have hn : term_ok (sigof thy) _CEXP_NUM_TM :=
    (compute_thy_ok_terms_ok thy h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ok_comb hn hx .const tx

theorem eqv_one (h : numeral_thy_ok thy) :
    proves (thy,[]) (_SUC (_NUMERAL _0) === _NUMERAL (num2bit 1)) := by
  have h0 := eqv_numeral h 0
  rw [num2bit_zero] at h0
  have o0 := (eqv_ok h0).1
  have w := (term_ok_SUC thy (_NUMERAL _0) h).mpr ⟨o0,(NUMERAL_has_type _).mpr has_type_0⟩
  exact eqv_trans (eqv_arg h0 w) (eqv_sym (eqv_trans (eqv_numeral h 1) (num2bit_num2term thy h 1)))

/-- an operation on `num2bit` terms works on `_NUMERAL` terms -/
theorem eqv_arith (h : compute_thy_ok thy) {c : mlstring} {m n k : Nat}
    (hc : proves (thy,[]) (Comb (Comb (.Const c (Fun NumTy (Fun NumTy NumTy))) (num2bit m)) (num2bit n) === num2bit k)) :
    proves (thy,[]) (_CEXP_NUM (Comb (Comb (.Const c (Fun NumTy (Fun NumTy NumTy))) (_NUMERAL (num2bit m)))
      (_NUMERAL (num2bit n))) === _CEXP_NUM (_NUMERAL (num2bit k))) := by
  have hn := h.1
  have oc := (eqv_ok hc).1.1.1
  have o1 := ok_comb oc (ok_numeral hn m) .const (ty_numeral m)
  have t1 : has_type (Comb (.Const c (Fun NumTy (Fun NumTy NumTy))) (_NUMERAL (num2bit m))) (Fun NumTy NumTy) :=
    .comb .const (ty_numeral m)
  have o2 := ok_comb o1 (ok_numeral hn n) t1 (ty_numeral n)
  exact eqv_arg (eqv_trans (eqv_two (eqv_numeral hn m) (eqv_numeral hn n) o2)
    (eqv_trans hc (eqv_sym (eqv_numeral hn k)))) (ok_cexp_num h o2 (.comb t1 (ty_numeral n)))

/-- a condition that is a truth value -/
theorem eqv_cond (h : compute_thy_ok thy) {b : term} {P : Prop} (hb : proves (thy,[]) (b === bool2term P))
    (w : term_ok (sigof thy) (_CEXP_NUM (_COND b (_SUC (_NUMERAL _0)) (_NUMERAL _0)))) :
    proves (thy,[]) (_CEXP_NUM (_COND b (_SUC (_NUMERAL _0)) (_NUMERAL _0)) ===
      cexp2term (.Num (if P then 1 else 0))) := by
  have hn := h.1
  have ht := numeral_thy_ok_theory_ok thy hn
  rw [cexp2term]
  have wc := w.2.1
  have o0 : term_ok (sigof thy) (_NUMERAL _0) := wc.2.1
  have o1 : term_ok (sigof thy) (_SUC (_NUMERAL _0)) := wc.1.2.1
  have t0 : has_type (_NUMERAL _0) NumTy := (NUMERAL_has_type _).mpr has_type_0
  have hc := COND_eqn thy _ _ ⟨numeral_thy_ok_bool_thy_ok thy hn,o1,o0,(SUC_has_type _).mpr t0,t0⟩
  refine eqv_arg (eqv_trans (eqv_three hb (eqv_refl ht o1) (eqv_refl ht o0) wc) ?_) w
  by_cases hp : P
  · rw [if_pos hp, bool2term, if_pos hp]
    exact eqv_trans hc.1 (eqv_one hn)
  · rw [if_neg hp, bool2term, if_neg hp, num2bit_zero]
    exact hc.2

theorem binop_value (h : compute_thy_ok thy) (op : binop) (x y : compute_exp)
    (hx : cexp_value x) (hy : cexp_value y)
    (ox : term_ok (sigof thy) (cexp2term x)) (oy : term_ok (sigof thy) (cexp2term y)) :
    ∃ cv, (∀ {σ ε : Type} (s : σ), do_binop (ε := ε) op x y s = (M_success cv,s)) ∧
      proves (thy,[]) (bop2term op (cexp2term x) (cexp2term y) === cexp2term cv) := by
  have hn := h.1
  by_cases he : op = .Eq
  · subst he
    refine ⟨.Num (if x = y then 1 else 0),fun _ => rfl,?_⟩
    have e := CEXP_EQ_eqn1 thy _ _ ⟨h,ox,cexp2term_has_type x,oy,cexp2term_has_type y⟩
    exact eqv_trans e (eqv_cond h (EQ_bool2term_cexpterm thy x y h ⟨hx,hy⟩) (eqv_ok e).2.1)
  cases x with
  | Var => exact hx.elim
  | App => exact hx.elim
  | If => exact hx.elim
  | Let => exact hx.elim
  | Uop => exact hx.elim
  | Binop => exact hx.elim
  | Num m =>
    have om := ok_numeral hn m
    have tm := ty_numeral m
    cases y with
    | Var => exact hy.elim
    | App => exact hy.elim
    | If => exact hy.elim
    | Let => exact hy.elim
    | Uop => exact hy.elim
    | Binop => exact hy.elim
    | Num n =>
      have on := ok_numeral hn n
      have tn := ty_numeral n
      have hh := And.intro h (And.intro om (And.intro on (And.intro tm tn)))
      simp only [cexp2term]
      cases op with
      | Eq => exact absurd rfl he
      | Add => exact ⟨.Num (m+n),fun _ => rfl,by
          rw [cexp2term]; exact eqv_trans (CEXP_ADD_eqn1 thy _ _ hh) (eqv_arith h (ADD_num2bit thy m n hn))⟩
      | Sub => exact ⟨.Num (m-n),fun _ => rfl,by
          rw [cexp2term]; exact eqv_trans (CEXP_SUB_eqn1 thy _ _ hh) (eqv_arith h (SUB_num2bit thy m n hn))⟩
      | Mul => exact ⟨.Num (m*n),fun _ => rfl,by
          rw [cexp2term]; exact eqv_trans (CEXP_MUL_eqn1 thy _ _ hh) (eqv_arith h (MUL_num2bit thy m n hn))⟩
      | Div => exact ⟨.Num (SAFEDIV m n),fun _ => rfl,by
          rw [cexp2term]; exact eqv_trans (CEXP_DIV_eqn1 thy _ _ hh) (eqv_arith h (DIV_num2bit thy m n hn))⟩
      | Mod => exact ⟨.Num (SAFEMOD m n),fun _ => rfl,by
          rw [cexp2term]; exact eqv_trans (CEXP_MOD_eqn1 thy _ _ hh) (eqv_arith h (MOD_num2bit thy m n hn))⟩
      | Less =>
        have e := CEXP_LESS_eqn1 thy _ _ hh
        have w := (eqv_ok e).2.1
        have wl : term_ok (sigof thy) (_LESS (_NUMERAL (num2bit m)) (_NUMERAL (num2bit n))) := w.2.1.1.1.2.1
        exact ⟨.Num (@ite Nat (m < n) (propDecidable _) 1 0),fun _ => rfl,
          eqv_trans e (eqv_cond h (eqv_trans (eqv_two (eqv_numeral hn m) (eqv_numeral hn n) wl)
            (LESS_bool2term_num2bit thy m n hn)) w)⟩
    | Pair c d =>
      simp only [cexp2term] at oy ⊢
      have oc : term_ok (sigof thy) (cexp2term c) := oy.1.2.1
      have od : term_ok (sigof thy) (cexp2term d) := oy.2.1
      have hh := And.intro h (And.intro om (And.intro oc (And.intro od (And.intro tm
        (And.intro (cexp2term_has_type c) (cexp2term_has_type d))))))
      cases op with
      | Eq => exact absurd rfl he
      | Add => exact ⟨.Num m,fun _ => rfl,by rw [cexp2term]; exact CEXP_ADD_eqn2 thy _ _ _ hh⟩
      | Sub => exact ⟨.Num m,fun _ => rfl,by rw [cexp2term]; exact CEXP_SUB_eqn2 thy _ _ _ hh⟩
      | Mul => exact ⟨.Num 0,fun _ => rfl,by rw [num_zero]; exact CEXP_MUL_eqn2 thy _ _ _ hh⟩
      | Div => exact ⟨.Num 0,fun _ => by simp [do_binop,do_arith,SAFEDIV,st_ex_return],by
          rw [num_zero]; exact CEXP_DIV_eqn2 thy _ _ _ hh⟩
      | Mod => exact ⟨.Num m,fun _ => by simp [do_binop,do_arith,SAFEMOD,st_ex_return],by
          rw [cexp2term]; exact CEXP_MOD_eqn2 thy _ _ _ hh⟩
      | Less => exact ⟨.Num 0,fun _ => rfl,by rw [num_zero]; exact CEXP_LESS_eqn2 thy _ _ _ hh⟩
  | Pair a b =>
    simp only [cexp2term] at ox ⊢
    have oa : term_ok (sigof thy) (cexp2term a) := ox.1.2.1
    have ob : term_ok (sigof thy) (cexp2term b) := ox.2.1
    cases y with
    | Var => exact hy.elim
    | App => exact hy.elim
    | If => exact hy.elim
    | Let => exact hy.elim
    | Uop => exact hy.elim
    | Binop => exact hy.elim
    | Num n =>
      have hh := And.intro h (And.intro (ok_numeral hn n) (And.intro oa (And.intro ob (And.intro (ty_numeral n)
        (And.intro (cexp2term_has_type a) (cexp2term_has_type b))))))
      simp only [cexp2term]
      cases op with
      | Eq => exact absurd rfl he
      | Add => exact ⟨.Num n,fun _ => by simp [do_binop,do_arith,st_ex_return],by
          rw [cexp2term]; exact CEXP_ADD_eqn3 thy _ _ _ hh⟩
      | Sub => exact ⟨.Num 0,fun _ => by simp [do_binop,do_arith,st_ex_return],by
          rw [num_zero]; exact CEXP_SUB_eqn3 thy _ _ _ hh⟩
      | Mul => exact ⟨.Num 0,fun _ => by simp [do_binop,do_arith,st_ex_return],by
          rw [num_zero]; exact CEXP_MUL_eqn3 thy _ _ _ hh⟩
      | Div => exact ⟨.Num 0,fun _ => by simp [do_binop,do_arith,SAFEDIV,st_ex_return],by
          rw [num_zero]; exact CEXP_DIV_eqn3 thy _ _ _ hh⟩
      | Mod => exact ⟨.Num 0,fun _ => by simp [do_binop,do_arith,SAFEMOD,st_ex_return],by
          rw [num_zero]; exact CEXP_MOD_eqn3 thy _ _ _ hh⟩
      | Less => exact ⟨.Num 0,fun _ => rfl,by rw [num_zero]; exact CEXP_LESS_eqn3 thy _ _ _ hh⟩
    | Pair c d =>
      simp only [cexp2term] at oy ⊢
      have oc : term_ok (sigof thy) (cexp2term c) := oy.1.2.1
      have od : term_ok (sigof thy) (cexp2term d) := oy.2.1
      have hh := And.intro h (And.intro oa (And.intro ob (And.intro oc (And.intro od (And.intro (cexp2term_has_type a)
        (And.intro (cexp2term_has_type b) (And.intro (cexp2term_has_type c) (cexp2term_has_type d))))))))
      refine ⟨.Num 0,?_,?_⟩
      · intro σ ε s; cases op <;> first | rfl | exact absurd rfl he
      · rw [num_zero]
        cases op with
        | Eq => exact absurd rfl he
        | Add => exact CEXP_ADD_eqn4 thy _ _ _ _ hh
        | Sub => exact CEXP_SUB_eqn4 thy _ _ _ _ hh
        | Mul => exact CEXP_MUL_eqn4 thy _ _ _ _ hh
        | Div => exact CEXP_DIV_eqn4 thy _ _ _ _ hh
        | Mod => exact CEXP_MOD_eqn4 thy _ _ _ _ hh
        | Less => exact CEXP_LESS_eqn4 thy _ _ _ _ hh

theorem uop_value (h : compute_thy_ok thy) (op : uop) (x : compute_exp)
    (hx : cexp_value x) (ox : term_ok (sigof thy) (cexp2term x)) :
    ∃ cv, (∀ {σ ε : Type} (s : σ), do_uop (ε := ε) op x s = (M_success cv,s)) ∧
      proves (thy,[]) (uop2term op (cexp2term x) === cexp2term cv) := by
  have hn := h.1
  cases x with
  | Var => exact hx.elim
  | App => exact hx.elim
  | If => exact hx.elim
  | Let => exact hx.elim
  | Uop => exact hx.elim
  | Binop => exact hx.elim
  | Num m =>
    have hh := And.intro h (And.intro (ok_numeral hn m) (ty_numeral m))
    refine ⟨.Num 0,?_,?_⟩
    · intro σ ε s; cases op <;> rfl
    · rw [num_zero, cexp2term]
      cases op with
      | Fst => exact CEXP_FST_eqn2 thy _ hh
      | Snd => exact CEXP_SND_eqn2 thy _ hh
      | Ispair => exact CEXP_ISPAIR_eqn2 thy _ hh
  | Pair a b =>
    simp only [cexp2term] at ox ⊢
    have oa : term_ok (sigof thy) (cexp2term a) := ox.1.2.1
    have ob : term_ok (sigof thy) (cexp2term b) := ox.2.1
    have hh := And.intro h (And.intro oa (And.intro ob (And.intro (cexp2term_has_type a) (cexp2term_has_type b))))
    cases op with
    | Fst => exact ⟨a,fun _ => rfl,CEXP_FST_eqn1 thy _ _ hh⟩
    | Snd => exact ⟨b,fun _ => rfl,CEXP_SND_eqn1 thy _ _ hh⟩
    | Ispair =>
      refine ⟨.Num 1,fun _ => rfl,?_⟩
      have e := CEXP_ISPAIR_eqn1 thy _ _ hh
      rw [cexp2term]
      exact eqv_trans e (eqv_arg (eqv_one hn) (eqv_ok e).2.1)

end Aux.M15PartE
