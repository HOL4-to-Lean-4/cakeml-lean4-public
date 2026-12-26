import CakeML.Compiler.Backend.BvlConst
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.Semantics.BvlProps

open Classical
noncomputable section
namespace Aux.M11PartG
open HOL bvl bvlSem misc
open semanticPrimitives (result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)

theorem num_toNat {i : Int} (h : 0 ≤ i) : Num i = i.toNat := by
  have hs : ∃ n : Nat, (if 0 ≤ i then i = (n : Int) else i = -(n : Int)) :=
    ⟨i.toNat, by rw [if_pos h]; omega⟩
  have hc := Classical.epsilon_spec hs
  rw [if_pos h] at hc
  unfold Num
  omega

theorem eval_nil {κ φ : Type} (s : state κ φ) (env : List v) :
    evaluate ([],env,s) = (Rval [],s) := evaluate_def.1 s env

theorem eval_op {κ φ : Type} (xs : List exp) (s : state κ φ) (op : closLang.op) (env : List v) :
    evaluate ([.Op op xs],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs,s) =>
        match do_app op (REVERSE vs) s with
        | .Rerr err => (Rerr err,s)
        | .Rval (x,s) => (Rval [x],s)
      | res => res := evaluate_def.2.2.2.2.2.2.2.1 xs s op env

theorem eval_const {κ φ : Type} (n : Int) (s : state κ φ) (env : List v) :
    evaluate ([.Op (.IntOp (.Const n)) []],env,s) = (Rval [Number n],s) := by
  rw [eval_op, eval_nil]; rfl

theorem eval_op1 {κ φ : Type} (x : exp) (s : state κ φ) (op : closLang.op) (env : List v) :
    evaluate ([.Op op [x]],env,s) =
      match evaluate ([x],env,s) with
      | (.Rval vs,s) =>
        match do_app op [HD vs] s with
        | .Rerr err => (Rerr err,s)
        | .Rval (x,s) => (Rval [x],s)
      | res => res := by
  rw [eval_op]
  rcases h : evaluate ([x],env,s) with ⟨vs | e, t⟩
  · obtain ⟨d, rfl⟩ := bvlProps.evaluate_SING _ _ _ _ _ h
    rfl
  · rfl

theorem eval_op2 {κ φ : Type} (x y : exp) (s : state κ φ) (op : closLang.op) (env : List v) :
    evaluate ([.Op op [x,y]],env,s) =
      match evaluate ([x],env,s) with
      | (.Rval vs,s) =>
        match evaluate ([y],env,s) with
        | (.Rval ws,s) =>
          match do_app op [HD ws,HD vs] s with
          | .Rerr err => (Rerr err,s)
          | .Rval (x,s) => (Rval [x],s)
        | res => res
      | res => res := by
  rw [eval_op, bvlProps.evaluate_CONS]
  rcases h : evaluate ([x],env,s) with ⟨vs | e, t⟩
  · rcases h' : evaluate ([y],env,t) with ⟨ws | e, u⟩
    · obtain ⟨d, rfl⟩ := bvlProps.evaluate_SING _ _ _ _ _ h'
      simp only [h']
      rfl
    · simp only [h']
  · rfl

/-- The integer operations that `SmartOp2` rearranges. -/
inductive Arith : closLang.int_op → (Int → Int → Int) → Prop
  | add : Arith .Add (· + ·)
  | sub : Arith .Sub (· - ·)
  | mult : Arith .Mult (· * ·)

theorem arith_app {κ φ : Type} {o f} (h : Arith o f) (i j : Int) (s : state κ φ) :
    do_app (.IntOp o) [Number i,Number j] s = Rval (Number (f i j),s) := by
  cases h <;> rfl

/-- What a non-failing evaluation of a rearranged operation looks like. -/
theorem arith_inv {κ φ : Type} {o f} (h : Arith o f) {a b : exp} {env : List v}
    {s s2 : state κ φ} {res} :
    (evaluate ([.Op (.IntOp o) [a,b]],env,s) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error)) →
      (∃ e, res = Rerr e ∧ e ≠ Rabort Rtype_error ∧ evaluate ([a],env,s) = (Rerr e,s2)) ∨
      (∃ va s1 e, res = Rerr e ∧ e ≠ Rabort Rtype_error ∧ evaluate ([a],env,s) = (Rval [va],s1) ∧
        evaluate ([b],env,s1) = (Rerr e,s2)) ∨
      (∃ i j s1, res = Rval [Number (f j i)] ∧ evaluate ([a],env,s) = (Rval [Number i],s1) ∧
        evaluate ([b],env,s1) = (Rval [Number j],s2)) := by
  rintro ⟨he, hr⟩
  rw [eval_op2] at he
  rcases ha : evaluate ([a],env,s) with ⟨vs | e, t⟩
  · obtain ⟨va, rfl⟩ := bvlProps.evaluate_SING _ _ _ _ _ ha
    rcases hb : evaluate ([b],env,t) with ⟨ws | e, u⟩
    · obtain ⟨vb, rfl⟩ := bvlProps.evaluate_SING _ _ _ _ _ hb
      simp only [ha, hb, HD] at he
      cases va <;> cases vb
      all_goals first
        | (rename_i i j
           rw [arith_app h] at he
           cases he
           exact Or.inr (Or.inr ⟨_,_,_,rfl,rfl,hb⟩))
        | (exfalso; cases h <;> (cases he; exact hr rfl))
    · simp only [ha, hb] at he
      cases he
      exact Or.inr (Or.inl ⟨_,_,_,rfl,fun hh => hr (by rw [hh]),rfl,hb⟩)
  · simp only [ha] at he
    cases he
    exact Or.inl ⟨_,rfl,fun hh => hr (by rw [hh]),rfl⟩

theorem arith_val {κ φ : Type} {o f} (h : Arith o f) {a b : exp} {env : List v}
    {s s1 s2 : state κ φ} {i j : Int}
    (ha : evaluate ([a],env,s) = (Rval [Number i],s1))
    (hb : evaluate ([b],env,s1) = (Rval [Number j],s2)) :
    evaluate ([.Op (.IntOp o) [a,b]],env,s) = (Rval [Number (f j i)],s2) := by
  rw [eval_op2]
  simp only [ha, hb, HD, arith_app h]

theorem arith_err1 {κ φ : Type} {o : closLang.op} {a b : exp} {env : List v}
    {s s2 : state κ φ} {e} (ha : evaluate ([a],env,s) = (Rerr e,s2)) :
    evaluate ([.Op o [a,b]],env,s) = (Rerr e,s2) := by
  rw [eval_op2]; simp only [ha]

theorem arith_err2 {κ φ : Type} {o : closLang.op} {a b : exp} {env : List v}
    {s s1 s2 : state κ φ} {va e} (ha : evaluate ([a],env,s) = (Rval va,s1))
    (hb : evaluate ([b],env,s1) = (Rerr e,s2)) :
    evaluate ([.Op o [a,b]],env,s) = (Rerr e,s2) := by
  rw [eval_op2]; simp only [ha, hb]

end Aux.M11PartG
