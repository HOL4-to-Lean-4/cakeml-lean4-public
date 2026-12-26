import CakeML.Aux.M11PartG.ConstAux

open Classical
noncomputable section
namespace Aux.M11PartG
open HOL bvl bvlSem misc bvl_const
open semanticPrimitives (result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error Cmp_val compare_int)

theorem dest_simple_inv {h : exp} {y : Int} (e : dest_simple h = some y) :
    h = .Op (.IntOp (.Const y)) [] := by
  rw [dest_simple_pmatch] at e
  split at e <;> simp_all

theorem case_op_inv {e : exp} {op : closLang.op} {x1 : exp} {n : Int}
    (h : case_op_const e = some (op,x1,n)) : e = .Op op [x1, .Op (.IntOp (.Const n)) []] := by
  rw [case_op_const_pmatch] at h
  split at h <;> simp_all

theorem dest_simple_const (n : Int) : dest_simple (.Op (.IntOp (.Const n)) []) = some n := rfl

/-- `e'` does everything that `e` does, when `e` does not fail. -/
def Better (κ φ : Type) (e e' : exp) : Prop :=
  ∀ (env : List v) (s s2 : state κ φ) res,
    evaluate ([e],env,s) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      evaluate ([e'],env,s) = (res,s2)

abbrev C (n : Int) : exp := .Op (.IntOp (.Const n)) []

theorem Better.rfl' {κ φ : Type} {e : exp} : Better κ φ e e := fun _ _ _ _ h => h.1

theorem Better.trans {κ φ : Type} {a b c : exp} (h : Better κ φ a b) (k : Better κ φ b c) :
    Better κ φ a c := fun env s s2 res e => k env s s2 res ⟨h env s s2 res e, e.2⟩

theorem const_val {κ φ : Type} {n : Int} {env : List v} {s s2 : state κ φ} {r}
    (h : evaluate ([C n],env,s) = (r,s2)) : r = Rval [Number n] ∧ s2 = s := by
  rw [eval_const] at h; cases h; exact ⟨rfl,rfl⟩

theorem better_assoc {κ φ : Type} {o o1 o' f f1 f'} (h : Arith o f) (h1 : Arith o1 f1)
    (h' : Arith o' f') {a : exp} {n m c : Int} (eq : ∀ i, f m (f1 n i) = f' c i) :
    Better κ φ (.Op (.IntOp o) [.Op (.IntOp o1) [a,C n],C m]) (.Op (.IntOp o') [a,C c]) := by
  intro env s s2 res e
  rcases arith_inv h e with ⟨e,rfl,he,ha⟩ | ⟨va,s1,e,rfl,he,ha,hb⟩ | ⟨i,j,s1,rfl,ha,hb⟩
  · rcases arith_inv h1 ⟨ha, by simpa using he⟩ with ⟨e,he,_,ha⟩ | ⟨va,s1,e,_,he,ha,hb⟩ | ⟨i,j,s1,he,ha,hb⟩
    · cases he; exact arith_err1 ha
    · cases (const_val hb).1
    · cases he
  · cases (const_val hb).1
  · obtain ⟨hj,rfl⟩ := const_val hb
    cases hj
    rcases arith_inv h1 ⟨ha, by simp⟩ with ⟨e,he,_⟩ | ⟨va,s1,e,he,_⟩ | ⟨i,j,s1,he,ha',hb'⟩
    · cases he
    · cases he
    · obtain ⟨hj,rfl⟩ := const_val hb'
      cases hj; cases he
      rw [eq]
      exact arith_val h' ha' (eval_const _ _ _)

theorem better_both {κ φ : Type} {o o1 o2 o3 o' f f1 f2 f3 f'} (h : Arith o f) (h1 : Arith o1 f1)
    (h2 : Arith o2 f2) (h3 : Arith o3 f3) (h' : Arith o' f') {a b : exp} {n m c : Int}
    (eq : ∀ i j, f (f2 m j) (f1 n i) = f' c (f3 j i)) :
    Better κ φ (.Op (.IntOp o) [.Op (.IntOp o1) [a,C n],.Op (.IntOp o2) [b,C m]])
      (.Op (.IntOp o') [.Op (.IntOp o3) [a,b],C c]) := by
  intro env s s2 res e
  rcases arith_inv h e with ⟨e,rfl,he,ha⟩ | ⟨va,s1,e,rfl,he,ha,hb⟩ | ⟨i,j,s1,rfl,ha,hb⟩
  · rcases arith_inv h1 ⟨ha, by simpa using he⟩ with ⟨e,he,_,ha⟩ | ⟨va,s1,e,_,he,ha,hb⟩ | ⟨i,j,s1,he,ha,hb⟩
    · cases he; exact arith_err1 (arith_err1 ha)
    · cases (const_val hb).1
    · cases he
  · rcases arith_inv h1 ⟨ha, by simp⟩ with ⟨e,he,_⟩ | ⟨va,s1,e,he,_⟩ | ⟨i,j,s1,_,ha,hc⟩
    · cases he
    · cases he
    · obtain ⟨_,rfl⟩ := const_val hc
      rcases arith_inv h2 ⟨hb, by simpa using he⟩ with ⟨e,he,_,hb⟩ | ⟨va,s1,e,_,he,_,hb⟩ | ⟨i,j,s1,he,_⟩
      · cases he; exact arith_err1 (arith_err2 ha hb)
      · cases (const_val hb).1
      · cases he
  · rcases arith_inv h1 ⟨ha, by simp⟩ with ⟨e,he,_⟩ | ⟨va,s1,e,he,_⟩ | ⟨i,j,s1,he,ha',hc⟩
    · cases he
    · cases he
    · obtain ⟨hj,rfl⟩ := const_val hc
      cases hj; cases he
      rcases arith_inv h2 ⟨hb, by simp⟩ with ⟨e,he,_⟩ | ⟨va,s1,e,he,_⟩ | ⟨i,j,s1,he,hb',hc'⟩
      · cases he
      · cases he
      · obtain ⟨hj,rfl⟩ := const_val hc'
        cases hj; cases he
        rw [eq]
        exact arith_val h' (arith_val h3 ha' hb') (eval_const _ _ _)

theorem better_mult {κ φ : Type} {a b : exp} {n m : Int} :
    Better κ φ (.Op (.IntOp .Mult) [.Op (.IntOp .Mult) [a,C n],.Op (.IntOp .Mult) [b,C m]])
      (.Op (.IntOp .Mult) [C (m*n),.Op (.IntOp .Mult) [a,b]]) := by
  intro env s s2 res e
  have t := better_both (κ := κ) (φ := φ) .mult .mult .mult .mult .mult (a := a) (b := b) (n := n)
    (m := m) (c := m*n) (by intro i j; ac_rfl) env s s2 res e
  rcases arith_inv .mult ⟨t,e.2⟩ with ⟨e,rfl,he,ha⟩ | ⟨va,s1,e,rfl,he,ha,hb⟩ | ⟨i,j,s1,rfl,ha,hb⟩
  · exact arith_err2 (eval_const _ _ _) ha
  · cases (const_val hb).1
  · obtain ⟨hj,rfl⟩ := const_val hb
    cases hj
    rw [show m * n * i = i * (m * n) from Int.mul_comm _ _]
    exact arith_val .mult (eval_const _ _ _) ha

theorem better_consts {κ φ : Type} {o f} (h : Arith o f) {n m : Int} :
    Better κ φ (.Op (.IntOp o) [C n,C m]) (C (f m n)) := by
  intro env s s2 res e
  rw [arith_val h (eval_const _ _ _) (eval_const _ _ _)] at e
  rw [eval_const]; exact e.1

/-- Dropping a neutral constant. -/
theorem better_unit {κ φ : Type} {o f} (h : Arith o f) {a : exp} {c : Int} (eq : ∀ i, f c i = i) :
    Better κ φ (.Op (.IntOp o) [a,C c]) a := by
  intro env s s2 res e
  rcases arith_inv h e with ⟨e,rfl,he,ha⟩ | ⟨va,s1,e,rfl,he,ha,hb⟩ | ⟨i,j,s1,rfl,ha,hb⟩
  · exact ha
  · cases (const_val hb).1
  · obtain ⟨hj,rfl⟩ := const_val hb
    cases hj; rw [eq]; exact ha

/-- Changing the operation and the constant. -/
theorem better_swap {κ φ : Type} {o o' f f'} (h : Arith o f) (h' : Arith o' f') {a : exp} {c d : Int}
    (eq : ∀ i, f c i = f' d i) :
    Better κ φ (.Op (.IntOp o) [a,C c]) (.Op (.IntOp o') [a,C d]) := by
  intro env s s2 res e
  rcases arith_inv h e with ⟨e,rfl,he,ha⟩ | ⟨va,s1,e,rfl,he,ha,hb⟩ | ⟨i,j,s1,rfl,ha,hb⟩
  · exact arith_err1 ha
  · cases (const_val hb).1
  · obtain ⟨hj,rfl⟩ := const_val hb
    cases hj; rw [eq]; exact arith_val h' ha (eval_const _ _ _)

/-- Moving a constant from the first to the second position. -/
theorem better_comm {κ φ : Type} {o o' f f'} (h : Arith o f) (h' : Arith o' f') {a : exp} {c d : Int}
    (eq : ∀ i, f i c = f' d i) :
    Better κ φ (.Op (.IntOp o) [C c,a]) (.Op (.IntOp o') [a,C d]) := by
  intro env s s2 res e
  rcases arith_inv h e with ⟨e,rfl,he,ha⟩ | ⟨va,s1,e,rfl,he,ha,hb⟩ | ⟨i,j,s1,rfl,ha,hb⟩
  · cases (const_val ha).1
  · obtain ⟨_,rfl⟩ := const_val ha
    exact arith_err1 hb
  · obtain ⟨hj,rfl⟩ := const_val ha
    cases hj; rw [eq]; exact arith_val h' hb (eval_const _ _ _)

theorem better_addConst {κ φ : Type} {a : exp} {c : Int} :
    Better κ φ (.Op (.IntOp .Add) [a,C c]) (if c = 0 then a else .Op (.IntOp .Add) [a,C c]) := by
  split
  · subst c; exact better_unit .add (by intro i; omega)
  · exact .rfl'

theorem better_flip {κ φ : Type} (op : closLang.op) (x1 x2 : exp) :
    Better κ φ (.Op op [x1,x2]) (.Op (SmartOp_flip op x1 x2).1
      [(SmartOp_flip op x1 x2).2.1,(SmartOp_flip op x1 x2).2.2]) := by
  unfold SmartOp_flip
  split
  · rename_i i h
    cases dest_simple_inv h
    split
    · rename_i ho
      rcases ho with rfl | rfl
      · exact better_comm .add .add (by intro i; omega)
      · exact better_comm .mult .mult (by intro i; ac_rfl)
    · split
      · subst op
        exact better_comm .sub .add (by intro i; omega)
      · exact .rfl'
  · exact .rfl'

theorem smart_sub {κ φ : Type} (a b : exp) : Better κ φ (.Op (.IntOp .Sub) [a,b])
    (SmartOp2 (.IntOp .Sub,a,b)) := by
  simp only [SmartOp2, reduceCtorEq, closLang.op.IntOp.injEq, if_false, if_true]
  split
  · rename_i n2 h; cases dest_simple_inv h
    split
    · rename_i h; cases case_op_inv h
      split
      · subst_vars; exact better_assoc .sub .add .sub (by intro i; omega)
      · split
        · subst_vars
          exact (better_assoc .sub .sub .add (by intro i; omega)).trans better_addConst
        · exact .rfl'
    · split
      · rename_i h; cases dest_simple_inv h; exact better_consts .sub
      · exact .rfl'
  · split
    · rename_i h1 h2; cases case_op_inv h1; cases case_op_inv h2
      split
      · rename_i h; obtain ⟨rfl,rfl⟩ := h
        exact better_both .sub .add .add .sub .add (by intro i j; omega)
      · split
        · rename_i h; obtain ⟨rfl,rfl⟩ := h
          exact better_both .sub .add .sub .add .sub (by intro i j; omega)
        · split
          · rename_i h; obtain ⟨rfl,rfl⟩ := h
            exact (better_both .sub .sub .add .add .add (by intro i j; omega)).trans
              better_addConst
          · exact .rfl'
    · exact .rfl'

theorem smart_add {κ φ : Type} (a b : exp) : Better κ φ (.Op (.IntOp .Add) [a,b])
    (SmartOp2 (.IntOp .Add,a,b)) := by
  simp only [SmartOp2, reduceCtorEq, closLang.op.IntOp.injEq, if_false, if_true]
  split
  · rename_i n2 h; cases dest_simple_inv h
    split
    · rename_i h; cases case_op_inv h
      split
      · subst_vars
        exact (better_assoc .add .add .add (by intro i; omega)).trans better_addConst
      · split
        · subst_vars
          exact better_assoc .add .sub .sub (by intro i; omega)
        · exact .rfl'
    · split
      · rename_i h; cases dest_simple_inv h; exact better_consts .add
      · exact better_addConst
  · split
    · rename_i h1 h2; cases case_op_inv h1; cases case_op_inv h2
      split
      · rename_i h; obtain ⟨rfl,rfl⟩ := h
        exact (better_both .add .add .add .add .add (by intro i j; omega)).trans
          better_addConst
      · split
        · rename_i h; obtain ⟨rfl,rfl⟩ := h
          exact better_both .add .add .sub .sub .sub (by intro i j; omega)
        · split
          · rename_i h; obtain ⟨rfl,rfl⟩ := h
            exact (better_both .add .sub .add .sub .add (by intro i j; omega)).trans
              better_addConst
          · exact .rfl'
    · exact .rfl'

theorem smart_mult {κ φ : Type} (a b : exp) : Better κ φ (.Op (.IntOp .Mult) [a,b])
    (SmartOp2 (.IntOp .Mult,a,b)) := by
  simp only [SmartOp2, reduceCtorEq, closLang.op.IntOp.injEq, if_false, if_true]
  split
  · rename_i n2 h; cases dest_simple_inv h
    split
    · rename_i h; cases case_op_inv h
      split
      · subst_vars; exact better_assoc .mult .mult .mult (by intro i; ac_rfl)
      · exact .rfl'
    · rename_i hc
      split
      · rename_i h; cases dest_simple_inv h; exact better_consts .mult
      · rename_i hd
        split
        · subst_vars; exact better_unit .mult (by intro i; omega)
        · split
          · subst_vars
            exact better_swap .mult .sub (by intro i; omega)
          · exact .rfl'
  · split
    · rename_i h1 h2; cases case_op_inv h1; cases case_op_inv h2
      split
      · rename_i h; obtain ⟨rfl,rfl⟩ := h
        exact better_mult
      · exact .rfl'
    · exact .rfl'

theorem better_of_val {κ φ : Type} {e e' : exp} {x : v}
    (h : ∀ env (s : state κ φ), evaluate ([e],env,s) = (Rval [x],s))
    (h' : ∀ env (s : state κ φ), evaluate ([e'],env,s) = (Rval [x],s)) : Better κ φ e e' := by
  intro env s s2 res k
  rw [h', ← h env s]; exact k.1

theorem const2 {κ φ : Type} {op : closLang.op} {i j : Int} {x : v}
    (h : ∀ s : state κ φ, do_app op [Number j,Number i] s = Rval (x,s)) (env) (s : state κ φ) :
    evaluate ([.Op op [C i,C j]],env,s) = (Rval [x],s) := by
  rw [eval_op2]; simp only [eval_const, HD, h]

theorem hd1 {α : Type} [Nonempty α] (x : α) : HD [x] = x := rfl

theorem cmp_eq {i j : Int} : (compare_int i j = 0) ↔ i = j := by
  unfold compare_int
  split <;> (try split) <;> constructor <;> intros <;> omega

/-- `Equal` against a constant on the left hand side of the argument list. -/
theorem equal_left {κ φ : Type} (i : Int) (b : exp) :
    Better κ φ (.Op (.BlockOp .Equal) [C i,b]) (.Op (.BlockOp (.EqualConst (.Int i))) [b]) := by
  intro env s s2 res e
  rw [eval_op2] at e
  rw [eval_op1]
  simp only [eval_const, hd1] at e
  rcases hb : evaluate ([b],env,s) with ⟨vs | er, t⟩
  · simp only [hb] at e ⊢
    generalize HD vs = x at e ⊢
    cases x <;> simp [do_app, do_cmp, cmp_eq] at e ⊢
    case Number j =>
      rw [← e.1.1, ← e.1.2]
      simp [eq_comm]
    all_goals exact absurd e.1.1.symm e.2
  · simp only [hb] at e ⊢
    exact e.1

theorem equal_right {κ φ : Type} (i : Int) (b : exp) :
    Better κ φ (.Op (.BlockOp .Equal) [b,C i]) (.Op (.BlockOp (.EqualConst (.Int i))) [b]) := by
  intro env s s2 res e
  rw [eval_op2] at e
  rw [eval_op1]
  rcases hb : evaluate ([b],env,s) with ⟨vs | er, t⟩
  · simp only [hb, eval_const, hd1] at e ⊢
    generalize HD vs = x at e ⊢
    cases x <;> simp [do_app, do_cmp, cmp_eq] at e ⊢
    case Number j => exact e.1
    all_goals exact absurd e.1.1.symm e.2
  · simp only [hb] at e ⊢
    exact e.1

theorem el_const {κ φ : Type} (i : Int) (hi : ¬ i < 0) (b : exp) :
    Better κ φ (.Op (.MemOp .El) [C i,b]) (.Op (.BlockOp (.ElemAt i.toNat)) [b]) := by
  intro env s s2 res e
  rw [eval_op2] at e
  rw [eval_op1]
  simp only [eval_const, hd1] at e
  rcases hb : evaluate ([b],env,s) with ⟨vs | er, t⟩
  · simp only [hb] at e ⊢
    generalize HD vs = x at e ⊢
    have h0 : 0 ≤ i := by omega
    have hn : ∀ n : Nat, i.toNat < n ↔ i < n := by intro n; omega
    cases x <;> simp only [do_app, num_toNat h0, h0, true_and, hn] at e ⊢
    all_goals exact e.1
  · simp only [hb] at e ⊢
    exact e.1

theorem smart_op2 {κ φ : Type} (op : closLang.op) (a b : exp) : Better κ φ (.Op op [a,b])
    (SmartOp2 (op,a,b)) := by
  by_cases h1 : op = .IntOp .Add
  · subst op; exact smart_add a b
  by_cases h2 : op = .IntOp .Sub
  · subst op; exact smart_sub a b
  by_cases h3 : op = .IntOp .Mult
  · subst op; exact smart_mult a b
  simp only [SmartOp2, if_neg h1, if_neg h2, if_neg h3]
  split
  · split
    · rename_i hop _ _ i j hi hj
      cases dest_simple_inv hi; cases dest_simple_inv hj
      split
      · split
        · exact .rfl'
        · rename_i h0
          exact better_of_val (const2 (by intro s; simp [do_app, do_int_app, h0])) (fun env s => eval_const _ s env)
      · split
        · exact .rfl'
        · rename_i h0
          exact better_of_val (const2 (by intro s; simp [do_app, do_int_app, h0])) (fun env s => eval_const _ s env)
      · exact better_of_val (const2 (by intro s; rfl)) (bvlProps.evaluate_Bool _)
      · exact better_of_val (const2 (by intro s; rfl)) (bvlProps.evaluate_Bool _)
      · exact better_of_val (const2 (by intro s; rfl)) (bvlProps.evaluate_Bool _)
      · exact better_of_val (const2 (by intro s; rfl)) (bvlProps.evaluate_Bool _)
      · exact .rfl'
    · exact .rfl'
  · split
    · subst op
      split
      · rename_i i j hi hj
        cases dest_simple_inv hi; cases dest_simple_inv hj
        exact better_of_val (const2 (by intro s; simp [do_app, do_cmp, cmp_eq])) (bvlProps.evaluate_Bool _)
      · rename_i hi _; cases dest_simple_inv hi; exact equal_left _ _
      · rename_i hi _; cases dest_simple_inv hi; exact equal_right _ _
      · exact .rfl'
    · split
      · subst op
        split
        · rename_i hi; cases dest_simple_inv hi
          split
          · exact .rfl'
          · exact el_const _ (by assumption) _
        · exact .rfl'
      · exact .rfl'

theorem smart_op1 {κ φ : Type} (op : closLang.op) (a : exp) : Better κ φ (.Op op [a])
    (SmartOp1 op a) := by
  unfold SmartOp1
  split
  · exact .rfl'
  · rename_i i h
    rw [dest_EqualInt_pmatch] at h
    split at h
    · cases h
      split
      · exact .rfl'
      · rename_i j h; cases dest_simple_inv h
        refine better_of_val (fun env s => ?_) (bvlProps.evaluate_Bool _)
        rw [eval_op1, eval_const]
        simp [do_app, HD, eq_comm]
    · cases h

theorem smart_op {κ φ : Type} (op : closLang.op) (xs : List exp) : Better κ φ (.Op op xs)
    (SmartOp op xs) := by
  unfold SmartOp
  split
  · exact (better_flip _ _ _).trans (smart_op2 _ _ _)
  · exact smart_op1 _ _
  · exact .rfl'

end Aux.M11PartG
