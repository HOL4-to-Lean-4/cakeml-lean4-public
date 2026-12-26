import CakeML.Compiler.Backend.BvlConst
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Aux.M11PartG.Labels
open Classical
noncomputable section
namespace bvl_constProof
open HOL bvl bvl_const bvlSem misc semanticPrimitives

/- HOL4: v_rel (:'c) (:'ffi) a x y xs ys = case a of Var n => LLOOKUP ys n = SOME x | Op _ _ => x = y ∧ ∀env s. evaluate ([a],env,s) = (Rval [x],s) | _ => F -/
def v_rel {α : Type} (κ φ : Type) (a : bvl.exp) (x y : bvlSem.v) (xs : α) (ys : List bvlSem.v) : Prop :=
  match a with
  | .Var n => misc.LLOOKUP ys n = some x
  | .Op _ _ => x = y ∧ ∀ (env : List bvlSem.v) (s : bvlSem.state κ φ), bvlSem.evaluate ([a],env,s) = (Rval [x],s)
  | _ => False

/- HOL4:
  (env_rel (:'c) (:'ffi) [] e1 e2 = (e1 = e2)) /\
  (env_rel (:'c) (:'ffi) (NONE::rest) (x::e1) (y::e2) <=>
     (x = y) /\ env_rel (:'c) (:'ffi) rest e1 e2) /\
  (env_rel (:'c) (:'ffi) (SOME a::rest) (x::e1) (y::e2) <=>
     v_rel (:'c) (:'ffi) a x y (x::e1) (y::e2) /\ env_rel (:'c) (:'ffi) rest e1 e2) /\
  (env_rel _ _ _ _ _ = F) -/
def env_rel (κ φ : Type) : List (Option bvl.exp) → List bvlSem.v → List bvlSem.v → Prop
  | [], e1, e2 => e1 = e2
  | none::rest, x::e1, y::e2 => x = y ∧ env_rel κ φ rest e1 e2
  | some a::rest, x::e1, y::e2 => v_rel κ φ a x y (x::e1) (y::e2) ∧ env_rel κ φ rest e1 e2
  | _, _, _ => False
/- HOL4: !ax env env2. env_rel (:'c) (:'ffi) ax env env2 ==> LENGTH env2 = LENGTH env -/
theorem env_rel_length {κ φ : Type} : ∀ ax env env2, env_rel κ φ ax env env2 → env2.length = env.length := by
  intro ax
  induction ax with
  | nil => intro env env2 h; simp_all [env_rel]
  | cons a ax ih =>
    cases a with
    | none =>
      intro env env2 h
      cases env <;> cases env2 <;> simp_all [env_rel]
      exact ih _ _ h.2
    | some a =>
      intro env env2 h
      cases env <;> cases env2 <;> simp_all [env_rel]
      exact ih _ _ h.2

/- HOL4: !ax env env2 n.
      env_rel (:'c) (:'ffi) ax env env2 /\
      (LLOOKUP ax n = NONE \/ LLOOKUP ax n = SOME NONE) ==>
      EL n env2 = EL n env -/
theorem env_rel_LLOOKUP_NONE {κ φ : Type} : ∀ ax env env2 n,
    env_rel κ φ ax env env2 ∧ (misc.LLOOKUP ax n = none ∨ misc.LLOOKUP ax n = some none) →
      HOL.EL n env2 = HOL.EL n env := by
  intro ax
  induction ax with
  | nil =>
    rintro env env2 n ⟨h, _⟩
    rw [show env = env2 from h]
  | cons a ax ih =>
    rintro env env2 n ⟨h, hl⟩
    cases n with
    | zero =>
      cases a with
      | some a => simp [LLOOKUP, oEL] at hl
      | none =>
        cases env <;> cases env2 <;> simp only [env_rel] at h
        exact h.1.symm
    | succ n =>
      have hl' : LLOOKUP ax n = none ∨ LLOOKUP ax n = some none := hl
      cases a <;> cases env <;> cases env2 <;> simp only [env_rel] at h <;>
        exact ih _ _ n ⟨h.2, hl'⟩

/- HOL4: !env env2 ax x n.
      env_rel (:'c) (:'ffi) ax env env2 /\
      LLOOKUP ax n = SOME (SOME x) ==>
      v_rel (:'c) (:'ffi) x (EL n env) (EL n env2) (DROP n env) (DROP n env2) -/
theorem env_rel_LOOKUP_SOME {κ φ : Type} : ∀ env env2 ax x n,
    env_rel κ φ ax env env2 ∧ misc.LLOOKUP ax n = some (some x) →
      v_rel κ φ x (HOL.EL n env) (HOL.EL n env2) (env.drop n) (env2.drop n) := by
  intro env env2 ax
  induction ax generalizing env env2 with
  | nil =>
    rintro x n ⟨_, h⟩
    simp [LLOOKUP, oEL] at h
  | cons a ax ih =>
    rintro x n ⟨h, hl⟩
    cases n with
    | zero =>
      cases a with
      | none => simp [LLOOKUP, oEL] at hl
      | some a =>
        simp only [LLOOKUP, oEL, Option.some.injEq] at hl
        subst a
        cases env <;> cases env2 <;> simp only [env_rel] at h
        exact h.1
    | succ n =>
      have hl' : LLOOKUP ax n = some (some x) := hl
      cases a <;> cases env <;> cases env2 <;> simp only [env_rel] at h <;>
        exact ih _ _ x n ⟨h.2, hl'⟩

/- HOL4: !x s r e env2.
      evaluate ([x],env2,s) = (Rerr e,r) /\
      e <> Rabort Rtype_error ==>
      evaluate ([bvl_const$delete_var x],env2,s) = (Rerr e,r) -/
theorem evaluate_delete_var_Rerr_SING {κ φ : Type} : ∀ (x : bvl.exp) (s : bvlSem.state κ φ) r e env2,
    evaluate ([x],env2,s) = (Rerr e,r) ∧ e ≠ Rabort Rtype_error →
      evaluate ([bvl_const.delete_var x],env2,s) = (Rerr e,r) := by
  rintro x s r e env2 ⟨h, he⟩
  cases x
  case Var n =>
    rw [evaluate_def.2.2.1] at h
    split at h
    · cases h
    · cases h; exact absurd rfl he
  all_goals exact h

/- HOL4: !xs s r e env2.
      evaluate (xs,env2,s) = (Rerr e,r) /\
      e <> Rabort Rtype_error ==>
      evaluate (MAP bvl_const$delete_var xs,env2,s) = (Rerr e,r) -/
theorem evaluate_delete_var_Rerr {κ φ : Type} : ∀ xs (s : bvlSem.state κ φ) r e env2,
    evaluate (xs,env2,s) = (Rerr e,r) ∧ e ≠ Rabort Rtype_error →
      evaluate (xs.map bvl_const.delete_var,env2,s) = (Rerr e,r) := by
  intro xs
  induction xs with
  | nil =>
    rintro s r e env2 ⟨h, _⟩
    rw [evaluate_def.1] at h; cases h
  | cons x xs ih =>
    rintro s r e env2 ⟨h, he⟩
    rw [bvlProps.evaluate_CONS] at h
    rw [List.map_cons, bvlProps.evaluate_CONS]
    rcases hx : evaluate ([x],env2,s) with ⟨vs | e', t⟩
    · have hd : ∃ ws, evaluate ([delete_var x],env2,s) = (Rval ws,t) := by
        cases x
        case Var n =>
          rw [evaluate_def.2.2.1] at hx
          split at hx
          · cases hx; exact ⟨_, Aux.M11PartG.eval_const _ _ _⟩
          · cases hx
        all_goals exact ⟨_, hx⟩
      obtain ⟨ws, hd⟩ := hd
      simp only [hx] at h
      simp only [hd]
      rcases hr : evaluate (xs,env2,t) with ⟨us | e', u⟩
      · simp only [hr] at h; cases h
      · simp only [hr] at h; cases h
        rw [ih _ _ _ _ ⟨hr, he⟩]
    · simp only [hx] at h
      cases h
      rw [evaluate_delete_var_Rerr_SING _ _ _ _ _ ⟨hx, he⟩]

/- HOL4: !xs env2 s a r ax env.
      evaluate (xs,env2,s:('c,'ffi) bvlSem$state) = (Rval a,r) /\
      env_rel (:'c) (:'ffi) ax env env2 ==>
      ?b. evaluate (MAP delete_var xs,env2,s) = (Rval b,r) /\
          env_rel (:'c) (:'ffi) (extract_list xs ++ ax) (a ++ env) (b ++ env2) -/
theorem evaluate_delete_var_Rval {κ φ : Type} : ∀ xs env2 (s : bvlSem.state κ φ) a r ax env,
    evaluate (xs,env2,s) = (Rval a,r) ∧ env_rel κ φ ax env env2 →
      ∃ b, evaluate (xs.map bvl_const.delete_var,env2,s) = (Rval b,r) ∧
        env_rel κ φ (bvl_const.extract_list xs ++ ax) (a ++ env) (b ++ env2) := by
  intro xs env2
  induction xs with
  | nil =>
    rintro s a r ax env ⟨h, hr⟩
    rw [evaluate_def.1] at h; cases h
    exact ⟨[], evaluate_def.1 _ _, hr⟩
  | cons x xs ih =>
    rintro s a r ax env ⟨h, hr⟩
    rw [bvlProps.evaluate_CONS] at h
    rcases hx : evaluate ([x],env2,s) with ⟨vs | e', t⟩
    rotate_left
    · simp only [hx] at h; cases h
    obtain ⟨w, rfl⟩ := bvlProps.evaluate_SING _ _ _ _ _ hx
    simp only [hx] at h
    rcases hs : evaluate (xs,env2,t) with ⟨us | e', u⟩
    rotate_left
    · simp only [hs] at h; cases h
    simp only [hs] at h; cases h
    obtain ⟨b, hb, hrel⟩ := ih _ _ _ _ _ ⟨hs, hr⟩
    have hlen : b.length = xs.length := by
      have := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ hb
      simpa using this.symm
    rw [List.map_cons]
    by_cases hv : ∃ n, x = .Var n
    · obtain ⟨n, rfl⟩ := hv
      rw [evaluate_def.2.2.1] at hx
      split at hx
      rotate_left
      · cases hx
      rename_i hn
      cases hx
      refine ⟨Number 0 :: b, ?_, ?_⟩
      · rw [bvlProps.evaluate_CONS]
        simp only [delete_var, Aux.M11PartG.eval_const, hb]; rfl
      · refine ⟨?_, hrel⟩
        show LLOOKUP (Number 0 :: (b ++ env2)) (n + xs.length + 1) = some (EL n env2)
        show LLOOKUP (b ++ env2) (n + xs.length) = _
        rw [← hlen, LLOOKUP, _root_.Aux.oEL_eq, List.getElem?_append_right (by omega),
          show n + b.length - b.length = n by omega, ← _root_.Aux.oEL_eq]
        exact (LLOOKUP_EQ_EL env2 n _).mpr ⟨hn, rfl⟩
    · have hd : delete_var x = x := by
        rw [delete_var_pmatch]; split
        · exact absurd ⟨_, rfl⟩ hv
        · rfl
      refine ⟨w :: b, ?_, ?_⟩
      · rw [hd, bvlProps.evaluate_CONS]; simp only [hx, hb]; rfl
      · have hq : extract x xs = none ∨ ∃ a, extract x xs = some a ∧
            v_rel κ φ a w w (w :: (us ++ env)) (w :: (b ++ env2)) := by
          rw [extract_pmatch]
          split
          · exact absurd ⟨_, rfl⟩ hv
          · right
            refine ⟨_, rfl, rfl, fun env s => ?_⟩
            rw [Aux.M11PartG.eval_op] at hx
            split at hx
            · rename_i i ys vs s1 _
              rw [Aux.M11PartG.eval_const]
              cases vs with
              | nil => cases hx; rfl
              | cons v vs =>
                exfalso
                rcases hl : (v :: vs).reverse with _ | ⟨c, cs⟩
                · simp at hl
                · simp only [REVERSE, hl] at hx
                  cases hx
            · rename_i hh
              exact absurd hx (hh _ _)
          · right
            refine ⟨_, rfl, rfl, fun env s => ?_⟩
            rw [Aux.M11PartG.eval_op, evaluate_def.1] at hx ⊢
            cases hx; rfl
          · exact Or.inl rfl
        show env_rel κ φ (extract x xs :: (extract_list xs ++ ax)) (w :: (us ++ env)) (w :: (b ++ env2))
        rcases hq with hq | ⟨a, hq, hw⟩
        · rw [hq]; exact ⟨rfl, hrel⟩
        · rw [hq]; exact ⟨hw, hrel⟩

/- HOL4: bvlSem$evaluate (xs,env,s) = (Rval [],t) <=> xs = [] /\ s = t -/
theorem evaluate_EQ_NIL {κ φ : Type} : ∀ xs env (s t : bvlSem.state κ φ),
    evaluate (xs,env,s) = (Rval [],t) ↔ xs = [] ∧ s = t := by
  intro xs env s t
  constructor
  · intro h
    have hl := bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ h
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hl
    rw [evaluate_def.1] at h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact evaluate_def.1 _ _

/- HOL4: dest_simple h = SOME y <=> (h = Op (IntOp (Const y)) []) -/
theorem dest_simple_eq : ∀ h y, bvl_const.dest_simple h = some y ↔ h = .Op (.IntOp (.Const y)) [] := by
  intro h y
  rw [bvl_const.dest_simple_pmatch]
  cases h <;> simp <;> split <;> simp_all

/- HOL4: case_op_const exp = SOME x <=>
  (?op x1 n2. x = (op, x1, n2) /\ (exp = Op op [x1; Op (IntOp (Const n2)) []])) -/
theorem case_op_const_eq : ∀ exp x,
    bvl_const.case_op_const exp = some x ↔ ∃ op x1 n2, x = (op,x1,n2) ∧ exp = .Op op [x1, .Op (.IntOp (.Const n2)) []] := by
  intro exp x
  rw [bvl_const.case_op_const_pmatch]
  cases exp <;> simp
  case Op o xs =>
    cases xs <;> try simp
    case cons x1 xs =>
      cases xs <;> try simp
      case cons x2 xs =>
        cases xs <;> try simp
        case nil =>
          cases x2 <;> try simp
          case Op o2 ys =>
            cases o2 <;> try simp
            case IntOp i =>
              cases i <;> try simp
              case Const n =>
                cases ys <;> simp
                case nil =>
                  constructor
                  · intro h
                    subst x
                    exact ⟨o, x1, n, rfl, rfl, rfl, rfl⟩
                  · rintro ⟨op, x1', n2, rfl, rfl, rfl, rfl⟩
                    rfl

/- HOL4: (op', x1', x2') = SmartOp_flip op x1 x2 /\
  evaluate ([Op op [x1; x2]], env, s) = (res, s2) /\
  res ≠ Rerr (Rabort Rtype_error) ==>
  evaluate ([Op op' [x1'; x2']], env, s) = (res, s2) -/
theorem SmartOp_flip_thm {κ φ : Type} : ∀ op op' x1 x1' x2 x2' (env : List bvlSem.v) (s s2 : bvlSem.state κ φ) res,
    (op',x1',x2') = bvl_const.SmartOp_flip op x1 x2 ∧ evaluate ([.Op op [x1,x2]],env,s) = (res,s2) ∧
      res ≠ Rerr (Rabort Rtype_error) → evaluate ([.Op op' [x1',x2']],env,s) = (res,s2) := by
  rintro op op' x1 x1' x2 x2' env s s2 res ⟨h, he⟩
  have hb := Aux.M11PartG.better_flip (κ := κ) (φ := φ) op x1 x2 env s s2 res he
  rw [← h] at hb
  exact hb

/- HOL4: (∀smallop. intop ≠ Smallnum smallop) ⇒
  do_app (IntOp intop) vs s =
    case do_int_app intop vs of
      NONE => Rerr (Rabort Rtype_error)
    | SOME value => Rval (value,s) -/
theorem do_app_IntOp {κ φ : Type} : ∀ intop vs (s : bvlSem.state κ φ),
    (∀ smallop, intop ≠ .Smallnum smallop) →
      bvlSem.do_app (.IntOp intop) vs s = match bvlSem.do_int_app intop vs with | none => Rerr (Rabort Rtype_error) | some value => Rval (value,s) := by
  intro intop vs s h
  cases intop
  case Smallnum o => exact absurd rfl (h o)
  all_goals
    simp only [bvlSem.do_app]
    split <;> rename_i hh <;> rw [hh]

/- HOL4: evaluate ([Op op [x1;x2]],env,s) = (res,s2) /\
  res ≠ Rerr (Rabort Rtype_error) ==>
  evaluate ([SmartOp2 (op,x1,x2)],env,s) = (res,s2) -/
theorem SmartOp2_thm {κ φ : Type} : ∀ op x1 x2 (env : List bvlSem.v) (s s2 : bvlSem.state κ φ) res,
    evaluate ([.Op op [x1,x2]],env,s) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      evaluate ([bvl_const.SmartOp2 (op,x1,x2)],env,s) = (res,s2) :=
  Aux.M11PartG.smart_op2

/- HOL4: evaluate ([Op op [x]],env,s) = (res,s2) /\
  res ≠ Rerr (Rabort Rtype_error) ==>
  evaluate ([SmartOp1 op x],env,s) = (res,s2) -/
theorem SmartOp1_thm {κ φ : Type} : ∀ op x (env : List bvlSem.v) (s s2 : bvlSem.state κ φ) res,
    evaluate ([.Op op [x]],env,s) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      evaluate ([bvl_const.SmartOp1 op x],env,s) = (res,s2) :=
  Aux.M11PartG.smart_op1

/- HOL4: evaluate ([Op op xs],env,s) = (res,s2) /\
    res ≠ Rerr (Rabort Rtype_error) ==>
    evaluate ([SmartOp op xs],env,s) = (res,s2) -/
theorem SmartOp_thm {κ φ : Type} : ∀ op xs (env : List bvlSem.v) (s s2 : bvlSem.state κ φ) res,
    evaluate ([.Op op xs],env,s) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      evaluate ([bvl_const.SmartOp op xs],env,s) = (res,s2) :=
  Aux.M11PartG.smart_op

/- HOL4: !xs env1 (s1:('c,'ffi) bvlSem$state) ax env2 res s2 ys.
      (evaluate (xs,env1,s1) = (res,s2)) /\
      env_rel (:'c) (:'ffi) ax env1 env2 /\
      res <> Rerr (Rabort Rtype_error) ==>
      (evaluate (compile ax xs,env2,s1) = (res,s2)) -/
theorem evaluate_env_rel {α κ φ : Type} : ∀ (xs : List bvl.exp) env1 (s1 : bvlSem.state κ φ) ax env2 res s2 (ys : α),
    evaluate (xs,env1,s1) = (res,s2) ∧ env_rel κ φ ax env1 env2 ∧ res ≠ Rerr (Rabort Rtype_error) →
      evaluate (bvl_const.compile ax xs,env2,s1) = (res,s2) := by
  intro xs env1 s1 ax env2 res s2 _
  have bT (b : Prop) (env : List bvlSem.v) (s t : bvlSem.state κ φ) r
      (h : evaluate ([bvl.Bool b],env,s) = (r,t)) : r = Rval [bvlSem.Boolv b] ∧ t = s := by
    rw [bvlProps.evaluate_Bool] at h; cases h; exact ⟨rfl, rfl⟩
  -- what the environment relation says about one variable
  have look (ax : List (Option bvl.exp)) (e1 e2 : List bvlSem.v) (n : Nat)
      (hr : env_rel κ φ ax e1 e2) (hn : n < e1.length) :
      (LLOOKUP ax n = none ∧ n < e2.length ∧ EL n e2 = EL n e1) ∨
      (LLOOKUP ax n = some none ∧ n < e2.length ∧ EL n e2 = EL n e1) ∨
      (∃ i, LLOOKUP ax n = some (some (.Var i)) ∧ n + i < e2.length ∧ EL (n + i) e2 = EL n e1) ∨
      (∃ op ys, LLOOKUP ax n = some (some (.Op op ys)) ∧ n < e2.length ∧ EL n e2 = EL n e1 ∧
        ∀ (env : List bvlSem.v) (s : bvlSem.state κ φ),
          evaluate ([.Op op ys],env,s) = (Rval [EL n e1],s)) := by
    have hl := env_rel_length _ _ _ hr
    rcases ha : LLOOKUP ax n with _ | (_ | a)
    · exact Or.inl ⟨rfl, by omega, env_rel_LLOOKUP_NONE _ _ _ _ ⟨hr, Or.inl ha⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega, env_rel_LLOOKUP_NONE _ _ _ _ ⟨hr, Or.inr ha⟩⟩)
    · have hv := env_rel_LOOKUP_SOME _ _ _ _ _ ⟨hr, ha⟩
      cases a <;> simp only [v_rel] at hv
      case Var i =>
        refine Or.inr (Or.inr (Or.inl ⟨i, rfl, ?_⟩))
        rw [LLOOKUP, _root_.Aux.oEL_eq, List.getElem?_drop, ← _root_.Aux.oEL_eq] at hv
        obtain ⟨h1, h2⟩ := (LLOOKUP_EQ_EL e2 (n + i) _).mp hv
        exact ⟨h1, h2.symm⟩
      case Op op ys =>
        exact Or.inr (Or.inr (Or.inr ⟨op, ys, rfl, by omega, hv.1.symm, hv.2⟩))
  suffices H : ∀ (xs : List bvl.exp) (env1 : List bvlSem.v) (s1 : bvlSem.state κ φ),
      ∀ ax env2 res s2, evaluate (xs,env1,s1) = (res,s2) ∧ env_rel κ φ ax env1 env2 ∧
        res ≠ Rerr (Rabort Rtype_error) → evaluate (bvl_const.compile ax xs,env2,s1) = (res,s2) from
    H xs env1 s1 ax env2 res s2
  clear ax env2 res s2 xs env1 s1
  intro xs env1 s1
  refine evaluate_ind (fun p => ∀ ax env2 res s2, evaluate p = (res,s2) ∧
    env_rel κ φ ax p.2.1 env2 ∧ res ≠ Rerr (Rabort Rtype_error) →
      evaluate (bvl_const.compile ax p.1,env2,p.2.2) = (res,s2)) ?_ xs env1 s1
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11⟩ := @evaluate_def κ φ
  dsimp only
  simp only [compile_eq.1]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro env s ax env2 res s2 ⟨h, _, _⟩
    rw [compile, e1]; rw [e1] at h; exact h
  · rintro x y xs env s ⟨ih2, ih1⟩ ax env2 res s2 ⟨h, hr, he⟩
    rw [compile, bvlProps.evaluate_CONS]
    rw [bvlProps.evaluate_CONS] at h
    rcases hx : evaluate ([x],env,s) with ⟨vs | e, t⟩
    · rw [ih1 _ _ _ _ ⟨hx, hr, by simp⟩]
      simp only [hx] at h
      rcases hy : evaluate (y :: xs,env,t) with ⟨ws | e, u⟩
      · simp only [hy] at h
        simp only [ih2 _ _ _ ⟨hx, rfl⟩ _ _ _ _ ⟨hy, hr, by simp⟩]; exact h
      · simp only [hy] at h
        cases h
        simp only [ih2 _ _ _ ⟨hx, rfl⟩ _ _ _ _ ⟨hy, hr, he⟩]
    · simp only [hx] at h
      cases h
      rw [ih1 _ _ _ _ ⟨hx, hr, he⟩]
  · rintro n env s ax env2 res s2 ⟨h, hr, he⟩
    rw [e3] at h
    split at h
    · rename_i hn
      rcases look _ _ _ _ hr hn with ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ | ⟨i, ha, h1, h2⟩ | ⟨op, ys, ha, h1, h2, h3⟩
      · rw [compile_sing, ha]; dsimp only; rw [e3, if_pos h1, h2]; exact h
      · rw [compile_sing, ha]; dsimp only; rw [e3, if_pos h1, h2]; exact h
      · rw [compile_sing, ha]; dsimp only; rw [e3, if_pos h1, h2]; exact h
      · rw [compile_sing, ha]; dsimp only; rw [h3]; exact h
    · cases h; exact absurd rfl he
  · rintro x1 x2 x3 env s ⟨ih3, ih2, ih1⟩ ax env2 res s2 ⟨h, hr, he⟩
    rw [e4] at h
    rw [compile_sing]
    rcases hx : evaluate ([x1],env,s) with ⟨vs | e, t⟩
    · simp only [hx] at h
      have hc := ih1 _ _ _ _ ⟨hx, hr, by simp⟩
      split at h
      · rename_i hb
        have h2 := ih2 _ _ _ ⟨hx, rfl, hb⟩ _ _ _ _ ⟨h, hr, he⟩
        split
        · rename_i hq; rw [hq] at hc
          obtain ⟨_, rfl⟩ := bT _ _ _ _ _ hc
          exact h2
        · split
          · rename_i hq; rw [hq] at hc
            obtain ⟨hh, _⟩ := bT _ _ _ _ _ hc
            cases hh
            exact ((bvlProps.Boolv_11 True False).mp hb).mp trivial |>.elim
          · rw [e4, hc]; dsimp only; rw [if_pos hb]; exact h2
      · split at h
        · rename_i hb' hb
          have h3 := ih3 _ _ _ ⟨hx, rfl, hb', hb⟩ _ _ _ _ ⟨h, hr, he⟩
          split
          · rename_i hq; rw [hq] at hc
            obtain ⟨hh, _⟩ := bT _ _ _ _ _ hc
            cases hh
            exact absurd rfl hb'
          · split
            · rename_i hq; rw [hq] at hc
              obtain ⟨_, rfl⟩ := bT _ _ _ _ _ hc
              exact h3
            · rw [e4, hc]; dsimp only; rw [if_neg hb', if_pos hb]; exact h3
        · cases h; exact absurd rfl he
    · simp only [hx] at h
      cases h
      have hc := ih1 _ _ _ _ ⟨hx, hr, he⟩
      split
      · rename_i hq; rw [hq] at hc
        cases (bT _ _ _ _ _ hc).1
      · split
        · rename_i hq; rw [hq] at hc
          cases (bT _ _ _ _ _ hc).1
        · rw [e4, hc]
  · rintro xs x2 env s ⟨ih2, ih1⟩ ax env2 res s2 ⟨h, hr, he⟩
    rw [e5] at h
    rw [compile_sing]
    rw [← compile_eq.2, e5]
    rcases hx : evaluate (xs,env,s) with ⟨vs | e, t⟩
    · simp only [hx] at h
      obtain ⟨b, hb, hr'⟩ := evaluate_delete_var_Rval _ _ _ _ _ _ _
        ⟨ih1 _ _ _ _ ⟨hx, hr, by simp⟩, hr⟩
      rw [hb]
      exact ih2 _ _ _ ⟨hx, rfl⟩ _ _ _ _ ⟨h, hr', he⟩
    · simp only [hx] at h
      cases h
      rw [evaluate_delete_var_Rerr _ _ _ _ _
        ⟨ih1 _ _ _ _ ⟨hx, hr, he⟩, fun hh => he (by rw [hh])⟩]
  · rintro x env s ih ax env2 res s2 ⟨h, hr, he⟩
    rw [e6] at h
    rw [compile_sing, e6]
    rcases hx : evaluate ([x],env,s) with ⟨vs | e, t⟩
    · simp only [hx] at h
      rw [ih _ _ _ _ ⟨hx, hr, by simp⟩]; exact h
    · simp only [hx] at h
      cases h
      rw [ih _ _ _ _ ⟨hx, hr, he⟩]
  · rintro x1 x2 env s ⟨ih2, ih1⟩ ax env2 res s2 ⟨h, hr, he⟩
    rw [e7] at h
    rw [compile_sing, e7]
    rcases hx : evaluate ([x1],env,s) with ⟨vs | (v | a), t⟩
    · simp only [hx] at h
      rw [ih1 _ _ _ _ ⟨hx, hr, by simp⟩]; exact h
    · simp only [hx] at h
      rw [ih1 _ _ _ _ ⟨hx, hr, by simp⟩]
      exact ih2 _ _ _ _ ⟨hx, rfl, rfl⟩ _ _ _ _ ⟨h, ⟨rfl, hr⟩, he⟩
    · simp only [hx] at h
      cases h
      rw [ih1 _ _ _ _ ⟨hx, hr, he⟩]
  · rintro op xs env s ih ax env2 res s2 ⟨h, hr, he⟩
    rw [e8] at h
    rw [compile_sing]
    refine SmartOp_thm _ _ _ _ _ _ ⟨?_, he⟩
    rw [← compile_eq.2, e8]
    rcases hx : evaluate (xs,env,s) with ⟨vs | e, t⟩
    · simp only [hx] at h
      rw [ih _ _ _ _ ⟨hx, hr, by simp⟩]; exact h
    · simp only [hx] at h
      cases h
      rw [ih _ _ _ _ ⟨hx, hr, he⟩]
  · rintro x env s ih ax env2 res s2 ⟨h, hr, he⟩
    rw [e9] at h
    rw [compile_sing, e9]
    split at h
    · rename_i hc; rw [if_pos hc]; exact h
    · rename_i hc; rw [if_neg hc]; exact ih hc _ _ _ _ ⟨h, hr, he⟩
  · rintro loc n env s _ ax env2 res s2 ⟨h, hr, he⟩
    by_cases hn : n < env.length
    · have same (m : Nat) (h1 : m < env2.length) (h2 : EL m env2 = EL n env) :
          evaluate ([.Force loc m],env2,s) = (res,s2) := by
        rw [e10, if_neg (by omega)] at h ⊢
        rw [h2]; exact h
      rcases look _ _ _ _ hr hn with ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ | ⟨i, ha, h1, h2⟩ | ⟨op, ys, ha, h1, h2, h3⟩
      all_goals rw [compile_sing, ha]; exact same _ h1 h2
    · rw [e10, if_pos hn] at h
      cases h; exact absurd rfl he
  · rintro t dest xs env s ⟨_, ih⟩ ax env2 res s2 ⟨h, hr, he⟩
    rw [e11] at h
    rw [compile_sing, ← compile_eq.2, e11]
    rcases hx : evaluate (xs,env,s) with ⟨vs | e, t⟩
    · simp only [hx] at h
      rw [ih _ _ _ _ ⟨hx, hr, by simp⟩]; exact h
    · simp only [hx] at h
      cases h
      rw [ih _ _ _ _ ⟨hx, hr, he⟩]

/- HOL4: !xs s1 env res s2. evaluate (xs,env,s1) = (res,s2) /\ res <> Rerr (Rabort Rtype_error) ==> evaluate (compile [] xs,env,s1) = (res,s2) -/
theorem compile_thm {κ φ : Type} : ∀ xs (s1 : bvlSem.state κ φ) env res s2,
    evaluate (xs,env,s1) = (res,s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      evaluate (bvl_const.compile [] xs,env,s1) = (res,s2) := by
  rintro xs s1 env res s2 ⟨h, he⟩
  exact evaluate_env_rel xs env s1 [] env res s2 () ⟨h, rfl, he⟩

/- HOL4: evaluate ([d],env,s) = (r,t) /\
    r <> Rerr (Rabort Rtype_error) ==>
    evaluate ([bvl_const$compile_exp d],env,s) = (r,t) -/
theorem evaluate_compile_exp {κ φ : Type} : ∀ d (env : List bvlSem.v) (s t : bvlSem.state κ φ) r,
    evaluate ([d],env,s) = (r,t) ∧ r ≠ Rerr (Rabort Rtype_error) →
      evaluate ([bvl_const.compile_exp d],env,s) = (r,t) := by
  intro d env s t r h
  have hc := compile_thm [d] s env r t h
  rwa [compile_eq.1, ← compile_exp_eq] at hc

/- HOL4: ∀x. get_code_labels (bvl_const$delete_var x) = get_code_labels x -/
theorem delete_var_code_labels : ∀ x, bvlProps.get_code_labels (bvl_const.delete_var x) = bvlProps.get_code_labels x := by
  intro x
  cases x <;> simp [bvl_const.delete_var, bvlProps.get_code_labels, closLang.assign_get_code_label,
    bvlProps.Aux.labels] <;> funext n <;> simp [HOL.UNION, HOL.EMPTY]

/- HOL4: ∀x y. dest_simple x = SOME y ⇒ get_code_labels x = {} -/
theorem dest_simple_SOME_code_labels : ∀ (x : bvl.exp) (y : Int), bvl_const.dest_simple x = some y → bvlProps.get_code_labels x = HOL.EMPTY := by
  intro x y h
  rw [dest_simple_eq] at h
  subst x
  funext n
  simp [bvlProps.get_code_labels, bvlProps.Aux.labels, closLang.assign_get_code_label,
    HOL.UNION, HOL.EMPTY]

/- HOL4: get_code_labels (SmartOp2 (op,x1,x2)) =
    closLang$assign_get_code_label op ∪ get_code_labels x1 ∪ get_code_labels x2 -/
theorem SmartOp2_code_labels : ∀ op x1 x2, bvlProps.get_code_labels (bvl_const.SmartOp2 (op,x1,x2)) =
    HOL.UNION (HOL.UNION (closLang.assign_get_code_label op) (bvlProps.get_code_labels x1)) (bvlProps.get_code_labels x2) :=
  Aux.M11PartG.smart_op2_labels

/- HOL4: get_code_labels (SmartOp1 op x) = get_code_labels (Op op [x]) -/
theorem SmartOp1_code_labels : ∀ op x, bvlProps.get_code_labels (bvl_const.SmartOp1 op x) = bvlProps.get_code_labels (.Op op [x]) := by
  intro op x
  cases op <;> simp [bvl_const.SmartOp1, bvl_const.dest_EqualInt, bvl_const.dest_simple,
    bvlProps.get_code_labels, bvlProps.Aux.labels, closLang.assign_get_code_label,
    HOL.UNION, HOL.EMPTY] <;> try (funext n; simp [HOL.UNION, HOL.EMPTY])
  case BlockOp b =>
    cases b <;> try simp [bvl_const.SmartOp1, bvl_const.dest_EqualInt, bvl_const.dest_simple,
      bvlProps.get_code_labels, bvlProps.Aux.labels, closLang.assign_get_code_label,
      HOL.UNION, HOL.EMPTY] <;> funext n <;> simp [HOL.UNION, HOL.EMPTY]
    case EqualConst cp =>
      cases cp <;> simp [bvl_const.SmartOp1, bvl_const.dest_EqualInt, bvl_const.dest_simple,
        bvlProps.get_code_labels, bvlProps.Aux.labels, closLang.assign_get_code_label,
        HOL.UNION, HOL.EMPTY]
      case Int a =>
        cases x <;> simp [bvl_const.SmartOp1, bvl_const.dest_EqualInt, bvl_const.dest_simple,
          bvlProps.get_code_labels, bvlProps.Aux.labels, closLang.assign_get_code_label,
          HOL.UNION, HOL.EMPTY]
        case Op o xs =>
          cases o <;> try simp [bvl_const.SmartOp1, bvl_const.dest_EqualInt, bvl_const.dest_simple,
            bvlProps.get_code_labels, bvlProps.Aux.labels, closLang.assign_get_code_label,
            HOL.UNION, HOL.EMPTY]
          case IntOp i =>
            cases i <;> try simp [bvl_const.SmartOp1, bvl_const.dest_EqualInt, bvl_const.dest_simple,
              bvlProps.get_code_labels, bvlProps.Aux.labels, closLang.assign_get_code_label,
              HOL.UNION, HOL.EMPTY]
            case Const j => cases xs <;> simp [bvl_const.SmartOp1, bvl_const.dest_EqualInt,
              bvl_const.dest_simple, bvlProps.get_code_labels, bvlProps.Aux.labels,
              closLang.assign_get_code_label, bvl.Bool, HOL.UNION, HOL.EMPTY]

/- HOL4: get_code_labels (SmartOp op xs) =
   closLang$assign_get_code_label op ∪ BIGUNION (set (MAP get_code_labels xs)) -/
theorem SmartOp_code_labels : ∀ (op : closLang.op) (xs : List bvl.exp),
    bvlProps.get_code_labels (bvl_const.SmartOp op xs) =
      HOL.UNION (closLang.assign_get_code_label op)
        (HOL.BIGUNION (HOL.LIST_TO_SET (xs.map bvlProps.get_code_labels))) := by
  intro op xs
  rw [Aux.M11PartG.labels_big]
  exact Aux.M11PartG.smart_op_labels op xs

/- HOL4: ∀xs x. MEM (SOME x) (extract_list xs) ⇒ get_code_labels x = {} -/
theorem MEM_extract_list_code_labels : ∀ (xs : List bvl.exp) (x : bvl.exp), List.Mem (some x) (bvl_const.extract_list xs) → bvlProps.get_code_labels x = HOL.EMPTY := by
  intro xs x h
  exact Aux.M11PartG.extract_list_labels h

/- HOL4: ∀x y. BIGUNION (set (MAP get_code_labels (bvl_const$compile x y))) ⊆
         BIGUNION (set (MAP get_code_labels y)) ∪
         BIGUNION (set (MAP (get_code_labels o THE) (FILTER IS_SOME x))) -/
theorem compile_code_labels : ∀ (x : List (Option bvl.exp)) (y : List bvl.exp),
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET ((bvl_const.compile x y).map bvlProps.get_code_labels)))
      (HOL.UNION (HOL.BIGUNION (HOL.LIST_TO_SET (y.map bvlProps.get_code_labels)))
        (HOL.BIGUNION (HOL.LIST_TO_SET ((HOL.FILTER HOL.IS_SOME x).map
          (fun a => bvlProps.get_code_labels (HOL.THE a)))))) := by
  intro x y k h
  rw [Aux.M11PartG.labels_big, compile_eq.2] at h
  rcases Aux.M11PartG.compile_list_labels x y k h with h | ⟨a, ha, hk⟩
  · left; rw [Aux.M11PartG.labels_big]; exact h
  · right
    refine ⟨_, List.mem_map.mpr ⟨some a, ?_, rfl⟩, hk⟩
    clear h
    induction x with
    | nil => cases ha
    | cons b x ih =>
      rw [HOL.FILTER]
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [if_pos (by trivial)]; exact List.mem_cons_self
      · split
        · exact List.mem_cons_of_mem _ (ih ha)
        · exact ih ha

/- HOL4: ∀e. get_code_labels (bvl_const$compile_exp e) ⊆ get_code_labels e -/
theorem compile_exp_code_labels : ∀ e, HOL.SUBSET (bvlProps.get_code_labels (bvl_const.compile_exp e)) (bvlProps.get_code_labels e) := by
  intro e k h
  rw [compile_exp_eq] at h
  rcases Aux.M11PartG.compile_sing_labels [] e k h with h | ⟨a, ha, _⟩
  · exact h
  · cases ha

end bvl_constProof
