import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Aux.M8PartD.EvalClock
import CakeML.Aux.M8PartD.EvalTrace

noncomputable section
open Classical
namespace source_adjust_decsProof
open HOL ast evalSem

/- HOL4: Definition adjust_decs_def:
  adjust_decs g C (eds:eval_decs_state) =
    eds with <| compiler := C; decode_decs := OPTION_MAP g o eds.decode_decs |>
End -/
def adjust_decs (g : List dec → List dec) (C : compiler_fun) (s : eval_decs_state) :=
  {s with compiler := C, decode_decs := fun x => (s.decode_decs x).map g}
/- HOL4: Definition decs_factor_def:
  decs_factor g C (eds:eval_decs_state) ⇔
    ∀a b ds. eds.compiler (a,b,ds) = C (a,b,g ds)
End -/
def decs_factor {α : Type} (g : List dec → α) (C : (Nat × Nat) × semanticPrimitives.v × α → Option (semanticPrimitives.v × mlstring.mlstring × List word64)) (s : eval_decs_state) :=
  ∀ a b ds, s.compiler (a,b,ds) = C (a,b,g ds)
/- HOL4: Definition adjust_es_def:
  adjust_es g C (EvalDecs eds) = EvalDecs (adjust_decs g C eds) ∧
  adjust_es g C (EvalOracle x) = EvalOracle x ∧
  adjust_es g C (EvalRun eds) = EvalRun eds ∧
  adjust_es g C (EvalPending eds) = EvalPending eds
End -/
def adjust_es (g : List dec → List dec) (C : compiler_fun) : eval_state → eval_state
  | EvalDecs s => EvalDecs (adjust_decs g C s)
  | x => x
/- HOL4: Definition decs_factor_es_def:
  decs_factor_es g C NONE = T ∧
  decs_factor_es g C (SOME (EvalDecs eds)) = decs_factor g C eds ∧
  decs_factor_es g C (SOME (EvalOracle x)) = F ∧
  decs_factor_es g C (SOME (EvalRun eds)) = F ∧
  decs_factor_es g C (SOME (EvalPending eds)) = F
End -/
def decs_factor_es {α : Type} (g : List dec → α) (C : (Nat × Nat) × semanticPrimitives.v × α → Option (semanticPrimitives.v × mlstring.mlstring × List word64)) : Option eval_state → Prop
  | none => True
  | some (EvalDecs s) => decs_factor g C s
  | _ => False
/- HOL4: Definition decs_factor_st_def:
  decs_factor_st g C (s:'ffi state) ⇔ decs_factor_es g C s.eval_state
End -/
def decs_factor_st {φ : Type} {α : Type} (g : List dec → α) (C : (Nat × Nat) × semanticPrimitives.v × α → Option (semanticPrimitives.v × mlstring.mlstring × List word64)) (s : state φ) :=
  decs_factor_es g C s.eval_state
/- HOL4: Overload s_adjust[local] =
  “λg C (s:'ffi state). s with eval_state updated_by OPTION_MAP (adjust_es g C)” -/
abbrev s_adjust {φ : Type} (g : List dec → List dec) (C : compiler_fun) (s : state φ) :=
  {s with eval_state := s.eval_state.map (adjust_es g C)}

open semanticPrimitives (Rerr Rabort Rtimeout_error Rtype_error)
open ffi

/- HOL4: decs_factor_es g C es ⇒
  (∀r. es ≠ SOME (EvalRun r)) ∧
  (∀r. OPTION_MAP (adjust_es g C) es ≠ SOME (EvalRun r)) ∧
  (∀r. es ≠ SOME (EvalPending r)) ∧
  (∀r. OPTION_MAP (adjust_es g C) es ≠ SOME (EvalPending r)) -/
theorem decs_factor_es_not_EvalRun :
    ∀ g C es,
    decs_factor_es g C es →
      (∀ r, es ≠ some (EvalRun r)) ∧
      (∀ r, OPTION_MAP (adjust_es g C) es ≠ some (EvalRun r)) ∧
      (∀ r, es ≠ some (EvalPending r)) ∧
      (∀ r, OPTION_MAP (adjust_es g C) es ≠ some (EvalPending r)) := by
  rintro g C (_|(_|_|_|_)) <;> simp [decs_factor_es,OPTION_MAP,adjust_es]

/- HOL4: decs_factor_es g C es ⇒
  do_eval_init vs es (:'a) = NONE ∧
  do_eval_init vs (OPTION_MAP (adjust_es g C) es) (:'a) = NONE ∧
  do_eval_fail vs es = NONE ∧
  do_eval_fail vs (OPTION_MAP (adjust_es g C) es) = NONE ∧
  eval_result es x = x ∧
  eval_result (OPTION_MAP (adjust_es g C) es) x = x -/
theorem decs_factor_es_do_eval_init {α : Type} [Nonempty α] :
    ∀ g C es vs x,
    decs_factor_es g C es →
      do_eval_init vs es (itself.the_value : itself α) = none ∧
      do_eval_init vs (OPTION_MAP (adjust_es g C) es) (itself.the_value : itself α) = none ∧
      do_eval_fail vs es = none ∧
      do_eval_fail vs (OPTION_MAP (adjust_es g C) es) = none ∧
      eval_result es x = x ∧
      eval_result (OPTION_MAP (adjust_es g C) es) x = x := by
  rintro g C (_|(_|_|_|_)) vs x <;> simp [decs_factor_es,OPTION_MAP,adjust_es,do_eval_init,do_eval_fail,eval_result]

/- HOL4: ∀f C g.
    (∀a b ds. f (a,b,ds) = C (a,b,g ds)) ⇒
    ∀id st decs x.
      compiler_agrees C (id,st,g decs) x = compiler_agrees f (id,st,decs) x -/
theorem compiler_agrees_factor :
    ∀ (f C : compiler_fun) (g : List dec → List dec),
        (∀ a b ds, f (a,b,ds) = C (a,b,g ds)) →
        ∀ id st decs x,
          compiler_agrees C (id,st,g decs) x = compiler_agrees f (id,st,decs) x := by
  intro f C g h id st ds x; unfold compiler_agrees; rw [h]

/- HOL4: decs_factor_es g C es ⇒
  do_eval vs (OPTION_MAP (adjust_es g C) es) =
  OPTION_MAP (λ(env,decs,es). (env, g decs, OPTION_MAP (adjust_es g C) es))
    (do_eval vs es) -/
theorem do_eval_adjust_decs :
    ∀ g C es vs,
    decs_factor_es g C es →
      do_eval vs (OPTION_MAP (adjust_es g C) es) =
      OPTION_MAP (fun (env,decs,es) => (env, g decs, OPTION_MAP (adjust_es g C) es))
        (do_eval vs es) := by
  rintro g C (_|(_|_|_|_)) vs h <;> simp [decs_factor_es] at h <;> try rfl
  rename_i s
  simp only [OPTION_MAP,adjust_es,do_eval,adjust_decs]
  split <;> try rfl
  rename_i env i st dv st2 b w _
  simp only [Option.some.injEq,eval_state.EvalDecs.injEq] at *
  subst_vars
  cases he : s.decode_decs dv <;> simp [he,compiler_agrees_factor s.compiler C g h,OPTION_MAP,adjust_es,adjust_decs,add_decs_generation]
  split <;> rfl
  all_goals repeat' first | rfl | contradiction | split
  all_goals grind

/- HOL4: do_eval vs es = SOME (env,decs,es') ∧ decs_factor_es g C es ⇒
  decs_factor_es g C es' -/
theorem do_eval_decs_factor {α : Type} [Nonempty α] :
    ∀ vs es env decs es' (g : List dec → α) C,
    do_eval vs es = some (env,decs,es') ∧ decs_factor_es g C es →
      decs_factor_es g C es' := by
  rintro vs (_|(_|_|_|_)) env ds es g C ⟨h,hf⟩ <;> simp [decs_factor_es] at hf
  all_goals unfold do_eval at h; repeat' split at h
  all_goals simp only [Option.some.injEq,eval_state.EvalDecs.injEq,reduceCtorEq] at *
  all_goals try contradiction
  all_goals subst_vars; obtain ⟨_,_,rfl⟩ := h; exact hf

/- HOL4: declare_env (OPTION_MAP (adjust_es g C) es) env =
  OPTION_MAP (λ(x,es'). (x, OPTION_MAP (adjust_es g C) es')) (declare_env es env) -/
theorem declare_env_adjust_decs :
    ∀ g C es env,
    declare_env (OPTION_MAP (adjust_es g C) es) env =
      OPTION_MAP (fun (x,es') => (x, OPTION_MAP (adjust_es g C) es')) (declare_env es env) := by
  rintro g C (_|(_|_|_|_)) env <;> try rfl
  simp [OPTION_MAP,declare_env,adjust_es]; split <;> rfl

/- HOL4: reset_env_generation (OPTION_MAP (adjust_es g C) p)
    (OPTION_MAP (adjust_es g C) c) =
  OPTION_MAP (adjust_es g C) (reset_env_generation p c) -/
theorem reset_env_generation_adjust_decs :
    ∀ g C p c,
    reset_env_generation (OPTION_MAP (adjust_es g C) p)
        (OPTION_MAP (adjust_es g C) c) =
      OPTION_MAP (adjust_es g C) (reset_env_generation p c) := by
  rintro g C (_|(_|_|_|_)) (_|(_|_|_|_)) <;> rfl

/- HOL4: decs_factor_es g C c ⇒
  decs_factor_es g C (reset_env_generation p c) -/
theorem decs_factor_reset_env_generation {α : Type} [Nonempty α] :
    ∀ (g : List dec → α) C c p,
    decs_factor_es g C c →
      decs_factor_es g C (reset_env_generation p c) := by
  rintro g C (_|(_|_|_|_)) (_|(_|_|_|_)) h <;> first | exact h | contradiction

/- HOL4: declare_env es env = SOME (x,es2) ∧
  decs_factor_es g C es ⇒
  decs_factor_es g C es2 -/
theorem decs_factor_declare_env {α : Type} [Nonempty α] :
    ∀ es env x es2 (g : List dec → α) C,
    declare_env es env = some (x,es2) ∧
      decs_factor_es g C es →
      decs_factor_es g C es2 := by
  rintro (_|(_|_|_|_)) env x es g C ⟨h,hf⟩ <;> simp [decs_factor_es] at hf
  all_goals cases h <;> exact hf

/- HOL4: (s:'ffi state) with clock := s.clock = s -/
theorem with_clock_same {φ : Type} [Nonempty φ] :
    ∀ (s : state φ),
    { s with clock := s.clock } = s := by
  intro s; rfl

/- HOL4: (evaluate (s:'ffi state) env es = (s1,r) ⇒
   ∀extra. r ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate (s with clock := s.clock + extra) env es =
       (s1 with clock := s1.clock + extra,r)) ∧
  (evaluate_match (s:'ffi state) env v pes err_v = (s1,r) ⇒
   ∀extra. r ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate_match (s with clock := s.clock + extra) env v pes err_v =
       (s1 with clock := s1.clock + extra,r)) ∧
  (evaluate_decs (s:'ffi state) env ds = (s1,res) ⇒
   ∀extra. res ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate_decs (s with clock := s.clock + extra) env ds =
       (s1 with clock := s1.clock + extra,res)) -/
theorem lift_clock {φ : Type} [Nonempty φ] :
    ∀ (s : state φ) env es s1 r v pes err_v ds res,
    (evaluate s env es = (s1,r) →
       ∀ extra, r ≠ Rerr (Rabort Rtimeout_error) →
         evaluate ({ s with clock := s.clock + extra }) env es =
           ({ s1 with clock := s1.clock + extra },r)) ∧
      (evaluate_match s env v pes err_v = (s1,r) →
       ∀ extra, r ≠ Rerr (Rabort Rtimeout_error) →
         evaluate_match ({ s with clock := s.clock + extra }) env v pes err_v =
           ({ s1 with clock := s1.clock + extra },r)) ∧
      (evaluate_decs s env ds = (s1,res) →
       ∀ extra, res ≠ Rerr (Rabort Rtimeout_error) →
         evaluate_decs ({ s with clock := s.clock + extra }) env ds =
           ({ s1 with clock := s1.clock + extra },res)) := by
  intro s env es s1 r v pes err_v ds res
  refine ⟨?_,?_,?_⟩
  · intro h extra hn
    have eq := Aux.M8PartD.eval_addc.1 s env es (by rw [h]; exact hn) extra
    rw [h] at eq
    exact eq
  · intro h extra hn
    have eq := Aux.M8PartD.eval_addc.2.1 s env v pes err_v (by rw [h]; exact hn) extra
    rw [h] at eq
    exact eq
  · intro h extra hn
    have eq := Aux.M8PartD.eval_addc.2.2 s env ds (by rw [h]; exact hn) extra
    rw [h] at eq
    exact eq

end source_adjust_decsProof
namespace Aux.M8PartD
open HOL misc ast «namespace» ffi fpSem mlstring evalSem source_adjust_decsProof
open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation
open evaluate (list_result)

/-- The adjusted state with `k` extra clock. -/
def adj {φ : Type} (g : List dec → List dec) (C : compiler_fun) (s : evalSem.state φ) (k : Nat) :
    evalSem.state φ := s_adjust g C (addc s k)

theorem adj_add {φ : Type} (g : List dec → List dec) (C : compiler_fun)
    (s : evalSem.state φ) (i k : Nat) : adj g C s (i + k) = addc (adj g C s i) k := by
  simp only [adj, addc, Nat.add_assoc]

theorem adj_dec {φ : Type} (g : List dec → List dec) (C : compiler_fun)
    (s : evalSem.state φ) (k : Nat) (h : s.clock ≠ 0) :
    dec_clock (adj g C s k) = adj g C (dec_clock s) k := by
  have e : s.clock + k - 1 = s.clock - 1 + k := by omega
  simp only [dec_clock, addc, adj, e]

theorem adj_clock {φ : Type} (g : List dec → List dec) (C : compiler_fun)
    (s : evalSem.state φ) (k : Nat) (h : s.clock ≠ 0) : ¬ (adj g C s k).clock = 0 := by
  simp only [adj, addc]; omega

theorem adj_lift {φ : Type} [Nonempty φ] (g : List dec → List dec) (C : compiler_fun)
    {s s' : evalSem.state φ} {env : sem_env v} {es : List exp} {i : Nat} {r}
    (h : evaluate (adj g C s i) env es = (adj g C s' 0, r)) (hr : r ≠ Rerr (Rabort Rtimeout_error)) (k : Nat) :
    evaluate (adj g C s (i + k)) env es = (adj g C s' k, r) := by
  have := eval_addc.1 (adj g C s i) env es (by rw [h]; exact hr) k
  rw [adj_add, this, h]
  rfl

theorem adj_lift_decs {φ : Type} [Nonempty φ] (g : List dec → List dec) (C : compiler_fun)
    {s s' : evalSem.state φ} {env : sem_env v} {ds : List dec} {i : Nat} {r}
    (h : evaluate_decs (adj g C s i) env ds = (adj g C s' 0, r)) (hr : r ≠ Rerr (Rabort Rtimeout_error)) (k : Nat) :
    evaluate_decs (adj g C s (i + k)) env ds = (adj g C s' k, r) := by
  have := eval_addc.2.2 (adj g C s i) env ds (by rw [h]; exact hr) k
  rw [adj_add, this, h]
  rfl

theorem adj_eval_res {φ : Type} (g : List dec → List dec) (C : compiler_fun)
    (vs : List v) (s : evalSem.state φ) (hf : decs_factor_es g C s.eval_state) :
    (do_eval_res vs s).2 = Rerr (Rabort Rtype_error) ∨
    ∃ env ds es1, do_eval_res vs s =
        ({ s with eval_state := es1, ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle }, Rval (env, ds)) ∧
      decs_factor_es g C es1 ∧
      ∀ k, do_eval_res vs (adj g C s k) =
        (adj g C { s with eval_state := es1, ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle } k,
          Rval (env, g ds)) := by
  have a := do_eval_adjust_decs g C s.eval_state vs hf
  rcases hd : do_eval vs s.eval_state with _ | ⟨env, ds, es1⟩
  · left
    unfold do_eval_res
    simp only [hd]
    have := (decs_factor_es_not_EvalRun g C _ hf).1
    split
    · exact absurd (by assumption) (this _)
    · rfl
  · right
    refine ⟨env, ds, es1, ?_, do_eval_decs_factor _ _ _ _ _ g C ⟨hd, hf⟩, ?_⟩
    · unfold do_eval_res; simp only [hd]
    · intro k
      rw [hd] at a
      unfold do_eval_res
      simp only [show (adj g C s k).eval_state = OPTION_MAP (adjust_es g C) s.eval_state from rfl, a]
      rfl

set_option maxHeartbeats 4000000 in
theorem adjust_sim {φ : Type} [Nonempty φ] (g : List dec → List dec) (C : compiler_fun)
    (hg : ∀ (s : evalSem.state φ) env ds s' res,
        evaluate_decs s env ds = (s', res) ∧ res ≠ Rerr (Rabort Rtype_error) →
          ∃ ck, evaluate_decs ({ s with clock := s.clock + ck }) env (g ds) = (s', res)) :
    (∀ (st : evalSem.state φ) (env : sem_env v) es,
      decs_factor_st g C st → (evaluate st env es).2 ≠ Rerr (Rabort Rtype_error) →
      decs_factor_st g C (evaluate st env es).1 ∧
      ∃ ck, evaluate (adj g C st ck) env es = (adj g C (evaluate st env es).1 0, (evaluate st env es).2)) ∧
    (∀ (st : evalSem.state φ) (env : sem_env v) x pes err,
      decs_factor_st g C st → (evaluate_match st env x pes err).2 ≠ Rerr (Rabort Rtype_error) →
      decs_factor_st g C (evaluate_match st env x pes err).1 ∧
      ∃ ck, evaluate_match (adj g C st ck) env x pes err =
        (adj g C (evaluate_match st env x pes err).1 0, (evaluate_match st env x pes err).2)) ∧
    (∀ (st : evalSem.state φ) (env : sem_env v) ds,
      decs_factor_st g C st → (evaluate_decs st env ds).2 ≠ Rerr (Rabort Rtype_error) →
      decs_factor_st g C (evaluate_decs st env ds).1 ∧
      ∃ ck, evaluate_decs (adj g C st ck) env ds =
        (adj g C (evaluate_decs st env ds).1 0, (evaluate_decs st env ds).2)) := by
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20⟩ :=
    @evalSem.evaluate_def φ _
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩ := @evalSem.evaluate_decs_def φ _
  have hrefs : ∀ (s : evalSem.state φ) k, (adj g C s k).refs = s.refs := fun _ _ => rfl
  have hffi : ∀ (s : evalSem.state φ) k, (adj g C s k).ffi = s.ffi := fun _ _ => rfl
  have hptr : ∀ (s : evalSem.state φ) k, (adj g C s k).ptr_eq_oracle = s.ptr_eq_oracle := fun _ _ => rfl
  have hes : ∀ (s : evalSem.state φ) k, (adj g C s k).eval_state = OPTION_MAP (adjust_es g C) s.eval_state :=
    fun _ _ => rfl
  apply full_evaluate_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro st env hf _; simp only [c1]; exact ⟨hf, 0, rfl⟩
  · intro st env e1 e2 es ⟨i2, i1⟩ hf hn
    have i1 := i1 hf
    simp only [c2] at hn ⊢
    rcases he : evaluate st env [e1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      have i2 := i2 _ _ _ ⟨he, rfl⟩ f1
      rcases he2 : evaluate st1 env (e2 :: es) with ⟨st2, v2 | er⟩ <;> simp only [he2] at i2 hn ⊢
      · obtain ⟨f2, k2, h2⟩ := i2 (by simp)
        exact ⟨f2, k1 + k2, by rw [adj_lift g C h1 (by simp)]; simp only [h2]⟩
      · obtain ⟨f2, k2, h2⟩ := i2 hn
        exact ⟨f2, k1 + k2, by rw [adj_lift g C h1 (by simp)]; simp only [h2]⟩
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env l hf _; simp only [c3]; exact ⟨hf, 0, rfl⟩
  · intro st env e i1 hf hn
    have i1 := i1 hf
    simp only [c4] at hn ⊢
    rcases he : evaluate st env [e] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      exact ⟨f1, k1, by rw [h1]⟩
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env e pes ⟨i2, i1⟩ hf hn
    have i1 := i1 hf
    simp only [c5] at hn ⊢
    rcases he : evaluate st env [e] with ⟨st1, v1 | (x | a)⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      exact ⟨f1, k1, by rw [h1]⟩
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      by_cases hc : can_pmatch_all env.c st1.refs (MAP Prod.fst pes) x
      · simp only [hc, if_true] at hn ⊢
        obtain ⟨f2, k2, h2⟩ := i2 _ _ _ _ ⟨he, rfl, rfl, hc⟩ f1 hn
        exact ⟨f2, k1 + k2, by
          rw [adj_lift g C h1 (by simp)]; simp only [hrefs, hc, if_true, h2]⟩
      · simp [hc] at hn
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env cn es i1 hf hn
    simp only [c6] at hn ⊢
    by_cases hc : do_con_check env.c cn (LENGTH es)
    · have i1 := i1 hc hf
      simp only [hc, if_true] at hn ⊢
      rcases he : evaluate st env (REVERSE es) with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
      · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
        rcases hb : build_conv env.c cn (REVERSE v1) with _ | x <;> simp only [hb] at hn ⊢
        · simp at hn
        · exact ⟨f1, k1, by rw [h1]; simp only [hb]⟩
      · obtain ⟨f1, k1, h1⟩ := i1 hn
        exact ⟨f1, k1, by rw [h1]⟩
    · simp [hc] at hn
  · intro st env n hf hn
    simp only [c7] at hn ⊢
    rcases hb : nsLookup env.v n with _ | x <;> simp only [hb] at hn ⊢
    · simp at hn
    · exact ⟨hf, 0, rfl⟩
  · intro st env x e hf _; simp only [c8]; exact ⟨hf, 0, rfl⟩
  · intro st env op es ⟨i2, i3, i4, i1⟩ hf hn
    have i1 := i1 hf
    simp only [c9] at hn ⊢
    rcases he : evaluate st env (REVERSE es) with ⟨st1, vs | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      have hl := adj_lift g C h1 (by simp)
      by_cases o1 : op = Opapp
      · simp only [o1, if_true] at hn ⊢
        rcases ha : do_opapp (REVERSE vs) with _ | ⟨env', e⟩ <;> simp only [ha] at hn ⊢
        · simp at hn
        by_cases hc : st1.clock = 0
        · simp only [hc, if_true] at hn ⊢
          exact ⟨f1, k1, by
            rw [h1]; simp only [ha, show (adj g C st1 0).clock = st1.clock from rfl, hc, if_true]⟩
        · simp only [hc, if_false] at hn ⊢
          obtain ⟨f2, k2, h2⟩ := i2 _ _ _ _ _ _ ⟨he, rfl, o1, ha, rfl, hc⟩ f1 hn
          exact ⟨f2, k1 + k2, by
            rw [hl]; simp only [ha, adj_clock g C _ _ hc, if_false, adj_dec g C _ _ hc, h2]⟩
      simp only [o1, if_false] at hn ⊢
      by_cases o2 : op = ThunkOp ForceThunk
      · simp only [o2, if_true] at hn ⊢
        rcases ht : dest_thunk (REVERSE vs) st1.refs with _ | _ | ⟨m, x⟩ <;>
          simp only [ht] at hn ⊢
        · simp at hn
        · simp at hn
        cases m <;> simp only at hn ⊢
        · exact ⟨f1, k1, by rw [h1]; simp only [hrefs, ht]⟩
        rcases ha : do_opapp [x, Conv none []] with _ | ⟨env', e⟩ <;> simp only [ha] at hn ⊢
        · simp at hn
        by_cases hc : st1.clock = 0
        · simp only [hc, if_true] at hn ⊢
          exact ⟨f1, k1, by
            rw [h1]
            simp only [hrefs, ht, ha, show (adj g C st1 0).clock = st1.clock from rfl, hc, if_true]⟩
        · simp only [hc, if_false] at hn ⊢
          have i4 := i4 _ _ _ _ _ _ _ _ ⟨he, rfl, o1, o2, ht, rfl, ha, rfl, hc⟩ f1
          rcases he2 : evaluate (dec_clock st1) env' [e] with ⟨st2, v2 | er⟩ <;>
            simp only [he2] at i4 hn ⊢
          · obtain ⟨f2, k2, h2⟩ := i4 (by simp)
            rcases hu : update_thunk (REVERSE vs) st2.refs v2 with _ | rf <;> simp only [hu] at hn ⊢
            · simp at hn
            · refine ⟨f2, k1 + k2, ?_⟩
              rw [hl]
              simp only [hrefs, ht, ha, adj_clock g C _ _ hc, if_false, adj_dec g C _ _ hc, h2, hu]
              rfl
          · obtain ⟨f2, k2, h2⟩ := i4 hn
            refine ⟨f2, k1 + k2, ?_⟩
            rw [hl]
            simp only [hrefs, ht, ha, adj_clock g C _ _ hc, if_false, adj_dec g C _ _ hc, h2]
      simp only [o2, if_false] at hn ⊢
      by_cases o3 : op = Eval
      · simp only [o3, if_true] at hn ⊢
        obtain ⟨n1, n2, n3, n4, _, _⟩ :=
          decs_factor_es_do_eval_init (α := φ) g C st1.eval_state (REVERSE vs) (Conv none []) f1
        have n5 : ∀ x, eval_result st1.eval_state x = x := fun x =>
          (decs_factor_es_do_eval_init (α := φ) g C st1.eval_state (REVERSE vs) x f1).2.2.2.2.1
        have n6 : ∀ x, eval_result (OPTION_MAP (adjust_es g C) st1.eval_state) x = x := fun x =>
          (decs_factor_es_do_eval_init (α := φ) g C st1.eval_state (REVERSE vs) x f1).2.2.2.2.2
        simp only [n1, n3] at hn ⊢
        rcases adj_eval_res g C (REVERSE vs) st1 f1 with hbad | ⟨env1, ds, es1, q1, q2, q3⟩
        · exfalso
          rcases hd : do_eval_res (REVERSE vs) st1 with ⟨st2, r⟩
          rw [hd] at hbad
          simp only at hbad
          subst hbad
          simp [hd] at hn
        · generalize hst2 : ({ st1 with eval_state := es1, ptr_eq_oracle := shift_seq 1 st1.ptr_eq_oracle } :
            evalSem.state φ) = st2 at q1 q3
          have f2 : decs_factor_st g C st2 := by rw [← hst2]; exact q2
          simp only [q1] at hn ⊢
          by_cases hc : st2.clock = 0
          · simp only [hc, if_true] at hn ⊢
            refine ⟨f2, k1, ?_⟩
            rw [h1]
            simp only [hes, n2, n4, q3, show (adj g C st2 0).clock = st2.clock from rfl, hc, if_true]
          · simp only [hc, if_false] at hn ⊢
            have i3 := i3 _ _ _ _ _ _ _ _ ⟨he, rfl, o1, o2, o3, n1, n3, q1, rfl, rfl, hc⟩ f2
            have fin : ∀ st3 r, r ≠ Rerr (Rabort Rtype_error) → ∀ k2,
                evaluate_decs (adj g C (dec_clock st2) k2) env1 ds = (adj g C st3 0, r) →
                ∃ k3, evaluate_decs (adj g C (dec_clock st2) k3) env1 (g ds) = (adj g C st3 0, r) := by
              intro st3 r hr k2 hk
              obtain ⟨k3, h3⟩ := hg _ _ _ _ _ ⟨hk, hr⟩
              exact ⟨k2 + k3, by rw [adj_add]; exact h3⟩
            rcases he2 : evaluate_decs (dec_clock st2) env1 ds with ⟨st3, v2 | (x | a)⟩ <;>
              simp only [he2] at i3 hn ⊢
            · obtain ⟨f3, k2, h2⟩ := i3 (by simp)
              obtain ⟨k3, h3⟩ := fin _ _ (by simp) _ h2
              have hde := declare_env_adjust_decs g C st3.eval_state (extend_dec_env v2 env1)
              rcases hd : declare_env st3.eval_state (extend_dec_env v2 env1) with _ | ⟨y, es2⟩ <;>
                simp only [hd] at hn hde ⊢
              · simp at hn
              · refine ⟨decs_factor_reset_env_generation g C _ _ (decs_factor_declare_env _ _ _ _ g C ⟨hd, f3⟩),
                  k1 + k3, ?_⟩
                rw [hl]
                simp only [hes, n2, n4, q3, adj_clock g C _ _ hc, if_false, adj_dec g C _ _ hc, h3, hde, n5, n6]
                simp only [show ∀ (f : v × Option eval_state → v × Option eval_state) x,
                  OPTION_MAP f (some x) = some (f x) from fun _ _ => rfl, reset_env_generation_adjust_decs]
                rfl
            · obtain ⟨f3, k2, h2⟩ := i3 (by simp)
              obtain ⟨k3, h3⟩ := fin _ _ (by simp) _ h2
              refine ⟨decs_factor_reset_env_generation g C _ _ f3, k1 + k3, ?_⟩
              rw [hl]
              simp only [hes, n2, n4, q3, adj_clock g C _ _ hc, if_false, adj_dec g C _ _ hc, h3]
              simp only [hes, reset_env_generation_adjust_decs]
              rfl
            · obtain ⟨f3, k2, h2⟩ := i3 (by simpa using hn)
              obtain ⟨k3, h3⟩ := fin _ _ (by simpa using hn) _ h2
              refine ⟨f3, k1 + k3, ?_⟩
              rw [hl]
              simp only [hes, n2, n4, q3, adj_clock g C _ _ hc, if_false, adj_dec g C _ _ hc, h3]
      simp only [o3, if_false] at hn ⊢
      by_cases o4 : op = PtrEq
      · simp only [o4, if_true] at hn ⊢
        rcases hr : REVERSE vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp only [hr] at hn ⊢
        · simp at hn
        · simp at hn
        · rcases hq : do_eq a b with _ | _ <;> simp only [hq] at hn ⊢
          · refine ⟨f1, k1, ?_⟩
            rw [h1]; simp only [hptr, hr, hq]; rfl
          · simp at hn
        · simp at hn
      simp only [o4, if_false] at hn ⊢
      rcases hq : do_app (st1.refs, st1.ffi) op (REVERSE vs) with _ | ⟨⟨rf, ff⟩, r⟩ <;>
        simp only [hq] at hn ⊢
      · simp at hn
      · refine ⟨f1, k1, ?_⟩
        rw [h1]; simp only [hrefs, hffi, hq]; rfl
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env lop e1 e2 ⟨i2, i1⟩ hf hn
    have i1 := i1 hf
    simp only [c10] at hn ⊢
    rcases he : evaluate st env [e1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      rcases hl : do_log lop (HD v1) e2 with _ | ⟨e⟩ | ⟨x⟩ <;> simp only [hl] at hn ⊢
      · simp at hn
      · obtain ⟨f2, k2, h2⟩ := i2 _ _ _ _ _ ⟨he, rfl, hl, rfl⟩ f1 hn
        exact ⟨f2, k1 + k2, by rw [adj_lift g C h1 (by simp)]; simp only [hl, h2]⟩
      · exact ⟨f1, k1, by rw [h1]; simp only [hl]⟩
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env e1 e2 e3 ⟨i2, i1⟩ hf hn
    have i1 := i1 hf
    simp only [c11] at hn ⊢
    rcases he : evaluate st env [e1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      rcases hl : do_if (HD v1) e2 e3 with _ | e <;> simp only [hl] at hn ⊢
      · simp at hn
      · obtain ⟨f2, k2, h2⟩ := i2 _ _ _ _ ⟨he, rfl, hl⟩ f1 hn
        exact ⟨f2, k1 + k2, by rw [adj_lift g C h1 (by simp)]; simp only [hl, h2]⟩
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env e pes ⟨i2, i1⟩ hf hn
    have i1 := i1 hf
    simp only [c12] at hn ⊢
    rcases he : evaluate st env [e] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      by_cases hc : can_pmatch_all env.c st1.refs (MAP Prod.fst pes) (HD v1)
      · simp only [hc, if_true] at hn ⊢
        obtain ⟨f2, k2, h2⟩ := i2 _ _ _ ⟨he, rfl, hc⟩ f1 hn
        exact ⟨f2, k1 + k2, by
          rw [adj_lift g C h1 (by simp)]; simp only [hrefs, hc, if_true, h2]⟩
      · simp [hc] at hn
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env xo e1 e2 ⟨i2, i1⟩ hf hn
    have i1 := i1 hf
    simp only [c13] at hn ⊢
    rcases he : evaluate st env [e1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      obtain ⟨f2, k2, h2⟩ := i2 _ _ _ ⟨he, rfl⟩ f1 hn
      exact ⟨f2, k1 + k2, by rw [adj_lift g C h1 (by simp)]; simp only [h2]⟩
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env funs e i1 hf hn
    simp only [c14] at hn ⊢
    by_cases hc : ALL_DISTINCT (MAP (fun (x,_,_) => x) funs)
    · simp only [hc, if_true] at hn ⊢
      exact i1 hc hf hn
    · simp [hc] at hn
  · intro st env e t i1 hf hn
    simp only [c15] at hn ⊢; exact i1 hf hn
  · intro st env e l i1 hf hn
    simp only [c16] at hn ⊢; exact i1 hf hn
  · intro st env path e i1 hf hn
    simp only [c17] at hn ⊢
    rcases ho : open_dec_env path env with _ | o <;> simp only [ho] at hn ⊢
    · simp at hn
    · exact i1 _ ho hf hn
  · intro st env e sa i1 hf hn
    have i1 := i1 hf
    simp only [c18] at hn ⊢
    rcases he : evaluate st env [e] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      by_cases hc : check_shape env.c sa (HD v1)
      · simp only [hc, if_true] at hn ⊢
        exact ⟨f1, k1, by rw [h1]; simp only [hc, if_true]⟩
      · simp [hc] at hn
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env x err hf _; simp only [c19]; exact ⟨hf, 0, rfl⟩
  · intro st env x p e pes err ⟨i1, i2⟩ hf hn
    simp only [c20, hrefs] at hn ⊢
    by_cases hc : ALL_DISTINCT (pat_bindings p)
    · simp only [hc, if_true] at hn ⊢
      rcases hp : pmatch env.c st.refs p x [] with _ | _ | m <;> simp only [hp] at hn ⊢
      · exact i2 ⟨hc, hp⟩ hf hn
      · simp at hn
      · exact i1 _ ⟨hc, hp⟩ hf hn
    · simp [hc] at hn
  · intro st env hf _; simp only [d1]; exact ⟨hf, 0, rfl⟩
  · intro st env x1 x2 ds ⟨i2, i1⟩ hf hn
    have i1 := i1 hf
    simp only [d2] at hn ⊢
    rcases he : evaluate_decs st env [x1] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      obtain ⟨f2, k2, h2⟩ := i2 _ _ _ ⟨he, rfl⟩ f1 (by
        intro q; rw [q] at hn; exact hn rfl)
      exact ⟨f2, k1 + k2, by rw [adj_lift_decs g C h1 (by simp)]; simp only [h2]⟩
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩
  · intro st env locs p e i1 hf hn
    simp only [d3] at hn ⊢
    by_cases hc : ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e
    · have i1 := i1 hc hf
      simp only [hc, and_self, if_true] at hn ⊢
      rcases he : evaluate st env [e] with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
      · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
        exact ⟨f1, k1, by rw [h1]; rfl⟩
      · obtain ⟨f1, k1, h1⟩ := i1 (by simpa using hn)
        exact ⟨f1, k1, by rw [h1]⟩
    · simp [hc] at hn
  · intro st env locs funs hf _; simp only [d4]; exact ⟨hf, 0, rfl⟩
  · intro st env locs tds hf hn
    simp only [d5] at hn ⊢
    by_cases hc : EVERY check_dup_ctors tds
    · simp only [hc, if_true]; exact ⟨hf, 0, rfl⟩
    · simp [hc] at hn
  · intro st env locs tvs tn t hf _; simp only [d6]; exact ⟨hf, 0, rfl⟩
  · intro st env n hf hn
    have hde := declare_env_adjust_decs g C st.eval_state env
    simp only [d7, hes, hde] at hn ⊢
    rcases hd : declare_env st.eval_state env with _ | ⟨y, es2⟩ <;> simp only [hd] at hn ⊢
    · simp at hn
    · exact ⟨decs_factor_declare_env _ _ _ _ g C ⟨hd, hf⟩, 0, rfl⟩
  · intro st env locs cn ts hf _; simp only [d8]; exact ⟨hf, 0, rfl⟩
  · intro st env locs path hf hn
    simp only [d9] at hn ⊢
    rcases ho : open_dec_env path env with _ | o <;> simp only [ho] at hn ⊢
    · simp at hn
    · exact ⟨hf, 0, rfl⟩
  · intro st env mn ds i1 hf hn
    simp only [d10] at hn ⊢
    obtain ⟨f1, k1, h1⟩ := i1 hf (by
      intro q; rw [q] at hn; exact hn rfl)
    exact ⟨f1, k1, by rw [h1]⟩
  · intro st env lds ds ⟨i2, i1⟩ hf hn
    have i1 := i1 hf
    simp only [d11] at hn ⊢
    rcases he : evaluate_decs st env lds with ⟨st1, v1 | er⟩ <;> simp only [he] at i1 hn ⊢
    · obtain ⟨f1, k1, h1⟩ := i1 (by simp)
      obtain ⟨f2, k2, h2⟩ := i2 _ _ _ ⟨he, rfl⟩ f1 hn
      exact ⟨f2, k1 + k2, by rw [adj_lift_decs g C h1 (by simp)]; simp only [h2]⟩
    · obtain ⟨f1, k1, h1⟩ := i1 hn
      exact ⟨f1, k1, by rw [h1]⟩

end Aux.M8PartD
namespace source_adjust_decsProof
open HOL ast evalSem
open semanticPrimitives (Rerr Rabort Rtimeout_error Rtype_error)
open ffi

/- HOL4: (∀(s:'ffi state) env ds s' res.
    evaluate_decs s env ds = (s', res) ∧
    res ≠ Rerr (Rabort Rtype_error) ⇒
      ∃ck. evaluate_decs (s with clock := s.clock + ck) env (g ds) = (s', res)) ⇒
  (∀(s:'ffi state) env exps s' res.
    evaluate s env exps = (s', res) ∧
    decs_factor_st g C s ∧
    res ≠ Rerr (Rabort Rtype_error) ⇒
      decs_factor_st g C s' ∧
      ∃ck. evaluate (s_adjust g C (s with clock := s.clock + ck)) env exps =
           (s_adjust g C s', res)) ∧
  (∀(s:'ffi state) env x pes err_x s' res.
    evaluate_match s env x pes err_x = (s', res) ∧
    decs_factor_st g C s ∧
    res ≠ Rerr (Rabort Rtype_error) ⇒
      decs_factor_st g C s' ∧
      ∃ck. evaluate_match (s_adjust g C (s with clock := s.clock + ck)) env x pes err_x =
           (s_adjust g C s', res)) ∧
  (∀(s:'ffi state) env ds s' res.
    evaluate_decs s env ds = (s', res) ∧
    decs_factor_st g C s ∧
    res ≠ Rerr (Rabort Rtype_error) ⇒
      decs_factor_st g C s' ∧
      ∃ck. evaluate_decs (s_adjust g C (s with clock := s.clock + ck)) env ds =
           (s_adjust g C s', res)) -/
theorem adjust_decs_evaluate {φ : Type} [Nonempty φ] :
    ∀ (g : List dec → List dec) C,
    (∀ (s : state φ) env ds s' res,
        evaluate_decs s env ds = (s', res) ∧
        res ≠ Rerr (Rabort Rtype_error) →
          ∃ ck, evaluate_decs ({ s with clock := s.clock + ck }) env (g ds) = (s', res)) →
      (∀ (s : state φ) env exps s' res,
        evaluate s env exps = (s', res) ∧
        decs_factor_st g C s ∧
        res ≠ Rerr (Rabort Rtype_error) →
          decs_factor_st g C s' ∧
          ∃ ck, evaluate (s_adjust g C ({ s with clock := s.clock + ck })) env exps =
               (s_adjust g C s', res)) ∧
      (∀ (s : state φ) env x pes err_x s' res,
        evaluate_match s env x pes err_x = (s', res) ∧
        decs_factor_st g C s ∧
        res ≠ Rerr (Rabort Rtype_error) →
          decs_factor_st g C s' ∧
          ∃ ck, evaluate_match (s_adjust g C ({ s with clock := s.clock + ck })) env x pes err_x =
               (s_adjust g C s', res)) ∧
      (∀ (s : state φ) env ds s' res,
        evaluate_decs s env ds = (s', res) ∧
        decs_factor_st g C s ∧
        res ≠ Rerr (Rabort Rtype_error) →
          decs_factor_st g C s' ∧
          ∃ ck, evaluate_decs (s_adjust g C ({ s with clock := s.clock + ck })) env ds =
               (s_adjust g C s', res)) := by
  intro g C hg
  obtain ⟨h1, h2, h3⟩ := Aux.M8PartD.adjust_sim g C hg
  refine ⟨?_, ?_, ?_⟩
  · rintro s env es s' res ⟨he, hf, hn⟩
    have := h1 s env es hf (by rw [he]; exact hn)
    rw [he] at this; exact this
  · rintro s env x pes err s' res ⟨he, hf, hn⟩
    have := h2 s env x pes err hf (by rw [he]; exact hn)
    rw [he] at this; exact this
  · rintro s env ds s' res ⟨he, hf, hn⟩
    have := h3 s env ds hf (by rw [he]; exact hn)
    rw [he] at this; exact this

/- HOL4: (∀(s:'ffi state) env ds s' res.
    evaluate_decs s env ds = (s', res) ∧
    res ≠ Rerr (Rabort Rtype_error) ⇒
      ∃ck. evaluate_decs (s with clock := s.clock + ck) env (g ds) = (s', res)) ∧
  decs_factor_st g C (s:'ffi state) ∧
  ¬ semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
  semantics_determ (s_adjust g C s) env prog outcome -/
theorem adjust_decs_semantics_prog {φ : Type} [Nonempty φ] :
    ∀ (g : List dec → List dec) C (s : state φ) env prog outcome,
    (∀ (s : state φ) env ds s' res,
        evaluate_decs s env ds = (s', res) ∧
        res ≠ Rerr (Rabort Rtype_error) →
          ∃ ck, evaluate_decs ({ s with clock := s.clock + ck }) env (g ds) = (s', res)) ∧
      decs_factor_st g C s ∧
      ¬ semantics_determ s env prog Fail ∧
      semantics_determ s env prog outcome →
      semantics_determ (s_adjust g C s) env prog outcome := by
  intro g C s env prog outcome h
  rcases h with ⟨hg,hs,hfail,hout⟩
  refine Aux.M8PartD.liftOutcomeD s (s_adjust g C s) env prog outcome ?_ hfail hout
  intro k hn
  unfold evaluate_prog_with_clock at hn ⊢
  generalize hrun : evaluate_decs {s with clock := k} env prog = z at hn ⊢
  obtain ⟨st,r⟩ := z
  obtain ⟨_,ck,he⟩ := (adjust_decs_evaluate g C hg).2.2
    {s with clock := k} env prog st r ⟨hrun,hs,hn⟩
  refine ⟨ck,?_⟩
  change (match evaluate_decs (s_adjust g C {s with clock := k + ck}) env prog with
    | (st',r') => (st'.ffi,r')) = (st.ffi,r)
  have he' : evaluate_decs (s_adjust g C {s with clock := k + ck}) env prog =
      (s_adjust g C st,r) := he
  rw [he']

/- HOL4: (∀(s:'ffi state) env ds s' res.
     evaluate_decs s env ds = (s', res) ∧ res ≠ Rerr (Rabort Rtype_error) ⇒
     evaluate_decs s env (g ds) = (s', res)) ⇒
  ∀(s:'ffi state) env ds s' res.
    evaluate_decs s env ds = (s', res) ∧ res ≠ Rerr (Rabort Rtype_error) ⇒
    ∃ck. evaluate_decs (s with clock := s.clock + ck) env (g ds) = (s', res) -/
theorem decs_exact_clock {φ : Type} [Nonempty φ] :
    ∀ (g : List dec → List dec),
    (∀ (s : state φ) env ds s' res,
         evaluate_decs s env ds = (s', res) ∧ res ≠ Rerr (Rabort Rtype_error) →
         evaluate_decs s env (g ds) = (s', res)) →
      ∀ (s : state φ) env ds s' res,
        evaluate_decs s env ds = (s', res) ∧ res ≠ Rerr (Rabort Rtype_error) →
        ∃ ck, evaluate_decs ({ s with clock := s.clock + ck }) env (g ds) = (s', res) := by
  intro g hg s env ds s' res h
  exact ⟨0, by simpa using hg s env ds s' res h⟩

end source_adjust_decsProof
