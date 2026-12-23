import CakeML.Compiler.Backend.SourceLet
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Compiler.Backend.Proofs.SourceAdjustDecsProof

noncomputable section
open Classical
namespace source_letProof



open HOL ast «namespace» ffi semanticPrimitives source_let source_adjust_decsProof
open evalSem (evaluate_decs semantics_determ)

/- HOL4: (<|v := build_rec_env q env env1; c := nsEmpty|> +++ env).c = env.c -/
theorem env_c_lemma :
    ∀ q env env1,
    (sem_env.mk (build_rec_env q env env1) nsEmpty +++ env).c = env.c := by
  intro q env env1
  change nsAppend nsEmpty env.c = env.c
  cases env.c; rfl

/- HOL4: evaluate_decs s env [d] = (s', res) ∧
  res ≠ Rerr (Rabort Rtype_error) ∧
  lift_let d = SOME (d1, d2) ⇒
    evaluate_decs s env [Dlocal [d1] [d2]] = (s', res) -/
theorem evaluate_lift_let {φ : Type} :
    ∀ (s : evalSem.state φ) env d s' res d1 d2,
    evaluate_decs s env [d] = (s', res) ∧
      res ≠ Rerr (Rabort Rtype_error) ∧
      lift_let d = some (d1, d2) →
        evaluate_decs s env [Dlocal [d1] [d2]] = (s', res) := by
  rintro s env d t r d1 d2 ⟨h,hr,hl⟩
  cases d <;> simp [lift_let] at hl
  rename_i l p e
  cases e <;> simp [dest_Let, dest_Letrec] at hl
  case Let n x y =>
    rw [evaluate_decs] at h
    split at h
    · rename_i ok
      rw [check_exp_constructors] at ok
      obtain ⟨hp,hx,hy⟩ := ok
      rw [evalSem.evaluate, Aux.M8PartC.unclipEval] at h
      cases n <;> simp only [Option.some.injEq, Prod.mk.injEq] at hl <;>
        obtain ⟨rfl,rfl⟩ := hl <;>
        rw [evaluate_decs, Aux.M8PartC.unclipDecs, evaluate_decs] <;>
        rw [if_pos ⟨by simp [pat_bindings, ALL_DISTINCT],hx⟩] <;>
        cases ha : evalSem.evaluate s env [x] with
        | mk u res =>
          rw [ha] at h
          cases res <;> simp only [pmatch] at h ⊢ <;> try exact h
          all_goals
            rcases env with ⟨⟨_,_⟩,⟨_,_⟩⟩
            rw [evaluate_decs]
            exact (if_pos ⟨hp,hy⟩).trans h
    · cases h; contradiction
  case Letrec fs x =>
    obtain ⟨rfl,rfl⟩ := hl
    rw [evaluate_decs] at h
    split at h
    · rename_i ok
      rw [check_exp_constructors] at ok
      obtain ⟨hp,hf,hx⟩ := ok
      rw [evalSem.evaluate] at h
      by_cases hd : ALL_DISTINCT (MAP (fun (f, _x, _e) => f) fs)
      · rw [if_pos hd] at h
        rw [evaluate_decs, Aux.M8PartC.unclipDecs, evaluate_decs, if_pos ⟨hd,hf⟩]
        dsimp only
        rw [semanticPrimitivesProps.extend_dec_env_build_rec_env, evaluate_decs, if_pos ⟨hp,hx⟩]
        exact h
      · rw [if_neg hd] at h; cases h; contradiction
    · cases h; contradiction

/- HOL4: ∀ds d ds1 ds2.
    lift_lets ds d = SOME (ds1, ds2) ⇒ REVERSE ds ≼ ds1 -/
theorem lift_lets_is_prefix :
    ∀ ds d ds1 ds2,
        lift_lets ds d = some (ds1, ds2) → isPREFIX (REVERSE ds) ds1 := by
  intro ds d ds1 ds2 h
  suffices ∃ l, ds1 = ds.reverse ++ l by
    obtain ⟨l,rfl⟩ := this
    unfold REVERSE
    generalize ds.reverse = xs
    induction xs <;> simp_all [isPREFIX, REVERSE]
  induction ds, d using lift_lets.induct <;> rw [lift_lets.eq_def] at h <;> split at h <;> try contradiction
  all_goals first | grind | skip
  all_goals cases h; exact ⟨[], by simp⟩

/- HOL4: ∀ds d s env s1 env1 s2 res ds1 ds2.
    evaluate_decs s env (REVERSE ds) = (s1, Rval env1) ∧
    evaluate_decs s1 (extend_dec_env env1 env) [d] = (s2, res) ∧
    res ≠ Rerr (Rabort Rtype_error) ∧
    lift_lets ds d = SOME (ds1, ds2) ⇒
      evaluate_decs s env [Dlocal ds1 [ds2]] = (s2, res) -/
theorem evaluate_lift_lets {φ : Type} :
    ∀ ds d (s : evalSem.state φ) env s1 env1 s2 res ds1 ds2,
        evaluate_decs s env (REVERSE ds) = (s1, Rval env1) ∧
        evaluate_decs s1 (extend_dec_env env1 env) [d] = (s2, res) ∧
        res ≠ Rerr (Rabort Rtype_error) ∧
        lift_lets ds d = some (ds1, ds2) →
          evaluate_decs s env [Dlocal ds1 [ds2]] = (s2, res) := by
  have suffix (xs ys : List dec) (h : isPREFIX xs ys) : ∃ zs, ys = xs ++ zs := by
    induction xs generalizing ys with
    | nil => exact ⟨ys,rfl⟩
    | cons x xs ih =>
      cases ys <;> simp [isPREFIX] at h
      obtain ⟨rfl,h⟩ := h
      obtain ⟨zs,rfl⟩ := ih _ h
      exact ⟨zs,rfl⟩
  intro ds d
  induction ds, d using lift_lets.induct
  · rename_i d hf
    rintro s env t a u r xs y ⟨_,_,_,hl⟩
    rw [lift_lets.eq_def, hf] at hl
    contradiction
  · rename_i d hf first rest
    rintro s env t a u r xs y ⟨ha,hb,hr,hl⟩
    rw [lift_lets.eq_def, hf] at hl
    cases hl
    unfold REVERSE at ha
    rw [evaluate_decs, Aux.M8PartC.unclipDecs, ha]
    exact hb
  · rename_i ds d f g hf ih
    rintro s env t a u r xs y ⟨ha,hb,hr,hl⟩
    rw [lift_lets.eq_def, hf] at hl
    dsimp only at hl
    have step := evaluate_lift_let _ _ _ _ _ _ _ ⟨hb,hr,hf⟩
    rw [evaluate_decs, Aux.M8PartC.unclipDecs] at step
    cases h : evaluate_decs t (extend_dec_env a env) [f] with
    | mk w res =>
      rw [h] at step
      have acc : evaluate_decs s env (REVERSE (f :: ds)) = (w, combine_dec_result a res) := by
        rw [REVERSE, List.reverse_cons, evalSemProps.evaluate_decs_append]
        unfold REVERSE at ha
        rw [ha]
        simp only [h]
      cases res with
      | Rval b =>
        apply ih s env w (extend_dec_env b a) u r xs y
        refine ⟨acc, ?_, hr, hl⟩
        simp only at step
        simpa [extend_dec_env, namespaceProps.nsAppend_assoc] using step
      | Rerr err =>
        obtain ⟨zs,rfl⟩ := suffix _ _ (lift_lets_is_prefix _ _ _ _ hl)
        rw [evaluate_decs, Aux.M8PartC.unclipDecs, evalSemProps.evaluate_decs_append, acc]
        exact step

/- HOL4: (!ds1 ds2. lift_lets [] (Dlocal ds1 ds2) = NONE) /\
  (!mn ds. lift_lets [] (Dmod mn ds) = NONE) -/
theorem lift_lets_mod_local :
    (∀ ds1 ds2, lift_lets [] (Dlocal ds1 ds2) = none) ∧
      (∀ mn ds, lift_lets [] (Dmod mn ds) = none) := by
  constructor <;> intros <;> rw [lift_lets] <;> split <;> simp_all [lift_let]

/- HOL4: evaluate_lift_lets specialised to the empty accumulator.
  If lift_lets [] d = SOME (ds1, ds2), then evaluating [d] has the same
  result as evaluating [Dlocal ds1 [ds2]], except for type errors. -/
theorem evaluate_lift_start {φ : Type} :
    ∀ d (s : evalSem.state φ) env s2 res ds1 ds2,
        evaluate_decs s env [d] = (s2, res) ∧
        res ≠ Rerr (Rabort Rtype_error) ∧
        lift_lets [] d = some (ds1, ds2) →
          evaluate_decs s env [Dlocal ds1 [ds2]] = (s2, res) := by
  rintro d s env t r xs y ⟨he,hr,hl⟩
  apply evaluate_lift_lets [] d s env s {v := nsEmpty,c := nsEmpty} t r xs y
  refine ⟨?_,?_,hr,hl⟩
  · exact evalSemProps.evaluate_decs_nil _ _
  · have e : extend_dec_env {v := nsEmpty,c := nsEmpty} env = env := by
      rcases env with ⟨⟨_,_⟩,⟨_,_⟩⟩
      rfl
    rw [e]; exact he

/- HOL4: ∀s env ds s' res.
    evaluate_decs s env ds = (s', res) ∧
    res ≠ Rerr (Rabort Rtype_error) ⇒
      evaluate_decs s env (compile_decs ds) = (s', res) -/
theorem compile_decs_correct {φ : Type} :
    ∀ (s : evalSem.state φ) env ds s' res,
        evaluate_decs s env ds = (s', res) ∧
        res ≠ Rerr (Rabort Rtype_error) →
          evaluate_decs s env (compile_decs ds) = (s', res) := by
  let sim := fun ds ds' => ∀ (s : evalSem.state φ) env t r,
    evaluate_decs s env ds = (t,r) → r ≠ Rerr (Rabort Rtype_error) →
      evaluate_decs s env ds' = (t,r)
  have cons {d d' xs ys} (h : sim [d] [d']) (k : sim xs ys) : sim (d::xs) (d'::ys) := by
    intro s env t r he hr
    rw [evalSemProps.evaluate_decs_cons] at he ⊢
    cases hd : evaluate_decs s env [d] with
    | mk u q =>
      rw [hd] at he
      cases q with
      | Rerr e =>
        cases he
        rw [h _ _ _ _ hd hr]
      | Rval a =>
        rw [h _ _ _ _ hd (by simp)]
        dsimp only at he ⊢
        cases hx : evaluate_decs u (extend_dec_env a env) xs with
        | mk v z =>
          rw [hx] at he
          cases he
          rw [k _ _ _ _ hx (by rintro rfl; exact hr rfl)]
  have main : ∀ xs, sim xs (compile_decs xs) := by
    intro xs
    induction xs using compile_decs.induct with
    | case1 => rw [compile_decs]; exact fun _ _ _ _ h _ => h
    | case2 d ds ls x hl ih =>
      rw [compile_decs,hl]
      exact cons (fun s e t r h n => evaluate_lift_start d s e t r ls x ⟨h,n,hl⟩) ih
      · rintro m xs rfl; rw [lift_lets_mod_local.2] at hl; contradiction
      · rintro xs ys rfl; rw [lift_lets_mod_local.1] at hl; contradiction
    | case3 ds m xs hl ix it =>
      rw [compile_decs,hl]
      apply cons _ it
      intro s env t r he hr
      rw [evaluate_decs] at he ⊢
      cases hx : evaluate_decs s env xs with
      | mk v q =>
        rw [hx] at he
        cases he
        rw [ix _ _ _ _ hx (by rintro rfl; exact hr rfl)]
    | case4 ds xs ys hl ix iy it =>
      rw [compile_decs,hl]
      apply cons _ it
      intro s env t r he hr
      rw [evaluate_decs] at he ⊢
      cases hx : evaluate_decs s env xs with
      | mk v q =>
        have ne : q ≠ Rerr (Rabort Rtype_error) := by
          rintro rfl
          split at he <;> rename_i h <;> simp [evalSem.fix_clock,hx] at h
          obtain ⟨_,rfl⟩ := h
          cases he; exact hr rfl
        have hy := ix _ _ _ _ hx ne
        split at he <;> rename_i h <;> split <;> rename_i k <;>
          rw [hx] at h <;> rw [hy] at k <;> rw [h] at k <;> cases k
        · exact iy _ _ _ _ he hr
        · exact he
    | case5 ds d nm nl hl ih =>
      rw [compile_decs,hl]
      cases d <;> first | exact cons (fun _ _ _ _ h _ => h) ih | simp_all
      · exact nm
      · exact nl
  rintro s env ds t r ⟨h,n⟩
  exact main ds s env t r h n

/- HOL4: ¬semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
    semantics_determ s env (compile_decs prog) outcome -/
theorem compile_semantics {φ : Type} :
    ∀ (s : evalSem.state φ) env prog outcome,
    ¬semantics_determ s env prog Fail ∧
      semantics_determ s env prog outcome →
        semantics_determ s env (compile_decs prog) outcome := by
  rintro s env p b ⟨safe,h⟩
  have sim : ∀ k, (evalSem.evaluate_prog_with_clock s env k p).2 ≠ Rerr (Rabort Rtype_error) →
      ∃ ck, evalSem.evaluate_prog_with_clock s env (k+ck) (compile_decs p) =
        evalSem.evaluate_prog_with_clock s env k p := by
    intro k hk
    refine ⟨0,?_⟩
    obtain ⟨t,r,he⟩ : ∃ t r, evaluate_decs {s with clock := k} env p = (t,r) := ⟨_,_,rfl⟩
    simp [evalSem.evaluate_prog_with_clock,he] at hk
    simp [evalSem.evaluate_prog_with_clock,he,compile_decs_correct _ _ _ _ _ ⟨he,hk⟩]
  rw [evalSemProps.semantics_determ_clock_extra _ _ _ _ _ _ ⟨safe,sim⟩]
  exact h

/- HOL4: decs_factor_st compile_decs C s ∧
  ¬ semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
  semantics_determ (s with eval_state updated_by
                      OPTION_MAP (adjust_es compile_decs C))
    env prog outcome -/
theorem compile_semantics_decs {φ : Type} :
    ∀ C (s : evalSem.state φ) env prog outcome,
    decs_factor_st compile_decs C s ∧
      ¬ semantics_determ s env prog Fail ∧
      semantics_determ s env prog outcome →
      semantics_determ ({ s with eval_state := OPTION_MAP (adjust_es compile_decs C) s.eval_state })
        env prog outcome := by
  intro C s env p b h
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  apply adjust_decs_semantics_prog compile_decs C s env p b
  exact ⟨decs_exact_clock _ compile_decs_correct,h⟩

end source_letProof
