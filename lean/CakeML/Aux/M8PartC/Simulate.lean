import CakeML.Aux.M8PartC.Steps
/-! The evaluator of the source semantics is simulated by the `evalSem` evaluator, for any relation
of the eval states that the `Eval` operation and `Denv` keep. -/
noncomputable section
namespace Aux.M8PartC
open Classical HOL ast «namespace» ffi semanticPrimitives
open evaluate (list_result)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
variable {φ : Type}

/-- An initialised eval state stays initialised. -/
def keeps (s t : semanticPrimitives.state φ) : Prop :=
  ∀ es, s.eval_state = some es ∧ es.initialised → ∃ et, t.eval_state = some et ∧ et.initialised

theorem keeps_refl (s : semanticPrimitives.state φ) : keeps s s := fun es h => ⟨es, h⟩
theorem keeps_trans {s t u : semanticPrimitives.state φ} (h : keeps s t) (g : keeps t u) : keeps s u := by
  intro es he
  obtain ⟨et, ht⟩ := h es he
  exact g et ht

/-- The `evalSem` state of a source state, for a translation `E` of the eval states. -/
abbrev image (E : Option source_eval_state → Option evalSem.eval_state) (s : semanticPrimitives.state φ) :
    evalSem.state φ :=
  ⟨s.clock, s.refs, s.ffi, s.next_type_stamp, s.next_exn_stamp, E s.eval_state, s.ptr_eq_oracle⟩

variable (E : Option source_eval_state → Option evalSem.eval_state)
  (J : Option source_eval_state → (Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v →
    Prop × (v → store v → (Nat → Nat → Prop) → Nat)) → Prop) (safe : Prop)

/-- `y` is the image of the run `x` from `s`, unless `x` has a type error and `safe` is false. -/
def images {α : Type} (s : semanticPrimitives.state φ) (x : semanticPrimitives.state φ × result α v)
    (y : evalSem.state φ × result α v) : Prop :=
  (safe ∨ x.2 ≠ Rerr (Rabort Rtype_error)) →
    J x.1.eval_state x.1.eval_oracle ∧ keeps s x.1 ∧ y = (image E x.1, x.2)

variable {E J safe}

theorem images_leaf {α : Type} (t : semanticPrimitives.state φ) (r : result α v)
    (h : J t.eval_state t.eval_oracle) : images E J safe t (t,r) (image E t,r) :=
  fun _ => ⟨h, keeps_refl t, rfl⟩

theorem imagesBind {α β : Type}
    {K : semanticPrimitives.state φ × result α v → semanticPrimitives.state φ × result β v}
    {L : evalSem.state φ × result α v → evalSem.state φ × result β v}
    {s : semanticPrimitives.state φ} {c : Nat}
    (ht : ∀ t, K (t,Rerr (Rabort Rtype_error)) = (t,Rerr (Rabort Rtype_error)))
    (hk : ∀ t r, t.clock ≤ c → J t.eval_state t.eval_oracle →
      images E J safe t (K (t,r)) (L (image E t,r))) :
    ∀ x y, images E J safe s x y → x.1.clock ≤ c → images E J safe s (K x) (L y) := by
  rintro ⟨t,r⟩ ⟨u,q⟩ h hc hok
  have ok : safe ∨ r ≠ Rerr (Rabort Rtype_error) := by
    rcases hok with h | h
    · exact .inl h
    · right; rintro rfl; rw [ht] at h; exact h rfl
  obtain ⟨hJ, hs, e⟩ := h ok
  cases e
  obtain ⟨a, b, c⟩ := hk t r hc hJ hok
  exact ⟨a, keeps_trans hs b, c⟩

theorem srcClock (s : semanticPrimitives.state φ) env es :
    (evaluate.evaluate s env es).1.clock ≤ s.clock := evaluate.evaluate_clock.1 s env es _ _ rfl
theorem srcDecsClock (s : semanticPrimitives.state φ) env ds :
    (evaluate.evaluate_decs s env ds).1.clock ≤ s.clock := evaluate.evaluate_clock.2.2 s env ds _ _ rfl

set_option hygiene false in
macro "simE " s:term:max e:term:max xs:term:max h:term:max : tactic => `(tactic| (
  have a__ := $h
  have b__ := srcClock $s $e $xs
  revert a__ b__
  generalize evaluate.evaluate $s $e $xs = x__
  generalize evalSem.evaluate (image E $s) $e $xs = y__
  revert x__ y__
  refine imagesBind ?_ ?_
  · intro t; rfl))
set_option hygiene false in
macro "simD " s:term:max e:term:max xs:term:max h:term:max : tactic => `(tactic| (
  have a__ := $h
  have b__ := srcDecsClock $s $e $xs
  revert a__ b__
  generalize evaluate.evaluate_decs $s $e $xs = x__
  generalize evalSem.evaluate_decs (image E $s) $e $xs = y__
  revert x__ y__
  refine imagesBind ?_ ?_
  · intro t; rfl))
macro "simleaf" : tactic => `(tactic| exact images_leaf _ _ (by assumption))

/-- What `Eval` does in the source semantics. -/
def srcEval (vs : List v) (t : semanticPrimitives.state φ) :
    semanticPrimitives.state φ × result (List v) v :=
  match do_eval_init vs t.eval_state with
  | some es => ({ t with eval_state := some es }, Rval [Conv none []])
  | none =>
    match evaluate.do_eval_res vs t with
    | (u, Rval (Sum.inl x)) => (u, Rval [x])
    | (u, Rval (Sum.inr (en, ds))) =>
      if u.clock = 0 then (u, Rerr (Rabort Rtimeout_error))
      else
        match evaluate.evaluate_decs (evaluate.dec_clock u) en ds with
        | (w, Rval en') =>
          match declare_env w.eval_state (extend_dec_env en' en) with
          | some (x, es) =>
            ({ w with eval_state := reset_env_generation t.eval_state es },
              Rval [Conv none [x, Litv (StrLit (mlstring.mlit ""))]])
          | none => (w, Rerr (Rabort Rtype_error))
        | (w, Rerr (Rabort a)) => (w, Rerr (Rabort a))
        | (w, Rerr (Rraise x)) =>
          ({ w with eval_state := reset_env_generation t.eval_state w.eval_state }, Rerr (Rraise x))
    | (u, Rerr e) => (u, Rerr e)

/-- What `App` does in the source semantics with the values of its arguments. -/
def srcApply (o : op) (vs : List v) (t : semanticPrimitives.state φ) :
    semanticPrimitives.state φ × result (List v) v :=
  if o = Opapp then
    match do_opapp vs with
    | some (en, e) =>
      if t.clock = 0 then (t, Rerr (Rabort Rtimeout_error)) else evaluate.evaluate (evaluate.dec_clock t) en [e]
    | none => (t, Rerr (Rabort Rtype_error))
  else if o = ThunkOp ForceThunk then
    match dest_thunk vs t.refs with
    | BadRef => (t, Rerr (Rabort Rtype_error))
    | NotThunk => (t, Rerr (Rabort Rtype_error))
    | IsThunk Evaluated x => (t, Rval [x])
    | IsThunk NotEvaluated f =>
      match do_opapp [f, Conv none []] with
      | some (en, e) =>
        if t.clock = 0 then (t, Rerr (Rabort Rtimeout_error))
        else
          match evaluate.evaluate (evaluate.dec_clock t) en [e] with
          | (u, Rval xs) =>
            match update_thunk vs u.refs xs with
            | none => (u, Rerr (Rabort Rtype_error))
            | some refs => ({ u with refs := refs }, Rval xs)
          | (u, Rerr e) => (u, Rerr e)
      | none => (t, Rerr (Rabort Rtype_error))
  else if o = Eval then srcEval vs t
  else if o = PtrEq then
    match vs with
    | [a, b] =>
      match do_eq a b with
      | Eq_type_error => (t, Rerr (Rabort Rtype_error))
      | Eq_val b =>
        ({ t with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle },
          Rval [Boolv (b ∧ t.ptr_eq_oracle 0 0)])
    | _ => (t, Rerr (Rabort Rtype_error))
  else
    match do_app (t.refs, t.ffi) o vs with
    | none => (t, Rerr (Rabort Rtype_error))
    | some ((refs, f), r) => ({ t with refs := refs, ffi := f }, list_result r)

theorem srcApp (s : semanticPrimitives.state φ) env o es : evaluate.evaluate s env [App o es] =
    match evaluate.evaluate s env (REVERSE es) with
    | (t, Rval vs) => srcApply o (REVERSE vs) t
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate.evaluate]
  split
  · rename_i st' vs h; rw [_root_.Aux.fix_clock_eval] at h; simp only [h]
    unfold srcApply
    by_cases h1 : o = Opapp
    · simp only [h1, if_true]
      rfl
    · simp only [h1, if_false]
      by_cases h2 : o = ThunkOp ForceThunk
      · simp only [h2, if_true]
        rfl
      · simp only [h2, if_false]
        by_cases h3 : o = Eval
        · simp only [h3, if_true, srcEval]
          cases do_eval_init (REVERSE vs) st'.eval_state with
          | some x => rfl
          | none =>
            dsimp only
            split
            · rename_i h4; rw [evaluate.fix_clock_do_eval_res] at h4; simp only [h4]
            · rename_i h4; rw [evaluate.fix_clock_do_eval_res] at h4; simp only [h4]
              split
              · rfl
              · simp only [_root_.Aux.fix_clock_eval_decs]
                generalize evaluate.evaluate_decs (evaluate.dec_clock _) _ _ = r
                rcases r with ⟨u, x | x | a⟩ <;> rfl
            · rename_i h4; rw [evaluate.fix_clock_do_eval_res] at h4; simp only [h4]
        · simp only [h3, if_false]
          rfl
  · rename_i hne
    rw [_root_.Aux.fix_clock_eval] at hne ⊢
    generalize evaluate.evaluate s env (REVERSE es) = r at hne ⊢
    rcases r with ⟨st', vs | e⟩
    · exact absurd rfl (hne st' vs)
    · rfl

/-- The declarations that `Eval` runs, at a lower clock, are simulated. -/
abbrev decsBelow (E : Option source_eval_state → Option evalSem.eval_state)
    (J : Option source_eval_state → (Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v →
      Prop × (v → store v → (Nat → Nat → Prop) → Nat)) → Prop) (safe : Prop) (φ : Type) (c : Nat) : Prop :=
  ∀ (t : semanticPrimitives.state φ) en ds, t.clock < c → J t.eval_state t.eval_oracle →
    images E J safe t (evaluate.evaluate_decs t en ds) (evalSem.evaluate_decs (image E t) en ds)

theorem imagesApply (c : Nat) (o : op) (vs : List v) (t : semanticPrimitives.state φ) (hc : t.clock ≤ c)
    (hn : J t.eval_state t.eval_oracle)
    (hE : images E J safe t (srcEval vs t) (applyOp Eval vs (image E t)))
    (ie : ∀ (t : semanticPrimitives.state φ) en xs, t.clock < c → J t.eval_state t.eval_oracle →
      images E J safe t (evaluate.evaluate t en xs) (evalSem.evaluate (image E t) en xs)) :
    images E J safe t (srcApply o vs t) (applyOp o vs (image E t)) := by
  have call (en e) (h : ¬ t.clock = 0) :
      images E J safe (evaluate.dec_clock t) (evaluate.evaluate (evaluate.dec_clock t) en [e])
        (evalSem.evaluate (image E (evaluate.dec_clock t)) en [e]) :=
    ie (evaluate.dec_clock t) en [e] (by show t.clock - 1 < c; omega) hn
  by_cases h3 : o = Eval
  · subst h3
    unfold srcApply
    simpa using hE
  unfold srcApply applyOp
  rw [if_neg h3, if_neg h3]
  by_cases h1 : o = Opapp
  · rw [if_pos h1, if_pos h1]
    cases do_opapp vs with
    | none => simleaf
    | some p =>
      rcases p with ⟨en, e⟩
      dsimp only
      split
      · simleaf
      · exact call _ _ (by assumption)
  rw [if_neg h1, if_neg h1]
  by_cases h2 : o = ThunkOp ForceThunk
  · rw [if_pos h2, if_pos h2]
    dsimp only
    rcases dest_thunk vs t.refs with _ | _ | ⟨_ | _, f⟩ <;> try simleaf
    dsimp only
    rcases do_opapp [f, Conv none []] with _ | ⟨en, e⟩ <;> try simleaf
    dsimp only
    split
    · simleaf
    · rename_i h
      rw [show evalSem.dec_clock (image E t) = image E (evaluate.dec_clock t) from rfl]
      show images E J safe (evaluate.dec_clock t) _ _
      simE (evaluate.dec_clock t) en [e] (call en e h)
      rintro t (x | x) _ hn
      · dsimp only
        cases update_thunk vs t.refs x with
        | none => simleaf
        | some refs => exact fun _ => ⟨hn, keeps_refl t, rfl⟩
      · simleaf
  rw [if_neg h2, if_neg h2]
  by_cases h4 : o = PtrEq
  · rw [if_pos h4, if_pos h4]
    rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩ <;> try simleaf
    dsimp only
    cases do_eq a b with
    | Eq_type_error => simleaf
    | Eq_val _ => exact fun _ => ⟨hn, keeps_refl t, rfl⟩
  · rw [if_neg h4, if_neg h4]
    dsimp only
    cases do_app (t.refs, t.ffi) o vs with
    | none => simleaf
    | some p => exact fun _ => ⟨hn, keeps_refl t, rfl⟩

theorem simulate
    (hE : ∀ (vs : List v) (t : semanticPrimitives.state φ), J t.eval_state t.eval_oracle →
      decsBelow E J safe φ t.clock → images E J safe t (srcEval vs t) (applyOp Eval vs (image E t)))
    (hD : ∀ (t : semanticPrimitives.state φ) env n, J t.eval_state t.eval_oracle →
      images E J safe t (evaluate.evaluate_decs t env [Denv n]) (evalSem.evaluate_decs (image E t) env [Denv n])) :
    (∀ (s : semanticPrimitives.state φ) env xs, J s.eval_state s.eval_oracle →
      images E J safe s (evaluate.evaluate s env xs) (evalSem.evaluate (image E s) env xs)) ∧
    (∀ (s : semanticPrimitives.state φ) env x pes err, J s.eval_state s.eval_oracle →
      images E J safe s (evaluate.evaluate_match s env x pes err)
        (evalSem.evaluate_match (image E s) env x pes err)) ∧
    (∀ (s : semanticPrimitives.state φ) env ds, J s.eval_state s.eval_oracle →
      images E J safe s (evaluate.evaluate_decs s env ds) (evalSem.evaluate_decs (image E s) env ds)) := by
  obtain ⟨-, econs, -, -, ehandle, -, -, -, -, elog, eif, emat, elet, -, -, -, -, -, -, -, -, edcons,
    -, -, -, -, -, -, -, -, edlocal⟩ := @evaluate.full_evaluate_def φ
  apply runInd (σ := semanticPrimitives.state φ) semanticPrimitives.state.clock
  case hnil => intro s env hn; rw [evaluate.evaluate, evalSem.evaluate]; simleaf
  case hcons =>
    intro s env a b bs ih k hn
    rw [econs, stepCons]
    simE s env [a] (ih hn)
    rintro t (x | e) hc hn
    · dsimp only
      simE t env (b :: bs) (k t hc hn)
      rintro t (x | e) _ hn <;> simleaf
    · simleaf
  case hhandle =>
    intro s env e pes ih k hn
    rw [ehandle, stepHandle]
    simE s env [e] (ih hn)
    rintro t (x | x | a) hc hn
    · simleaf
    · dsimp only
      split
      · exact k _ _ _ hc hn
      · simleaf
    · simleaf
  case happ =>
    intro s env o xs ih ie id hn
    rw [srcApp, stepApp]
    simE s env (REVERSE xs) (ih hn)
    rintro t (x | a) hc hn
    · exact imagesApply _ _ _ _ hc hn
        (hE _ _ hn (fun u en ds hu => id u en ds (Nat.lt_of_lt_of_le hu hc))) ie
    · simleaf
  case hlog =>
    intro s env l a b ih k hn
    rw [elog, stepLog]
    simE s env [a] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only
      cases hl : do_log l (HD x) b with
      | none => simleaf
      | some y =>
        cases y with
        | Exp e => cases _root_.Aux.do_log_exp hl; exact k _ hc hn
        | Val y => simleaf
    · simleaf
  case hif =>
    intro s env a b c ih k l hn
    rw [eif, stepIf]
    simE s env [a] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only
      cases hi : do_if (HD x) b c with
      | none => simleaf
      | some e =>
        rcases _root_.Aux.do_if_exp hi with rfl | rfl
        · exact k _ hc hn
        · exact l _ hc hn
    · simleaf
  case hmat =>
    intro s env e pes ih k hn
    rw [emat, stepMat]
    simE s env [e] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only
      split
      · exact k _ _ _ hc hn
      · simleaf
    · simleaf
  case hlet =>
    intro s env xo a b ih k hn
    rw [elet, stepLet]
    simE s env [a] (ih hn)
    rintro t (x | a) hc hn
    · exact k _ _ hc hn
    · simleaf
  case hcon =>
    intro s env cn xs ih hn
    rw [evaluate.evaluate, evalSem.evaluate]
    split
    · simE s env (REVERSE xs) (ih hn)
      rintro t (x | a) hc hn
      · dsimp only; cases build_conv env.c cn (REVERSE x) <;> simleaf
      · simleaf
    · simleaf
  case hraise =>
    intro s env e ih hn
    rw [evaluate.evaluate, evalSem.evaluate]
    simE s env [e] (ih hn)
    rintro t (x | a) hc hn <;> simleaf
  case hassert =>
    intro s env e sa ih hn
    rw [evaluate.evaluate, evalSem.evaluate]
    simE s env [e] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only; split <;> simleaf
    · simleaf
  case hletrec =>
    intro s env funs e ih hn; rw [evaluate.evaluate, evalSem.evaluate]; split; exact ih _ hn; simleaf
  case hopen =>
    intro s env p e ih hn; rw [evaluate.evaluate, evalSem.evaluate]
    cases open_dec_env p env; simleaf; exact ih _ hn
  case htan => intro s env e t ih hn; rw [evaluate.evaluate, evalSem.evaluate]; exact ih hn
  case hlan => intro s env e t ih hn; rw [evaluate.evaluate, evalSem.evaluate]; exact ih hn
  case mnil => intro s env x err hn; rw [evaluate.evaluate_match, evalSem.evaluate_match]; simleaf
  case mcons =>
    intro s env x p e pes err ih k hn
    rw [evaluate.evaluate_match, evalSem.evaluate_match]
    split
    · dsimp only
      cases pmatch env.c s.refs p x [] with
      | No_match => exact k hn
      | Match_type_error => simleaf
      | Match _ => exact ih _ hn
    · simleaf
  case dnil => intro s env hn; rw [evaluate.evaluate_decs, evalSem.evaluate_decs]; simleaf
  case dcons =>
    intro s env a b ds ih k hn
    rw [edcons, stepDecs]
    simD s env [a] (ih hn)
    rintro t (x | a) hc hn
    · dsimp only
      simD t (extend_dec_env x env) (b :: ds) (k t (extend_dec_env x env) hc hn)
      intro t r _ hn; simleaf
    · simleaf
  case dlet =>
    intro s env l p e ih hn
    rw [evaluate.evaluate_decs, evalSem.evaluate_decs]
    split
    · simE s env [e] (ih hn)
      rintro t (x | a) hc hn
      · dsimp only
        cases pmatch env.c t.refs p (HD x) [] <;> simleaf
      · simleaf
    · simleaf
  case dmod =>
    intro s env mn ds ih hn
    rw [evaluate.evaluate_decs, evalSem.evaluate_decs]
    simD s env ds (ih hn)
    rintro t (x | a) _ hn <;> simleaf
  case dlocal =>
    intro s env xs ys ih k hn
    rw [edlocal, stepLocal]
    simD s env xs (ih hn)
    rintro t (x | a) hc hn
    · exact k _ _ hc hn
    · simleaf
  case denv => intro s env n hn; exact hD s env n hn
  case hvar =>
    intro s env n hn
    rw [evaluate.evaluate, evalSem.evaluate]
    cases nsLookup env.v n <;> simleaf
  case dopen =>
    intro s env l p hn
    rw [evaluate.evaluate_decs, evalSem.evaluate_decs]
    cases open_dec_env p env <;> simleaf
  case dtype =>
    intro s env l tds hn
    rw [evaluate.evaluate_decs, evalSem.evaluate_decs]
    split
    · exact fun _ => ⟨hn, keeps_refl s, rfl⟩
    · simleaf
  case dexn =>
    intro s env l cn ts hn
    rw [evaluate.evaluate_decs, evalSem.evaluate_decs]
    exact fun _ => ⟨hn, keeps_refl s, rfl⟩
  all_goals
    intros
    first
    | rw [evaluate.evaluate, evalSem.evaluate]
    | rw [evaluate.evaluate_decs, evalSem.evaluate_decs]
    simleaf

end Aux.M8PartC
