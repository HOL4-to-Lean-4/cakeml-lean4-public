import CakeML.Compiler.Repl.ReplModuleProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog evaluate
set_option maxRecDepth 100000
namespace M22V

/-- expressions that neither touch the state nor read it -/
inductive Pure : exp → Prop
  | lit (l) : Pure (.Lit l)
  | ident (n) : Pure (.Ident n)
  | fn (x e) : Pure (.Fun x e)
  | con (cn es) : (∀ e ∈ es, Pure e) → Pure (.Con cn es)
  | arith (a ty es) : (∀ e ∈ es, Pure e) → Pure (.App (.Arith a ty) es)
  | test (a ty es) : (∀ e ∈ es, Pure e) → Pure (.App (.Test a ty) es)
  | vfrom (es) : (∀ e ∈ es, Pure e) → Pure (.App .VfromList es)
  | letp (x a b) : Pure a → Pure b → Pure (.Let x a b)
  | ifp (a b c) : Pure a → Pure b → Pure c → Pure (.If a b c)
  | lannot (a l) : Pure a → Pure (.Lannot a l)
  | tannot (a t) : Pure a → Pure (.Tannot a t)

def Indep (es : List exp) (env : sem_env v) : Prop :=
  ∃ r : result (List v) v, ∀ {ψ : Type} (t : state ψ), evaluate t env es = (t, r)

theorem fc {α : Type} {φ : Type} (t : state φ) (r : α) : fix_clock t (t, r) = (t, r) := by simp [fix_clock]

theorem list (es : List exp) (env : sem_env v) (h : ∀ e ∈ es, Indep [e] env) : Indep es env := by
  induction es with
  | nil => exact ⟨Rval [], fun t => by rw [evaluate]⟩
  | cons a l ih =>
    cases l with
    | nil => exact h a (by simp)
    | cons b l =>
      obtain ⟨r1, h1⟩ := h a (by simp)
      obtain ⟨r2, h2⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      cases r1 with
      | Rerr x => exact ⟨Rerr x, fun t => by
          rw [evaluate]; split <;> rename_i heq <;> first
            | (rw [h1, fc] at heq; cases heq <;> simp [h1]; done)
            | (simp [h1, fc]; done)
            | exact (heq _ _ (by rw [h1, fc])).elim⟩
      | Rval v1 =>
        cases r2 with
        | Rerr x => exact ⟨Rerr x, fun t => by
          rw [evaluate]; split <;> rename_i heq <;> first
            | (rw [h1, fc] at heq; cases heq <;> simp [h1, h2]; done)
            | (simp [h1, fc]; done)
            | exact (heq _ _ (by rw [h1, fc])).elim⟩
        | Rval vs => exact ⟨Rval (HD v1 :: vs), fun t => by
          rw [evaluate]; split <;> rename_i heq <;> first
            | (rw [h1, fc] at heq; cases heq <;> simp [h1, h2]; done)
            | (simp [h1, fc]; done)
            | exact (heq _ _ (by rw [h1, fc])).elim⟩

/-- an application whose `do_app` neither reads nor writes the store or the ffi -/
theorem app (o : op) (es : List exp) (env : sem_env v) (h : Indep (REVERSE es) env)
    (h1 : o ≠ .Opapp) (h2 : o ≠ .ThunkOp .ForceThunk) (h3 : o ≠ .Eval) (h4 : o ≠ .PtrEq)
    (ha : ∀ vs, ∃ r : Option (result v v), ∀ {ψ : Type} (s : List (store_v v)) (f : ffi_state ψ),
      do_app (s, f) o vs = r.map (fun x => ((s, f), x))) : Indep [.App o es] env := by
  obtain ⟨r, hr⟩ := h
  cases r with
  | Rerr x => exact ⟨Rerr x, fun t => by
          rw [evaluate]; split <;> rename_i heq <;> first
            | (rw [hr, fc] at heq; cases heq <;> simp [hr]; done)
            | (simp [hr, fc]; done)
            | exact (heq _ _ (by rw [hr, fc])).elim⟩
  | Rval vs =>
    obtain ⟨a, ha⟩ := ha (REVERSE vs)
    cases a with
    | none => exact ⟨Rerr (Rabort Rtype_error), fun t => by
          rw [evaluate]; split <;> rename_i heq <;> first
            | (rw [hr, fc] at heq; cases heq <;> simp [hr, h1, h2, h3, h4, ha]; done)
            | (simp [hr, fc]; done)
            | exact (heq _ _ (by rw [hr, fc])).elim⟩
    | some x => exact ⟨list_result x, fun t => by
          rw [evaluate]; split <;> rename_i heq <;> first
            | (rw [hr, fc] at heq; cases heq <;> simp [hr, h1, h2, h3, h4, ha]; done)
            | (simp [hr, fc]; done)
            | exact (heq _ _ (by rw [hr, fc])).elim⟩

def Frame (o : op) (vs : List v) : Prop :=
  ∃ r : Option (result v v), ∀ {ψ : Type} (s : List (store_v v)) (f : ffi_state ψ),
    do_app (s, f) o vs = r.map (fun x => ((s, f), x))

open scoped Classical in
theorem appArith (a : arith) (ty : prim_type) (vs : List v) : Frame (.Arith a ty) vs := by
  refine ⟨if EVERY (check_type ty) vs then (match do_arith a ty vs with
      | some (Sum.inr res) => some (Rval res)
      | some (Sum.inl exn) => some (Rerr (Rraise exn))
      | none => none) else none, fun s f => ?_⟩
  have e : ∀ {ψ : Type} (s : List (store_v v)) (f : ffi_state ψ), do_app (s, f) (.Arith a ty) vs =
      if EVERY (check_type ty) vs then (match do_arith a ty vs with
        | some (Sum.inr res) => some ((s, f), Rval res)
        | some (Sum.inl exn) => some ((s, f), Rerr (Rraise exn))
        | none => none) else none := by
    intro ψ s f; rw [do_app.eq_def]; dsimp only; try rfl
  rw [e]; split
  · split <;> simp [*]
  · rfl

theorem appTest (a : test) (ty : prim_type) (vs : List v) : Frame (.Test a ty) vs := by
  match vs with
  | [] => exact ⟨none, fun s f => by rw [do_app.eq_def]; rfl⟩
  | [_] => exact ⟨none, fun s f => by rw [do_app.eq_def]; rfl⟩
  | _ :: _ :: _ :: _ => exact ⟨none, fun s f => by rw [do_app.eq_def]; rfl⟩
  | [x, y] =>
    refine ⟨match do_test a ty x y with | Eq_type_error => none | Eq_val b => some (Rval (Boolv b)), fun s f => ?_⟩
    have e : ∀ {ψ : Type} (s : List (store_v v)) (f : ffi_state ψ), do_app (s, f) (.Test a ty) [x, y] =
        match do_test a ty x y with | Eq_type_error => none | Eq_val b => some ((s, f), Rval (Boolv b)) := by
      intro ψ s f; rw [do_app.eq_def]; dsimp only; try rfl
    rw [e]; cases do_test a ty x y <;> rfl

theorem appVfrom (vs : List v) : Frame .VfromList vs := by
  match vs with
  | [] => exact ⟨none, fun s f => by rw [do_app.eq_def]; rfl⟩
  | _ :: _ :: _ => exact ⟨none, fun s f => by rw [do_app.eq_def]; rfl⟩
  | [x] =>
    refine ⟨match v_to_list x with | none => none | some l => some (Rval (Vectorv l)), fun s f => ?_⟩
    have e : ∀ {ψ : Type} (s : List (store_v v)) (f : ffi_state ψ), do_app (s, f) .VfromList [x] =
        match v_to_list x with | some l => some ((s, f), Rval (Vectorv l)) | none => none := by
      intro ψ s f; rw [do_app.eq_def]; dsimp only; try rfl
    rw [e]; cases v_to_list x <;> rfl

theorem indep {e : exp} (h : Pure e) : ∀ env : sem_env v, Indep [e] env := by
  induction h with
  | lit l => exact fun env => ⟨Rval [Litv l], fun t => by rw [evaluate]⟩
  | ident n =>
    intro env
    cases hh : nsLookup env.v n with
    | none => exact ⟨Rerr (Rabort Rtype_error), fun t => by rw [evaluate]; simp [hh]⟩
    | some x => exact ⟨Rval [x], fun t => by rw [evaluate]; simp [hh]⟩
  | fn x e => exact fun env => ⟨Rval [Closure env x e], fun t => by rw [evaluate]⟩
  | con cn es _ ih =>
    intro env
    obtain ⟨r, hr⟩ := list (REVERSE es) env (fun e he => ih e (by simpa using he) env)
    by_cases hc : do_con_check env.c cn (LENGTH es)
    · cases r with
      | Rerr x => exact ⟨Rerr x, fun t => by rw [evaluate]; simp [hc, hr]⟩
      | Rval vs =>
        cases hb : build_conv env.c cn (REVERSE vs) with
        | none => exact ⟨Rerr (Rabort Rtype_error), fun t => by rw [evaluate]; simp [hc, hr, hb]⟩
        | some x => exact ⟨Rval [x], fun t => by rw [evaluate]; simp [hc, hr, hb]⟩
    · exact ⟨Rerr (Rabort Rtype_error), fun t => by rw [evaluate]; simp [hc]⟩
  | arith a ty es _ ih =>
    intro env
    refine app _ _ _ (list (REVERSE es) env (fun e he => ih e (by simpa using he) env)) (by simp) (by simp) (by simp) (by simp) ?_
    intro vs
    exact appArith a ty vs
  | test a ty es _ ih =>
    intro env
    refine app _ _ _ (list (REVERSE es) env (fun e he => ih e (by simpa using he) env)) (by simp) (by simp) (by simp) (by simp) ?_
    intro vs
    exact appTest a ty vs
  | vfrom es _ ih =>
    intro env
    refine app _ _ _ (list (REVERSE es) env (fun e he => ih e (by simpa using he) env)) (by simp) (by simp) (by simp) (by simp) ?_
    intro vs
    exact appVfrom vs
  | letp x a b _ _ iha ihb =>
    intro env
    obtain ⟨r, hr⟩ := iha env
    cases r with
    | Rerr y => exact ⟨Rerr y, fun t => by
          rw [evaluate]; split <;> rename_i heq <;> first
            | (rw [hr, fc] at heq; cases heq <;> simp [hr]; done)
            | (simp [hr, fc]; done)
            | exact (heq _ _ (by rw [hr, fc])).elim⟩
    | Rval w =>
      obtain ⟨r2, h2⟩ := ihb { env with v := nsOptBind x (HD w) env.v }
      exact ⟨r2, fun t => by
          rw [evaluate]; split <;> rename_i heq <;> first
            | (rw [hr, fc] at heq; cases heq <;> simp [hr, h2]; done)
            | (simp [hr, fc]; done)
            | exact (heq _ _ (by rw [hr, fc])).elim⟩
  | ifp a b c _ _ _ iha ihb ihc =>
    intro env
    obtain ⟨r, hr⟩ := iha env
    cases r with
    | Rerr y => exact ⟨Rerr y, fun t => by
        rw [evaluate]; split <;> rename_i heq <;> rw [hr, fc] at heq <;> cases heq <;> rfl⟩
    | Rval w =>
      cases hd : do_if (HD w) b c with
      | none => exact ⟨Rerr (Rabort Rtype_error), fun t => by
          rw [evaluate]; split <;> rename_i heq <;> rw [hr, fc] at heq <;> cases heq
          split <;> rename_i hh <;> rw [hd] at hh <;> cases hh <;> rfl⟩
      | some e =>
        have he : Indep [e] env := by
          have : e = b ∨ e = c := by
            unfold do_if at hd; split at hd <;> (try split at hd) <;> simp_all
          cases this with
          | inl h => exact h ▸ ihb env
          | inr h => exact h ▸ ihc env
        obtain ⟨r2, h2⟩ := he
        exact ⟨r2, fun t => by
          rw [evaluate]; split <;> rename_i heq <;> rw [hr, fc] at heq <;> cases heq
          split <;> rename_i hh <;> rw [hd] at hh <;> cases hh
          exact h2 t⟩
  | lannot a l _ ih =>
    intro env
    obtain ⟨r, hr⟩ := ih env
    exact ⟨r, fun t => by simp only [evaluate]; exact hr t⟩
  | tannot a l _ ih =>
    intro env
    obtain ⟨r, hr⟩ := ih env
    exact ⟨r, fun t => by simp only [evaluate]; exact hr t⟩

/-- the chain step of a computed value, from any successful evaluation of its expression -/
theorem valStep {φ ψ : Type} {env : sem_env v} {e : exp} {x : v} {l : locs} {n : mlstring} (hp : Pure e)
    (hn : evaluateProps.no_ptr_eq e) (h : ∃ (s1 s2 : state ψ), eval_rel s1 env e s2 x) (s : state φ) :
    Decls env s [Dlet l (Pvar n) e] (write n x empty_env) s := by
  obtain ⟨r, hr⟩ := indep hp env
  obtain ⟨s1, s2, hc, k1, k2, he⟩ := h
  rw [hr] at he
  injection he with _ he
  exact (Decls_Dlet ..).mpr ⟨hn, x, ⟨rfl, 0, 0, by rw [hr, he]⟩, rfl⟩
end M22V
