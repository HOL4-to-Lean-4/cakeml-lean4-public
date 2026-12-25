import CakeML.Aux.M10PartB.ListRelations

/-! Step equations for `closSem.evaluate` written with a bind on results, and relational
versions of the bind, used by the simulation proofs. -/

open Classical
noncomputable section
namespace Aux.M10PartB
open HOL closLang closSem closProps backend_common
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error Rtimeout_error)
open semanticPrimitivesProps (result_rel exc_rel)
open misc (lookup_vars shift_seq)
set_option maxHeartbeats 4000000

variable {κ κ' φ : Type}

abbrev Out (κ φ : Type) := result (List v) v × state κ φ

def bindR (p : Out κ φ) (f : List v → state κ φ → Out κ φ) : Out κ φ :=
  match p with
  | (.Rval vs, s) => f vs s
  | (.Rerr e, s) => (Rerr e, s)

def bindE (p : Out κ φ) (f : v → state κ φ → Out κ φ) : Out κ φ :=
  match p with
  | (.Rval vs, s) => (Rval vs, s)
  | (.Rerr (.Rraise x), s) => f x s
  | (.Rerr (.Rabort a), s) => (Rerr (Rabort a), s)

def failR (s : state κ φ) : Out κ φ := (Rerr (Rabort Rtype_error), s)

def closEnv (w : Option (List Nat)) (env : List v) : Option (List v) :=
  match w with
  | none => some env
  | some vs => lookup_vars vs env

def installStep (vs : List v) (s : state κ φ) : Out κ φ :=
  match do_install (REVERSE vs) s with
  | (.Rval es, s) => bindR (evaluate (es, [], s)) fun vs s => (Rval [LAST vs], s)
  | (.Rerr e, s) => (Rerr e, s)

def forceStep (vs : List v) (s : state κ φ) : Out κ φ :=
  match dest_thunk vs s.refs with
  | .BadRef => failR s
  | .NotThunk => failR s
  | .IsThunk .Evaluated w => (Rval [w], s)
  | .IsThunk .NotEvaluated w =>
    bindR (evaluate ([AppUnit (closLang.Var .None 0)], [w], s)) fun vs2 s =>
      match update_thunk vs s.refs vs2 with
      | none => failR s
      | some refs => (Rval vs2, { s with refs := refs })

def appStep (op : closLang.op) (vs : List v) (s : state κ φ) : Out κ φ :=
  match do_app op (REVERSE vs) s with
  | .Rval (x, s) => (Rval [x], s)
  | .Rerr e => (Rerr e, s)

def opStep (op : closLang.op) (vs : List v) (s : state κ φ) : Out κ φ :=
  if op = Install then installStep vs s
  else if op = ThunkOp ast.ForceThunk then forceStep vs s
  else appStep op vs s

theorem ev_nil (env : List v) (s : state κ φ) : evaluate ([], env, s) = (Rval [], s) :=
  evaluate_def.1 s env

theorem ev_cons (x y : exp) (xs : List exp) (env : List v) (s : state κ φ) :
    evaluate (x :: y :: xs, env, s) = bindR (evaluate ([x], env, s)) fun v1 s1 =>
      bindR (evaluate (y :: xs, env, s1)) fun vs s2 => (Rval (HD v1 :: vs), s2) := by
  rw [evaluate_def.2.1]
  rcases evaluate ([x], env, s) with ⟨_ | _, s1⟩ <;> rfl

theorem ev_var (t : tra) (n : Nat) (env : List v) (s : state κ φ) :
    evaluate ([closLang.Var t n], env, s) =
      if n < LENGTH env then (Rval [EL n env], s) else failR s :=
  evaluate_def.2.2.1 t s n env

theorem ev_if (t : tra) (x y z : exp) (env : List v) (s : state κ φ) :
    evaluate ([If t x y z], env, s) = bindR (evaluate ([x], env, s)) fun vs s1 =>
      if Boolv True = HD vs then evaluate ([y], env, s1)
      else if Boolv False = HD vs then evaluate ([z], env, s1) else failR s1 := by
  rw [evaluate_def.2.2.2.1]; rfl

theorem ev_let (t : tra) (xs : List exp) (x : exp) (env : List v) (s : state κ φ) :
    evaluate ([Let t xs x], env, s) = bindR (evaluate (xs, env, s)) fun vs s1 =>
      evaluate ([x], vs ++ env, s1) := by
  rw [evaluate_def.2.2.2.2.1]; rfl

theorem ev_raise (t : tra) (x : exp) (env : List v) (s : state κ φ) :
    evaluate ([closLang.Raise t x], env, s) = bindR (evaluate ([x], env, s)) fun vs s1 =>
      (Rerr (Rraise (HD vs)), s1) := by
  rw [evaluate_def.2.2.2.2.2.1]; rfl

theorem ev_handle (t : tra) (x y : exp) (env : List v) (s : state κ φ) :
    evaluate ([closLang.Handle t x y], env, s) = bindE (evaluate ([x], env, s)) fun w s1 =>
      evaluate ([y], w :: env, s1) := by
  rw [evaluate_def.2.2.2.2.2.2.1]; rfl

theorem ev_op (t : tra) (op : closLang.op) (xs : List exp) (env : List v) (s : state κ φ) :
    evaluate ([Op t op xs], env, s) = bindR (evaluate (xs, env, s)) (opStep op) := by
  rw [evaluate_def.2.2.2.2.2.2.2.1]
  rcases evaluate (xs, env, s) with ⟨_ | _, s1⟩ <;> simp only [bindR]
  unfold opStep
  split
  · unfold installStep; rfl
  · split
    · unfold forceStep; rfl
    · unfold appStep; rfl

theorem ev_fn (t : mlstring.mlstring) (l : Option Nat) (w : Option (List Nat)) (n : Nat) (x : exp)
    (env : List v) (s : state κ φ) :
    evaluate ([closLang.Fn t l w n x], env, s) =
      if n ≤ s.max_app ∧ n ≠ 0 then
        match closEnv w env with
        | none => failR s
        | some env' => (Rval [Closure l [] env' n x], s)
      else failR s := by
  rw [evaluate_def.2.2.2.2.2.2.2.2.1]
  cases w <;> simp only [closEnv] <;> rfl

theorem ev_letrec (t : List mlstring.mlstring) (l : Option Nat) (w : Option (List Nat))
    (fs : List (Nat × exp)) (x : exp) (env : List v) (s : state κ φ) :
    evaluate ([closLang.Letrec t l w fs x], env, s) =
      if EVERY (fun p : Nat × exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fs then
        match closEnv w env with
        | none => failR s
        | some e => evaluate ([x], GENLIST (Recclosure l [] e fs) (LENGTH fs) ++ env, s)
      else failR s := by
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.1]
  split
  · cases w with
    | none => simp only [closEnv]
    | some vs =>
      simp only [closEnv]
      cases lookup_vars vs env <;> simp only [OPTION_MAP] <;> rfl
  · rfl

theorem ev_app (t : tra) (l : Option Nat) (x : exp) (xs : List exp) (env : List v) (s : state κ φ) :
    evaluate ([closLang.App t l x xs], env, s) =
      if LENGTH xs > 0 then
        bindR (evaluate (xs, env, s)) fun ws s1 =>
          bindR (evaluate ([x], env, s1)) fun y s2 => evaluate_app l (HD y) ws s2
      else failR s := by
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
  split
  · rcases evaluate (xs, env, s) with ⟨_ | _, s1⟩ <;> rfl
  · rfl

theorem ev_tick (t : tra) (x : exp) (env : List v) (s : state κ φ) :
    evaluate ([Tick t x], env, s) =
      if s.clock = 0 then (Rerr (Rabort Rtimeout_error), s) else evaluate ([x], env, dec_clock 1 s) :=
  evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1 x t s env

theorem ev_call (t : tra) (k d : Nat) (xs : List exp) (env : List v) (s : state κ φ) :
    evaluate ([Call t k d xs], env, s) = bindR (evaluate (xs, env, s)) fun vs s =>
      match find_code d vs s.code with
      | none => failR s
      | some (args, e) =>
        if s.clock < k + 1 then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
        else evaluate ([e], args, dec_clock (k + 1) s) := by
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rcases evaluate (xs, env, s) with ⟨_ | _, s1⟩ <;> simp only [bindR] <;> rfl

theorem ev_app_nil (l : Option Nat) (f : v) (s : state κ φ) :
    evaluate_app l f [] s = (Rval [f], s) := evaluate_app_NIL

theorem ev_single {x : exp} {env : List v} {s t : state κ φ} {vs : List v}
    (h : evaluate ([x], env, s) = (Rval vs, t)) : ∃ w, vs = [w] := by
  have hl := evaluate_IMP_LENGTH h
  cases vs with
  | nil => simp [LENGTH] at hl
  | cons a l => cases l with
    | nil => exact ⟨a, rfl⟩
    | cons b l => simp [LENGTH] at hl

theorem ev_app_cons (l : Option Nat) (f a : v) (as : List v) (s : state κ φ) :
    evaluate_app l f (a :: as) s =
      match dest_closure s.max_app l f (a :: as) with
      | none => failR s
      | some (.Partial_app w) =>
        if s.clock < LENGTH (a :: as) then (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
        else (Rval [w], dec_clock (LENGTH (a :: as)) s)
      | some (.Full_app e env rest) =>
        if s.clock < LENGTH (a :: as) - LENGTH rest then
          (Rerr (Rabort Rtimeout_error), { s with clock := 0 })
        else bindR (evaluate ([e], env, dec_clock (LENGTH (a :: as) - LENGTH rest) s)) fun vs s1 =>
          evaluate_app l (HD vs) rest s1 := by
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  cases dest_closure s.max_app l f (a :: as) with
  | none => rfl
  | some k =>
    cases k with
    | Partial_app w => rfl
    | Full_app e env rest =>
      simp only
      split
      · rfl
      · rcases h : evaluate ([e], env, dec_clock (LENGTH (a :: as) - LENGTH rest) s) with ⟨r | _, s1⟩
        · obtain ⟨w, rfl⟩ := ev_single h
          rfl
        · rfl

/-- `closSem.evaluate_ind` with curried predicates and simplified hypotheses. -/
theorem ev_ind (P : List exp → List v → state κ φ → Prop)
    (Q : Option Nat → v → List v → state κ φ → Prop)
    (nil : ∀ env s, P [] env s)
    (cons : ∀ x y xs env s, P [x] env s →
      (∀ vs s1, evaluate ([x], env, s) = (Rval vs, s1) → P (y :: xs) env s1) → P (x :: y :: xs) env s)
    (var : ∀ t n env s, P [closLang.Var t n] env s)
    (ite : ∀ t x y z env s, P [x] env s →
      (∀ vs s1, evaluate ([x], env, s) = (Rval vs, s1) → Boolv True = HD vs → P [y] env s1) →
      (∀ vs s1, evaluate ([x], env, s) = (Rval vs, s1) → Boolv True ≠ HD vs → Boolv False = HD vs →
        P [z] env s1) → P [If t x y z] env s)
    (lets : ∀ t xs x env s, P xs env s →
      (∀ vs s1, evaluate (xs, env, s) = (Rval vs, s1) → P [x] (vs ++ env) s1) → P [Let t xs x] env s)
    (raise : ∀ t x env s, P [x] env s → P [closLang.Raise t x] env s)
    (handle : ∀ t x y env s, P [x] env s →
      (∀ w s1, evaluate ([x], env, s) = (Rerr (Rraise w), s1) → P [y] (w :: env) s1) →
      P [closLang.Handle t x y] env s)
    (op : ∀ t op xs env s, P xs env s →
      (∀ vs s1 es s2, evaluate (xs, env, s) = (Rval vs, s1) → op = Install →
        do_install (REVERSE vs) s1 = (Rval es, s2) → P es [] s2) →
      (∀ vs s1 w, evaluate (xs, env, s) = (Rval vs, s1) → op = ThunkOp ast.ForceThunk →
        dest_thunk vs s1.refs = IsThunk ast.NotEvaluated w →
        P [AppUnit (closLang.Var .None 0)] [w] s1) → P [Op t op xs] env s)
    (fn : ∀ t l w n x env s, P [closLang.Fn t l w n x] env s)
    (letrec : ∀ t l w fs x env s,
      (∀ e, EVERY (fun p : Nat × exp => p.1 ≤ s.max_app ∧ p.1 ≠ 0) fs → closEnv w env = some e →
        P [x] (GENLIST (Recclosure l [] e fs) (LENGTH fs) ++ env) s) →
      P [closLang.Letrec t l w fs x] env s)
    (app : ∀ t l x xs env s, (LENGTH xs > 0 → P xs env s) →
      (∀ ws s1, LENGTH xs > 0 → evaluate (xs, env, s) = (Rval ws, s1) → P [x] env s1) →
      (∀ ws s1 y s2, LENGTH xs > 0 → evaluate (xs, env, s) = (Rval ws, s1) →
        evaluate ([x], env, s1) = (Rval y, s2) → Q l (HD y) ws s2) → P [closLang.App t l x xs] env s)
    (tick : ∀ t x env s, (s.clock ≠ 0 → P [x] env (dec_clock 1 s)) → P [Tick t x] env s)
    (call : ∀ t k d xs env s, P xs env s →
      (∀ vs s1 args e, evaluate (xs, env, s) = (Rval vs, s1) → find_code d vs s1.code = some (args, e) →
        ¬ s1.clock < k + 1 → P [e] args (dec_clock (k + 1) s1)) → P [Call t k d xs] env s)
    (app_nil : ∀ l f s, Q l f [] s)
    (app_cons : ∀ l f a as s,
      (∀ e env rest, dest_closure s.max_app l f (a :: as) = some (Full_app e env rest) →
        ¬ s.clock < LENGTH (a :: as) - LENGTH rest →
        P [e] env (dec_clock (LENGTH (a :: as) - LENGTH rest) s)) →
      (∀ e env rest vs s1, dest_closure s.max_app l f (a :: as) = some (Full_app e env rest) →
        ¬ s.clock < LENGTH (a :: as) - LENGTH rest →
        evaluate ([e], env, dec_clock (LENGTH (a :: as) - LENGTH rest) s) = (Rval vs, s1) →
        Q l (HD vs) rest s1) → Q l f (a :: as) s) :
    (∀ xs env s, P xs env s) ∧ ∀ l f args s, Q l f args s := by
  have h := evaluate_ind (κ := κ) (φ := φ) (fun p => P p.1 p.2.1 p.2.2) Q
    ⟨nil,
     fun x y xs env s ⟨h1, h2⟩ => cons x y xs env s h2 (fun vs s1 he => h1 _ s1 vs ⟨he, rfl⟩),
     var,
     fun t x y z env s ⟨h1, h2, h3⟩ => ite t x y z env s h3
       (fun vs s1 he hb => h2 _ s1 vs ⟨he, rfl, hb⟩)
       (fun vs s1 he hb hc => h1 _ s1 vs ⟨he, rfl, hb, hc⟩),
     fun t xs x env s ⟨h1, h2⟩ => lets t xs x env s h2 (fun vs s1 he => h1 _ s1 vs ⟨he, rfl⟩),
     raise,
     fun t x y env s ⟨h1, h2⟩ => handle t x y env s h2 (fun w s1 he => h1 _ s1 _ w ⟨he, rfl, rfl⟩),
     fun t o xs env s ⟨h1, h2, h3⟩ => op t o xs env s h3
       (fun vs s1 es s2 he ho hi => h1 _ s1 vs _ s2 es ⟨he, rfl, ho, hi, rfl⟩)
       (fun vs s1 w he ho hi => h2 _ s1 vs _ w ⟨he, rfl, (by rw [ho]; simp), ho, hi, rfl⟩),
     fn,
     fun t l w fs x env s h1 => letrec t l w fs x env s (by
       intro e he hw
       apply h1 _ _ _ ⟨he, rfl, rfl, ?_⟩
       cases w with
       | none => cases hw; rfl
       | some vs => simp only [closEnv] at hw; simp only [hw, OPTION_MAP]),
     fun t l x xs env s ⟨h1, h2, h3⟩ => app t l x xs env s h3
       (fun ws s1 hl he => h2 _ s1 ws ⟨hl, he, rfl⟩)
       (fun ws s1 y s2 hl he hx => h1 _ s1 ws _ s2 y ⟨hl, he, rfl, hx, rfl⟩),
     tick,
     fun t k d xs env s ⟨h1, h2⟩ => call t k d xs env s h2
       (fun vs s1 args e he hf hc => h1 _ s1 vs _ args e ⟨he, rfl, hf, rfl, hc⟩),
     app_nil,
     fun l f a as s ⟨h1, h2⟩ => app_cons l f a as s
       (fun e env rest hd hc => h2 _ e env rest ⟨hd, rfl, hc⟩)
       (fun e env rest vs s1 hd hc he => by
         obtain ⟨w, rfl⟩ := ev_single he
         exact h1 _ e env rest _ s1 _ w [] ⟨hd, rfl, hc, he, rfl, rfl, rfl⟩)⟩
  exact ⟨fun xs env s => h.1 (xs, env, s), h.2⟩

/-! ### Relational bind -/

/-- `E` tells if a type error on the left is allowed to be unrelated. -/
def okR (E : Prop) (V : v → v → Prop) (S : state κ φ → state κ' φ → Prop)
    (p : Out κ φ) (q : Out κ' φ) : Prop :=
  (E ∧ p.1 = Rerr (Rabort Rtype_error)) ∨ (result_rel (LIST_REL V) V p.1 q.1 ∧ S p.2 q.2)

variable {E : Prop} {V : v → v → Prop} {S : state κ φ → state κ' φ → Prop}

theorem okR_fail {s : state κ φ} {t : state κ' φ} (h : S s t) : okR E V S (failR s) (failR t) :=
  Or.inr ⟨rfl, h⟩

theorem okR_val {s : state κ φ} {t : state κ' φ} {vs ws : List v} (hv : LIST_REL V vs ws) (h : S s t) :
    okR E V S (Rval vs, s) (Rval ws, t) := Or.inr ⟨hv, h⟩

theorem okR_raise {s : state κ φ} {t : state κ' φ} {x y : v} (hv : V x y) (h : S s t) :
    okR E V S (Rerr (Rraise x), s) (Rerr (Rraise y), t) := Or.inr ⟨hv, h⟩

theorem okR_abort {s : state κ φ} {t : state κ' φ} (a : abort) (h : S s t) :
    okR E V S (Rerr (Rabort a), s) (Rerr (Rabort a), t) := Or.inr ⟨rfl, h⟩

theorem okR_err {s : state κ φ} {t : state κ' φ} {a b : error_result v} (hv : exc_rel V a b) (h : S s t) :
    okR E V S (Rerr a, s) (Rerr b, t) := Or.inr ⟨hv, h⟩

theorem okR_bind {p : Out κ φ} {q : Out κ' φ} {f : List v → state κ φ → Out κ φ}
    {g : List v → state κ' φ → Out κ' φ} (h : okR E V S p q)
    (hk : ∀ vs ws s t, p = (Rval vs, s) → q = (Rval ws, t) → LIST_REL V vs ws → S s t →
      okR E V S (f vs s) (g ws t)) : okR E V S (bindR p f) (bindR q g) := by
  rcases p with ⟨vs | e, s⟩ <;> rcases q with ⟨ws | e', t⟩
  · rcases h with ⟨_, h⟩ | ⟨h, hs⟩
    · cases h
    · exact hk vs ws s t rfl rfl h hs
  · rcases h with ⟨_, h⟩ | ⟨h, hs⟩
    · cases h
    · exact False.elim h
  · rcases h with h | ⟨h, hs⟩
    · exact Or.inl h
    · exact False.elim h
  · rcases h with h | ⟨h, hs⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hs⟩

theorem okR_bindE {p : Out κ φ} {q : Out κ' φ} {f : v → state κ φ → Out κ φ}
    {g : v → state κ' φ → Out κ' φ} (h : okR E V S p q)
    (hk : ∀ x y s t, p = (Rerr (Rraise x), s) → q = (Rerr (Rraise y), t) → V x y → S s t →
      okR E V S (f x s) (g y t)) : okR E V S (bindE p f) (bindE q g) := by
  rcases p with ⟨vs | (x | a), s⟩
  · rcases h with ⟨_, h⟩ | ⟨h, hs⟩
    · cases h
    · rcases q with ⟨ws | (y | b), t⟩
      · exact Or.inr ⟨h, hs⟩
      · exact False.elim h
      · exact False.elim h
  · rcases h with ⟨_, h⟩ | ⟨h, hs⟩
    · cases h
    · rcases q with ⟨ws | (y | b), t⟩
      · exact False.elim h
      · exact hk x y s t rfl rfl h hs
      · exact False.elim h
  · rcases h with h | ⟨h, hs⟩
    · exact Or.inl h
    · rcases q with ⟨ws | (y | b), t⟩
      · exact False.elim h
      · exact False.elim h
      · exact Or.inr ⟨h, hs⟩

theorem okR_head {vs ws : List v} {x : exp} {env : List v} {s t : state κ φ}
    (h : LIST_REL V vs ws) (he : evaluate ([x], env, s) = (Rval vs, t)) : V (HD vs) (HD ws) := by
  obtain ⟨w, rfl⟩ := ev_single he
  cases ws with
  | nil => exact False.elim h
  | cons a l => exact h.1

/-- The same clock on both sides, for the end-to-end theorems. -/
theorem okR_result {p : Out κ φ} {q : Out κ' φ} (h : okR E V S p q)
    (hn : p.1 ≠ Rerr (Rabort Rtype_error)) :
    result_rel (LIST_REL V) V p.1 q.1 ∧ S p.2 q.2 :=
  h.resolve_left fun hh => hn hh.2

theorem result_rel_weaken {R1 R1' : List v → List v → Prop} {R2 R2' : v → v → Prop}
    {r q : result (List v) v} (h1 : ∀ x y, R1 x y → R1' x y) (h2 : ∀ x y, R2 x y → R2' x y)
    (h : result_rel R1 R2 r q) : result_rel R1' R2' r q := by
  rcases r with _ | (_ | _) <;> rcases q with _ | (_ | _) <;>
    first | exact h1 _ _ h | exact h2 _ _ h | exact h

/-- Everything `do_install` can do. -/
theorem install_inv {vs : List v} {s t : state κ φ} {r : result (List exp) v}
    (h : do_install vs s = (r, t)) :
    (r = Rerr (Rabort Rtype_error) ∧ t = s) ∨
    ((r = Rerr (Rabort Rtimeout_error) ∧ s.clock = 0 ∨ r = Rval (s.compile_oracle 0).2.1 ∧ s.clock ≠ 0) ∧
      (s.compile_oracle 0).2.1 ≠ [] ∧
      DISJOINT (FDOM s.code) (LIST_TO_SET (MAP Prod.fst (s.compile_oracle 0).2.2)) ∧
      ALL_DISTINCT (MAP Prod.fst (s.compile_oracle 0).2.2) ∧
      (∃ bytes data, s.compile (s.compile_oracle 0).1 (s.compile_oracle 0).2 =
        some (bytes, data, (s.compile_oracle 1).1)) ∧
      t = { s with
            code := FUPDATE_LIST s.code (s.compile_oracle 0).2.2
            compile_oracle := shift_seq 1 s.compile_oracle
            ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle
            clock := s.clock - 1 }) := by
  have bad (h : ((Rerr (Rabort Rtype_error), s) : result (List exp) v × state κ φ) = (r, t)) :
      r = Rerr (Rabort Rtype_error) ∧ t = s := by
    cases h; exact ⟨rfl, rfl⟩
  unfold do_install at h
  split at h
  · split at h
    · rename_i bytes data _ _
      dsimp only at h
      split at h
      · rename_i hd
        split at h
        · rename_i b' d' c' hcomp
          by_cases hg : bytes = b' ∧ data = d' ∧ (shift_seq 1 s.compile_oracle 0).1 = c' ∧ (s.compile_oracle 0).2.1 ≠ []
          · rw [if_pos hg] at h
            right
            have hcfg : (s.compile_oracle 1).1 = c' := hg.2.2.1
            by_cases hz : s.clock = 0
            · rw [if_pos hz] at h
              cases h
              exact ⟨Or.inl ⟨rfl, hz⟩, hg.2.2.2, hd.1, hd.2, ⟨_, _, by rw [hcfg]; exact hcomp⟩, rfl⟩
            · rw [if_neg hz] at h
              cases h
              exact ⟨Or.inr ⟨rfl, hz⟩, hg.2.2.2, hd.1, hd.2, ⟨_, _, by rw [hcfg]; exact hcomp⟩, rfl⟩
          · rw [if_neg hg] at h; exact Or.inl (bad h)
        · exact Or.inl (bad h)
      · exact Or.inl (bad h)
    · exact Or.inl (bad h)
  · exact Or.inl (bad h)

theorem install_err {vs : List v} {s t : state κ φ} {e : error_result v}
    (h : do_install vs s = (Rerr e, t)) :
    e = Rabort Rtype_error ∨ e = Rabort Rtimeout_error := by
  rcases install_inv h with ⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩
  · cases h; exact Or.inl rfl
  · cases h; exact Or.inr rfl
  · cases h

theorem install_ne {vs : List v} {s t : state κ φ} {es : List exp}
    (h : do_install vs s = (Rval es, t)) : es ≠ [] := by
  rcases install_inv h with ⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨h, _⟩, h2, _⟩
  · cases h
  · cases h
  · cases h; exact h2

theorem install_max_app {vs : List v} {s t : state κ φ} {r : result (List exp) v}
    (h : do_install vs s = (r, t)) : t.max_app = s.max_app := by
  rcases install_inv h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl

theorem bindR_assoc (p : Out κ φ) (f g : List v → state κ φ → Out κ φ) :
    bindR (bindR p f) g = bindR p fun vs s => bindR (f vs s) g := by
  rcases p with ⟨_ | _, s⟩ <;> rfl

theorem fmap_rel_empty {α β γ : Type} [Nonempty β] [Nonempty γ] (R : β → γ → Prop) :
    fmap_rel R (FEMPTY : fmap α β) (FEMPTY : fmap α γ) := by
  apply (related_fmap_iff _ _ _).mpr
  intro n; trivial

theorem bool_rel (hv : simple_val_rel V) (b : Prop) {x y : v} (h : V x y) :
    (Boolv b = x) = (Boolv b = y) := by
  apply propext
  constructor
  · rintro rfl; exact ((simple_val_rel_Boolv hv).1 h).symm
  · rintro rfl; exact ((simple_val_rel_Boolv hv).2 h).symm

/-! ### Operators -/

theorem okR_appStep (hv : simple_val_rel V) (hs : simple_state_rel V S) (op : closLang.op)
    {vs ws : List v} {s : state κ φ} {t : state κ' φ} (hl : LIST_REL V vs ws) (hr : S s t) :
    okR E V S (appStep op vs s) (appStep op ws t) := by
  have hh := simple_val_rel_do_app (opp := op) (s := s) (t := t) ⟨hv, hs⟩ ⟨hr, related_reverse hl⟩
  unfold appStep
  cases hx : do_app op (REVERSE vs) s with
  | Rval p =>
    rw [hx] at hh
    obtain ⟨y, t1, hy, ht, he⟩ := hh
    rw [he]
    exact okR_val ⟨hy, True.intro⟩ ht
  | Rerr e =>
    rw [hx] at hh
    obtain ⟨e2, he, hx⟩ := hh
    rw [he]
    exact okR_err hx hr

theorem okR_force (hv : simple_val_rel V) (hs : simple_state_rel V S)
    {vs ws : List v} {s : state κ φ} {t : state κ' φ} (hl : LIST_REL V vs ws) (hr : S s t)
    (hk : ∀ x y, dest_thunk vs s.refs = IsThunk ast.NotEvaluated x → V x y →
      okR E V S (evaluate ([AppUnit (closLang.Var .None 0)], [x], s))
        (evaluate ([AppUnit (closLang.Var .None 0)], [y], t))) :
    okR E V S (forceStep vs s) (forceStep ws t) := by
  have dflt (h1 : dest_thunk vs s.refs = NotThunk) (h2 : dest_thunk ws t.refs = NotThunk) :
      okR E V S (forceStep vs s) (forceStep ws t) := by
    unfold forceStep; rw [h1, h2]; exact okR_fail hr
  cases vs with
  | nil => cases ws with
    | nil => exact dflt rfl rfl
    | cons _ _ => exact False.elim hl
  | cons x xs => cases ws with
    | nil => exact False.elim hl
    | cons y ys => cases xs with
      | cons x' xs => cases ys with
        | nil => exact False.elim hl.2
        | cons y' ys => exact dflt (by cases x <;> rfl) (by cases y <;> rfl)
      | nil => cases ys with
        | cons y' ys => exact False.elim hl.2
        | nil =>
          have hxy := hl.1
          by_cases hp : ∃ b p, x = RefPtr b p
          · obtain ⟨b, p, rfl⟩ := hp
            have hy := _root_.Aux.M9PartB.flipSimple hv
            have hyx : y = RefPtr b p := (hy.2.2.2.2.1 y p b).mp hxy
            subst hyx
            have hflip := _root_.Aux.M9PartB.flipState hs
            unfold forceStep
            cases hf : FLOOKUP s.refs p with
            | none =>
              have hn : FLOOKUP t.refs p = none := hflip.1 t s p ⟨hf, hr⟩
              simp only [dest_thunk, hf, hn]
              exact okR_fail hr
            | some r =>
              cases r with
              | ByteArray bs =>
                have h2 := hflip.2.1 bs s t p ⟨hf, hr⟩
                simp only [dest_thunk, hf, h2]
                exact okR_fail hr
              | ValueArray bs =>
                obtain ⟨w, h2, hw⟩ := hflip.2.2.1 bs s t p ⟨hf, hr⟩
                simp only [dest_thunk, hf, h2]
                exact okR_fail hr
              | Thunk m z =>
                obtain ⟨w, h2, hw⟩ := hflip.2.2.2.1 m z s t p ⟨hf, hr⟩
                cases m with
                | Evaluated =>
                  simp only [dest_thunk, hf, h2]
                  by_cases hb : b
                  · simp only [if_pos hb]; exact okR_fail hr
                  · simp only [if_neg hb]; exact okR_val ⟨hw, True.intro⟩ hr
                | NotEvaluated =>
                  by_cases hb : b
                  · simp only [dest_thunk, hf, h2, if_pos hb]; exact okR_fail hr
                  · have hd := hk z w (by simp only [dest_thunk, hf, if_neg hb]) hw
                    simp only [dest_thunk, hf, h2, if_neg hb]
                    apply okR_bind hd
                    intro vs2 ws2 s2 t2 he1 he2 hl2 hr2
                    cases hu : update_thunk [RefPtr b p] s2.refs vs2 with
                    | none =>
                      have hu2 : update_thunk [RefPtr b p] t2.refs ws2 = none := by
                        cases hc : update_thunk [RefPtr b p] t2.refs ws2 with
                        | none => rfl
                        | some rt =>
                          obtain ⟨rs, he, _⟩ := related_update_thunk hy hflip t2 s2 ws2 vs2 b p rt hr2
                            (by simpa only [_root_.Aux.M9PartB.lrFlip] using hl2) hc
                          rw [hu] at he; cases he
                      simp only [hu2]
                      exact okR_fail hr2
                    | some rs =>
                      obtain ⟨rt, he, hr3⟩ := related_update_thunk hv hs s2 t2 vs2 ws2 b p rs hr2 hl2 hu
                      simp only [he]
                      exact okR_val hl2 hr3
          · have h1 : dest_thunk [x] s.refs = NotThunk := by
              cases x <;> first | rfl | exact False.elim (hp ⟨_, _, rfl⟩)
            have h2 : dest_thunk [y] t.refs = NotThunk := by
              cases y with
              | RefPtr b p => exact False.elim (hp ⟨b, p, (hv.2.2.2.2.1 x p b).mp hxy⟩)
              | _ => rfl
            exact dflt h1 h2

theorem related_closEnv (R : v → v → Prop) (w : Option (List Nat)) {xs ys : List v} (h : LIST_REL R xs ys) :
    OPTREL (LIST_REL R) (closEnv w xs) (closEnv w ys) := by
  cases w with
  | none => exact h
  | some vs => exact related_lookup_vars R xs ys vs h

theorem closEnv_length (w : Option (List Nat)) (xs ys : List v) (h : closEnv w xs = some ys) :
    ys.length = (w.map List.length).getD xs.length := by
  cases w with
  | none => cases h; rfl
  | some vs =>
    simp only [closEnv, Option.map_some, Option.getD_some] at h ⊢
    induction vs generalizing ys with
    | nil => cases h; rfl
    | cons i vs ih =>
      simp only [lookup_vars] at h
      split at h
      · split at h
        · cases h
          rename_i ws hw
          simp [ih _ hw]
        · cases h
      · cases h

end Aux.M10PartB
