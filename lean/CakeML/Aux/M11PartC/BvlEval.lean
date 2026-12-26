import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Compiler.Backend.BvlHandle

open Classical
noncomputable section
namespace Aux.M11PartC
open HOL bvl bvlSem bvlProps bvl_handle
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
local notation "evaluate" => bvlSem.evaluate

theorem bvl_ind (P : bvl.exp → Prop) (Q : List bvl.exp → Prop)
    (hvar : ∀ n, P (.Var n)) (hif : ∀ a b c, P a → P b → P c → P (.If a b c))
    (hlet : ∀ xs e, Q xs → P e → P (.Let xs e)) (hraise : ∀ e, P e → P (.Raise e))
    (hhandle : ∀ a b, P a → P b → P (.Handle a b)) (htick : ∀ e, P e → P (.Tick e))
    (hcall : ∀ t d xs, Q xs → P (.Call t d xs)) (hforce : ∀ m n, P (.Force m n))
    (hop : ∀ o xs, Q xs → P (.Op o xs)) (hnil : Q []) (hcons : ∀ x xs, P x → Q xs → Q (x :: xs)) :
    (∀ e, P e) ∧ (∀ xs, Q xs) :=
  ⟨fun e => bvl.exp.rec (motive_1 := P) (motive_2 := Q) hvar hif hlet hraise hhandle htick hcall hforce hop
      hnil hcons e,
   fun xs => bvl.exp.rec_1 (motive_1 := P) (motive_2 := Q) hvar hif hlet hraise hhandle htick hcall hforce hop
      hnil hcons xs⟩

variable {κ φ : Type}

def forceRes (loc : Nat) (w : bvlSem.v) (s : bvlSem.state κ φ) :
    result (List bvlSem.v) bvlSem.v × bvlSem.state κ φ :=
  match dest_thunk w s.refs with
  | .IsThunk .Evaluated x => (Rval [x],s)
  | .IsThunk .NotEvaluated f =>
    match find_code (some loc) [w,f] s.code with
    | none => (Rerr (Rabort Rtype_error),s)
    | some (args,x) =>
      if s.clock = 0 then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
      else evaluate ([x],args,dec_clock 1 s)
  | _ => (Rerr (Rabort Rtype_error),s)

theorem ev_nil (env : List bvlSem.v) (s : bvlSem.state κ φ) : evaluate ([],env,s) = (Rval [],s) :=
  bvlSem.evaluate_def.1 _ _

theorem ev_Var (n : Nat) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Var n],env,s) =
      match env[n]? with | some v => (Rval [v],s) | none => (Rerr (Rabort Rtype_error),s) := by
  rw [bvlSem.evaluate_def.2.2.1]
  by_cases h : n < env.length
  · rw [List.getElem?_eq_getElem h, if_pos h, _root_.Aux.EL_eq n env h]
  · rw [List.getElem?_eq_none (by omega), if_neg h]

theorem ev_If (x1 x2 x3 : bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.If x1 x2 x3],env,s) =
      match evaluate ([x1],env,s) with
      | (.Rval vs, s1) =>
        if Boolv True = HD vs then evaluate ([x2], env, s1) else
        if Boolv False = HD vs then evaluate ([x3], env, s1) else (Rerr (Rabort Rtype_error), s1)
      | (.Rerr e, s1) => (.Rerr e, s1) := by
  rw [bvlSem.evaluate_def.2.2.2.1]
  rcases evaluate ([x1],env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Let (xs : List bvl.exp) (x : bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Let xs x],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs, s1) => evaluate ([x], vs ++ env, s1)
      | (.Rerr e, s1) => (.Rerr e, s1) := by
  rw [bvlSem.evaluate_def.2.2.2.2.1]
  rcases evaluate (xs,env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Raise (x : bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Raise x],env,s) =
      match evaluate ([x],env,s) with
      | (.Rval vs, s1) => (Rerr (Rraise (HD vs)), s1)
      | (.Rerr e, s1) => (.Rerr e, s1) := by
  rw [bvlSem.evaluate_def.2.2.2.2.2.1]
  rcases evaluate ([x],env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Handle (x y : bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Handle x y],env,s) =
      match evaluate ([x],env,s) with
      | (.Rval vs, s1) => (.Rval vs, s1)
      | (.Rerr (.Rraise v), s1) => evaluate ([y],v::env,s1)
      | (.Rerr (.Rabort a), s1) => (.Rerr (.Rabort a), s1) := by
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.1]
  rcases evaluate ([x],env,s) with ⟨_|⟨_|_⟩,_⟩ <;> rfl

theorem ev_Op (o : closLang.op) (xs : List bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Op o xs],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs, s1) =>
        (match do_app o (REVERSE vs) s1 with
          | .Rerr err => (Rerr err,s1)
          | .Rval (x,s) => (Rval [x],s))
      | (.Rerr e, s1) => (.Rerr e, s1) := by
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.1]
  rcases evaluate (xs,env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Tick (x : bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Tick x],env,s) =
      if s.clock = 0 then (Rerr (Rabort Rtimeout_error),s) else evaluate ([x],env,dec_clock 1 s) :=
  bvlSem.evaluate_def.2.2.2.2.2.2.2.2.1 _ _ _

theorem ev_Force (loc n : Nat) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Force loc n],env,s) =
      match env[n]? with | some w => forceRes loc w s | none => (Rerr (Rabort Rtype_error),s) := by
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.1]
  by_cases h : n < env.length
  · rw [List.getElem?_eq_getElem h, if_neg (by simpa using h), _root_.Aux.EL_eq n env h]
    rfl
  · rw [List.getElem?_eq_none (by omega), if_pos h]

theorem ev_Call (t : Nat) (d : Option Nat) (xs : List bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Call t d xs],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs, s) =>
        (match find_code d vs s.code with
          | none => (Rerr (Rabort Rtype_error),s)
          | some (args,x) =>
            if s.clock < t+1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
            else evaluate ([x],args,dec_clock (t+1) s))
      | (.Rerr e, s1) => (.Rerr e, s1) := by
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2]
  rcases evaluate (xs,env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_cons (x : bvl.exp) (xs : List bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate (x::xs,env,s) =
      match evaluate ([x],env,s) with
      | (Rval v,s2) => (match evaluate (xs,env,s2) with
          | (Rval vs,s1) => (Rval (HD v::vs),s1) | (Rerr v8,s1) => (Rerr v8,s1))
      | (Rerr v10,s2) => (Rerr v10,s2) := bvlProps.evaluate_CONS _ _ _ _

theorem ev_len {xs : List bvl.exp} {env : List bvlSem.v} {s s1 : bvlSem.state κ φ} {vs : List bvlSem.v}
    (h : evaluate (xs,env,s) = (.Rval vs,s1)) : vs.length = xs.length :=
  (bvlProps.evaluate_IMP_LENGTH _ _ _ _ _ h).symm

theorem ev_LetNil (x : bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Let [] x],env,s) = evaluate ([x],env,s) := by
  rw [ev_Let, ev_nil]; rfl

/-- a list of expressions that evaluate without effect -/
theorem ev_map {α : Type} (f : α → bvl.exp) (g : α → bvlSem.v) (env : List bvlSem.v) (s : bvlSem.state κ φ)
    (ns : List α) (h : ∀ n ∈ ns, evaluate ([f n],env,s) = (Rval [g n],s)) :
    evaluate (ns.map f,env,s) = (Rval (ns.map g),s) := by
  induction ns with
  | nil => exact ev_nil _ _
  | cons a ns ih =>
    rw [List.map_cons, ev_cons, h a (by simp)]
    simp only
    rw [ih (fun n hn => h n (by simp [hn]))]
    rfl

theorem ev_Const (i : Int) (env : List bvlSem.v) (s : bvlSem.state κ φ) :
    evaluate ([.Op (.IntOp (.Const i)) []],env,s) = (Rval [.Number i],s) := by
  rw [ev_Op, ev_nil]; rfl

theorem do_app_no_raise {o : closLang.op} {vs : List bvlSem.v} {s : bvlSem.state κ φ}
    {a : bvlSem.v} : do_app o vs s ≠ Rerr (Rraise a) := by
  intro h
  rcases bvlProps.do_app_err _ _ _ _ h with h | ⟨_, _, _, h⟩ <;> cases h

/-! can_raise -/

theorem can_raise_both :
    (∀ e (env : List bvlSem.v) (s : bvlSem.state κ φ) a r, evaluate ([e],env,s) = (Rerr (Rraise a),r) → can_raise e) ∧
    (∀ es (env : List bvlSem.v) (s : bvlSem.state κ φ) a r, evaluate (es,env,s) = (Rerr (Rraise a),r) → can_raise1 es) := by
  apply bvl_ind
  · intro n env s a r h
    rw [ev_Var] at h
    split at h <;> cases h
  · intro x y z hx hy hz env s a r h
    rw [ev_If] at h
    rw [can_raise]
    rcases hh : evaluate ([x],env,s) with ⟨vs|e,s1⟩ <;> rw [hh] at h <;> simp only at h
    · split at h
      · exact Or.inr (Or.inl (hy _ _ _ _ h))
      · split at h
        · exact Or.inr (Or.inr (hz _ _ _ _ h))
        · cases h
    · cases h; exact Or.inl (hx _ _ _ _ hh)
  · intro xs e hxs he env s a r h
    rw [ev_Let] at h
    rw [can_raise]
    rcases hh : evaluate (xs,env,s) with ⟨vs|e,s1⟩ <;> rw [hh] at h <;> simp only at h
    · exact Or.inl (he _ _ _ _ h)
    · cases h; exact Or.inr (hxs _ _ _ _ hh)
  · intro e he env s a r h
    rw [can_raise]; trivial
  · intro x y hx hy env s a r h
    rw [ev_Handle] at h
    rw [can_raise]
    split at h
    · cases h
    · exact hy _ _ _ _ h
    · cases h
  · intro e he env s a r h
    rw [ev_Tick] at h
    rw [can_raise]
    split at h
    · cases h
    · exact he _ _ _ _ h
  · intros; rw [can_raise]; trivial
  · intros; rw [can_raise]; trivial
  · intro o xs hxs env s a r h
    rw [ev_Op] at h
    rw [can_raise]
    rcases hh : evaluate (xs,env,s) with ⟨vs|e,s1⟩ <;> rw [hh] at h <;> simp only at h
    · split at h
      · rename_i hd
        cases h
        exact absurd hd do_app_no_raise
      · cases h
    · cases h; exact Or.inr (hxs _ _ _ _ hh)
  · intro env s a r h
    rw [ev_nil] at h; cases h
  · intro x xs hx hxs env s a r h
    rw [ev_cons] at h
    rw [can_raise1]
    rcases hh : evaluate ([x],env,s) with ⟨vs|e,s1⟩ <;> rw [hh] at h <;> simp only at h
    · rcases hh2 : evaluate (xs,env,s1) with ⟨vs|e,s2⟩ <;> rw [hh2] at h <;> simp only at h
      · cases h
      · cases h; exact Or.inr (hxs _ _ _ _ hh2)
    · cases h; exact Or.inl (hx _ _ _ _ hh)

/-! handle_adj_vars -/

theorem adj_vars_0 :
    (∀ x l, handle_adj_vars l 0 x = x) ∧ ∀ x l, handle_adj_vars1 l 0 x = x := by
  apply bvl_ind <;> intros <;> simp_all [handle_adj_vars, handle_adj_vars1]

theorem adj_vars1_length (xs : List bvl.exp) (l d : Nat) : (handle_adj_vars1 l d xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [handle_adj_vars1, ih]

theorem adj_lookup {α : Type} (xs a env : List α) (v : Nat) :
    (xs ++ (a ++ env))[if v < xs.length then v else v + a.length]? = (xs ++ env)[v]? := by
  split
  · rename_i h
    rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rename_i h
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    congr 1; omega

theorem adj_eval :
    (∀ x (xs a env : List bvlSem.v) (r : bvlSem.state κ φ),
      evaluate ([handle_adj_vars xs.length a.length x], xs ++ (a ++ env), r) = evaluate ([x], xs ++ env, r)) ∧
    ∀ x (xs a env : List bvlSem.v) (r : bvlSem.state κ φ),
      evaluate (handle_adj_vars1 xs.length a.length x, xs ++ (a ++ env), r) = evaluate (x, xs ++ env, r) := by
  apply bvl_ind
  · intro n xs a env r
    rw [handle_adj_vars, ev_Var, ev_Var, adj_lookup]
  · intro x y z hx hy hz xs a env r
    simp only [handle_adj_vars, ev_If, hx, hy, hz]
  · intro es e hes he xs a env r
    simp only [handle_adj_vars, ev_Let, hes]
    rcases hh : evaluate (es,xs ++ env,r) with ⟨vs|e,s1⟩ <;> simp only
    have := he (vs ++ xs) a env s1
    rw [List.length_append, ev_len hh, Nat.add_comm es.length] at this
    simpa only [List.append_assoc] using this
  · intro e he xs a env r
    simp only [handle_adj_vars, ev_Raise, he]
  · intro x y hx hy xs a env r
    simp only [handle_adj_vars, ev_Handle, hx]
    rcases hh : evaluate ([x],xs ++ env,r) with ⟨vs|⟨v|_⟩,s1⟩ <;> simp only
    exact hy (v :: xs) a env s1
  · intro e he xs a env r
    simp only [handle_adj_vars, ev_Tick, he]
  · intro t d es hes xs a env r
    simp only [handle_adj_vars, ev_Call, hes]
  · intro m n xs a env r
    rw [handle_adj_vars, ev_Force, ev_Force, adj_lookup]
  · intro o es hes xs a env r
    simp only [handle_adj_vars, ev_Op, hes]
  · intro xs a env r
    simp only [handle_adj_vars1, ev_nil]
  · intro x es hx hes xs a env r
    simp only [handle_adj_vars1]
    rw [ev_cons, ev_cons x]
    simp only [hx, hes]

/-- variant with explicit lengths -/
theorem adj_eval_eq (x : bvl.exp) (l d : Nat) (xs a env : List bvlSem.v) (r : bvlSem.state κ φ)
    (h1 : l = xs.length) (h2 : d = a.length) :
    evaluate ([handle_adj_vars l d x], xs ++ (a ++ env), r) = evaluate ([x], xs ++ env, r) := by
  subst h1 h2; exact adj_eval.1 _ _ _ _ _

theorem adj_eval_shift (x : bvl.exp) (xs : List bvlSem.v) (l : Nat) (a env : List bvlSem.v) (r : bvlSem.state κ φ)
    (h : l ≤ env.length) :
    evaluate ([handle_adj_vars xs.length (l + a.length) x], xs ++ (a ++ env), r) =
      evaluate ([handle_adj_vars xs.length l x], xs ++ env, r) := by
  have h1 := adj_eval_eq x xs.length (l + a.length) xs (a ++ env.take l) (env.drop l) r rfl
    (by simp; omega)
  have h2 := adj_eval_eq x xs.length l xs (env.take l) (env.drop l) r rfl (by simp; omega)
  simp only [List.append_assoc, List.take_append_drop] at h1 h2
  rw [h1, h2]

theorem adj_eval_congr (x1 x2 : bvl.exp) (l d : Nat) (r : bvlSem.state κ φ) (env : List bvlSem.v)
    (h : ∀ (env : List bvlSem.v), evaluate ([x1], env, r) = evaluate ([x2], env, r)) (hl : d + l ≤ env.length) :
    evaluate ([handle_adj_vars d l x1], env, r) = evaluate ([handle_adj_vars d l x2], env, r) := by
  have e : env = env.take d ++ ((env.drop d).take l ++ (env.drop d).drop l) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [e, adj_eval_eq, adj_eval_eq, h]
  all_goals simp; try omega

/-! handle_simp -/

theorem simp_eval : ∀ k,
    (∀ x, handle_size x < k → ∀ (env : List bvlSem.v) (s : bvlSem.state κ φ),
      evaluate ([handle_simp x], env, s) = evaluate ([x], env, s)) ∧
    (∀ xs, handle_size1 xs < k → ∀ (env : List bvlSem.v) (s : bvlSem.state κ φ),
      evaluate (handle_simp_list xs, env, s) = evaluate (xs, env, s)) ∧
    (∀ x1 x2, handle_size x1 + handle_size x2 < k → ∀ l (env : List bvlSem.v) (s : bvlSem.state κ φ), l ≤ env.length →
      evaluate ([make_handle x1 x2 l], env, s) = evaluate ([.Handle x1 (handle_adj_vars 1 l x2)], env, s)) := by
  intro k
  induction k with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x hk env s
      cases x with
      | Var n => rw [handle_simp]
      | If a b c =>
        simp only [handle_size] at hk
        rw [handle_simp, ev_If, ev_If]
        simp only [ih1 a (by omega), ih1 b (by omega), ih1 c (by omega)]
      | Let xs e =>
        simp only [handle_size] at hk
        rw [handle_simp, ev_Let, ev_Let]
        simp only [ih2 xs (by omega), ih1 e (by omega)]
      | Raise e =>
        simp only [handle_size] at hk
        rw [handle_simp, ev_Raise, ev_Raise]
        simp only [ih1 e (by omega)]
      | Handle a b =>
        simp only [handle_size] at hk
        rw [handle_simp, ih3 a b (by omega) 0 env s (by omega), adj_vars_0.1]
      | Tick e =>
        simp only [handle_size] at hk
        rw [handle_simp, ev_Tick, ev_Tick]
        simp only [ih1 e (by omega)]
      | Call t d xs =>
        simp only [handle_size] at hk
        rw [handle_simp, ev_Call, ev_Call]
        simp only [ih2 xs (by omega)]
      | Force m n => rw [handle_simp]
      | Op o xs =>
        simp only [handle_size] at hk
        rw [handle_simp, ev_Op, ev_Op]
        simp only [ih2 xs (by omega)]
    · intro xs hk env s
      cases xs with
      | nil => rw [handle_simp_list]
      | cons x xs =>
        simp only [handle_size1] at hk
        rw [handle_simp_list, ev_cons, ev_cons x]
        simp only [ih1 x (by omega), ih2 xs (by omega)]
    · intro x1 x2 hk l env s hl
      have p1 := bvl_handle.Aux.handle_size_pos x1
      have p2 := bvl_handle.Aux.handle_size_pos x2
      have hadj : ∀ v (s : bvlSem.state κ φ),
          evaluate ([handle_adj_vars 1 l (handle_simp x2)], v :: env, s) =
            evaluate ([handle_adj_vars 1 l x2], v :: env, s) := by
        intro v s
        apply adj_eval_congr
        · intro env; exact ih1 x2 (by omega) env s
        · simp; omega
      have dflt : evaluate ([.Handle (handle_simp x1) (handle_adj_vars 1 l (handle_simp x2))], env, s) =
          evaluate ([.Handle x1 (handle_adj_vars 1 l x2)], env, s) := by
        rw [ev_Handle, ev_Handle]
        simp only [ih1 x1 (by omega), hadj]
      cases x1 with
      | Raise r =>
        rw [make_handle]
        split
        · exact dflt
        · rename_i hr
          rw [ev_Let, ev_Handle, ev_Raise]
          rcases hh : evaluate ([r],env,s) with ⟨vs|⟨v|_⟩,s1⟩ <;> simp only
          · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (ev_len hh)
            exact hadj v s1
          · exact absurd (can_raise_both.1 _ _ _ _ _ hh) hr
      | Let xs x =>
        rw [make_handle]
        split
        · exact dflt
        · rename_i hr
          simp only [handle_size] at hk
          rw [ev_Let, ev_Handle, ev_Let]
          simp only [ih2 xs (by omega)]
          rcases hh : evaluate (xs,env,s) with ⟨vs|⟨v|_⟩,s1⟩ <;> simp only
          · have hv := ev_len hh
            rw [ih3 x x2 (by omega) _ _ _ (by simp; omega), ev_Handle]
            rcases hh2 : evaluate ([x],vs ++ env,s1) with ⟨vs2|⟨v|_⟩,s2⟩ <;> simp only
            have := adj_eval_shift x2 [v] l vs env s2 hl
            rw [hv] at this
            exact this
          · exact absurd (can_raise_both.2 _ _ _ _ _ hh) hr
      | If a b c =>
        simp only [handle_size] at hk
        have pa := bvl_handle.Aux.handle_size_pos a
        have pb := bvl_handle.Aux.handle_size_pos b
        have pc := bvl_handle.Aux.handle_size_pos c
        rw [make_handle]
        split
        · exact dflt
        · rename_i ha
          split
          · split
            · exact dflt
            · rename_i hb hc
              rw [ev_If, ev_Handle, ev_If]
              simp only [ih1 a (by omega), ih1 c (by omega)]
              rcases hh : evaluate ([a],env,s) with ⟨vs|⟨v|_⟩,s1⟩ <;> simp only
              · rw [ih3 b x2 (by omega) l env s1 hl, ev_Handle]
                split
                · rfl
                · split
                  · rcases hh2 : evaluate ([c],env,s1) with ⟨vs2|⟨v|_⟩,s2⟩ <;> simp only
                    exact absurd (can_raise_both.1 _ _ _ _ _ hh2) hc
                  · rfl
              · exact absurd (can_raise_both.1 _ _ _ _ _ hh) ha
          · rename_i hb
            split
            · rename_i hc
              rw [ev_If, ev_Handle, ev_If]
              simp only [ih1 a (by omega), ih1 b (by omega)]
              rcases hh : evaluate ([a],env,s) with ⟨vs|⟨v|_⟩,s1⟩ <;> simp only
              · rw [ih3 c x2 (by omega) l env s1 hl, ev_Handle]
                split
                · rcases hh2 : evaluate ([b],env,s1) with ⟨vs2|⟨v|_⟩,s2⟩ <;> simp only
                  exact absurd (can_raise_both.1 _ _ _ _ _ hh2) hb
                · split
                  · rfl
                  · rfl
              · exact absurd (can_raise_both.1 _ _ _ _ _ hh) ha
            · exact dflt
      | _ =>
        rw [make_handle]
        · exact dflt
        all_goals (intros; simp_all)

end Aux.M11PartC
