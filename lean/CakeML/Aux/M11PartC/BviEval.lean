import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Aux.PartA.Basic

open Classical
noncomputable section
namespace Aux.M11PartC
open HOL bvi bviSem
open bvlSem (Boolv)
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
local notation "evaluate" => bviSem.evaluate

theorem bvi_ind (P : bvi.exp → Prop) (Q : List bvi.exp → Prop) (R : Option bvi.exp → Prop)
    (hvar : ∀ n, P (.Var n)) (hif : ∀ a b c, P a → P b → P c → P (.If a b c))
    (hlet : ∀ xs e, Q xs → P e → P (.Let xs e)) (hraise : ∀ e, P e → P (.Raise e))
    (htick : ∀ e, P e → P (.Tick e))
    (hcall : ∀ t d xs h, Q xs → R h → P (.Call t d xs h)) (hforce : ∀ m n, P (.Force m n))
    (hop : ∀ o xs, Q xs → P (.Op o xs))
    (hletcall : ∀ r t d xs e, Q xs → P e → P (.LetCall r t d xs e))
    (hret : ∀ xs, Q xs → P (.Return xs))
    (hnil : Q []) (hcons : ∀ x xs, P x → Q xs → Q (x :: xs))
    (hnone : R none) (hsome : ∀ x, P x → R (some x)) :
    (∀ e, P e) ∧ (∀ xs, Q xs) :=
  ⟨fun e => bvi.exp.rec (motive_1 := P) (motive_2 := Q) (motive_3 := R) hvar hif hlet hraise htick hcall hforce hop
      hletcall hret hnil hcons hnone hsome e,
   fun xs => bvi.exp.rec_1 (motive_1 := P) (motive_2 := Q) (motive_3 := R) hvar hif hlet hraise htick hcall hforce hop
      hletcall hret hnil hcons hnone hsome xs⟩

variable {κ φ : Type}

theorem bvi_do_app_clock (op : closLang.op) (args : List bvlSem.v) (s1 : bviSem.state κ φ) (res : bvlSem.v)
    (s2 : bviSem.state κ φ) (h : bviSem.do_app op args s1 = Rval (res,s2)) : s2.clock = s1.clock := by
  unfold bviSem.do_app at h
  split at h
  · unfold bviSem.do_install at h
    dsimp +zetaHave only at h
    repeat' first
      | (solve |
          simp +zetaHave only [semanticPrimitives.result.Rval.injEq,Prod.mk.injEq] at h
          obtain ⟨_,rfl⟩ := h
          rfl)
      | split at h
    all_goals cases h
  · split at h
    · cases h
    · rename_i v t ha
      cases h
      unfold bviSem.do_app_aux at ha
      dsimp +zetaHave only at ha
      repeat' first
        | (solve |
            simp +zetaHave only [Option.some.injEq,Prod.mk.injEq] at ha
            obtain ⟨_,rfl⟩ := ha
            rfl)
        | (solve | cases ha)
        | (solve |
            simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at ha
            obtain ⟨_,_,_,rfl⟩ := ha
            rfl)
        | split at ha
    · split at h
      · rename_i v t hb
        cases h
        exact (bvlSem.do_app_const _ _ _ _ _ hb).1
      · cases h
      · cases h

theorem bvi_clock (xs : List bvi.exp) (env : List bvlSem.v) (s1 : bviSem.state κ φ) :
    (evaluate (xs,env,s1)).2.clock ≤ s1.clock := by
  have bound :
      ∀ p : List bvi.exp × List bvlSem.v × bviSem.state κ φ,
        ∀ res t, evaluate p = (res,t) → t.clock ≤ p.2.2.clock := by
    intro p
    fun_induction bviSem.evaluate p
    all_goals intro res t he
    all_goals try grind (splits := 12) only [bviSem.Aux.clock_bound,bvi_do_app_clock,bviSem.dec_clock]
  exact bound (xs,env,s1) _ _ rfl

theorem bvi_fix (s : bviSem.state κ φ) (xs : List bvi.exp) (env : List bvlSem.v) :
    fix_clock s (evaluate (xs,env,s)) = evaluate (xs,env,s) := by
  have h := bvi_clock xs env s
  simp [fix_clock, Nat.min_eq_right h]

/-- the evaluation of the body of a called function -/
def bodyRes (t : Nat) (d : Option Nat) (vs : List bvlSem.v) (s : bviSem.state κ φ) :
    bvi_result × bviSem.state κ φ :=
  match bvlSem.find_code d vs s.code with
  | none => (Rerr (Rabort Rtype_error),s)
  | some (args,x) =>
    if s.clock < t+1 then (Rerr (Rabort Rtimeout_error),{s with clock := 0})
    else evaluate ([x],args,dec_clock (t+1) s)

/-- a `Ret` exception that leaves a function body is a type error -/
def noRet (q : bvi_result × bviSem.state κ φ) : bvi_result × bviSem.state κ φ :=
  match q with
  | (.Rerr (.Rraise (.Ret _)),t) => (Rerr (Rabort Rtype_error),t)
  | (.Rerr (.Rraise (.Exn v)),t) => (Rerr (Rraise (.Exn v)),t)
  | (.Rerr (.Rabort a),t) => (Rerr (Rabort a),t)
  | (.Rval v,t) => (Rval v,t)

def handRes (h : Option bvi.exp) (v : bvlSem.v) (env : List bvlSem.v) (t : bviSem.state κ φ) :
    bvi_result × bviSem.state κ φ :=
  match h with
  | none => (Rerr (Rraise (.Exn v)),t)
  | some x => noRet (evaluate ([x],v::env,t))

def callRes (h : Option bvi.exp) (env : List bvlSem.v) (q : bvi_result × bviSem.state κ φ) :
    bvi_result × bviSem.state κ φ :=
  match q with
  | (.Rerr (.Rraise (.Ret _)),t) => (Rerr (Rabort Rtype_error),t)
  | (.Rerr (.Rraise (.Exn v)),t) => handRes h v env t
  | (.Rerr (.Rabort a),t) => (Rerr (Rabort a),t)
  | (.Rval v,t) => (Rval v,t)

def letRes (rets : Nat) (y : bvi.exp) (env : List bvlSem.v) (q : bvi_result × bviSem.state κ φ) :
    bvi_result × bviSem.state κ φ :=
  match q with
  | (.Rerr (.Rraise (.Ret vs)),t) =>
    if vs.length = rets then evaluate ([y],vs ++ env,t) else (Rerr (Rabort Rtype_error),t)
  | (.Rerr (.Rraise (.Exn v)),t) => (Rerr (Rraise (.Exn v)),t)
  | (.Rerr (.Rabort a),t) => (Rerr (Rabort a),t)
  | (.Rval _,t) => (Rerr (Rabort Rtype_error),t)

def forceResI (loc : Nat) (w : bvlSem.v) (s : bviSem.state κ φ) :
    bvi_result × bviSem.state κ φ :=
  match dest_thunk w s.refs with
  | .IsThunk .Evaluated x => (Rval [x],s)
  | .IsThunk .NotEvaluated f => noRet (bodyRes 0 (some loc) [w,f] s)
  | _ => (Rerr (Rabort Rtype_error),s)

namespace BviEv

theorem ev_nil (env : List bvlSem.v) (s : bviSem.state κ φ) : evaluate ([],env,s) = (Rval [],s) := by
  rw [bviSem.evaluate]

theorem ev_Var (n : Nat) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Var n],env,s) =
      match env[n]? with | some v => (Rval [v],s) | none => (Rerr (Rabort Rtype_error),s) := by
  rw [bviSem.evaluate]
  by_cases h : n < env.length
  · rw [List.getElem?_eq_getElem h, if_pos h, _root_.Aux.EL_eq n env h]
  · rw [List.getElem?_eq_none (by omega), if_neg h]

theorem ev_cons2 (x y : bvi.exp) (xs : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate (x::y::xs,env,s) =
      match evaluate ([x],env,s) with
      | (.Rval v,s2) => (match evaluate (y::xs,env,s2) with
          | (.Rval vs,s1) => (Rval (HD v::vs),s1) | (.Rerr e,s1) => (Rerr e,s1))
      | (.Rerr e,s2) => (Rerr e,s2) := by
  rw [bviSem.evaluate]
  rw [bvi_fix]
  rcases evaluate ([x],env,s) with ⟨_|_,s2⟩
  · simp only
    rcases evaluate (y::xs,env,s2) with ⟨_|_,_⟩ <;> rfl
  · rfl

theorem ev_If (x1 x2 x3 : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.If x1 x2 x3],env,s) =
      match evaluate ([x1],env,s) with
      | (.Rval vs, s1) =>
        if Boolv True = HD vs then evaluate ([x2], env, s1) else
        if Boolv False = HD vs then evaluate ([x3], env, s1) else (Rerr (Rabort Rtype_error), s1)
      | (.Rerr e, s1) => (Rerr e, s1) := by
  rw [bviSem.evaluate]
  rw [bvi_fix]
  rcases evaluate ([x1],env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Let (xs : List bvi.exp) (x : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Let xs x],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs, s1) => evaluate ([x], vs ++ env, s1)
      | (.Rerr e, s1) => (Rerr e, s1) := by
  rw [bviSem.evaluate]
  rw [bvi_fix]
  rcases evaluate (xs,env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Raise (x : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Raise x],env,s) =
      match evaluate ([x],env,s) with
      | (.Rval vs, s1) => (Rerr (Rraise (.Exn (HD vs))), s1)
      | (.Rerr e, s1) => (Rerr e, s1) := by
  rw [bviSem.evaluate]
  rcases evaluate ([x],env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Return (xs : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Return xs],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs, s1) => (Rerr (Rraise (.Ret vs)), s1)
      | (.Rerr e, s1) => (Rerr e, s1) := by
  rw [bviSem.evaluate]
  rcases evaluate (xs,env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Op (o : closLang.op) (xs : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Op o xs],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs, s1) =>
        (match do_app o vs.reverse s1 with
          | .Rerr err => (Rerr err,s1)
          | .Rval (x,s) => (Rval [x],s))
      | (.Rerr e, s1) => (Rerr e, s1) := by
  rw [bviSem.evaluate]
  rw [bvi_fix]
  rcases evaluate (xs,env,s) with ⟨_|_,_⟩ <;> rfl

theorem ev_Tick (x : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Tick x],env,s) =
      if s.clock = 0 then (Rerr (Rabort Rtimeout_error),s) else evaluate ([x],env,dec_clock 1 s) := by
  rw [bviSem.evaluate]
  split <;> rfl

theorem ev_Force (loc n : Nat) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Force loc n],env,s) =
      match env[n]? with | some w => forceResI loc w s | none => (Rerr (Rabort Rtype_error),s) := by
  rw [bviSem.evaluate]
  by_cases h : n < env.length
  · rw [List.getElem?_eq_getElem h, if_neg (by simpa using h), _root_.Aux.EL_eq n env h]
    simp only [forceResI, bodyRes]
    rcases dest_thunk env[n] s.refs with _|_|⟨_|_,f⟩ <;> simp only [noRet]
    rcases bvlSem.find_code (some loc) [env[n],f] s.code with _|⟨args,x⟩ <;> simp only
    by_cases hc : s.clock = 0
    · simp [hc]
    · rw [dif_neg hc, if_neg (by omega)]
      rcases evaluate ([x],args,dec_clock 1 s) with ⟨_|⟨⟨_|_⟩|_⟩,_⟩ <;> rfl
  · rw [List.getElem?_eq_none (by omega), if_pos h]

theorem ev_Call (t : Nat) (d : Option Nat) (xs : List bvi.exp) (h : Option bvi.exp) (env : List bvlSem.v)
    (s : bviSem.state κ φ) :
    evaluate ([.Call t d xs h],env,s) =
      if d = none ∧ h.isSome then (Rerr (Rabort Rtype_error),s) else
      match evaluate (xs,env,s) with
      | (.Rval vs, s) => callRes h env (bodyRes t d vs s)
      | (.Rerr e, s1) => (Rerr e, s1) := by
  rw [bviSem.evaluate]
  split
  · rfl
  rw [bvi_fix]
  rcases evaluate (xs,env,s) with ⟨vs|_,s⟩ <;> simp only [bodyRes]
  rcases bvlSem.find_code d vs s.code with _|⟨args,x⟩ <;> simp only [callRes]
  by_cases hc : s.clock < t + 1
  · rw [dif_pos hc, if_pos hc]
  · rw [dif_neg hc, if_neg hc, bvi_fix]
    rcases evaluate ([x],args,dec_clock (t+1) s) with ⟨_|⟨⟨v|_⟩|_⟩,s2⟩ <;> try rfl
    cases h with
    | none => rfl
    | some y =>
      simp only [handRes, HOL.THE, noRet]
      rcases evaluate ([y],v::env,s2) with ⟨_|⟨⟨_|_⟩|_⟩,s2⟩ <;> rfl

theorem ev_LetCall (rets t d : Nat) (xs : List bvi.exp) (y : bvi.exp) (env : List bvlSem.v)
    (s : bviSem.state κ φ) :
    evaluate ([.LetCall rets t d xs y],env,s) =
      match evaluate (xs,env,s) with
      | (.Rval vs, s) => letRes rets y env (bodyRes t (some d) vs s)
      | (.Rerr e, s1) => (Rerr e, s1) := by
  rw [bviSem.evaluate]
  rw [bvi_fix]
  rcases evaluate (xs,env,s) with ⟨vs|_,s⟩ <;> simp only [bodyRes]
  rcases bvlSem.find_code (some d) vs s.code with _|⟨args,x⟩ <;> simp only [letRes]
  by_cases hc : s.clock < t + 1
  · rw [dif_pos hc, if_pos hc]
  · rw [dif_neg hc, if_neg hc, bvi_fix]
    rcases evaluate ([x],args,dec_clock (t+1) s) with ⟨_|⟨⟨_|_⟩|_⟩,s2⟩ <;> rfl

end BviEv

theorem noRet_len {q : bvi_result × bviSem.state κ φ} {vs : List bvlSem.v} {t : bviSem.state κ φ}
    (h : noRet q = (Rval vs,t)) : q = (Rval vs,t) := by
  rcases q with ⟨_|⟨⟨_|_⟩|_⟩,_⟩ <;> simp only [noRet] at h <;> first | exact h | cases h

namespace BviEv

/-- the number of results is the number of expressions -/
theorem ev_len {xs : List bvi.exp} {env : List bvlSem.v} {s s1 : bviSem.state κ φ} {vs : List bvlSem.v}
    (h : evaluate (xs,env,s) = (.Rval vs,s1)) : vs.length = xs.length := by
  have bound :
      ∀ p : List bvi.exp × List bvlSem.v × bviSem.state κ φ,
        ∀ res t, evaluate p = (Rval res,t) → res.length = p.1.length := by
    intro p
    fun_induction bviSem.evaluate p
    all_goals simp only [bvi_fix] at *
    all_goals intro res t he
    all_goals try grind (splits := 12) [bvi_fix]
  exact bound _ _ _ h

theorem ev_one {x : bvi.exp} {env : List bvlSem.v} {s s1 : bviSem.state κ φ} {vs : List bvlSem.v}
    (h : evaluate ([x],env,s) = (.Rval vs,s1)) : ∃ v, vs = [v] :=
  List.length_eq_one_iff.1 (ev_len h)

theorem ev_cons (x : bvi.exp) (xs : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate (x::xs,env,s) =
      match evaluate ([x],env,s) with
      | (.Rval v,s2) => (match evaluate (xs,env,s2) with
          | (.Rval vs,s1) => (Rval (HD v::vs),s1) | (.Rerr e,s1) => (Rerr e,s1))
      | (.Rerr e,s2) => (Rerr e,s2) := by
  cases xs with
  | cons y ys => exact ev_cons2 _ _ _ _ _
  | nil =>
    rcases h : evaluate ([x],env,s) with ⟨vs|_,s2⟩ <;> simp only
    obtain ⟨v, rfl⟩ := ev_one h
    rw [ev_nil]; rfl

theorem ev_append (xs ys : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate (xs ++ ys,env,s) =
      match evaluate (xs,env,s) with
      | (.Rval v,s2) => (match evaluate (ys,env,s2) with
          | (.Rval vs,s1) => (Rval (v ++ vs),s1) | (.Rerr e,s1) => (Rerr e,s1))
      | (.Rerr e,s2) => (Rerr e,s2) := by
  induction xs generalizing s with
  | nil =>
    rw [ev_nil, List.nil_append]; simp only
    rcases evaluate (ys,env,s) with ⟨_|_,_⟩ <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, ev_cons, ev_cons x xs]
    rcases evaluate ([x],env,s) with ⟨v|_,s2⟩ <;> simp only
    rw [ih]
    rcases evaluate (xs,env,s2) with ⟨v|_,s3⟩ <;> simp only
    rcases evaluate (ys,env,s3) with ⟨v|_,s3⟩ <;> rfl

theorem ev_LetNil (x : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Let [] x],env,s) = evaluate ([x],env,s) := by
  rw [ev_Let, ev_nil]; rfl

theorem ev_Const (i : Int) (hi : backend_common.small_enough_int i) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    evaluate ([.Op (.IntOp (.Const i)) []],env,s) = (Rval [.Number i],s) := by
  rw [ev_Op, ev_nil]
  simp [do_app, do_app_aux, hi]

end BviEv
end Aux.M11PartC
