import CakeML.Prelude.LogicalOverloads
import CakeML.Compiler.Backend.ClosInterp
import CakeML.Compiler.Backend.Semantics.ClosProps
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.Semantics.ClosSem

/-! Translation of CakeML `compiler/backend/proofs/clos_interpProofScript.sml`: the relations used in the
correctness proof of the closLang interpreter. -/

open Classical
noncomputable section
namespace clos_interpProof
open HOL misc ffi fpSem backend_common closLang closSem clos_interp
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open backendProps (pure_cc pure_co)

/- HOL4: state_rel (s:('c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) ∧
    s.code = FEMPTY ∧ t.code = FEMPTY ∧
    t.max_app = s.max_app ∧ 1 <= s.max_app ∧
    t.clock = s.clock ∧
    t.ffi = s.ffi ∧
    s.globals = t.globals ∧
    s.refs = t.refs ∧
    s.compile = pure_cc (insert_interp ## I) t.compile ∧
    t.compile_oracle = pure_co (insert_interp ## I) o s.compile_oracle ∧
    oHD (s.globals) = SOME (SOME (Closure NONE [] [] 1 clos_interpreter)) ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {κ φ : Type} (s t : closSem.state κ φ) : Prop :=
  (∀ n, (s.compile_oracle n).2.2 = []) ∧
  s.code = FEMPTY ∧ t.code = FEMPTY ∧
  t.max_app = s.max_app ∧ 1 ≤ s.max_app ∧
  t.clock = s.clock ∧
  t.ffi = s.ffi ∧
  s.globals = t.globals ∧
  s.refs = t.refs ∧
  s.compile = pure_cc (PAIR_MAP insert_interp I) t.compile ∧
  t.compile_oracle = pure_co (PAIR_MAP insert_interp I) ∘ s.compile_oracle ∧
  oHD s.globals = some (some (Closure none [] [] 1 clos_interpreter)) ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle

/- HOL4: state_rel_1 (s:('c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) ∧
    s.code = FEMPTY ∧ t.code = FEMPTY ∧
    t.max_app = s.max_app ∧ 1 <= s.max_app ∧
    t.clock = s.clock ∧
    t.ffi = s.ffi ∧
    s.globals = t.globals ∧
    s.refs = t.refs ∧
    s.compile = pure_cc (insert_interp ## I) t.compile ∧
    t.compile_oracle = pure_co (insert_interp ## I) o s.compile_oracle ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel_1 {κ φ : Type} (s t : closSem.state κ φ) : Prop :=
  (∀ n, (s.compile_oracle n).2.2 = []) ∧
  s.code = FEMPTY ∧ t.code = FEMPTY ∧
  t.max_app = s.max_app ∧ 1 ≤ s.max_app ∧
  t.clock = s.clock ∧
  t.ffi = s.ffi ∧
  s.globals = t.globals ∧
  s.refs = t.refs ∧
  s.compile = pure_cc (PAIR_MAP insert_interp I) t.compile ∧
  t.compile_oracle = pure_co (PAIR_MAP insert_interp I) ∘ s.compile_oracle ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle

/- HOL4: ∀xs ys. LIST_REL (λv1 v2. v1 = v2) = (\xs ys. xs = ys)
   (the outer xs and ys are unused and have type variables of their own) -/
theorem LIST_REL_eq' {α β γ : Type} : ∀ (_ : β) (_ : γ),
    LIST_REL (fun v1 v2 : α => v1 = v2) = (fun xs ys => xs = ys) := by
  intro _ _
  funext xs ys
  induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL]

/- HOL4: (OPTREL (λv1 v2. v1 = v2)) =  (\x y. x = y) -/
theorem OPTREL_eq' {α : Type} : OPTREL (fun v1 v2 : α => v1 = v2) = (fun x y => x = y) := by
  funext x y; cases x <;> cases y <;> simp [OPTREL]

/- HOL4: do_app p vs s1 = Rval (v,s2) ⇒
  oHD s1.globals = SOME (SOME x) ⇒
  oHD s2.globals = SOME (SOME x) -/
theorem do_app_oHD_globals {κ φ : Type} {p : closLang.op} {vs : List closSem.v}
    {s1 s2 : closSem.state κ φ} {w x : closSem.v} :
    closSem.do_app p vs s1 = Rval (w, s2) →
    oHD s1.globals = some (some x) →
    oHD s2.globals = some (some x) := by
  intro h ho
  have hu (n : Nat) (a : v) (he : get_global n s1.globals = some none) :
      oHD (LUPDATE (some a) n s1.globals) = some (some x) := by
    cases eg : s1.globals <;> simp [eg,oHD] at ho
    cases n <;> simp [get_global,eg,LENGTH,EL,HD,ho,oHD,LUPDATE] at he ⊢
  have happ (ys : List (Option v)) : oHD (s1.globals ++ ys) = some (some x) := by
    cases eg : s1.globals <;> simp [eg,oHD] at ho ⊢
    exact ho
  unfold do_app at h
  dsimp only at h
  repeat' first
    | contradiction
    | (injection h with he; cases he; first | exact ho | apply happ | (apply hu; assumption))
    | split at h

/- HOL4: interp_assum (:'c) (:'ffi) c ⇔
    (∀xs s1 env (t1:('c,'ffi) closSem$state) res s2.
      s1.clock ≤ c ∧
      evaluate (xs,env,s1) = (res,s2) ∧
      res ≠ Rerr (Rabort Rtype_error) ⇒
      state_rel s1 t1 ⇒
      ∃ck t2.
        evaluate (xs,env,t1 with clock := ck + t1.clock) = (res,t2) ∧
        state_rel s2 t2) ∧
    (∀args s1 loc f (t1:('c,'ffi) closSem$state) res s2.
      s1.clock ≤ c ∧
      evaluate_app loc f args s1 = (res,s2) ∧
      res ≠ Rerr (Rabort Rtype_error) ⇒
      state_rel s1 t1 ⇒
      ∃ck t2.
        evaluate_app loc f args (t1 with clock := ck + t1.clock) =
        (res,t2) ∧ state_rel s2 t2) -/
def interp_assum {κ φ : Type} (_ : itself κ) (_ : itself φ) (c : Nat) : Prop :=
  (∀ (xs : List exp) (s1 : closSem.state κ φ) (env : List v) (t1 : closSem.state κ φ)
      (res : result (List v) v) (s2 : closSem.state κ φ),
    s1.clock ≤ c ∧
    closSem.evaluate (xs, env, s1) = (res, s2) ∧
    res ≠ Rerr (Rabort Rtype_error) →
    state_rel s1 t1 →
    ∃ (ck : Nat) (t2 : closSem.state κ φ),
      closSem.evaluate (xs, env, { t1 with clock := ck + t1.clock }) = (res, t2) ∧
      state_rel s2 t2) ∧
  (∀ (args : List v) (s1 : closSem.state κ φ) (loc : Option Nat) (f : v) (t1 : closSem.state κ φ)
      (res : result (List v) v) (s2 : closSem.state κ φ),
    s1.clock ≤ c ∧
    closSem.evaluate_app loc f args s1 = (res, s2) ∧
    res ≠ Rerr (Rabort Rtype_error) →
    state_rel s1 t1 →
    ∃ (ck : Nat) (t2 : closSem.state κ φ),
      closSem.evaluate_app loc f args { t1 with clock := ck + t1.clock } = (res, t2) ∧
      state_rel s2 t2)

/- HOL4: interp_assum (:'c) (:'ffi) c ∧ d ≤ c ⇒ interp_assum (:'c) (:'ffi) d -/
theorem interp_assum_leq {κ φ : Type} {c d : Nat} :
    interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) c ∧ d ≤ c →
      interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) d := by
  rintro ⟨⟨h1,h2⟩,le⟩
  constructor
  · rintro xs s env t r u ⟨hl,he⟩
    exact h1 xs s env t r u ⟨Nat.le_trans hl le,he⟩
  · rintro a s l f t r u ⟨hl,he⟩
    exact h2 a s l f t r u ⟨Nat.le_trans hl le,he⟩

/- HOL4: evaluate ([Op t (BlockOp (Constant c)) []],env,s) = (Rval [make_const c],s) -/
theorem evaluate_Constant {κ φ : Type} {t : tra} {c : const} {env : List closSem.v}
    {s : closSem.state κ φ} :
    closSem.evaluate ([.Op t (.BlockOp (.Constant c)) []], env, s) = (Rval [make_const c], s) := by
  rw [evaluate_def.2.2.2.2.2.2.2.1,evaluate_def.1]
  simp [do_app,REVERSE]

/- HOL4: evaluate ([Op t (BlockOp (Cons n)) []],env,s) = (Rval [Block n []],s) -/
theorem evaluate_Cons_nil {κ φ : Type} {t : tra} {n : Nat} {env : List closSem.v}
    {s : closSem.state κ φ} :
    closSem.evaluate ([.Op t (.BlockOp (.Cons n)) []], env, s) = (Rval [closSem.v.Block n []], s) := by
  rw [evaluate_def.2.2.2.2.2.2.2.1,evaluate_def.1]
  simp [do_app,REVERSE]

/- HOL4: state_rel s t ⇒
  evaluate ([Op tr (GlobOp (Global 0)) []],env,t with clock := k) =
    (Rval [Closure NONE [] [] 1 clos_interpreter],t with clock := k) -/
theorem evaluate_Global_0 {κ φ : Type} {s t : closSem.state κ φ} {tr : tra} {env : List closSem.v}
    {k : Nat} :
    state_rel s t →
      closSem.evaluate ([.Op tr (.GlobOp (.Global 0)) []], env, { t with clock := k }) =
        (Rval [closSem.v.Closure none [] [] 1 clos_interpreter], { t with clock := k }) := by
  rintro ⟨_,_,_,_,_,_,_,hg,_,_,_,ho,_⟩
  rw [hg] at ho
  rw [evaluate_def.2.2.2.2.2.2.2.1,evaluate_def.1]
  cases e : t.globals <;> simp [e,oHD] at ho
  simp [do_app,REVERSE,get_global,e,LENGTH,EL,HD,ho]

/- HOL4: ∀a. v_to_list (list_to_v a) = SOME a -/
theorem v_to_list_list_to_v : ∀ (a : List closSem.v), v_to_list (list_to_v a) = some a := by
  intro l; induction l <;> simp_all [list_to_v,v_to_list]

/- HOL4: ∀n env rest cl_env.
    n < LENGTH env ∧ 1 ≤ t4.max_app ⇒
    ∃c. evaluate
          ([clos_interp_el],
           list_to_v env :: Number (&n) ::
           Recclosure NONE [] cl_env
             [(1,Fn (implode "") NONE NONE 1 clos_interp_el)] 0 :: rest,
           t4 with clock := c + t4.clock) = (Rval [EL n env],t4) -/
theorem clos_interp_el_thm {κ φ : Type} {t4 : closSem.state κ φ} :
    ∀ (n : Nat) (env rest cl_env : List closSem.v),
      n < LENGTH env ∧ 1 ≤ t4.max_app →
        ∃ c : Nat,
          closSem.evaluate
            ([clos_interp_el],
             list_to_v env :: closSem.v.Number (n : _root_.Int) ::
               closSem.v.Recclosure none [] cl_env
                 [(1, .Fn (mlstring.implode (HOL.lit "")) none none 1 clos_interp_el)] 0 :: rest,
             { t4 with clock := c + t4.clock }) = (Rval [EL n env], t4) := by
  intro n
  induction n with
  | zero =>
    rintro (_|⟨a,l⟩) rest env ⟨hl,hm⟩
    · simp [LENGTH] at hl
    refine ⟨0,?_⟩
    conv => lhs; arg 1; arg 1; arg 1; rw [clos_interp_el]
    simp [evaluate_def.1,
      evaluate_def.2.1,
      evaluate_def.2.2.1,
      evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      do_app,do_int_app,HD,EL,TL,LENGTH,REVERSE,TAKE,DROP,dest_closure,check_loc,hm,
      dec_clock,list_to_v,cons_tag,nil_tag,GENLIST,SNOC,evaluate_app_NIL,closSem.Boolv,true_tag,false_tag]
  | succ n ih =>
    rintro (_|⟨a,l⟩) rest env ⟨hl,hm⟩
    · simp [LENGTH] at hl
    obtain ⟨c,hc⟩ := ih l env env ⟨Nat.lt_of_succ_lt_succ hl,hm⟩
    refine ⟨c+2,?_⟩
    rw [show c + 2 + t4.clock = c + t4.clock + 2 by omega]
    conv => lhs; arg 1; arg 1; arg 1; rw [clos_interp_el]
    simp [evaluate_def.1,
      evaluate_def.2.1,
      evaluate_def.2.2.1,
      evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      do_app,do_int_app,HD,EL,TL,LENGTH,REVERSE,TAKE,DROP,dest_closure,check_loc,hm,
      dec_clock,list_to_v,cons_tag,nil_tag,GENLIST,SNOC,evaluate_app_NIL,closSem.Boolv,true_tag,false_tag]
    simp [show (0 : Int) ≠ ↑n + 1 by omega,hc]

/- HOL4: ∀a env rest cl_env.
    1 ≤ t4.max_app ⇒
    evaluate
      ([clos_interp_rev],
        list_to_v env :: list_to_v a ::
           Recclosure NONE [] cl_env
             [(1,Fn (implode "") NONE NONE 1 clos_interp_rev)] 0 :: rest,
           t4 with clock := 2 * LENGTH a + t4.clock) =
     (Rval [list_to_v (REVERSE a ++ env)],t4) -/
theorem clos_interp_rev_thm {κ φ : Type} {t4 : closSem.state κ φ} :
    ∀ (a env rest cl_env : List closSem.v),
      1 ≤ t4.max_app →
        closSem.evaluate
          ([clos_interp_rev],
           list_to_v env :: list_to_v a ::
             closSem.v.Recclosure none [] cl_env
               [(1, .Fn (mlstring.implode (HOL.lit "")) none none 1 clos_interp_rev)] 0 :: rest,
           { t4 with clock := 2 * LENGTH a + t4.clock }) =
          (Rval [list_to_v (REVERSE a ++ env)], t4) := by
  intro a
  induction a with
  | nil =>
    intro env rest cl hm
    conv => lhs; arg 1; arg 1; arg 1; rw [clos_interp_rev]
    simp [evaluate_def.1,
      evaluate_def.2.1,
      evaluate_def.2.2.1,
      evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      do_app,do_int_app,HD,EL,TL,LENGTH,REVERSE,TAKE,DROP,dest_closure,check_loc,hm,
      dec_clock,list_to_v,cons_tag,nil_tag,GENLIST,SNOC,evaluate_app_NIL,closSem.Boolv,true_tag,false_tag]
  | cons x l ih =>
    intro env rest cl hm
    rw [show 2 * LENGTH (x::l) + t4.clock = 2 * LENGTH l + t4.clock + 2 by simp [LENGTH]; omega]
    conv => lhs; arg 1; arg 1; arg 1; rw [clos_interp_rev]
    simp [evaluate_def.1,
      evaluate_def.2.1,
      evaluate_def.2.2.1,
      evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      do_app,do_int_app,HD,EL,TL,LENGTH,REVERSE,TAKE,DROP,dest_closure,check_loc,hm,
      dec_clock,list_to_v,cons_tag,nil_tag,GENLIST,SNOC,evaluate_app_NIL,closSem.Boolv,true_tag,false_tag]
    have hh := ih (x::env) cl cl hm
    simp [REVERSE,LENGTH,list_to_v,cons_tag] at hh
    rw [hh]

/- HOL4: x = (Rval [v],s) ∧ vs = [v] ⇒ x = (Rval vs,s) -/
theorem evaluate_SING_intro {α β γ : Type} {x : result (List α) β × γ} {w : α} {s : γ}
    {vs : List α} : x = (Rval [w], s) ∧ vs = [w] → x = (Rval vs, s) := by
  rintro ⟨h,rfl⟩; exact h

end clos_interpProof

namespace Aux.M9PartB
open closProps HOL misc ffi fpSem backend_common closLang closSem
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
variable {κ κ' φ : Type}

open clos_interpProof clos_interp

def callI (n : Nat) (en arg : exp) : exp :=
  .App .None none (.App .None none
      (.App .None none (.Op .None (.GlobOp (.Global 0)) []) [en])
      [.Op .None (.BlockOp (.Cons n)) []]) [arg]

def getI (n i : Nat) : exp := .Op .None (.BlockOp (.ElemAt n)) [.Var .None i]

def bodyI (n : Nat) (x : v) (env : List v) (t : state κ φ) :=
  evaluate ([clos_interpreter_body],[x,Block n [],list_to_v env],t)

def more (t : state κ φ) (k : Nat) := {t with clock := k + t.clock}

theorem callRun {s t : state κ φ} {n : Nat} {x : v} {env : List v}
    {r : result (List v) v} {u : state κ φ}
    (hr : state_rel s t) {k : Nat} (h : bodyI n x env (more t k) = (r,u))
    (en arg : exp) (vs : List v)
    (ee : ∀ z : state κ φ, evaluate ([en],vs,z) = (Rval [list_to_v env],z))
    (ea : ∀ z : state κ φ, evaluate ([arg],vs,z) = (Rval [x],z)) :
    evaluate ([callI n en arg],vs,more t (k+3)) = (r,u) := by
  have hm : 1 ≤ t.max_app := hr.2.2.2.1.symm ▸ hr.2.2.2.2.1
  unfold more
  rw [show k + 3 + t.clock = k + t.clock + 3 by omega]
  have hg := @evaluate_Global_0 κ φ s t .None vs (k + t.clock + 3) hr
  simp [callI,evaluate_def.2.2.2.2.2.2.2.2.2.2.1,ea,ee,evaluate_Cons_nil,hg,
    LENGTH,HD,evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2,dest_closure,check_loc,hm,
    REVERSE,TAKE,DROP,dec_clock,clos_interpreter,evaluate_def.2.2.2.2.2.2.2.2.1,evaluate_app_NIL]
  unfold bodyI more at h
  rw [h]
  grind only

theorem padI {xs : List exp} {env : List v} {s u : state κ φ} {r : result (List v) v}
    {d : Nat} (e : evaluate (xs,env,more s d) = (r,u))
    (hn : r ≠ Rerr (Rabort Rtimeout_error)) (k : Nat) :
    evaluate (xs,env,more s (d+k)) = (r,more u k) := by
  have h := evaluate_add_clock _ _ _ _ _ ⟨e,hn⟩ k
  unfold more at *
  rw [show d+k+s.clock=d+s.clock+k by omega,Nat.add_comm k u.clock]
  exact h

theorem raiseI (x : exp) (a : tra) (env : List v) (t : state κ φ) :
    bodyI 0 (make_const (to_constant (.Raise a x))) env t =
    evaluate ([.Raise .None (callI 0 (.Var .None 2) (getI 0 0))],
      [Block 3 [make_const (to_constant x)], Block 0 [],list_to_v env], t) := by
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,make_const,MAP]
  rfl

theorem recCall {s t : state κ φ} {n : Nat} {x : v} {env : List v}
    {r : result (List v) v} {u : state κ φ}
    (hr : state_rel s t) {k : Nat} (h : bodyI n x env (more t k) = (r,u))
    (b tag i : Nat) (vs : List v) (hi : i < LENGTH vs) (he : EL i vs = x) :
    evaluate ([callI n (.Var .None 2) (getI i 0)],
      [Block tag vs,Block b [],list_to_v env],more t (k+3)) = (r,u) := by
  apply callRun hr h
  · intro z; simp [evaluate_def,HD,EL,TL,LENGTH]
  · intro z; simp [getI,evaluate_def,HD,EL,TL,LENGTH,do_app,REVERSE,LENGTH] at hi ⊢
    simp [EL,hi] at he ⊢
    exact he

def exprOK (κ φ : Type) (e : exp) : Prop :=
  ∀ (env : List v) (s t : state κ φ) r u,
    evaluate ([e],env,s) = (r,u) → can_interpret e →
    interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s.clock →
    state_rel s t → r ≠ Rerr (Rabort Rtype_error) →
    ∃ d w, bodyI 0 (make_const (to_constant e)) env (more t d) = (r,w) ∧ state_rel u w

def asListI : result (List v) v → result (List v) v
  | .Rval vs => Rval [list_to_v vs]
  | .Rerr e => Rerr e

def listOK (κ φ : Type) (es : List exp) : Prop :=
  ∀ (env : List v) (s t : state κ φ) r u,
    evaluate (es,env,s) = (r,u) → can_interpret_list es →
    interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s.clock →
    state_rel s t → r ≠ Rerr (Rabort Rtype_error) →
    ∃ d w, bodyI 1 (make_const (to_constant_list es)) env (more t d) = (asListI r,w) ∧ state_rel u w

theorem raiseOK (a : tra) (x : exp) (ix : exprOK κ φ x) : exprOK κ φ (.Raise a x) := by
  intro env s t r u e h ha hr hn
  rw [evaluate_def.2.2.2.2.2.1] at e
  rw [can_interpret] at h
  rcases ex : evaluate ([x],env,s) with ⟨vs|err,p⟩ <;> rw [ex] at e <;> cases e
  all_goals
    obtain ⟨d,w,hw,rw'⟩ := ix env s t _ _ ex h ha hr (by first | exact hn | simp)
    have ec := recCall hr hw 0 3 0 [make_const (to_constant x)] (by simp [LENGTH]) rfl
    exact ⟨d+3,w,by rw [raiseI,evaluate_def.2.2.2.2.2.1,ec],rw'⟩

theorem IfI (a : tra) (x y z : exp) (env : List v) (t : state κ φ) :
    bodyI 0 (make_const (to_constant (.If a x y z))) env t =
    evaluate ([.If .None (callI 0 (.Var .None 2) (getI 0 0)) (callI 0 (.Var .None 2) (getI 1 0)) (callI 0 (.Var .None 2) (getI 2 0))],
      [Block 0 [(make_const (to_constant x)), (make_const (to_constant y)), (make_const (to_constant z))], Block 0 [],list_to_v env], t) := by
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,make_const]
  rfl

theorem TickI (a : tra) (x : exp) (env : List v) (t : state κ φ) :
    bodyI 0 (make_const (to_constant (.Tick a x))) env t =
    evaluate ([(callI 0 (.Var .None 2) (getI 0 0))],
      [Block 4 [(make_const (to_constant x))], Block 0 [],list_to_v env], t) := by
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,make_const]
  rfl

theorem HandleI (a : tra) (x y : exp) (env : List v) (t : state κ φ) :
    bodyI 0 (make_const (to_constant (.Handle a x y))) env t =
    evaluate ([.Handle .None (callI 0 (.Var .None 2) (getI 0 0))
      (callI 0 (.Op .None (.BlockOp (.Cons 0)) [.Var .None 3,.Var .None 0]) (getI 1 1))],
      [Block 2 [(make_const (to_constant x)), (make_const (to_constant y))], Block 0 [],list_to_v env], t) := by
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,make_const]
  rfl

theorem LetI (a : tra) (xs : List exp) (x : exp) (env : List v) (t : state κ φ) :
    bodyI 0 (make_const (to_constant (.Let a xs x))) env t =
    evaluate ([.Let .None [callI 1 (.Var .None 2) (getI 0 0)]
      (callI 0 (.Op .None (.BlockOp .ListAppend) [.Var .None 3,.Var .None 0]) (getI 1 1))],
      [Block 1 [(make_const (to_constant_list xs)), (make_const (to_constant x))], Block 0 [],list_to_v env], t) := by
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,make_const]
  rfl

theorem AppI (a : tra) (x y : exp) (env : List v) (t : state κ φ) :
    bodyI 0 (make_const (to_constant (.App a none x [y]))) env t =
    evaluate ([.App .None none (callI 0 (.Var .None 2) (getI 0 0)) [(callI 0 (.Var .None 2) (getI 1 0))]],
      [Block 0 [(make_const (to_constant x)), (make_const (to_constant y))], Block 0 [],list_to_v env], t) := by
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,make_const]
  rfl

theorem consI (x : exp) (xs : List exp) (env : List v) (t : state κ φ) :
    bodyI 1 (make_const (to_constant_list (x::xs))) env t =
    evaluate ([.Let .None [(callI 0 (.Var .None 2) (getI 0 0)),callI 1 (.Var .None 2) (getI 1 0)]
        (.Op .None (.BlockOp (.Cons 0)) [.Var .None 1,.Var .None 0])],
      [Block 0 [make_const (to_constant x),make_const (to_constant_list xs)], Block 1 [],list_to_v env], t) := by
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant_list,make_const]
  rfl

theorem ifOK (a : tra) (x y z : exp) (ix : exprOK κ φ x) (iy : exprOK κ φ y)
    (iz : exprOK κ φ z) : exprOK κ φ (.If a x y z) := by
  intro env s t r u e h ha hr hn
  rw [evaluate_def.2.2.2.1] at e
  rw [can_interpret] at h
  rcases ex : evaluate ([x],env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
  · obtain ⟨d,q,hq,rq⟩ := ix env s t _ _ ex h.1 ha hr (by simp)
    have ec := recCall hr hq 0 0 0 [make_const (to_constant x),make_const (to_constant y),
      make_const (to_constant z)] (by simp [LENGTH]) rfl
    have hp := interp_assum_leq ⟨ha,evaluate_clock_help.1 _ _ _ ex⟩
    split at e
    · rename_i ht
      obtain ⟨k,w,hw,rw'⟩ := iy env p q _ _ e h.2.1 hp rq hn
      have ey := recCall rq hw 0 0 1 [make_const (to_constant x),make_const (to_constant y),
        make_const (to_constant z)] (by simp [LENGTH]) rfl
      refine ⟨d+3+(k+3),w,?_,rw'⟩
      rw [IfI,evaluate_def.2.2.2.1,padI ec (by simp) (k+3)]
      simp only [ht,if_true,ey]
    rename_i hf
    split at e
    · rename_i ht
      obtain ⟨k,w,hw,rw'⟩ := iz env p q _ _ e h.2.2 hp rq hn
      have ez := recCall rq hw 0 0 2 [make_const (to_constant x),make_const (to_constant y),
        make_const (to_constant z)] (by simp [LENGTH]) rfl
      refine ⟨d+3+(k+3),w,?_,rw'⟩
      rw [IfI,evaluate_def.2.2.2.1,padI ec (by simp) (k+3)]
      simp only [hf,ht,if_false,if_true,ez]
    cases e; contradiction
  · cases e
    obtain ⟨d,q,hq,rq⟩ := ix env s t _ _ ex h.1 ha hr hn
    have ec := recCall hr hq 0 0 0 [make_const (to_constant x),make_const (to_constant y),
      make_const (to_constant z)] (by simp [LENGTH]) rfl
    exact ⟨d+3,q,by rw [IfI,evaluate_def.2.2.2.1,ec],rq⟩

theorem tickOK (a : tra) (x : exp) (ix : exprOK κ φ x) : exprOK κ φ (.Tick a x) := by
  intro env s t r u e h ha hr hn
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1] at e
  rw [can_interpret] at h
  have hc := hr.2.2.2.2.2.1.symm
  split at e
  · rename_i hz
    cases e
    refine ⟨0,t,?_,hr⟩
    rw [TickI]
    have hm : 1 ≤ t.max_app := hr.2.2.2.1.symm ▸ hr.2.2.2.2.1
    have hg := hr.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hr.2.2.2.2.2.2.2.1] at hg
    cases eg : t.globals <;> simp [eg,oHD] at hg
    simp [more,callI,getI,evaluate_def,do_app,LENGTH,EL,TL,HD,REVERSE,dest_closure,check_loc,
      ← hc,hz,hm,get_global,eg,hg,DROP]
    rw [← hg,← eg,← hz,hc]
  rename_i hz
  have hp := interp_assum_leq (d := (dec_clock 1 s).clock) ⟨ha,Nat.sub_le _ _⟩
  have rd : state_rel (dec_clock 1 s) (dec_clock 1 t) := by
    simp only [state_rel,dec_clock] at hr ⊢
    grind only
  obtain ⟨d,q,hq,rq⟩ := ix env _ _ _ _ e h hp rd hn
  have ec := recCall rd hq 0 4 0 [make_const (to_constant x)] (by simp [LENGTH]) rfl
  refine ⟨d+2,q,?_,rq⟩
  rw [TickI]
  simp only [more,dec_clock,show d+3+(t.clock-1) = d+2+t.clock by omega] at ec
  exact ec

theorem letOK (a : tra) (xs : List exp) (x : exp) (ix : exprOK κ φ x) (il : listOK κ φ xs) :
    exprOK κ φ (.Let a xs x) := by
  intro env s t r u e h ha hr hn
  rw [evaluate_def.2.2.2.2.1] at e
  rw [can_interpret] at h
  rcases ex : evaluate (xs,env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
  · obtain ⟨d,q,hq,rq⟩ := il env s t _ _ ex h.2 ha hr (by simp)
    have ec := recCall hr hq 0 1 0 [make_const (to_constant_list xs),make_const (to_constant x)]
      (by simp [LENGTH]) rfl
    obtain ⟨k,w,hw,rw'⟩ := ix _ _ _ _ _ e h.1 (interp_assum_leq ⟨ha,evaluate_clock_help.1 _ _ _ ex⟩) rq hn
    have ey := callRun rq hw (.Op .None (.BlockOp .ListAppend) [.Var .None 3,.Var .None 0]) (getI 1 1)
      [list_to_v vs,Block 1 [make_const (to_constant_list xs),make_const (to_constant x)],Block 0 [],list_to_v env]
      (by intro; simp [evaluate_def,HD,EL,TL,LENGTH,REVERSE,do_app,v_to_list_list_to_v])
      (by intro; simp [getI,evaluate_def,HD,EL,TL,LENGTH,REVERSE,do_app])
    refine ⟨d+3+(k+3),w,?_,rw'⟩
    rw [LetI,evaluate_def.2.2.2.2.1,padI ec (by simp [asListI]) (k+3)]
    exact ey
  · cases e
    obtain ⟨d,q,hq,rq⟩ := il env s t _ _ ex h.2 ha hr hn
    have ec := recCall hr hq 0 1 0 [make_const (to_constant_list xs),make_const (to_constant x)]
      (by simp [LENGTH]) rfl
    exact ⟨d+3,q,by rw [LetI,evaluate_def.2.2.2.2.1,ec]; rfl,rq⟩

theorem handleOK (a : tra) (x y : exp) (ix : exprOK κ φ x) (iy : exprOK κ φ y) :
    exprOK κ φ (.Handle a x y) := by
  intro env s t r u e h ha hr hn
  rw [evaluate_def.2.2.2.2.2.2.1] at e
  rw [can_interpret] at h
  rcases ex : evaluate ([x],env,s) with ⟨vs|(x'|ab),p⟩ <;> simp only [ex] at e
  · cases e
    obtain ⟨d,q,hq,rq⟩ := ix env s t _ _ ex h.1 ha hr hn
    have ec := recCall hr hq 0 2 0 [make_const (to_constant x),make_const (to_constant y)]
      (by simp [LENGTH]) rfl
    exact ⟨d+3,q,by rw [HandleI,evaluate_def.2.2.2.2.2.2.1,ec],rq⟩
  · obtain ⟨d,q,hq,rq⟩ := ix env s t _ _ ex h.1 ha hr (by simp)
    have ec := recCall hr hq 0 2 0 [make_const (to_constant x),make_const (to_constant y)]
      (by simp [LENGTH]) rfl
    obtain ⟨k,w,hw,rw'⟩ := iy _ _ _ _ _ e h.2 (interp_assum_leq ⟨ha,evaluate_clock_help.1 _ _ _ ex⟩) rq hn
    have ey := callRun rq hw (.Op .None (.BlockOp (.Cons 0)) [.Var .None 3,.Var .None 0]) (getI 1 1)
      [x',Block 2 [make_const (to_constant x),make_const (to_constant y)],Block 0 [],list_to_v env]
      (by intro; simp [evaluate_def,HD,EL,TL,LENGTH,REVERSE,do_app,list_to_v,cons_tag])
      (by intro; simp [getI,evaluate_def,HD,EL,TL,LENGTH,REVERSE,do_app])
    refine ⟨d+3+(k+3),w,?_,rw'⟩
    rw [HandleI,evaluate_def.2.2.2.2.2.2.1,padI ec (by simp) (k+3)]
    exact ey
  · cases e
    obtain ⟨d,q,hq,rq⟩ := ix env s t _ _ ex h.1 ha hr hn
    have ec := recCall hr hq 0 2 0 [make_const (to_constant x),make_const (to_constant y)]
      (by simp [LENGTH]) rfl
    exact ⟨d+3,q,by rw [HandleI,evaluate_def.2.2.2.2.2.2.1,ec],rq⟩

theorem appOK (a : tra) (x y : exp) (ix : exprOK κ φ x) (iy : exprOK κ φ y) :
    exprOK κ φ (.App a none x [y]) := by
  intro env s t r u e h ha hr hn
  simp only [evaluate_def.2.2.2.2.2.2.2.2.2.2.1,show LENGTH [y] > 0 by simp [LENGTH],if_true] at e
  simp only [can_interpret,can_interpret_list] at h
  rcases ey : evaluate ([y],env,s) with ⟨vs|err,p⟩ <;> simp only [ey] at e
  · obtain ⟨d,q,hq,rq⟩ := iy env s t _ _ ey h.2.2.1.1 ha hr (by simp)
    have ec := recCall hr hq 0 0 1 [make_const (to_constant x),make_const (to_constant y)] (by simp [LENGTH]) rfl
    have hp := interp_assum_leq ⟨ha,evaluate_clock_help.1 _ _ _ ey⟩
    rcases ex : evaluate ([x],env,p) with ⟨fs|err,z⟩ <;> simp only [ex] at e
    · obtain ⟨j,w,hw,rw'⟩ := ix env p q _ _ ex h.2.1 hp rq (by simp)
      have ef := recCall rq hw 0 0 0 [make_const (to_constant x),make_const (to_constant y)]
        (by simp [LENGTH]) rfl
      obtain ⟨k,w',hw',rw''⟩ := hp.2 _ _ _ _ _ _ _ ⟨evaluate_clock_help.1 _ _ _ ex,e,hn⟩ rw'
      refine ⟨d+3+(j+3+k),w',?_,rw''⟩
      rw [AppI,evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
      simp only [padI ec (by simp) (j+3+k),padI ef (by simp) k,LENGTH,List.length_cons,
        List.length_nil,gt_iff_lt,Nat.zero_lt_succ,if_true]
      exact hw'
    · cases e
      obtain ⟨j,w,hw,rw'⟩ := ix env p q _ _ ex h.2.1 hp rq hn
      have ef := recCall rq hw 0 0 0 [make_const (to_constant x),make_const (to_constant y)]
        (by simp [LENGTH]) rfl
      refine ⟨d+3+(j+3),w,?_,rw'⟩
      rw [AppI,evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
      simp [LENGTH,padI ec (by simp) (j+3),ef]
  · cases e
    obtain ⟨d,q,hq,rq⟩ := iy env s t _ _ ey h.2.2.1.1 ha hr hn
    have ec := recCall hr hq 0 0 1 [make_const (to_constant x),make_const (to_constant y)] (by simp [LENGTH]) rfl
    refine ⟨d+3,q,?_,rq⟩
    rw [AppI,evaluate_def.2.2.2.2.2.2.2.2.2.2.1]
    simp [LENGTH,ec]

theorem consOK (x : exp) (xs : List exp) (ix : exprOK κ φ x) (il : listOK κ φ xs) :
    listOK κ φ (x::xs) := by
  intro env s t r u e h ha hr hn
  rw [evaluate_CONS] at e
  rw [can_interpret_list] at h
  rcases ex : evaluate ([x],env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
  · obtain ⟨v,rfl⟩ := evaluate_SING ex
    obtain ⟨d,q,hq,rq⟩ := ix env s t _ _ ex h.1 ha hr (by simp)
    have ec := recCall hr hq 1 0 0 [make_const (to_constant x),make_const (to_constant_list xs)]
      (by simp [LENGTH]) rfl
    have hp := interp_assum_leq ⟨ha,evaluate_clock_help.1 _ _ _ ex⟩
    rcases el : evaluate (xs,env,p) with ⟨ys|err,z⟩ <;> rw [el] at e <;> cases e
    all_goals
      obtain ⟨k,w,hw,rw'⟩ := il env p q _ _ el h.2 hp rq (by first | exact hn | simp)
      have et := recCall rq hw 1 0 1 [make_const (to_constant x),make_const (to_constant_list xs)]
        (by simp [LENGTH]) rfl
      refine ⟨d+3+(k+3),w,?_,rw'⟩
      rw [consI,evaluate_def.2.2.2.2.1,evaluate_def.2.1,padI ec (by simp) (k+3)]
      simp only [et,asListI]
      try simp [evaluate_def,HD,EL,TL,LENGTH,REVERSE,do_app,list_to_v,cons_tag]
  · cases e
    obtain ⟨d,q,hq,rq⟩ := ix env s t _ _ ex h.1 ha hr hn
    have ec := recCall hr hq 1 0 0 [make_const (to_constant x),make_const (to_constant_list xs)]
      (by simp [LENGTH]) rfl
    exact ⟨d+3,q,by rw [consI,evaluate_def.2.2.2.2.1,evaluate_def.2.1,ec]; rfl,rq⟩

theorem varOK (a : tra) (n : Nat) : exprOK κ φ (.Var a n) := by
  intro env s t r u e h ha hr hn
  rw [evaluate_def.2.2.1] at e
  split at e <;> cases e <;> try contradiction
  rename_i hl
  have hm : 1 ≤ t.max_app := hr.2.2.2.1.symm ▸ hr.2.2.2.2.1
  let vs := [Block 0 [Number n],Block 0 [],list_to_v env]
  obtain ⟨k,hk⟩ := clos_interp_el_thm (t4 := t) n env vs vs ⟨hl,hm⟩
  refine ⟨k+2,t,?_,hr⟩
  unfold more
  rw [show k+2+t.clock = k+t.clock+2 by omega]
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,make_const,MAP]
  simp [evaluate_def,do_app,do_int_app,HD,EL,TL,LENGTH,REVERSE,TAKE,DROP,dest_closure,
      check_loc,hm,dec_clock,GENLIST,SNOC,EVERY,OPTION_MAP,evaluate_app_NIL]
  unfold vs at hk
  rw [hk]

theorem nilOK : listOK κ φ [] := by
  intro env s t r u e h ha hr hn
  rw [evaluate_def.1] at e
  cases e
  refine ⟨0,t,?_,hr⟩
  simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant_list,make_const,asListI,more,list_to_v,nil_tag]

theorem natNum (n : Nat) : Num (n : Int) = n := by
  have h : ∃ k : Nat, if (0 : Int) ≤ (n : Int) then (n : Int) = k else (n : Int) = -(k : Int) :=
    ⟨n,by simp⟩
  have h' := Classical.epsilon_spec h
  change (if (0 : Int) ≤ (n : Int) then (n : Int) = (Num n : Int) else (n : Int) = -(Num n : Int)) at h'
  simp at h'
  omega

theorem opNilOK (a : tra) (op : closLang.op) : exprOK κ φ (.Op a op []) := by
  intro env s t r u e h ha hr hn
  simp only [can_interpret,LENGTH,List.length_nil] at h
  have hp := h.1
  unfold can_interpret_op at hp
  split at hp <;> try contradiction
  all_goals
    simp [evaluate_def,do_app,REVERSE,do_int_app] at e
  all_goals
    try
      obtain ⟨rfl,rfl⟩ := e
      refine ⟨0,t,?_,hr⟩
      simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,to_constant_op,make_const,more]
  rename_i n
  cases eg : get_global n s.globals with
  | none => simp [eg] at e; grind only
  | some o =>
    cases o with
    | none => simp [eg] at e; grind only
    | some x =>
      simp [eg] at e
      obtain ⟨rfl,rfl⟩ := e
      rw [hr.2.2.2.2.2.2.2.1] at eg
      refine ⟨0,t,?_,hr⟩
      simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag,to_constant,to_constant_op,make_const,more,eg,natNum,show ¬ (n : Int) < 0 by omega]

def reverseI (_n : Nat) : exp :=
  .Letrec [] none none [(1,.Fn (mlstring.implode (lit "")) none none 1 clos_interp_rev)] <|
    .Let .None [.App .None none (.App .None none (.Var .None 0) [.Var .None 1]) [.Op .None (.BlockOp (.Cons 0)) []]] <|
    .Let .None [.Var .None 3] <|
    .If .None (.Op .None (.BlockOp (.TagLenEq 5 1)) [.Var .None 0]) (.Op .None (.BlockOp (.FromList 0)) [.Var .None 1]) <|
    .If .None (.Op .None (.BlockOp (.TagLenEq 6 1)) [.Var .None 0]) (.Op .None (.BlockOp (.FromList 1)) [.Var .None 1]) <|
    .If .None (.Op .None (.BlockOp (.TagLenEq 7 1)) [.Var .None 0]) (.Op .None (.BlockOp (.FromList 2)) [.Var .None 1]) <|
    .Op .None (.BlockOp (.Cons 0)) []

theorem reverseRun (n : Nat) (vs : List v) (x : v) (env : List v) (t : state κ φ)
    (hm : 1 ≤ t.max_app) (hn : n < 3) :
    evaluate ([reverseI n], list_to_v vs :: Block (n+5) [x] :: [Block 0 [],list_to_v env],more t (2*LENGTH vs + 2)) =
      (Rval [Block n (REVERSE vs)],t) := by
  let rest := list_to_v vs :: Block (n+5) [x] :: [Block 0 [],list_to_v env]
  have hh := clos_interp_rev_thm (t4 := t) vs [] rest rest hm
  unfold more reverseI
  rw [show 2 * LENGTH vs + 2 + t.clock = 2 * LENGTH vs + t.clock + 2 by omega]
  simp [evaluate_def,do_app,do_int_app,HD,EL,TL,LENGTH,REVERSE,TAKE,DROP,dest_closure,
      check_loc,hm,dec_clock,GENLIST,SNOC,EVERY,OPTION_MAP,evaluate_app_NIL]
  simp only [rest,list_to_v,nil_tag,List.append_nil] at hh
  rw [hh]
  have ht : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases ht with rfl|rfl|rfl <;>
    simp [closSem.Boolv,true_tag,false_tag,v_to_list_list_to_v,HD,TL,REVERSE]

theorem dispatchOp (n : Nat) (xs : List exp) (env : List v) (t : state κ φ) (hn : n < 3) :
    bodyI 0 (Block (n+5) [make_const (to_constant_list xs)]) env t =
    evaluate ([.Let .None [callI 1 (.Var .None 2) (getI 0 0)] (reverseI n)],
      [Block (n+5) [make_const (to_constant_list xs)],Block 0 [],list_to_v env],t) := by
  have ht : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases ht with rfl|rfl|rfl <;>
    simp [bodyI,clos_interpreter_body,evaluate_def.2.2.1,evaluate_def.2.2.2.1,
      evaluate_def.2.2.2.2.2.2.2.1,do_app,HD,EL,TL,LENGTH,REVERSE,
      closSem.Boolv,true_tag,false_tag] <;> rfl

theorem opOK (a : tra) (op : closLang.op) (xs : List exp) (il : listOK κ φ xs) :
    exprOK κ φ (.Op a op xs) := by
  by_cases hnil : xs = []
  · subst xs; exact opNilOK a op
  intro env s t r u e h ha hr hn
  have hl : LENGTH xs ≠ 0 := by simpa [LENGTH] using hnil
  rw [can_interpret] at h
  have hp := h.1
  unfold can_interpret_op at hp
  split at hp <;> try contradiction
  rename_i n
  have ht := hp.resolve_left hl
  rw [evaluate_def.2.2.2.2.2.2.2.1] at e
  have eq : make_const (to_constant (.Op a (.BlockOp (.Cons n)) xs)) =
      Block (n+5) [make_const (to_constant_list xs)] := by
    simp [to_constant,to_constant_op,hl,make_const]
  rcases ex : evaluate (xs,env,s) with ⟨vs|err,p⟩ <;> simp [ex,do_app] at e
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨d,q,hq,rq⟩ := il env s t _ _ ex h.2 ha hr (by simp)
    have ec := recCall hr hq 0 (n+5) 0 [make_const (to_constant_list xs)] (by simp [LENGTH]) rfl
    have hm : 1 ≤ q.max_app := rq.2.2.2.1.symm ▸ rq.2.2.2.2.1
    refine ⟨d+3+(2*LENGTH vs+2),q,?_,rq⟩
    rw [eq,dispatchOp _ _ _ _ ht,evaluate_def.2.2.2.2.1,padI ec (by simp [asListI]) (2*LENGTH vs+2)]
    exact reverseRun _ _ _ _ _ hm ht
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨d,q,hq,rq⟩ := il env s t _ _ ex h.2 ha hr hn
    have ec := recCall hr hq 0 (n+5) 0 [make_const (to_constant_list xs)] (by simp [LENGTH]) rfl
    exact ⟨d+3,q,by rw [eq,dispatchOp _ _ _ _ ht,evaluate_def.2.2.2.2.1,ec]; rfl,rq⟩

theorem allOK (κ φ : Type) :
    (∀ x, exprOK κ φ x) ∧ (∀ xs, listOK κ φ xs ∧ ∀ x, xs = [x] → exprOK κ φ x) := by
  apply can_interpret.mutual_induct
  · exact varOK
  · exact ifOK
  · exact fun a xs x ix il => letOK a xs x ix il.1
  · exact fun a op xs il => opOK a op xs il.1
  · exact raiseOK
  · exact tickOK
  · intros; simp [exprOK,can_interpret]
  · exact handleOK
  · intros; simp [exprOK,can_interpret]
  · intro a o x xs ix il
    cases o with
    | some => simp [exprOK,can_interpret,IS_NONE]
    | none =>
      match xs with
      | [] => simp [exprOK,can_interpret,LENGTH]
      | [y] => exact appOK a x y ix (il.2 y rfl)
      | _::_::_ => simp [exprOK,can_interpret,LENGTH]
  · intros; simp [exprOK,can_interpret]
  · exact ⟨nilOK,by simp⟩
  · intro x xs ix il
    exact ⟨consOK x xs ix il.1,by intro y e; cases e; exact ix⟩

end Aux.M9PartB

namespace clos_interpProof
open HOL misc ffi fpSem backend_common closLang closSem clos_interp
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open backendProps (pure_cc pure_co)

/- HOL4: (∀e env (s4:('c,'ffi) closSem$state) (t4:('c,'ffi) closSem$state) r s5.
     evaluate ([e],env,s4) = (r,s5) ∧
     can_interpret e ∧
     interp_assum (:γ) (:'ffi) s4.clock ∧
     state_rel s4 t4 ∧
     r ≠ Rerr (Rabort Rtype_error) ⇒
     ∃c t5.
       evaluate ([clos_interpreter_body],
                 [make_const (to_constant e); Block 0 []; list_to_v env],
                 t4 with clock := c + t4.clock) = (r,t5) ∧
       state_rel s5 t5) ∧
  (∀es env (s4:('c,'ffi) closSem$state) (t4:('c,'ffi) closSem$state) r s5.
     evaluate (es,env,s4) = (r,s5) ∧
     can_interpret_list es ∧
     interp_assum (:γ) (:'ffi) s4.clock ∧
     state_rel s4 t4 ∧
     r ≠ Rerr (Rabort Rtype_error) ⇒
     ∃c t5 r5.
       evaluate ([clos_interpreter_body],
                 [make_const (to_constant_list es); Block 1 []; list_to_v env],
                 t4 with clock := c + t4.clock) = (r5,t5) ∧
       state_rel s5 t5 ∧
       case r of
       | Rval vs => r5 = Rval [list_to_v vs]
       | _ => r = r5) -/
theorem clos_interpreter_correct {κ φ : Type} :
    (∀ (e : exp) (env : List closSem.v) (s4 t4 : closSem.state κ φ)
        (r : result (List closSem.v) closSem.v) (s5 : closSem.state κ φ),
      closSem.evaluate ([e], env, s4) = (r, s5) ∧
      can_interpret e ∧
      interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s4.clock ∧
      state_rel s4 t4 ∧
      r ≠ Rerr (Rabort Rtype_error) →
      ∃ (c : Nat) (t5 : closSem.state κ φ),
        closSem.evaluate
          ([clos_interpreter_body],
           [make_const (to_constant e), closSem.v.Block 0 [], list_to_v env],
           { t4 with clock := c + t4.clock }) = (r, t5) ∧
        state_rel s5 t5) ∧
    (∀ (es : List exp) (env : List closSem.v) (s4 t4 : closSem.state κ φ)
        (r : result (List closSem.v) closSem.v) (s5 : closSem.state κ φ),
      closSem.evaluate (es, env, s4) = (r, s5) ∧
      can_interpret_list es ∧
      interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s4.clock ∧
      state_rel s4 t4 ∧
      r ≠ Rerr (Rabort Rtype_error) →
      ∃ (c : Nat) (t5 : closSem.state κ φ) (r5 : result (List closSem.v) closSem.v),
        closSem.evaluate
          ([clos_interpreter_body],
           [make_const (to_constant_list es), closSem.v.Block 1 [], list_to_v env],
           { t4 with clock := c + t4.clock }) = (r5, t5) ∧
        state_rel s5 t5 ∧
        match r with
        | .Rval vs => r5 = Rval [list_to_v vs]
        | .Rerr _ => r = r5) := by
  constructor
  · rintro x env s t r u ⟨e,h,ha,hr,hn⟩
    exact (Aux.M9PartB.allOK κ φ).1 x env s t r u e h ha hr hn
  · rintro xs env s t r u ⟨e,h,ha,hr,hn⟩
    obtain ⟨d,w,hw,rw'⟩ := ((Aux.M9PartB.allOK κ φ).2 xs).1 env s t r u e h ha hr hn
    exact ⟨d,w,_,hw,rw',by cases r <;> rfl⟩

/- HOL4: opt_interp e = SOME x ∧
  interp_assum (:γ) (:'ffi) s4.clock ∧
  evaluate ([e],[],s4:('c,'ffi) closSem$state) = (r,s5) ∧
  state_rel s4 t4 ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
  ∃ck t5.
    evaluate ([x],[],t4 with clock := ck + t4.clock) = (r,t5) ∧
    state_rel s5 (t5:('c,'ffi) closSem$state) -/
theorem opt_interp_thm {κ φ : Type} {e x : exp} {s4 t4 s5 : closSem.state κ φ}
    {r : result (List closSem.v) closSem.v} :
    opt_interp e = some x ∧
    interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s4.clock ∧
    closSem.evaluate ([e], [], s4) = (r, s5) ∧
    state_rel s4 t4 ∧ r ≠ Rerr (Rabort Rtype_error) →
    ∃ (ck : Nat) (t5 : closSem.state κ φ),
      closSem.evaluate ([x], [], { t4 with clock := ck + t4.clock }) = (r, t5) ∧
      state_rel s5 t5 := by
  rintro ⟨ho,ha,he,hr,hn⟩
  unfold opt_interp at ho
  split at ho <;> try contradiction
  rename_i h
  cases ho
  obtain ⟨c,t,ht,hrel⟩ := clos_interpreter_correct.1 _ _ _ _ _ _ ⟨he,h.1,ha,hr,hn⟩
  have hm : 1 ≤ t4.max_app := by
    rw [hr.2.2.2.1]
    exact hr.2.2.2.2.1
  refine ⟨c+3,t,?_,hrel⟩
  rw [show c + 3 + t4.clock = c + t4.clock + 3 by omega]
  have hg := @evaluate_Global_0 κ φ s4 t4 .None [] (c + t4.clock + 3) hr
  simp [evaluate_def.2.2.2.2.2.2.2.2.2.2.1,evaluate_Constant,evaluate_Cons_nil,hg,
    LENGTH,List.length_cons,List.length_nil,gt_iff_lt,Nat.zero_lt_succ,if_true,
    HD,evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.2.2,dest_closure,check_loc,hm,
    Nat.not_lt_zero,Nat.lt_irrefl, Nat.add_zero, REVERSE,TAKE,DROP,List.reverse_cons,
    List.reverse_nil,List.take_succ_cons,List.drop_succ_cons,List.take_nil,List.drop_zero,
    List.nil_append,List.cons_append,List.append_nil,not_false_eq_true,and_self,dec_clock,
    clos_interpreter,evaluate_def.2.2.2.2.2.2.2.2.1,evaluate_app_NIL, Nat.add_sub_cancel]
  simp only [list_to_v,nil_tag] at ht
  rw [ht]
  grind only

/- HOL4: ∀l s4 t4 s5 r.
    interp_assum (:γ) (:'ffi) s4.clock ∧
    evaluate ([l],[],s4) = (r,s5) ∧
    state_rel s4 t4 ∧
    r ≠ Rerr (Rabort Rtype_error) ⇒
    ∃ck (t5:('c,'ffi) closSem$state).
      evaluate ([opt_interp1 l],[],t4 with clock := t4.clock + ck) = (r,t5) ∧
      state_rel s5 t5 -/
theorem opt_interp1_thm' {κ φ : Type} :
    ∀ (l : exp) (s4 t4 s5 : closSem.state κ φ) (r : result (List closSem.v) closSem.v),
      interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s4.clock ∧
      closSem.evaluate ([l], [], s4) = (r, s5) ∧
      state_rel s4 t4 ∧
      r ≠ Rerr (Rabort Rtype_error) →
      ∃ (ck : Nat) (t5 : closSem.state κ φ),
        closSem.evaluate ([opt_interp1 l], [], { t4 with clock := t4.clock + ck }) = (r, t5) ∧
        state_rel s5 t5 := by
  rintro l s t u r ⟨h,he,hr,hn⟩
  unfold opt_interp1
  split
  · rename_i x hx
    obtain ⟨k,t',ek,rk⟩ := opt_interp_thm ⟨hx,h,he,hr,hn⟩
    exact ⟨k,t',by rw [Nat.add_comm]; exact ek,rk⟩
  · obtain ⟨k,t',ek,rk⟩ := h.1 [l] s [] t r u ⟨Nat.le_refl _,he,hn⟩ hr
    exact ⟨k,t',by rw [Nat.add_comm]; exact ek,rk⟩

/- HOL4: ∀l s4 t4 s5 r.
    interp_assum (:γ) (:'ffi) s4.clock ∧
    evaluate (l,[],s4) = (r,s5) ∧
    state_rel s4 t4 ∧
    r ≠ Rerr (Rabort Rtype_error) ⇒
    ∃ck (t5:('c,'ffi) closSem$state).
      evaluate (MAP opt_interp1 l,[],t4 with clock := t4.clock + ck) = (r,t5) ∧
      state_rel s5 t5 -/
theorem opt_interp1_thm {κ φ : Type} :
    ∀ (l : List exp) (s4 t4 s5 : closSem.state κ φ) (r : result (List closSem.v) closSem.v),
      interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s4.clock ∧
      closSem.evaluate (l, [], s4) = (r, s5) ∧
      state_rel s4 t4 ∧
      r ≠ Rerr (Rabort Rtype_error) →
      ∃ (ck : Nat) (t5 : closSem.state κ φ),
        closSem.evaluate (MAP opt_interp1 l, [], { t4 with clock := t4.clock + ck }) = (r, t5) ∧
        state_rel s5 t5 := by
  intro l
  induction l with
  | nil =>
    intro s t u r
    rintro ⟨_,he,hr,_⟩
    rw [evaluate_def.1] at he
    cases he
    exact ⟨0,t,by simpa using evaluate_def.1 t [],hr⟩
  | cons x xs ih =>
    rintro s t u r ⟨ha,he,hr,hn⟩
    rw [closProps.evaluate_CONS] at he
    rcases ex : evaluate ([x],[],s) with ⟨v|e,s'⟩
    · rw [ex] at he
      dsimp only at he
      obtain ⟨ck,t',et,rt⟩ := opt_interp1_thm' _ _ _ _ _ ⟨ha,ex,hr,by simp⟩
      have ha' := interp_assum_leq ⟨ha,evaluate_clock_help.1 _ _ _ ex⟩
      rcases el : evaluate (xs,[],s') with ⟨w|err,s''⟩
      · rw [el] at he
        cases he
        obtain ⟨k,z,ez,rz⟩ := ih _ _ _ _ ⟨ha',el,rt,by simp⟩
        have ek := closProps.evaluate_add_clock _ _ _ _ _ ⟨et,by simp⟩ k
        refine ⟨ck+k,z,?_,rz⟩
        simp only [MAP,List.map_cons] at *
        rw [closProps.evaluate_CONS, ← Nat.add_assoc, ek]
        simp only [ez]
      · rw [el] at he
        cases he
        obtain ⟨k,z,ez,rz⟩ := ih _ _ _ _ ⟨ha',el,rt,hn⟩
        have ek := closProps.evaluate_add_clock _ _ _ _ _ ⟨et,by simp⟩ k
        refine ⟨ck+k,z,?_,rz⟩
        simp only [MAP,List.map_cons] at *
        rw [closProps.evaluate_CONS, ← Nat.add_assoc, ek]
        simp only [ez]
    · rw [ex] at he
      cases he
      obtain ⟨ck,t',et,rt⟩ := opt_interp1_thm' _ _ _ _ _ ⟨ha,ex,hr,hn⟩
      refine ⟨ck,t',?_,rt⟩
      simp only [MAP,List.map_cons]
      rw [closProps.evaluate_CONS,et]

/- HOL4: interp_assum (:'c) (:'ffi) s4.clock ∧
  evaluate ([e],[],s4) = (r,s5) ∧ state_rel s4 t4 ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
  ∃ck (t5:('c,'ffi) closSem$state).
    evaluate ([insert_interp1 e],[],t4 with clock := t4.clock + ck) = (r,t5) ∧
    state_rel s5 t5 -/
theorem evaluate_insert_interp1 {κ φ : Type} {e : exp} {s4 t4 s5 : closSem.state κ φ}
    {r : result (List closSem.v) closSem.v} :
    interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s4.clock ∧
    closSem.evaluate ([e], [], s4) = (r, s5) ∧ state_rel s4 t4 ∧ r ≠ Rerr (Rabort Rtype_error) →
    ∃ (ck : Nat) (t5 : closSem.state κ φ),
      closSem.evaluate ([insert_interp1 e], [], { t4 with clock := t4.clock + ck }) = (r, t5) ∧
      state_rel s5 t5 := by
  rintro ⟨ha,he,hr,hn⟩
  have orig := opt_interp1_thm' _ _ _ _ _ ⟨ha,he,hr,hn⟩
  unfold insert_interp1
  unfold opt_interp1 at orig
  split <;> rename_i h <;> rw [h] at orig
  · exact orig
  · cases e <;> try exact orig
    rename_i tr xs body
    rw [evaluate_def.2.2.2.2.1] at he
    rcases ex : evaluate (xs,[],s4) with ⟨vs|err,u⟩
    · rw [ex] at he
      dsimp only at he
      obtain ⟨ck,t',et,rt⟩ := opt_interp1_thm _ _ _ _ _ ⟨ha,ex,hr,by simp⟩
      obtain ⟨k,z,ez,rz⟩ := ha.1 _ _ _ _ _ _ ⟨evaluate_clock_help.1 _ _ _ ex,he,hn⟩ rt
      have ek := closProps.evaluate_add_clock _ _ _ _ _ ⟨et,by simp⟩ k
      refine ⟨ck+k,z,?_,rz⟩
      rw [evaluate_def.2.2.2.2.1,← Nat.add_assoc,ek]
      rw [Nat.add_comm k] at ez
      exact ez
    · rw [ex] at he
      cases he
      obtain ⟨ck,t',et,rt⟩ := opt_interp1_thm _ _ _ _ _ ⟨ha,ex,hr,hn⟩
      exact ⟨ck,t',by rw [evaluate_def.2.2.2.2.1,et],rt⟩

/- HOL4: ∀exps s4 s5 r t4.
    interp_assum (:'c) (:'ffi) s4.clock ∧
    evaluate (exps,[],s4) = (r,s5) ∧ state_rel s4 t4 ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
    ∃ck (t5:('c,'ffi) closSem$state).
      evaluate (insert_interp exps,[],t4 with clock := t4.clock + ck) = (r,t5) ∧
      state_rel s5 t5 -/
theorem evaluate_insert_interp {κ φ : Type} :
    ∀ (exps : List exp) (s4 s5 : closSem.state κ φ) (r : result (List closSem.v) closSem.v)
      (t4 : closSem.state κ φ),
      interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) s4.clock ∧
      closSem.evaluate (exps, [], s4) = (r, s5) ∧ state_rel s4 t4 ∧
      r ≠ Rerr (Rabort Rtype_error) →
      ∃ (ck : Nat) (t5 : closSem.state κ φ),
        closSem.evaluate (insert_interp exps, [], { t4 with clock := t4.clock + ck }) = (r, t5) ∧
        state_rel s5 t5 := by
  unfold insert_interp
  intro l
  induction l with
  | nil =>
    intro s u r t
    rintro ⟨_,he,hr,_⟩
    rw [evaluate_def.1] at he
    cases he
    exact ⟨0,t,by simpa using evaluate_def.1 t [],hr⟩
  | cons x xs ih =>
    rintro s u r t ⟨ha,he,hr,hn⟩
    rw [closProps.evaluate_CONS] at he
    rcases ex : evaluate ([x],[],s) with ⟨v|e,s'⟩
    · rw [ex] at he
      dsimp only at he
      obtain ⟨ck,t',et,rt⟩ := evaluate_insert_interp1 ⟨ha,ex,hr,by simp⟩
      have ha' := interp_assum_leq ⟨ha,evaluate_clock_help.1 _ _ _ ex⟩
      rcases el : evaluate (xs,[],s') with ⟨w|err,s''⟩
      · rw [el] at he
        cases he
        obtain ⟨k,z,ez,rz⟩ := ih _ _ _ _ ⟨ha',el,rt,by simp⟩
        have ek := closProps.evaluate_add_clock _ _ _ _ _ ⟨et,by simp⟩ k
        refine ⟨ck+k,z,?_,rz⟩
        simp only [MAP,List.map_cons] at *
        rw [closProps.evaluate_CONS, ← Nat.add_assoc, ek]
        simp only [ez]
      · rw [el] at he
        cases he
        obtain ⟨k,z,ez,rz⟩ := ih _ _ _ _ ⟨ha',el,rt,hn⟩
        have ek := closProps.evaluate_add_clock _ _ _ _ _ ⟨et,by simp⟩ k
        refine ⟨ck+k,z,?_,rz⟩
        simp only [MAP,List.map_cons] at *
        rw [closProps.evaluate_CONS, ← Nat.add_assoc, ek]
        simp only [ez]
    · rw [ex] at he
      cases he
      obtain ⟨ck,t',et,rt⟩ := evaluate_insert_interp1 ⟨ha,ex,hr,hn⟩
      refine ⟨ck,t',?_,rt⟩
      simp only [MAP,List.map_cons]
      rw [closProps.evaluate_CONS,et]

/- HOL4: state_rel s1 s2 ⇒ s1.refs = s2.refs ∧ s1.clock = s2.clock -/
theorem state_rel_refs_clocks_eqs {κ φ : Type} {s1 s2 : closSem.state κ φ} :
    state_rel s1 s2 → s1.refs = s2.refs ∧ s1.clock = s2.clock := by
  rintro ⟨_,_,_,_,_,hc,_,_,hr,_⟩
  exact ⟨hr,hc.symm⟩

/- HOL4: state_rel s1 s2 ⇒
    update_thunk [RefPtr v ptr] s1.refs vs = SOME refs1 ⇒
      ∃refs2. update_thunk [RefPtr v ptr] s2.refs vs = SOME refs2 ∧
              state_rel (s1 with refs := refs1) (s2 with refs := refs2) -/
theorem state_rel_update_thunk {κ φ : Type} {s1 s2 : closSem.state κ φ} {b : Prop} {ptr : Nat}
    {vs : List closSem.v} {refs1 : fmap Nat (closSem.ref closSem.v)} :
    state_rel s1 s2 →
      closSem.update_thunk [closSem.v.RefPtr b ptr] s1.refs vs = some refs1 →
        ∃ refs2, closSem.update_thunk [closSem.v.RefPtr b ptr] s2.refs vs = some refs2 ∧
          state_rel { s1 with refs := refs1 } { s2 with refs := refs2 } := by
  intro h hu
  refine ⟨refs1,?_,?_⟩
  · rw [← (state_rel_refs_clocks_eqs h).1]; exact hu
  · simp only [state_rel] at *
    grind only

end clos_interpProof

namespace Aux.M9PartB
open closProps HOL misc ffi fpSem backend_common closLang closSem
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
variable {κ κ' φ : Type}

open clos_interpProof clos_interp
open backendProps (pure_cc pure_co)
theorem interpInstall {vs : List v} {s u t : state κ φ} {r : result (List exp) v}
    (he : do_install vs s = (r,u)) (hn : r ≠ Rerr (Rabort Rtype_error)) (hr : state_rel s t) :
    ∃ w, do_install vs t =
      ((match r with | .Rval es => Rval (insert_interp es) | .Rerr e => Rerr e),w) ∧
      state_rel u w := by
  obtain ⟨ho,hs,ht,hm,hp,hc,hf,hg,hv,hcc,hco,hh,hq⟩ := hr
  unfold do_install at he ⊢
  dsimp only at he ⊢
  rw [hcc] at he
  repeat' split at he <;> try (simp at he; obtain ⟨rfl,rfl⟩ := he; contradiction)
  all_goals
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    refine ⟨{t with clock := t.clock - 1, compile_oracle := shift_seq 1 t.compile_oracle, ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle},?_,?_⟩
    · simp only [hco,pure_co,Function.comp_apply,PAIR_MAP,I,ho,shift_seq,ht,hs,pure_cc] at *
      simp only [*,if_true,if_false,FUPDATE_LIST,List.foldl_nil]
      simp [*,insert_interp,MAP]
    · simp only [state_rel,shift_seq,ho,FUPDATE_LIST,hco,hq,hc,List.foldl_nil,hs,ht]
      simp [*,Function.comp_def,shift_seq]
      exact ⟨rfl,hg ▸ hh⟩

theorem interpDec {s t : state κ φ} (n : Nat) (hr : state_rel s t) :
    state_rel (dec_clock n s) (dec_clock n t) := by
  simp only [state_rel,dec_clock] at *
  grind only

theorem interpApp {s t : state κ φ} (op : closLang.op) (vs : List v) (hr : state_rel s t) :
    do_app op vs t = semanticPrimitivesProps.map_result (fun p => (p.1,withData p.2 t)) I (do_app op vs s) := by
  have h := appTransport op vs s t
  have eq : withData s t = t := by
    obtain ⟨_,_,_,_,_,_,hf,hg,hv,_,_,_,hp⟩ := hr
    simp only [withData,hg,hv,← hf,← hp]
  rw [eq] at h
  exact h

theorem interpAppState {s t u : state κ φ} {op : closLang.op} {vs : List v} {x : v}
    (hr : state_rel s t) (he : do_app op vs s = Rval (x,u)) :
    state_rel u (withData u t) := by
  have hd := do_app_const he
  have hh := do_app_oHD_globals he hr.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [state_rel,withData,hd.2.2.2.1] at *
  grind only

def runI (m : Nat) (s : state κ φ)
    (f : state κ φ → result (List v) v × state κ φ) : Prop :=
  ∀ t r u, s.clock ≤ m → f s = (r,u) → r ≠ Rerr (Rabort Rtype_error) → state_rel s t →
    ∃ d w, f {t with clock := t.clock + d} = (r,w) ∧ state_rel u w

theorem addI {xs : List exp} {env : List v} {s u : state κ φ} {r : result (List v) v}
    {d : Nat} (e : evaluate (xs,env,{s with clock := s.clock + d}) = (r,u))
    (hn : r ≠ Rerr (Rabort Rtimeout_error)) (k : Nat) :
    evaluate (xs,env,{s with clock := s.clock + (d+k)}) = (r,{u with clock := u.clock + k}) := by
  rw [← Nat.add_assoc]
  exact evaluate_add_clock _ _ _ _ _ ⟨e,hn⟩ k

set_option maxHeartbeats 5000000 in
theorem runs (m : Nat) (prev : ∀ n, n < m →
    interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) n) :
    (∀ p : List exp × List v × state κ φ, runI m p.2.2 (fun z => evaluate (p.1,p.2.1,z))) ∧
    (∀ l f xs (s : state κ φ), runI m s (evaluate_app l f xs)) := by
  apply evaluate_ind
  repeat' apply And.intro
  all_goals simp only [runI]
  · intro env s t r u _ e _ hr
    rw [evaluate_def.1] at e
    cases e
    exact ⟨0,t,evaluate_def.1 _ _,hr⟩
  · rintro x y xs env s ⟨tail,head⟩ t r u le e hn hr
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate ([x],env,s) with ⟨a|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨d,q,hq,rq⟩ := head t _ _ le ex (by simp) hr
      rcases ey : evaluate (y::xs,env,p) with ⟨b|err,z⟩ <;> simp only [ey] at e <;> cases e
      · obtain ⟨k,w,hw,rw'⟩ := tail _ _ _ ⟨ex,rfl⟩ q _ _ (Nat.le_trans (evaluate_clock_help.1 _ _ _ ex) le) ey (by simp) rq
        exact ⟨d+k,w,by rw [addI hq (by simp) k]; simp only [hw],rw'⟩
      · obtain ⟨k,w,hw,rw'⟩ := tail _ _ _ ⟨ex,rfl⟩ q _ _ (Nat.le_trans (evaluate_clock_help.1 _ _ _ ex) le) ey hn rq
        exact ⟨d+k,w,by rw [addI hq (by simp) k]; simp only [hw],rw'⟩
    · cases e
      obtain ⟨d,q,hq,rq⟩ := head t _ _ le ex hn hr
      exact ⟨d,q,by rw [hq],rq⟩
  · intro a n env s t r u _ e hn hr
    simp only [evaluate_def] at e ⊢
    split at e <;> cases e <;> first | contradiction | exact ⟨0,t,by simp [*],hr⟩
  · rintro a x y z env s ⟨fz,fy,fx⟩ t r u le e hn hr
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate ([x],env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨d,q,hq,rq⟩ := fx t _ _ le ex (by simp) hr
      have hle := Nat.le_trans (evaluate_clock_help.1 _ _ _ ex) le

      split at e
      · rename_i h
        obtain ⟨k,w,hw,rw'⟩ := fy _ _ _ ⟨ex,rfl,h⟩ q _ _ hle e hn rq
        exact ⟨d+k,w,by rw [addI hq (by simp) k]; simp only [h,if_true,hw],rw'⟩
      rename_i h
      split at e
      · rename_i h'
        obtain ⟨k,w,hw,rw'⟩ := fz _ _ _ ⟨ex,rfl,h,h'⟩ q _ _ hle e hn rq
        exact ⟨d+k,w,by rw [addI hq (by simp) k]; simp only [h,h',if_false,if_true,hw],rw'⟩
      cases e; contradiction
    · cases e
      obtain ⟨d,q,hq,rq⟩ := fx t _ _ le ex hn hr
      exact ⟨d,q,by rw [hq],rq⟩
  · rintro a xs x env s ⟨body,init⟩ t r u le e hn hr
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate (xs,env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨d,q,hq,rq⟩ := init t _ _ le ex (by simp) hr
      obtain ⟨k,w,hw,rw'⟩ := body _ _ _ ⟨ex,rfl⟩ q _ _ (Nat.le_trans (evaluate_clock_help.1 _ _ _ ex) le) e hn rq
      exact ⟨d+k,w,by rw [addI hq (by simp) k]; exact hw,rw'⟩
    · cases e
      obtain ⟨d,q,hq,rq⟩ := init t _ _ le ex hn hr
      exact ⟨d,q,by rw [hq],rq⟩
  · intro a x env s fx t r u le e hn hr
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate ([x],env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e <;> cases e
    · obtain ⟨d,q,hq,rq⟩ := fx t _ _ le ex (by simp) hr
      exact ⟨d,q,by rw [hq],rq⟩
    · obtain ⟨d,q,hq,rq⟩ := fx t _ _ le ex hn hr
      exact ⟨d,q,by rw [hq],rq⟩
  · rintro a x y env s ⟨fy,fx⟩ t r u le e hn hr
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate ([x],env,s) with ⟨vs|(_|_),p⟩ <;> simp only [ex] at e
    · cases e
      obtain ⟨d,q,hq,rq⟩ := fx t _ _ le ex hn hr
      exact ⟨d,q,by rw [hq],rq⟩
    · obtain ⟨d,q,hq,rq⟩ := fx t _ _ le ex (by simp) hr
      obtain ⟨k,w,hw,rw'⟩ := fy _ _ _ _ ⟨ex,rfl,rfl⟩ q _ _ (Nat.le_trans (evaluate_clock_help.1 _ _ _ ex) le) e hn rq
      exact ⟨d+k,w,by rw [addI hq (by simp) k]; exact hw,rw'⟩
    · cases e
      obtain ⟨d,q,hq,rq⟩ := fx t _ _ le ex hn hr
      exact ⟨d,q,by rw [hq],rq⟩

  · rintro a op xs env s ⟨_,th,init⟩ t r u le e hn hr
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate (xs,env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨d,q,hq,rq⟩ := init t _ _ le ex (by simp) hr
      have hle := Nat.le_trans (evaluate_clock_help.1 _ _ _ ex) le

      by_cases hi : op = Install
      · rw [if_pos hi] at e
        rcases ei : do_install (REVERSE vs) p with ⟨es|err,z⟩ <;> simp only [ei] at e
        · obtain ⟨w,ew,rw'⟩ := interpInstall ei (by simp) rq
          change do_install _ q = (Rval (insert_interp es),w) at ew
          have hz := do_install_clock ei
          have ha := prev z.clock (by omega)
          rcases ev : evaluate (es,[],z) with ⟨l|err,z'⟩ <;> simp only [ev] at e <;> cases e
          · obtain ⟨k,v',ev',rv⟩ := evaluate_insert_interp _ _ _ _ _ ⟨ha,ev,rw',by simp⟩
            refine ⟨d+k,v',?_,rv⟩
            rw [addI hq (by simp) k]
            simp only [hi,if_true,do_install_add_to_clock ew,ev']
          · obtain ⟨k,v',ev',rv⟩ := evaluate_insert_interp _ _ _ _ _ ⟨ha,ev,rw',hn⟩
            refine ⟨d+k,v',?_,rv⟩
            rw [addI hq (by simp) k]
            simp only [hi,if_true,do_install_add_to_clock ew,ev']
        · cases e
          obtain ⟨w,ew,rw'⟩ := interpInstall ei (by simpa using hn) rq
          exact ⟨d,w,by rw [hq]; simp only [hi,if_true,ew],rw'⟩
      rw [if_neg hi] at e
      by_cases hf : op = ThunkOp ast.ForceThunk
      · rw [if_pos hf] at e
        have eq := (state_rel_refs_clocks_eqs rq).1
        split at e <;> try (cases e; contradiction)
        · rename_i x hx
          cases e
          exact ⟨d,q,by rw [hq]; simp only [hi,hf,reduceCtorEq,if_true,if_false,← eq,hx],rq⟩
        · rename_i f h
          have ih := th _ _ _ _ _ ⟨ex,rfl,hi,hf,h,rfl⟩
          rw [eq] at h
          rcases ev : evaluate ([AppUnit (Var .None 0)],[f],p) with ⟨l|err,z⟩ <;> simp only [ev] at e
          · obtain ⟨k,w,hw,rw'⟩ := ih q _ _ hle ev (by simp) rq
            split at e <;> cases e <;> try contradiction
            rename_i rs he
            refine ⟨d+k,{w with refs := rs},?_,?_⟩
            · rw [addI hq (by simp) k]
              simp only [hi,hf,reduceCtorEq,if_true,if_false,h,hw,← (state_rel_refs_clocks_eqs rw').1,he]
            · simp only [state_rel] at rw' ⊢
              grind only
          · cases e
            obtain ⟨k,w,hw,rw'⟩ := ih q _ _ hle ev hn rq
            refine ⟨d+k,w,?_,rw'⟩
            rw [addI hq (by simp) k]
            simp only [hi,hf,reduceCtorEq,if_true,if_false,h,hw]
      rw [if_neg hf] at e
      rcases ea : do_app op (REVERSE vs) p with ⟨⟨x,z⟩⟩|err <;> simp only [ea] at e <;> cases e
      · refine ⟨d,_,?_,interpAppState rq ea⟩
        rw [hq]
        simp only [hi,hf,if_false,interpApp _ _ rq,ea,semanticPrimitivesProps.map_result]
      · refine ⟨d,q,?_,rq⟩
        rw [hq]
        cases err <;> simp only [hi,hf,if_false,interpApp _ _ rq,ea,semanticPrimitivesProps.map_result,semanticPrimitivesProps.map_error_result,I]
    · cases e
      obtain ⟨d,q,hq,rq⟩ := init t _ _ le ex hn hr
      exact ⟨d,q,by rw [hq],rq⟩

  · intro a l vs n x env s t r u _ e hn hr
    simp only [evaluate_def,hr.2.2.2.1] at e ⊢
    repeat' split at e
    all_goals cases e <;> first | contradiction | exact ⟨0,t,by simp [*]; rw [← hr.2.2.2.1],hr⟩
  · intro a l names fs x env s ih t r u le e hn hr
    simp only [evaluate_def,hr.2.2.2.1] at e ⊢
    split at e <;> try (cases e; contradiction)
    rename_i h
    split at e <;> try (cases e; contradiction)
    rename_i ed he
    obtain ⟨d,w,hw,rw'⟩ := ih _ _ ed ⟨h,rfl,rfl,he⟩ t _ _ le e hn hr
    exact ⟨d,w,by simp only [h,if_true,he]; rw [← hr.2.2.2.1]; exact hw,rw'⟩
  · rintro a l x args env s ⟨ap,fx,fa⟩ t r u le e hn hr
    simp only [evaluate_def] at e ⊢
    split at e <;> try (cases e; contradiction)
    rename_i h
    rcases ea : evaluate (args,env,s) with ⟨vs|err,p⟩ <;> simp only [ea] at e
    · obtain ⟨d,q,hq,rq⟩ := fa h t _ _ le ea (by simp) hr
      have hle := Nat.le_trans (evaluate_clock_help.1 _ _ _ ea) le
      have ix := fx _ _ _ ⟨h,ea,rfl⟩
      rcases ex : evaluate ([x],env,p) with ⟨ys|err,z⟩ <;> simp only [ex] at e
      · obtain ⟨j,w,hw,rw'⟩ := ix q _ _ hle ex (by simp) rq
        obtain ⟨k,z',ez,rz⟩ := ap _ _ _ _ _ _ ⟨h,ea,rfl,ex,rfl⟩ w _ _
          (Nat.le_trans (evaluate_clock_help.1 _ _ _ ex) hle) e hn rw'
        refine ⟨d+(j+k),z',?_,rz⟩
        simp only [h,if_true,addI hq (by simp) (j+k),addI hw (by simp) k,ez]
      · cases e
        obtain ⟨k,w,hw,rw'⟩ := ix q _ _ hle ex hn rq
        exact ⟨d+k,w,by simp only [h,if_true,addI hq (by simp) k,hw],rw'⟩
    · cases e
      obtain ⟨d,q,hq,rq⟩ := fa h t _ _ le ea hn hr
      exact ⟨d,q,by simp only [h,if_true,hq],rq⟩
  · intro a x env s ih t r u le e hn hr
    have hc := (state_rel_refs_clocks_eqs hr).2
    simp only [evaluate_def] at e ⊢
    split at e
    · cases e
      exact ⟨0,t,by simp only [Nat.add_zero]; split <;> first | rfl | omega,hr⟩
    rename_i h
    obtain ⟨d,w,hw,rw'⟩ := ih h (dec_clock 1 t) _ _ (by simp only [dec_clock]; omega) e hn (interpDec 1 hr)
    refine ⟨d,w,?_,rw'⟩
    rw [if_neg (by omega)]
    simp only [dec_clock,show t.clock+d-1=t.clock-1+d by omega] at hw ⊢
    exact hw
  · rintro a n dest xs env s ⟨_,init⟩ t r u le e hn hr
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate (xs,env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨d,q,hq,rq⟩ := init t _ _ le ex (by simp) hr
      simp [rq.2.1,find_code,FLOOKUP,FEMPTY] at e
      grind only
    · cases e
      obtain ⟨d,q,hq,rq⟩ := init t _ _ le ex hn hr
      exact ⟨d,q,by rw [hq],rq⟩
  · intro l f s t r u _ e _ hr
    rw [evaluate_app_NIL] at e
    cases e
    exact ⟨0,t,evaluate_app_NIL,hr⟩

  · rintro l f a args s ⟨ap,ev⟩ t r u le e hn hr
    have hc := (state_rel_refs_clocks_eqs hr).2
    simp only [evaluate_def,hr.2.2.2.1] at e ⊢
    split at e <;> try (cases e; contradiction)
    · rename_i x he
      split at e <;> cases e
      · refine ⟨0,{t with clock := 0},by simp only [he,Nat.add_zero]; split <;> first | omega | (rw [← hr.2.2.2.1]),?_⟩
        simp only [state_rel] at hr ⊢
        grind only
      · exact ⟨0,_,by simp only [he,Nat.add_zero]; split <;> first | omega | (rw [← hr.2.2.2.1]),interpDec _ hr⟩
    · rename_i x env rest he
      split at e
      · cases e
        refine ⟨0,{t with clock := 0},by simp only [he,Nat.add_zero]; split <;> first | omega | (rw [← hr.2.2.2.1]),?_⟩
        simp only [state_rel] at hr ⊢
        grind only
      rename_i h
      let n := LENGTH (a::args) - LENGTH rest
      have hs : n ≤ s.clock := Nat.le_of_not_lt h
      have ih := ev _ _ _ _ ⟨he,rfl,h⟩
      have hle : (dec_clock n s).clock ≤ m := Nat.le_trans (Nat.sub_le _ n) le
      have hd (k : Nat) : dec_clock n {t with clock := t.clock + k} =
          {dec_clock n t with clock := (dec_clock n t).clock + k} := by
        simp only [dec_clock,show t.clock+k-n=t.clock-n+k by omega]
      have ht (k : Nat) : ¬ t.clock+k < n := by omega
      rcases ex : evaluate ([x],env,dec_clock n s) with ⟨vs|err,p⟩
      · obtain ⟨d,q,hq,rq⟩ := ih (dec_clock n t) _ _ hle ex (by simp) (interpDec n hr)
        obtain ⟨v,rfl⟩ := evaluate_SING ex
        unfold n at ex hd ht
        simp only [ex] at e
        obtain ⟨k,w,hw,rw'⟩ := ap _ _ _ _ _ _ _ _ _ ⟨he,rfl,h,ex,rfl,rfl,rfl⟩ q _ _
          (Nat.le_trans (evaluate_clock_help.1 _ _ _ ex) hle) e hn rq
        refine ⟨d+k,w,?_,rw'⟩
        simp only [he,ht,if_false]; rw [← hr.2.2.2.1]; unfold n at hq; simp only [hd,addI hq (by simp) k,hw]
      · unfold n at ex hd ht
        simp only [ex] at e
        cases e
        obtain ⟨d,q,hq,rq⟩ := ih (dec_clock n t) _ _ hle ex hn (interpDec n hr)
        exact ⟨d,q,by simp only [he,ht,if_false]; rw [← hr.2.2.2.1]; unfold n at hq; simp only [hd,hq],rq⟩

end Aux.M9PartB

namespace clos_interpProof
open HOL misc ffi fpSem backend_common closLang closSem clos_interp
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open backendProps (pure_cc pure_co)

/- HOL4: (∀xs (s1:('c,'ffi) closSem$state) env t1 res s2.
     (evaluate (xs,env,s1) = (res,s2)) ∧ res <> Rerr (Rabort Rtype_error) ⇒
     state_rel s1 t1 ⇒
     ?ck t2.
       (evaluate (xs,env,(t1 with clock := t1.clock + ck)) = (res,t2)) ∧
       state_rel s2 t2) ∧
  (∀args (s1:('c,'ffi) closSem$state) loc f t1 res s2.
     evaluate_app loc f args s1 = (res,s2) ∧ res <> Rerr (Rabort Rtype_error) ⇒
     state_rel s1 t1 ⇒
     ?ck t2.
       (evaluate_app loc f args (t1 with clock := t1.clock + ck) = (res,t2)) ∧
       state_rel s2 t2) -/
theorem evaluate_interp_lemma {κ φ : Type} :
    (∀ (xs : List exp) (s1 : closSem.state κ φ) (env : List closSem.v) (t1 : closSem.state κ φ)
        (res : result (List closSem.v) closSem.v) (s2 : closSem.state κ φ),
      closSem.evaluate (xs, env, s1) = (res, s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      state_rel s1 t1 →
      ∃ (ck : Nat) (t2 : closSem.state κ φ),
        closSem.evaluate (xs, env, { t1 with clock := t1.clock + ck }) = (res, t2) ∧
        state_rel s2 t2) ∧
    (∀ (args : List closSem.v) (s1 : closSem.state κ φ) (loc : Option Nat) (f : closSem.v)
        (t1 : closSem.state κ φ) (res : result (List closSem.v) closSem.v) (s2 : closSem.state κ φ),
      closSem.evaluate_app loc f args s1 = (res, s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      state_rel s1 t1 →
      ∃ (ck : Nat) (t2 : closSem.state κ φ),
        closSem.evaluate_app loc f args { t1 with clock := t1.clock + ck } = (res, t2) ∧
        state_rel s2 t2) := by
  have ha (n : Nat) : interp_assum (itself.the_value : itself κ) (itself.the_value : itself φ) n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hs := Aux.M9PartB.runs n ih
      constructor
      · rintro xs s env t r u ⟨le,e,hn⟩ hr
        obtain ⟨d,w,hq,rq⟩ := hs.1 (xs,env,s) t _ _ le e hn hr
        exact ⟨d,w,by rw [Nat.add_comm]; exact hq,rq⟩
      · rintro args s l f t r u ⟨le,e,hn⟩ hr
        obtain ⟨d,w,hq,rq⟩ := hs.2 l f args s t _ _ le e hn hr
        exact ⟨d,w,by rw [Nat.add_comm]; exact hq,rq⟩
  constructor
  · rintro xs s env t r u h hr
    obtain ⟨d,w,hq,rq⟩ := (ha s.clock).1 xs s env t r u ⟨Nat.le_refl _,h⟩ hr
    exact ⟨d,w,by rw [Nat.add_comm]; exact hq,rq⟩
  · rintro args s l f t r u h hr
    obtain ⟨d,w,hq,rq⟩ := (ha s.clock).2 args s l f t r u ⟨Nat.le_refl _,h⟩ hr
    exact ⟨d,w,by rw [Nat.add_comm]; exact hq,rq⟩

/- HOL4: ∀xs env (s1:('c,'ffi) closSem$state) t1 res s2.
     evaluate (xs,env,s1) = (res,s2) ∧ res <> Rerr (Rabort Rtype_error) ∧
     state_rel s1 t1 ⇒
     ∃ck t2.
        evaluate (xs,env,(t1 with clock := t1.clock + ck)) = (res,t2) ∧
        state_rel s2 t2 -/
theorem evaluate_interp_thm {κ φ : Type} :
    ∀ (xs : List exp) (env : List closSem.v) (s1 t1 : closSem.state κ φ)
      (res : result (List closSem.v) closSem.v) (s2 : closSem.state κ φ),
      closSem.evaluate (xs, env, s1) = (res, s2) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
      state_rel s1 t1 →
      ∃ (ck : Nat) (t2 : closSem.state κ φ),
        closSem.evaluate (xs, env, { t1 with clock := t1.clock + ck }) = (res, t2) ∧
        state_rel s2 t2 := by
  rintro xs env s t r u ⟨he,hn,hr⟩
  exact evaluate_interp_lemma.1 xs s env t r u ⟨he,hn⟩ hr

/- HOL4: (v_ok (Number i) ⇔ T) ∧
  (v_ok (Word64 w) ⇔ T) ∧
  (v_ok (Block n vs) ⇔ EVERY v_ok vs) ∧
  (v_ok (ByteVector ws) ⇔ T) ∧
  (v_ok (RefPtr b n) ⇔ T) ∧
  (v_ok (Closure loco vs1 env1 n bod1) ⇔
    ~ has_install bod1 ∧ EVERY v_ok env1 ∧ EVERY v_ok vs1) ∧
  (v_ok (Recclosure loco vs1 env1 fns1 i) ⇔
    EVERY v_ok env1 ∧ EVERY v_ok vs1 ∧ i < LENGTH fns1 ∧
    EVERY ($~ o has_install o SND) fns1)
  The recursive EVERY is written as membership in the list. -/
def v_ok : closSem.v → Prop
  | .Number _ => True
  | .Word64 _ => True
  | .Block _ vs => ∀ (w : closSem.v) (_ : w ∈ vs), v_ok w
  | .ByteVector _ => True
  | .RefPtr _ _ => True
  | .Closure _ vs1 env1 _ bod1 =>
      ¬has_install bod1 ∧ (∀ (w : closSem.v) (_ : w ∈ env1), v_ok w) ∧
        (∀ (w : closSem.v) (_ : w ∈ vs1), v_ok w)
  | .Recclosure _ vs1 env1 fns1 i =>
      (∀ (w : closSem.v) (_ : w ∈ env1), v_ok w) ∧ (∀ (w : closSem.v) (_ : w ∈ vs1), v_ok w) ∧
        i < LENGTH fns1 ∧ EVERY (Not ∘ has_install ∘ Prod.snd) fns1
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/- HOL4: res_ok (Rerr (Rabort _)) = T ∧
  res_ok (Rerr (Rraise v)) = v_ok v ∧
  res_ok (Rval v) = EVERY v_ok v -/
def res_ok : result (List closSem.v) closSem.v → Prop
  | .Rerr (.Rabort _) => True
  | .Rerr (.Rraise v) => v_ok v
  | .Rval v => EVERY v_ok v

/- HOL4: state_rel' (s:('c,'ffi) closSem$state) (t:('c,'ffi) closSem$state) <=>
    (!n. SND (SND (s.compile_oracle n)) = []) ∧
    s.code = FEMPTY ∧ t.code = FEMPTY ∧
    t.max_app = s.max_app ∧ 1 <= s.max_app ∧
    t.clock = s.clock ∧
    t.ffi = s.ffi ∧
    s.globals = t.globals ∧ EVERY (OPTION_ALL v_ok) t.globals ∧
    s.refs = t.refs ∧
    FEVERY (λ(k,v). ∀vs. v = ValueArray vs ⇒ EVERY v_ok vs) t.refs ∧
    FEVERY (λ(k,v). ∀m w. v = Thunk m w ⇒ v_ok w) t.refs ∧
    s.compile = pure_cc (insert_interp ## I) t.compile ∧
    t.compile_oracle = pure_co (insert_interp ## I) o s.compile_oracle ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel' {κ φ : Type} (s t : closSem.state κ φ) : Prop :=
  (∀ n, (s.compile_oracle n).2.2 = []) ∧
  s.code = FEMPTY ∧ t.code = FEMPTY ∧
  t.max_app = s.max_app ∧ 1 ≤ s.max_app ∧
  t.clock = s.clock ∧
  t.ffi = s.ffi ∧
  s.globals = t.globals ∧ EVERY (OPTION_ALL v_ok) t.globals ∧
  s.refs = t.refs ∧
  FEVERY (fun kv => ∀ vs, kv.2 = closSem.ref.ValueArray vs → EVERY v_ok vs) t.refs ∧
  FEVERY (fun kv => ∀ m w, kv.2 = closSem.ref.Thunk m w → v_ok w) t.refs ∧
  s.compile = pure_cc (PAIR_MAP insert_interp I) t.compile ∧
  t.compile_oracle = pure_co (PAIR_MAP insert_interp I) ∘ s.compile_oracle ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle

/- HOL4: ∀vs env env'. lookup_vars vs env = SOME env' ∧ EVERY v_ok env ⇒ EVERY v_ok env' -/
theorem lookup_vars_ok : ∀ (vs : List Nat) (env env' : List closSem.v),
    misc.lookup_vars vs env = some env' ∧ EVERY v_ok env → EVERY v_ok env' := by
  intro vs env out
  induction vs generalizing out with
  | nil => rintro ⟨e,_⟩; simp [lookup_vars] at e; subst out; trivial
  | cons a l ih =>
    rintro ⟨e,h⟩
    rw [lookup_vars] at e
    split at e <;> try contradiction
    rename_i ha
    split at e <;> try contradiction
    rename_i xs he
    cases e
    refine ⟨?_,ih _ ⟨he,h⟩⟩
    clear he ih
    induction env generalizing a with
    | nil => simp [LENGTH] at ha
    | cons b bs ib =>
      cases a with
      | zero => exact h.1
      | succ a => exact ib a h.2 (Nat.lt_of_succ_lt_succ ha)

/- HOL4: state_rel' s t ⇒ t.clock = s.clock -/
theorem state_rel'_clock {κ φ : Type} {s t : closSem.state κ φ} :
    state_rel' s t → t.clock = s.clock := by
  exact fun h => h.2.2.2.2.2.1

/- HOL4: state_rel' s t ⇒ t.refs = s.refs -/
theorem state_rel'_refs {κ φ : Type} {s t : closSem.state κ φ} :
    state_rel' s t → t.refs = s.refs := by
  exact fun h => h.2.2.2.2.2.2.2.2.2.1.symm

/- HOL4: state_rel' s t ⇒ state_rel' (dec_clock 1 s) (dec_clock 1 t) -/
theorem state_rel'_dec_clock {κ φ : Type} {s t : closSem.state κ φ} :
    state_rel' s t → state_rel' (closSem.dec_clock 1 s) (closSem.dec_clock 1 t) := by
  intro h
  simp only [state_rel',dec_clock] at *
  grind only

/- HOL4: ∀xs. has_install_list xs ⇔ EXISTS has_install xs -/
theorem has_install_list_eq : ∀ (xs : List exp), has_install_list xs ↔ EXISTS has_install xs := by
  intro l; induction l <;> simp_all [has_install_list,EXISTS]

end clos_interpProof

namespace Aux.M9PartB
open closProps HOL misc ffi fpSem backend_common closLang closSem
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel)
variable {κ κ' φ : Type}

open clos_interpProof clos_interp

def vokEq (x y : v) := x = y ∧ v_ok y

theorem everywhere {α : Type} (P : α → Prop) (l : List α) :
    EVERY P l ↔ ∀ x ∈ l, P x := by
  induction l <;> simp_all [EVERY]

theorem sameList {α : Type} (P : α → Prop) (l k : List α) :
    LIST_REL (fun x y => x = y ∧ P y) l k ↔ l = k ∧ EVERY P k := by
  induction l generalizing k <;> cases k <;> simp_all [EVERY,LIST_REL] <;> grind only

theorem vokList (l k : List v) : LIST_REL vokEq l k ↔ l = k ∧ EVERY v_ok k :=
  sameList v_ok l k

theorem vokSimple : simple_val_rel vokEq := by
  simp [simple_val_rel,vokEq,v_ok,vokList,everywhere,isClos]
  grind only

theorem vokOpt : OPTREL vokEq = fun x y => x = y ∧ OPTION_ALL v_ok y := by
  funext x y; cases x <;> cases y <;> simp [OPTREL,vokEq,OPTION_ALL]

theorem getOK {α : Type} [Nonempty α] {P : Nat × α → Prop} {m : fmap Nat α} {i : Nat} {x : α}
    (he : FEVERY P m) (h : FLOOKUP m i = some x) : P (i,x) := by
  have eq : m.look i = some x := h
  simpa [FAPPLY,eq] using he i (by simp [FDOM,eq])

theorem putOK {α : Type} [Nonempty α] {P : Nat × α → Prop} {m : fmap Nat α} {i : Nat} {x : α}
    (he : FEVERY P m) (h : P (i,x)) : FEVERY P (FUPDATE m (i,x)) := by
  intro j hj
  by_cases e : j = i
  · simpa [e,FAPPLY,FUPDATE] using h
  · simp [FAPPLY,FDOM,FUPDATE,e] at hj ⊢
    exact he j hj

theorem updateOK {s t : state κ φ} (i : Nat) (v' : ref v) (h : state_rel' s t)
    (ha : ∀ xs, v' = ValueArray xs → EVERY v_ok xs)
    (hb : ∀ m x, v' = .Thunk m x → v_ok x) :
    state_rel' {s with refs := FUPDATE s.refs (i,v')} {t with refs := FUPDATE t.refs (i,v')} := by
  obtain ⟨a,b,c,d,e,f,g,h,j,k,l,m,n,o,p⟩ := h
  exact ⟨a,b,c,d,e,f,g,h,j,by dsimp; rw [k],putOK l ha,putOK m hb,n,o,p⟩

theorem vokState : simple_state_rel vokEq (state_rel' : state κ φ → state κ φ → Prop) := by
  unfold simple_state_rel
  simp only [vokOpt,vokEq,vokList,sameList]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro s t p ⟨e,h⟩; rw [← state_rel'_refs h]; exact e
  · rintro w t s p ⟨e,h⟩; rw [← state_rel'_refs h]; exact e
  · rintro w t s p ⟨e,h⟩
    exact ⟨w,by rw [← state_rel'_refs h]; exact e,rfl,
      getOK h.2.2.2.2.2.2.2.2.2.2.1 e _ rfl⟩
  · rintro m x t s p ⟨e,h⟩
    exact ⟨x,by rw [← state_rel'_refs h]; exact e,rfl,
      getOK h.2.2.2.2.2.2.2.2.2.2.2.1 e _ _ rfl⟩
  · intros; unfold state_rel' at *; grind only
  · intros; simp only [state_rel'] at *; grind only
  · intro bs s t p hr
    exact updateOK _ _ hr (by simp) (by simp)
  · rintro s t p _ ys ⟨hr,rfl,hy⟩
    exact updateOK _ _ hr (by simp [hy]) (by simp)
  · rintro s t p m _ w ⟨hr,rfl,hy⟩
    exact updateOK _ _ hr (by simp) (by simp [hy])
  · intros; simp only [state_rel'] at *; grind only
  · intros; simp only [state_rel'] at *; grind only
  · intros; simp only [state_rel'] at *; grind only

theorem thunkOK {s t : state κ φ} {vs : List v} {x : v} {m : ast.thunk_mode}
    (h : state_rel' s t) (e : dest_thunk vs s.refs = .IsThunk m x) : v_ok x := by
  rw [← state_rel'_refs h] at e
  unfold dest_thunk at e
  repeat' split at e <;> try contradiction
  all_goals
    cases e
    apply getOK h.2.2.2.2.2.2.2.2.2.2.2.1 (by assumption) _ _ rfl

theorem storeOK {s t : state κ φ} {vs ws : List v} {rs : fmap Nat (ref v)}
    (h : state_rel' s t) (hw : EVERY v_ok ws) (e : update_thunk vs s.refs ws = some rs) :
    state_rel' {s with refs := rs} {t with refs := rs} := by
  unfold update_thunk at e
  repeat' split at e <;> try contradiction
  unfold store_thunk at e
  split at e <;> try contradiction
  cases e
  rename_i ptr w _ _ _ _ _ _
  have up := updateOK (s := s) (t := t)
  rw [← state_rel'_refs h]
  simp only [EVERY] at hw
  specialize up ptr (.Thunk .Evaluated w) h
  rw [← state_rel'_refs h] at up
  exact up (by simp) (by simp [hw.1])

theorem okEL {α : Type} [Nonempty α] {P : α → Prop} {l : List α} {n : Nat}
    (hl : EVERY P l) (hn : n < LENGTH l) : P (EL n l) := by
  induction l generalizing n with
  | nil => simp [LENGTH] at hn
  | cons a l ih =>
    cases n with
    | zero => exact hl.1
    | succ n => exact ih hl.2 (Nat.lt_of_succ_lt_succ hn)

theorem okRec {fs : List (Nat × exp)} {env : List v} (l : Option Nat)
    (he : EVERY v_ok env) (hf : EVERY (Not ∘ has_install ∘ Prod.snd) fs) :
    EVERY v_ok (GENLIST (Recclosure l [] env fs) (LENGTH fs)) := by
  have sn (x : v) (xs : List v) (hx : v_ok x) (hs : EVERY v_ok xs) :
      EVERY v_ok (SNOC x xs) := by
    induction xs <;> simp_all [SNOC,EVERY]
  suffices ∀ n, n ≤ LENGTH fs → EVERY v_ok (GENLIST (Recclosure l [] env fs) n) from this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => simp [GENLIST,EVERY]
  | succ n ih =>
    intro hn
    exact sn _ _ (by simp [v_ok,← everywhere,he,hf,show n < LENGTH fs from hn]) (ih (by omega))

theorem okDest {m : Nat} {l : Option Nat} {f : v} {args : List v} {a : app_kind}
    (hf : v_ok f) (ha : EVERY v_ok args) (e : dest_closure m l f args = some a) :
    match a with
    | .Partial_app x => v_ok x
    | .Full_app x env rest => ¬has_install x ∧ EVERY v_ok env ∧ EVERY v_ok rest := by
  have cat (xs ys : List v) :
      EVERY v_ok (xs ++ ys) ↔ EVERY v_ok xs ∧ EVERY v_ok ys := by simp [everywhere]; grind only
  have front (n : Nat) : EVERY v_ok (REVERSE (TAKE n (REVERSE args))) := by
    rw [everywhere] at ha ⊢
    intro x h
    exact ha x (List.mem_reverse.mp (List.mem_of_mem_take (List.mem_reverse.mp h)))
  have back (n : Nat) : EVERY v_ok (REVERSE (DROP n (REVERSE args))) := by
    rw [everywhere] at ha ⊢
    intro x h
    exact ha x (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_reverse.mp h)))
  cases f <;> simp only [dest_closure] at e <;> try contradiction
  all_goals
    simp only [v_ok,← everywhere] at hf
    split at e <;> try contradiction
    split at e <;> cases e
    all_goals simp only [v_ok,← everywhere,front,back,cat,ha,true_and,and_true]
  all_goals try grind only
  rename_i loc vs env fs i _ _
  exact ⟨okEL hf.2.2.2 hf.2.2.1,⟨hf.2.1,okRec loc hf.1 hf.2.2.2⟩,hf.1⟩

theorem okApp {s t : state κ φ} {xs : List v} {op : closLang.op} (hs : state_rel' s t)
    (hx : EVERY v_ok xs) :
    match do_app op xs s with
    | Rerr e => do_app op xs t = Rerr e ∧ res_ok (Rerr e)
    | Rval (x,u) => ∃ w, do_app op xs t = Rval (x,w) ∧ state_rel' u w ∧ v_ok x := by
  have h := simple_val_rel_do_app (opp := op) ⟨vokSimple,vokState⟩ ⟨hs,(vokList xs xs).mpr ⟨rfl,hx⟩⟩
  rcases e : do_app op xs s with ⟨⟨x,u⟩⟩|err <;> rw [e] at h
  · obtain ⟨y,w,⟨rfl,hy⟩,hr,he⟩ := h
    exact ⟨w,he,hr,hy⟩
  · obtain ⟨err',he,hr⟩ := h
    cases err <;> cases err' <;> simp [semanticPrimitivesProps.exc_rel,vokEq] at hr <;>
      simp [he,hr,res_ok]

theorem okCat {xs ys : List v} (hx : EVERY v_ok xs) (hy : EVERY v_ok ys) :
    EVERY v_ok (xs ++ ys) := by
  simp only [everywhere,List.mem_append] at *
  grind only

theorem okFns {fs : List (Nat × exp)} (h : ¬has_install_list (MAP Prod.snd fs)) :
    EVERY (Not ∘ has_install ∘ Prod.snd) fs := by
  induction fs <;> simp_all [EVERY,MAP,has_install_list]

theorem okDec (s t : state κ φ) (h : state_rel' s t) (n : Nat) :
    state_rel' (dec_clock n s) (dec_clock n t) := by
  simp only [state_rel',dec_clock] at *
  grind only

set_option maxHeartbeats 4000000 in
theorem oracleSim :
    (∀ (p : List exp × List v × state κ φ) t r u,
      evaluate p = (r,u) → r ≠ Rerr (Rabort Rtype_error) → state_rel' p.2.2 t →
      ¬has_install_list p.1 → EVERY v_ok p.2.1 →
      ∃ w, evaluate (p.1,p.2.1,t) = (r,w) ∧ state_rel' u w ∧ res_ok r) ∧
    (∀ l f xs (s t : state κ φ) r u,
      evaluate_app l f xs s = (r,u) → r ≠ Rerr (Rabort Rtype_error) → state_rel' s t →
      EVERY v_ok xs → v_ok f →
      ∃ w, evaluate_app l f xs t = (r,w) ∧ state_rel' u w ∧ res_ok r) := by
  apply evaluate_ind
  repeat' apply And.intro
  all_goals try dsimp only
  · intro env s t r u e hn hr _ _
    rw [evaluate_def.1] at e
    cases e
    exact ⟨_,evaluate_def.1 _ _,hr,by simp [res_ok,EVERY]⟩
  · rintro x y xs env s ⟨tail,head⟩ t r u e hn hr hi hv
    rw [has_install_list,not_or] at hi
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate ([x],env,s) with ⟨a|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨q,hq,rq,ha⟩ := head t _ _ ex (by simp) hr (by simp [has_install_list,hi.1]) hv
      obtain ⟨z,rfl⟩ := evaluate_SING ex
      rcases ey : evaluate (y::xs,env,p) with ⟨b|err,v'⟩ <;> rw [ey] at e <;> cases e
      · obtain ⟨w,hw,rw',hb⟩ := tail _ _ _ ⟨ex,rfl⟩ q _ _ ey (by simp) rq hi.2 hv
        exact ⟨w,by simp only [hq,hw],rw',ha.1,hb⟩
      · obtain ⟨w,hw,rw',hb⟩ := tail _ _ _ ⟨ex,rfl⟩ q _ _ ey hn rq hi.2 hv
        exact ⟨w,by simp only [hq,hw],rw',hb⟩
    · cases e
      obtain ⟨q,hq,rq,ha⟩ := head t _ _ ex hn hr (by simp [has_install_list,hi.1]) hv
      exact ⟨q,by rw [hq],rq,ha⟩
  · intro a n env s t r u e hn hr _ hv
    simp only [evaluate_def] at e ⊢
    split at e <;> cases e <;> try contradiction
    exact ⟨t,by simp [*],hr,okEL hv (by assumption),trivial⟩
  · rintro a x y z env s ⟨fz,fy,fx⟩ t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate ([x],env,s) with ⟨a|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨q,hq,rq,_⟩ := fx t _ _ ex (by simp) hr (by simp [has_install_list,hi.1]) hv
      split at e
      · rename_i h
        obtain ⟨w,hw,rw',hb⟩ := fy _ _ _ ⟨ex,rfl,h⟩ q _ _ e hn rq (by simp [has_install_list,hi.2.1]) hv
        exact ⟨w,by simp only [hq,h,if_true,hw],rw',hb⟩
      rename_i h
      split at e <;> try (cases e; contradiction)
      rename_i h'
      obtain ⟨w,hw,rw',hb⟩ := fz _ _ _ ⟨ex,rfl,h,h'⟩ q _ _ e hn rq (by simp [has_install_list,hi.2.2]) hv
      exact ⟨w,by simp only [hq,h,h',if_false,if_true,hw],rw',hb⟩
    · cases e
      obtain ⟨q,hq,rq,ha⟩ := fx t _ _ ex hn hr (by simp [has_install_list,hi.1]) hv
      exact ⟨q,by rw [hq],rq,ha⟩
  · rintro a xs x env s ⟨body,init⟩ t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate (xs,env,s) with ⟨a|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨q,hq,rq,ha⟩ := init t _ _ ex (by simp) hr hi.2 hv
      rw [hq]
      exact body _ _ _ ⟨ex,rfl⟩ q _ _ e hn rq (by simp [has_install_list,hi.1]) (okCat ha hv)
    · cases e
      obtain ⟨q,hq,rq,ha⟩ := init t _ _ ex hn hr hi.2 hv
      exact ⟨q,by rw [hq],rq,ha⟩
  · intro a x env s fx t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate ([x],env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e <;> cases e
    · obtain ⟨q,hq,rq,ha⟩ := fx t _ _ ex (by simp) hr (by simp [has_install_list,hi]) hv
      obtain ⟨z,rfl⟩ := evaluate_SING ex
      exact ⟨q,by rw [hq],rq,ha.1⟩
    · obtain ⟨q,hq,rq,ha⟩ := fx t _ _ ex hn hr (by simp [has_install_list,hi]) hv
      exact ⟨q,by rw [hq],rq,ha⟩
  · rintro a x y env s ⟨fy,fx⟩ t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate ([x],env,s) with ⟨vs|(_|_),p⟩ <;> simp only [ex] at e
    · cases e
      obtain ⟨q,hq,rq,ha⟩ := fx t _ _ ex hn hr (by simp [has_install_list,hi.1]) hv
      exact ⟨q,by rw [hq],rq,ha⟩
    · obtain ⟨q,hq,rq,ha⟩ := fx t _ _ ex (by simp) hr (by simp [has_install_list,hi.1]) hv
      rw [hq]
      exact fy _ _ _ _ ⟨ex,rfl,rfl⟩ q _ _ e hn rq (by simp [has_install_list,hi.2]) ⟨ha,hv⟩
    · cases e
      obtain ⟨q,hq,rq,ha⟩ := fx t _ _ ex hn hr (by simp [has_install_list,hi.1]) hv
      exact ⟨q,by rw [hq],rq,ha⟩
  · rintro a op xs env s ⟨_,th,init⟩ t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def,hi.1,if_false] at e ⊢
    rcases ex : evaluate (xs,env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨q,hq,rq,ha⟩ := init t _ _ ex (by simp) hr hi.2 hv
      rw [hq]
      have eq := state_rel'_refs rq
      split at e
      · rename_i hf
        simp only [hf,if_true,eq]
        split at e <;> try (cases e; contradiction)
        · rename_i x hx
          cases e
          exact ⟨q,rfl,rq,thunkOK rq hx,trivial⟩
        · rename_i f h
          have ih := th _ _ _ _ _ ⟨ex,rfl,hi.1,hf,h,rfl⟩
          rcases ev : evaluate ([AppUnit (Var .None 0)],[f],p) with ⟨l|err,z⟩ <;> simp only [ev] at e
          · obtain ⟨w,hw,rw',hl⟩ := ih q _ _ ev (by simp) rq
              (by simp [AppUnit,has_install_list,has_install]) ⟨thunkOK rq h,trivial⟩
            split at e <;> cases e <;> try contradiction
            rename_i rs he
            exact ⟨{w with refs := rs},by simp only [hw,state_rel'_refs rw',he],storeOK rw' hl he,hl⟩
          · cases e
            obtain ⟨w,hw,rw',hl⟩ := ih q _ _ ev hn rq
              (by simp [AppUnit,has_install_list,has_install]) ⟨thunkOK rq h,trivial⟩
            exact ⟨w,by simp only [hw],rw',hl⟩
      · rename_i hf
        have hok : EVERY v_ok (REVERSE vs) := by simpa [REVERSE,everywhere] using (show EVERY v_ok vs from ha)
        have hp := okApp (op := op) rq hok
        rcases ea : do_app op (REVERSE vs) p with ⟨⟨x,z⟩⟩|err <;> rw [ea] at hp e <;> cases e
        · obtain ⟨w,hw,rw',hx⟩ := hp
          exact ⟨w,by simp only [hf,if_false,hw],rw',hx,trivial⟩
        · exact ⟨q,by simp only [hf,if_false,hp.1],rq,hp.2⟩
    · cases e
      obtain ⟨q,hq,rq,ha⟩ := init t _ _ ex hn hr hi.2 hv
      exact ⟨q,by rw [hq],rq,ha⟩
  · intro a l vs n x env s t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def] at e ⊢
    have hm := hr.2.2.2.1
    repeat' split at e
    all_goals cases e <;> try contradiction
    all_goals
      refine ⟨t,by grind only,hr,?_,trivial⟩
      simp only [v_ok,hi,not_false_eq_true,← everywhere,EVERY,true_and,and_true]
      first | exact hv | exact lookup_vars_ok _ _ _ ⟨by assumption,hv⟩
  · intro a l names fs x env s ih t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def] at e ⊢
    split at e <;> try (cases e; contradiction)
    rename_i h
    split at e <;> try (cases e; contradiction)
    rename_i ed he
    have hed : EVERY v_ok ed := by
      cases names with
      | none =>
        cases he
        exact okRec l hv (okFns hi.1)
      | some ns =>
        cases eq : lookup_vars ns env <;> simp [eq,OPTION_MAP] at he
        subst ed
        exact okRec l (lookup_vars_ok _ _ _ ⟨eq,hv⟩) (okFns hi.1)
    obtain ⟨w,hw,rw',hb⟩ := ih _ _ ed ⟨h,rfl,rfl,he⟩ t _ _ e hn hr
      (by simp [has_install_list,hi.2]) (okCat hed hv)
    have hm := hr.2.2.2.1
    exact ⟨w,by simp only [hm,h,if_true,he,hw],rw',hb⟩
  · rintro a l x args env s ⟨ap,fx,fa⟩ t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def] at e ⊢
    split at e <;> try (cases e; contradiction)
    rename_i h
    rw [if_pos h]
    rcases ea : evaluate (args,env,s) with ⟨vs|err,p⟩ <;> simp only [ea] at e
    · obtain ⟨q,hq,rq,ha⟩ := fa h t _ _ ea (by simp) hr hi.2 hv
      rw [hq]
      have ix := fx _ _ _ ⟨h,ea,rfl⟩
      rcases ex : evaluate ([x],env,p) with ⟨ys|err,z⟩ <;> simp only [ex] at e
      · obtain ⟨w,hw,rw',hx⟩ := ix q _ _ ex (by simp) rq (by simp [has_install_list,hi.1]) hv
        obtain ⟨v,rfl⟩ := evaluate_SING ex
        simp only [hw]
        exact ap _ _ _ _ _ _ ⟨h,ea,rfl,ex,rfl⟩ w _ _ e hn rw' ha hx.1
      · cases e
        obtain ⟨w,hw,rw',hx⟩ := ix q _ _ ex hn rq (by simp [has_install_list,hi.1]) hv
        exact ⟨w,by simp only [hw],rw',hx⟩
    · cases e
      obtain ⟨q,hq,rq,ha⟩ := fa h t _ _ ea hn hr hi.2 hv
      exact ⟨q,by rw [hq],rq,ha⟩
  · intro a x env s ih t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def,state_rel'_clock hr] at e ⊢
    split at e
    · rename_i h; cases e
      exact ⟨t,by rw [if_pos h],hr,trivial⟩
    rename_i h
    rw [if_neg h]
    exact ih h _ _ _ e hn (okDec _ _ hr 1) (by simp [has_install_list,hi]) hv
  · rintro a n dest xs env s ⟨_,init⟩ t r u e hn hr hi hv
    simp [has_install_list,has_install] at hi
    simp only [evaluate_def] at e ⊢
    rcases ex : evaluate (xs,env,s) with ⟨vs|err,p⟩ <;> simp only [ex] at e
    · obtain ⟨q,hq,rq,_⟩ := init t _ _ ex (by simp) hr hi hv
      simp [rq.2.1,find_code,FLOOKUP,FEMPTY] at e
      grind only
    · cases e
      obtain ⟨q,hq,rq,ha⟩ := init t _ _ ex hn hr hi hv
      exact ⟨q,by rw [hq],rq,ha⟩
  · intro l f s t r u e _ hr _ hf
    rw [evaluate_app_NIL] at e
    cases e
    exact ⟨t,evaluate_app_NIL,hr,hf,trivial⟩
  · rintro l f a args s ⟨ap,ev⟩ t r u e hn hr ha hf
    have zero : state_rel' {s with clock := 0} {t with clock := 0} := by
      simp only [state_rel'] at hr ⊢
      grind only
    simp only [evaluate_def,hr.2.2.2.1,state_rel'_clock hr] at e ⊢
    split at e <;> try (cases e; contradiction)
    · rename_i x he
      split at e <;> cases e
      · exact ⟨_,by simp only [*,if_true,hr.2.2.2.1],zero,trivial⟩
      · exact ⟨_,by simp only [*,if_false],okDec _ _ hr _,okDest hf ha he,trivial⟩
    · rename_i x env rest he
      split at e
      · cases e
        exact ⟨_,by simp only [*,if_true,hr.2.2.2.1],zero,trivial⟩
      rename_i h
      have hd := okDest hf ha he
      have ih := ev _ _ _ _ ⟨he,rfl,h⟩
      rcases ex : evaluate ([x],env,dec_clock (LENGTH (a::args)-LENGTH rest) s) with ⟨vs|err,p⟩
      · obtain ⟨q,hq,rq,hv⟩ := ih _ _ _ ex (by simp) (okDec _ _ hr _)
          (by simp [has_install_list,hd.1]) hd.2.1
        obtain ⟨v,rfl⟩ := evaluate_SING ex
        rw [ex] at e
        simp only [h,if_false,hq]
        exact ap _ _ _ _ _ _ _ _ _ ⟨he,rfl,h,ex,rfl,rfl,rfl⟩ q _ _ e hn rq hd.2.2 hv.1
      · rw [ex] at e
        cases e
        obtain ⟨q,hq,rq,hv⟩ := ih _ _ _ ex hn (okDec _ _ hr _)
          (by simp [has_install_list,hd.1]) hd.2.1
        exact ⟨q,by simp only [h,if_false,hq],rq,hv⟩

end Aux.M9PartB

namespace clos_interpProof
open HOL misc ffi fpSem backend_common closLang closSem clos_interp
open semanticPrimitives (result error_result abort Rval Rerr Rraise Rabort Rtype_error
  Rtimeout_error Rffi_error)
open backendProps (pure_cc pure_co)

/- HOL4: (!tmp xs env (s1:('c,'ffi) closSem$state) t1 res s2 n.
     tmp = (xs,env,s1) ∧
     (evaluate (xs,env,s1) = (res,s2)) ∧ res <> Rerr (Rabort Rtype_error) ⇒
     state_rel' s1 t1 ∧ ~(has_install_list xs) ∧ EVERY v_ok env ==>
     ?t2.
        (evaluate (xs,env,t1) = (res,t2)) ∧
        state_rel' s2 t2 ∧ res_ok res) ∧
   (!loc f args (s:('c,'ffi) closSem$state) res s2 t1.
       evaluate_app loc f args s = (res,s2) ∧ res <> Rerr (Rabort Rtype_error) ⇒
       state_rel' s t1 ∧ EVERY v_ok args ∧ v_ok f
       ⇒
       ?t2.
          (evaluate_app loc f args t1 = (res,t2)) ∧
          state_rel' s2 t2 ∧ res_ok res)
   (n is unused and has a type variable of its own) -/
theorem evaluate_change_oracle {α κ φ : Type} :
    (∀ (tmp : List exp × List closSem.v × closSem.state κ φ) (xs : List exp) (env : List closSem.v)
        (s1 t1 : closSem.state κ φ) (res : result (List closSem.v) closSem.v)
        (s2 : closSem.state κ φ) (_ : α),
      tmp = (xs, env, s1) ∧
      closSem.evaluate (xs, env, s1) = (res, s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      state_rel' s1 t1 ∧ ¬ has_install_list xs ∧ EVERY v_ok env →
      ∃ t2 : closSem.state κ φ,
        closSem.evaluate (xs, env, t1) = (res, t2) ∧
        state_rel' s2 t2 ∧ res_ok res) ∧
    (∀ (loc : Option Nat) (f : closSem.v) (args : List closSem.v) (s : closSem.state κ φ)
        (res : result (List closSem.v) closSem.v) (s2 t1 : closSem.state κ φ),
      closSem.evaluate_app loc f args s = (res, s2) ∧ res ≠ Rerr (Rabort Rtype_error) →
      state_rel' s t1 ∧ EVERY v_ok args ∧ v_ok f →
      ∃ t2 : closSem.state κ φ,
        closSem.evaluate_app loc f args t1 = (res, t2) ∧
        state_rel' s2 t2 ∧ res_ok res) := by
  constructor
  · rintro _ xs env s t r u _ ⟨rfl,e,hn⟩ ⟨hr,hi,hv⟩
    exact Aux.M9PartB.oracleSim.1 (xs,env,s) t r u e hn hr hi hv
  · rintro l f xs s r u t ⟨e,hn⟩ ⟨hr,hv,hf⟩
    exact Aux.M9PartB.oracleSim.2 l f xs s t r u e hn hr hv hf

/- HOL4: (initial_state ffi max_app f co cc pe ck).globals = [] -/
theorem init_globals {κ φ : Type} {io : ffi_state φ} {max_app : Nat}
    {f : fmap Nat (Nat × exp × metadata)} {co : clos_co κ} {cc : clos_cc κ}
    {pe : Nat → Nat → Prop} {ck : Nat} :
    (closSem.initial_state io max_app f co cc pe ck).globals = [] := by
  rfl

/- HOL4: semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc (insert_interp ## I) cc) pe (attach_interpreter xs) <> Fail ==>
   (∀n. SND (SND (co n)) = []) ∧ 0 < max_app ==>
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     (pure_co (insert_interp ## I) ∘ co) cc pe (attach_interpreter xs) =
   semantics (ffi:'ffi ffi_state) max_app FEMPTY
     co (pure_cc (insert_interp ## I) cc) pe (attach_interpreter xs) -/
theorem semantics_attach_interpreter {κ φ : Type} {io : ffi_state φ} {max_app : Nat}
    {co : clos_co κ} {cc : clos_cc κ} {pe : Nat → Nat → Prop} {xs : List exp} :
    closSem.semantics io max_app FEMPTY co (pure_cc (PAIR_MAP insert_interp I) cc) pe
        (attach_interpreter xs) ≠ ffi.behaviour.Fail →
    (∀ n, (co n).2.2 = []) ∧ 0 < max_app →
      closSem.semantics io max_app FEMPTY (pure_co (PAIR_MAP insert_interp I) ∘ co) cc pe
          (attach_interpreter xs) =
        closSem.semantics io max_app FEMPTY co (pure_cc (PAIR_MAP insert_interp I) cc) pe
          (attach_interpreter xs) := by
  rintro hn ⟨hc,hm⟩
  apply closProps.IMP_semantics_eq (rel := fun _ _ _ _ _ _ _ _ => True) _ trivial
  refine ⟨?_,hn⟩
  rintro k r u ⟨he,hn',_⟩
  have ne := hn'.resolve_left id
  change 1 ≤ max_app at hm
  let b := has_install_list xs
  let x := if b then Closure none [] [] 1 clos_interpreter else Block 0 []
  have one : Num 1 = 1 := by
    have h : ∃ n : Nat, if (0 : Int) ≤ 1 then (1 : Int) = n else (1 : Int) = -(n : Int) :=
      ⟨1,by simp⟩
    have h' := Classical.epsilon_spec h
    change (if (0 : Int) ≤ 1 then (1 : Int) = (Num 1 : Int) else (1 : Int) = -(Num 1 : Int)) at h'
    simp at h'
    omega
  have init (co' : clos_co κ) (cc' : clos_cc κ) (n : Nat) :
      evaluate ([compile_init b],[],initial_state io max_app FEMPTY co' cc' pe n) =
      (Rval [closSem.Unit],{initial_state io max_app FEMPTY co' cc' pe n with globals := [some x]}) := by
    by_cases hb : b <;>
      simp [compile_init,hb,x,evaluate_def,do_app,do_int_app,REVERSE,initial_state,one,
        REPLICATE,HD,TL,EL,LENGTH,get_global,LUPDATE,hm]
  let s := {initial_state io max_app FEMPTY co (pure_cc (PAIR_MAP insert_interp I) cc) pe k
    with globals := [some x]}
  let t := {initial_state io max_app FEMPTY (pure_co (PAIR_MAP insert_interp I) ∘ co) cc pe k
    with globals := [some x]}
  unfold attach_interpreter at he ⊢
  rw [closProps.evaluate_CONS,init] at he
  dsimp only at he
  rcases e : evaluate (xs,[],s) with ⟨r',u'⟩
  unfold s at e
  rw [e] at he
  have nr : r' ≠ Rerr (Rabort Rtype_error) := by
    intro h
    subst r'
    cases he
    contradiction
  have step : ∃ d z, evaluate (xs,[],{t with clock := t.clock + d}) = (r',z) ∧ u'.ffi = z.ffi := by
    by_cases hb : b
    · have hr : state_rel s t := by
        simp [s,t,state_rel,initial_state,hc,hm,oHD,x,hb]
      obtain ⟨d,z,ez,rz⟩ := evaluate_interp_thm xs [] s t r' u' ⟨e,nr,hr⟩
      exact ⟨d,z,ez,rz.2.2.2.2.2.2.1.symm⟩
    · have hr : state_rel' s t := by
        simp [s,t,state_rel',initial_state,hc,hm,x,hb,FEVERY,FDOM,FEMPTY,EVERY,OPTION_ALL,v_ok]
      obtain ⟨z,ez,rz,_⟩ := (evaluate_change_oracle (α := Nat)).1 _ xs [] s t r' u' 0
        ⟨rfl,e,nr⟩ ⟨hr,hb,by simp [EVERY]⟩
      exact ⟨0,z,ez,rz.2.2.2.2.2.2.1.symm⟩
  obtain ⟨d,z,ez,rz⟩ := step
  refine ⟨d,r,z,?_,?_,?_⟩
  · rw [closProps.evaluate_CONS,init]
    dsimp only
    change evaluate (xs,[],{initial_state io max_app FEMPTY (pure_co (PAIR_MAP insert_interp I) ∘ co)
      cc pe (k+d) with globals := [some x]}) = (r',z) at ez
    rw [ez]
    cases r' <;> cases he <;> rfl
  · rcases r' with _|(_|_) <;> cases he <;> simp [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]
  · cases r' <;> cases he <;> exact rz

/- HOL4: opt_interp x = SOME x' ⇒
  set_globals x' = {||} ∧
  set_globals x = {||} ∧
  (1 ≤ max_app ⇒ ¬contains_App_SOME max_app [x']) ∧
  every_Fn_vs_NONE [x'] ∧
  no_mti x' ∧
  esgc_free x ∧
  esgc_free x' -/
theorem opt_interp_lemma {x x' : exp} {max_app : Nat} :
    opt_interp x = some x' →
      closProps.set_globals x' = EMPTY_BAG ∧
      closProps.set_globals x = EMPTY_BAG ∧
      (1 ≤ max_app → ¬ closProps.contains_App_SOME max_app [x']) ∧
      closProps.every_Fn_vs_NONE [x'] ∧
      closProps.no_mti x' ∧
      closProps.esgc_free x ∧
      closProps.esgc_free x' := by
  intro h
  unfold opt_interp at h
  split at h <;> try contradiction
  rename_i he
  cases h
  have hh : (∀ e, can_interpret e → closProps.set_globals e = EMPTY_BAG) ∧
      (∀ es, can_interpret_list es → closProps.elist_globals es = EMPTY_BAG) := by
    apply can_interpret.mutual_induct
    all_goals
      intros
      simp only [can_interpret,can_interpret_list,closProps.set_globals,closProps.elist_globals] at *
      try grind only [show BAG_UNION (EMPTY_BAG (α := Nat)) EMPTY_BAG = EMPTY_BAG from rfl]
    rename_i t op es _ hp
    have ho : closProps.op_gbag op = EMPTY_BAG := by
      rw [closProps.op_gbag.eq_def]
      split <;> first | rfl | simp [can_interpret_op] at hp
    rw [ho]
    grind only [show BAG_UNION (EMPTY_BAG (α := Nat)) EMPTY_BAG = EMPTY_BAG from rfl]
  have hg := hh.1 x he.1
  simp [hg,closProps.set_globals_empty_esgc_free hg,closProps.set_globals,closProps.elist_globals,closProps.op_gbag,
    closProps.contains_App_SOME,closProps.every_Fn_vs_NONE,closProps.no_mti,closProps.esgc_free,LENGTH,IS_SOME]
  exact ⟨rfl,by omega⟩

/- HOL4: closProps$elist_globals (insert_interp xs) =
  closProps$elist_globals xs -/
theorem elist_globals_insert_interp {xs : List exp} :
    closProps.elist_globals (insert_interp xs) = closProps.elist_globals xs := by
  have one (a : exp) : closProps.set_globals (opt_interp1 a) = closProps.set_globals (a) := by
    unfold opt_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b 1 hb
      exact hh.1.trans hh.2.1.symm
    · rfl
  have ls (l : List exp) : closProps.elist_globals (MAP opt_interp1 l) = closProps.elist_globals l := by
    induction l <;> simp_all only [MAP,List.map_cons,List.map_nil,closProps.elist_globals,one]
  have two (a : exp) : closProps.set_globals (insert_interp1 a) = closProps.set_globals (a) := by
    unfold insert_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b 1 hb
      exact hh.1.trans hh.2.1.symm
    · cases a <;> try rfl
      simp only [closProps.set_globals,ls]
  unfold insert_interp
  induction xs <;> simp_all only [MAP,List.map_cons,List.map_nil,closProps.elist_globals,two]

/- HOL4: ¬contains_App_SOME max_app xs ∧ 1 ≤ max_app ⇒
  ¬contains_App_SOME max_app (insert_interp xs) -/
theorem contains_App_SOME_insert_interp {max_app : Nat} {xs : List exp} :
    ¬ closProps.contains_App_SOME max_app xs ∧ 1 ≤ max_app →
      ¬ closProps.contains_App_SOME max_app (insert_interp xs) := by
  rintro ⟨hx,hm⟩
  have one (a : exp) : ¬ closProps.contains_App_SOME max_app [a] → ¬ closProps.contains_App_SOME max_app [opt_interp1 a] := by
    unfold opt_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b max_app hb
      exact fun _ => hh.2.2.1 hm
    · exact id
  have ls (l : List exp) : ¬ closProps.contains_App_SOME max_app l → ¬ closProps.contains_App_SOME max_app (MAP opt_interp1 l) := by
    rw [closProps.contains_App_SOME_EXISTS,closProps.contains_App_SOME_EXISTS]
    induction l <;> simp [EXISTS,MAP] at * <;> grind only
  have two (a : exp) : ¬ closProps.contains_App_SOME max_app [a] → ¬ closProps.contains_App_SOME max_app [insert_interp1 a] := by
    unfold insert_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b max_app hb
      exact fun _ => hh.2.2.1 hm
    · cases a <;> try exact id
      simp only [closProps.contains_App_SOME]; grind only
  rw [closProps.contains_App_SOME_EXISTS] at hx ⊢
  unfold insert_interp
  induction xs <;> simp [MAP,EXISTS] at * <;> grind only

/- HOL4: every_Fn_vs_NONE xs ⇒ every_Fn_vs_NONE (insert_interp xs) -/
theorem every_Fn_vs_NONE_insert_interp {xs : List exp} :
    closProps.every_Fn_vs_NONE xs → closProps.every_Fn_vs_NONE (insert_interp xs) := by
  have one (a : exp) : closProps.every_Fn_vs_NONE [a] → closProps.every_Fn_vs_NONE [opt_interp1 a] := by
    unfold opt_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b 1 hb
      exact fun _ => hh.2.2.2.1
    · exact id
  have ls (l : List exp) : closProps.every_Fn_vs_NONE l → closProps.every_Fn_vs_NONE (MAP opt_interp1 l) := by
    rw [closProps.every_Fn_vs_NONE_EVERY,closProps.every_Fn_vs_NONE_EVERY]
    induction l <;> simp [EVERY,MAP] at * <;> grind only
  have two (a : exp) : closProps.every_Fn_vs_NONE [a] → closProps.every_Fn_vs_NONE [insert_interp1 a] := by
    unfold insert_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b 1 hb
      exact fun _ => hh.2.2.2.1
    · cases a <;> try exact id
      simp only [closProps.every_Fn_vs_NONE]; grind only
  rw [closProps.every_Fn_vs_NONE_EVERY,closProps.every_Fn_vs_NONE_EVERY]
  unfold insert_interp
  induction xs <;> simp [MAP,EVERY] at * <;> grind only

/- HOL4: MEM e (insert_interp xs) ⇒ EVERY no_mti xs ⇒ no_mti e -/
theorem insert_interp_no_mti {e : exp} {xs : List exp} :
    MEM e (insert_interp xs) → EVERY closProps.no_mti xs → closProps.no_mti e := by
  have one (a : exp) : closProps.no_mti (a) → closProps.no_mti (opt_interp1 a) := by
    unfold opt_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b 1 hb
      exact fun _ => hh.2.2.2.2.1
    · exact id
  have two (a : exp) : closProps.no_mti (a) → closProps.no_mti (insert_interp1 a) := by
    unfold insert_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b 1 hb
      exact fun _ => hh.2.2.2.2.1
    · cases a <;> try exact id
      simp only [closProps.no_mti,MAP,List.mem_map]; grind only
  simp only [insert_interp,MEM,MAP,List.mem_map]
  rintro ⟨a,ha,rfl⟩ h
  apply two
  induction xs <;> simp [EVERY] at * <;> grind only

/- HOL4: EVERY esgc_free (insert_interp xs) = EVERY esgc_free xs -/
theorem insert_interp_esgc_free {xs : List exp} :
    EVERY closProps.esgc_free (insert_interp xs) ↔ EVERY closProps.esgc_free xs := by
  have one (a : exp) : closProps.esgc_free (opt_interp1 a) ↔ closProps.esgc_free (a) := by
    unfold opt_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b 1 hb
      exact iff_of_true hh.2.2.2.2.2.2 hh.2.2.2.2.2.1
    · rfl
  have two (a : exp) : closProps.esgc_free (insert_interp1 a) ↔ closProps.esgc_free (a) := by
    unfold insert_interp1
    split
    · rename_i b hb
      have hh := @opt_interp_lemma a b 1 hb
      exact iff_of_true hh.2.2.2.2.2.2 hh.2.2.2.2.2.1
    · cases a <;> try rfl
      simp [closProps.esgc_free,MAP,one]
  unfold insert_interp
  induction xs <;> simp_all [MAP,EVERY,two]

end clos_interpProof
