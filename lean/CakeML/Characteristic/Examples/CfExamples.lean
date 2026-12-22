-- Translation of CakeML `characteristic/examples/cf_examplesScript.sml` (milestone 7).
import CakeML.Basis.BasisProg
import CakeML.Characteristic.CfMain
import CakeML.Aux.M7PartC.Bytes

noncomputable section
open Classical
namespace Aux.M7PartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog set_sep cfHeapsBase cfApp evaluate

theorem hIfVar {φ : Type} {p : ffi_proj φ} {env : sem_env v} {n : mlstring} {b : Prop}
    {a c : ast.exp} {H : hprop} {Q : res → hprop} (hv : getName env.v n = some (Boolv b))
    (ht : b → cf.htriple_valid p a env H Q) (hf : ¬b → cf.htriple_valid p c env H Q) :
    cf.htriple_valid p (ast.If (ast.Var (Short n)) a c) env H Q := by
  have hy : cfNormalise.exp2v env (ast.Var (Short n)) = some (Boolv b) := (lookup _ _).trans hv
  by_cases h : b
  · refine Aux.M5PartD.validOfEval ?_ (ht h)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,cfNormalise.exp2v_evaluate _ _ _ _ hy]
    dsimp only [HD]
    rw [show do_if (Boolv b) a c = some a by simp [do_if,h]]
  · refine Aux.M5PartD.validOfEval ?_ (hf h)
    intro s
    rw [evaluate,(fix_clock_evaluate _ _ _ []).1,cfNormalise.exp2v_evaluate _ _ _ _ hy]
    dsimp only [HD]
    rw [show do_if (Boolv b) a c = some c by simp [do_if,h,Boolv]]

theorem recValue {φ : Type} (p : ffi_proj φ) (e : sem_env v) (f x : mlstring)
    (b : ast.exp) (arg result : v) (P : v → Prop) (post : P result)
    (run : ∀ (s : state φ) vs,
      evaluate s {e with v := nsBind x arg vs} [b] = (s, Rval [result])) :
    app p (Recclosure e [(f,x,b)] f) [arg] emp (POSTv fun u => set_sep.cond (P u)) := by
  rw [app]
  intro i k st sp hi
  let vs := build_rec_env [(f,x,b)] e e.v
  refine ⟨{e with v := nsBind x arg vs}, b, Val result, i, EMPTY, cfStore.st2heap p st,
    SPLIT3_of_SPLIT_emp3 _ _ _ sp, ?_, ⟨hi, post⟩, ?_⟩
  · simp [do_opapp, MAP, ALL_DISTINCT, find_recfun, vs]
  · exact ⟨0, {st with clock := 0}, run _ _, rfl, rfl, rfl⟩

theorem recException {φ : Type} (p : ffi_proj φ) (e : sem_env v) (f x : mlstring)
    (b : ast.exp) (arg result : v) (P : v → Prop) (post : P result)
    (run : ∀ (s : state φ) vs,
      evaluate s {e with v := nsBind x arg vs} [b] = (s, Rerr (Rraise result))) :
    app p (Recclosure e [(f,x,b)] f) [arg] emp (POSTe fun u => set_sep.cond (P u)) := by
  rw [app]
  intro i k st sp hi
  let vs := build_rec_env [(f,x,b)] e e.v
  refine ⟨{e with v := nsBind x arg vs}, b, Exn result, i, EMPTY, cfStore.st2heap p st,
    SPLIT3_of_SPLIT_emp3 _ _ _ sp, ?_, ⟨hi, post⟩, ?_⟩
  · simp [do_opapp, MAP, ALL_DISTINCT, find_recfun, vs]
  · exact ⟨0, {st with clock := 0}, run _ _, rfl, rfl, rfl⟩

open ml_translator hiding Eq And

theorem handleGuard {env : sem_env v} {e a : exp} {n : mlstring} {ps : List (pat × exp)}
    {p : Prop} {vout : v} {P : v → Prop} (h : Eval env e (BOOL p)) (hx : P vout)
    (run : ∀ s : state Unit, (match evaluate s (write n (Boolv p) env) [a] with
      | (t,Rval vs) => (t,Rval vs)
      | (t,Rerr (Rraise w)) => if can_pmatch_all env.c t.refs (MAP Prod.fst ps) w then evaluate_match t env w ps w else (t,Rerr (Rabort Rtype_error))
      | (t,Rerr (Rabort z)) => (t,Rerr (Rabort z))) = (s,Rval [vout])) :
    Eval env (Handle (Let (some n) e a) ps) P := by
  intro rs po
  obtain ⟨_,more,o,⟨ck,k,j,hk⟩,rfl⟩ := h rs po
  refine ⟨_,more,o,⟨ck,k,j,?_⟩,hx⟩
  rw [evaluate_def.2.2.2.2.1,evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hk]
  let st := {build_state (rs ++ more) o with clock := j}
  have hx := run st
  dsimp only [HD,nsOptBind,BOOL_v]
  unfold write at hx
  generalize evaluate st {env with v := nsBind n (Boolv p) env.v} [a] = z at hx ⊢
  rcases z with ⟨s,vs|err⟩
  · exact hx
  · cases err <;> exact hx

theorem pairLeft {φ : Type} {p : ffi_proj φ} {env : sem_env v} {a b : exp}
    {x y : mlstring} {u : v} {H : hprop} {Q : res → hprop}
    (body : cf.htriple_valid p a (write x u
      (write (mlit "is_even") (Recclosure env [(mlit "is_even",x,a),(mlit "is_odd",y,b)] (mlit "is_even"))
        (write (mlit "is_odd") (Recclosure env [(mlit "is_even",x,a),(mlit "is_odd",y,b)] (mlit "is_odd")) env))) H Q) :
    app p (Recclosure env [(mlit "is_even",x,a),(mlit "is_odd",y,b)] (mlit "is_even")) [u] H Q := by
  rw [app]
  have ne : mlit "is_even" ≠ mlit "is_odd" := by intro h; have hh : 7 = (6 : Nat) := congrArg (fun s => (explode s).length) h; contradiction
  exact (cf.app_basic_iff_htriple_valid _ _ _ _ _ _ _ (by
    simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, build_rec_env, FOLDR, write,ne])).mpr body

theorem pairRight {φ : Type} {p : ffi_proj φ} {env : sem_env v} {a b : exp}
    {x y : mlstring} {u : v} {H : hprop} {Q : res → hprop}
    (body : cf.htriple_valid p b (write y u
      (write (mlit "is_even") (Recclosure env [(mlit "is_even",x,a),(mlit "is_odd",y,b)] (mlit "is_even"))
        (write (mlit "is_odd") (Recclosure env [(mlit "is_even",x,a),(mlit "is_odd",y,b)] (mlit "is_odd")) env))) H Q) :
    app p (Recclosure env [(mlit "is_even",x,a),(mlit "is_odd",y,b)] (mlit "is_odd")) [u] H Q := by
  rw [app]
  have ne : mlit "is_even" ≠ mlit "is_odd" := by intro h; have hh : 7 = (6 : Nat) := congrArg (fun s => (explode s).length) h; contradiction
  exact (cf.app_basic_iff_htriple_valid _ _ _ _ _ _ _ (by
    simp [do_opapp, ALL_DISTINCT, MAP, find_recfun, build_rec_env, FOLDR, write,ne])).mpr body

theorem pureRight {φ : Type} {p : ffi_proj φ} {env : sem_env v} {e : exp} {P : v → Prop}
    {H : hprop} (h : Eval env e P) :
    cf.htriple_valid p e env H (POSTv fun v => STAR H (set_sep.cond (P v))) := by
  intro s j k hs hj
  obtain ⟨r,l,g,m,h3,hp,he⟩ := hPure h (H := H) s j k hs hj
  cases r <;> try exact False.elim hp.2
  obtain ⟨a,b,sp,ha,hb⟩ := hp
  rename_i x
  exact ⟨res.Val x,l,g,m,h3,⟨b,a,⟨by rw [← sp.1]; funext z; simp [UNION,or_comm],
    by have hd := sp.2; unfold DISJOINT at *; rw [← hd]; funext z; simp [INTER,and_comm]⟩,hb,ha⟩,he⟩

end Aux.M7PartC

namespace cf_examples
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open basisProg
open TextIOProg (raw_stdin_po)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α φ : Type}

/- HOL4: ∀st i v. Foo_exn st i v ⇔ v = Conv (SOME (ExnStamp st)) [Litv (IntLit i)] -/
def Foo_exn (st : Nat) (i : Int) (v : v) : Prop :=
  v = (Conv (some (ExnStamp st)) [Litv (ast.IntLit i)])

mutual
/- HOL4: ∀n. even n ⇔ if n = 0 then T else odd (n − 1) -/
def even (n : Nat) : Prop := if _h : n = 0 then True else odd (n - 1)
termination_by n
/- HOL4: ∀n. odd n ⇔ if n = 0 then F else even (n − 1) -/
def odd (n : Nat) : Prop := if _h : n = 0 then False else even (n - 1)
termination_by n
end

/- HOL4: example_let0_v =
  Recclosure (merge_env basisProg_env_9 init_env)
    [(«example_let0»,«n»,Let (SOME «a») (Lit (IntLit 3)) (Var (Short «a»)))] «example_let0» -/
def example_let0_v : v :=
  Recclosure (merge_env basisProg_env_9 init_env) [((mlit "example_let0"), (mlit "n"), ast.Let (some (mlit "a")) (ast.Lit (ast.IntLit 3)) (ast.Var (Short (mlit "a"))))] (mlit "example_let0")
/- HOL4: cf_examples_env = write «example_let0» example_let0_v basisProg_env_9 -/
def cf_examples_env : sem_env v :=
  write (mlit "example_let0") example_let0_v basisProg_env_9
/- HOL4: example_let1_v =
  Recclosure (merge_env cf_examples_env init_env)
    [(«example_let1»,«»,Mat (Var (Short «»)) [(Pany,Let (SOME «a») (Con NONE []) (Var (Short «a»)))])] «example_let1» -/
def example_let1_v : v :=
  Recclosure (merge_env cf_examples_env init_env) [((mlit "example_let1"), (mlit ""), ast.Mat (ast.Var (Short (mlit ""))) [(ast.Pany, ast.Let (some (mlit "a")) (ast.Con none []) (ast.Var (Short (mlit "a"))))])] (mlit "example_let1")
/- HOL4: cf_examples_env_0 = write «example_let1» example_let1_v cf_examples_env -/
def cf_examples_env_0 : sem_env v :=
  write (mlit "example_let1") example_let1_v cf_examples_env
/- HOL4: example_let2_v =
  Recclosure (merge_env cf_examples_env_0 init_env)
    [(«example_let2»,«u»,Let (SOME «a») (Var (Short «u»)) (Var (Short «a»)))] «example_let2» -/
def example_let2_v : v :=
  Recclosure (merge_env cf_examples_env_0 init_env) [((mlit "example_let2"), (mlit "u"), ast.Let (some (mlit "a")) (ast.Var (Short (mlit "u"))) (ast.Var (Short (mlit "a"))))] (mlit "example_let2")
/- HOL4: cf_examples_env_1 = write «example_let2» example_let2_v cf_examples_env_0 -/
def cf_examples_env_1 : sem_env v :=
  write (mlit "example_let2") example_let2_v cf_examples_env_0
/- HOL4: example_let_v =
  Recclosure (merge_env cf_examples_env_1 init_env)
    [(«example_let»,«n»,
      Let (SOME «a») (App Opapp [App Opapp [Var (Short «+»); Var (Short «n»)]; Lit (IntLit 1)])
        (Let (SOME «b») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
           (App Opapp [App Opapp [Var (Short «+»); Var (Short «a»)]; Var (Short «b»)])))] «example_let» -/
def example_let_v : v :=
  Recclosure (merge_env cf_examples_env_1 init_env) [((mlit "example_let"), (mlit "n"), ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "b"))])))] (mlit "example_let")
/- HOL4: cf_examples_env_2 = write «example_let» example_let_v cf_examples_env_1 -/
def cf_examples_env_2 : sem_env v :=
  write (mlit "example_let") example_let_v cf_examples_env_1
/- HOL4: alloc_ref2_v =
  Recclosure (merge_env cf_examples_env_2 init_env)
    [(«alloc_ref2»,«a»,
      Fun «b»
        (Let (SOME « v1») (App Opref [Var (Short «b»)])
           (Let (SOME « v0») (App Opref [Var (Short «a»)]) (Con NONE [Var (Short « v0»); Var (Short « v1»)]))))]
    «alloc_ref2» -/
def alloc_ref2_v : v :=
  Recclosure (merge_env cf_examples_env_2 init_env) [((mlit "alloc_ref2"), (mlit "a"), ast.Fun (mlit "b") (ast.Let (some (mlit " v1")) (ast.App ast.Opref [ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opref [ast.Var (Short (mlit "a"))]) (ast.Con none [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit " v1"))]))))] (mlit "alloc_ref2")
/- HOL4: cf_examples_env_3 = write «alloc_ref2» alloc_ref2_v cf_examples_env_2 -/
def cf_examples_env_3 : sem_env v :=
  write (mlit "alloc_ref2") alloc_ref2_v cf_examples_env_2
/- HOL4: swap_v =
  Recclosure (merge_env cf_examples_env_3 init_env)
    [(«swap»,«r1»,
      Fun «r2»
        (Let (SOME «x1») (App Opapp [Var (Short «!»); Var (Short «r1»)])
           (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «r2»)])
              (Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «r1»)]; Var (Short « v0»)])
                 (App Opapp [App Opapp [Var (Short «:=»); Var (Short «r2»)]; Var (Short «x1»)])))))] «swap» -/
def swap_v : v :=
  Recclosure (merge_env cf_examples_env_3 init_env) [((mlit "swap"), (mlit "r1"), ast.Fun (mlit "r2") (ast.Let (some (mlit "x1")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "r1"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "r2"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "r1"))], ast.Var (Short (mlit " v0"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "r2"))], ast.Var (Short (mlit "x1"))])))))] (mlit "swap")
/- HOL4: cf_examples_env_4 = write «swap» swap_v cf_examples_env_3 -/
def cf_examples_env_4 : sem_env v :=
  write (mlit "swap") swap_v cf_examples_env_3
/- HOL4: example_if_v =
  Recclosure (merge_env cf_examples_env_4 init_env)
    [(«example_if»,«n»,
      Let (SOME « v0») (App Opapp [App Opapp [Var (Short «>»); Var (Short «n»)]; Lit (IntLit 0)])
        (If (Var (Short « v0»)) (Lit (IntLit 1)) (Lit (IntLit 2))))] «example_if» -/
def example_if_v : v :=
  Recclosure (merge_env cf_examples_env_4 init_env) [((mlit "example_if"), (mlit "n"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ">")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Lit (ast.IntLit 1)) (ast.Lit (ast.IntLit 2))))] (mlit "example_if")
/- HOL4: cf_examples_env_5 = write «example_if» example_if_v cf_examples_env_4 -/
def cf_examples_env_5 : sem_env v :=
  write (mlit "example_if") example_if_v cf_examples_env_4
/- HOL4: is_nil_v =
  Recclosure (merge_env cf_examples_env_5 init_env)
    [(«is_nil»,«l»,
      Mat (Var (Short «l»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «True»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «x»; Pvar «xs»],Con (SOME (Short «False»)) [])])] «is_nil» -/
def is_nil_v : v :=
  Recclosure (merge_env cf_examples_env_5 init_env) [((mlit "is_nil"), (mlit "l"), ast.Mat (ast.Var (Short (mlit "l"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con (some (Short (mlit "True"))) []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "x"), ast.Pvar (mlit "xs")], ast.Con (some (Short (mlit "False"))) [])])] (mlit "is_nil")
/- HOL4: cf_examples_env_6 = write «is_nil» is_nil_v cf_examples_env_5 -/
def cf_examples_env_6 : sem_env v :=
  write (mlit "is_nil") is_nil_v cf_examples_env_5
/- HOL4: is_none_v =
  Recclosure (merge_env cf_examples_env_6 init_env)
    [(«is_none»,«opt»,
      Mat (Var (Short «opt»))
        [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «True»)) []);
         (Pcon (SOME (Short «Some»)) [Pany],Con (SOME (Short «False»)) [])])] «is_none» -/
def is_none_v : v :=
  Recclosure (merge_env cf_examples_env_6 init_env) [((mlit "is_none"), (mlit "opt"), ast.Mat (ast.Var (Short (mlit "opt"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "True"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pany], ast.Con (some (Short (mlit "False"))) [])])] (mlit "is_none")
/- HOL4: cf_examples_env_7 = write «is_none» is_none_v cf_examples_env_6 -/
def cf_examples_env_7 : sem_env v :=
  write (mlit "is_none") is_none_v cf_examples_env_6
/- HOL4: example_eq_v =
  Recclosure (merge_env cf_examples_env_7 init_env)
    [(«example_eq»,«x»,App Opapp [App Opapp [Var (Short «=»); Var (Short «x»)]; Lit (IntLit 3)])] «example_eq» -/
def example_eq_v : v :=
  Recclosure (merge_env cf_examples_env_7 init_env) [((mlit "example_eq"), (mlit "x"), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "x"))], ast.Lit (ast.IntLit 3)])] (mlit "example_eq")
/- HOL4: cf_examples_env_8 = write «example_eq» example_eq_v cf_examples_env_7 -/
def cf_examples_env_8 : sem_env v :=
  write (mlit "example_eq") example_eq_v cf_examples_env_7
/- HOL4: example_and_v =
  Recclosure (merge_env cf_examples_env_8 init_env)
    [(«example_and»,«u»,
      Let (SOME « v0») (Con (SOME (Short «True»)) []) (Log Andalso (Var (Short « v0»)) (Con (SOME (Short «False»)) [])))]
    «example_and» -/
def example_and_v : v :=
  Recclosure (merge_env cf_examples_env_8 init_env) [((mlit "example_and"), (mlit "u"), ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "True"))) []) (ast.Log ast.Andalso (ast.Var (Short (mlit " v0"))) (ast.Con (some (Short (mlit "False"))) [])))] (mlit "example_and")
/- HOL4: cf_examples_env_9 = write «example_and» example_and_v cf_examples_env_8 -/
def cf_examples_env_9 : sem_env v :=
  write (mlit "example_and") example_and_v cf_examples_env_8
/- HOL4: cf_examples_env_10 = write_cons «Foo» (LENGTH [],ExnStamp 11) cf_examples_env_9 -/
def cf_examples_env_10 : sem_env v :=
  write_cons (mlit "Foo") ((LENGTH ([] : List ast_t)), ExnStamp 11) cf_examples_env_9
/- HOL4: example_raise_v =
  Recclosure (merge_env cf_examples_env_10 init_env)
    [(«example_raise»,«u»,Let (SOME « v0») (Con (SOME (Short «Foo»)) []) (Raise (Var (Short « v0»))))] «example_raise» -/
def example_raise_v : v :=
  Recclosure (merge_env cf_examples_env_10 init_env) [((mlit "example_raise"), (mlit "u"), ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "Foo"))) []) (ast.Raise (ast.Var (Short (mlit " v0")))))] (mlit "example_raise")
/- HOL4: cf_examples_env_11 = write «example_raise» example_raise_v cf_examples_env_10 -/
def cf_examples_env_11 : sem_env v :=
  write (mlit "example_raise") example_raise_v cf_examples_env_10
/- HOL4: cf_examples_env_12 = write_cons «Foo» (LENGTH [Atapp [] (Short «int»)],ExnStamp 12) cf_examples_env_11 -/
def cf_examples_env_12 : sem_env v :=
  write_cons (mlit "Foo") (LENGTH [ast.Atapp [] (Short (mlit "int"))], ExnStamp 12) cf_examples_env_11
/- HOL4: example_handle_v =
  Recclosure (merge_env cf_examples_env_12 init_env)
    [(«example_handle»,«x»,
      Handle (Let (SOME « v0») (Con (SOME (Short «Foo»)) [Lit (IntLit 3)]) (Raise (Var (Short « v0»))))
        [(Pcon (SOME (Short «Foo»)) [Pvar «i»],Var (Short «i»))])] «example_handle» -/
def example_handle_v : v :=
  Recclosure (merge_env cf_examples_env_12 init_env) [((mlit "example_handle"), (mlit "x"), ast.Handle (ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "Foo"))) [ast.Lit (ast.IntLit 3)]) (ast.Raise (ast.Var (Short (mlit " v0"))))) [(ast.Pcon (some (Short (mlit "Foo"))) [ast.Pvar (mlit "i")], ast.Var (Short (mlit "i")))])] (mlit "example_handle")
/- HOL4: cf_examples_env_13 = write «example_handle» example_handle_v cf_examples_env_12 -/
def cf_examples_env_13 : sem_env v :=
  write (mlit "example_handle") example_handle_v cf_examples_env_12
/- HOL4: cf_examples_env_14 = write_cons «Foo» (LENGTH [Atapp [] (Short «int»)],ExnStamp 13) cf_examples_env_13 -/
def cf_examples_env_14 : sem_env v :=
  write_cons (mlit "Foo") (LENGTH [ast.Atapp [] (Short (mlit "int"))], ExnStamp 13) cf_examples_env_13
/- HOL4: example_handle2_v =
  Recclosure (merge_env cf_examples_env_14 init_env)
    [(«example_handle2»,«x»,
      Handle
        (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «>»); Var (Short «x»)]; Lit (IntLit 0)])
           (If (Var (Short « v0»)) (Lit (IntLit 1))
              (Let (SOME « v1») (Con (SOME (Short «Foo»)) [Lit (IntLit (-1))]) (Raise (Var (Short « v1»))))))
        [(Pcon (SOME (Short «Foo»)) [Pvar «i»],Var (Short «i»))])] «example_handle2» -/
def example_handle2_v : v :=
  Recclosure (merge_env cf_examples_env_14 init_env) [((mlit "example_handle2"), (mlit "x"), ast.Handle (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ">")), ast.Var (Short (mlit "x"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Lit (ast.IntLit 1)) (ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "Foo"))) [ast.Lit (ast.IntLit (-1))]) (ast.Raise (ast.Var (Short (mlit " v1"))))))) [(ast.Pcon (some (Short (mlit "Foo"))) [ast.Pvar (mlit "i")], ast.Var (Short (mlit "i")))])] (mlit "example_handle2")
/- HOL4: cf_examples_env_15 = write «example_handle2» example_handle2_v cf_examples_env_14 -/
def cf_examples_env_15 : sem_env v :=
  write (mlit "example_handle2") example_handle2_v cf_examples_env_14
/- HOL4: f_v =
  Recclosure (merge_env cf_examples_env_15 init_env)
    [(«f»,«i»,
      Let (SOME « v0») (App Opapp [Var (Short «~»); Var (Short «i»)])
        (Let (SOME « v1») (App Opapp [Var (Short «~»); Var (Short « v0»)])
           (App Opapp [Var (Short «~»); Var (Short « v1»)])))] «f» -/
def f_v : v :=
  Recclosure (merge_env cf_examples_env_15 init_env) [((mlit "f"), (mlit "i"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "~")), ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "~")), ast.Var (Short (mlit " v0"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "~")), ast.Var (Short (mlit " v1"))])))] (mlit "f")
/- HOL4: cf_examples_env_16 = write «f» f_v cf_examples_env_15 -/
def cf_examples_env_16 : sem_env v :=
  write (mlit "f") f_v cf_examples_env_15
/- HOL4: length_v =
  Recclosure (merge_env cf_examples_env_16 init_env)
    [(«length»,«l»,
      Mat (Var (Short «l»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «x»; Pvar «xs»],
          Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «xs»)])
            (App Opapp [App Opapp [Var (Short «+»); Var (Short « v0»)]; Lit (IntLit 1)]))])] «length» -/
def length_v : v :=
  Recclosure (merge_env cf_examples_env_16 init_env) [((mlit "length"), (mlit "l"), ast.Mat (ast.Var (Short (mlit "l"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Lit (ast.IntLit 0)), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "x"), ast.Pvar (mlit "xs")], ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "xs"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.IntLit 1)]))])] (mlit "length")
/- HOL4: cf_examples_env_17 = write «length» length_v cf_examples_env_16 -/
def cf_examples_env_17 : sem_env v :=
  write (mlit "length") length_v cf_examples_env_16
/- HOL4: fromList_v =
  Recclosure (merge_env cf_examples_env_17 init_env)
    [(«fromList»,«ls»,
      Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
        (Let (SOME « v0») (App Opapp [Var (Short «length»); Var (Short «ls»)])
           (Let (SOME «a»)
              (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Var (Short « v0»)]; Var (Short « v1»)])
              (Letrec
                 [(«f»,«ls»,
                   Fun «i»
                     (Mat (Var (Short «ls»))
                        [(Pcon (SOME (Short «[]»)) [],Var (Short «a»));
                         (Pcon (SOME (Short «::»)) [Pvar «h»; Pvar «t»],
                          Let NONE
                            (App Opapp
                               [App Opapp
                                  [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «a»)];
                                   Var (Short «i»)]; Var (Short «h»)])
                            (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Lit (IntLit 1)])
                               (App Opapp [App Opapp [Var (Short «f»); Var (Short «t»)]; Var (Short « v2»)])))]))]
                 (App Opapp [App Opapp [Var (Short «f»); Var (Short «ls»)]; Lit (IntLit 0)])))))] «fromList» -/
def fromList_v : v :=
  Recclosure (merge_env cf_examples_env_17 init_env) [((mlit "fromList"), (mlit "ls"), ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "length")), ast.Var (Short (mlit "ls"))]) (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Letrec [((mlit "f"), (mlit "ls"), ast.Fun (mlit "i") (ast.Mat (ast.Var (Short (mlit "ls"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "a"))), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "h"), ast.Pvar (mlit "t")], ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "a"))], ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "h"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "t"))], ast.Var (Short (mlit " v2"))])))]))] (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "ls"))], ast.Lit (ast.IntLit 0)])))))] (mlit "fromList")
/- HOL4: cf_examples_env_18 = write «fromList» fromList_v cf_examples_env_17 -/
def cf_examples_env_18 : sem_env v :=
  write (mlit "fromList") fromList_v cf_examples_env_17
/- HOL4: strcat_foo_v =
  Recclosure (merge_env cf_examples_env_18 init_env)
    [(«strcat_foo»,«r»,
      Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «r»)])
        (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «^»); Var (Short « v0»)]; Lit (StrLit «foo»)])
           (App Opapp [App Opapp [Var (Short «:=»); Var (Short «r»)]; Var (Short « v1»)])))] «strcat_foo» -/
def strcat_foo_v : v :=
  Recclosure (merge_env cf_examples_env_18 init_env) [((mlit "strcat_foo"), (mlit "r"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "r"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit " v0"))], ast.Lit (ast.StrLit (mlit "foo"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "r"))], ast.Var (Short (mlit " v1"))])))] (mlit "strcat_foo")
/- HOL4: cf_examples_env_19 = write «strcat_foo» strcat_foo_v cf_examples_env_18 -/
def cf_examples_env_19 : sem_env v :=
  write (mlit "strcat_foo") strcat_foo_v cf_examples_env_18
/- HOL4: example_ffidiv_v =
  Recclosure (merge_env cf_examples_env_19 init_env)
    [(«example_ffidiv»,«b»,
      If (Var (Short «b»))
        (Let (SOME « v0») (Con NONE []) (App Opapp [Var (Long «Runtime» (Short «abort»)); Var (Short « v0»)]))
        (Con NONE []))] «example_ffidiv» -/
def example_ffidiv_v : v :=
  Recclosure (merge_env cf_examples_env_19 init_env) [((mlit "example_ffidiv"), (mlit "b"), ast.If (ast.Var (Short (mlit "b"))) (ast.Let (some (mlit " v0")) (ast.Con none []) (ast.App ast.Opapp [ast.Var (Long (mlit "Runtime") (Short (mlit "abort"))), ast.Var (Short (mlit " v0"))])) (ast.Con none []))] (mlit "example_ffidiv")
/- HOL4: cf_examples_env_20 = write «example_ffidiv» example_ffidiv_v cf_examples_env_19 -/
def cf_examples_env_20 : sem_env v :=
  write (mlit "example_ffidiv") example_ffidiv_v cf_examples_env_19
/- HOL4: is_even_v =
  Recclosure (merge_env cf_examples_env_20 init_env)
    [(«is_even»,«n»,
      Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
        (If (Var (Short « v0»)) (Con (SOME (Short «True»)) [])
           (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
              (App Opapp [Var (Short «is_odd»); Var (Short « v1»)]))));
     («is_odd»,«n»,
      Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
        (If (Var (Short « v2»)) (Con (SOME (Short «False»)) [])
           (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
              (App Opapp [Var (Short «is_even»); Var (Short « v3»)]))))] «is_even» -/
def is_even_v : v :=
  Recclosure (merge_env cf_examples_env_20 init_env) [((mlit "is_even"), (mlit "n"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con (some (Short (mlit "True"))) []) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.Var (Short (mlit "is_odd")), ast.Var (Short (mlit " v1"))])))), ((mlit "is_odd"), (mlit "n"), ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Con (some (Short (mlit "False"))) []) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.Var (Short (mlit "is_even")), ast.Var (Short (mlit " v3"))]))))] (mlit "is_even")
/- HOL4: is_odd_v =
  Recclosure (merge_env cf_examples_env_20 init_env)
    [(«is_even»,«n»,
      Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
        (If (Var (Short « v0»)) (Con (SOME (Short «True»)) [])
           (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
              (App Opapp [Var (Short «is_odd»); Var (Short « v1»)]))));
     («is_odd»,«n»,
      Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
        (If (Var (Short « v2»)) (Con (SOME (Short «False»)) [])
           (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Lit (IntLit 1)])
              (App Opapp [Var (Short «is_even»); Var (Short « v3»)]))))] «is_odd» -/
def is_odd_v : v :=
  Recclosure (merge_env cf_examples_env_20 init_env) [((mlit "is_even"), (mlit "n"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con (some (Short (mlit "True"))) []) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.Var (Short (mlit "is_odd")), ast.Var (Short (mlit " v1"))])))), ((mlit "is_odd"), (mlit "n"), ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Con (some (Short (mlit "False"))) []) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 1)]) (ast.App ast.Opapp [ast.Var (Short (mlit "is_even")), ast.Var (Short (mlit " v3"))]))))] (mlit "is_odd")
/- HOL4: cf_examples_env_21 = write «is_even» is_even_v (write «is_odd» is_odd_v cf_examples_env_20) -/
def cf_examples_env_21 : sem_env v :=
  write (mlit "is_even") is_even_v (write (mlit "is_odd") is_odd_v cf_examples_env_20)
/- HOL4: ∀ffi po.
    cf_examples_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 41; next_exn_stamp := 12; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def cf_examples_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 41, next_exn_stamp := 12, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    cf_examples_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 41; next_exn_stamp := 13; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def cf_examples_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 41, next_exn_stamp := 13, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    cf_examples_st_1 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 41; next_exn_stamp := 14; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def cf_examples_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 41, next_exn_stamp := 14, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

section SpecificationTheorems
open _root_.Aux.M7PartC
set_option autoImplicit false
open set_sep cfHeapsBase cfApp
open std_prelude (OPTION_TYPE)
open RuntimeProof (RUNTIME)
open Word8Prog (WORD8)
variable {β γ δ : Type}

/- HOL4: !nv. app (p:'ffi ffi_proj) example_let0_v [nv] emp (POSTv v. & INT 3 v) -/
theorem example_let0_spec (p : ffi_proj φ) : ∀ nv,
    app p example_let0_v [nv] emp (POSTv fun u => set_sep.cond (INT 3 u)) := by
  intro arg
  unfold example_let0_v
  refine _root_.Aux.M7PartC.recValue p _ _ _ _ _ (INT_v 3) _ rfl ?_
  intro st vs
  cases vs
  simp [evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1, evaluate.evaluate_def.2.2.1,
    evaluate.evaluate_def.2.2.2.2.2.2.1, nsOptBind, nsBind, nsLookup, ALOOKUP, HD, INT_v]

/- HOL4: !uv. app (p:'ffi ffi_proj) example_let1_v [uv] emp (POSTv v. & UNIT_TYPE () v) -/
theorem example_let1_spec (p : ffi_proj φ) : ∀ uv,
    app p example_let1_v [uv] emp (POSTv fun u => set_sep.cond (UNIT_TYPE () u)) := by
  intro arg
  unfold example_let1_v
  refine _root_.Aux.M7PartC.recValue p _ _ _ _ _ (Conv none []) _ rfl ?_
  intro st vs
  cases vs
  simp [evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1, evaluate.evaluate_def.2.2.1,
    evaluate.evaluate_def.2.2.2.2.2.2.1, nsAppend, alist_to_ns, nsOptBind, nsBind, nsLookup, ALOOKUP, HD, INT_v, can_pmatch_all, evaluate.evaluate_match_def.2, pmatch, ALL_DISTINCT, pat_bindings, nsBindList, FOLDR, REVERSE, do_con_check, build_conv, evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1, evaluate.evaluate_def.2.2.2.2.2.1, evaluate.evaluate_def.1]

/- HOL4: !uv. app (p:'ffi ffi_proj) example_let2_v [uv] emp (POSTv v. & (v = uv)) -/
theorem example_let2_spec (p : ffi_proj φ) : ∀ uv,
    app p example_let2_v [uv] emp (POSTv fun u => set_sep.cond (u = uv)) := by
  intro arg
  unfold example_let2_v
  refine _root_.Aux.M7PartC.recValue p _ _ _ _ _ arg _ rfl ?_
  intro st vs
  cases vs
  simp [evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1, evaluate.evaluate_def.2.2.1,
    evaluate.evaluate_def.2.2.2.2.2.2.1, nsOptBind, nsBind, nsLookup, ALOOKUP, HD, INT_v]

/- HOL4: !n nv.
     INT n nv ==>
     app (p:'ffi ffi_proj) example_let_v [nv] emp (POSTv v. & INT (2 * n) v) -/
theorem example_let_spec (p : ffi_proj φ) : ∀ n nv,
    INT n nv →
    app p example_let_v [nv] emp (POSTv fun u => set_sep.cond (INT (2 * n) u)) := by
  intro n t hx
  have opplus : Arrow INT (Arrow INT INT) (fun x y => x + y) mlbasicsProg.plus_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_INT_ADD _ _ _ x y (variableEval ht rfl) (variableEval hu rfl)
  have opminus : Arrow INT (Arrow INT INT) (fun x y => x - y) mlbasicsProg.minus_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_INT_SUB _ _ _ x y (variableEval ht rfl) (variableEval hu rfl)
  rw [app]
  refine Arrow_IMP_app_basic p INT INT (fun x => 2 * x) example_let_v ?_ n _ hx
  intro x
  apply recur
  intro u hu
  refine bindEval (applyArg (call (opplus x) rfl (variableEval hu rfl)) (Eval_Val_INT _ 1)) ?_
  intro a ha
  refine bindEval (applyArg (call (opminus x) rfl (variableEval hu rfl)) (Eval_Val_INT _ 1)) ?_
  intro b hb
  dsimp only
  rw [show 2 * x = (x+1)+(x-1) by omega]
  exact applyArg (call (opplus (x+1)) rfl (variableEval ha rfl)) (variableEval hb rfl)

/- HOL4: !av bv a b r1v r2v r1 r2.
     INT a av /\ INT b bv ==>
     app (p:'ffi ffi_proj) alloc_ref2_v [av; bv]
       emp
       (POSTv p. SEP_EXISTS r1 r2.
                 & PAIR_TYPE (=) (=) (r1, r2) p *
                 REF r1 av * REF r2 bv) -/
theorem alloc_ref2_spec (p : ffi_proj φ) : ∀ av bv a b (_r1v : α) (_r2v : β) (_r1 : γ) (_r2 : δ),
    INT a av ∧ INT b bv →
    app p alloc_ref2_v [av, bv] emp
      (POSTv fun u => SEP_EXISTS fun r1 : v => SEP_EXISTS fun r2 : v =>
        STAR (STAR (set_sep.cond (PAIR_TYPE (fun x y => x = y) (fun x y => x = y) (r1, r2) u))
          (REF r1 av)) (REF r2 bv)) := by
  intro av bv a b _ _ _ _ _
  let body := (ast.Let (some (mlit " v1")) (ast.App ast.Opref [ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opref [ast.Var (Short (mlit "a"))]) (ast.Con none [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit " v1"))])))
  refine cf.app_rec_of_cf p (mlit "alloc_ref2") [mlit "a",mlit "b"] body
    [(mlit "alloc_ref2",mlit "a",ast.Fun (mlit "b") body)] [av,bv]
    (merge_env cf_examples_env_2 init_env) _ _ (by simp) rfl (by simp [MAP,ALL_DISTINCT])
    (by simp [find_recfun,cf.letrec_pull_params,cf.Fun_body,cf.Fun_params,body]) ?_
  unfold body
  rw [cf.cf, if_neg (by simp [cf.is_bound_Fun])]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨POSTv (fun r => REF r bv),⟨?_,?inv⟩,?_⟩
  · rw [cf.cf]
    refine cfHeaps.local_elim _ _ _ ?_
    refine ⟨bv,(lookup _ _).trans rfl,?_⟩
    rintro r h ⟨j,k,hs,hj,hk⟩
    change j = EMPTY at hj
    subst j
    rw [SPLIT_emp1] at hs
    exact hs ▸ hk
  case inv => exact ⟨fun _ _ h => h,fun _ _ _ _ h => h,fun _ _ h => h⟩
  intro r2
  rw [cf.cf, if_neg (by simp [cf.is_bound_Fun])]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨POSTv (fun r => STAR (REF r2 bv) (REF r av)),⟨?_,?inv⟩,?_⟩
  · rw [cf.cf]
    refine cfHeaps.local_elim _ _ _ ?_
    exact ⟨av,(lookup _ _).trans rfl,fun _ _ h => h⟩
  case inv => exact ⟨fun _ _ h => h,fun _ _ _ _ h => h,fun _ _ h => h⟩
  intro r1
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨[r1,r2],Conv none [r1,r2],trivial,rfl,?_,?_⟩
  · simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup]
    rfl
  · rintro h ⟨j,k,⟨hu,hd⟩,hj,hk⟩
    refine ⟨r1,r2,k,j,⟨?_,?_⟩,⟨EMPTY,k,(SPLIT_emp1 _ _).mpr rfl,
      ⟨rfl,r1,r2,rfl,rfl,rfl⟩,hk⟩,hj⟩
    · exact (show UNION k j = UNION j k by funext x; exact propext or_comm).trans hu
    · exact (show INTER k j = INTER j k by funext x; exact propext and_comm).trans hd

/- HOL4: !xv yv r1v r2v.
     app (p:'ffi ffi_proj) swap_v [r1v; r2v]
       (REF r1v xv * REF r2v yv)
       (POSTv v. & UNIT_TYPE () v * REF r1v yv * REF r2v xv) -/
theorem swap_spec (p : ffi_proj φ) : ∀ xv yv r1v r2v,
    app p swap_v [r1v, r2v] (STAR (REF r1v xv) (REF r2v yv))
      (POSTv fun u => STAR (STAR (set_sep.cond (UNIT_TYPE () u)) (REF r1v yv)) (REF r2v xv)) := by
  intro x y r1 r2
  let H := STAR (REF r1 x) (REF r2 y)
  have flipHeap (A B : hprop) : SEP_IMP (STAR A B) (STAR B A) := by
    rintro h ⟨j,k,⟨hu,hd⟩,hj,hk⟩
    refine ⟨k,j,⟨?_,?_⟩,hk,hj⟩
    · exact (show UNION k j = UNION j k by funext x; exact propext or_comm).trans hu
    · exact (show INTER k j = INTER j k by funext x; exact propext and_comm).trans hd
  let body := (ast.Let (some (mlit "x1")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "r1"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "r2"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "r1"))], ast.Var (Short (mlit " v0"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "r2"))], ast.Var (Short (mlit "x1"))]))))
  refine cf.app_rec_of_cf p (mlit "swap") [mlit "r1",mlit "r2"] body
    [(mlit "swap",mlit "r1",ast.Fun (mlit "r2") body)] [r1,r2]
    (merge_env cf_examples_env_3 init_env) _ _ (by simp) rfl (by simp [MAP,ALL_DISTINCT])
    (by simp [find_recfun,cf.letrec_pull_params,cf.Fun_body,cf.Fun_params,body]) ?_
  unfold body
  rw [cf.cf,if_neg (by simp [cf.is_bound_Fun])]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨POSTv (fun z h => z = x ∧ H h),⟨?_,?inv⟩,?_⟩
  · rw [cf.cf]
    refine cfHeaps.local_elim _ _ _ ?_
    refine ⟨mlbasicsProg.deref_v,[r1],?_,?_,?_⟩
    · simp only [cfNormalise.exp2v,lookup,cf.extend_env_rec,cf.extend_env_v_rec,cf.extend_env_v,
        MAP,List.map_cons,List.map_nil,ZIP,nsAppend,alist_to_ns,nsOptBind,nsBind,List.cons_append,List.nil_append]
      rfl
    · simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup]
      rfl
    · refine cf.app_of_cf p [mlit "x"] (merge_env mlbasicsProg.mlbasicsProg_env_15 init_env)
        (ast.App ast.Opderef [ast.Var (Short (mlit "x"))]) _ _ _ (by simp) rfl ?_
      rw [cf.cf]
      refine cfHeaps.local_elim _ _ _ ?_
      exact ⟨r1,(lookup _ _).trans rfl,x,REF r2 y,flipHeap _ _,fun _ h => ⟨rfl,h⟩⟩
  case inv => exact ⟨fun _ _ h => h,fun _ _ _ _ h => h,fun _ _ h => h⟩
  intro xv
  by_cases he : xv = x
  case neg =>
    rw [cf.cf,if_neg (by simp [cf.is_bound_Fun])]
    exact fun _ h => (he h.1).elim
  subst xv
  rw [show (POSTv (fun z h => z = x ∧ H h)) (Val x) = H by
    funext h; exact propext (and_iff_right rfl)]
  rw [cf.cf,if_neg (by simp [cf.is_bound_Fun])]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨POSTv (fun z h => z = y ∧ H h),⟨?_,?inv⟩,?_⟩
  · rw [cf.cf]
    refine cfHeaps.local_elim _ _ _ ?_
    refine ⟨mlbasicsProg.deref_v,[r2],?_,?_,?_⟩
    · simp only [cfNormalise.exp2v,lookup,cf.extend_env_rec,cf.extend_env_v_rec,cf.extend_env_v,
        MAP,List.map_cons,List.map_nil,ZIP,nsAppend,alist_to_ns,nsOptBind,nsBind,List.cons_append,List.nil_append]
      rfl
    · simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup]
      rfl
    · refine cf.app_of_cf p [mlit "x"] (merge_env mlbasicsProg.mlbasicsProg_env_15 init_env)
        (ast.App ast.Opderef [ast.Var (Short (mlit "x"))]) _ _ _ (by simp) rfl ?_
      rw [cf.cf]
      refine cfHeaps.local_elim _ _ _ ?_
      exact ⟨r2,(lookup _ _).trans rfl,y,REF r1 x,fun _ h => h,fun _ h => ⟨rfl,h⟩⟩
  case inv => exact ⟨fun _ _ h => h,fun _ _ _ _ h => h,fun _ _ h => h⟩
  intro yv
  by_cases he : yv = y
  case neg =>
    rw [cf.cf,if_neg (by simp [cf.is_bound_Fun])]
    exact fun _ h => (he h.1).elim
  subst yv
  rw [show (POSTv (fun z h => z = y ∧ H h)) (Val y) = H by
    funext h; exact propext (and_iff_right rfl)]
  rw [cf.cf,if_neg (by simp [cf.is_bound_Fun])]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨POSTv (fun _ => STAR (REF r2 y) (REF r1 y)),⟨?_,?inv⟩,?_⟩
  · rw [cf.cf]
    refine cfHeaps.local_elim _ _ _ ?_
    refine ⟨mlbasicsProg.assign_v,[r1,y],?_,?_,?_⟩
    · simp only [cfNormalise.exp2v,lookup,cf.extend_env_rec,cf.extend_env_v_rec,cf.extend_env_v,
        MAP,List.map_cons,List.map_nil,ZIP,nsAppend,alist_to_ns,nsOptBind,nsBind,List.cons_append,List.nil_append]
      rfl
    · simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup]
      rfl
    refine cf.app_of_cf p [mlit "x",mlit "y"] (merge_env mlbasicsProg.mlbasicsProg_env_14 init_env)
      (ast.App ast.Opassign [ast.Var (Short (mlit "x")),ast.Var (Short (mlit "y"))]) _ _ _ (by simp) rfl ?_
    rw [cf.cf]
    refine cfHeaps.local_elim _ _ _ ?_
    refine ⟨r1,y,(lookup _ _).trans rfl,(lookup _ _).trans rfl,x,REF r2 y,flipHeap _ _,?_⟩
    exact fun _ h => h
  case inv => exact ⟨fun _ _ h => h,fun _ _ _ _ h => h,fun _ _ h => h⟩
  intro u
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨mlbasicsProg.assign_v,[r2,x],?_,?_,?_⟩
  · simp only [cfNormalise.exp2v,lookup,cf.extend_env_rec,cf.extend_env_v_rec,cf.extend_env_v,
      MAP,List.map_cons,List.map_nil,ZIP,nsAppend,alist_to_ns,nsOptBind,nsBind,List.cons_append,List.nil_append]
    rfl
  · simp only [List.cons_append,List.nil_append,cfNormalise.exp2v_list,cfNormalise.exp2v,lookup]
    rfl
  refine cf.app_of_cf p [mlit "x",mlit "y"] (merge_env mlbasicsProg.mlbasicsProg_env_14 init_env)
    (ast.App ast.Opassign [ast.Var (Short (mlit "x")),ast.Var (Short (mlit "y"))]) _ _ _ (by simp) rfl ?_
  rw [cf.cf]
  refine cfHeaps.local_elim _ _ _ ?_
  refine ⟨r2,x,(lookup _ _).trans rfl,(lookup _ _).trans rfl,y,REF r1 y,flipHeap _ _,?_⟩
  rintro h ⟨j,k,hs,hj,hk⟩
  exact ⟨j,k,hs,⟨EMPTY,j,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,hj⟩,hk⟩

/- HOL4: !n nv.
     INT n nv ==>
     app (p:'ffi ffi_proj) example_if_v [nv]
       emp (POSTv v. &(if n > 0 then INT 1 v else INT 2 v)) -/
theorem example_if_spec (p : ffi_proj φ) : ∀ n nv,
    INT n nv →
    app p example_if_v [nv] emp
      (POSTv fun u => set_sep.cond (if n > 0 then INT 1 u else INT 2 u)) := by
  intro n t hx
  have opgt : Arrow INT (Arrow INT BOOL) (fun x y => x > y) mlbasicsProg.gt_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_INT_GREATER _ _ _ x y (variableEval ht rfl) (variableEval hu rfl)
  change app p example_if_v [t] emp (POSTv fun u => set_sep.cond (if n > 0 then INT 1 u else INT 2 u))
  have eq : (fun u => (set_sep.cond (if n > 0 then INT 1 u else INT 2 u) : hprop)) =
      (fun u => set_sep.cond (INT (if n > 0 then 1 else 2) u)) := by by_cases h : n > 0 <;> simp [h]
  rw [eq]
  rw [app]
  refine Arrow_IMP_app_basic p INT INT (fun x => if x > 0 then 1 else 2) example_if_v ?_ n _ hx
  intro x
  apply recur
  intro u hu
  refine bindEval (applyArg (call (opgt x) rfl (variableEval hu rfl)) (Eval_Val_INT _ 0)) ?_
  intro b hb
  exact branch (variableEval hb rfl) (fun _ => Eval_Val_INT _ 1) (fun _ => Eval_Val_INT _ 2)

/- HOL4: !lv a l.
     LIST_TYPE a l lv ==>
     app (p:'ffi ffi_proj) is_nil_v [lv]
       emp (POSTv bv. & BOOL (l = []) bv) -/
theorem is_nil_spec (p : ffi_proj φ) : ∀ lv (a : α → v → Prop) l,
    LIST_TYPE a l lv →
    app p is_nil_v [lv] emp (POSTv fun bv => set_sep.cond (BOOL (l = []) bv)) := by
  intro t A x hx
  rw [app]
  refine Arrow_IMP_app_basic p (LIST_TYPE A) BOOL (fun xs => xs = []) is_nil_v ?_ x _ hx
  intro y
  apply recur
  intro u hu
  cases y with
  | nil =>
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl (by simp [BOOL,BOOL_v,Boolv,bool_type_num])
  | cons a as =>
    obtain ⟨z,w,rfl,_⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl (by simp [BOOL,BOOL_v,Boolv,bool_type_num])

/- HOL4: !ov a opt.
     OPTION_TYPE a opt ov ==>
     app (p:'ffi ffi_proj) is_none_v [ov]
       emp (POSTv bv. & BOOL (opt = NONE) bv) -/
theorem is_none_spec (p : ffi_proj φ) : ∀ ov (a : α → v → Prop) opt,
    OPTION_TYPE a opt ov →
    app p is_none_v [ov] emp (POSTv fun bv => set_sep.cond (BOOL (opt = none) bv)) := by
  intro t A x hx
  rw [app]
  refine Arrow_IMP_app_basic p (OPTION_TYPE A) BOOL (fun opt => opt = none) is_none_v ?_ x _ hx
  intro y
  apply recur
  intro u hu
  cases y with
  | none =>
    rw [OPTION_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl (by simp [BOOL,BOOL_v,Boolv,bool_type_num])
  | some a =>
    obtain ⟨z,rfl,_⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact conZero rfl (by simp [BOOL,BOOL_v,Boolv,bool_type_num])

/- HOL4: !x xv.
     INT x xv ==>
     app (p:'ffi ffi_proj) example_eq_v [xv]
       emp (POSTv bv. & BOOL (x = 3) bv) -/
theorem example_eq_spec (p : ffi_proj φ) : ∀ x xv,
    INT x xv →
    app p example_eq_v [xv] emp (POSTv fun bv => set_sep.cond (BOOL (x = 3) bv)) := by
  intro x t hx
  have opeq : Arrow INT (Arrow INT BOOL) (fun x y => x = y) mlbasicsProg.eq_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_Equality _ _ _ INT x y ⟨variableEval ht rfl,variableEval hu rfl⟩
      (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).2.1
  rw [app]
  refine Arrow_IMP_app_basic p INT BOOL (fun y => y = 3) example_eq_v ?_ x _ hx
  intro y
  apply recur
  intro u hu
  exact applyArg (call (opeq y) rfl (variableEval hu rfl)) (Eval_Val_INT _ 3)

/- HOL4: !uv.
     UNIT_TYPE () uv ==>
     app (p:'ffi ffi_proj) example_and_v [uv]
       emp (POSTv bv. & BOOL F bv) -/
theorem example_and_spec (p : ffi_proj φ) : ∀ uv,
    UNIT_TYPE () uv →
    app p example_and_v [uv] emp (POSTv fun bv => set_sep.cond (BOOL False bv)) := by
  intro u hx
  rw [app]
  refine Arrow_IMP_app_basic p UNIT_TYPE BOOL (fun _ => False) example_and_v ?_ () _ hx
  intro x
  apply recur
  intro t ht
  refine bindEval (conZero (P := BOOL True) rfl (by simp [BOOL,BOOL_v,Boolv,bool_type_num])) ?_
  intro b hb
  rw [show False = (True ∧ False) by simp]
  exact evalBoth (variableEval hb rfl) (conZero rfl (by simp [BOOL,BOOL_v,Boolv,bool_type_num]))

/- HOL4: !uv.
    UNIT_TYPE () uv ==>
    app (p:'ffi ffi_proj) example_raise_v [uv]
      emp (POSTe v. & (v = Conv (SOME (ExnStamp 11)) [])) -/
theorem example_raise_spec (p : ffi_proj φ) : ∀ uv,
    UNIT_TYPE () uv →
    app p example_raise_v [uv] emp
      (POSTe fun u => set_sep.cond (u = Conv (some (ExnStamp 11)) [])) := by
  intro arg _
  unfold example_raise_v
  refine recException p _ _ _ _ _ (Conv (some (ExnStamp 11)) []) _ rfl ?_
  intro st vs
  cases vs
  rw [evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1, evaluate.evaluate_def.2.2.2.2.2.1]
  have hfoo : nsLookup (merge_env cf_examples_env_10 init_env).c (Short (mlit "Foo")) =
      some (0, ExnStamp 11) := (lookup _ _).trans rfl
  have ck : do_con_check (merge_env cf_examples_env_10 init_env).c
      (some (Short (mlit "Foo"))) 0 := by simp [do_con_check,hfoo]
  have cv : build_conv (merge_env cf_examples_env_10 init_env).c
      (some (Short (mlit "Foo"))) [] = some (Conv (some (ExnStamp 11)) []) := by simp [build_conv,hfoo]
  simp [ck,cv,LENGTH,REVERSE,evaluate.evaluate_def.1,evaluate.evaluate_def.2.2.2.1,
    evaluate.evaluate_def.2.2.2.2.2.2.1,nsOptBind,nsBind,HD]
  simp [nsLookup,ALOOKUP,HD]

/- HOL4: !uv.
    UNIT_TYPE () uv ==>
    app (p:'ffi ffi_proj) example_handle_v [uv]
      emp (POSTv v. & INT 3 v) -/
theorem example_handle_spec (p : ffi_proj φ) : ∀ uv,
    UNIT_TYPE () uv →
    app p example_handle_v [uv] emp (POSTv fun u => set_sep.cond (INT 3 u)) := by
  intro arg _
  unfold example_handle_v
  refine recValue p _ _ _ _ _ (INT_v 3) _ rfl ?_
  intro st vs
  cases vs
  rw [evaluate.evaluate_def.2.2.2.2.1,evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1,
    evaluate.evaluate_def.2.2.2.2.2.1]
  have hfoo : nsLookup (merge_env cf_examples_env_12 init_env).c (Short (mlit "Foo")) =
      some (1, ExnStamp 12) := (lookup _ _).trans rfl
  have ck : do_con_check (merge_env cf_examples_env_12 init_env).c
      (some (Short (mlit "Foo"))) 1 := by simp [do_con_check,hfoo]
  have cv : build_conv (merge_env cf_examples_env_12 init_env).c
      (some (Short (mlit "Foo"))) [Litv (IntLit 3)] =
      some (Conv (some (ExnStamp 12)) [Litv (IntLit 3)]) := by simp [build_conv,hfoo]
  simp [ck,cv,LENGTH,REVERSE,evaluate.evaluate_def.2.2.1,evaluate.evaluate_def.2.2.2.1,
    evaluate.evaluate_def.2.2.2.2.2.2.1,nsOptBind,nsBind,HD]
  simp [nsLookup,ALOOKUP,HD]
  simp [can_pmatch_all,evaluate.evaluate_match_def.2,pmatch,hfoo,
    same_type,same_ctor,pmatch_list,pats_bindings,pat_bindings,ALL_DISTINCT,nsAppend,alist_to_ns,
    evaluate.evaluate_def.2.2.2.2.2.2.1,INT_v]
  simp [nsLookup,ALOOKUP]

/- HOL4: !x xv.
    INT x xv ==>
    app (p:'ffi ffi_proj) example_handle2_v [xv]
      emp (POSTv v. & INT (if x > 0 then 1 else (-1)) v) -/
theorem example_handle2_spec (p : ffi_proj φ) : ∀ x xv,
    INT x xv →
    app p example_handle2_v [xv] emp
      (POSTv fun u => set_sep.cond (INT (if x > 0 then 1 else (-1)) u)) := by
  intro x xv h
  have opgt : Arrow INT (Arrow INT BOOL) (fun x y => x > y) mlbasicsProg.gt_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_INT_GREATER _ _ _ x y (variableEval ht rfl) (variableEval hu rfl)
  rw [app]
  refine Arrow_IMP_app_basic p INT INT (fun y => if y > 0 then 1 else -1) example_handle2_v ?_ x _ h
  intro y
  apply recur
  intro u hu
  refine handleGuard (applyArg (call (opgt y) rfl (variableEval hu rfl)) (Eval_Val_INT _ 0)) (vout := INT_v (if y > 0 then 1 else -1)) rfl ?_
  intro s
  have hf : nsLookup (merge_env cf_examples_env_14 init_env).c (Short (mlit "Foo")) =
      some (1, ExnStamp 13) := (lookup _ _).trans rfl
  generalize (merge_env cf_examples_env_14 init_env) = e at *
  rcases e with ⟨⟨vs,ms⟩,cs⟩
  by_cases hy : y > 0
  · simp [evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.1,evaluate.evaluate_def.2.2.2.2.2.2.1,
      write,nsBind,nsLookup,ALOOKUP,HD,do_if,hy,evaluate.evaluate_def.2.2.1,INT_v]
  · simp [evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.1,evaluate.evaluate_def.2.2.2.2.2.2.1,
      write,nsBind,HD,do_if,hy,Boolv,INT_v]
    simp [nsLookup,ALOOKUP,HD,do_if]
    simp [evaluate.evaluate_def.2.2.2.2.2.2.2.2.2.2.2.2.1,evaluate.evaluate_def.2.2.2.2.2.1,
      do_con_check,hf,build_conv,LENGTH,REVERSE,evaluate.evaluate_def.2.2.1,
      evaluate.evaluate_def.2.2.2.1,evaluate.evaluate_def.2.2.2.2.2.2.1,nsOptBind,nsBind,HD]
    simp [nsLookup,ALOOKUP,HD]
    simp [can_pmatch_all,evaluate.evaluate_match_def.2,pmatch,hf,
      same_type,same_ctor,pmatch_list,pats_bindings,pat_bindings,ALL_DISTINCT,nsAppend,alist_to_ns,
      evaluate.evaluate_def.2.2.2.2.2.2.1]
    simp [nsLookup,ALOOKUP]

/- HOL4: !x xv.
    INT x xv ==>
    app (p:'ffi ffi_proj) f_v [xv]
      emp (POSTv v. & INT (~ x) v) -/
theorem example_nested_apps_spec (p : ffi_proj φ) : ∀ x xv,
    INT x xv →
    app p f_v [xv] emp (POSTv fun u => set_sep.cond (INT (-x) u)) := by
  intro x t hx
  have neg : Arrow INT INT (fun y => -y) mlbasicsProg.uminus_v := by
    apply closure
    intro y z hz
    rw [← Int.zero_sub]
    exact Eval_INT_SUB _ _ _ 0 y (Eval_Val_INT _ 0) (variableEval hz rfl)
  rw [app]
  refine Arrow_IMP_app_basic p INT INT (fun y => -y) f_v ?_ x _ hx
  intro y
  apply recur
  intro u hu
  refine bindEval (call (neg y) rfl (variableEval hu rfl)) ?_
  intro a ha
  refine bindEval (call (neg (-y)) rfl (variableEval ha rfl)) ?_
  intro b hb
  simp only [Int.neg_neg] at hb
  exact call (neg y) rfl (variableEval hb rfl)

/- HOL4: !a l lv.
     LIST_TYPE a l lv ==>
     app (p:'ffi ffi_proj) length_v [lv]
       emp (POSTv v. & NUM (LENGTH l) v) -/
theorem list_length_spec (p : ffi_proj φ) : ∀ (a : α → v → Prop) l lv,
    LIST_TYPE a l lv →
    app p length_v [lv] emp (POSTv fun u => set_sep.cond (NUM l.length u)) := by
  intro A xs t hx
  have opplus : Arrow NUM (Arrow NUM NUM) (fun x y => x + y) mlbasicsProg.plus_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_NUM_ADD _ _ _ x y (variableEval ht rfl) (variableEval hu rfl)
  rw [app]
  refine Arrow_IMP_app_basic p (LIST_TYPE A) NUM List.length length_v ?_ xs _ hx
  intro l
  induction l with
  | nil =>
    apply recur
    intro u hu
    rw [LIST_TYPE] at hu
    subst u
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    exact Eval_Val_NUM _ 0
  | cons y ys ih =>
    apply recur
    intro u hu
    obtain ⟨z,w,rfl,_,hw⟩ := hu
    refine matchVar rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine bindEval (call ih rfl (variableEval hw rfl)) ?_
    intro n hn
    rw [List.length_cons]
    exact applyArg (call (opplus ys.length) rfl (variableEval hn rfl)) (Eval_Val_NUM _ 1)

/- HOL4: !l lv.
    LIST_TYPE WORD l lv ==>
    app (p:'ffi ffi_proj) fromList_v [lv]
      emp (POSTv av. W8ARRAY av l) -/
theorem bytearray_fromlist_spec (p : ffi_proj φ) : ∀ (l : List word8) lv,
    LIST_TYPE WORD8 l lv →
    app p fromList_v [lv] emp (POSTv fun av => W8ARRAY av l) := by
  intro l u hu
  apply hRec
  refine hBind (hPure (Eval_Arrow _ _ _ _ _ _ (0 : Int) (longEval byteFromInt rfl)
    (Eval_Val_INT _ 0))) ?_
  intro w hw
  refine hLet (hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
    (list_length_spec p WORD8 l u hu)) ?_
  intro n
  by_cases hn : NUM l.length n
  case neg => exact fun _ _ _ _ h => (hn h.2).elim
  rw [show (set_sep.cond (NUM l.length n) : hprop) = emp from
    funext fun i => propext (and_iff_left hn)]
  refine hLet (hCall (a := ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))))
    (args := [ast.Var (Short (mlit " v0")),ast.Var (Short (mlit " v1"))])
    ((longLookup _ _ _).trans rfl) ?_
    (Word8ArrayProof.w8array_alloc_spec p _ n _ w ⟨hn,hw⟩)) ?_
  · simp only [cfNormalise.exp2v_list,cfNormalise.exp2v,lookup]; rfl
  intro av
  exact makeBytes l u hu _ av rfl rfl rfl rfl rfl rfl

/- HOL4: !rv sv s.
    STRING_TYPE s sv ==>
    app (p:'ffi ffi_proj) strcat_foo_v [rv]
      (REF rv sv)
      (POSTv uv. SEP_EXISTS sv'.
           &(UNIT_TYPE () uv /\ STRING_TYPE (s ^ «foo») sv') *
           REF rv sv') -/
theorem strcat_foo_spec (p : ffi_proj φ) : ∀ rv sv s,
    STRING_TYPE s sv →
    app p strcat_foo_v [rv] (REF rv sv)
      (POSTv fun uv => SEP_EXISTS fun sv' : v =>
        STAR (set_sep.cond (UNIT_TYPE () uv ∧ STRING_TYPE (mlstring.strcat s (mlit "foo")) sv'))
          (REF rv sv')) := by
  intro rv sv s h
  have cat : Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat StringProg.strcat_v := by
    apply closure
    intro x u hu
    apply Eval_Fun
    intro w y hw
    rw [show mlstring.strcat x y = mlstring.concat [x,y] by
      simpa [concat_sing] using (concat_append [x] [y]).symm]
    exact Eval_concat _ _ _ (consEval rfl (variableEval hu rfl)
      (consEval rfl (variableEval hw rfl) (nilEval _ rfl)))
  have op : Arrow STRING_TYPE (Arrow STRING_TYPE STRING_TYPE) mlstring.strcat mlbasicsProg.strcat_1_v := by
    apply closure
    intro x u hu
    apply Eval_Fun
    intro w y hw
    exact applyArg (Eval_Arrow _ _ _ _ _ _ x (longEval cat rfl) (variableEval hu rfl)) (variableEval hw rfl)
  apply hRec
  refine hBind (hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
    (mlbasicsProg.deref_spec p rv sv)) ?_
  rintro _ rfl
  refine hBind (hPure (applyArg (call (op s) rfl (variableEval h rfl)) (Eval_Val_STRING _ _))) ?_
  intro w hw
  refine hCall (a := ast.Var (Short (mlit ":=")))
    (args := [ast.Var (Short (mlit "r")),ast.Var (Short (mlit " v1"))])
    ((lookup _ _).trans rfl) ?_ (app_weaken p _ _ _ _ _ (mlbasicsProg.assign_spec p rv sv w) ?_)
  · simp only [cfNormalise.exp2v_list,ast.Var,cfNormalise.exp2v,lookup]; rfl
  · intro r j hj
    cases r <;> try exact False.elim hj.2
    obtain ⟨i,k,hs,⟨he,hu⟩,hk⟩ := hj
    exact ⟨w,i,k,hs,⟨he,hu,hw⟩,hk⟩

/- HOL4: !b bv.
    BOOL b bv ==>
    app (p:'ffi ffi_proj) example_ffidiv_v [bv]
      (RUNTIME)
      (POST
         (λuv. &(UNIT_TYPE () uv) * &(¬b) * RUNTIME)
         (λev. &F)
         (λn conf bytes. &b * &(n = «exit» /\ conf = [] /\ bytes = [1w])
                  * RUNTIME)
         (λio. F)) -/
theorem example_ffidiv_spec (p : ffi_proj φ) : ∀ b bv,
    BOOL b bv →
    app p example_ffidiv_v [bv] RUNTIME
      (POST
        (fun uv => STAR (STAR (set_sep.cond (UNIT_TYPE () uv)) (set_sep.cond (¬ b))) RUNTIME)
        (fun _ev => set_sep.cond False)
        (fun n conf bytes => STAR (STAR (set_sep.cond b)
          (set_sep.cond (n = mlit "exit" ∧ conf = [] ∧ bytes = [n2w 1]))) RUNTIME)
        (fun _io => False)) := by
  intro b bv hb
  change bv = Boolv b at hb
  subst bv
  apply hRec
  refine hIfVar (b := b) rfl ?_ ?_
  · intro h
    refine hBind (hPure (Eval_Val_UNIT _)) ?_
    intro u hu
    refine hCall1 ((longLookup _ _ _).trans rfl) ((lookup _ _).trans rfl)
      (app_weaken p _ _ _ _ _ (RuntimeProof.Runtime_abort_spec () u p hu) ?_)
    intro r j hj
    cases r <;> try exact False.elim hj.2
    obtain ⟨i,_,hs,hi,rfl,he⟩ := hj
    rw [← (SPLIT_emp2 _ _).mp hs]
    exact ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,
      ⟨EMPTY,EMPTY,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,h⟩,rfl,he⟩,hi⟩
  · intro h s i k hs hi
    exact ⟨Val (Conv none []),i,EMPTY,_,SPLIT3_of_SPLIT_emp3 _ _ _ hs,
      ⟨EMPTY,i,(SPLIT_emp1 _ _).mpr rfl,
        ⟨EMPTY,EMPTY,(SPLIT_emp1 _ _).mpr rfl,⟨rfl,rfl⟩,rfl,h⟩,hi⟩,
      0,{s with clock := 0},by simp [evaluate_ck,evaluate.evaluate,do_con_check,build_conv,REVERSE],rfl,rfl,rfl⟩

/- HOL4: (∀n nv.
  NUM n nv ⇒
  app (p:'ffi ffi_proj) is_even_v [nv]
       (ARB)
       (POSTv v. ARB * &(BOOL (even n) v) )) ∧
  (∀n nv.
  NUM n nv ⇒
  app (p:'ffi ffi_proj) is_odd_v [nv]
       (ARB)
       (POSTv v. ARB * &(BOOL (odd n) v))) -/
theorem example_mutrec (p : ffi_proj φ) :
    (∀ n nv, NUM n nv →
      app p is_even_v [nv] (HOL.ARB : hprop)
        (POSTv fun u => STAR (HOL.ARB : hprop) (set_sep.cond (BOOL (even n) u)))) ∧
    (∀ n nv, NUM n nv →
      app p is_odd_v [nv] (HOL.ARB : hprop)
        (POSTv fun u => STAR (HOL.ARB : hprop) (set_sep.cond (BOOL (odd n) u)))) := by
  have eq : Arrow NUM (Arrow NUM BOOL) (fun x y => x = y) mlbasicsProg.eq_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_Equality _ _ _ NUM x y ⟨variableEval ht rfl,variableEval hu rfl⟩
      (EqualityType_NUM_BOOL (α := Unit) (β := Unit)).1
  have sub : Arrow INT (Arrow INT INT) (fun x y => x - y) mlbasicsProg.minus_v := by
    apply closure
    intro x t ht
    apply Eval_Fun
    intro u y hu
    exact Eval_INT_SUB _ _ _ x y (variableEval ht rfl) (variableEval hu rfl)
  let spec := fun f (b : Nat → Prop) n => ∀ u, NUM n u → app p f [u] (HOL.ARB : hprop)
    (POSTv fun v => STAR (HOL.ARB : hprop) (set_sep.cond (BOOL (b n) v)))
  suffices ∀ n, spec is_even_v even n ∧ spec is_odd_v odd n from
    ⟨fun n => (this n).1,fun n => (this n).2⟩
  intro n
  induction n with
  | zero =>
    constructor
    · intro u hu
      apply pairLeft
      refine hBind (hPure (applyArg (call (eq 0) rfl (variableEval hu rfl)) (Eval_Val_NUM _ 0))) ?_
      rintro _ rfl
      refine hIfVar (b := 0 = (0 : Nat)) rfl (fun _ => ?_) (fun h => (h rfl).elim)
      apply pureRight
      exact conZero rfl (by simp [even,BOOL,BOOL_v,Boolv,bool_type_num])
    · intro u hu
      apply pairRight
      refine hBind (hPure (applyArg (call (eq 0) rfl (variableEval hu rfl)) (Eval_Val_NUM _ 0))) ?_
      rintro _ rfl
      refine hIfVar (b := 0 = (0 : Nat)) rfl (fun _ => ?_) (fun h => (h rfl).elim)
      apply pureRight
      exact conZero rfl (by simp [odd,BOOL,BOOL_v,Boolv,bool_type_num])
  | succ n ih =>
    constructor
    · intro u hu
      apply pairLeft
      refine hBind (hPure (applyArg (call (eq (n+1)) rfl (variableEval hu rfl)) (Eval_Val_NUM _ 0))) ?_
      rintro _ rfl
      refine hIfVar (b := n+1 = 0) rfl (fun h => (Nat.succ_ne_zero n h).elim) (fun _ => ?_)
      refine hBind (hPure (applyArg (call (sub ↑(n+1 : Nat)) rfl
        (variableEval (P := INT ↑(n+1 : Nat)) hu rfl)) (Eval_Val_INT _ 1))) ?_
      intro z hz
      change INT (↑(n+1 : Nat) - 1) z at hz
      rw [show (↑(n+1 : Nat) : Int) - 1 = ↑n by omega] at hz
      rw [even,dif_neg (Nat.succ_ne_zero n),Nat.add_sub_cancel]
      exact hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl) (ih.2 z hz)
    · intro u hu
      apply pairRight
      refine hBind (hPure (applyArg (call (eq (n+1)) rfl (variableEval hu rfl)) (Eval_Val_NUM _ 0))) ?_
      rintro _ rfl
      refine hIfVar (b := n+1 = 0) rfl (fun h => (Nat.succ_ne_zero n h).elim) (fun _ => ?_)
      refine hBind (hPure (applyArg (call (sub ↑(n+1 : Nat)) rfl
        (variableEval (P := INT ↑(n+1 : Nat)) hu rfl)) (Eval_Val_INT _ 1))) ?_
      intro z hz
      change INT (↑(n+1 : Nat) - 1) z at hz
      rw [show (↑(n+1 : Nat) : Int) - 1 = ↑n by omega] at hz
      rw [odd,dif_neg (Nat.succ_ne_zero n),Nat.add_sub_cancel]
      exact hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl) (ih.1 z hz)

end SpecificationTheorems

end cf_examples

