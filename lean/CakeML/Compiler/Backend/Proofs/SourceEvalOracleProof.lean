import CakeML.Prelude.Translator
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps

/-! Translation of CakeML `compiler/backend/proofs/source_eval_oracleProofScript.sml`: definitions and theorems.
`state`, `evaluate_decs` and `do_eval` are those of `evalSem`, as in the HOL4 script. -/

open Classical
noncomputable section
namespace Aux.M9PartD
open HOL ast «namespace» semanticPrimitives

theorem domAll {α β : Type} (R : α → β → Prop) (a : «namespace» modN varN α)
    (b : «namespace» modN varN β) :
    (nsDom a = nsDom b ∧ nsDomMod a = nsDomMod b ∧
      ∀ n x y, nsLookup a n = some x ∧ nsLookup b n = some y → R x y) ↔
    nsAll2 (fun _ => R) a b := by
  have modEq : nsDomMod a = nsDomMod b ↔
      ∀ p, nsLookupMod a p = none ↔ nsLookupMod b p = none := by
    rw [funext_iff]
    apply forall_congr'
    intro p
    simp only [nsDomMod]
    cases nsLookupMod a p <;> cases nsLookupMod b p <;> simp
  rw [modEq]
  constructor
  · rintro ⟨e,m,f⟩
    refine ⟨⟨?_,fun p => (m p).mpr⟩,⟨?_,fun p => (m p).mp⟩⟩
    · intro n x h
      have d : nsDom b n := by rw [← e]; exact ⟨x,h⟩
      obtain ⟨y,k⟩ := d
      exact ⟨y,k,f n x y ⟨h,k⟩⟩
    · intro n y h
      have d : nsDom a n := by rw [e]; exact ⟨y,h⟩
      obtain ⟨x,k⟩ := d
      exact ⟨x,k,f n x y ⟨k,h⟩⟩
  · rintro ⟨⟨f,m⟩,⟨g,k⟩⟩
    refine ⟨?_,fun p => ⟨k p,m p⟩,?_⟩
    · funext n
      apply propext
      constructor
      · rintro ⟨x,h⟩
        obtain ⟨y,e,_⟩ := f n x h
        exact ⟨y,e⟩
      · rintro ⟨y,h⟩
        obtain ⟨x,e,_⟩ := g n y h
        exact ⟨x,e⟩
    · rintro n x y ⟨h,l⟩
      obtain ⟨z,e,r⟩ := f n x h
      rw [l] at e
      exact Option.some.inj e ▸ r

theorem orIdx {α β : Type} [Nonempty α] [Nonempty β] (R : α → β → Prop)
    (xs : List α) (ys : List β) :
    LIST_REL R xs ys ↔ LENGTH xs = LENGTH ys ∧ ∀ i, i < LENGTH xs → R (EL i xs) (EL i ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [LIST_REL, LENGTH]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL,LENGTH]
    | cons y ys =>
      rw [LIST_REL,ih]
      constructor
      · rintro ⟨a,e,r⟩
        refine ⟨congrArg Nat.succ e,?_⟩
        rintro (_|i) h
        · exact a
        · exact r i (Nat.lt_of_succ_lt_succ h)
      · rintro ⟨e,r⟩
        exact ⟨r 0 (Nat.zero_lt_succ _),Nat.succ.inj e,fun i h => r (i+1) (Nat.succ_lt_succ h)⟩

theorem orMono {α β : Type} {R S : α → β → Prop} (f : ∀ x y, R x y → S x y)
    {xs : List α} {ys : List β} (r : LIST_REL R xs ys) : LIST_REL S xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LIST_REL] at r
    | cons y ys => exact ⟨f _ _ r.1,ih r.2⟩

theorem numNonneg (i : Int) (h : 0 ≤ i) : (Num i : Int) = i := by
  have e : ∃ n : Nat, if 0 ≤ i then i = (n : Int) else i = -(n : Int) :=
    ⟨i.toNat,by rw [if_pos h]; omega⟩
  have k := Classical.epsilon_spec e
  rw [if_pos h] at k
  exact k.symm
end Aux.M9PartD

namespace source_eval_oracleProof
open _root_.Aux.M9PartD
open HOL misc ast «namespace»
open mlstring (mlstring)
open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation abort
open semanticPrimitivesProps (sv_rel)
open evalSem (compiler_args compiler_fun eval_decs_state eval_oracle_fun eval_oracle_state eval_state
  EvalDecs EvalOracle EvalRun EvalPending lookup_env compiler_agrees evaluate_decs)

/- HOL4: Datatype:
  compiler_instance = <|
    compiler_fun : ((num # num) # 'config # dec list) ->
        ('config # mlstring # word64 list) option ;
    config_v : 'config -> v ;
    config_dom : 'config set ;
    decs_v : dec list -> v ;
    decs_dom : (dec list) set ;
    init_state : 'config ;
    (* source-to-source compilation applied to the decs given to Eval *)
    decs_compile : dec list -> dec list
  |> -/
structure compiler_instance (config : Type) where
  compiler_fun : (Nat × Nat) × config × List dec → Option (config × mlstring × List word64)
  config_v : config → v
  config_dom : set config
  decs_v : List dec → v
  decs_dom : set (List dec)
  init_state : config
  decs_compile : List dec → List dec

instance {config : Type} [h : Nonempty config] : Nonempty (compiler_instance config) := by
  obtain ⟨c⟩ := h
  exact ⟨⟨fun _ => none, fun _ => Conv none [], EMPTY, fun _ => Conv none [], EMPTY, c, fun ds => ds⟩⟩

/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 f.
    compiler_instance_CASE (compiler_instance a0 a1 a2 a3 a4 a5 a6) f = f a0 a1 a2 a3 a4 a5 a6 -/
def compiler_instance_CASE {α config : Type} (x : compiler_instance config)
    (f : ((Nat × Nat) × config × List dec → Option (config × mlstring × List word64)) → (config → v) →
      set config → (List dec → v) → set (List dec) → config → (List dec → List dec) → α) : α :=
  f x.compiler_fun x.config_v x.config_dom x.decs_v x.decs_dom x.init_state x.decs_compile

/- HOL4: ∀f0 a0 a1 a2 a3 a4 a5 a6.
    compiler_instance_size f0 (compiler_instance a0 a1 a2 a3 a4 a5 a6) = 1 + f0 a5 -/
def compiler_instance_size {config : Type} (f0 : config → Nat) (x : compiler_instance config) : Nat :=
  1 + f0 x.init_state

/- HOL4: v_fun_abs fun_dom fun_v v = (some x. fun_v x = v /\ x IN fun_dom) -/
def v_fun_abs {α β : Type} (fun_dom : set α) (fun_v : α → β) (v : β) : Option α :=
  option_some (fun x => fun_v x = v ∧ x ∈ fun_dom)

/- HOL4: mk_compiler_fun_from_ci ci (env_id, cfg_v, decs) =
    OPTION_BIND (v_fun_abs ci.config_dom ci.config_v cfg_v) (\cfg.
    OPTION_BIND (ci.compiler_fun (env_id, cfg, decs)) (\(cfg2, bs, ws).
    SOME (ci.config_v cfg2, bs, ws)))

The HOL4 local overload `ci_comp` is this constant. -/
def mk_compiler_fun_from_ci {config : Type} (ci : compiler_instance config) : compiler_fun
  | (env_id, cfg_v, decs) =>
    OPTION_BIND (v_fun_abs ci.config_dom ci.config_v cfg_v) (fun cfg =>
      OPTION_BIND (ci.compiler_fun (env_id, cfg, decs)) (fun r =>
        some (ci.config_v r.1, r.2.1, r.2.2)))

/- HOL4: mk_init_eval_state ci = <|
    compiler := mk_compiler_fun_from_ci ci ;
    decode_decs := v_fun_abs ci.decs_dom ci.decs_v ;
    env_id_counter := (0, 0, 1) ;
    compiler_state := ci.config_v ci.init_state ;
    closure := Conv NONE []
  |> -/
def mk_init_eval_state {config : Type} (ci : compiler_instance config) : eval_decs_state :=
  { compiler := mk_compiler_fun_from_ci ci
    decode_decs := v_fun_abs ci.decs_dom ci.decs_v
    env_id_counter := (0, 0, 1)
    compiler_state := ci.config_v ci.init_state
    closure := Conv none [] }

/- HOL4: v_to_nat v = case v of
   | (Litv (IntLit i)) => (if 0 <= i then SOME (Num i) else NONE)
   | _ => NONE -/
def v_to_nat (v : v) : Option Nat :=
  match v with
  | Litv (IntLit i) => if 0 ≤ i then some (Num i) else none
  | _ => none

/- HOL4: v_to_env_id v = case v of
    | Conv NONE [gen_id_v; id_v] => (case (v_to_nat gen_id_v, v_to_nat id_v) of
      | (SOME gen_id, SOME id) => SOME (gen_id, id)
      | _ => NONE
    )
    | _ => NONE -/
def v_to_env_id (v : v) : Option (Nat × Nat) :=
  match v with
  | Conv none [gen_id_v, id_v] =>
    match v_to_nat gen_id_v, v_to_nat id_v with
    | some gen_id, some i => some (gen_id, i)
    | _, _ => none
  | _ => none

/- HOL4: do_eval_record ci vs (orac : eval_oracle_fun) = case vs of
    | [env_id_v; st_v; decs_v; st_v2; bs_v; ws_v] =>
      let ((i, _), st, _) = orac 0 in
      (case (v_to_env_id env_id_v, v_fun_abs ci.decs_dom ci.decs_v decs_v) of
      | (SOME env_id, SOME decs) =>
        if compiler_agrees (mk_compiler_fun_from_ci ci)
            (env_id, st_v, decs) (st_v2, bs_v, ws_v) /\ st_v = st
        then
        let orac' = \j. if j = 0 then ((i + 1, 0), st_v2, [])
          else if j = SUC i then (env_id, st, decs)
          else orac j in SOME (env_id, orac', ci.decs_compile decs)
        else NONE
      | _ => NONE
      )
    | _ => NONE -/
def do_eval_record {config : Type} (ci : compiler_instance config) (vs : List v)
    (orac : eval_oracle_fun) : Option ((Nat × Nat) × eval_oracle_fun × List dec) :=
  match vs with
  | [env_id_v, st_v, decs_v, st_v2, bs_v, ws_v] =>
    let i := (orac 0).1.1
    let st := (orac 0).2.1
    match v_to_env_id env_id_v, v_fun_abs ci.decs_dom ci.decs_v decs_v with
    | some env_id, some decs =>
      if compiler_agrees (mk_compiler_fun_from_ci ci) (env_id, st_v, decs) (st_v2, bs_v, ws_v) ∧ st_v = st then
        let orac' : eval_oracle_fun := fun j =>
          if j = 0 then ((i + 1, 0), st_v2, [])
          else if j = i + 1 then (env_id, st, decs)
          else orac j
        some (env_id, orac', ci.decs_compile decs)
      else none
    | _, _ => none
  | _ => none

/- HOL4: init_eval_decs_ok ci eds ⇔
    eds.decode_decs = OPTION_MAP ci.decs_compile o v_fun_abs ci.decs_dom ci.decs_v ∧
    (∀a b ds. eds.compiler (a,b,ci.decs_compile ds) = mk_compiler_fun_from_ci ci (a,b,ds)) ∧
    eds.compiler_state = ci.config_v ci.init_state ∧
    eds.env_id_counter = (0,0,1) -/
def init_eval_decs_ok {config : Type} (ci : compiler_instance config) (eds : eval_decs_state) : Prop :=
  eds.decode_decs = OPTION_MAP ci.decs_compile ∘ v_fun_abs ci.decs_dom ci.decs_v ∧
  (∀ a b ds, eds.compiler (a, b, ci.decs_compile ds) = mk_compiler_fun_from_ci ci (a, b, ds)) ∧
  eds.compiler_state = ci.config_v ci.init_state ∧
  eds.env_id_counter = (0, 0, 1)

/- HOL4: ci.decs_compile = I ⇒ init_eval_decs_ok ci (mk_init_eval_state ci) -/
theorem init_eval_decs_ok_mk_init_eval_state {config : Type} (ci : compiler_instance config) :
    ci.decs_compile = I → init_eval_decs_ok ci (mk_init_eval_state ci) := by
  intro h
  refine ⟨?_,?_,rfl,rfl⟩
  · funext v
    simp only [mk_init_eval_state,h,Function.comp_apply]
    cases v_fun_abs ci.decs_dom ci.decs_v v <;> rfl
  · simp [mk_init_eval_state,h,I]

/- HOL4: RPROD (R1:'a->'b->bool) (R2:'c->'d->bool) = \(s,t) (u,v). R1 s u /\ R2 t v

HOL4 library constant `pair$RPROD`, written infix `R1 ### R2` in the statements below. -/
def RPROD {α β γ δ : Type} (R1 : α → β → Prop) (R2 : γ → δ → Prop) (p : α × γ) (q : β × δ) : Prop :=
  R1 p.1 q.1 ∧ R2 p.2 q.2

/- HOL4: env_rel v_rel (env : v sem_env) env' <=>
    env.c = env'.c /\ nsDom env.v = nsDom env'.v /\
    nsDomMod env.v = nsDomMod env'.v /\
    (!nm x y. nsLookup env.v nm = SOME x /\ nsLookup env'.v nm = SOME y ==>
        v_rel x y) -/
def env_rel {α : Type} (v_rel : v → α → Prop) (env : sem_env v) (env' : sem_env α) : Prop :=
  env.c = env'.c ∧ nsDom env.v = nsDom env'.v ∧ nsDomMod env.v = nsDomMod env'.v ∧
  ∀ nm x y, nsLookup env.v nm = some x ∧ nsLookup env'.v nm = some y → v_rel x y

/- HOL4: (!y z. R y z ==> R' y z) ==>
  env_rel R env env' ==>
  env_rel R' env env' -/
theorem env_rel_mono_rel {α : Type} (R R' : v → α → Prop) (env : sem_env v) (env' : sem_env α) :
    (∀ y z, R y z → R' y z) → env_rel R env env' → env_rel R' env env' := by
  intro f h
  exact ⟨h.1,h.2.1,h.2.2.1,fun n x y k => f x y (h.2.2.2 n x y k)⟩

/- HOL4: env_rel R (env with v := ev) (env' with v := ev') /\ R x y ==>
  env_rel R (env with v := nsBind n x ev) (env' with v := nsBind n y ev')

The HOL4 field update may change the type of the values, so `env` and `env'` have their own types. -/
theorem env_rel_add_nsBind {α β γ : Type} (R : v → α → Prop) (env : sem_env β) (env' : sem_env γ)
    (ev : «namespace» modN varN v) (ev' : «namespace» modN varN α) (n : varN) (x : v) (y : α) :
    env_rel R { v := ev, c := env.c } { v := ev', c := env'.c } ∧ R x y →
    env_rel R { v := nsBind n x ev, c := env.c } { v := nsBind n y ev', c := env'.c } := by
  simp only [env_rel,domAll]
  rintro ⟨⟨e,h⟩,r⟩
  exact ⟨e,namespaceProps.nsAll2_nsBind (fun _ => R) _ _ _ _ _ ⟨r,h⟩⟩

/- HOL4: !xs ys. env_rel R (env with v := ev) (env' with v := ev') /\
  LIST_REL ((=) ### R) xs ys ==>
  env_rel R (env with v := nsBindList xs ev) (env' with v := nsBindList ys ev') -/
theorem env_rel_add_nsBindList {α β γ : Type} (R : v → α → Prop) (env : sem_env β) (env' : sem_env γ)
    (ev : «namespace» modN varN v) (ev' : «namespace» modN varN α) :
    ∀ (xs : List (varN × v)) (ys : List (varN × α)),
      env_rel R { v := ev, c := env.c } { v := ev', c := env'.c } ∧ LIST_REL (RPROD Eq R) xs ys →
      env_rel R { v := nsBindList xs ev, c := env.c } { v := nsBindList ys ev', c := env'.c } := by
  simp only [env_rel,domAll]
  rintro xs ys ⟨⟨e,h⟩,r⟩
  exact ⟨e,namespaceProps.nsAll2_nsBindList (fun _ => R) _ _ _ _ ⟨r,h⟩⟩

/- HOL4: env_rel R (env with <| v := v; c := c |>)
    (env' with <| v := v'; c := c' |>) ==>
  env_rel R (env with <| v := nsLift mn v; c := nsLift mn c |>)
    (env' with <| v := nsLift mn v'; c := nsLift mn c' |>)

Both fields of `env` and `env'` are replaced, so the updated records do not depend on them. -/
theorem env_rel_nsLift {α β γ : Type} (R : v → α → Prop) (_env : sem_env β) (_env' : sem_env γ)
    (v1 : «namespace» modN varN v) (v1' : «namespace» modN varN α)
    (c c' : «namespace» modN conN (Nat × stamp)) (mn : modN) :
    env_rel R { v := v1, c := c } { v := v1', c := c' } →
    env_rel R { v := nsLift mn v1, c := nsLift mn c } { v := nsLift mn v1', c := nsLift mn c' } := by
  simp only [env_rel,domAll]
  rintro ⟨rfl,h⟩
  exact ⟨rfl,(namespaceProps.nsAll2_nsLift (fun _ => R) _ _ _).mpr h⟩

/- HOL4: (∀env'.
     env_rel R (x with v := nsEmpty) env' ⇔
     x.c = env'.c ∧ nsDom nsEmpty = nsDom env'.v ∧ nsDomMod nsEmpty = nsDomMod env'.v) ∧
  (env_rel R x (y with v := nsEmpty) ⇔ x.c = y.c ∧ nsDom x.v = nsDom nsEmpty ∧ nsDomMod x.v = nsDomMod nsEmpty)

The two `x` have different types in HOL4; the first one is `x0` here. -/
theorem env_rel_nsEmpty {α β : Type} (R : v → α → Prop) (x0 : sem_env β) (x : sem_env v) (y : sem_env β) :
    (∀ env' : sem_env α, env_rel R { v := nsEmpty, c := x0.c } env' ↔
      x0.c = env'.c ∧ nsDom (nsEmpty : «namespace» modN varN v) = nsDom env'.v ∧
      nsDomMod (nsEmpty : «namespace» modN varN v) = nsDomMod env'.v) ∧
    (env_rel R x { v := nsEmpty, c := y.c } ↔
      x.c = y.c ∧ nsDom x.v = nsDom (nsEmpty : «namespace» modN varN α) ∧
      nsDomMod x.v = nsDomMod (nsEmpty : «namespace» modN varN α)) := by
  simp [env_rel,namespaceProps.nsLookup_nsEmpty]

/- HOL4: env_rel R (env with v := a) (env' with v := c) /\
  env_rel R (env with v := b) (env' with v := d) ==>
  env_rel R (env with <| v := nsAppend a b |>)
    (env' with <| v := nsAppend c d |>) -/
theorem env_rel_nsAppend {α β γ : Type} (R : v → α → Prop) (env : sem_env β) (env' : sem_env γ)
    (a b : «namespace» modN varN v) (c d : «namespace» modN varN α) :
    env_rel R { v := a, c := env.c } { v := c, c := env'.c } ∧
    env_rel R { v := b, c := env.c } { v := d, c := env'.c } →
    env_rel R { v := nsAppend a b, c := env.c } { v := nsAppend c d, c := env'.c } := by
  simp only [env_rel,domAll]
  rintro ⟨⟨e,h⟩,_,k⟩
  exact ⟨e,namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨h,k⟩⟩

/- HOL4: env_rel R env1 env2 /\ env_rel R env3 env4 ==>
  env_rel R (extend_dec_env env1 env3) (extend_dec_env env2 env4) -/
theorem env_rel_extend_dec_env (R : v → v → Prop) (env1 env2 env3 env4 : sem_env v) :
    env_rel R env1 env2 ∧ env_rel R env3 env4 →
    env_rel R (extend_dec_env env1 env3) (extend_dec_env env2 env4) := by
  simp only [extend_dec_env,env_rel,domAll]
  rintro ⟨⟨a,b⟩,c,d⟩
  exact ⟨by rw [a,c], namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨b,d⟩⟩

/- HOL4: env_rel R env env' /\ nsLookup env.v id = SOME v ==>
  ?v'. nsLookup env'.v id = SOME v' /\ R v v' -/
theorem env_rel_nsLookup_v {α : Type} (R : v → α → Prop) (env : sem_env v) (env' : sem_env α)
    (i : id modN varN) (x : v) :
    env_rel R env env' ∧ nsLookup env.v i = some x →
    ∃ x', nsLookup env'.v i = some x' ∧ R x x' := by
  simp only [env_rel,domAll]
  exact fun h => h.1.2.1.1 i x h.2

/- HOL4: env_rel R env env' /\ nsLookup env.c id = r ==>
  env'.c = env.c -/
theorem env_rel_nsLookup_c {α : Type} (R : v → α → Prop) (env : sem_env v) (env' : sem_env α)
    (i : id modN conN) (r : Option (Nat × stamp)) :
    env_rel R env env' ∧ nsLookup env.c i = r → env'.c = env.c := by
  exact fun h => h.1.1.symm

/- HOL4: ∀l. alist_to_ns l = nsBindList l nsEmpty

(derived in the source from `nsAppend_to_nsBindList`) -/
theorem alist_to_ns_to_bind2 {α β γ : Type} :
    ∀ l : List (β × γ), (alist_to_ns l : «namespace» α β γ) = nsBindList l nsEmpty := by
  intro l
  induction l with
  | nil => rfl
  | cons p l ih =>
    change _ = nsBind p.1 p.2 (nsBindList l nsEmpty)
    rw [← ih]
    rfl

/- HOL4: ∀n x. nsSing n x = nsBind n x nsEmpty

(derived in the source from `nsSing_def`) -/
theorem nsSing_eq_bind {α β γ : Type} :
    ∀ (n : β) (x : γ), (nsSing n x : «namespace» α β γ) = nsBind n x nsEmpty := by
  intros; rfl

/- HOL4: pair_CASE p f = (\ (x, y). f x y) p -/
theorem pair_CASE_eq_pairarg {α β γ : Type} (p : α × β) (f : α → β → γ) :
    pair_CASE p f = (fun (x, y) => f x y) p := by
  cases p; rfl

/- HOL4: (!env'. v_to_env_id v = SOME id /\ lookup_env es id = SOME env' /\
        env_rel (v_rel es) env env' ==>
    v_rel es (Env env id) v) /\
  (LIST_REL (v_rel es) xs ys ==>
    v_rel es (Vectorv xs) (Vectorv ys)) /\
  (LIST_REL (v_rel es) xs ys ==>
    v_rel es (Conv stmp xs) (Conv stmp ys)) /\
  (env_rel (v_rel es) env env' ==>
    v_rel es (Closure env nm x) (Closure env' nm x)) /\
  (env_rel (v_rel es) env env' ==>
    v_rel es (Recclosure env funs nm) (Recclosure env' funs nm)) /\
  (v_rel es (Litv l) (Litv l)) /\
  (v_rel es (Loc br n) (Loc br n))

The premises `LIST_REL (v_rel es)` and `env_rel (v_rel es)` are unfolded pointwise. -/
inductive v_rel (es : eval_oracle_state) : v → v → Prop where
  | env {env env' : sem_env v} {id : Nat × Nat} {v : v} : v_to_env_id v = some id →
      lookup_env es id = some env' →
      env.c = env'.c → nsDom env.v = nsDom env'.v → nsDomMod env.v = nsDomMod env'.v →
      (∀ nm x y, nsLookup env.v nm = some x → nsLookup env'.v nm = some y → v_rel es x y) →
      v_rel es (Env env id) v
  | vectorv {xs ys : List v} : LENGTH xs = LENGTH ys →
      (∀ i, i < LENGTH xs → v_rel es (EL i xs) (EL i ys)) → v_rel es (Vectorv xs) (Vectorv ys)
  | conv {stmp} {xs ys : List v} : LENGTH xs = LENGTH ys →
      (∀ i, i < LENGTH xs → v_rel es (EL i xs) (EL i ys)) → v_rel es (Conv stmp xs) (Conv stmp ys)
  | closure {env env' : sem_env v} {nm x} :
      env.c = env'.c → nsDom env.v = nsDom env'.v → nsDomMod env.v = nsDomMod env'.v →
      (∀ nm x y, nsLookup env.v nm = some x → nsLookup env'.v nm = some y → v_rel es x y) →
      v_rel es (Closure env nm x) (Closure env' nm x)
  | recclosure {env env' : sem_env v} {funs nm} :
      env.c = env'.c → nsDom env.v = nsDom env'.v → nsDomMod env.v = nsDomMod env'.v →
      (∀ nm x y, nsLookup env.v nm = some x → nsLookup env'.v nm = some y → v_rel es x y) →
      v_rel es (Recclosure env funs nm) (Recclosure env' funs nm)
  | litv {l} : v_rel es (Litv l) (Litv l)
  | loc {br n} : v_rel es (Loc br n) (Loc br n)

/- HOL4: (∀v l es. v_rel es (Litv l) v ⇔ v = Litv l) ∧
  (∀vs v es cn. v_rel es (Conv cn vs) v ⇔ ∃ys. v = Conv cn ys ∧ LIST_REL (v_rel es) vs ys) ∧
  (∀v l es b. v_rel es (Loc b l) v ⇔ v = Loc b l) ∧
  (∀vs v es. v_rel es (Vectorv vs) v ⇔ ∃ys. v = Vectorv ys ∧ LIST_REL (v_rel es) vs ys) ∧
  (∀v id es e.
     v_rel es (Env e id) v ⇔ ∃env'. v_to_env_id v = SOME id ∧ lookup_env es id = SOME env' ∧ env_rel (v_rel es) e env') ∧
  (∀v nm funs es env.
     v_rel es (Recclosure env funs nm) v ⇔ ∃env''. v = Recclosure env'' funs nm ∧ env_rel (v_rel es) env env'') ∧
  ∀x v nm es env. v_rel es (Closure env nm x) v ⇔ ∃env''. v = Closure env'' nm x ∧ env_rel (v_rel es) env env'' -/
theorem v_rel_l_simps :
    (∀ v l es, v_rel es (Litv l) v ↔ v = Litv l) ∧
    (∀ vs v es cn, v_rel es (Conv cn vs) v ↔ ∃ ys, v = Conv cn ys ∧ LIST_REL (v_rel es) vs ys) ∧
    (∀ v l es b, v_rel es (Loc b l) v ↔ v = Loc b l) ∧
    (∀ vs v es, v_rel es (Vectorv vs) v ↔ ∃ ys, v = Vectorv ys ∧ LIST_REL (v_rel es) vs ys) ∧
    (∀ v i es e, v_rel es (Env e i) v ↔
      ∃ env', v_to_env_id v = some i ∧ lookup_env es i = some env' ∧ env_rel (v_rel es) e env') ∧
    (∀ v nm funs es env, v_rel es (Recclosure env funs nm) v ↔
      ∃ env'', v = Recclosure env'' funs nm ∧ env_rel (v_rel es) env env'') ∧
    (∀ x v nm es env, v_rel es (Closure env nm x) v ↔
      ∃ env'', v = Closure env'' nm x ∧ env_rel (v_rel es) env env'') := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro v l es
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .litv
  · intro vs v es cn
    constructor
    · intro h
      cases h with
      | conv e f => exact ⟨_,rfl,(orIdx _ _ _).mpr ⟨e,f⟩⟩
    · rintro ⟨ys,rfl,h⟩
      exact .conv ((orIdx _ _ _).mp h).1 ((orIdx _ _ _).mp h).2
  · intro v l es b
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .loc
  · intro vs v es
    constructor
    · intro h
      cases h with
      | vectorv e f => exact ⟨_,rfl,(orIdx _ _ _).mpr ⟨e,f⟩⟩
    · rintro ⟨ys,rfl,h⟩
      exact .vectorv ((orIdx _ _ _).mp h).1 ((orIdx _ _ _).mp h).2
  · intro v i es e
    constructor
    · intro h
      cases h with
      | env a b c d m f => exact ⟨_,a,b,c,d,m,fun n x y k => f n x y k.1 k.2⟩
    · rintro ⟨env,a,b,c,d,m,f⟩
      exact .env a b c d m (fun n x y h k => f n x y ⟨h,k⟩)
  · intro v nm funs es env
    constructor
    · intro h
      cases h with
      | recclosure c d m f => exact ⟨_,rfl,c,d,m,fun n x y k => f n x y k.1 k.2⟩
    · rintro ⟨env',rfl,c,d,m,f⟩
      exact .recclosure c d m (fun n x y h k => f n x y ⟨h,k⟩)
  · intro x v nm es env
    constructor
    · intro h
      cases h with
      | closure c d m f => exact ⟨_,rfl,c,d,m,fun n x y k => f n x y k.1 k.2⟩
    · rintro ⟨env',rfl,c,d,m,f⟩
      exact .closure c d m (fun n x y h k => f n x y ⟨h,k⟩)

/- HOL4: v_rel es (Boolv b) v = (v = Boolv b) -/
theorem v_rel_Boolv (es : eval_oracle_state) (b : Prop) (v : v) :
    v_rel es (Boolv b) v ↔ v = Boolv b := by
  have nil (cn) : v_rel es (Conv cn []) v ↔ v = Conv cn [] := by
    rw [v_rel_l_simps.2.1]
    constructor
    · rintro ⟨ys,e,r⟩
      cases ys <;> simp_all [LIST_REL]
    · intro h; exact ⟨[],h,True.intro⟩
  unfold Boolv; split <;> apply nil

/- HOL4: recorded_orac_wf compiler (orac : eval_oracle_fun) <=>
  (0 < FST (FST (orac 0)) ==>
    ?r. compiler (orac (FST (FST (orac 0)))) = SOME r /\
        FST (SND (orac 0)) = FST r) /\
  (!j. j < FST (FST (orac 0)) /\ 0 < j ==>
    ?r. compiler (orac j) = SOME r /\ FST (SND (orac (j + 1))) = FST r) -/
def recorded_orac_wf {α : Type} (compiler : compiler_args → Option (v × α)) (orac : eval_oracle_fun) : Prop :=
  (0 < (orac 0).1.1 → ∃ r, compiler (orac (orac 0).1.1) = some r ∧ (orac 0).2.1 = r.1) ∧
  ∀ j, j < (orac 0).1.1 ∧ 0 < j → ∃ r, compiler (orac j) = some r ∧ (orac (j + 1)).2.1 = r.1

/- HOL4: s_rel ci s s' <=>
  ? dec_s orac_s refs'. s' = s with <| refs := refs';
    eval_state := SOME (EvalOracle orac_s) |> /\
  LIST_REL (sv_rel (v_rel orac_s)) s.refs refs' /\
  s.eval_state = SOME (EvalDecs dec_s) /\
  orac_s.custom_do_eval = do_eval_record ci /\
  dec_s.compiler_state = (FST (SND (orac_s.oracle 0))) /\
  dec_s.decode_decs = OPTION_MAP ci.decs_compile o v_fun_abs ci.decs_dom ci.decs_v /\
  (!a b ds. dec_s.compiler (a,b,ci.decs_compile ds) = mk_compiler_fun_from_ci ci (a,b,ds)) /\
  (0 = FST (FST (orac_s.oracle 0)) ==>
    dec_s.compiler_state = ci.config_v ci.init_state) /\
  (0 < FST (FST (orac_s.oracle 0)) ==>
    FST (SND (orac_s.oracle 1)) = ci.config_v ci.init_state) /\
  dec_s.env_id_counter = (orac_s.generation,
        LENGTH (EL orac_s.generation orac_s.envs), LENGTH orac_s.envs) /\
  orac_s.generation < LENGTH orac_s.envs /\
  recorded_orac_wf (mk_compiler_fun_from_ci ci) orac_s.oracle -/
def s_rel {config φ : Type} (ci : compiler_instance config) (s s' : evalSem.state φ) : Prop :=
  ∃ (dec_s : eval_decs_state) (orac_s : eval_oracle_state) (refs' : store v),
    s' = { s with refs := refs', eval_state := some (EvalOracle orac_s) } ∧
    LIST_REL (sv_rel (v_rel orac_s)) s.refs refs' ∧
    s.eval_state = some (EvalDecs dec_s) ∧
    orac_s.custom_do_eval = do_eval_record ci ∧
    dec_s.compiler_state = (orac_s.oracle 0).2.1 ∧
    dec_s.decode_decs = OPTION_MAP ci.decs_compile ∘ v_fun_abs ci.decs_dom ci.decs_v ∧
    (∀ a b ds, dec_s.compiler (a, b, ci.decs_compile ds) = mk_compiler_fun_from_ci ci (a, b, ds)) ∧
    (0 = (orac_s.oracle 0).1.1 → dec_s.compiler_state = ci.config_v ci.init_state) ∧
    (0 < (orac_s.oracle 0).1.1 → (orac_s.oracle 1).2.1 = ci.config_v ci.init_state) ∧
    dec_s.env_id_counter =
      (orac_s.generation, LENGTH (EL orac_s.generation orac_s.envs), LENGTH orac_s.envs) ∧
    orac_s.generation < LENGTH orac_s.envs ∧
    recorded_orac_wf (mk_compiler_fun_from_ci ci) orac_s.oracle

/- HOL4: orac_s (SOME (EvalOracle es)) = es /\
  orac_s _ = ARB "not EvalOracle" -/
def orac_s : Option eval_state → eval_oracle_state
  | some (EvalOracle es) => es
  | _ => (ARB : string → eval_oracle_state) (lit "not EvalOracle")

/- HOL4: es_forward es es' <=>
  (LENGTH es.envs <= LENGTH es'.envs) /\
  (!env_id env. lookup_env es env_id = SOME env ==>
    lookup_env es' env_id = SOME env) -/
def es_forward (es es' : eval_oracle_state) : Prop :=
  LENGTH es.envs ≤ LENGTH es'.envs ∧
  ∀ env_id env, lookup_env es env_id = some env → lookup_env es' env_id = some env

/- HOL4: es_forward es es -/
theorem es_forward_refl (es : eval_oracle_state) : es_forward es es := by
  exact ⟨Nat.le_refl _,fun _ _ => id⟩

/- HOL4: es_forward es es' /\ es_forward es' es'' ==>
  es_forward es es'' -/
theorem es_forward_trans (es es' es'' : eval_oracle_state) :
    es_forward es es' ∧ es_forward es' es'' → es_forward es es'' := by
  rintro ⟨a,b⟩
  exact ⟨Nat.le_trans a.1 b.1,fun i e h => b.2 i e (a.2 i e h)⟩

/- HOL4: !x y. v_rel es x y ==> es_forward es es' ==> v_rel es' x y -/
theorem v_rel_forward (es es' : eval_oracle_state) :
    ∀ x y, v_rel es x y → es_forward es es' → v_rel es' x y := by
  intro x y h f
  induction h with
  | env a b c d m _ ih => exact .env a (f.2 _ _ b) c d m ih
  | vectorv e _ ih => exact .vectorv e ih
  | conv e _ ih => exact .conv e ih
  | closure c d m _ ih => exact .closure c d m ih
  | recclosure c d m _ ih => exact .recclosure c d m ih
  | litv => exact .litv
  | loc => exact .loc

/- HOL4: (v_rel es x y /\ es_forward es es' ==> v_rel es' x y) /\
  (LIST_REL (v_rel es) xs ys /\ es_forward es es' ==>
    LIST_REL (v_rel es') xs ys) /\
  (env_rel (v_rel es) env env' /\ es_forward es es' ==>
    env_rel (v_rel es') env env') /\
  (!xs ys. LIST_REL (sv_rel (v_rel es)) xs ys /\ es_forward es es' ==>
    LIST_REL (sv_rel (v_rel es')) xs ys) -/
theorem forward_rules (es es' : eval_oracle_state) (x y : v) (xs ys : List v) (env env' : sem_env v) :
    (v_rel es x y ∧ es_forward es es' → v_rel es' x y) ∧
    (LIST_REL (v_rel es) xs ys ∧ es_forward es es' → LIST_REL (v_rel es') xs ys) ∧
    (env_rel (v_rel es) env env' ∧ es_forward es es' → env_rel (v_rel es') env env') ∧
    (∀ xs ys, LIST_REL (sv_rel (v_rel es)) xs ys ∧ es_forward es es' →
      LIST_REL (sv_rel (v_rel es')) xs ys) := by
  have g (f : es_forward es es') := fun x y h => v_rel_forward es es' x y h f
  refine ⟨fun h => g h.2 _ _ h.1,fun h => orMono (g h.2) h.1,
    fun h => env_rel_mono_rel _ _ _ _ (g h.2) h.1,?_⟩
  rintro a b ⟨r,f⟩
  refine orMono ?_ r
  intro u w
  cases u <;> cases w <;> simp only [sv_rel] <;> intro h
  all_goals first | exact h | contradiction | exact g f _ _ h | exact orMono (g f) h | exact ⟨h.1,g f _ _ h.2⟩

/- HOL4: es_stack_forward es es' <=>
  es'.generation = es.generation /\
  (!j. j < es.generation ==> EL j es'.envs = EL j es.envs) -/
def es_stack_forward (es es' : eval_oracle_state) : Prop :=
  es'.generation = es.generation ∧ ∀ j, j < es.generation → EL j es'.envs = EL j es.envs

/- HOL4: es_stack_forward es es -/
theorem es_stack_forward_refl (es : eval_oracle_state) : es_stack_forward es es := by
  exact ⟨rfl,fun _ _ => rfl⟩

/- HOL4: es_stack_forward es1 es2 /\ es_stack_forward es2 es3 ==>
  es_stack_forward es1 es3 -/
theorem es_stack_forward_trans (es1 es2 es3 : eval_oracle_state) :
    es_stack_forward es1 es2 ∧ es_stack_forward es2 es3 → es_stack_forward es1 es3 := by
  rintro ⟨a,b⟩
  exact ⟨b.1.trans a.1,fun j h => (b.2 j (by rw [a.1]; exact h)).trans (a.2 j h)⟩

/- HOL4: LIST_REL (sv_rel R) refs refs' ==>
  OPTREL (sv_rel R) (store_lookup i refs) (store_lookup i refs') -/
theorem store_lookup_rel {α β : Type} (R : α → β → Prop) (refs : List (store_v α))
    (refs' : List (store_v β)) (i : Nat) :
    LIST_REL (sv_rel R) refs refs' →
    OPTREL (sv_rel R) (semanticPrimitives.store_lookup i refs)
      (semanticPrimitives.store_lookup i refs') := by
  intro r
  obtain ⟨e,f⟩ := (orIdx _ _ _).mp r
  unfold semanticPrimitives.store_lookup
  rw [← e]
  split
  · exact f _ ‹_›
  · trivial

/- HOL4: s_rel ^ci s t /\ j = i /\ es = orac_s t.eval_state ==>
  OPTREL (sv_rel (v_rel es)) (store_lookup i s.refs) (store_lookup j t.refs) -/
theorem s_rel_store_lookup {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ)
    (i j : Nat) (es : eval_oracle_state) :
    s_rel ci s t ∧ j = i ∧ es = orac_s t.eval_state →
    OPTREL (sv_rel (v_rel es)) (semanticPrimitives.store_lookup i s.refs)
      (semanticPrimitives.store_lookup j t.refs) := by
  rintro ⟨⟨d,o,refs,rfl,r,_⟩,rfl,rfl⟩
  exact store_lookup_rel _ _ _ _ r

/- HOL4: v_to_nat v = SOME n ==>
  v = nat_to_v n -/
theorem v_to_nat_SOME (v : v) (n : Nat) : v_to_nat v = some n → v = nat_to_v n := by
  unfold v_to_nat
  split
  · rename_i i
    split
    · rename_i hi
      rintro h
      cases h
      rw [nat_to_v,numNonneg i hi]
    · simp
  · simp

/- HOL4: v_to_env_id v = SOME id ==>
  v = Conv NONE [nat_to_v (FST id); nat_to_v (SND id)] -/
theorem v_to_env_id_SOME (v : v) (i : Nat × Nat) :
    v_to_env_id v = some i → v = Conv none [nat_to_v i.1, nat_to_v i.2] := by
  unfold v_to_env_id
  split
  · split
    · rename_i a b ha hb
      intro h
      cases h
      rw [v_to_nat_SOME _ _ ha,v_to_nat_SOME _ _ hb]
    · simp
  · simp

/- HOL4: match_result_rel nerr R mr1 mr2 <=> (case mr1 of
    | No_match => mr2 = No_match
    | Match_type_error => nerr \/ mr2 = Match_type_error
    | Match x => ?y. mr2 = Match y /\ R x y) -/
def match_result_rel {α β : Type} (nerr : Prop) (R : α → β → Prop) (mr1 : match_result α)
    (mr2 : match_result β) : Prop :=
  match mr1 with
  | .No_match => mr2 = .No_match
  | .Match_type_error => nerr ∨ mr2 = .Match_type_error
  | .Match x => ∃ y, mr2 = .Match y ∧ R x y

/- HOL4: s_rel ^ci s t /\ es = orac_s t.eval_state /\ env_rel (v_rel es) env env' ==>
  (!env_c s_refs p x binds y binds'.
  s_refs = s.refs /\ env_c = env.c /\
  v_rel es x y /\
  LIST_REL ((=) ### v_rel es) binds binds' ==>
  match_result_rel T (LIST_REL ((=) ### v_rel es))
    (pmatch env_c s_refs p x binds)
    (pmatch env'.c t.refs p y binds')
  ) /\
  (!env_c s_refs ps xs binds ys binds'.
  s_refs = s.refs /\ env_c = env.c /\
  LIST_REL (v_rel es) xs ys /\
  LIST_REL ((=) ### v_rel es) binds binds' ==>
  match_result_rel T (LIST_REL ((=) ### v_rel es))
    (pmatch_list env_c s_refs ps xs binds)
    (pmatch_list env'.c t.refs ps ys binds')
  ) -/
theorem pmatch {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ)
    (es : eval_oracle_state) (env env' : sem_env v) :
    s_rel ci s t ∧ es = orac_s t.eval_state ∧ env_rel (v_rel es) env env' →
    (∀ env_c s_refs p x binds y binds',
      s_refs = s.refs ∧ env_c = env.c ∧ v_rel es x y ∧ LIST_REL (RPROD Eq (v_rel es)) binds binds' →
      match_result_rel True (LIST_REL (RPROD Eq (v_rel es)))
        (semanticPrimitives.pmatch env_c s_refs p x binds)
        (semanticPrimitives.pmatch env'.c t.refs p y binds')) ∧
    (∀ env_c s_refs ps xs binds ys binds',
      s_refs = s.refs ∧ env_c = env.c ∧ LIST_REL (v_rel es) xs ys ∧
      LIST_REL (RPROD Eq (v_rel es)) binds binds' →
      match_result_rel True (LIST_REL (RPROD Eq (v_rel es)))
        (semanticPrimitives.pmatch_list env_c s_refs ps xs binds)
        (semanticPrimitives.pmatch_list env'.c t.refs ps ys binds')) := by
  rintro ⟨st,rfl,envR⟩
  let R := v_rel (orac_s t.eval_state)
  let B : List (varN × v) → List (varN × v) → Prop := LIST_REL (RPROD Eq R)
  let ok := match_result_rel True B
  let one := fun p => ∀ x y a b, R x y → B a b →
    ok (semanticPrimitives.pmatch env.c s.refs p x a) (semanticPrimitives.pmatch env.c t.refs p y b)
  have many (ps : List pat) (f : ∀ p ∈ ps, one p) (xs ys a b)
      (r : LIST_REL R xs ys) (k : B a b) :
      ok (semanticPrimitives.pmatch_list env.c s.refs ps xs a)
        (semanticPrimitives.pmatch_list env.c t.refs ps ys b) := by
    induction ps generalizing xs ys a b with
    | nil =>
      cases xs <;> cases ys <;> simp_all [LIST_REL,semanticPrimitives.pmatch_list,ok,match_result_rel]
    | cons p ps ih =>
      cases xs with
      | nil => simp [semanticPrimitives.pmatch_list,ok,match_result_rel]
      | cons x xs =>
        cases ys with
        | nil => simp [LIST_REL] at r
        | cons y ys =>
          have tail := ih (fun q m => f q (List.mem_cons_of_mem _ m)) xs ys
          have head := f p List.mem_cons_self x y a b r.1 k
          rw [semanticPrimitives.pmatch_list,semanticPrimitives.pmatch_list]
          cases ha : semanticPrimitives.pmatch env.c s.refs p x a <;> rw [ha] at head <;>
            cases hb : semanticPrimitives.pmatch env.c t.refs p y b <;> rw [hb] at head <;>
            simp [ok,match_result_rel] at head ⊢
          · have g := tail a b r.2 k
            cases u : semanticPrimitives.pmatch_list env.c s.refs ps xs a <;> rw [u] at g <;>
              cases w : semanticPrimitives.pmatch_list env.c t.refs ps ys b <;> rw [w] at g <;>
              simp_all [ok,match_result_rel]
          · simpa [ok,match_result_rel] using tail _ _ r.2 head
  have go (z : pat) : one z := by
    apply (_root_.measure sizeOf).wf.induction z
    intro p ih x y a b r k
    cases p with
    | Pany =>
      rw [semanticPrimitives.pmatch,semanticPrimitives.pmatch]
      exact ⟨b,rfl,k⟩
    | Pvar m =>
      rw [semanticPrimitives.pmatch,semanticPrimitives.pmatch]
      exact ⟨_,rfl,⟨rfl,r⟩,k⟩
    | Pas p m =>
      rw [semanticPrimitives.pmatch,semanticPrimitives.pmatch]
      exact ih p (by change sizeOf _ < sizeOf _; hol_decr) _ _ _ _ r ⟨⟨rfl,r⟩,k⟩
    | Ptannot p ty =>
      rw [semanticPrimitives.pmatch,semanticPrimitives.pmatch]
      exact ih p (by change sizeOf _ < sizeOf _; hol_decr) _ _ _ _ r k
    | Plit l =>
      cases x <;> try (simp [semanticPrimitives.pmatch,ok,match_result_rel]; done)
      rw [(v_rel_l_simps.1 _ _ _).mp r,semanticPrimitives.pmatch,semanticPrimitives.pmatch]
      repeat' split
      all_goals simp [ok,match_result_rel,k]
    | Pcon c ps =>
      cases x <;> try (simp [semanticPrimitives.pmatch,ok,match_result_rel]; done)
      rename_i d xs
      obtain ⟨ys,rfl,g⟩ := (v_rel_l_simps.2.1 _ _ _ _).mp r
      have l := ((orIdx _ _ _).mp g).1
      have t := many ps (fun q m => ih q (by change sizeOf _ < sizeOf _; hol_decr)) xs ys a b g k
      cases c <;> cases d <;> simp only [semanticPrimitives.pmatch,← l]
      all_goals repeat' split
      all_goals first | exact t | simp [ok,match_result_rel]
    | Pref p =>
      cases x <;> try (simp [semanticPrimitives.pmatch,ok,match_result_rel]; done)
      rename_i br n
      rw [(v_rel_l_simps.2.2.1 _ _ _ _).mp r,semanticPrimitives.pmatch,semanticPrimitives.pmatch]
      cases u : semanticPrimitives.store_lookup n s.refs with
      | none => simp [ok,match_result_rel]
      | some w =>
        cases w <;> try (simp [ok,match_result_rel]; done)
        have g := s_rel_store_lookup ci s t n n _ ⟨st,rfl,rfl⟩
        rw [u] at g
        cases h : semanticPrimitives.store_lookup n t.refs with
        | none => simp [h,OPTREL] at g
        | some w =>
          cases w <;> simp [h,OPTREL,sv_rel] at g
          exact ih p (by change sizeOf _ < sizeOf _; hol_decr) _ _ _ _ g k
  rw [← envR.1]
  constructor
  · rintro c refs p x a y b ⟨rfl,rfl,r,k⟩
    exact go _ _ _ _ _ r k
  · rintro c refs ps xs a ys b ⟨rfl,rfl,r,k⟩
    exact many ps (fun p _ => go p) _ _ _ _ r k

/- HOL4: pmatch env.c s.refs p x [] = res ∧
  s_rel ^ci s t ∧ env_rel (v_rel (orac_s t.eval_state)) env env' ∧
  v_rel (orac_s t.eval_state) x y ⇒
  match_result_rel T (LIST_REL ($= ### v_rel (orac_s t.eval_state)))
    res (pmatch env'.c t.refs p y []) -/
theorem pmatch_drule_form {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ)
    (env env' : sem_env v) (p : pat) (x y : v) (res : match_result (List (varN × v))) :
    semanticPrimitives.pmatch env.c s.refs p x [] = res ∧
    s_rel ci s t ∧ env_rel (v_rel (orac_s t.eval_state)) env env' ∧
    v_rel (orac_s t.eval_state) x y →
    match_result_rel True (LIST_REL (RPROD Eq (v_rel (orac_s t.eval_state))))
      res (semanticPrimitives.pmatch env'.c t.refs p y []) := by
  rintro ⟨rfl,h,e,r⟩
  exact (pmatch ci s t _ env env' ⟨h,rfl,e⟩).1 _ _ _ _ _ _ _ ⟨rfl,rfl,r,True.intro⟩

/- HOL4: can_pmatch_all env.c s.refs pats x /\
  s_rel ^ci s t /\
  env_rel (v_rel (orac_s t.eval_state)) env env' /\
  v_rel (orac_s t.eval_state) x y ==>
  can_pmatch_all env'.c t.refs pats y -/
theorem can_pmatch_all {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ)
    (env env' : sem_env v) (pats : List pat) (x y : v) :
    semanticPrimitives.can_pmatch_all env.c s.refs pats x ∧
    s_rel ci s t ∧
    env_rel (v_rel (orac_s t.eval_state)) env env' ∧
    v_rel (orac_s t.eval_state) x y →
    semanticPrimitives.can_pmatch_all env'.c t.refs pats y := by
  rintro ⟨ok,h,e,r⟩
  induction pats with
  | nil => trivial
  | cons p ps ih =>
    rw [semanticPrimitives.can_pmatch_all] at ok ⊢
    split at ok <;> try contradiction
    rw [if_neg]
    · exact ih ok
    · have g := pmatch_drule_form ci s t env env' p x y _ ⟨rfl,h,e,r⟩
      unfold match_result_rel at g
      split at g
      · rw [g]; simp
      · contradiction
      · obtain ⟨a,ha,_⟩ := g; rw [ha]; simp

/- HOL4: 0 <= i /\ 0 <= j ==> (Num i = Num j) = (i = j) -/
theorem Num_11 (i j : Int) : 0 ≤ i ∧ 0 ≤ j → (Num i = Num j ↔ i = j) := by
  rintro ⟨hi,hj⟩
  have := numNonneg i hi
  have := numNonneg j hj
  omega

/- HOL4: (!x y x' y' n.
    do_compare x y = Cmp_val n ∧ v_rel es x x' ∧ v_rel es y y' ⇒
    do_compare x' y' = Cmp_val n) ∧
  (!xs ys xs' ys' n.
    do_compare_list xs ys = Cmp_val n ∧
    LIST_REL (v_rel es) xs xs' ∧ LIST_REL (v_rel es) ys ys' ⇒
    do_compare_list xs' ys' = Cmp_val n) -/
theorem do_compare (es : eval_oracle_state) :
    (∀ x y x' y' n,
      semanticPrimitives.do_compare x y = Cmp_val n ∧ v_rel es x x' ∧ v_rel es y y' →
      semanticPrimitives.do_compare x' y' = Cmp_val n) ∧
    (∀ xs ys xs' ys' n,
      semanticPrimitives.do_compare_list xs ys = Cmp_val n ∧
      LIST_REL (v_rel es) xs xs' ∧ LIST_REL (v_rel es) ys ys' →
      semanticPrimitives.do_compare_list xs' ys' = Cmp_val n) := by
  let P := fun (x x' : v) => ∀ y y' n, v_rel es y y' →
    semanticPrimitives.do_compare x y = Cmp_val n → semanticPrimitives.do_compare x' y' = Cmp_val n
  have many {xs xs' : List v} (f : LIST_REL P xs xs') (ys ys' : List v) (n : Int)
      (g : LIST_REL (v_rel es) ys ys') (h : semanticPrimitives.do_compare_list xs ys = Cmp_val n) :
      semanticPrimitives.do_compare_list xs' ys' = Cmp_val n := by
    induction xs generalizing xs' ys ys' with
    | nil =>
      cases xs' <;> cases ys <;> cases ys' <;> simp_all [LIST_REL,semanticPrimitives.do_compare_list]
    | cons a xs ih =>
      cases xs' with
      | nil => simp [LIST_REL] at f
      | cons a' xs' =>
        cases ys with
        | nil => cases ys' <;> simp_all [LIST_REL,semanticPrimitives.do_compare_list]
        | cons b ys =>
          cases ys' with
          | nil => simp [LIST_REL] at g
          | cons b' ys' =>
            rw [semanticPrimitives.do_compare_list] at h ⊢
            split at h <;> try contradiction
            rename_i m eq
            rw [f.1 b b' m g.1 eq]
            split at h
            · simpa [‹m = 0›] using ih f.2 _ _ g.2 h
            · simpa [‹m ≠ 0›] using h
  have nilEq {xs ys : List v} (l : LENGTH xs = LENGTH ys) : NULL xs = NULL ys := by
    cases xs <;> cases ys <;> simp_all [LENGTH,NULL]
  have envs (a b c d : Nat) :
      semanticPrimitives.do_compare (Conv none [nat_to_v a,nat_to_v b])
        (Conv none [nat_to_v c,nat_to_v d]) =
        Cmp_val (if a = c then compare_int b d else compare_int a c) := by
    simp [semanticPrimitives.do_compare,semanticPrimitives.do_compare_list,ctor_same_type,
      nat_to_v,compare_lit,compare_int,LENGTH]
    repeat' split
    all_goals first | rfl | omega
  have go (x x' : v) (r : v_rel es x x') : P x x' := by
    induction r with
    | conv l _ ih | vectorv l _ ih =>
      have sub := (orIdx P _ _).mpr ⟨l,ih⟩
      intro y y' n k h
      cases k <;> try (simp [semanticPrimitives.do_compare] at h; done)
      all_goals
        rename_i len g
        have rel := (orIdx (v_rel es) _ _).mpr ⟨len,g⟩
        rw [semanticPrimitives.do_compare] at h ⊢
        rw [l,len] at h
        try rw [nilEq l,nilEq len] at h
        repeat' (split at h <;> first | rw [if_pos (by assumption)] | rw [if_neg (by assumption)])
        all_goals first | contradiction | exact h | exact many sub _ _ _ rel h
    | @env e e' i x a _ _ _ _ _ _ =>
      intro y y' n k h
      rw [v_to_env_id_SOME _ _ a]
      cases i
      cases k <;> try (simp [semanticPrimitives.do_compare] at h; done)
      rename_i j _ _ _ _ _ b
      cases j
      rw [v_to_env_id_SOME _ _ b,envs]
      exact h
    | _ =>
      intro y y' n k h
      cases k <;> first | exact h | (simp [semanticPrimitives.do_compare] at h)
  exact ⟨fun x y u w n h => go _ _ h.2.1 _ _ _ h.2.2 h.1,
    fun xs ys us ws n h => many (orMono go h.2.1) _ _ _ h.2.2 h.1⟩

/- HOL4: (! x y x' y' b. do_eq x y = Eq_val b /\
  v_rel es x x' /\
  v_rel es y y' ==>
  do_eq x' y' = Eq_val b) /\
  (! xs ys xs' ys' b. do_eq_list xs ys = Eq_val b /\
  LIST_REL (v_rel es) xs xs' /\
  LIST_REL (v_rel es) ys ys' ==>
  do_eq_list xs' ys' = Eq_val b) -/
theorem do_eq (es : eval_oracle_state) :
    (∀ x y x' y' b,
      semanticPrimitives.do_eq x y = Eq_val b ∧ v_rel es x x' ∧ v_rel es y y' →
      semanticPrimitives.do_eq x' y' = Eq_val b) ∧
    (∀ xs ys xs' ys' b,
      semanticPrimitives.do_eq_list xs ys = Eq_val b ∧
      LIST_REL (v_rel es) xs xs' ∧ LIST_REL (v_rel es) ys ys' →
      semanticPrimitives.do_eq_list xs' ys' = Eq_val b) := by
  constructor
  · rintro x y x' y' b ⟨h,g,k⟩
    rw [← do_compare_eq.1] at h ⊢
    cases e : semanticPrimitives.do_compare x y <;> rw [e] at h <;> try contradiction
    rw [(do_compare es).1 _ _ _ _ _ ⟨e,g,k⟩]
    exact h
  · rintro x y x' y' b ⟨h,g,k⟩
    rw [← do_compare_eq.2] at h ⊢
    cases e : semanticPrimitives.do_compare_list x y <;> rw [e] at h <;> try contradiction
    rw [(do_compare es).2 _ _ _ _ _ ⟨e,g,k⟩]
    exact h

/- HOL4: store_assign lnum sv refs = SOME refs2 /\
  LIST_REL (sv_rel R) refs refs3 /\
  sv_rel R sv sv' ==>
  ?refs4.
  LIST_REL (sv_rel R) refs2 refs4 /\
  store_assign lnum sv' refs3 = SOME refs4 -/
theorem store_assign {α β : Type} (R : α → β → Prop) (lnum : Nat) (sv : store_v α) (sv' : store_v β)
    (refs refs2 : List (store_v α)) (refs3 : List (store_v β)) :
    semanticPrimitives.store_assign lnum sv refs = some refs2 ∧
    LIST_REL (sv_rel R) refs refs3 ∧
    sv_rel R sv sv' →
    ∃ refs4, LIST_REL (sv_rel R) refs2 refs4 ∧
      semanticPrimitives.store_assign lnum sv' refs3 = some refs4 := by
  rintro ⟨h,r,g⟩
  obtain ⟨t,e,p⟩ := (Aux.store_assign_rel R refs refs3 sv sv' lnum r g).2.1 _ h
  exact ⟨t,p,e⟩

/- HOL4: LIST_REL (sv_rel R) refs refs' /\
  store_lookup n refs = SOME sv ==>
  ?sv'. sv_rel R sv sv' /\
  store_lookup n refs' = SOME sv' -/
theorem store_lookup {α β : Type} (R : α → β → Prop) (n : Nat) (sv : store_v α)
    (refs : List (store_v α)) (refs' : List (store_v β)) :
    LIST_REL (sv_rel R) refs refs' ∧ semanticPrimitives.store_lookup n refs = some sv →
    ∃ sv', sv_rel R sv sv' ∧ semanticPrimitives.store_lookup n refs' = some sv' := by
  rintro ⟨r,h⟩
  have g := store_lookup_rel R refs refs' n r
  rw [h] at g
  cases e : semanticPrimitives.store_lookup n refs' with
  | none => rw [e] at g; exact False.elim g
  | some w => rw [e] at g; exact ⟨w,g,rfl⟩

/- HOL4: !xs ys. v_rel es (list_to_v xs) (list_to_v ys)
  <=>
  LIST_REL (v_rel es) xs ys -/
theorem v_rel_list_to_v (es : eval_oracle_state) :
    ∀ xs ys, v_rel es (list_to_v xs) (list_to_v ys) ↔ LIST_REL (v_rel es) xs ys := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [list_to_v,v_rel_l_simps.2.1,LIST_REL]
  | cons x xs ih =>
    intro ys
    cases ys <;> simp [list_to_v,v_rel_l_simps.2.1,LIST_REL,ih]

/- HOL4: ! x y xs. v_to_list x = SOME xs /\
  v_rel es x y ==>
  ?ys. v_to_list y = SOME ys /\
  LIST_REL (v_rel es) xs ys -/
theorem v_to_list (es : eval_oracle_state) :
    ∀ x y xs, semanticPrimitives.v_to_list x = some xs ∧ v_rel es x y →
      ∃ ys, semanticPrimitives.v_to_list y = some ys ∧ LIST_REL (v_rel es) xs ys := by
  intro x
  induction x using semanticPrimitives.v_to_list.induct with
  | case1 =>
    rintro y xs ⟨h,k⟩
    obtain ⟨ys,rfl,r⟩ := (v_rel_l_simps.2.1 _ _ _ _).mp k
    cases ys <;> simp [LIST_REL] at r
    simp [semanticPrimitives.v_to_list] at h
    subst xs
    exact ⟨[],by simp [semanticPrimitives.v_to_list],True.intro⟩
  | case4 a b vs e ih =>
    rintro y xs ⟨h,k⟩
    obtain ⟨ys,rfl,r⟩ := (v_rel_l_simps.2.1 _ _ _ _).mp k
    rcases ys with _|⟨u,_|⟨w,_|⟨z,zs⟩⟩⟩ <;> simp [LIST_REL] at r
    simp [semanticPrimitives.v_to_list,e] at h
    subst xs
    obtain ⟨ys,g,t⟩ := ih _ _ ⟨e,r.2⟩
    exact ⟨u::ys,by simp [semanticPrimitives.v_to_list,g],r.1,t⟩
  | _ => intros; simp_all [semanticPrimitives.v_to_list]

/- HOL4: ! x y xs. v_to_char_list x = SOME xs /\
  v_rel es x y ==>
  v_to_char_list y = SOME xs -/
theorem v_to_char_list (es : eval_oracle_state) :
    ∀ x y xs, semanticPrimitives.v_to_char_list x = some xs ∧ v_rel es x y →
      semanticPrimitives.v_to_char_list y = some xs := by
  intro x
  induction x using semanticPrimitives.v_to_char_list.induct with
  | case1 =>
    rintro y xs ⟨h,k⟩
    obtain ⟨ys,rfl,r⟩ := (v_rel_l_simps.2.1 _ _ _ _).mp k
    cases ys <;> simp [LIST_REL] at r
    exact h
  | case4 c a cs e ih =>
    rintro y xs ⟨h,k⟩
    obtain ⟨ys,rfl,r⟩ := (v_rel_l_simps.2.1 _ _ _ _).mp k
    rcases ys with _|⟨u,_|⟨w,_|⟨z,zs⟩⟩⟩ <;> simp [LIST_REL,v_rel_l_simps.1] at r
    obtain ⟨rfl,r⟩ := r
    have k := ih _ _ ⟨e,r⟩
    simpa [semanticPrimitives.v_to_char_list,e,k] using h
  | _ => intros; simp_all [semanticPrimitives.v_to_char_list]

/- HOL4: !xs ys s. vs_to_string xs = SOME s /\
  LIST_REL (v_rel es) xs ys ==>
  vs_to_string ys = SOME s -/
theorem vs_to_string (es : eval_oracle_state) :
    ∀ xs ys s, semanticPrimitives.vs_to_string xs = some s ∧ LIST_REL (v_rel es) xs ys →
      semanticPrimitives.vs_to_string ys = some s := by
  intro xs
  induction xs using semanticPrimitives.vs_to_string.induct with
  | case1 => intro ys; cases ys <;> simp [LIST_REL]
  | case3 x xs s e ih =>
    rintro ys w ⟨h,r⟩
    cases ys with
    | nil => simp [LIST_REL] at r
    | cons y ys =>
      have g := ih ys s ⟨e,r.2⟩
      rw [(v_rel_l_simps.1 _ _ _).mp r.1]
      simpa [semanticPrimitives.vs_to_string,g,e] using h
  | _ => intros; simp_all [semanticPrimitives.vs_to_string]

/- HOL4: (∀v rv R. sv_rel R (Refv rv) v ⇔ ∃v2. v = Refv v2 ∧ R rv v2) ∧
  (∀xs v R. sv_rel R (W8array xs) v ⇔ v = W8array xs) ∧
  ∀vs v R. sv_rel R (Varray vs) v ⇔ ∃vs2. v = Varray vs2 ∧ LIST_REL R vs vs2 -/
theorem sv_rel_l_cases {α β : Type} :
    (∀ (v : store_v β) (rv : α) (R : α → β → Prop),
      sv_rel R (Refv rv) v ↔ ∃ v2, v = Refv v2 ∧ R rv v2) ∧
    (∀ (xs : List word8) (v : store_v β) (R : α → β → Prop),
      sv_rel R (W8array xs) v ↔ v = W8array xs) ∧
    (∀ (vs : List α) (v : store_v β) (R : α → β → Prop),
      sv_rel R (Varray vs) v ↔ ∃ vs2, v = Varray vs2 ∧ LIST_REL R vs vs2) := by
  refine ⟨?_,?_,?_⟩
  · intro v rv R; cases v <;> simp [sv_rel]
  · intro xs v R; cases v <;> simp [sv_rel,eq_comm]
  · intro vs v R; cases v <;> simp [sv_rel]

/- HOL4: v_rel x v1 v2 ⇒
  (check_type ty v1 = check_type ty v2) ∧
  (dest_Litv v1 = dest_Litv v2) -/
theorem v_rel_check_type (x : eval_oracle_state) (v1 v2 : v) (ty : prim_type) :
    v_rel x v1 v2 →
    (check_type ty v1 ↔ check_type ty v2) ∧ dest_Litv v1 = dest_Litv v2 := by
  intro r
  have other (a b : v) (ha : ∀ l, a ≠ Litv l) (hb : ∀ l, b ≠ Litv l)
      (ht : a = Boolv True ↔ b = Boolv True) (hf : a = Boolv False ↔ b = Boolv False) :
      check_type ty a ↔ check_type ty b := by
    cases ty <;> simp [check_type,ha,hb,ht,hf]
    rename_i w
    cases w <;> simp [check_type,ha,hb]
  cases r with
  | env e _ _ _ _ _ =>
    rw [v_to_env_id_SOME _ _ e]
    exact ⟨other _ _ (by simp) (by simp) (by simp [Boolv]) (by simp [Boolv]),rfl⟩
  | conv e _ =>
    simp only [LENGTH] at e
    have eq : ∀ {α : Type} (xs ys : List α), xs.length = ys.length → (xs = [] ↔ ys = []) := by
      intro α xs ys h
      cases xs <;> cases ys <;> simp_all
    refine ⟨other _ _ (by simp) (by simp) ?_ ?_,rfl⟩ <;> simp [Boolv,eq _ _ e]
  | _ => first | exact ⟨Iff.rfl,rfl⟩ | exact ⟨other _ _ (by simp) (by simp) (by simp [Boolv]) (by simp [Boolv]),rfl⟩

/- HOL4: LIST_REL (v_rel x) vs1 vs2 ⇒
  (EVERY (check_type ty) vs1 ⇔ EVERY (check_type ty) vs2) -/
theorem LIST_REL_v_rel_check_type (x : eval_oracle_state) (vs1 vs2 : List v) (ty : prim_type) :
    LIST_REL (v_rel x) vs1 vs2 →
    (EVERY (check_type ty) vs1 ↔ EVERY (check_type ty) vs2) := by
  intro h
  induction vs1 generalizing vs2 with
  | nil => cases vs2 <;> simp_all [LIST_REL,EVERY]
  | cons v vs ih =>
    cases vs2 with
    | nil => simp [LIST_REL] at h
    | cons w ws => exact and_congr (v_rel_check_type x v w ty h.1).1 (ih _ h.2)

/- HOL4: LIST_REL (sv_rel (v_rel es)) refs refs' /\
  v_rel es v v' /\
  index_witness_length refs v = SOME n
  ==>
  index_witness_length refs' v' = SOME n -/
theorem index_witness_length_rel (es : eval_oracle_state) (refs refs' : List (store_v v)) (v1 v1' : v)
    (n : Nat) :
    LIST_REL (sv_rel (v_rel es)) refs refs' ∧ v_rel es v1 v1' ∧
    index_witness_length refs v1 = some n →
    index_witness_length refs' v1' = some n := by
  rintro ⟨r,rel,h⟩
  cases rel with
  | vectorv e _ => simpa [index_witness_length,e] using h
  | litv =>
    rename_i l
    cases l <;> simp_all [index_witness_length]
  | loc =>
    rename_i b i
    rw [index_witness_length] at h ⊢
    split at h
    · rename_i vs e
      obtain ⟨w,hw,ew⟩ := store_lookup _ _ _ _ _ ⟨r,e⟩
      obtain ⟨ys,rfl,g⟩ := (sv_rel_l_cases.2.2 _ _ _).mp hw
      rw [ew]
      simpa only [((orIdx _ _ _).mp g).1] using h
    · rename_i ws e
      obtain ⟨w,hw,ew⟩ := store_lookup _ _ _ _ _ ⟨r,e⟩
      rw [(sv_rel_l_cases.2.1 _ _ _).mp hw] at ew
      rw [ew]; exact h
    · contradiction
  | _ => simp [index_witness_length] at h

/- HOL4: LIST_REL (sv_rel (v_rel es)) refs refs' /\
  LIST_REL (v_rel es) witnesses1 witnesses2 /\
  unsafe_index_bound refs witnesses1 = SOME bound
  ==>
  unsafe_index_bound refs' witnesses2 = SOME bound -/
theorem unsafe_index_bound_rel (es : eval_oracle_state) (refs refs' : List (store_v v))
    (witnesses1 witnesses2 : List v) (bound : Option Nat) :
    LIST_REL (sv_rel (v_rel es)) refs refs' ∧ LIST_REL (v_rel es) witnesses1 witnesses2 ∧
    unsafe_index_bound refs witnesses1 = some bound →
    unsafe_index_bound refs' witnesses2 = some bound := by
  rintro ⟨r,ls,h⟩
  rcases witnesses1 with _|⟨a,_|⟨b,bs⟩⟩ <;>
    rcases witnesses2 with _|⟨x,_|⟨y,ys⟩⟩ <;>
    simp [unsafe_index_bound,LIST_REL] at h ls ⊢
  · exact h
  · cases e : index_witness_length refs a with
    | none => simp [e,OPTION_MAP] at h
    | some n =>
      rw [index_witness_length_rel es _ _ _ _ n ⟨r,ls,e⟩]
      rw [e] at h
      exact h

/- HOL4: LIST_REL (sv_rel (v_rel es)) refs refs' /\
  LIST_REL (v_rel es) vs vs' /\
  do_unsafe_index_arith refs a vs = SOME result
  ==>
  do_unsafe_index_arith refs' a vs' = SOME result -/
theorem do_unsafe_index_arith_rel (es : eval_oracle_state) (refs refs' : List (store_v v))
    (vs vs' : List v) (a : arith) (result : Sum v v) :
    LIST_REL (sv_rel (v_rel es)) refs refs' ∧ LIST_REL (v_rel es) vs vs' ∧
    do_unsafe_index_arith refs a vs = some result →
    do_unsafe_index_arith refs' a vs' = some result := by
  rintro ⟨refsRel,rel,h⟩
  unfold do_unsafe_index_arith at h
  split at h
  · rename_i i j ws
    rcases vs' with _|⟨u,_|⟨w,ws'⟩⟩
    · simp [LIST_REL] at rel
    · simp [LIST_REL] at rel
    simp only [LIST_REL,v_rel_l_simps.1] at rel
    obtain ⟨rfl,rfl,r⟩ := rel
    cases h1 : unsafe_index_bound refs ws with
    | none => simp [h1] at h
    | some b =>
      have e := unsafe_index_bound_rel _ _ _ _ _ _ ⟨refsRel,r,h1⟩
      simpa only [do_unsafe_index_arith,e,h1] using h
  · contradiction

/- HOL4: LIST_REL (sv_rel (v_rel es)) refs refs' /\
  LIST_REL (v_rel es) vs vs' /\
  do_unsafe_index_test refs test vs = SOME result
  ==>
  do_unsafe_index_test refs' test vs' = SOME result -/
theorem do_unsafe_index_test_rel (es : eval_oracle_state) (refs refs' : List (store_v v))
    (vs vs' : List v) (tst : test) (result : Prop) :
    LIST_REL (sv_rel (v_rel es)) refs refs' ∧ LIST_REL (v_rel es) vs vs' ∧
    do_unsafe_index_test refs tst vs = some result →
    do_unsafe_index_test refs' tst vs' = some result := by
  rintro ⟨refsRel,rel,h⟩
  unfold do_unsafe_index_test at h
  split at h
  · rename_i i j ws
    rcases vs' with _|⟨u,_|⟨w,ws'⟩⟩
    · simp [LIST_REL] at rel
    · simp [LIST_REL] at rel
    simp only [LIST_REL,v_rel_l_simps.1] at rel
    obtain ⟨rfl,rfl,r⟩ := rel
    cases h1 : unsafe_index_bound refs ws with
    | none => simp [h1] at h
    | some b =>
      have e := unsafe_index_bound_rel _ _ _ _ _ _ ⟨refsRel,r,h1⟩
      simpa only [do_unsafe_index_test,e,h1] using h
  · contradiction

/- HOL4: do_app (s.refs, s.ffi) op (REVERSE xs) = SOME ((refs, ffi), r) /\
  s_rel ^ci s t /\
  LIST_REL (v_rel (orac_s t.eval_state)) xs ys /\
  r <> Rerr (Rabort Rtype_error)
  ==>
  ? ref1 refs' r' es.
    es = orac_s t.eval_state /\
    do_app (t.refs, t.ffi) op (REVERSE ys) = SOME ((refs', ffi), r') /\
    LIST_REL (sv_rel (v_rel es)) refs refs' /\
    result_rel (v_rel es) (v_rel es) r r'

The unused bound variable `ref1` has a type variable of its own in HOL4. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
theorem do_app_sim {φ β config : Type} [Nonempty β] (ci : compiler_instance config)
    (s t : evalSem.state φ) (o' : op) (xs ys : List v) (refs : List (store_v v)) (ffi : ffi.ffi_state φ)
    (r : result v v) :
    do_app (s.refs, s.ffi) o' (REVERSE xs) = some ((refs, ffi), r) ∧
    s_rel ci s t ∧
    LIST_REL (v_rel (orac_s t.eval_state)) xs ys ∧
    r ≠ Rerr (Rabort Rtype_error) →
    ∃ (_ref1 : β) (refs' : List (store_v v)) (r' : result v v) (es : eval_oracle_state),
      es = orac_s t.eval_state ∧
      do_app (t.refs, t.ffi) o' (REVERSE ys) = some ((refs', ffi), r') ∧
      LIST_REL (sv_rel (v_rel es)) refs refs' ∧
      semanticPrimitivesProps.result_rel (v_rel es) (v_rel es) r r' := by
  rintro ⟨ev,⟨d,o,rs,rfl,rel,_⟩,vals,_⟩
  change LIST_REL (v_rel o) xs ys at vals
  have rev : LIST_REL (v_rel o) (REVERSE xs) (REVERSE ys) := by
    clear ev
    induction xs generalizing ys with
    | nil => cases ys <;> first | trivial | contradiction
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [REVERSE,List.reverse_cons]
        exact Aux.relatedAppend (u := [x]) (w := [y]) ⟨vals.1,trivial⟩ (ih _ vals.2)
  suffices ∃ rs' r', do_app (rs,s.ffi) o' (REVERSE ys) = some ((rs',ffi),r') ∧
      LIST_REL (sv_rel (v_rel o)) refs rs' ∧ semanticPrimitivesProps.result_rel (v_rel o) (v_rel o) r r' by
    obtain ⟨rs',r',h⟩ := this
    exact ⟨Classical.ofNonempty,rs',r',o,rfl,h⟩
  clear vals
  generalize REVERSE xs = args at ev rev
  generalize REVERSE ys = args' at rev ⊢
  have nullary (st) : v_rel o (Conv st []) (Conv st []) := .conv rfl (by simp [LENGTH])
  have bool (b) : v_rel o (Boolv b) (Boolv b) := (v_rel_Boolv ..).mpr rfl
  have len := ((orIdx _ _ _).mp rel).1
  have checked {ty x} (h : check_type ty x) :
      v_rel o x x ∧ ∀ y, v_rel o x y → y = x := by
    cases ty <;> simp only [check_type] at h
    all_goals try (rename_i w; cases w <;> simp only [check_type] at h)
    all_goals first
      | (obtain ⟨z,rfl⟩ := h; exact ⟨.litv,fun _ k => (v_rel_l_simps.1 ..).mp k⟩)
      | (rcases h with rfl|rfl <;> exact ⟨bool _,fun _ k => (v_rel_Boolv ..).mp k⟩)
  have bytes {n ws} (h : semanticPrimitives.store_lookup n s.refs = some (W8array ws)) :
      semanticPrimitives.store_lookup n rs = some (W8array ws) := by
    obtain ⟨v,k,g⟩ := store_lookup _ _ _ _ _ ⟨rel,h⟩
    cases v <;> simp only [sv_rel] at k <;> try contradiction
    cases k; exact g
  have array {n vs} (h : semanticPrimitives.store_lookup n s.refs = some (Varray vs)) :
      ∃ ys, semanticPrimitives.store_lookup n rs = some (Varray ys) ∧ LIST_REL (v_rel o) vs ys := by
    obtain ⟨v,k,g⟩ := store_lookup _ _ _ _ _ ⟨rel,h⟩
    cases v <;> simp only [sv_rel] at k <;> try contradiction
    exact ⟨_,g,k⟩
  have byteWrite {n ws sr} (h : semanticPrimitives.store_assign n (W8array ws) s.refs = some sr) :=
    store_assign (v_rel o) n (W8array ws) (W8array ws) _ _ _ ⟨h,rel,rfl⟩
  have alloc {x y} (h : sv_rel (v_rel o) x y) :
      LIST_REL (sv_rel (v_rel o)) (s.refs ++ [x]) (rs ++ [y]) :=
    Aux.relatedAppend (u := [x]) (w := [y]) ⟨h,trivial⟩ rel
  cases o'
  case ListAppend =>
    obtain ⟨a0,a1,a2,a3,_,rfl,shape⟩ := (Aux.caseListAppend _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i as bs a b
    obtain ⟨us,u,gu⟩ := v_to_list _ _ _ _ ⟨a,h0⟩
    obtain ⟨vs,v,gv⟩ := v_to_list _ _ _ _ ⟨b,h1⟩
    rw [u,v]
    cases ev
    exact ⟨_,_,rfl,rel,(v_rel_list_to_v ..).mpr (Aux.relatedAppend gv gu)⟩
  case Equality =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.caseEquality _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i b e
    rw [(do_eq o).1 _ _ _ _ _ ⟨e,h0,h1⟩]
    cases ev
    exact ⟨_,_,rfl,rel,bool _⟩
  case PolyCompare =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.casePolyCompare _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i n e
    rw [(do_compare o).1 _ _ _ _ _ ⟨e,h0,h1⟩]
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Opassign =>
    obtain ⟨a0,a1,a2,a3,_,rfl,shape⟩ := (Aux.caseOpassign _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i sr e
    obtain ⟨rs',lr,a⟩ := store_assign _ _ _ (Refv y1) _ _ _ ⟨e,rel,h1⟩
    cases ev
    rw [a]
    exact ⟨_,_,rfl,lr,nullary _⟩
  case Opref =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.caseOpref _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    cases ev
    rw [store_alloc,← len]
    exact ⟨_,_,rfl,alloc h0,v_rel.loc⟩
  case Opderef =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.caseOpderef _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i z a
    obtain ⟨u,ru,e⟩ := store_lookup _ _ _ _ _ ⟨rel,a⟩
    cases u <;> simp only [sv_rel] at ru <;> try contradiction
    rw [e]
    cases ev
    exact ⟨_,_,rfl,rel,ru⟩
  case Aw8alloc =>
    obtain ⟨rest,a1,a2,_,rfl,shape⟩ := (Aux.caseAw8alloc _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    simp only [store_alloc,← len]
    exact ⟨_,_,rfl,alloc rfl,v_rel.loc⟩
  case Aw8sub =>
    obtain ⟨a0,a1,rest,a3,_,rfl,shape⟩ := (Aux.caseAw8sub _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Aw8sub_unsafe =>
    obtain ⟨a0,a1,rest,a3,_,rfl,shape⟩ := (Aux.caseAw8sub_unsafe _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Aw8ScanEq =>
    obtain ⟨a0,a1,a2,a3,a4,a5,_,rfl,shape⟩ := (Aux.caseAw8ScanEq _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain ⟨y3,_,rfl,h3,tail3⟩ := Aux.consRelated tail2
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h3
    obtain rfl := Aux.nilRelated tail3
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Aw8ScanNeq =>
    obtain ⟨a0,a1,a2,a3,a4,a5,_,rfl,shape⟩ := (Aux.caseAw8ScanNeq _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain ⟨y3,_,rfl,h3,tail3⟩ := Aux.consRelated tail2
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h3
    obtain rfl := Aux.nilRelated tail3
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Aw8length =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.caseAw8length _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Aw8update =>
    obtain ⟨a0,a1,rest,a3,a4,_,rfl,shape⟩ := (Aux.caseAw8update _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e⟩ := byteWrite write
    cases ev
    rw [e]
    exact ⟨_,_,rfl,lr,nullary _⟩
  case Aw8update_unsafe =>
    obtain ⟨a0,a1,rest,a3,a4,_,rfl,shape⟩ := (Aux.caseAw8update_unsafe _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e⟩ := byteWrite write
    cases ev
    rw [e]
    exact ⟨_,_,rfl,lr,nullary _⟩
  case Aw8subBit =>
    obtain ⟨a0,a1,a2,a3,_,rfl,shape⟩ := (Aux.caseAw8subBit _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,bool _⟩
  case Aw8updateBit =>
    obtain ⟨a0,a1,a2,a3,rest,_,rfl,shape⟩ := (Aux.caseAw8updateBit _ _ _ _ _).mp ev
    have empty : rest = [] := by grind
    subst rest
    cases a2 <;> try contradiction
    rename_i lit
    cases lit <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> try contradiction
    rename_i cond
    have hb : y2 = a3 := (checked (ty := BoolT) (x := a3) (not_not.mp cond)).2 _ h2
    subst y2
    simp only [cond,↓reduceIte]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e⟩ := byteWrite write
    cases ev
    rw [e]
    exact ⟨_,_,rfl,lr,nullary _⟩
  case Aw8subBit_unsafe =>
    obtain ⟨a0,a1,a2,a3,_,rfl,shape⟩ := (Aux.caseAw8subBit_unsafe _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,bool _⟩
  case Aw8updateBit_unsafe =>
    obtain ⟨a0,a1,a2,a3,a4,a5,_,rfl,shape⟩ := (Aux.caseAw8updateBit_unsafe _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> try contradiction
    rename_i cond
    have hb : y2 = a2 := (checked (ty := BoolT) (x := a2) cond.2.2).2 _ h2
    subst y2
    simp only [cond,↓reduceIte]
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e⟩ := byteWrite write
    cases ev
    rw [e]
    exact ⟨_,_,rfl,lr,nullary _⟩
  case CopyStrStr =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.caseCopyStrStr _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> rename_i eq <;> cases ev
    · exact ⟨_,_,rfl,rel,nullary _⟩
    · exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case CopyStrAw8 =>
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,_,rfl,shape⟩ := (Aux.caseCopyStrAw8 _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain ⟨y3,_,rfl,h3,tail3⟩ := Aux.consRelated tail2
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h3
    obtain ⟨y4,_,rfl,h4,tail4⟩ := Aux.consRelated tail3
    obtain rfl := (v_rel_l_simps.1 ..).mp h4
    obtain rfl := Aux.nilRelated tail4
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i cp <;> try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e⟩ := byteWrite write
    cases ev
    rw [e]
    exact ⟨_,_,rfl,lr,nullary _⟩
  case CopyAw8Str =>
    obtain ⟨a0,a1,a2,a3,a4,_,rfl,shape⟩ := (Aux.caseCopyAw8Str _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> rename_i eq <;> cases ev
    · exact ⟨_,_,rfl,rel,nullary _⟩
    · exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case CopyAw8Aw8 =>
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,_,rfl,shape⟩ := (Aux.caseCopyAw8Aw8 _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain ⟨y3,_,rfl,h3,tail3⟩ := Aux.consRelated tail2
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h3
    obtain ⟨y4,_,rfl,h4,tail4⟩ := Aux.consRelated tail3
    obtain rfl := (v_rel_l_simps.1 ..).mp h4
    obtain rfl := Aux.nilRelated tail4
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws ds e e'
    simp only [bytes e,bytes e']
    split at ev <;> rename_i cp <;> try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e⟩ := byteWrite write
    cases ev
    rw [e]
    exact ⟨_,_,rfl,lr,nullary _⟩
  case CopyVecVec =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.caseCopyVecVec _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨zs,rfl,vz⟩ := (v_rel_l_simps.2.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    have cp := semanticPrimitivesProps.LIST_REL_copy_array _ _ _ none none a1 a0
      ⟨vz,trivial⟩
    cases u : copy_array (a2,a1) a0 none <;>
      cases w : copy_array (zs,a1) a0 none <;>
      simp only [u,w,OPTREL] at cp <;> try contradiction
    all_goals rw [u] at ev
    · cases ev; exact ⟨_,_,rfl,rel,nullary _⟩
    · cases ev
      exact ⟨_,_,rfl,rel,(v_rel_l_simps.2.2.2.1 ..).mpr ⟨_,rfl,cp⟩⟩
  case CopyVecArr =>
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,_,rfl,shape⟩ := (Aux.caseCopyVecArr _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨zs,rfl,vz⟩ := (v_rel_l_simps.2.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain ⟨y3,_,rfl,h3,tail3⟩ := Aux.consRelated tail2
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h3
    obtain ⟨y4,_,rfl,h4,tail4⟩ := Aux.consRelated tail3
    obtain rfl := (v_rel_l_simps.1 ..).mp h4
    obtain rfl := Aux.nilRelated tail4
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i dst e
    obtain ⟨ds',f,vd⟩ := array e
    simp only [f]
    have cp := semanticPrimitivesProps.LIST_REL_copy_array _ _ _ (some (dst,a2)) (some (ds',a2)) a4 a3
      ⟨vz,⟨rfl,vd⟩⟩
    cases u : copy_array (a5,a4) a3 (some (dst,a2)) <;>
      cases w : copy_array (zs,a4) a3 (some (ds',a2)) <;>
      simp only [u,w,OPTREL] at cp <;> try contradiction
    all_goals rw [u] at ev
    · cases ev; exact ⟨_,_,rfl,rel,nullary _⟩
    · rename_i cs ys
      simp only at ev ⊢
      split at ev <;> try contradiction
      rename_i sr write
      obtain ⟨rs',lr,a⟩ := store_assign _ _ _ (Varray ys) _ _ _ ⟨write,rel,cp⟩
      cases ev
      rw [a]
      exact ⟨_,_,rfl,lr,nullary _⟩
  case CopyArrVec =>
    obtain ⟨a0,a1,a2,a3,a4,_,rfl,shape⟩ := (Aux.caseCopyArrVec _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i src e
    obtain ⟨zs,f,vz⟩ := array e
    simp only [f]
    have cp := semanticPrimitivesProps.LIST_REL_copy_array _ _ _ none none a3 a2
      ⟨vz,trivial⟩
    cases u : copy_array (src,a3) a2 none <;>
      cases w : copy_array (zs,a3) a2 none <;>
      simp only [u,w,OPTREL] at cp <;> try contradiction
    all_goals rw [u] at ev
    · cases ev; exact ⟨_,_,rfl,rel,nullary _⟩
    · cases ev
      exact ⟨_,_,rfl,rel,(v_rel_l_simps.2.2.2.1 ..).mpr ⟨_,rfl,cp⟩⟩
  case CopyArrArr =>
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,_,rfl,shape⟩ := (Aux.caseCopyArrArr _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain ⟨y3,_,rfl,h3,tail3⟩ := Aux.consRelated tail2
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h3
    obtain ⟨y4,_,rfl,h4,tail4⟩ := Aux.consRelated tail3
    obtain rfl := (v_rel_l_simps.1 ..).mp h4
    obtain rfl := Aux.nilRelated tail4
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i src dst e e'
    obtain ⟨zs,f,vz⟩ := array e
    obtain ⟨ds',f',vd⟩ := array e'
    simp only [f,f']
    have cp := semanticPrimitivesProps.LIST_REL_copy_array _ _ _ (some (dst,a4)) (some (ds',a4)) a6 a5
      ⟨vz,⟨rfl,vd⟩⟩
    cases u : copy_array (src,a6) a5 (some (dst,a4)) <;>
      cases w : copy_array (zs,a6) a5 (some (ds',a4)) <;>
      simp only [u,w,OPTREL] at cp <;> try contradiction
    all_goals rw [u] at ev
    · cases ev; exact ⟨_,_,rfl,rel,nullary _⟩
    · rename_i cs ys
      simp only at ev ⊢
      split at ev <;> try contradiction
      rename_i sr write
      obtain ⟨rs',lr,a⟩ := store_assign _ _ _ (Varray ys) _ _ _ ⟨write,rel,cp⟩
      cases ev
      rw [a]
      exact ⟨_,_,rfl,lr,nullary _⟩
  case XorAw8Str_unsafe =>
    obtain ⟨a0,a1,a2,a3,a4,a5,_,rfl,shape⟩ := (Aux.caseXorAw8Str_unsafe _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev <;> try contradiction
    rename_i a cp
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e⟩ := byteWrite write
    cases ev
    rw [e]
    exact ⟨_,_,rfl,lr,nullary _⟩
  case Implode =>
    obtain ⟨a0,a1,_,rfl,shape⟩ := (Aux.caseImplode _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i a e
    rw [v_to_char_list _ _ _ _ ⟨e,h0⟩]
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Explode =>
    obtain ⟨a0,_,rfl,shape⟩ := (Aux.caseExplode _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    dsimp only
    cases ev
    refine ⟨_,_,rfl,rel,(v_rel_list_to_v ..).mpr ?_⟩
    generalize mlstring.explode a0 = cs
    induction cs with
    | nil => trivial
    | cons c cs ih => exact ⟨v_rel.litv,ih⟩
  case Strsub =>
    obtain ⟨a0,rest,a2,_,rfl,shape⟩ := (Aux.caseStrsub _ _ _ _ _).mp ev
    have empty : rest = [] := by grind
    subst rest
    cases a0 <;> try contradiction
    rename_i lit
    cases lit <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Strsub_unsafe =>
    obtain ⟨rest,a1,a2,_,rfl,shape⟩ := (Aux.caseStrsub_unsafe _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case StrScanEq =>
    obtain ⟨rest,a1,a2,a3,a4,_,rfl,shape⟩ := (Aux.caseStrScanEq _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain ⟨y3,_,rfl,h3,tail3⟩ := Aux.consRelated tail2
    obtain rfl := (v_rel_l_simps.1 ..).mp h3
    obtain rfl := Aux.nilRelated tail3
    dsimp only [do_app] at ev ⊢
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case StrScanNeq =>
    obtain ⟨rest,a1,a2,a3,a4,_,rfl,shape⟩ := (Aux.caseStrScanNeq _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := (v_rel_l_simps.1 ..).mp h2
    obtain ⟨y3,_,rfl,h3,tail3⟩ := Aux.consRelated tail2
    obtain rfl := (v_rel_l_simps.1 ..).mp h3
    obtain rfl := Aux.nilRelated tail3
    dsimp only [do_app] at ev ⊢
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Strlen =>
    obtain ⟨a0,_,rfl,shape⟩ := (Aux.caseStrlen _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Strcat =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.caseStrcat _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i a e
    obtain ⟨b,f,g⟩ := v_to_list _ _ _ _ ⟨e,h0⟩
    simp only [f]
    split at ev <;> try contradiction
    rename_i z w
    rw [vs_to_string _ _ _ _ ⟨w,g⟩]
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case VfromList =>
    obtain ⟨a0,a1,_,rfl,shape⟩ := (Aux.caseVfromList _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i a e
    obtain ⟨b,f,g⟩ := v_to_list _ _ _ _ ⟨e,h0⟩
    simp only [f]
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.vectorv ((orIdx _ _ _).mp g).1 ((orIdx _ _ _).mp g).2⟩
  case Vsub_unsafe =>
    obtain ⟨rest,a1,a2,_,rfl,shape⟩ := (Aux.caseVsub_unsafe _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨zs,rfl,vz⟩ := (v_rel_l_simps.2.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    obtain ⟨l,g⟩ := (orIdx _ _ _).mp vz
    rw [← l]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,g _ cond.2⟩
  case Vsub =>
    obtain ⟨a0,rest,a2,_,rfl,shape⟩ := (Aux.caseVsub _ _ _ _ _).mp ev
    have empty : rest = [] := by grind
    subst rest
    cases a0 <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨zs,rfl,vz⟩ := (v_rel_l_simps.2.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    obtain ⟨l,g⟩ := (orIdx _ _ _).mp vz
    rw [← l]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,g _ (Nat.lt_of_not_ge cond)⟩
  case Vlength =>
    obtain ⟨a0,_,rfl,shape⟩ := (Aux.caseVlength _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨zs,rfl,vz⟩ := (v_rel_l_simps.2.2.2.1 ..).mp h0
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    rw [← Aux.transportLength vz]
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Aalloc =>
    obtain ⟨a0,rest,a2,_,rfl,shape⟩ := (Aux.caseAalloc _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    simp only [store_alloc,← len]
    exact ⟨_,_,rfl,alloc (Aux.relatedReplicate h1 _),v_rel.loc⟩
  case AallocEmpty =>
    obtain ⟨a0,a1,_,rfl,shape⟩ := (Aux.caseAallocEmpty _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    obtain ⟨l,rfl,rl⟩ := (v_rel_l_simps.2.1 ..).mp h0
    obtain rfl := Aux.nilRelated rl
    dsimp only
    cases ev
    simp only [store_alloc,← len]
    exact ⟨_,_,rfl,alloc trivial,v_rel.loc⟩
  case AallocFixed =>
    dsimp only [do_app] at ev ⊢
    cases ev
    simp only [store_alloc,← len]
    exact ⟨_,_,rfl,alloc rev,v_rel.loc⟩
  case Asub =>
    obtain ⟨a0,a1,rest,a3,_,rfl,shape⟩ := (Aux.caseAsub _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i vs e
    obtain ⟨zs,f,vz⟩ := array e
    simp only [f]
    obtain ⟨l,g⟩ := (orIdx _ _ _).mp vz
    rw [← l]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,g _ (Nat.lt_of_not_ge cond)⟩
  case Asub_unsafe =>
    obtain ⟨a0,a1,rest,a3,_,rfl,shape⟩ := (Aux.caseAsub_unsafe _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i vs e
    obtain ⟨zs,f,vz⟩ := array e
    simp only [f]
    obtain ⟨l,g⟩ := (orIdx _ _ _).mp vz
    rw [← l]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    cases ev
    exact ⟨_,_,rfl,rel,g _ (Nat.lt_of_not_ge cond)⟩
  case Alength =>
    obtain ⟨a0,a1,a2,_,rfl,shape⟩ := (Aux.caseAlength _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i vs e
    obtain ⟨zs,f,vz⟩ := array e
    simp only [f]
    rw [← Aux.transportLength vz]
    cases ev
    exact ⟨_,_,rfl,rel,v_rel.litv⟩
  case Aupdate =>
    obtain ⟨a0,a1,a2,rest,a4,_,rfl,shape⟩ := (Aux.caseAupdate _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i vs e
    obtain ⟨zs,f,vz⟩ := array e
    simp only [f]
    rw [← Aux.transportLength vz]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e'⟩ := store_assign _ _ _ (Varray (LUPDATE y2 _ zs)) _ _ _
      ⟨write,rel,Aux.LIST_REL_LUPDATE _ _ _ h2 _ _ _ vz⟩
    cases ev
    rw [e']
    exact ⟨_,_,rfl,lr,nullary _⟩
  case Aupdate_unsafe =>
    obtain ⟨a0,a1,a2,rest,a4,_,rfl,shape⟩ := (Aux.caseAupdate_unsafe _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain ⟨y2,_,rfl,h2,tail2⟩ := Aux.consRelated tail1
    obtain rfl := Aux.nilRelated tail2
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i vs e
    obtain ⟨zs,f,vz⟩ := array e
    simp only [f]
    rw [← Aux.transportLength vz]
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> rename_i cond <;> simp only [cond,↓reduceIte] <;>
      try contradiction
    all_goals try (cases ev; exact ⟨_,_,rfl,rel,nullary _⟩)
    split at ev <;> try contradiction
    rename_i sr write
    obtain ⟨rs',lr,e'⟩ := store_assign _ _ _ (Varray (LUPDATE y2 _ zs)) _ _ _
      ⟨write,rel,Aux.LIST_REL_LUPDATE _ _ _ h2 _ _ _ vz⟩
    cases ev
    rw [e']
    exact ⟨_,_,rfl,lr,nullary _⟩
  case ConfigGC =>
    obtain ⟨a0,a1,_,rfl,shape⟩ := (Aux.caseConfigGC _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    cases ev
    exact ⟨_,_,rfl,rel,nullary _⟩
  case FFI n =>
    obtain ⟨a0,a1,a2,a3,a4,_,rfl,shape⟩ := (Aux.caseFFI _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := (v_rel_l_simps.1 ..).mp h0
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := (v_rel_l_simps.2.2.1 ..).mp h1
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ws e
    simp only [bytes e]
    split at ev
    · split at ev <;> try contradiction
      rename_i sr write
      obtain ⟨rs',lr,a⟩ := byteWrite write
      cases ev
      rw [a]
      exact ⟨_,_,rfl,lr,nullary _⟩
    · cases ev
      exact ⟨_,_,rfl,rel,rfl⟩
  case Env_id =>
    obtain ⟨x,_,rfl,h⟩ := (Aux.caseEnv_id _ _ _ _ _).mp ev
    obtain ⟨y,_,rfl,hx,tail⟩ := Aux.consRelated rev
    obtain rfl := Aux.nilRelated tail
    rcases h with ⟨g,i,rfl,e,f⟩|⟨m,g,i,rfl,e,f⟩
    · obtain ⟨zs,rfl,rs'⟩ := (v_rel_l_simps.2.1 ..).mp hx
      obtain ⟨z,_,rfl,hz,k⟩ := Aux.consRelated rs'
      obtain ⟨w,_,rfl,hw,j⟩ := Aux.consRelated k
      obtain rfl := Aux.nilRelated j
      cases e; cases f
      exact ⟨_,_,rfl,rel,hx⟩
    · obtain ⟨_,id',_⟩ := (v_rel_l_simps.2.2.2.2.1 ..).mp hx
      rw [v_to_env_id_SOME _ _ id']
      cases e; cases f
      exact ⟨_,_,rfl,rel,(v_rel_l_simps.2.1 ..).mpr ⟨_,rfl,v_rel.litv,v_rel.litv,trivial⟩⟩
  case ThunkOp th_op =>
    dsimp only [do_app] at ev ⊢
    have bad {x y m} (r : v_rel o x y) (h : ¬ bad_thunk_update m x s.refs) :
        ¬ bad_thunk_update m y rs := by
      rintro ⟨rfl,k⟩
      apply k
      have he : dest_thunk [x] s.refs = NotThunk := Classical.byContradiction fun g => h ⟨rfl,g⟩
      cases r with
      | env e _ _ _ _ _ => rw [v_to_env_id_SOME _ _ e]; rfl
      | @loc b n =>
        simp only [dest_thunk] at he ⊢
        cases e : semanticPrimitives.store_lookup n s.refs with
        | none => simp [e] at he
        | some z =>
          obtain ⟨z',rz,eq⟩ := store_lookup _ _ _ _ _ ⟨rel,e⟩
          rw [eq]
          rw [e] at he
          cases z <;> cases z' <;> simp only [sv_rel] at rz <;> first | contradiction | rfl | skip
          rename_i m1 x m2 y
          cases m1 <;> simp only at he <;> split at he <;> contradiction
      | _ => rfl
    unfold semanticPrimitives.thunk_op at ev ⊢
    split at ev <;> try contradiction
    · rename_i m x
      obtain ⟨y,_,rfl,hx,t0⟩ := Aux.consRelated rev
      obtain rfl := Aux.nilRelated t0
      split at ev <;> try contradiction
      rename_i h
      cases ev
      simp only [bad hx h,↓reduceIte,store_alloc,← len]
      exact ⟨_,_,rfl,alloc ⟨rfl,hx⟩,v_rel.loc⟩
    · rename_i m b n x
      obtain ⟨z,_,rfl,hz,t0⟩ := Aux.consRelated rev
      obtain ⟨y,_,rfl,hx,t1⟩ := Aux.consRelated t0
      obtain rfl := Aux.nilRelated t1
      obtain rfl := (v_rel_l_simps.2.2.1 ..).mp hz
      split at ev <;> try contradiction
      rename_i nb
      split at ev <;> try contradiction
      rename_i h
      split at ev <;> try contradiction
      rename_i sr write
      obtain ⟨rs',lr,e⟩ := store_assign _ _ _ (.Thunk m y) _ _ _ ⟨write,rel,rfl,hx⟩
      cases ev
      simp only [nb,bad hx h,↓reduceIte,e]
      exact ⟨_,_,rfl,lr,nullary _⟩
  case Arith a ty =>
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ok
    have same : ∀ us ws, LIST_REL (v_rel o) us ws → EVERY (check_type ty) us → ws = us := by
      intro us
      induction us with
      | nil => intro ws r _; exact Aux.nilRelated r
      | cons u us ih =>
        intro ws k h
        obtain ⟨w,ws,rfl,hw,rs⟩ := Aux.consRelated k
        rw [(checked h.1).2 _ hw,ih _ rs h.2]
    rw [same _ _ rev ok,if_pos ok]
    split at ev <;> try contradiction
    · rename_i z run
      cases ev
      exact ⟨_,_,rfl,rel,(checked (semanticPrimitivesProps.do_arith_check_type _ _ _ _ run)).1⟩
    · rename_i z run
      cases ev
      rcases semanticPrimitivesProps.do_arith_INL _ _ _ _ run with rfl|rfl <;>
        exact ⟨_,_,rfl,rel,nullary _⟩
  case UnsafeIndexArith a =>
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    all_goals
      rename_i z e
      rw [do_unsafe_index_arith_rel _ _ _ _ _ _ _ ⟨rel,rev,e⟩]
      cases ev
      refine ⟨_,_,rfl,rel,?_⟩
      unfold do_unsafe_index_arith at e
      repeat' first | split at e | contradiction
      all_goals cases e
      all_goals first
        | exact v_rel.litv
        | (rename_i run; rcases semanticPrimitivesProps.do_arith_INL _ _ _ _ run with rfl|rfl <;> exact nullary _)
  case UnsafeIndexTest tst =>
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i z e
    rw [do_unsafe_index_test_rel _ _ _ _ _ _ _ ⟨rel,rev,e⟩]
    cases ev
    exact ⟨_,_,rfl,rel,bool _⟩
  case FromTo ty1 ty2 =>
    obtain ⟨a0,a1,a2,rest,_,rfl,shape⟩ := (Aux.caseFromTo _ _ _ _ _).mp ev
    cases rest <;> try contradiction
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain rfl := Aux.nilRelated tail0
    dsimp only [do_app] at ev ⊢
    split at ev <;> try contradiction
    rename_i ok
    rw [(checked ok).2 _ h0,if_pos ok]
    split at ev <;> try contradiction
    · rename_i z run
      cases ev
      exact ⟨_,_,rfl,rel,(checked (semanticPrimitivesProps.do_conversion_check_type _ _ _ _ run)).1⟩
    · rename_i z run
      cases ev
      rcases semanticPrimitivesProps.do_conversion_INL _ _ _ _ run with rfl|rfl <;>
        exact ⟨_,_,rfl,rel,nullary _⟩
  case Test tst test_ty =>
    obtain ⟨a0,a1,a2,a3,a4,_,rfl,shape⟩ := (Aux.caseTest _ _ _ _ _).mp ev
    clear shape
    obtain ⟨y0,_,rfl,h0,tail0⟩ := Aux.consRelated rev
    obtain ⟨y1,_,rfl,h1,tail1⟩ := Aux.consRelated tail0
    obtain rfl := Aux.nilRelated tail1
    dsimp only [do_app] at ev ⊢
    have same : do_test tst test_ty y0 y1 = do_test tst test_ty a2 a3 := by
      obtain ⟨c,d⟩ := v_rel_check_type _ _ _ test_ty h0
      obtain ⟨e,f⟩ := v_rel_check_type _ _ _ test_ty h1
      cases tst
      all_goals simp only [do_test,← c,← e,← d,← f]
      split
      · rename_i h
        rw [(checked h.1).2 _ h0,(checked h.2).2 _ h1]
      · rfl
    rw [same]
    split at ev <;> try contradiction
    cases ev
    exact ⟨_,_,rfl,rel,bool _⟩
  all_goals contradiction

/- HOL4: (\(x, y). (f x, g y)) = (f ## g) -/
theorem pairarg_to_pair_map {α β γ δ : Type} (f : α → γ) (g : β → δ) :
    (fun ((x, y) : α × β) => (f x, g y)) = PAIR_MAP f g := by
  funext x; cases x; rfl

/- HOL4: s_rel ^ci s t ==> s.clock = t.clock /\
    s_rel ci (dec_clock s) (dec_clock t) -/
theorem s_rel_clock {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ) :
    s_rel ci s t → s.clock = t.clock ∧ s_rel ci (evalSem.dec_clock s) (evalSem.dec_clock t) := by
  rintro ⟨d,o,rs,rfl,h⟩
  exact ⟨rfl,d,o,rs,rfl,h⟩

/- HOL4: s_rel ^ci s t ==> t.ptr_eq_oracle = s.ptr_eq_oracle /\
    s_rel ci (s with ptr_eq_oracle := misc$shift_seq 1 s.ptr_eq_oracle)
      (t with ptr_eq_oracle := misc$shift_seq 1 t.ptr_eq_oracle) -/
theorem s_rel_ptr_eq_oracle {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ) :
    s_rel ci s t → t.ptr_eq_oracle = s.ptr_eq_oracle ∧
      s_rel ci { s with ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle }
        { t with ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle } := by
  rintro ⟨d,o,rs,rfl,h⟩
  exact ⟨rfl,d,o,rs,rfl,h⟩

/- HOL4: s_rel ^ci s t ==> (!r. s.eval_state <> SOME (EvalRun r)) /\
    (!r. t.eval_state <> SOME (EvalRun r)) -/
theorem s_rel_not_EvalRun {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ) :
    s_rel ci s t → (∀ r, s.eval_state ≠ some (EvalRun r)) ∧
      (∀ r, t.eval_state ≠ some (EvalRun r)) := by
  rintro ⟨d,o,rs,rfl,_,h,_⟩
  simp [h]

/- HOL4: s_rel ^ci s t ==> (!vs. do_eval_init vs s.eval_state (:'ffi) = NONE) /\
    (!vs. do_eval_init vs t.eval_state (:'ffi) = NONE) /\
    (!vs. do_eval_fail vs s.eval_state = NONE) /\
    (!vs. do_eval_fail vs t.eval_state = NONE) /\
    (!x. eval_result s.eval_state x = x) /\
    (!x. eval_result t.eval_state x = x) /\
    (!r. s.eval_state <> SOME (EvalPending r)) /\
    (!r. t.eval_state <> SOME (EvalPending r))

The states and `(:'ffi)` have different type variables in HOL4. -/
theorem s_rel_do_eval_init {φ config ffi : Type} (ci : compiler_instance config)
    (s t : evalSem.state φ) :
    s_rel ci s t →
      (∀ vs, evalSem.do_eval_init vs s.eval_state (itself.the_value : itself ffi) = none) ∧
      (∀ vs, evalSem.do_eval_init vs t.eval_state (itself.the_value : itself ffi) = none) ∧
      (∀ vs, evalSem.do_eval_fail vs s.eval_state = none) ∧
      (∀ vs, evalSem.do_eval_fail vs t.eval_state = none) ∧
      (∀ x, evalSem.eval_result s.eval_state x = x) ∧
      (∀ x, evalSem.eval_result t.eval_state x = x) ∧
      (∀ r, s.eval_state ≠ some (EvalPending r)) ∧
      (∀ r, t.eval_state ≠ some (EvalPending r)) := by
  rintro ⟨d,o,rs,rfl,_,h,_⟩
  simp [h,evalSem.do_eval_init,evalSem.do_eval_fail,evalSem.eval_result]

/- HOL4: !x y. v_rel es x y ==> concrete_v x ==> y = x -/
theorem concrete_v_rel (es : eval_oracle_state) :
    ∀ x y, v_rel es x y → evalSem.concrete_v x → y = x := by
  have lists (xs ys : List v) (e : LENGTH xs = LENGTH ys)
      (f : ∀ i, i < LENGTH xs → evalSem.concrete_v (EL i xs) → EL i ys = EL i xs)
      (h : evalSem.concrete_v_list xs) : ys = xs := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [LENGTH]
    | cons x xs ih =>
      cases ys with
      | nil => simp [LENGTH] at e
      | cons y ys =>
        have hy : y = x := f 0 (Nat.zero_lt_succ _) h.1
        rw [hy]; exact congrArg (List.cons x) (ih ys (Nat.succ.inj e)
          (fun i k => f (i+1) (Nat.succ_lt_succ k)) h.2)
  intro x y r
  induction r with
  | vectorv e _ ih => intro h; rw [lists _ _ e ih h]
  | conv e _ ih => intro h; rw [lists _ _ e ih h]
  | _ => simp [evalSem.concrete_v]

/- HOL4: !x xs. v_to_list x = SOME xs ==>
  concrete_v x = EVERY concrete_v xs -/
theorem v_to_list_concrete :
    ∀ x xs, semanticPrimitives.v_to_list x = some xs →
      (evalSem.concrete_v x ↔ EVERY evalSem.concrete_v xs) := by
  intro x
  induction x using semanticPrimitives.v_to_list.induct with
  | case1 => simp [semanticPrimitives.v_to_list,evalSem.concrete_v,evalSem.concrete_v_list,EVERY]
  | case4 a b vs e ih =>
    intro xs h
    simp [semanticPrimitives.v_to_list,e] at h
    subst xs
    simp only [evalSem.concrete_v,evalSem.concrete_v_list,EVERY,ih _ e,and_true]
  | _ => intros; simp_all [semanticPrimitives.v_to_list]

/- HOL4: !xs ys. maybe_all_list xs = SOME ys ==> xs = MAP SOME ys -/
theorem maybe_all_list_SOME {α : Type} :
    ∀ (xs : List (Option α)) (ys : List α), maybe_all_list xs = some ys → xs = MAP some ys := by
  intro xs
  induction xs with
  | nil => simp [maybe_all_list,MAP]
  | cons a xs ih =>
    intro ys
    cases a with
    | none => simp [maybe_all_list]
    | some x =>
      rw [maybe_all_list]
      split
      · simp
      · rename_i zs e
        intro h
        cases h
        rw [ih _ e]
        rfl

/- HOL4: maybe_all_list xs = SOME ys ==> EVERY (\x. x <> NONE) xs -/
theorem maybe_all_list_EVERY {α : Type} (xs : List (Option α)) (ys : List α) :
    maybe_all_list xs = some ys → EVERY (fun x => x ≠ none) xs := by
  intro h
  rw [maybe_all_list_SOME _ _ h]
  clear h
  induction ys <;> simp [EVERY, *]

/- HOL4: v_to_word64_list x = SOME xs ==>
  concrete_v x -/
theorem v_to_word64_list_concrete (x : v) (xs : List word64) :
    v_to_word64_list x = some xs → evalSem.concrete_v x := by
  unfold v_to_word64_list
  split
  · simp
  · rename_i vs e
    intro h
    apply (v_to_list_concrete _ _ e).mpr
    have r := maybe_all_list_EVERY _ _ h
    clear e h
    induction vs with
    | nil => trivial
    | cons a vs ih =>
      refine ⟨?_,ih r.2⟩
      have g : v_to_word64 a ≠ none := r.1
      unfold v_to_word64 at g
      split at g
      · trivial
      · contradiction

/- HOL4: v_to_mlstring x = SOME xs ==>
  concrete_v x -/
theorem v_to_mlstring_concrete (x : v) (xs : mlstring) :
    v_to_mlstring x = some xs → evalSem.concrete_v x := by
  unfold v_to_mlstring; split <;> simp [evalSem.concrete_v]

/- HOL4: compiler_agrees f (id, st_v, decs) (st_v2, bs_v, ws_v) ==>
  concrete_v st_v /\ concrete_v st_v2 /\ concrete_v bs_v /\ concrete_v ws_v -/
theorem compiler_agrees (f : compiler_fun) (i : Nat × Nat) (st_v : v) (decs : List dec)
    (st_v2 bs_v ws_v : v) :
    evalSem.compiler_agrees f (i, st_v, decs) (st_v2, bs_v, ws_v) →
    evalSem.concrete_v st_v ∧ evalSem.concrete_v st_v2 ∧ evalSem.concrete_v bs_v ∧
    evalSem.concrete_v ws_v := by
  unfold evalSem.compiler_agrees
  split
  · rename_i a b c d e h hb hw
    intro g
    exact ⟨g.2.2.2.2,g.2.2.2.1,v_to_mlstring_concrete _ _ hb,v_to_word64_list_concrete _ _ hw⟩
  · simp

/- HOL4: ∀f g h.
    (∀a b ds. f (a,b,g ds) = h (a,b,ds)) ⇒
    ∀id st decs x.
      compiler_agrees f (id,st,g decs) x = compiler_agrees h (id,st,decs) x -/
theorem compiler_agrees_decs_compile :
    ∀ (f : compiler_fun) (g : List dec → List dec) (h : compiler_fun),
      (∀ a b ds, f (a, b, g ds) = h (a, b, ds)) →
      ∀ i st decs x,
        evalSem.compiler_agrees f (i, st, g decs) x ↔ evalSem.compiler_agrees h (i, st, decs) x := by
  intro f g h e i st decs x
  unfold evalSem.compiler_agrees
  rw [e]

/- HOL4: recorded_orac_wf compiler orac /\
  compiler_agrees compiler args (st_v2, bs_v, ws_v) /\
  (0 < FST (FST (orac 0)) ==> FST (SND args) = (FST (SND (orac 0))))
  ==>
  recorded_orac_wf compiler
    (λj. if j = 0 then ((FST (FST (orac 0)) + 1,0), st_v2, [])
      else if j = SUC (FST (FST (orac 0))) then args
      else orac j) -/
theorem recorded_orac_wf_step (compiler : compiler_fun) (orac : eval_oracle_fun) (args : compiler_args)
    (st_v2 bs_v ws_v : v) :
    recorded_orac_wf compiler orac ∧
    evalSem.compiler_agrees compiler args (st_v2, bs_v, ws_v) ∧
    (0 < (orac 0).1.1 → args.2.1 = (orac 0).2.1) →
    recorded_orac_wf compiler
      (fun j => if j = 0 then (((orac 0).1.1 + 1, 0), st_v2, [])
        else if j = (orac 0).1.1 + 1 then args
        else orac j) := by
  rintro ⟨wf,h,g⟩
  unfold evalSem.compiler_agrees at h
  split at h <;> try contradiction
  rename_i st bs ws u w e _ _
  have k : st = st_v2 := h.1
  simp only [recorded_orac_wf,if_true,show (orac 0).1.1 + 1 ≠ 0 by omega,
    ↓reduceIte]
  constructor
  · intro _
    exact ⟨_,e,k.symm⟩
  · rintro j ⟨a,b⟩
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    by_cases l : j = (orac 0).1.1
    · subst j
      rw [if_pos rfl,g b]
      exact wf.1 b
    · rw [if_neg (by omega)]
      exact wf.2 j ⟨by omega,b⟩

/- HOL4: do_eval (REVERSE xs) s.eval_state = SOME (env, decs, es) /\
  s_rel ^ci (s : 'a evalSem$state) t /\
  LIST_REL (v_rel (orac_s t.eval_state)) xs ys ==>
  ? env' es'.
  es_forward (orac_s t.eval_state) (orac_s es') /\
  do_eval (REVERSE ys) t.eval_state = SOME (env', decs, es') /\
  env_rel (v_rel (orac_s es')) env env' /\
  s_rel ci (s with eval_state := es) (t with eval_state := es') /\
  (! s2 t2. s_rel ci (s2 : 'a evalSem$state) t2 /\
    es_forward (orac_s es') (orac_s t2.eval_state) /\
    es_stack_forward (orac_s es') (orac_s t2.eval_state) ==>
    es_forward (orac_s t2.eval_state)
        (orac_s (reset_env_generation t.eval_state t2.eval_state)) /\
    s_rel ci
        (s2 with eval_state := reset_env_generation s.eval_state s2.eval_state)
        (t2 with eval_state := reset_env_generation t.eval_state t2.eval_state)
    /\
    es_stack_forward (orac_s t.eval_state)
        (orac_s (reset_env_generation t.eval_state t2.eval_state))
  ) -/
theorem do_eval_sim {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ)
    (xs ys : List v) (env : sem_env v) (decs : List dec) (es : Option eval_state) :
    evalSem.do_eval (REVERSE xs) s.eval_state = some (env, decs, es) ∧
    s_rel ci s t ∧
    LIST_REL (v_rel (orac_s t.eval_state)) xs ys →
    ∃ env' es',
      es_forward (orac_s t.eval_state) (orac_s es') ∧
      evalSem.do_eval (REVERSE ys) t.eval_state = some (env', decs, es') ∧
      env_rel (v_rel (orac_s es')) env env' ∧
      s_rel ci { s with eval_state := es } { t with eval_state := es' } ∧
      (∀ s2 t2 : evalSem.state φ, s_rel ci s2 t2 ∧
        es_forward (orac_s es') (orac_s t2.eval_state) ∧
        es_stack_forward (orac_s es') (orac_s t2.eval_state) →
        es_forward (orac_s t2.eval_state)
          (orac_s (evalSem.reset_env_generation t.eval_state t2.eval_state)) ∧
        s_rel ci
          { s2 with eval_state := evalSem.reset_env_generation s.eval_state s2.eval_state }
          { t2 with eval_state := evalSem.reset_env_generation t.eval_state t2.eval_state } ∧
        es_stack_forward (orac_s t.eval_state)
          (orac_s (evalSem.reset_env_generation t.eval_state t2.eval_state))) := by
  rintro ⟨ev,⟨d,o,rs,rfl,rel,esd,custom,state,decode,compile,init,first,ctr,lt,wf⟩,vals⟩
  change LIST_REL (v_rel o) xs ys at vals
  rw [esd] at ev
  generalize ex : REVERSE xs = args at ev
  simp only [evalSem.do_eval] at ev
  split at ev <;> try contradiction
  case h_2 => rename_i e; cases e
  rename_i d' env0 i st dv st2 b w ed
  cases ed
  simp only [decode,Function.comp_apply] at ev
  cases dd : v_fun_abs ci.decs_dom ci.decs_v dv with
  | none => simp [dd,OPTION_MAP] at ev
  | some ds =>
    simp only [dd,OPTION_MAP] at ev
    split at ev <;> try contradiction
    rename_i ok
    cases ev
    obtain ⟨rfl,cv,ag⟩ := ok
    have ag' := (compiler_agrees_decs_compile _ _ _ compile i _ ds _).mp ag
    obtain ⟨cs,ct,cb,cw⟩ := compiler_agrees _ _ _ _ _ _ _ ag'
    have eq := congrArg List.reverse ex
    simp [REVERSE] at eq
    subst xs
    rcases ys with _|⟨w',_|⟨b',_|⟨t',_|⟨dv',_|⟨st',_|⟨a,_|⟨z,ys⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [LIST_REL,and_false] at vals <;> try contradiction
    obtain ⟨rw',rb,rt,rd,rs',ra,_⟩ := vals
    obtain rfl := concrete_v_rel _ _ _ rw' cw
    obtain rfl := concrete_v_rel _ _ _ rb cb
    obtain rfl := concrete_v_rel _ _ _ rt ct
    obtain rfl := concrete_v_rel _ _ _ rd cv
    obtain rfl := concrete_v_rel _ _ _ rs' cs
    obtain ⟨env',aid,look,er⟩ := (v_rel_l_simps.2.2.2.2.1 _ _ _ _).mp ra
    let u : eval_oracle_fun := fun j =>
      if j = 0 then (((o.oracle 0).1.1 + 1,0),t',[])
      else if j = (o.oracle 0).1.1 + 1 then (i,(o.oracle 0).2.1,ds) else o.oracle j
    let q := evalSem.add_env_generation {o with oracle := u}
    have f : es_forward o q := by
      refine ⟨by simp [q,evalSem.add_env_generation,LENGTH],?_⟩
      rintro ⟨j,k⟩ m
      simp only [lookup_env,Aux.oEL_eq]
      cases h : o.envs[j]? with
      | none => simp
      | some x =>
        have l := (List.getElem?_eq_some_iff.mp h).choose
        simp only [q,evalSem.add_env_generation,List.getElem?_append_left l,h]
        exact id
    refine ⟨env',some (EvalOracle q),f,?_,?_,?_,?_⟩
    · simp only [evalSem.do_eval,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append]
      have k : o.custom_do_eval [a,d.compiler_state,dv',t',b',w'] o.oracle =
          some (i,u,ci.decs_compile ds) := by
        rw [custom]
        simp [do_eval_record,aid,dd,ag',state,u,show evalSem.compiler_agrees
          (mk_compiler_fun_from_ci ci) (i,(o.oracle 0).2.1,ds) (t',b',w') by rw [← state]; exact ag']
      simp only [k,look]
      rfl
    · exact (forward_rules _ _ a a [] [] _ _).2.2.1 ⟨er,f⟩
    · refine ⟨evalSem.add_decs_generation {d with compiler_state := t'},q,rs,rfl,
        (forward_rules _ _ a a [] [] env env').2.2.2 _ _ ⟨rel,f⟩,by rw [decode],custom,rfl,decode,compile,
        ?_,?_,?_,?_,?_⟩
      · simp [q,evalSem.add_env_generation,u]
      · simp [q,evalSem.add_env_generation,u]
        split
        · rw [← state]; exact init (by omega)
        · exact first (by omega)
      · simp [q,evalSem.add_env_generation,evalSem.add_decs_generation,ctr,LENGTH]
        rw [Aux.EL_eq _ _ (by simp)]
        simp
      · simp [q,evalSem.add_env_generation,LENGTH]
      · rw [state] at ag'
        exact recorded_orac_wf_step _ _ _ _ _ _ ⟨wf,ag',fun _ => rfl⟩
    · rintro s2 t2 ⟨⟨d2,o2,rs2,rfl,rel2,esd2,c2,st2',dec2,comp2,init2,first2,ctr2,lt2,wf2⟩,f2,stk⟩
      rw [esd,esd2]
      change es_forward q o2 at f2
      change es_stack_forward q o2 at stk
      let z := {o2 with generation := o.generation}
      have fz : es_forward o2 z := ⟨Nat.le_refl _,fun _ _ => id⟩
      have old (j) (l : j < o.envs.length) : EL j z.envs = EL j o.envs := by
        change EL j o2.envs = EL j o.envs
        rw [stk.2 j l]
        simp only [q,evalSem.add_env_generation]
        rw [Aux.EL_eq _ _ (show j < (o.envs ++ [[]]).length by simp; omega),
          List.getElem_append_left l,Aux.EL_eq _ _ l]
      refine ⟨fz,⟨_,z,rs2,rfl,(forward_rules _ _ a a [] [] env env').2.2.2 _ _ ⟨rel2,fz⟩,
        rfl,c2,st2',dec2,comp2,init2,first2,?_,?_,wf2⟩,rfl,fun j l => old j (Nat.lt_trans l lt)⟩
      · simp [evalSem.reset_env_generation,ctr,ctr2,z]
        exact congrArg LENGTH (old _ lt).symm
      · exact Nat.lt_of_lt_of_le lt (Nat.le_trans f.1 f2.1)

/- HOL4: declare_env s.eval_state env = SOME (v, es) /\
  s_rel ^ci s t /\
  env_rel (v_rel (orac_s t.eval_state)) env env' ==>
  ?v' es2.
  es_forward (orac_s t.eval_state) (orac_s es2) /\
  declare_env t.eval_state env' = SOME (v', es2) /\
  v_rel (orac_s es2) v v' /\
  s_rel ci (s with eval_state := es) (t with eval_state := es2) /\
  es_stack_forward (orac_s t.eval_state) (orac_s es2) -/
theorem declare_env_sim {φ config : Type} (ci : compiler_instance config) (s t : evalSem.state φ)
    (env env' : sem_env v) (v1 : v) (es : Option eval_state) :
    evalSem.declare_env s.eval_state env = some (v1, es) ∧
    s_rel ci s t ∧
    env_rel (v_rel (orac_s t.eval_state)) env env' →
    ∃ v1' es2,
      es_forward (orac_s t.eval_state) (orac_s es2) ∧
      evalSem.declare_env t.eval_state env' = some (v1', es2) ∧
      v_rel (orac_s es2) v1 v1' ∧
      s_rel ci { s with eval_state := es } { t with eval_state := es2 } ∧
      es_stack_forward (orac_s t.eval_state) (orac_s es2) := by
  rintro ⟨ev,⟨d,o,rs,rfl,rel,esd,custom,state,decode,compile,init,first,ctr,lt,wf⟩,envs⟩
  rw [esd] at ev
  simp only [evalSem.declare_env,ctr,Option.some.injEq,Prod.mk.injEq] at ev
  obtain ⟨rfl,rfl⟩ := ev
  let xs := EL o.generation o.envs
  let q := {o with envs := LUPDATE (xs ++ [env']) o.generation o.envs}
  have atGen : oEL o.generation o.envs = some xs := by
    rw [Aux.oEL_eq,List.getElem?_eq_getElem lt]
    exact congrArg some (Aux.EL_eq _ _ lt).symm
  have len : LENGTH q.envs = LENGTH o.envs := by simp [q,LENGTH,Aux.LUPDATE_eq]
  have get (j : Nat) : oEL j q.envs =
      if o.generation ≠ j then oEL j o.envs else some (xs ++ [env']) := by
    simpa [q,LLOOKUP,lt] using LLOOKUP_LUPDATE o.envs o.generation j (xs ++ [env'])
  have here : EL q.generation q.envs = xs ++ [env'] := by
    have z := get o.generation
    rw [if_neg (by simp),Aux.oEL_eq,List.getElem?_eq_getElem (by rw [← show LENGTH q.envs = q.envs.length from rfl,len]; exact lt)] at z
    exact (Aux.EL_eq _ _ (show o.generation < q.envs.length from by change o.generation < LENGTH q.envs; rw [len]; exact lt)).trans (Option.some.inj z)
  have f : es_forward o q := by
    refine ⟨Nat.le_of_eq len.symm,?_⟩
    rintro ⟨i,j⟩ e
    simp only [lookup_env,get]
    by_cases eq : o.generation ≠ i
    · rw [if_pos eq]; exact id
    · rw [if_neg eq]
      have same := not_not.mp eq
      subst i
      rw [atGen]
      simp only [Aux.oEL_eq]
      intro h
      have l := List.getElem?_eq_some_iff.mp h
      rw [List.getElem?_append_left l.choose]
      exact h
  refine ⟨Conv none [nat_to_v o.generation,nat_to_v xs.length],some (EvalOracle q),f,?_,?_,?_,?_⟩
  · simp [evalSem.declare_env,atGen,q]
  · apply (v_rel_l_simps.2.2.2.2.1 _ _ _ _).mpr
    refine ⟨env',?_,?_,env_rel_mono_rel _ _ _ _ (fun _ _ g => v_rel_forward _ _ _ _ g f) envs⟩
    · simp [v_to_env_id,v_to_nat,nat_to_v,xs,LENGTH]
      constructor <;> apply Int.ofNat_inj.mp <;> rw [numNonneg _ (by omega)]
    · simp [orac_s,lookup_env,get,Aux.oEL_eq,xs,LENGTH,List.getElem?_append_right]
  · refine ⟨_,q,rs,rfl,(forward_rules _ _ (Conv none []) (Conv none []) [] [] env env').2.2.2 _ _ ⟨rel,f⟩,
      rfl,custom,state,decode,compile,init,first,?_,?_,wf⟩
    · rw [here,len]
      simp [q,xs,LENGTH]
    · rw [len]; exact lt
  · refine ⟨rfl,?_⟩
    intro j l
    change j < o.generation at l
    change EL j q.envs = EL j o.envs
    have a : j < o.envs.length := Nat.lt_trans l lt
    have b : j < q.envs.length := by change j < LENGTH q.envs; rw [len]; exact a
    have w := get j
    rw [if_pos (by omega),Aux.oEL_eq,Aux.oEL_eq,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at w
    rw [Aux.EL_eq _ _ a,Aux.EL_eq _ _ b,Option.some.inj w]

/- HOL4: abort r <=> (case r of Rerr (Rabort a) => T
    | _ => F) -/
def abort {α β : Type} (r : result α β) : Prop :=
  match r with
  | .Rerr (.Rabort _) => True
  | _ => False

/- HOL4: abort (Rerr (Rabort a)) = T /\
  abort (Rerr (Rraise e)) = F /\
  abort (Rval v) = F

The three results have their own type variables in HOL4. -/
theorem abort_simps {α β γ δ ε ζ : Type} (a : semanticPrimitives.abort) (e : δ) (x : ε) :
    (abort (Rerr (Rabort a) : result α β) ↔ True) ∧
    (abort (Rerr (Rraise e) : result γ δ) ↔ False) ∧
    (abort (Rval x : result ε ζ) ↔ False) := by
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

/- HOL4: (!v. x = Rval v ==> P) /\ (!e. x = Rerr (Rraise e) ==> P) ==>
  (~ abort x ==> P) -/
theorem abort_imp_intro {α β : Type} (x : result α β) (P : Prop) :
    (∀ v, x = Rval v → P) ∧ (∀ e, x = Rerr (Rraise e) → P) → (¬ abort x → P) := by
  intro h k
  rcases x with a | (b|c)
  all_goals first | exact h.1 _ rfl | exact h.2 _ rfl | exact False.elim (k True.intro)

/- HOL4: env_rel x env env' ⇒ env'.c = env.c -/
theorem env_rel_imp_c {α : Type} (x : v → α → Prop) (env : sem_env v) (env' : sem_env α) :
    env_rel x env env' → env'.c = env.c := by
  exact fun h => h.1.symm

/- HOL4: env_rel R env env' ⇔
  env.c = env'.c ∧ nsAll2 (λid. R) env.v env'.v -/
theorem env_rel_nsAll2 {α : Type} (R : v → α → Prop) (env : sem_env v) (env' : sem_env α) :
    env_rel R env env' ↔ env.c = env'.c ∧ nsAll2 (fun _ => R) env.v env'.v := by
  simp only [env_rel,domAll]

/- HOL4: env_rel R env env' ∧
  open_dec_env path env = SOME opened ⇒
  ∃opened'.
    open_dec_env path env' = SOME opened' ∧
    env_rel R opened opened' -/
theorem env_rel_open_dec_env (R : v → v → Prop) (env env' : sem_env v) (path : List mlstring)
    (opened : sem_env v) :
    env_rel R env env' ∧ open_dec_env path env = some opened →
    ∃ opened', open_dec_env path env' = some opened' ∧ env_rel R opened opened' := by
  rw [env_rel_nsAll2]
  rintro ⟨⟨c,r⟩,h⟩
  unfold open_dec_env at *
  split at h <;> try contradiction
  rename_i a ha
  obtain ⟨b,hb,g⟩ := namespaceProps.nsAll2_after_nsOpen _ _ _ _ _ ⟨r,ha⟩
  split at h <;> try contradiction
  rename_i d hd
  cases h
  rw [hb,← c,hd]
  exact ⟨_,rfl,(env_rel_nsAll2 _ _ _).mpr ⟨rfl,g⟩⟩

/- HOL4: ∀n vs env.
    pmatch_list envC st (REPLICATE n Pany) vs env =
    if LENGTH vs = n then Match env else Match_type_error -/
theorem pmatch_list_REPLICATE_Pany (envC : «namespace» modN conN (Nat × stamp)) (st : List (store_v v)) :
    ∀ n vs env, semanticPrimitives.pmatch_list envC st (REPLICATE n Pany) vs env =
      if LENGTH vs = n then Match env else Match_type_error := by
  intro n
  induction n with
  | zero => intro vs env; cases vs <;> simp [REPLICATE,semanticPrimitives.pmatch_list,LENGTH]
  | succ n ih =>
    intro vs env
    cases vs <;> simp [REPLICATE, List.replicate_succ,semanticPrimitives.pmatch_list,
      semanticPrimitives.pmatch, LENGTH,ih]

/- HOL4: (∀c sa x y. v_rel es x y ∧ check_shape c sa x ⇒ check_shape c sa y) ∧
  (∀c sas xs ys.
     LIST_REL (v_rel es) xs ys ∧ check_shapes c sas xs ⇒ check_shapes c sas ys) -/
theorem v_rel_check_shape (es : eval_oracle_state) :
    (∀ c sa x y, v_rel es x y ∧ check_shape c sa x → check_shape c sa y) ∧
    (∀ c sas xs ys, LIST_REL (v_rel es) xs ys ∧ check_shapes c sas xs → check_shapes c sas ys) := by
  have many (c : «namespace» modN conN (Nat × stamp)) (sas : List shape_assert)
      (f : ∀ sa ∈ sas, ∀ x y, v_rel es x y ∧ check_shape c sa x → check_shape c sa y)
      (xs ys : List v) (r : LIST_REL (v_rel es) xs ys) (h : check_shapes c sas xs) :
      check_shapes c sas ys := by
    induction sas generalizing xs ys with
    | nil => cases xs <;> cases ys <;> simp_all [LIST_REL,check_shapes]
    | cons sa sas ih =>
      cases xs with
      | nil => simp [check_shapes] at h
      | cons x xs =>
        cases ys with
        | nil => simp [LIST_REL] at r
        | cons y ys =>
          exact ⟨f sa List.mem_cons_self x y ⟨r.1,h.1⟩,
            ih (fun t m => f t (List.mem_cons_of_mem _ m)) _ _ r.2 h.2⟩
  have go (c : «namespace» modN conN (Nat × stamp)) (z : shape_assert) :
      ∀ x y, v_rel es x y ∧ check_shape c z x → check_shape c z y := by
    apply (_root_.measure sizeOf).wf.induction z
    rintro sa ih x y ⟨r,h⟩
    cases sa with
    | AnyA => trivial
    | PrimA ty => exact (v_rel_check_type _ _ _ _ r).1.mp h
    | ConsA cn =>
      cases x <;> try (simp [check_shape,semanticPrimitives.pmatch] at h; done)
      rename_i tag xs
      obtain ⟨ys,rfl,g⟩ := (v_rel_l_simps.2.1 _ _ _ _).mp r
      have l := ((orIdx _ _ _).mp g).1
      cases tag <;> simp only [check_shape,semanticPrimitives.pmatch,pmatch_list_REPLICATE_Pany,l] at h ⊢ <;> exact h
    | TupleA sas =>
      cases x <;> try (simp [check_shape] at h; done)
      rename_i tag xs
      cases tag <;> try (simp [check_shape] at h; done)
      obtain ⟨ys,rfl,g⟩ := (v_rel_l_simps.2.1 _ _ _ _).mp r
      exact many _ _ (fun q m => ih q (by change sizeOf _ < sizeOf _; hol_decr)) _ _ g h
    | ListA sa =>
      rw [check_shape] at h ⊢
      split at h <;> try contradiction
      rename_i xs e
      obtain ⟨ys,eq,g⟩ := v_to_list _ _ _ _ ⟨e,r⟩
      rw [eq]
      have step := ih sa (by change sizeOf _ < sizeOf _; hol_decr)
      clear eq r e
      change EVERY _ ys
      induction xs generalizing ys with
      | nil => cases ys <;> simp_all [LIST_REL,EVERY]
      | cons a xs k =>
        cases ys with
        | nil => simp [LIST_REL] at g
        | cons b ys => exact ⟨step a b ⟨g.1,h.1⟩,k h.2 _ g.2⟩
  exact ⟨go,fun c sas xs ys h => many c sas (fun sa _ => go c sa) _ _ h.1 h.2⟩

/- HOL4: (! ^s env exps s' res es t env'.
  evaluate s env exps = (s', res) /\
  s_rel ^ci s t /\
  env_rel (v_rel (orac_s t.eval_state)) env env' /\
  res <> Rerr (Rabort Rtype_error) ==>
  ? es' t' res'.
  evaluate t env' exps = (t', res') /\
  s_rel ci s' t' /\
  es' = orac_s t'.eval_state /\
  result_rel (LIST_REL (v_rel es')) (v_rel es') res res' /\
  es_forward (orac_s t.eval_state) es' /\
  (~ abort res' ==> es_stack_forward (orac_s t.eval_state) es'))
  /\
  (! ^s env x pes err_x s' res es t env' y err_y.
  evaluate_match s env x pes err_x = (s', res) /\
  s_rel ci s t /\
  es = orac_s t.eval_state /\
  env_rel (v_rel es) env env' /\
  v_rel es x y /\
  v_rel es err_x err_y /\
  res <> Rerr (Rabort Rtype_error) ==>
  ?es' t' res'.
  evaluate_match t env' y pes err_y = (t', res') /\
  s_rel ci s' t' /\
  es' = orac_s t'.eval_state /\
  result_rel (LIST_REL (v_rel es')) (v_rel es') res res' /\
  es_forward es es' /\
  (~ abort res' ==> es_stack_forward es es'))
  /\
  (! ^s env decs s' res t env'.
  evaluate_decs s env decs = (s', res) /\
  s_rel ci s t /\
  env_rel (v_rel (orac_s t.eval_state)) env env' /\
  res <> Rerr (Rabort Rtype_error) ==>
  ?es' t' res'.
  evaluate_decs t env' decs = (t', res') /\
  s_rel ci s' t' /\
  es' = orac_s t'.eval_state /\
  result_rel (env_rel (v_rel es')) (v_rel es') res res' /\
  es_forward (orac_s t.eval_state) es' /\
  (~ abort res' ==> es_stack_forward (orac_s t.eval_state) es'))

The unused bound variable `es` of the first conjunct has a type variable of its own in HOL4. -/
end source_eval_oracleProof

namespace Aux.M9PartD
open HOL misc ast «namespace» source_eval_oracleProof
open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation abort
open semanticPrimitivesProps (sv_rel result_rel exc_rel)
open evalSem (eval_oracle_state evaluate_decs)
section
variable {config φ : Type} {ci : compiler_instance config} {s t u w : evalSem.state φ}
  {o p q : eval_oracle_state}

abbrev valuesAt (o : eval_oracle_state) := LIST_REL (v_rel o)
abbrev envAt (o : eval_oracle_state) := env_rel (v_rel o)
abbrev oracleOf (s : evalSem.state φ) := orac_s s.eval_state

def simOut {α : Type} (ci : compiler_instance config) (R : eval_oracle_state → α → α → Prop)
    (t s : evalSem.state φ) (r : result α v) (ev : evalSem.state φ × result α v) : Prop :=
  ∃ w a, ev = (w,a) ∧ s_rel ci s w ∧
    result_rel (R (oracleOf w)) (v_rel (oracleOf w)) r a ∧
    es_forward (oracleOf t) (oracleOf w) ∧ (¬ abort a → es_stack_forward (oracleOf t) (oracleOf w))

theorem simSame {α : Type} {R : eval_oracle_state → α → α → Prop} {x y : result α v}
    (sr : s_rel ci s t) (r : result_rel (R (oracleOf t)) (v_rel (oracleOf t)) x y) :
    simOut ci R t s x (t,y) :=
  ⟨_,_,rfl,sr,r,es_forward_refl _,fun _ => es_stack_forward_refl _⟩

theorem simBefore {α : Type} {R : eval_oracle_state → α → α → Prop} {x : result α v}
    {ev : evalSem.state φ × result α v}
    (a : es_forward (oracleOf t) (oracleOf w)) (b : es_stack_forward (oracleOf t) (oracleOf w))
    (h : simOut ci R w s x ev) : simOut ci R t s x ev := by
  obtain ⟨z,r,e,g,k,l,m⟩ := h
  exact ⟨_,_,e,g,k,es_forward_trans _ _ _ ⟨a,l⟩,fun n => es_stack_forward_trans _ _ _ ⟨b,m n⟩⟩

theorem laterEnv {m m'} (a : es_forward o p) (h : envAt o m m') : envAt p m m' :=
  env_rel_mono_rel _ _ _ _ (fun _ _ k => v_rel_forward _ _ _ _ k a) h

theorem valRes {α β : Type} {R : α → β → Prop} {x r}
    (h : result_rel R (v_rel o) (Rval x) r) : ∃ y, r = Rval y ∧ R x y := by
  cases r <;> simp_all [result_rel]

theorem errRes {α β : Type} {R : α → β → Prop} {x r}
    (h : result_rel R (v_rel o) (Rerr x) r) : ∃ y, r = Rerr y ∧ exc_rel (v_rel o) x y := by
  cases r <;> simp_all [result_rel]

theorem oneHead {xs ys m e} (run : evalSem.evaluate s m [e] = (u,Rval xs))
    (h : valuesAt o xs ys) : v_rel o (HD xs) (HD ys) := by
  obtain ⟨x,rfl⟩ := evalSemProps.evaluate_sing _ _ _ _ _ run
  obtain ⟨y,_,rfl,a,_⟩ := Aux.consRelated h
  exact a

theorem orRev {xs ys} (h : valuesAt o xs ys) : valuesAt o (REVERSE xs) (REVERSE ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | trivial | contradiction
  | cons x xs ih =>
    obtain ⟨y,ys,rfl,a,g⟩ := Aux.consRelated h
    simp only [REVERSE,List.reverse_cons]
    exact Aux.relatedAppend (u := [x]) (w := [y]) ⟨a,trivial⟩ (ih g)

theorem emptyAt {c} : envAt o ⟨nsEmpty,c⟩ ⟨nsEmpty,c⟩ := by
  simp [envAt,env_rel,namespaceProps.nsLookup_nsEmpty]

theorem bindAt {m m' : sem_env v} {x y} (n) (h : envAt o m m') (r : v_rel o x y) :
    envAt o {m with v := nsBind n x m.v} {m' with v := nsBind n y m'.v} :=
  env_rel_add_nsBind _ m m' _ _ _ _ _ ⟨h,r⟩

theorem recursiveAt {m m' b b' : sem_env v} (fs) (h : envAt o m m') (k : envAt o b b') :
    envAt o {b with v := build_rec_env fs m b.v} {b' with v := build_rec_env fs m' b'.v} := by
  unfold build_rec_env
  generalize fs = gs at *
  suffices ∀ l : List (varN × varN × exp),
      envAt o ⟨FOLDR (fun (f,_,_) a => nsBind f (Recclosure m gs f) a) b.v l,b.c⟩
        ⟨FOLDR (fun (f,_,_) a => nsBind f (Recclosure m' gs f) a) b'.v l,b'.c⟩ from this gs
  intro l
  induction l with
  | nil => exact k
  | cons a l ih =>
    rcases a with ⟨f,x,e⟩
    exact bindAt f ih ((v_rel_l_simps.2.2.2.2.2.1 ..).mpr ⟨m',rfl,h⟩)

theorem appAt {xs ys m e} (h : valuesAt o xs ys)
    (g : do_opapp xs = some (m,e)) :
    ∃ m', do_opapp ys = some (m',e) ∧ envAt o m m' := by
  unfold do_opapp at g
  split at g <;> try contradiction
  · obtain ⟨f,_,rfl,hf,k⟩ := Aux.consRelated h
    obtain ⟨y,_,rfl,hy,l⟩ := Aux.consRelated k
    obtain rfl := Aux.nilRelated l
    obtain ⟨m',rfl,r⟩ := (v_rel_l_simps.2.2.2.2.2.2 ..).mp hf
    cases g
    exact ⟨_,rfl,bindAt _ r hy⟩
  · rename_i env fs n x
    obtain ⟨f,_,rfl,hf,k⟩ := Aux.consRelated h
    obtain ⟨y,_,rfl,hy,l⟩ := Aux.consRelated k
    obtain rfl := Aux.nilRelated l
    obtain ⟨m',rfl,r⟩ := (v_rel_l_simps.2.2.2.2.2.1 ..).mp hf
    split at g <;> try contradiction
    rename_i ok
    split at g <;> try contradiction
    rename_i a z eq
    cases g
    exact ⟨_,by simp only [do_opapp,if_pos ok,eq],bindAt a (recursiveAt fs r r) hy⟩

theorem thunkAt {xs ys} (sr : s_rel ci s t) (h : valuesAt (oracleOf t) xs ys) :
    (dest_thunk xs s.refs = NotThunk → dest_thunk ys t.refs = NotThunk) ∧
    ∀ m x, dest_thunk xs s.refs = IsThunk m x →
      ∃ y, dest_thunk ys t.refs = IsThunk m y ∧ v_rel (oracleOf t) x y := by
  rcases xs with _|⟨x,_|⟨z,l⟩⟩
  · obtain rfl := Aux.nilRelated h
    simp [dest_thunk]
  · obtain ⟨y,_,rfl,r,k⟩ := Aux.consRelated h
    obtain rfl := Aux.nilRelated k
    cases r with
    | env e _ _ _ _ _ => rw [v_to_env_id_SOME _ _ e]; simp [dest_thunk]
    | @loc b n =>
      have g := s_rel_store_lookup ci s t n n _ ⟨sr,rfl,rfl⟩
      cases a : semanticPrimitives.store_lookup n s.refs <;> rw [a] at g
      · simp [dest_thunk,a]
      rename_i z
      cases c : semanticPrimitives.store_lookup n t.refs <;> rw [c] at g <;> try contradiction
      rename_i w
      cases z <;> cases w <;> simp only [OPTREL,sv_rel] at g <;> try contradiction
      all_goals try simp [dest_thunk,a,c]
      obtain ⟨rfl,r⟩ := g
      rename_i mode x y
      cases mode <;> by_cases hb : b <;> simp [dest_thunk,a,c,hb,r,oracleOf]
    | _ => simp [dest_thunk]
  · obtain ⟨y,_,rfl,_,k⟩ := Aux.consRelated h
    obtain ⟨u,_,rfl,_⟩ := Aux.consRelated k
    simp [dest_thunk]

theorem refsAt {xs ys} (sr : s_rel ci s t)
    (h : LIST_REL (sv_rel (v_rel (oracleOf t))) xs ys) :
    s_rel ci {s with refs := xs} {t with refs := ys} := by
  obtain ⟨d,o,_,rfl,_,k⟩ := sr
  exact ⟨d,o,ys,rfl,h,k⟩

theorem thunkUpdateAt {xs ys vs ws refs} (sr : s_rel ci s t)
    (h : valuesAt (oracleOf t) xs ys) (g : valuesAt (oracleOf t) vs ws)
    (e : update_thunk xs s.refs vs = some refs) :
    ∃ rs, update_thunk ys t.refs ws = some rs ∧ s_rel ci {s with refs := refs} {t with refs := rs} := by
  unfold update_thunk at e
  split at e <;> try contradiction
  rename_i b n x
  obtain ⟨z,_,rfl,hz,k⟩ := Aux.consRelated h
  obtain rfl := Aux.nilRelated k
  obtain rfl := (v_rel_l_simps.2.2.1 ..).mp hz
  obtain ⟨y,_,rfl,hy,j⟩ := Aux.consRelated g
  obtain rfl := Aux.nilRelated j
  split at e <;> try contradiction
  rename_i nb
  split at e <;> try contradiction
  rename_i d
  have d' := (thunkAt sr (xs := [x]) (ys := [y]) ⟨hy,trivial⟩).1 d
  have rel : LIST_REL (sv_rel (v_rel (oracleOf t))) s.refs t.refs := by
    obtain ⟨_,_,_,rfl,r,_⟩ := sr
    exact r
  obtain ⟨rs,r,w⟩ := store_assign _ _ _ (.Thunk Evaluated y) _ _ _ ⟨e,rel,rfl,hy⟩
  exact ⟨rs,by simp [update_thunk,nb,d',w],refsAt sr r⟩

theorem hdLater {xs ys} (a : es_forward o p) (r : valuesAt o xs ys) : valuesAt p xs ys :=
  orMono (fun _ _ k => v_rel_forward _ _ _ _ k a) r

theorem nilCon (o : eval_oracle_state) (c) : v_rel o (Conv c []) (Conv c []) :=
  .conv rfl (by simp [LENGTH])

theorem bindListAt {xs ys m m'} (h : envAt o m m') (k : LIST_REL (RPROD Eq (v_rel o)) xs ys) :
    envAt o {m with v := nsAppend (alist_to_ns xs) m.v}
      {m' with v := nsAppend (alist_to_ns ys) m'.v} := by
  rw [alist_to_ns_to_bind2,alist_to_ns_to_bind2]
  apply env_rel_nsAppend _ m m' _ _ _ _ ⟨?_,h⟩
  apply env_rel_add_nsBindList _ m m' _ _ _ _ ⟨?_,k⟩
  rw [h.1]
  exact emptyAt

end
end Aux.M9PartD

namespace source_eval_oracleProof
open _root_.Aux.M9PartD
open HOL misc ast «namespace»
open mlstring (mlstring)
open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation abort
open semanticPrimitivesProps (sv_rel)
open evalSem (compiler_args compiler_fun eval_decs_state eval_oracle_fun eval_oracle_state eval_state
  EvalDecs EvalOracle EvalRun EvalPending lookup_env compiler_agrees evaluate_decs)

open semanticPrimitivesProps (result_rel exc_rel)
set_option maxHeartbeats 6000000 in
theorem eval_simulation {α config φ : Type} [Nonempty α] (ci : compiler_instance config) :
    (∀ (s : evalSem.state φ) env exps s' res (_es : α) t env',
      evalSem.evaluate s env exps = (s', res) ∧
      s_rel ci s t ∧
      env_rel (v_rel (orac_s t.eval_state)) env env' ∧
      res ≠ Rerr (Rabort Rtype_error) →
      ∃ es' t' res',
        evalSem.evaluate t env' exps = (t', res') ∧
        s_rel ci s' t' ∧
        es' = orac_s t'.eval_state ∧
        semanticPrimitivesProps.result_rel (LIST_REL (v_rel es')) (v_rel es') res res' ∧
        es_forward (orac_s t.eval_state) es' ∧
        (¬ abort res' → es_stack_forward (orac_s t.eval_state) es')) ∧
    (∀ (s : evalSem.state φ) env x pes err_x s' res es t env' y err_y,
      evalSem.evaluate_match s env x pes err_x = (s', res) ∧
      s_rel ci s t ∧
      es = orac_s t.eval_state ∧
      env_rel (v_rel es) env env' ∧
      v_rel es x y ∧
      v_rel es err_x err_y ∧
      res ≠ Rerr (Rabort Rtype_error) →
      ∃ es' t' res',
        evalSem.evaluate_match t env' y pes err_y = (t', res') ∧
        s_rel ci s' t' ∧
        es' = orac_s t'.eval_state ∧
        semanticPrimitivesProps.result_rel (LIST_REL (v_rel es')) (v_rel es') res res' ∧
        es_forward es es' ∧
        (¬ abort res' → es_stack_forward es es')) ∧
    (∀ (s : evalSem.state φ) env decs s' res t env',
      evaluate_decs s env decs = (s', res) ∧
      s_rel ci s t ∧
      env_rel (v_rel (orac_s t.eval_state)) env env' ∧
      res ≠ Rerr (Rabort Rtype_error) →
      ∃ es' t' res',
        evaluate_decs t env' decs = (t', res') ∧
        s_rel ci s' t' ∧
        es' = orac_s t'.eval_state ∧
        semanticPrimitivesProps.result_rel (env_rel (v_rel es')) (v_rel es') res res' ∧
        es_forward (orac_s t.eval_state) es' ∧
        (¬ abort res' → es_stack_forward (orac_s t.eval_state) es')) := by
  by_cases ne : Nonempty φ
  case neg =>
    refine ⟨?_,?_,?_⟩ <;> intro s <;> exact (ne ⟨s.ffi.ffi_state⟩).elim
  letI := ne
  let P := fun n (s : evalSem.state φ) m xs => ∀ u r, s.clock ≤ n →
    evalSem.evaluate s m xs = (u,r) → ∀ t m', s_rel ci s t → envAt (oracleOf t) m m' →
    r ≠ Rerr (Rabort Rtype_error) → simOut ci valuesAt t u r (evalSem.evaluate t m' xs)
  let Q := fun n (s : evalSem.state φ) m x ps v => ∀ u r, s.clock ≤ n →
    evalSem.evaluate_match s m x ps v = (u,r) → ∀ t m' x' v', s_rel ci s t → envAt (oracleOf t) m m' →
    v_rel (oracleOf t) x x' → v_rel (oracleOf t) v v' →
    r ≠ Rerr (Rabort Rtype_error) → simOut ci valuesAt t u r (evalSem.evaluate_match t m' x' ps v')
  let R := fun n (s : evalSem.state φ) m xs => ∀ u r, s.clock ≤ n →
    evaluate_decs s m xs = (u,r) → ∀ t m', s_rel ci s t → envAt (oracleOf t) m m' →
    r ≠ Rerr (Rabort Rtype_error) → simOut ci envAt t u r (evaluate_decs t m' xs)
  have all : ∀ n : Nat, (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) ∧
      (∀ s m ds, R n s m ds) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have E : (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) := by
        apply evalSem.evaluate_ind
        obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := evalSem.evaluate_def (φ := φ)
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro s m u r l f t m' sr er ok
          rw [e0] at f ⊢
          cases f; exact simSame sr trivial
        · rintro s m a b xs ⟨g,h⟩ u r l f t m' sr er ok
          rw [e1] at f ⊢
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            have hr := oneHead ev vr
            have mw := laterEnv fw er
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            split at f
            · rename_i z vs' run
              cases f
              obtain ⟨w',a',e',sw',rr',fw',stack'⟩ := g _ _ ev _ _ le run _ _ sw mw (by simp)
              obtain ⟨us,rfl,k⟩ := valRes rr'
              apply simBefore fw st
              simp only [e']
              exact ⟨_,_,rfl,sw',⟨v_rel_forward _ _ _ _ hr fw',k⟩,fw',stack'⟩
            · rename_i z ex run
              cases f
              obtain ⟨w',a',e',sw',rr',fw',stack'⟩ := g _ _ ev _ _ le run _ _ sw mw ok
              obtain ⟨u',rfl,k⟩ := errRes rr'
              apply simBefore fw st
              simp only [e']
              exact ⟨_,_,rfl,sw',k,fw',stack'⟩
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · intro s m a u r l f t m' sr er ok
          rw [e2] at f ⊢
          cases f; exact simSame sr ⟨v_rel.litv,trivial⟩
        · intro s m a h u r l f t m' sr er ok
          rw [e3] at f ⊢
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            have hr := oneHead ev vr
            have mw := laterEnv fw er
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            cases f
            exact ⟨_,_,rfl,sw,hr,fw,fun _ => st⟩
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · rintro s m a ps ⟨g,h⟩ u r l f t m' sr er ok
          rw [e4] at f ⊢
          split at f
          · rename_i q vs ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            exact ⟨_,_,rfl,sw,vr,fw,stack⟩
          · rename_i q x ev
            split at f <;> try (cases f; contradiction)
            rename_i yes
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ex,rfl,k⟩ := errRes rr
            cases ex <;> simp only [exc_rel] at k <;> try contradiction
            rename_i y
            have mw := laterEnv fw er
            have check := can_pmatch_all _ _ _ _ _ _ _ _ ⟨yes,sw,mw,k⟩
            simp only [e,if_pos check]
            apply simBefore fw (stack (by simp [abort]))
            exact g _ _ ⟨ev,yes⟩ _ _ (Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l)
              f _ _ _ _ sw mw k k ok
          · rename_i q a ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex,rfl,k⟩ := errRes rr
            cases ex <;> simp only [exc_rel] at k <;> try contradiction
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · intro s m c xs h u r l f t m' sr er ok
          rw [e5] at f ⊢
          rw [← er.1]
          split at f <;> try (cases f; contradiction)
          rename_i yes
          rw [if_pos yes]
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h yes _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            split at f <;> try (cases f; contradiction)
            rename_i x conv
            cases f
            have build : ∃ y, build_conv m.c c (REVERSE ys) = some y ∧ v_rel (oracleOf w) x y := by
              have rel := orRev vr
              cases c with
              | none =>
                cases conv
                exact ⟨_,rfl,(v_rel_l_simps.2.1 ..).mpr ⟨_,rfl,rel⟩⟩
              | some nm =>
                simp only [build_conv] at conv ⊢
                split at conv <;> try contradiction
                cases conv
                exact ⟨_,rfl,(v_rel_l_simps.2.1 ..).mpr ⟨_,rfl,rel⟩⟩
            obtain ⟨y,eq,k⟩ := build
            simp only [eq]
            exact ⟨_,_,rfl,sw,⟨k,trivial⟩,fw,fun _ => st⟩
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h yes _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · intro s m a u r l f t m' sr er ok
          rw [e6] at f ⊢
          split at f <;> try (cases f; contradiction)
          rename_i x eq
          obtain ⟨y,ey,k⟩ := env_rel_nsLookup_v _ _ _ _ _ ⟨er,eq⟩
          cases f; rw [ey]
          exact simSame sr ⟨k,trivial⟩
        · intro s m a b u r l f t m' sr er ok
          rw [e7] at f ⊢
          cases f
          exact simSame sr ⟨(v_rel_l_simps.2.2.2.2.2.2 ..).mpr ⟨m',rfl,er⟩,trivial⟩
        · rintro s m o xs ⟨_,_,h⟩ u r l f t m' sr er ok
          rw [e8] at f ⊢
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            apply simBefore fw st
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            obtain ⟨clk,dec⟩ := s_rel_clock _ _ _ sw
            have rv := orRev vr
            have E0 := fun (p : evalSem.state φ) (lt : p.clock < q.clock) =>
              (ih _ (Nat.lt_of_lt_of_le lt le)).1 p
            have D0 := fun (p : evalSem.state φ) (lt : p.clock < q.clock) =>
              (ih _ (Nat.lt_of_lt_of_le lt le)).2.2 p
            simp only
            split at f
            · rename_i op
              rw [if_pos op]
              split at f <;> try (cases f; contradiction)
              rename_i m1 x app
              obtain ⟨m2,eq,em⟩ := appAt rv app
              simp only [eq,← clk]
              split at f
              · rename_i zero
                cases f
                rw [if_pos zero]
                exact simSame sw rfl
              · rename_i nz
                rw [if_neg nz]
                exact E0 (evalSem.dec_clock q) (by simp [evalSem.dec_clock]; omega) _ _ _ _
                  (Nat.le_refl _) f _ _ dec em ok
            rename_i op
            rw [if_neg op]
            split at f
            · rename_i th
              rw [if_pos th]
              split at f <;> try (cases f; contradiction)
              · rename_i v d
                obtain ⟨v',d',r⟩ := (thunkAt sw rv).2 _ _ d
                cases f
                rw [d']
                exact simSame sw ⟨r,trivial⟩
              · rename_i v d
                obtain ⟨v',d',r⟩ := (thunkAt sw rv).2 _ _ d
                simp only [d']
                split at f <;> try (cases f; contradiction)
                rename_i m1 x app
                obtain ⟨m2,eq,em⟩ := appAt (xs := [v,Conv none []]) (ys := [v',Conv none []]) (o := oracleOf w)
                  ⟨r,nilCon _ _,trivial⟩ app
                simp only [eq,← clk]
                split at f
                · rename_i zero
                  cases f
                  rw [if_pos zero]
                  exact simSame sw rfl
                rename_i nz
                rw [if_neg nz]
                have ea := E0 (evalSem.dec_clock q) (by simp [evalSem.dec_clock]; omega) m1 [x]
                split at f
                · rename_i u1 us run
                  obtain ⟨u2,res',run',su,rr',fu,sk⟩ := ea _ _ (Nat.le_refl _) run _ _ dec em (by simp)
                  obtain ⟨us',rfl,vu⟩ := valRes rr'
                  split at f <;> try (cases f; contradiction)
                  rename_i refs upd
                  obtain ⟨rs,upd',su'⟩ := thunkUpdateAt su (hdLater fu rv) vu upd
                  cases f
                  simp only [run',upd']
                  exact ⟨_,_,rfl,su',vu,fu,sk⟩
                · rename_i u1 ex run
                  cases f
                  obtain ⟨u2,res',run',su,rr',fu,sk⟩ := ea _ _ (Nat.le_refl _) run _ _ dec em ok
                  obtain ⟨ex',rfl,ru⟩ := errRes rr'
                  rw [run']
                  exact ⟨_,_,rfl,su,ru,fu,sk⟩
            rename_i th
            rw [if_neg th]
            split at f
            · rename_i eval
              rw [if_pos eval]
              obtain ⟨i1,i2,f1,f2,r1,r2,p1,p2⟩ := s_rel_do_eval_init (ffi := φ) _ _ _ sw
              obtain ⟨a1,a2⟩ := s_rel_not_EvalRun _ _ _ sw
              simp only [i1,f1,r1,evalSemProps.do_eval_res_not_EvalRun q _ ⟨a1,p1⟩] at f
              simp only [i2,f2,r2,evalSemProps.do_eval_res_not_EvalRun w _ ⟨a2,p2⟩]
              generalize de : evalSem.do_eval (REVERSE vs) q.eval_state = ans at f
              rcases ans with _|⟨m1,ds,es1⟩
              · cases f; contradiction
              obtain ⟨m2,es2,fo,de',em,se,reset⟩ := do_eval_sim _ _ _ _ _ _ _ _ ⟨de,sw,vr⟩
              let q1 := {q with eval_state := es1,ptr_eq_oracle := shift_seq 1 q.ptr_eq_oracle}
              let w1 := {w with eval_state := es2,ptr_eq_oracle := shift_seq 1 w.ptr_eq_oracle}
              have se1 : s_rel ci q1 w1 := (s_rel_ptr_eq_oracle _ _ _ se).2
              simp only at f
              simp only [de']
              split at f
              · rename_i zero
                cases f; rw [if_pos (show w.clock = 0 by rw [← clk]; exact zero)]
                exact ⟨_,_,rfl,se1,rfl,fo,by simp [abort]⟩
              rename_i nz
              rw [if_neg (show w.clock ≠ 0 by rw [← clk]; exact nz)]
              have da := D0 (evalSem.dec_clock q1) (by simp [q1,evalSem.dec_clock]; omega) m1 ds
              have ss := (s_rel_clock _ _ _ se1).2
              split at f
              · rename_i u1 env run
                obtain ⟨u2,res',run',su,rr',fu,sk⟩ := da _ _ (Nat.le_refl _) run _ _ ss em (by simp)
                obtain ⟨env',rfl,re⟩ := valRes rr'
                have sk' := sk (by simp [abort])
                split at f <;> try (cases f; contradiction)
                rename_i x a decl
                obtain ⟨x',b,fd,decl',rx,sd,sd'⟩ := declare_env_sim _ _ _ _ _ _ _
                  ⟨decl,su,env_rel_extend_dec_env _ _ _ _ _ ⟨re,laterEnv fu em⟩⟩
                cases f
                have fw2 := es_forward_trans _ _ _ ⟨fu,fd⟩
                obtain ⟨fr,sr',ss'⟩ := reset _ _ ⟨sd,fw2,es_stack_forward_trans _ _ _ ⟨sk',sd'⟩⟩
                rw [run']
                simp only [decl']
                exact ⟨_,_,rfl,sr',⟨v_rel_forward _ _ _ _ rx fr,trivial⟩,
                  es_forward_trans _ _ _ ⟨fo,es_forward_trans _ _ _ ⟨fw2,fr⟩⟩,fun _ => ss'⟩
              · rename_i u1 x run
                cases f
                obtain ⟨u2,res',run',su,rr',fu,sk⟩ := da _ _ (Nat.le_refl _) run _ _ ss em (by simp)
                obtain ⟨ex,rfl,re⟩ := errRes rr'
                cases ex <;> simp only [exc_rel] at re <;> try contradiction
                obtain ⟨fr,sr',ss'⟩ := reset _ _ ⟨su,fu,sk (by simp [abort])⟩
                rw [run']
                exact ⟨_,_,rfl,sr',v_rel_forward _ _ _ _ re fr,
                  es_forward_trans _ _ _ ⟨fo,es_forward_trans _ _ _ ⟨fu,fr⟩⟩,fun _ => ss'⟩
              · rename_i u1 x run
                cases f
                obtain ⟨u2,res',run',su,rr',fu,sk⟩ := da _ _ (Nat.le_refl _) run _ _ ss em (by simpa using ok)
                obtain ⟨ex,rfl,re⟩ := errRes rr'
                cases ex <;> simp only [exc_rel] at re <;> try contradiction
                rw [run']
                exact ⟨_,_,rfl,su,re,es_forward_trans _ _ _ ⟨fo,fu⟩,by simp [abort]⟩
            rename_i eval
            rw [if_neg eval]
            split at f
            · rename_i ptr
              rw [if_pos ptr]
              split at f <;> try (cases f; contradiction)
              rename_i x y eq
              rw [eq] at rv
              obtain ⟨x',_,ex,rx,k⟩ := Aux.consRelated rv
              obtain ⟨y',_,ey,ry,j⟩ := Aux.consRelated k
              rw [ey,Aux.nilRelated j] at ex
              split at f <;> try (cases f; contradiction)
              rename_i b cmp
              cases f
              simp only [ex,(source_eval_oracleProof.do_eq _).1 _ _ _ _ _ ⟨cmp,rx,ry⟩]
              obtain ⟨d,o',rs,rfl,k'⟩ := sw
              exact ⟨_,_,rfl,⟨d,o',rs,rfl,k'⟩,⟨(v_rel_Boolv ..).mpr rfl,trivial⟩,
                es_forward_refl _,fun _ => es_stack_forward_refl _⟩
            · rename_i ptr
              rw [if_neg ptr]
              split at f <;> try (cases f; contradiction)
              rename_i rs ffi r0 app
              cases f
              obtain ⟨_,rs',r',_,rfl,g,k,rr'⟩ := do_app_sim (β := Unit) _ _ _ _ _ _ _ _ _
                ⟨app,sw,vr,by rintro rfl; exact ok rfl⟩
              rw [g]
              obtain ⟨d,o',_,rfl,_,rst⟩ := sw
              refine ⟨_,_,rfl,⟨d,o',rs',rfl,k,rst⟩,?_,es_forward_refl _,fun _ => es_stack_forward_refl _⟩
              cases r0 <;> cases r' <;> simp only [result_rel] at rr' <;> try contradiction
              · exact ⟨rr',trivial⟩
              · exact rr'
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · rintro s m a b c ⟨g,h⟩ u r l f t m' sr er ok
          rw [e9] at f ⊢
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            have hr := oneHead ev vr
            have mw := laterEnv fw er
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            have dl : ∀ op x y, v_rel (oracleOf w) x y → do_log op x c ≠ none → y = x := by
              intro op x y k
              unfold do_log
              split
              · rename_i a
                rcases a with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => (v_rel_Boolv ..).mp k
              · split
                · rename_i a
                  rcases a with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact fun _ => (v_rel_Boolv ..).mp k
                · simp
            split at f <;> try (cases f; contradiction)
            · rename_i x run
              have same := dl a _ _ hr (by rw [run]; simp)
              simp only [same,run]
              exact simBefore fw st (g _ _ _ ⟨ev,run⟩ _ _ le f _ _ sw mw ok)
            · rename_i x run
              have same := dl a _ _ hr (by rw [run]; simp)
              simp only [same,run]
              cases f
              have eq : x = HD vs := by
                unfold do_log at run
                split at run <;> try (cases run; done)
                split at run <;> cases run; rfl
              subst x
              rw [same] at hr
              exact ⟨_,_,rfl,sw,⟨hr,trivial⟩,fw,fun _ => st⟩
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · rintro s m a b c ⟨g,h⟩ u r l f t m' sr er ok
          rw [e10] at f ⊢
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            have hr := oneHead ev vr
            have mw := laterEnv fw er
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            split at f <;> try (cases f; contradiction)
            rename_i x run
            have same : HD ys = HD vs := by
              unfold do_if at run
              split at run
              · rename_i eq
                rw [eq] at hr ⊢
                exact (v_rel_Boolv ..).mp hr
              · split at run <;> try contradiction
                rename_i eq
                rw [eq] at hr ⊢
                exact (v_rel_Boolv ..).mp hr
            simp only [same,run]
            exact simBefore fw st (g _ _ _ ⟨ev,run⟩ _ _ le f _ _ sw mw ok)
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · rintro s m a b ⟨g,h⟩ u r l f t m' sr er ok
          rw [e11] at f ⊢
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            have hr := oneHead ev vr
            have mw := laterEnv fw er
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            split at f <;> try (cases f; contradiction)
            rename_i yes
            have check := can_pmatch_all _ _ _ _ _ _ _ _ ⟨yes,sw,mw,hr⟩
            simp only [if_pos check]
            exact simBefore fw st (g _ _ ⟨ev,yes⟩ _ _ le f _ _ _ _ sw mw hr (nilCon _ _) ok)
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · rintro s m a b c ⟨g,h⟩ u r l f t m' sr er ok
          rw [e12] at f ⊢
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            have hr := oneHead ev vr
            have mw := laterEnv fw er
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            apply simBefore fw st
            apply g _ _ ev _ _ le f _ _ sw _ ok
            cases a
            · exact mw
            · exact bindAt _ mw hr
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · intro s m a b h u r l f t m' sr er ok
          rw [e13] at f ⊢
          split at f <;> try (cases f; contradiction)
          rename_i yes
          rw [if_pos yes]
          exact h yes _ _ l f _ _ sr (recursiveAt _ er er) ok
        · intro s m a b h u r l f t m' sr er ok
          rw [e14] at f ⊢
          exact h _ _ l f _ _ sr er ok
        · intro s m a b h u r l f t m' sr er ok
          rw [e15] at f ⊢
          exact h _ _ l f _ _ sr er ok
        · intro s m a b h u r l f t m' sr er ok
          rw [e16] at f ⊢
          split at f <;> try (cases f; contradiction)
          rename_i z eq
          obtain ⟨w,k,rel⟩ := env_rel_open_dec_env _ _ _ _ _ ⟨er,eq⟩
          rw [k]
          exact h _ eq _ _ l f _ _ sr (env_rel_extend_dec_env _ _ _ _ _ ⟨rel,er⟩) ok
        · intro s m a b h u r l f t m' sr er ok
          rw [e17] at f ⊢
          split at f
          · rename_i q vs ev
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
            obtain ⟨ys,rfl,vr⟩ := valRes rr
            have st := stack (by simp [abort])
            rw [e]
            have hr := oneHead ev vr
            have mw := laterEnv fw er
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            split at f <;> try (cases f; contradiction)
            rename_i yes
            cases f
            have chk := (v_rel_check_shape _).1 _ _ _ _ ⟨hr,yes⟩
            simp only [← er.1,if_pos chk]
            exact ⟨_,_,rfl,sw,vr,fw,stack⟩
          · rename_i q ex ev
            cases f
            obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
            obtain ⟨ex',rfl,k⟩ := errRes rr
            rw [e]
            exact ⟨_,_,rfl,sw,k,fw,stack⟩
        · intro s m a b u r l f t m' x' v' sr er hx hv ok
          rw [e18] at f ⊢
          cases f; exact simSame sr hv
        · rintro s m x p a ps v ⟨g,h⟩ u r l f t m' x' v' sr er hx hv ok
          rw [e19] at f ⊢
          split at f <;> try (cases f; contradiction)
          rename_i yes
          rw [if_pos yes]
          split at f
          · rename_i eq
            have eq' := pmatch_drule_form ci _ _ _ _ _ _ _ _ ⟨eq,sr,er,hx⟩
            simp only [match_result_rel] at eq'
            rw [eq']
            exact h ⟨yes,eq⟩ _ _ l f _ _ _ _ sr er hx hv ok
          · cases f; contradiction
          · rename_i bs eq
            obtain ⟨bs',eq',k⟩ := pmatch_drule_form ci _ _ _ _ _ _ _ _ ⟨eq,sr,er,hx⟩
            rw [eq']
            exact g _ ⟨yes,eq⟩ _ _ l f _ _ sr (bindListAt er k) ok
      refine ⟨E.1,E.2,?_⟩
      apply evalSem.evaluate_decs_ind
      obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := evalSem.evaluate_decs_def (φ := φ)
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro s m u r l f t m' sr er ok
        rw [d0] at f ⊢
        cases f; exact simSame sr emptyAt
      · rintro s m a b xs ⟨g,h⟩ u r l f t m' sr er ok
        rw [d1] at f ⊢
        split at f
        · rename_i q vs ev
          obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
          obtain ⟨ys,rfl,vr⟩ := valRes rr
          have st := stack (by simp [abort])
          rw [e]
          have mw := laterEnv fw er
          have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
          split at f
          rename_i z result run
          cases f
          have nr : result ≠ Rerr (Rabort Rtype_error) := by rintro rfl; exact ok rfl
          obtain ⟨w',a',e',sw',rr',fw',st'⟩ := g _ _ ev _ _ le run _ _ sw
            (env_rel_extend_dec_env _ _ _ _ _ ⟨vr,mw⟩) nr
          apply simBefore fw st
          simp only [e']
          cases result <;> cases a' <;> simp only [result_rel] at rr' <;> try contradiction
          · exact ⟨_,_,rfl,sw',env_rel_extend_dec_env _ _ _ _ _ ⟨rr',laterEnv fw' vr⟩,fw',fun _ => st' (by simp [abort])⟩
          · exact ⟨_,_,rfl,sw',rr',fw',st'⟩
        · rename_i q ex ev
          cases f
          obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
          obtain ⟨ex',rfl,k⟩ := errRes rr
          rw [e]
          exact ⟨_,_,rfl,sw,k,fw,stack⟩
      · intro s m a b c u r l f t m' sr er ok
        rw [d2] at f ⊢
        rw [← er.1]
        split at f <;> try (cases f; contradiction)
        rename_i yes
        rw [if_pos yes]
        split at f
        · rename_i q vs ev
          obtain ⟨w,z,e,sw,rr,fw,stack⟩ := E.1 _ _ _ _ _ l ev t m' sr er (by simp)
          obtain ⟨ys,rfl,vr⟩ := valRes rr
          have st := stack (by simp [abort])
          rw [e]
          have hr := oneHead ev vr
          have mw := laterEnv fw er
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          split at f
          · rename_i eq
            cases f
            have eq' := pmatch_drule_form _ _ _ _ _ _ _ _ _ ⟨eq,sw,mw,hr⟩
            simp only [match_result_rel] at eq'
            simp only [er.1,eq']
            exact ⟨_,_,rfl,sw,nilCon _ _,fw,fun _ => st⟩
          · cases f; contradiction
          · rename_i bs eq
            cases f
            obtain ⟨bs',eq',k⟩ := pmatch_drule_form _ _ _ _ _ _ _ _ _ ⟨eq,sw,mw,hr⟩
            simp only [er.1,eq']
            refine ⟨_,_,rfl,sw,?_,fw,fun _ => st⟩
            rw [alist_to_ns_to_bind2,alist_to_ns_to_bind2]
            exact env_rel_add_nsBindList _ (⟨nsEmpty,nsEmpty⟩ : sem_env v)
              (⟨nsEmpty,nsEmpty⟩ : sem_env v) _ _ _ _ ⟨emptyAt,k⟩
        · rename_i q ex ev
          cases f
          obtain ⟨w,z,e,sw,rr,fw,stack⟩ := E.1 _ _ _ _ _ l ev t m' sr er (by simpa using ok)
          obtain ⟨ex',rfl,k⟩ := errRes rr
          rw [e]
          exact ⟨_,_,rfl,sw,k,fw,fun n => stack (by cases ex' <;> exact n)⟩
      · intro s m a b u r l f t m' sr er ok
        rw [d3] at f ⊢
        rw [← er.1]
        cases f
        split
        · exact simSame sr (recursiveAt _ er emptyAt)
        · rename_i no; rw [if_neg no] at ok; contradiction
      · intro s m a b u r l f t m' sr er ok
        rw [d4] at f ⊢
        split at f <;> try (cases f; contradiction)
        rename_i yes
        rw [if_pos yes]
        cases f
        obtain ⟨d,o,rs,rfl,k⟩ := sr
        exact ⟨_,_,rfl,⟨d,o,rs,rfl,k⟩,emptyAt,es_forward_refl _,fun _ => es_stack_forward_refl _⟩
      · intro s m a b c d u r l f t m' sr er ok
        rw [d5] at f ⊢
        cases f; exact simSame sr emptyAt
      · intro s m a u r l f t m' sr er ok
        rw [d6] at f ⊢
        split at f <;> try (cases f; contradiction)
        rename_i x es ev
        obtain ⟨y,a',fw,decl,r,st,stack⟩ := declare_env_sim _ _ _ _ _ _ _ ⟨ev,sr,er⟩
        cases f
        rw [decl]
        refine ⟨_,_,rfl,st,?_,fw,fun _ => stack⟩
        exact bindAt a (emptyAt (c := nsEmpty)) r
      · intro s m a b c u r l f t m' sr er ok
        rw [d7] at f ⊢
        cases f
        obtain ⟨d,o,rs,rfl,k⟩ := sr
        exact ⟨_,_,rfl,⟨d,o,rs,rfl,k⟩,emptyAt,es_forward_refl _,fun _ => es_stack_forward_refl _⟩
      · intro s m a b u r l f t m' sr er ok
        rw [d8] at f ⊢
        split at f <;> try (cases f; contradiction)
        rename_i z eq
        obtain ⟨w,k,rel⟩ := env_rel_open_dec_env _ _ _ _ _ ⟨er,eq⟩
        rw [k]
        cases f; exact simSame sr rel
      · intro s m a b h u r l f t m' sr er ok
        rw [d9] at f ⊢
        split at f
        rename_i q y ev
        cases f
        obtain ⟨w,y',e,sr',rel,fw,st⟩ := h _ _ l ev _ _ sr er (by rintro rfl; exact ok rfl)
        rw [e]
        cases y <;> cases y' <;> simp only [result_rel] at rel <;> try contradiction
        · refine ⟨_,_,rfl,sr',env_rel_nsLift _ m m' _ _ _ _ a rel,fw,fun _ => st (by simp [abort])⟩
        · exact ⟨_,_,rfl,sr',rel,fw,st⟩
      · rintro s m a b ⟨g,h⟩ u r l f t m' sr er ok
        rw [d10] at f ⊢
        split at f
        · rename_i q vs ev
          obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er (by simp)
          obtain ⟨ys,rfl,vr⟩ := valRes rr
          have st := stack (by simp [abort])
          rw [e]
          have mw := laterEnv fw er
          have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
          exact simBefore fw st (g _ _ ev _ _ le f _ _ sw
            (env_rel_extend_dec_env _ _ _ _ _ ⟨vr,mw⟩) ok)
        · rename_i q ex ev
          cases f
          obtain ⟨w,z,e,sw,rr,fw,stack⟩ := h _ _ l ev t m' sr er ok
          obtain ⟨ex',rfl,k⟩ := errRes rr
          rw [e]
          exact ⟨_,_,rfl,sw,k,fw,stack⟩
  refine ⟨?_,?_,?_⟩
  · rintro s m xs u r _ t m' ⟨e,sr,h,ok⟩
    obtain ⟨w,a,g,sw,k,l,b⟩ := (all s.clock).1 s m xs _ _ (Nat.le_refl _) e _ _ sr h ok
    exact ⟨_,w,a,g,sw,rfl,k,l,b⟩
  · rintro s m x ps v u r _ t m' y z ⟨e,sr,rfl,h,hx,hv,ok⟩
    obtain ⟨w,a,g,sw,k,l,b⟩ := (all s.clock).2.1 s m x ps v _ _ (Nat.le_refl _) e _ _ _ _ sr h hx hv ok
    exact ⟨_,w,a,g,sw,rfl,k,l,b⟩
  · rintro s m ds u r t m' ⟨e,sr,h,ok⟩
    obtain ⟨w,a,g,sw,k,l,b⟩ := (all s.clock).2.2 s m ds _ _ (Nat.le_refl _) e _ _ sr h ok
    exact ⟨_,w,a,g,sw,rfl,k,l,b⟩

/- HOL4: check_dup_ctors (tvs,tn,condefs) = ALL_DISTINCT (MAP FST condefs) -/
theorem check_dup_ctors_thm (tvs : List tvarN) (tn : mlstring) (condefs : List (mlstring × List ast_t)) :
    check_dup_ctors (tvs, tn, condefs) ↔ ALL_DISTINCT (MAP Prod.fst condefs) := by
  rw [check_dup_ctors]
  suffices FOLDR (fun (n, _ts) x2 => if True then n :: x2 else x2) [] condefs =
      MAP Prod.fst condefs by rw [this]
  induction condefs with
  | nil => rfl
  | cons a as ih => cases a; simp [FOLDR,MAP] at *

/- HOL4: Overload shift_seq = “misc$shift_seq” -/

/- HOL4: do_eval_oracle (f : compiler_fun) (g : dec list -> dec list) vs
    (orac : eval_oracle_fun) =
  case vs of
    | [env_id_v; st_v; decs_v; st_v2; bs_v; ws_v] =>
      let (env_id, st, decs) = orac 0 in
      (case f (env_id, st, decs), v_to_mlstring bs_v,
            v_to_word64_list ws_v of
        | (SOME (st_v2, c_bs, c_ws), SOME bs, SOME ws) =>
            if bs = c_bs /\ ws = c_ws /\ st_v2 = (FST (SND (orac 1)))
            then SOME (env_id, shift_seq 1 orac, g decs)
            else NONE
        | _ => NONE
      )
    | _ => NONE

The inner pattern rebinds `st_v2`: the test is on the compiler's result, not on the argument. -/
def do_eval_oracle (f : compiler_fun) (g : List dec → List dec) (vs : List v) (orac : eval_oracle_fun) :
    Option ((Nat × Nat) × eval_oracle_fun × List dec) :=
  match vs with
  | [_env_id_v, _st_v, _decs_v, _st_v2, bs_v, ws_v] =>
    match orac 0 with
    | (env_id, st, decs) =>
      match f (env_id, st, decs), v_to_mlstring bs_v, v_to_word64_list ws_v with
      | some (st_v2, c_bs, c_ws), some bs, some ws =>
        if bs = c_bs ∧ ws = c_ws ∧ st_v2 = (orac 1).2.1 then some (env_id, misc.shift_seq 1 orac, g decs)
        else none
      | _, _, _ => none
  | _ => none

/- HOL4: insert_gen_oracle ci g shift_f orac es = case es of
    | SOME (EvalOracle s) => SOME (EvalOracle (s with <|
        custom_do_eval := do_eval_oracle (mk_compiler_fun_from_ci ci) g;
        oracle := shift_seq (shift_f (s.oracle 0)) orac |>))
    | _ => es

The local overload `insert_oracle` is `fun ci => insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst)`. -/
def insert_gen_oracle {config : Type} (ci : compiler_instance config) (g : List dec → List dec)
    (shift_f : compiler_args → Nat) (orac : eval_oracle_fun) (es : Option eval_state) : Option eval_state :=
  match es with
  | some (EvalOracle s) => some (EvalOracle { s with
      custom_do_eval := do_eval_oracle (mk_compiler_fun_from_ci ci) g
      oracle := misc.shift_seq (shift_f (s.oracle 0)) orac })
  | _ => es

/- HOL4: orac_agrees orac es = case es of
    | SOME (EvalOracle s) =>
      (!j. j < FST (FST (s.oracle 0)) ==> orac j = s.oracle (j + 1))
    | _ => F -/
def orac_agrees (orac : eval_oracle_fun) (es : Option eval_state) : Prop :=
  match es with
  | some (EvalOracle s) => ∀ j, j < (s.oracle 0).1.1 → orac j = s.oracle (j + 1)
  | _ => False

/- HOL4: orac_extended_wf f orac =
  (!i x. f (orac i) = SOME x ==> FST x = FST (SND (orac (SUC i)))) -/
def orac_extended_wf {α β γ δ : Type} (f : α × β × γ → Option (β × δ)) (orac : Nat → α × β × γ) : Prop :=
  ∀ i x, f (orac i) = some x → x.1 = (orac (i + 1)).2.1

/- HOL4: record_forward es es' = (case es of
    | SOME (EvalOracle s) => ?s'. es' = SOME (EvalOracle s') /\
        (FST (FST (s.oracle 0)) <= FST (FST (s'.oracle 0))) /\
        (!j. 0 < j /\ j < FST (FST (s.oracle 0)) + 1 ==>
            s'.oracle j = s.oracle j)
    | _ => (case es' of SOME (EvalOracle _) => F | _ => T)
  ) -/
def record_forward (es es' : Option eval_state) : Prop :=
  match es with
  | some (EvalOracle s) => ∃ s' : eval_oracle_state, es' = some (EvalOracle s') ∧
      (s.oracle 0).1.1 ≤ (s'.oracle 0).1.1 ∧
      ∀ j, 0 < j ∧ j < (s.oracle 0).1.1 + 1 → s'.oracle j = s.oracle j
  | _ => match es' with
    | some (EvalOracle _) => False
    | _ => True

/- HOL4: record_forward es es -/
theorem record_forward_refl (es : Option eval_state) : record_forward es es := by
  rcases es with _|(_|_|_|_) <;> simp [record_forward]

/- HOL4: record_forward es1 es2 /\ record_forward es2 es3 ==>
  record_forward es1 es3 -/
theorem record_forward_trans (es1 es2 es3 : Option eval_state) :
    record_forward es1 es2 ∧ record_forward es2 es3 → record_forward es1 es3 := by
  rcases es1 with _|(_|_|_|_) <;> rcases es2 with _|(_|_|_|_) <;>
    simp [record_forward]
  all_goals
    rintro a f s rfl b g
    exact ⟨_,rfl,Nat.le_trans a b,fun j h k => (g j h (by omega)).trans (f j h k)⟩

/- HOL4: orac_agrees orac es2 /\ record_forward es1 es2 ==>
  orac_agrees orac es1 -/
theorem orac_agrees_backward (orac : eval_oracle_fun) (es1 es2 : Option eval_state) :
    orac_agrees orac es2 ∧ record_forward es1 es2 → orac_agrees orac es1 := by
  rcases es1 with _|(_|_|_|_) <;> rcases es2 with _|(_|_|_|_) <;>
    simp [record_forward,orac_agrees]
  rintro f e h j hj
  exact (f j (by omega)).trans (h (j+1) (by omega) (by omega))

/- HOL4: is_record ci es ⇔ case es of
    | SOME (EvalOracle s) =>
        s.custom_do_eval = do_eval_record ci
    | _ => F -/
def is_record {config : Type} (ci : compiler_instance config) (es : Option eval_state) : Prop :=
  match es with
  | some (EvalOracle s) => s.custom_do_eval = do_eval_record ci
  | _ => False

/- HOL4: is_record ^ci es ==> ? orac_st. es = SOME (EvalOracle orac_st) -/
theorem is_record_IMP {config : Type} (ci : compiler_instance config) (es : Option eval_state) :
    is_record ci es → ∃ orac_st, es = some (EvalOracle orac_st) := by
  rcases es with _|(_|_|_|_) <;> simp [is_record]

/- HOL4: is_record ^ci es ==> !r. es <> SOME (EvalRun r) -/
theorem is_record_not_EvalRun {config : Type} (ci : compiler_instance config) (es : Option eval_state) :
    is_record ci es → ∀ r, es ≠ some (EvalRun r) := by
  intro h
  obtain ⟨o,rfl⟩ := is_record_IMP _ _ h
  simp

/- HOL4: is_record ^ci es ==>
  (!r. es <> SOME (EvalPending r)) /\ (!vs. do_eval_init vs es (:'ffi) = NONE) /\
  (!vs. do_eval_fail vs es = NONE) /\ (!x. eval_result es x = x) -/
theorem is_record_do_eval_init {config ffi : Type} (ci : compiler_instance config)
    (es : Option eval_state) :
    is_record ci es →
    (∀ r, es ≠ some (EvalPending r)) ∧
    (∀ vs, evalSem.do_eval_init vs es (itself.the_value : itself ffi) = none) ∧
    (∀ vs, evalSem.do_eval_fail vs es = none) ∧ (∀ x, evalSem.eval_result es x = x) := by
  intro h
  obtain ⟨o,rfl⟩ := is_record_IMP _ _ h
  simp [evalSem.do_eval_init,evalSem.do_eval_fail,evalSem.eval_result]

/- HOL4: is_record ^ci es ==>
  (!r. insert_oracle ci orac es <> SOME (EvalPending r)) /\
  (!r. insert_oracle ci orac es <> SOME (EvalRun r)) /\
  (!vs. do_eval_init vs (insert_oracle ci orac es) (:'ffi) = NONE) /\
  (!vs. do_eval_fail vs (insert_oracle ci orac es) = NONE) /\
  (!x. eval_result (insert_oracle ci orac es) x = x) -/
theorem is_record_insert_do_eval_init {config ffi : Type} (ci : compiler_instance config)
    (orac : eval_oracle_fun) (es : Option eval_state) :
    is_record ci es →
    (∀ r, insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es ≠ some (EvalPending r)) ∧
    (∀ r, insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es ≠ some (EvalRun r)) ∧
    (∀ vs, evalSem.do_eval_init vs (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es)
      (itself.the_value : itself ffi) = none) ∧
    (∀ vs, evalSem.do_eval_fail vs
      (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es) = none) ∧
    (∀ x, evalSem.eval_result
      (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es) x = x) := by
  intro h
  obtain ⟨o,rfl⟩ := is_record_IMP _ _ h
  simp [insert_gen_oracle,evalSem.do_eval_init,evalSem.do_eval_fail,evalSem.eval_result]

/- HOL4: do_eval vs es = SOME (env, decs, es') /\
  is_record ci es ==>
  is_record ci es' /\
  record_forward es es' /\
  (orac_agrees orac es' /\
  orac_extended_wf (ci_comp ci) orac ==>
  do_eval vs (insert_oracle ci orac es) = SOME (env, decs,
    insert_oracle ci orac es')) /\
  (recorded_orac_wf (ci_comp ci) (orac_s es).oracle ==>
    recorded_orac_wf (ci_comp ci) (orac_s es').oracle) -/
theorem insert_do_eval {config : Type} (ci : compiler_instance config) (orac : eval_oracle_fun)
    (vs : List v) (es es' : Option eval_state) (env : sem_env v) (decs : List dec) :
    evalSem.do_eval vs es = some (env, decs, es') ∧ is_record ci es →
    is_record ci es' ∧
    record_forward es es' ∧
    (orac_agrees orac es' ∧ orac_extended_wf (mk_compiler_fun_from_ci ci) orac →
      evalSem.do_eval vs (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es) =
        some (env, decs, insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es')) ∧
    (recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s es).oracle →
      recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s es').oracle) := by
  rintro ⟨ev,h⟩
  obtain ⟨o,rfl⟩ := is_record_IMP _ _ h
  change o.custom_do_eval = _ at h
  simp only [evalSem.do_eval,h] at ev
  split at ev <;> try contradiction
  rename_i i u ds e
  split at ev <;> try contradiction
  rename_i env' look
  cases ev
  unfold do_eval_record at e
  simp only at e
  split at e <;> try contradiction
  rename_i a st d st' b w
  split at e <;> try contradiction
  rename_i id decs ida dd
  split at e <;> try contradiction
  rename_i ok
  cases e
  obtain ⟨ok,rfl⟩ := ok
  refine ⟨rfl,⟨_,rfl,?_,?_⟩,?_,?_⟩
  · simp [evalSem.add_env_generation]
  · rintro j ⟨lo,hi⟩
    simp [evalSem.add_env_generation,show j ≠ 0 by omega,show j ≠ (o.oracle 0).1.1 + 1 by omega]
  · rintro ⟨ag,wf⟩
    let n := (o.oracle 0).1.1
    have eq := ag n (by simp [evalSem.add_env_generation,n])
    simp [evalSem.add_env_generation,n] at eq
    unfold evalSem.compiler_agrees at ok
    split at ok <;> try contradiction
    rename_i x y z v1 v2 fx fb fw
    have next := wf n _ (by rw [show orac n = _ from eq]; exact fx)
    obtain ⟨rfl,rfl,rfl,_⟩ := ok
    have sh : misc.shift_seq 1 (misc.shift_seq n orac) = misc.shift_seq (n+1) orac := by
      funext j
      simp [misc.shift_seq,Nat.add_assoc,Nat.add_comm 1]
    simp only [insert_gen_oracle,evalSem.do_eval,do_eval_oracle,Function.comp_apply,
      evalSem.add_env_generation,↓reduceIte]
    have zero : misc.shift_seq n orac 0 = _ := (show misc.shift_seq n orac 0 = orac n by simp [misc.shift_seq]).trans eq
    have one : x = (misc.shift_seq n orac 1).2.1 := by rw [misc.shift_seq,Nat.add_comm]; exact next
    simp only at fb fw
    unfold n at zero one sh
    simp only [zero,fx,fb,fw,one.symm, and_self,↓reduceIte,sh]
    unfold lookup_env at look ⊢
    simp only [look]
  · intro wf
    exact recorded_orac_wf_step _ _ _ _ _ _ ⟨wf,ok,fun _ => rfl⟩

/- HOL4: declare_env es1 env = SOME (x, es2) /\
  is_record ci es1 ==>
  is_record ci es2 /\
  record_forward es1 es2 /\
  (orac_agrees orac es2 ==>
  declare_env (insert_oracle ci orac es1) env = SOME (x,
    insert_oracle ci orac es2)) /\
  (recorded_orac_wf (ci_comp ci) (orac_s es1).oracle ==>
    recorded_orac_wf (ci_comp ci) (orac_s es2).oracle) -/
theorem insert_declare_env {config : Type} (ci : compiler_instance config) (orac : eval_oracle_fun)
    (es1 es2 : Option eval_state) (env : sem_env v) (x : v) :
    evalSem.declare_env es1 env = some (x, es2) ∧ is_record ci es1 →
    is_record ci es2 ∧
    record_forward es1 es2 ∧
    (orac_agrees orac es2 →
      evalSem.declare_env (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es1) env =
        some (x, insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es2)) ∧
    (recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s es1).oracle →
      recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s es2).oracle) := by
  rintro ⟨ev,h⟩
  obtain ⟨o,rfl⟩ := is_record_IMP _ _ h
  simp only [evalSem.declare_env] at ev
  split at ev <;> try contradiction
  rename_i xs e
  cases ev
  simp [is_record] at h
  simp [is_record,h,record_forward,insert_gen_oracle,evalSem.declare_env,e,orac_s]

/- HOL4: (is_record ci (reset_env_generation es2 es3) = is_record ci es3) ∧
  (record_forward es1 (reset_env_generation es2 es3) = record_forward es1 es3) ∧
  (orac_agrees orac (reset_env_generation es2 es3) = orac_agrees orac es3) ∧
  (reset_env_generation (insert_oracle ci orac es1) es2 =
    reset_env_generation es1 es2) ∧
  (reset_env_generation es1 (insert_oracle ci orac es2) =
    insert_oracle ci orac (reset_env_generation es1 es2)) ∧
  ((orac_s (reset_env_generation es2 es3)).oracle = (orac_s es3).oracle) -/
theorem reset_env_generation_orac_eqs {config : Type} (ci : compiler_instance config)
    (orac : eval_oracle_fun) (es1 es2 es3 : Option eval_state) :
    (is_record ci (evalSem.reset_env_generation es2 es3) ↔ is_record ci es3) ∧
    (record_forward es1 (evalSem.reset_env_generation es2 es3) ↔ record_forward es1 es3) ∧
    (orac_agrees orac (evalSem.reset_env_generation es2 es3) ↔ orac_agrees orac es3) ∧
    evalSem.reset_env_generation
        (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es1) es2 =
      evalSem.reset_env_generation es1 es2 ∧
    evalSem.reset_env_generation es1
        (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac es2) =
      insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac
        (evalSem.reset_env_generation es1 es2) ∧
    (orac_s (evalSem.reset_env_generation es2 es3)).oracle = (orac_s es3).oracle := by
  have both (a b : Option eval_state) :
      evalSem.reset_env_generation (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac a) b =
        evalSem.reset_env_generation a b ∧
      evalSem.reset_env_generation a (insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac b) =
        insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac (evalSem.reset_env_generation a b) := by
    rcases a with _|(_|_|_|_) <;> rcases b with _|(_|_|_|_) <;> exact ⟨rfl,rfl⟩
  obtain ⟨a,b⟩ := both es1 es2
  refine ⟨?_,?_,?_,a,b,?_⟩
  all_goals rcases es2 with _|(_|_|_|_) <;> rcases es3 with _|(_|_|_|_) <;> try rfl
  all_goals rcases es1 with _|(_|_|_|_) <;> simp [evalSem.reset_env_generation,record_forward]

/- HOL4: record_forward es2 es3 /\ record_forward es1 es2 ==>
  record_forward es1 es3

(derived in the source from `record_forward_trans`) -/
theorem record_forward_trans_sym (es1 es2 es3 : Option eval_state) :
    record_forward es2 es3 ∧ record_forward es1 es2 → record_forward es1 es3 := by
  exact fun h => record_forward_trans _ _ _ h.symm

/- HOL4: (! ^s env exps s' res.
  evaluate s env exps = (s', res) /\
  is_record ^ci s.eval_state
  ==>
  is_record ci s'.eval_state /\
  record_forward s.eval_state s'.eval_state /\
  (recorded_orac_wf (ci_comp ci) (orac_s s.eval_state).oracle ==>
    recorded_orac_wf (ci_comp ci) (orac_s s'.eval_state).oracle)
  )
  /\
  (! ^s env x pes err_x s' res.
  evaluate_match s env x pes err_x = (s', res) /\
  is_record ci s.eval_state
  ==>
  is_record ci s'.eval_state /\
  record_forward s.eval_state s'.eval_state /\
  (recorded_orac_wf (ci_comp ci) (orac_s s.eval_state).oracle ==>
    recorded_orac_wf (ci_comp ci) (orac_s s'.eval_state).oracle)
  )
  /\
  (! ^s env decs s' res.
  evaluate_decs s env decs = (s', res) /\
  is_record ci s.eval_state
  ==>
  is_record ci s'.eval_state /\
  record_forward s.eval_state s'.eval_state /\
  (recorded_orac_wf (ci_comp ci) (orac_s s.eval_state).oracle ==>
    recorded_orac_wf (ci_comp ci) (orac_s s'.eval_state).oracle)
  ) -/
end source_eval_oracleProof

namespace Aux.M9PartD
open HOL misc ast «namespace» source_eval_oracleProof
open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation abort
open evalSem (eval_state evaluate_decs)

def keeps {config : Type} (ci : compiler_instance config) (a b : Option eval_state) : Prop :=
  is_record ci a → is_record ci b ∧ record_forward a b ∧
    (recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s a).oracle →
     recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s b).oracle)

variable {config φ : Type} {ci : compiler_instance config} {a b c : Option eval_state}

theorem keepsId : keeps ci a a := fun h => ⟨h,record_forward_refl _,id⟩

theorem keepsTrans (f : keeps ci a b) (g : keeps ci b c) : keeps ci a c := by
  intro h
  obtain ⟨j,k,l⟩ := f h
  obtain ⟨m,n,o⟩ := g j
  exact ⟨m,record_forward_trans _ _ _ ⟨k,n⟩,o ∘ l⟩

theorem keepsDecl {env : sem_env v} {x : v} (e : evalSem.declare_env a env = some (x,b)) :
    keeps ci a b := by
  intro h
  obtain ⟨j,k,_,l⟩ := insert_declare_env ci (orac_s a).oracle _ _ _ _ ⟨e,h⟩
  exact ⟨j,k,l⟩

theorem keepsReset (f : keeps ci a b) : keeps ci a (evalSem.reset_env_generation a b) := by
  intro h
  obtain ⟨j,k,_,_,_,l⟩ := reset_env_generation_orac_eqs ci (orac_s a).oracle a a b
  obtain ⟨r,s,t⟩ := f h
  exact ⟨j.mpr r,k.mpr s,fun w => l.symm ▸ t w⟩

theorem keepsRes (vs : List v) (s t : evalSem.state φ) r
    (e : evalSem.do_eval_res vs s = (t,r)) :
    t.clock = s.clock ∧ keeps ci s.eval_state t.eval_state := by
  unfold evalSem.do_eval_res at e
  simp only at e
  split at e
  · rename_i env ds es eq
    cases e
    refine ⟨rfl,fun h => ?_⟩
    obtain ⟨j,k,_,l⟩ := insert_do_eval ci (orac_s s.eval_state).oracle _ _ _ _ _ ⟨eq,h⟩
    exact ⟨j,k,l⟩
  · split at e
    · rename_i r0 eq
      split at e <;> cases e <;> exact ⟨rfl,fun h => (is_record_not_EvalRun _ _ h _ eq).elim⟩
    · cases e
      exact ⟨rfl,keepsId⟩

set_option maxHeartbeats 1500000 in
theorem keepsApp (s q t : evalSem.state φ) env es op r res
    (e : evalSem.evaluate s env (REVERSE es) = (q,r))
    (f : evalSem.evaluate s env [App op es] = (t,res))
    (E : ∀ (u : evalSem.state φ) m xs u' y, u.clock < q.clock →
      evalSem.evaluate u m xs = (u',y) → keeps ci u.eval_state u'.eval_state)
    (D : ∀ (u : evalSem.state φ) m xs u' y, u.clock < q.clock →
      evaluate_decs u m xs = (u',y) → keeps ci u.eval_state u'.eval_state) :
    keeps ci q.eval_state t.eval_state := by
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  rw [evalSem.evaluate_def.2.2.2.2.2.2.2.2.1,e] at f
  cases r with
  | Rerr => cases f; exact keepsId
  | Rval vs =>
    simp only at f
    split at f
    · split at f <;> try (cases f; exact keepsId)
      split at f
      · cases f; exact keepsId
      · exact E (evalSem.dec_clock q) _ _ _ _ (by simp [evalSem.dec_clock]; omega) f
    split at f
    · split at f <;> try (cases f; exact keepsId)
      split at f <;> try (cases f; exact keepsId)
      split at f <;> try (cases f; exact keepsId)
      split at f
      · rename_i u ys ev
        have k := E (evalSem.dec_clock q) _ _ _ _ (by simp [evalSem.dec_clock]; omega) ev
        split at f <;> cases f <;> exact k
      · rename_i u err ev
        cases f
        exact E (evalSem.dec_clock q) _ _ _ _ (by simp [evalSem.dec_clock]; omega) ev
    split at f
    · intro recq
      obtain ⟨_,ini,fail,_⟩ := is_record_do_eval_init (ffi := φ) _ _ recq
      simp only [ini,fail] at f
      split at f
      · rename_i u m ds ev
        obtain ⟨clk,k⟩ := keepsRes (ci := ci) _ _ _ _ ev
        split at f
        · cases f; exact k recq
        split at f
        · rename_i z m' ev'
          have j := keepsTrans k (D (evalSem.dec_clock u) _ _ _ _ (by simp [evalSem.dec_clock]; omega) ev')
          split at f
          · cases f; exact j recq
          · rename_i x a decl
            cases f
            exact keepsReset (keepsTrans j (keepsDecl decl)) recq
        · rename_i z x ev'
          cases f
          exact keepsReset (keepsTrans k (D (evalSem.dec_clock u) _ _ _ _ (by simp [evalSem.dec_clock]; omega) ev')) recq
        · rename_i z x ev'
          cases f
          exact keepsTrans k (D (evalSem.dec_clock u) _ _ _ _ (by simp [evalSem.dec_clock]; omega) ev') recq
      · rename_i u err ev
        cases f
        exact (keepsRes _ _ _ _ ev).2 recq
    all_goals repeat' first | (cases f; exact keepsId) | split at f

end Aux.M9PartD

namespace source_eval_oracleProof
open _root_.Aux.M9PartD
open HOL misc ast «namespace»
open mlstring (mlstring)
open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation abort
open semanticPrimitivesProps (sv_rel)
open evalSem (compiler_args compiler_fun eval_decs_state eval_oracle_fun eval_oracle_state eval_state
  EvalDecs EvalOracle EvalRun EvalPending lookup_env compiler_agrees evaluate_decs)

set_option maxHeartbeats 2000000 in
theorem evaluate_is_record_forward {config φ : Type} (ci : compiler_instance config) :
    (∀ (s : evalSem.state φ) env exps s' res,
      evalSem.evaluate s env exps = (s', res) ∧ is_record ci s.eval_state →
      is_record ci s'.eval_state ∧
      record_forward s.eval_state s'.eval_state ∧
      (recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s s.eval_state).oracle →
        recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s s'.eval_state).oracle)) ∧
    (∀ (s : evalSem.state φ) env x pes err_x s' res,
      evalSem.evaluate_match s env x pes err_x = (s', res) ∧ is_record ci s.eval_state →
      is_record ci s'.eval_state ∧
      record_forward s.eval_state s'.eval_state ∧
      (recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s s.eval_state).oracle →
        recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s s'.eval_state).oracle)) ∧
    (∀ (s : evalSem.state φ) env decs s' res,
      evaluate_decs s env decs = (s', res) ∧ is_record ci s.eval_state →
      is_record ci s'.eval_state ∧
      record_forward s.eval_state s'.eval_state ∧
      (recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s s.eval_state).oracle →
        recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s s'.eval_state).oracle)) := by
  by_cases ne : Nonempty φ
  case neg =>
    refine ⟨?_,?_,?_⟩ <;> intro s <;> exact (ne ⟨s.ffi.ffi_state⟩).elim
  letI := ne
  let P := fun n (s : evalSem.state φ) m xs => ∀ t r, s.clock ≤ n →
    evalSem.evaluate s m xs = (t,r) → keeps ci s.eval_state t.eval_state
  let Q := fun n (s : evalSem.state φ) m x ps v => ∀ t r, s.clock ≤ n →
    evalSem.evaluate_match s m x ps v = (t,r) → keeps ci s.eval_state t.eval_state
  let R := fun n (s : evalSem.state φ) m xs => ∀ t r, s.clock ≤ n →
    evaluate_decs s m xs = (t,r) → keeps ci s.eval_state t.eval_state
  have all : ∀ n : Nat, (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) ∧
      (∀ s m ds, R n s m ds) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have E : (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) := by
        apply evalSem.evaluate_ind
        obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := evalSem.evaluate_def (φ := φ)
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro s m t r l f
          rw [e0] at f
          cases f; exact keepsId
        · rintro s m a b xs ⟨g,h⟩ t r l f
          rw [e1] at f
          split at f
          · rename_i u v ev
            have j := g _ _ ev
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            split at f <;> rename_i z w ev' <;> cases f <;>
              exact keepsTrans (h _ _ l ev) (j _ _ le ev')
          · rename_i u v ev
            cases f; exact h _ _ l ev
        · intro s m a t r l f
          rw [e2] at f
          cases f; exact keepsId
        · intro s m a h t r l f
          rw [e3] at f
          split at f <;> rename_i u v ev <;> cases f <;> exact h _ _ l ev
        · rintro s m a ps ⟨g,h⟩ t r l f
          rw [e4] at f
          split at f <;> rename_i u v ev <;> try (cases f; exact h _ _ l ev)
          split at f
          · rename_i ok
            exact keepsTrans (h _ _ l ev) (g _ _ ⟨ev,ok⟩ _ _
              (Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l) f)
          · cases f; exact h _ _ l ev
        · intro s m c xs h t r l f
          rw [e5] at f
          split at f
          · rename_i ok
            split at f <;> rename_i u v ev <;> try split at f
            all_goals cases f; exact h ok _ _ l ev
          · cases f; exact keepsId
        · intro s m a t r l f
          rw [e6] at f
          split at f <;> cases f <;> exact keepsId
        · intro s m a b t r l f
          rw [e7] at f
          cases f; exact keepsId
        · rintro s m o xs ⟨_,_,h⟩ t r l f
          obtain ⟨q,v,ev⟩ : ∃ q v, evalSem.evaluate s m (REVERSE xs) = (q,v) := ⟨_,_,rfl⟩
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          exact keepsTrans (h _ _ l ev) (keepsApp _ _ _ _ _ _ _ _ ev f
            (fun u m' ys z w lt => (ih _ (Nat.lt_of_lt_of_le lt le)).1 u m' ys z w (Nat.le_refl _))
            (fun u m' ys z w lt => (ih _ (Nat.lt_of_lt_of_le lt le)).2.2 u m' ys z w (Nat.le_refl _)))
        · rintro s m a b c ⟨g,h⟩ t r l f
          rw [e9] at f
          split at f <;> rename_i u v ev <;> try (cases f; exact h _ _ l ev)
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          split at f <;> try (cases f; exact h _ _ l ev)
          rename_i ok
          exact keepsTrans (h _ _ l ev) (g _ _ _ ⟨ev,ok⟩ _ _ le f)
        · rintro s m a b c ⟨g,h⟩ t r l f
          rw [e10] at f
          split at f <;> rename_i u v ev <;> try (cases f; exact h _ _ l ev)
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          split at f <;> try (cases f; exact h _ _ l ev)
          rename_i ok
          exact keepsTrans (h _ _ l ev) (g _ _ _ ⟨ev,ok⟩ _ _ le f)
        · rintro s m a b ⟨g,h⟩ t r l f
          rw [e11] at f
          split at f <;> rename_i u v ev <;> try (cases f; exact h _ _ l ev)
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          split at f <;> try (cases f; exact h _ _ l ev)
          rename_i ok
          exact keepsTrans (h _ _ l ev) (g _ _ ⟨ev,ok⟩ _ _ le f)
        · rintro s m a b c ⟨g,h⟩ t r l f
          rw [e12] at f
          split at f <;> rename_i u v ev <;> try (cases f; exact h _ _ l ev)
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          exact keepsTrans (h _ _ l ev) (g _ _ ev _ _ le f)
        · intro s m a b h t r l f
          rw [e13] at f
          split at f
          · exact h (by assumption) _ _ l f
          · cases f; exact keepsId
        · intro s m a b h t r l f
          rw [e14] at f
          exact h _ _ l f
        · intro s m a b h t r l f
          rw [e15] at f
          exact h _ _ l f
        · intro s m a b h t r l f
          rw [e16] at f
          split at f
          · cases f; exact keepsId
          · rename_i u eq
            exact h _ eq _ _ l f
        · intro s m a b h t r l f
          rw [e17] at f
          split at f <;> rename_i u v ev <;> try split at f
          all_goals cases f; exact h _ _ l ev
        · intro s m a b t r l f
          rw [e18] at f
          cases f; exact keepsId
        · rintro s m x p a ps v ⟨g,h⟩ t r l f
          rw [e19] at f
          split at f <;> try (cases f; exact keepsId)
          rename_i ok
          split at f
          · rename_i eq
            exact h ⟨ok,eq⟩ _ _ l f
          · cases f; exact keepsId
          · rename_i z eq
            exact g _ ⟨ok,eq⟩ _ _ l f
      refine ⟨E.1,E.2,?_⟩
      apply evalSem.evaluate_decs_ind
      obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := evalSem.evaluate_decs_def (φ := φ)
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro s m t r l f
        rw [d0] at f
        cases f; exact keepsId
      · rintro s m a b xs ⟨g,h⟩ t r l f
        rw [d1] at f
        split at f
        · rename_i u v ev
          have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
          split at f
          rename_i z w ev'
          cases f
          exact keepsTrans (h _ _ l ev) (g _ _ ev _ _ le ev')
        · rename_i u v ev
          cases f; exact h _ _ l ev
      · intro s m a b c t r l f
        rw [d2] at f
        split at f
        · split at f <;> rename_i u v ev <;> cases f <;> exact E.1 _ _ _ _ _ l ev
        · cases f; exact keepsId
      · intro s m a b t r l f
        rw [d3] at f
        cases f; exact keepsId
      · intro s m a b t r l f
        rw [d4] at f
        split at f <;> cases f <;> exact keepsId
      · intro s m a b c d t r l f
        rw [d5] at f
        cases f; exact keepsId
      · intro s m a t r l f
        rw [d6] at f
        split at f
        · cases f; exact keepsId
        · rename_i x es ev
          cases f; exact keepsDecl ev
      · intro s m a b c t r l f
        rw [d7] at f
        cases f; exact keepsId
      · intro s m a b t r l f
        rw [d8] at f
        split at f <;> cases f <;> exact keepsId
      · intro s m a b h t r l f
        rw [d9] at f
        split at f
        rename_i u v ev
        cases f; exact h _ _ l ev
      · rintro s m a b ⟨g,h⟩ t r l f
        rw [d10] at f
        split at f
        · rename_i u v ev
          have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
          exact keepsTrans (h _ _ l ev) (g _ _ ev _ _ le f)
        · rename_i u v ev
          cases f; exact h _ _ l ev
  exact ⟨fun s m xs t r ⟨e,h⟩ => (all s.clock).1 s m xs t r (Nat.le_refl _) e h,
    fun s m x ps v t r ⟨e,h⟩ => (all s.clock).2.1 s m x ps v t r (Nat.le_refl _) e h,
    fun s m ds t r ⟨e,h⟩ => (all s.clock).2.2 s m ds t r (Nat.le_refl _) e h⟩

/- HOL4: (! ^s env exps s' res.
  evaluate s env exps = (s', res) /\
  is_record ci s.eval_state /\
  orac_agrees orac s'.eval_state /\
  orac_extended_wf (ci_comp ci) orac /\
  res <> Rerr (Rabort Rtype_error)
  ==>
  evaluate (s with eval_state updated_by insert_oracle ci orac) env exps =
  (s' with eval_state updated_by insert_oracle ci orac, res)
  )
  /\
  (! ^s env x pes err_x s' res.
  evaluate_match s env x pes err_x = (s', res) /\
  is_record ci s.eval_state /\
  orac_agrees orac s'.eval_state /\
  orac_extended_wf (ci_comp ci) orac /\
  res <> Rerr (Rabort Rtype_error)
  ==>
  evaluate_match (s with eval_state updated_by insert_oracle ci orac)
    env x pes err_x =
  (s' with eval_state updated_by insert_oracle ci orac, res)
  )
  /\
  (! ^s env decs s' res.
  evaluate_decs s env decs = (s', res) /\
  is_record ci s.eval_state /\
  orac_agrees orac s'.eval_state /\
  orac_extended_wf (ci_comp ci) orac /\
  res <> Rerr (Rabort Rtype_error)
  ==>
  evaluate_decs (s with eval_state updated_by insert_oracle ci orac) env decs =
  (s' with eval_state updated_by insert_oracle ci orac, res)
  ) -/
set_option maxHeartbeats 4000000 in
theorem insert_oracle_correct {config φ : Type} (ci : compiler_instance config) (orac : eval_oracle_fun) :
    (∀ (s : evalSem.state φ) env exps s' res,
      evalSem.evaluate s env exps = (s', res) ∧
      is_record ci s.eval_state ∧
      orac_agrees orac s'.eval_state ∧
      orac_extended_wf (mk_compiler_fun_from_ci ci) orac ∧
      res ≠ Rerr (Rabort Rtype_error) →
      evalSem.evaluate
        { s with eval_state := insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac s.eval_state }
        env exps =
      ({ s' with eval_state := insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac s'.eval_state },
        res)) ∧
    (∀ (s : evalSem.state φ) env x pes err_x s' res,
      evalSem.evaluate_match s env x pes err_x = (s', res) ∧
      is_record ci s.eval_state ∧
      orac_agrees orac s'.eval_state ∧
      orac_extended_wf (mk_compiler_fun_from_ci ci) orac ∧
      res ≠ Rerr (Rabort Rtype_error) →
      evalSem.evaluate_match
        { s with eval_state := insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac s.eval_state }
        env x pes err_x =
      ({ s' with eval_state := insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac s'.eval_state },
        res)) ∧
    (∀ (s : evalSem.state φ) env decs s' res,
      evaluate_decs s env decs = (s', res) ∧
      is_record ci s.eval_state ∧
      orac_agrees orac s'.eval_state ∧
      orac_extended_wf (mk_compiler_fun_from_ci ci) orac ∧
      res ≠ Rerr (Rabort Rtype_error) →
      evaluate_decs
        { s with eval_state := insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac s.eval_state }
        env decs =
      ({ s' with eval_state := insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac s'.eval_state },
        res)) := by
  by_cases ne : Nonempty φ
  case neg =>
    refine ⟨?_,?_,?_⟩ <;> intro s <;> exact (ne ⟨s.ffi.ffi_state⟩).elim
  letI := ne
  let I := insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac
  let F := fun s : evalSem.state φ => {s with eval_state := I s.eval_state}
  let W := orac_extended_wf (mk_compiler_fun_from_ci ci) orac
  obtain ⟨fe,fm,fd⟩ := evaluate_is_record_forward (φ := φ) ci
  have back {x y} (h : orac_agrees orac y) (g : record_forward x y) :=
    orac_agrees_backward orac x y ⟨h,g⟩
  let P := fun n (s : evalSem.state φ) m xs => ∀ t r, s.clock ≤ n →
    evalSem.evaluate s m xs = (t,r) → is_record ci s.eval_state → orac_agrees orac t.eval_state → W →
    r ≠ Rerr (Rabort Rtype_error) → evalSem.evaluate (F s) m xs = (F t,r)
  let Q := fun n (s : evalSem.state φ) m x ps v => ∀ t r, s.clock ≤ n →
    evalSem.evaluate_match s m x ps v = (t,r) → is_record ci s.eval_state → orac_agrees orac t.eval_state → W →
    r ≠ Rerr (Rabort Rtype_error) → evalSem.evaluate_match (F s) m x ps v = (F t,r)
  let R := fun n (s : evalSem.state φ) m xs => ∀ t r, s.clock ≤ n →
    evaluate_decs s m xs = (t,r) → is_record ci s.eval_state → orac_agrees orac t.eval_state → W →
    r ≠ Rerr (Rabort Rtype_error) → evaluate_decs (F s) m xs = (F t,r)
  have all : ∀ n : Nat, (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) ∧
      (∀ s m ds, R n s m ds) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have E : (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) := by
        apply evalSem.evaluate_ind
        obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := evalSem.evaluate_def (φ := φ)
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro s m t r l f recs ag wf ok
          rw [e0] at f ⊢
          simpa only [F,Prod.mk.injEq] using congrArg (fun q => (F q.1,q.2)) f
        · rintro s m a b xs ⟨g,h⟩ t r l f recs ag wf ok
          rw [e1] at f ⊢
          split at f
          · rename_i u v ev
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
            split at f <;> rename_i z w ev' <;> cases f
            all_goals
              have au := back ag (fe _ _ _ _ _ ⟨ev',ru⟩).2.1
              rw [h _ _ l ev recs au wf (by simp)]
              simp only [g _ _ ev _ _ le ev' ru ag wf (by first | exact ok | simp)]
          · rename_i u v ev
            cases f
            rw [h _ _ l ev recs ag wf ok]
        · intro s m a t r l f recs ag wf ok
          rw [e2] at f ⊢
          simpa only [F,Prod.mk.injEq] using congrArg (fun q => (F q.1,q.2)) f
        · intro s m a h t r l f recs ag wf ok
          rw [e3] at f ⊢
          split at f <;> rename_i u v ev <;> cases f <;>
            rw [h _ _ l ev recs ag wf (by first | exact ok | simp)]
        · rintro s m a ps ⟨g,h⟩ t r l f recs ag wf ok
          rw [e4] at f ⊢
          split at f <;> rename_i u v ev <;>
            try (cases f; rw [h _ _ l ev recs ag wf (by first | exact ok | simp)])
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          split at f <;> rename_i cond <;>
            try (cases f; contradiction)
          have au := back ag (fm _ _ _ _ _ _ _ ⟨f,ru⟩).2.1
          rw [h _ _ l ev recs au wf (by simp)]
          simp only [show (F u).refs = u.refs from rfl,cond,↓reduceIte]
          exact g _ _ ⟨ev,cond⟩ _ _ le f ru ag wf ok
        · intro s m c xs h t r l f recs ag wf ok
          rw [e5] at f ⊢
          split at f
          · rename_i yes
            rw [if_pos yes]
            split at f <;> rename_i u v ev <;> try split at f
            all_goals
              cases f
              rw [h yes _ _ l ev recs ag wf (by first | exact ok | simp)] <;>
                first | rfl | (rename_i eq; simp [eq])
          · cases f; contradiction
        · intro s m a t r l f recs ag wf ok
          rw [e6] at f ⊢
          split at f <;> rename_i cond <;> cases f <;> simp only [cond,↓reduceIte] <;> rfl
        · intro s m a b t r l f recs ag wf ok
          rw [e7] at f ⊢
          simpa only [F,Prod.mk.injEq] using congrArg (fun q => (F q.1,q.2)) f
        · rintro s m o xs ⟨_,_,h⟩ t r l f recs ag wf ok
          obtain ⟨q,v,ev⟩ : ∃ q v, evalSem.evaluate s m (REVERSE xs) = (q,v) := ⟨_,_,rfl⟩
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          have rq := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have aq := back ag (keepsApp _ _ _ _ _ _ _ _ ev f
            (fun _ _ _ _ _ _ e r => fe _ _ _ _ _ ⟨e,r⟩)
            (fun _ _ _ _ _ _ e r => fd _ _ _ _ _ ⟨e,r⟩) rq).2.1
          rw [e8,ev] at f
          have nv : v ≠ Rerr (Rabort Rtype_error) := by rintro rfl; cases f; contradiction
          rw [e8,h _ _ l ev recs aq wf nv]
          cases v with
          | Rerr => cases f; rfl
          | Rval vs =>
            simp only at f ⊢
            have E0 := fun (u : evalSem.state φ) (lt : u.clock < q.clock) =>
              (ih _ (Nat.lt_of_lt_of_le lt le)).1 u
            have D0 := fun (u : evalSem.state φ) (lt : u.clock < q.clock) =>
              (ih _ (Nat.lt_of_lt_of_le lt le)).2.2 u
            simp only [show (F q).clock = q.clock from rfl,show (F q).refs = q.refs from rfl,
              show (F q).ffi = q.ffi from rfl]
            split at f
            · rename_i op
              rw [if_pos op]
              split at f <;> try (cases f; contradiction)
              split at f
              · rename_i zero
                cases f; rw [if_pos zero]
              · rename_i nz
                rw [if_neg nz]
                exact E0 (evalSem.dec_clock q) (by simp [evalSem.dec_clock]; omega) _ _ _ _
                  (Nat.le_refl _) f rq ag wf ok
            rename_i op
            rw [if_neg op]
            split at f
            · rename_i th
              rw [if_pos th]
              split at f <;> try (cases f; rfl)
              split at f <;> try (cases f; contradiction)
              split at f
              · rename_i zero
                cases f; rw [if_pos zero]
              rename_i nz
              rw [if_neg nz]
              have ea := E0 (evalSem.dec_clock q) (by simp [evalSem.dec_clock]; omega)
              change (match evalSem.evaluate (F (evalSem.dec_clock q)) _ _ with
                | (z,Rval ys) => (match update_thunk (REVERSE vs) z.refs ys with
                  | none => (z,Rerr (Rabort Rtype_error))
                  | some refs => ({z with refs := refs},Rval ys))
                | (z,Rerr err) => (z,Rerr err)) = _
              split at f
              · rename_i z ys run
                split at f <;> try (cases f; contradiction)
                rename_i refs upd
                cases f
                simp only [ea _ _ _ _ (Nat.le_refl _) run rq ag wf (by simp),show (F z).refs = z.refs from rfl,upd]
                rfl
              · rename_i z err run
                cases f
                rw [ea _ _ _ _ (Nat.le_refl _) run rq ag wf ok]
            rename_i th
            rw [if_neg th]
            split at f
            · rename_i opEval
              rw [if_pos opEval]
              obtain ⟨p,init,fail,ret⟩ := is_record_do_eval_init (ffi := φ) ci _ rq
              obtain ⟨p',nr,init',fail',ret'⟩ := is_record_insert_do_eval_init (ffi := φ) ci orac _ rq
              have d := evalSemProps.do_eval_res_not_EvalRun q (REVERSE vs)
                ⟨is_record_not_EvalRun _ _ rq,p⟩
              have d' := evalSemProps.do_eval_res_not_EvalRun (F q) (REVERSE vs) ⟨nr,p'⟩
              simp only [init,fail,d,ret] at f
              have i' : evalSem.do_eval_init (REVERSE vs) (F q).eval_state (itself.the_value : itself φ) = none := init' _
              have f' : evalSem.do_eval_fail (REVERSE vs) (F q).eval_state = none := fail' _
              have r' (x) : evalSem.eval_result (F q).eval_state x = x := ret' _
              simp only [i',f',r']
              generalize ev1 : evalSem.do_eval (REVERSE vs) q.eval_state = ans at f
              rcases ans with _|⟨u,ds,es⟩
              · cases f; contradiction
              simp only at f
              obtain ⟨ru,fu,replay,_⟩ := insert_do_eval ci orac _ _ _ _ _ ⟨ev1,rq⟩
              let u1 := {q with eval_state := es, ptr_eq_oracle := shift_seq 1 q.ptr_eq_oracle}
              have replay1 (agree : orac_agrees orac es) :
                  evalSem.do_eval_res (REVERSE vs) (F q) = (F u1,Rval (u,ds)) := by
                rw [d']
                have e := replay ⟨agree,wf⟩
                change evalSem.do_eval (REVERSE vs) (F q).eval_state = _ at e
                rw [e]
              split at f
              · rename_i zero
                cases f
                rw [replay1 ag]
                simp only [show (F u1).clock = 0 from zero,↓reduceIte]
                rfl
              rename_i nz
              change u1.clock ≠ 0 at nz
              have run := D0 (evalSem.dec_clock u1) (by change u1.clock - 1 < u1.clock; omega) u ds
              have step (au : orac_agrees orac es) := replay1 au
              have zero : (F u1).clock ≠ 0 := nz
              have reset (x : Option eval_state) :
                  evalSem.reset_env_generation (F q).eval_state (I x) =
                    I (evalSem.reset_env_generation q.eval_state x) := by
                have j := reset_env_generation_orac_eqs ci orac q.eval_state (I x) x
                have k := reset_env_generation_orac_eqs ci orac q.eval_state x x
                exact j.2.2.2.1.trans k.2.2.2.2.1
              split at f
              · rename_i z m' ev2
                split at f <;> try (cases f; contradiction)
                rename_i x es' decl
                cases f
                have az := ((reset_env_generation_orac_eqs ci orac es q.eval_state es').2.2.1).mp ag
                obtain ⟨rz,fz,_⟩ := fd _ _ _ _ _ ⟨ev2,ru⟩
                obtain ⟨_,fa,da,_⟩ := insert_declare_env ci orac _ _ _ _ ⟨decl,rz⟩
                have ax := back az fa
                have rd := run _ _ (Nat.le_refl _) ev2 ru ax wf (by simp)
                have dx : evalSem.declare_env (F z).eval_state (extend_dec_env m' u) = some (x,I es') := da az
                simp only [step (back ax fz),if_neg zero,show evalSem.dec_clock (F u1) = F (evalSem.dec_clock u1) from rfl,
                  rd,dx,reset]
                rfl
              · rename_i z ex ev2
                cases f
                have az := ((reset_env_generation_orac_eqs ci orac es q.eval_state z.eval_state).2.2.1).mp ag
                have fz := (fd _ _ _ _ _ ⟨ev2,ru⟩).2.1
                have rd := run _ _ (Nat.le_refl _) ev2 ru az wf (by simp)
                simp only [step (back az fz),if_neg zero,show evalSem.dec_clock (F u1) = F (evalSem.dec_clock u1) from rfl,
                  rd,show (F z).eval_state = I z.eval_state from rfl,reset]
                rfl
              · rename_i z ex ev2
                cases f
                have fz := (fd _ _ _ _ _ ⟨ev2,ru⟩).2.1
                have rd := run _ _ (Nat.le_refl _) ev2 ru ag wf (by simpa using ok)
                simp only [step (back ag fz),if_neg zero,show evalSem.dec_clock (F u1) = F (evalSem.dec_clock u1) from rfl,rd]
            rename_i notEval
            rw [if_neg notEval]
            split at f
            · rename_i ptr
              rw [if_pos ptr]
              repeat' first | (cases f; rfl) | split at f
            · rename_i ptr
              rw [if_neg ptr]
              split at f <;> cases f <;> rfl
        · rintro s m a b c ⟨g,h⟩ t r l f recs ag wf ok
          rw [e9] at f ⊢
          split at f <;> rename_i u v ev <;>
            try (cases f; rw [h _ _ l ev recs ag wf (by first | exact ok | simp)])
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          split at f <;> rename_i cond <;>
            try (cases f; contradiction)
          case h_3 =>
            cases f; rw [h _ _ l ev recs ag wf (by simp)]; simp [cond]
          have au := back ag (fe _ _ _ _ _ ⟨f,ru⟩).2.1
          rw [h _ _ l ev recs au wf (by simp)]
          simp only [cond,↓reduceIte]
          exact g _ _ _ ⟨ev,cond⟩ _ _ le f ru ag wf ok
        · rintro s m a b c ⟨g,h⟩ t r l f recs ag wf ok
          rw [e10] at f ⊢
          split at f <;> rename_i u v ev <;>
            try (cases f; rw [h _ _ l ev recs ag wf (by first | exact ok | simp)])
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          split at f <;> rename_i cond <;>
            try (cases f; contradiction)
          have au := back ag (fe _ _ _ _ _ ⟨f,ru⟩).2.1
          rw [h _ _ l ev recs au wf (by simp)]
          simp only [cond,↓reduceIte]
          exact g _ _ _ ⟨ev,cond⟩ _ _ le f ru ag wf ok
        · rintro s m a b ⟨g,h⟩ t r l f recs ag wf ok
          rw [e11] at f ⊢
          split at f <;> rename_i u v ev <;>
            try (cases f; rw [h _ _ l ev recs ag wf (by first | exact ok | simp)])
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          split at f <;> rename_i cond <;>
            try (cases f; contradiction)
          have au := back ag (fm _ _ _ _ _ _ _ ⟨f,ru⟩).2.1
          rw [h _ _ l ev recs au wf (by simp)]
          simp only [show (F u).refs = u.refs from rfl,cond,↓reduceIte]
          exact g _ _ ⟨ev,cond⟩ _ _ le f ru ag wf ok
        · rintro s m a b c ⟨g,h⟩ t r l f recs ag wf ok
          rw [e12] at f ⊢
          split at f <;> rename_i u v ev <;>
            try (cases f; rw [h _ _ l ev recs ag wf (by first | exact ok | simp)])
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have au := back ag (fe _ _ _ _ _ ⟨f,ru⟩).2.1
          rw [h _ _ l ev recs au wf (by simp)]
          exact g _ _ ev _ _ le f ru ag wf ok
        · intro s m a b h t r l f recs ag wf ok
          rw [e13] at f ⊢
          split at f
          · rename_i yes
            rw [if_pos yes]
            exact h yes _ _ l f recs ag wf ok
          · cases f; contradiction
        · intro s m a b h t r l f recs ag wf ok
          rw [e14] at f ⊢
          exact h _ _ l f recs ag wf ok
        · intro s m a b h t r l f recs ag wf ok
          rw [e15] at f ⊢
          exact h _ _ l f recs ag wf ok
        · intro s m a b h t r l f recs ag wf ok
          rw [e16] at f ⊢
          split at f
          · cases f; contradiction
          · rename_i u eq
            exact h _ eq _ _ l f recs ag wf ok
        · intro s m a b h t r l f recs ag wf ok
          rw [e17] at f ⊢
          split at f <;> rename_i u v ev
          · split at f <;> cases f <;> rw [h _ _ l ev recs ag wf (by simp)] <;>
              rename_i eq <;> simp [eq]
          · cases f
            rw [h _ _ l ev recs ag wf ok]
        · intro s m a b t r l f recs ag wf ok
          rw [e18] at f ⊢
          simpa only [F,Prod.mk.injEq] using congrArg (fun q => (F q.1,q.2)) f
        · rintro s m x p a ps v ⟨g,h⟩ t r l f recs ag wf ok
          rw [e19] at f ⊢
          split at f
          · rename_i yes
            rw [if_pos yes,show (F s).refs = s.refs from rfl]
            split at f
            · rename_i eq
              exact h ⟨yes,eq⟩ _ _ l f recs ag wf ok
            · cases f; contradiction
            · rename_i z eq
              exact g _ ⟨yes,eq⟩ _ _ l f recs ag wf ok
          · cases f; contradiction
      refine ⟨E.1,E.2,?_⟩
      apply evalSem.evaluate_decs_ind
      obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := evalSem.evaluate_decs_def (φ := φ)
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro s m t r l f recs ag wf ok
        rw [d0] at f ⊢
        simpa only [F,Prod.mk.injEq] using congrArg (fun q => (F q.1,q.2)) f
      · rintro s m a b xs ⟨g,h⟩ t r l f recs ag wf ok
        rw [d1] at f ⊢
        split at f
        · rename_i u v ev
          have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
          have ru := (fd _ _ _ _ _ ⟨ev,recs⟩).1
          split at f
          rename_i z w ev'
          cases f
          have au := back ag (fd _ _ _ _ _ ⟨ev',ru⟩).2.1
          rw [h _ _ l ev recs au wf (by simp)]
          have nw : w ≠ Rerr (Rabort Rtype_error) := by rintro rfl; exact ok rfl
          simp only [g _ _ ev _ _ le ev' ru ag wf nw]
        · rename_i u v ev
          cases f
          rw [h _ _ l ev recs ag wf ok]
      · intro s m a b c t r l f recs ag wf ok
        rw [d2] at f ⊢
        split at f
        · rename_i yes
          rw [if_pos yes]
          split at f <;> rename_i u v ev <;> cases f <;>
            rw [E.1 _ _ _ _ _ l ev recs ag wf (by solve | exact ok | simp | simpa using ok)] <;> rfl
        · cases f; contradiction
      · intro s m a b t r l f recs ag wf ok
        rw [d3] at f ⊢
        simpa only [F,Prod.mk.injEq] using congrArg (fun q => (F q.1,q.2)) f
      · intro s m a b t r l f recs ag wf ok
        rw [d4] at f ⊢
        split at f <;> rename_i cond <;> cases f <;> simp only [cond,↓reduceIte] <;> rfl
      · intro s m a b c d t r l f recs ag wf ok
        rw [d5] at f ⊢
        simpa only [F,Prod.mk.injEq] using congrArg (fun q => (F q.1,q.2)) f
      · intro s m a t r l f recs ag wf ok
        rw [d6] at f ⊢
        split at f
        · cases f; contradiction
        · rename_i x es ev
          cases f
          have z := (insert_declare_env ci orac _ _ _ _ ⟨ev,recs⟩).2.2.1 ag
          change evalSem.declare_env (F s).eval_state m = some (x,I es) at z
          rw [z]
      · intro s m a b c t r l f recs ag wf ok
        rw [d7] at f ⊢
        simpa only [F,Prod.mk.injEq] using congrArg (fun q => (F q.1,q.2)) f
      · intro s m a b t r l f recs ag wf ok
        rw [d8] at f ⊢
        split at f <;> rename_i cond <;> cases f <;> simp only [cond,↓reduceIte] <;> rfl
      · intro s m a b h t r l f recs ag wf ok
        rw [d9] at f ⊢
        split at f
        rename_i u v ev
        cases f
        rw [h _ _ l ev recs ag wf (by rintro rfl; exact ok rfl)]
      · rintro s m a b ⟨g,h⟩ t r l f recs ag wf ok
        rw [d10] at f ⊢
        split at f <;> rename_i u v ev <;>
          try (cases f; rw [h _ _ l ev recs ag wf (by first | exact ok | simp)])
        have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
        have ru := (fd _ _ _ _ _ ⟨ev,recs⟩).1
        have au := back ag (fd _ _ _ _ _ ⟨f,ru⟩).2.1
        rw [h _ _ l ev recs au wf (by simp)]
        exact g _ _ ev _ _ le f ru ag wf ok
  exact ⟨fun s m xs t r ⟨e,h,a,b,c⟩ => (all s.clock).1 s m xs t r (Nat.le_refl _) e h a b c,
    fun s m x ps v t r ⟨e,h,a,b,c⟩ => (all s.clock).2.1 s m x ps v t r (Nat.le_refl _) e h a b c,
    fun s m ds t r ⟨e,h,a,b,c⟩ => (all s.clock).2.2 s m ds t r (Nat.le_refl _) e h a b c⟩

/- HOL4: (! v. concrete_v v ==> v_rel es v v) /\
  (! vs. concrete_v_list vs ==> LIST_REL (v_rel es) vs vs) -/
theorem v_rel_concrete_v (es : eval_oracle_state) :
    (∀ v, evalSem.concrete_v v → v_rel es v v) ∧
    (∀ vs, evalSem.concrete_v_list vs → LIST_REL (v_rel es) vs vs) := by
  have go (n : Nat) : ∀ x : v, sizeOf x < n → evalSem.concrete_v x → v_rel es x x := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      have list (xs : List v) (b : sizeOf xs ≤ n) (h : evalSem.concrete_v_list xs) :
          LIST_REL (v_rel es) xs xs := by
        induction xs with
        | nil => trivial
        | cons x xs t =>
          simp only [List.cons.sizeOf_spec] at b
          exact ⟨ih _ (by omega) h.1,t (by omega) h.2⟩
      intro x b h
      cases x with
      | Litv => exact .litv
      | Loc => exact .loc
      | Conv c xs => exact (v_rel_l_simps.2.1 _ _ _ _).mpr ⟨_,rfl,list xs (by simp at b; omega) h⟩
      | Vectorv xs => exact (v_rel_l_simps.2.2.2.1 _ _ _).mpr ⟨_,rfl,list xs (by simp at b; omega) h⟩
      | _ => simp [evalSem.concrete_v] at h
  have f := fun x => go (sizeOf x + 1) x (by omega)
  refine ⟨f,?_⟩
  intro xs
  induction xs with
  | nil => intro; trivial
  | cons x xs ih => exact fun h => ⟨f x h.1,ih h.2⟩

/- HOL4: nsAll (K concrete_v) env.v ==>
  env_rel (v_rel es) env env -/
theorem env_rel_concrete_v (es : eval_oracle_state) (env : sem_env v) :
    nsAll (K evalSem.concrete_v) env.v → env_rel (v_rel es) env env := by
  intro h
  refine ⟨rfl,rfl,rfl,?_⟩
  rintro n x y ⟨a,b⟩
  have e := Option.some.inj (a.symm.trans b)
  subst y
  exact (v_rel_concrete_v es).1 _ (h n x a)

/- HOL4: !y. (x <> y ==> P) ==> (x = y) \/ (x <> y) -/
theorem neq_IMP_to_cases {α : Type} (x : α) (P : Prop) :
    ∀ y, (x ≠ y → P) → x = y ∨ x ≠ y := by
  intro y _; exact Classical.em _

/- HOL4: k <= clock /\ (k <= clock - 1 ==> P) ==>
  (k = clock \/ k <= clock - (1 : num)) -/
theorem less_sub_1_cases (k clock : Nat) (P : Prop) :
    k ≤ clock ∧ (k ≤ clock - 1 → P) → k = clock ∨ k ≤ clock - 1 := by
  omega

/- HOL4: (! ^s env exps s' res.
  evaluate s env exps = (s', res) /\
  is_record ci s.eval_state /\
  k <= s.clock
  ==>
  let ev = evaluate (s with clock updated_by (\c. c - k)) env exps in
  (
  k <= s'.clock /\
  ev = (s' with clock updated_by (\c. c - k), res)
  ) \/ (
  ? s''. ev = (s'', Rerr (Rabort Rtimeout_error)) /\
  record_forward s''.eval_state s'.eval_state
  ))
  /\
  (! ^s env x pes err_x s' res.
  evaluate_match s env x pes err_x = (s', res) /\
  is_record ci s.eval_state /\
  k <= s.clock
  ==>
  let ev = evaluate_match (s with clock updated_by (\c. c - k)) env x pes err_x in
  (
  k <= s'.clock /\
  ev = (s' with clock updated_by (\c. c - k), res)
  ) \/ (
  ? s''. ev = (s'', Rerr (Rabort Rtimeout_error)) /\
  record_forward s''.eval_state s'.eval_state
  ))
  /\
  (! ^s env decs s' res.
  evaluate_decs s env decs = (s', res) /\
  is_record ci s.eval_state /\
  k <= s.clock
  ==>
  let ev = evaluate_decs (s with clock updated_by (\c. c - k)) env decs in
  (
  k <= s'.clock /\
  ev = (s' with clock updated_by (\c. c - k), res)
  ) \/ (
  ? s''. ev = (s'', Rerr (Rabort Rtimeout_error)) /\
  record_forward s''.eval_state s'.eval_state
  )) -/
set_option maxHeartbeats 4000000 in
theorem evaluate_record_suffix {config φ : Type} (ci : compiler_instance config) (k : Nat) :
    (∀ (s : evalSem.state φ) env exps s' res,
      evalSem.evaluate s env exps = (s', res) ∧ is_record ci s.eval_state ∧ k ≤ s.clock →
      let ev := evalSem.evaluate { s with clock := s.clock - k } env exps
      (k ≤ s'.clock ∧ ev = ({ s' with clock := s'.clock - k }, res)) ∨
      (∃ s'', ev = (s'', Rerr (Rabort Rtimeout_error)) ∧
        record_forward s''.eval_state s'.eval_state)) ∧
    (∀ (s : evalSem.state φ) env x pes err_x s' res,
      evalSem.evaluate_match s env x pes err_x = (s', res) ∧ is_record ci s.eval_state ∧ k ≤ s.clock →
      let ev := evalSem.evaluate_match { s with clock := s.clock - k } env x pes err_x
      (k ≤ s'.clock ∧ ev = ({ s' with clock := s'.clock - k }, res)) ∨
      (∃ s'', ev = (s'', Rerr (Rabort Rtimeout_error)) ∧
        record_forward s''.eval_state s'.eval_state)) ∧
    (∀ (s : evalSem.state φ) env decs s' res,
      evaluate_decs s env decs = (s', res) ∧ is_record ci s.eval_state ∧ k ≤ s.clock →
      let ev := evaluate_decs { s with clock := s.clock - k } env decs
      (k ≤ s'.clock ∧ ev = ({ s' with clock := s'.clock - k }, res)) ∨
      (∃ s'', ev = (s'', Rerr (Rabort Rtimeout_error)) ∧
        record_forward s''.eval_state s'.eval_state)) := by
  by_cases ne : Nonempty φ
  case neg =>
    refine ⟨?_,?_,?_⟩ <;> intro s <;> exact (ne ⟨s.ffi.ffi_state⟩).elim
  letI := ne
  let F := fun s : evalSem.state φ => {s with clock := s.clock - k}
  obtain ⟨fe,fm,fd⟩ := evaluate_is_record_forward (φ := φ) ci
  let out := fun {α : Type} (t : evalSem.state φ) (r : result α v)
      (ev : evalSem.state φ × result α v) =>
    (k ≤ t.clock ∧ ev = (F t,r)) ∨
    ∃ u, ev = (u,Rerr (Rabort Rtimeout_error)) ∧ record_forward u.eval_state t.eval_state
  have trans {x y z} (h : record_forward x y) (g : record_forward y z) :=
    record_forward_trans x y z ⟨h,g⟩
  have dec (q : evalSem.state φ) : evalSem.dec_clock (F q) = F (evalSem.dec_clock q) := by
    simp [F,evalSem.dec_clock,Nat.sub_sub,Nat.add_comm]
  let P := fun n (s : evalSem.state φ) m xs => ∀ t r, s.clock ≤ n →
    evalSem.evaluate s m xs = (t,r) → is_record ci s.eval_state → k ≤ s.clock → out t r (evalSem.evaluate (F s) m xs)
  let Q := fun n (s : evalSem.state φ) m x ps v => ∀ t r, s.clock ≤ n →
    evalSem.evaluate_match s m x ps v = (t,r) → is_record ci s.eval_state → k ≤ s.clock → out t r (evalSem.evaluate_match (F s) m x ps v)
  let R := fun n (s : evalSem.state φ) m xs => ∀ t r, s.clock ≤ n →
    evaluate_decs s m xs = (t,r) → is_record ci s.eval_state → k ≤ s.clock → out t r (evaluate_decs (F s) m xs)
  have all : ∀ n : Nat, (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) ∧
      (∀ s m ds, R n s m ds) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have E : (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) := by
        apply evalSem.evaluate_ind
        obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := evalSem.evaluate_def (φ := φ)
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro s m t r l f recs ks
          rw [e0] at f ⊢
          cases f; exact .inl ⟨ks,rfl⟩
        · rintro s m a b xs ⟨g,h⟩ t r l f recs ks
          rw [e1] at f ⊢
          split at f
          · rename_i u v ev
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
            split at f <;> rename_i z w ev' <;> cases f
            all_goals
              rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩
              · rw [he]
                rcases g _ _ ev _ _ le ev' ru ku with ⟨kz,ge⟩|⟨q,ge,fr⟩
                · exact .inl ⟨kz,by simp only [ge]⟩
                · exact .inr ⟨_,by simp only [ge],fr⟩
              · rw [he]
                exact .inr ⟨q,rfl,trans fr (fe _ _ _ _ _ ⟨ev',ru⟩).2.1⟩
          · rename_i u v ev
            cases f
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · exact .inl ⟨ku,rfl⟩
            · exact .inr ⟨q,rfl,fr⟩
        · intro s m a t r l f recs ks
          rw [e2] at f ⊢
          cases f; exact .inl ⟨ks,rfl⟩
        · intro s m a h t r l f recs ks
          rw [e3] at f ⊢
          split at f <;> rename_i u v ev <;> cases f
          all_goals
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · exact .inl ⟨ku,rfl⟩
            · exact .inr ⟨q,rfl,fr⟩
        · rintro s m a ps ⟨g,h⟩ t r l f recs ks
          rw [e4] at f ⊢
          split at f <;> rename_i u v ev
          all_goals
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals simp only [show (F u).refs = u.refs from rfl]
              all_goals split at f <;> rename_i cond
              all_goals try simp only [cond,↓reduceIte]
              all_goals try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals exact g _ _ ⟨ev,cond⟩ _ _ le f ru ku
            · refine .inr ⟨q,rfl,trans fr ?_⟩
              try split at f
              all_goals first | (cases f; exact record_forward_refl _) | exact (fm _ _ _ _ _ _ _ ⟨f,ru⟩).2.1
        · intro s m c xs h t r l f recs ks
          rw [e5] at f ⊢
          split at f
          · rename_i yes
            rw [if_pos yes]
            split at f <;> rename_i u v ev <;> try split at f
            all_goals
              cases f
              rcases h yes _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
              · first | exact .inl ⟨ku,rfl⟩ | (rename_i eq; exact .inl ⟨ku,by simp [eq]⟩)
              · exact .inr ⟨q,rfl,fr⟩
          · rename_i no
            cases f; rw [if_neg no]; exact .inl ⟨ks,rfl⟩
        · intro s m a t r l f recs ks
          rw [e6] at f ⊢
          split at f <;> cases f <;> exact .inl ⟨ks,rfl⟩
        · intro s m a b t r l f recs ks
          rw [e7] at f ⊢
          cases f; exact .inl ⟨ks,rfl⟩
        · rintro s m o xs ⟨_,_,h⟩ t r l f recs ks
          obtain ⟨q,v,ev⟩ : ∃ q v, evalSem.evaluate s m (REVERSE xs) = (q,v) := ⟨_,_,rfl⟩
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          have rq := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have fw := (keepsApp _ _ _ _ _ _ _ _ ev f
            (fun _ _ _ _ _ _ e r => fe _ _ _ _ _ ⟨e,r⟩)
            (fun _ _ _ _ _ _ e r => fd _ _ _ _ _ ⟨e,r⟩) rq).2.1
          rw [e8,ev] at f
          rw [e8]
          rcases h _ _ l ev recs ks with ⟨kq,he⟩|⟨z,he,fr⟩
          rotate_left
          · rw [he]; exact .inr ⟨z,rfl,trans fr fw⟩
          rw [he]
          cases v with
          | Rerr => cases f; exact .inl ⟨kq,rfl⟩
          | Rval vs =>
            simp only at f ⊢
            have E0 := fun (u : evalSem.state φ) (lt : u.clock < q.clock) =>
              (ih _ (Nat.lt_of_lt_of_le lt le)).1 u
            have D0 := fun (u : evalSem.state φ) (lt : u.clock < q.clock) =>
              (ih _ (Nat.lt_of_lt_of_le lt le)).2.2 u
            simp only [show (F q).refs = q.refs from rfl,show (F q).ffi = q.ffi from rfl]
            split at f
            · rename_i op
              rw [if_pos op]
              split at f <;> try (cases f; exact .inl ⟨kq,rfl⟩)
              by_cases z : (F q).clock = 0
              · rw [if_pos z]
                exact .inr ⟨F q,rfl,fw⟩
              rw [if_neg z,dec]
              change q.clock - k ≠ 0 at z
              rw [if_neg (by omega)] at f
              exact E0 (evalSem.dec_clock q) (by simp [evalSem.dec_clock]; omega) _ _ _ _
                (Nat.le_refl _) f rq (by simp [evalSem.dec_clock]; omega)
            rename_i op
            rw [if_neg op]
            split at f
            · rename_i th
              rw [if_pos th]
              split at f <;> try (cases f; exact .inl ⟨kq,rfl⟩)
              split at f <;> try (cases f; exact .inl ⟨kq,rfl⟩)
              by_cases z : (F q).clock = 0
              · rw [if_pos z]
                exact .inr ⟨F q,rfl,fw⟩
              rw [if_neg z,dec]
              change q.clock - k ≠ 0 at z
              rw [if_neg (by omega)] at f
              have ea := E0 (evalSem.dec_clock q) (by simp [evalSem.dec_clock]; omega)
              split at f <;> rename_i u vs' run
              all_goals
                rcases ea _ _ _ _ (Nat.le_refl _) run rq (by simp [evalSem.dec_clock]; omega)
                  with ⟨ku,r'⟩|⟨w,r',fr⟩ <;> rw [r']
                · try simp only [show (F u).refs = u.refs from rfl]
                  try split at f
                  all_goals cases f; exact .inl ⟨ku,rfl⟩
                · try split at f
                  all_goals cases f; exact .inr ⟨w,rfl,fr⟩
            rename_i th
            rw [if_neg th]
            split at f
            · rename_i opEval
              rw [if_pos opEval]
              obtain ⟨p,init,fail,ret⟩ := is_record_do_eval_init (ffi := φ) ci _ rq
              simp only [init,fail] at f
              simp only [show (F q).eval_state = q.eval_state from rfl,init,fail]
              have step : evalSem.do_eval_res (REVERSE vs) (F q) =
                  (F (evalSem.do_eval_res (REVERSE vs) q).1,(evalSem.do_eval_res (REVERSE vs) q).2) := by
                have clk := (evalSemProps.do_eval_res_IMP (REVERSE vs) q (evalSem.do_eval_res (REVERSE vs) q).1
                  (evalSem.do_eval_res (REVERSE vs) q).2 rfl).1
                simp only [F,evalSemProps.do_eval_res_with_clock,clk]
              rw [step]
              split at f
              · rename_i u m1 ds run
                have clk := (evalSemProps.do_eval_res_IMP _ _ _ _ run).1
                have ru := ((keepsRes _ _ _ _ run).2 rq).1
                simp only [run]
                by_cases z : (F u).clock = 0
                · rw [if_pos z]
                  apply Or.inr
                  refine ⟨F u,rfl,?_⟩
                  split at f
                  · cases f; exact record_forward_refl _
                  split at f
                  · rename_i w m2 run'
                    obtain ⟨rw',fr,_⟩ := fd _ _ _ _ _ ⟨run',ru⟩
                    split at f
                    · cases f; exact fr
                    · rename_i x a decl
                      cases f
                      exact ((reset_env_generation_orac_eqs ci (orac_s a).oracle u.eval_state q.eval_state a).2.1).mpr
                        (trans fr (keepsDecl decl rw').2.1)
                  · rename_i w x run'
                    cases f
                    exact ((reset_env_generation_orac_eqs ci (orac_s w.eval_state).oracle u.eval_state q.eval_state w.eval_state).2.1).mpr
                      (fd _ _ _ _ _ ⟨run',ru⟩).2.1
                  · rename_i w x run'
                    cases f
                    exact (fd _ _ _ _ _ ⟨run',ru⟩).2.1
                rw [if_neg z,dec]
                change u.clock - k ≠ 0 at z
                rw [if_neg (by omega)] at f
                have da := D0 (evalSem.dec_clock u) (by simp [evalSem.dec_clock]; omega)
                split at f <;> rename_i w x run'
                all_goals
                  rcases da _ _ _ _ (Nat.le_refl _) run' ru (by simp [evalSem.dec_clock]; omega)
                    with ⟨kw,r'⟩|⟨y,r',fr⟩ <;> rw [r']
                · simp only [show (F w).eval_state = w.eval_state from rfl]
                  split at f <;> cases f <;> exact .inl ⟨kw,rfl⟩
                · split at f
                  · cases f; exact .inr ⟨y,rfl,fr⟩
                  · rename_i b a decl
                    cases f
                    have rw' := (fd _ _ _ _ _ ⟨run',ru⟩).1
                    exact .inr ⟨y,rfl,((reset_env_generation_orac_eqs ci (orac_s a).oracle y.eval_state q.eval_state a).2.1).mpr
                      (trans fr (keepsDecl decl rw').2.1)⟩
                · cases f; exact .inl ⟨kw,rfl⟩
                · cases f
                  exact .inr ⟨y,rfl,((reset_env_generation_orac_eqs ci (orac_s w.eval_state).oracle y.eval_state q.eval_state w.eval_state).2.1).mpr fr⟩
                · cases f; exact .inl ⟨kw,rfl⟩
                · cases f; exact .inr ⟨y,rfl,fr⟩
              · rename_i u err run
                cases f
                exact .inl ⟨by rw [(evalSemProps.do_eval_res_IMP _ _ _ _ run).1]; exact kq,by simp only [run]⟩
            rename_i notEval
            rw [if_neg notEval]
            split at f
            · rename_i ptr
              rw [if_pos ptr]
              repeat' first | (cases f; exact .inl ⟨kq,rfl⟩) | split at f
            · rename_i ptr
              rw [if_neg ptr]
              split at f <;> cases f <;> exact .inl ⟨kq,rfl⟩
        · rintro s m a b c ⟨g,h⟩ t r l f recs ks
          rw [e9] at f ⊢
          split at f <;> rename_i u v ev
          all_goals
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals split at f <;> rename_i cond
              all_goals try simp only [cond,↓reduceIte]
              all_goals try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals exact g _ _ _ ⟨ev,cond⟩ _ _ le f ru ku
            · refine .inr ⟨q,rfl,trans fr ?_⟩
              try split at f
              all_goals first | (cases f; exact record_forward_refl _) | exact (fe _ _ _ _ _ ⟨f,ru⟩).2.1
        · rintro s m a b c ⟨g,h⟩ t r l f recs ks
          rw [e10] at f ⊢
          split at f <;> rename_i u v ev
          all_goals
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals split at f <;> rename_i cond
              all_goals try simp only [cond,↓reduceIte]
              all_goals try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals exact g _ _ _ ⟨ev,cond⟩ _ _ le f ru ku
            · refine .inr ⟨q,rfl,trans fr ?_⟩
              try split at f
              all_goals first | (cases f; exact record_forward_refl _) | exact (fe _ _ _ _ _ ⟨f,ru⟩).2.1
        · rintro s m a b ⟨g,h⟩ t r l f recs ks
          rw [e11] at f ⊢
          split at f <;> rename_i u v ev
          all_goals
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals simp only [show (F u).refs = u.refs from rfl]
              all_goals split at f <;> rename_i cond
              all_goals try simp only [cond,↓reduceIte]
              all_goals try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals exact g _ _ ⟨ev,cond⟩ _ _ le f ru ku
            · refine .inr ⟨q,rfl,trans fr ?_⟩
              try split at f
              all_goals first | (cases f; exact record_forward_refl _) | exact (fm _ _ _ _ _ _ _ ⟨f,ru⟩).2.1
        · rintro s m a b c ⟨g,h⟩ t r l f recs ks
          rw [e12] at f ⊢
          split at f <;> rename_i u v ev
          all_goals
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · try (cases f; exact .inl ⟨ku,rfl⟩)
              all_goals exact g _ _ ev _ _ le f ru ku
            · refine .inr ⟨q,rfl,trans fr ?_⟩
              try split at f
              all_goals first | (cases f; exact record_forward_refl _) | exact (fe _ _ _ _ _ ⟨f,ru⟩).2.1
        · intro s m a b h t r l f recs ks
          rw [e13] at f ⊢
          split at f
          · rename_i yes
            rw [if_pos yes]
            exact h yes _ _ l f recs ks
          · rename_i no
            cases f; rw [if_neg no]; exact .inl ⟨ks,rfl⟩
        · intro s m a b h t r l f recs ks
          rw [e14] at f ⊢
          exact h _ _ l f recs ks
        · intro s m a b h t r l f recs ks
          rw [e15] at f ⊢
          exact h _ _ l f recs ks
        · intro s m a b h t r l f recs ks
          rw [e16] at f ⊢
          split at f
          · cases f; exact .inl ⟨ks,rfl⟩
          · rename_i u eq
            exact h _ eq _ _ l f recs ks
        · intro s m a b h t r l f recs ks
          rw [e17] at f ⊢
          split at f <;> rename_i u v ev <;> try split at f
          all_goals
            cases f
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · first | exact .inl ⟨ku,rfl⟩ | (rename_i eq; exact .inl ⟨ku,by simp [eq]⟩)
            · exact .inr ⟨q,rfl,fr⟩
        · intro s m a b t r l f recs ks
          rw [e18] at f ⊢
          cases f; exact .inl ⟨ks,rfl⟩
        · rintro s m x p a ps v ⟨g,h⟩ t r l f recs ks
          rw [e19] at f ⊢
          split at f
          · rename_i yes
            rw [if_pos yes,show (F s).refs = s.refs from rfl]
            split at f
            · rename_i eq
              exact h ⟨yes,eq⟩ _ _ l f recs ks
            · cases f; exact .inl ⟨ks,rfl⟩
            · rename_i z eq
              exact g _ ⟨yes,eq⟩ _ _ l f recs ks
          · rename_i no
            cases f; rw [if_neg no]; exact .inl ⟨ks,rfl⟩
      refine ⟨E.1,E.2,?_⟩
      apply evalSem.evaluate_decs_ind
      obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := evalSem.evaluate_decs_def (φ := φ)
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro s m t r l f recs ks
        rw [d0] at f ⊢
        cases f; exact .inl ⟨ks,rfl⟩
      · rintro s m a b xs ⟨g,h⟩ t r l f recs ks
        rw [d1] at f ⊢
        split at f
        · rename_i u v ev
          have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
          have ru := (fd _ _ _ _ _ ⟨ev,recs⟩).1
          split at f <;> rename_i z w ev' <;> cases f
          all_goals
            rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩
            · rw [he]
              rcases g _ _ ev _ _ le ev' ru ku with ⟨kz,ge⟩|⟨q,ge,fr⟩
              · exact .inl ⟨kz,by simp only [ge]⟩
              · exact .inr ⟨_,by simp only [ge,combine_dec_result],fr⟩
            · rw [he]
              exact .inr ⟨q,rfl,trans fr (fd _ _ _ _ _ ⟨ev',ru⟩).2.1⟩
        · rename_i u v ev
          cases f
          rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
          · exact .inl ⟨ku,rfl⟩
          · exact .inr ⟨q,rfl,fr⟩
      · intro s m a b c t r l f recs ks
        rw [d2] at f ⊢
        split at f
        · rename_i yes
          rw [if_pos yes]
          split at f <;> rename_i u v ev <;> cases f
          all_goals
            rcases E.1 _ _ _ _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
            · exact .inl ⟨ku,rfl⟩
            · exact .inr ⟨q,rfl,fr⟩
        · rename_i no
          cases f; rw [if_neg no]; exact .inl ⟨ks,rfl⟩
      · intro s m a b t r l f recs ks
        rw [d3] at f ⊢
        cases f; exact .inl ⟨ks,rfl⟩
      · intro s m a b t r l f recs ks
        rw [d4] at f ⊢
        split at f <;> rename_i cond <;> cases f <;> simp only [cond,↓reduceIte] <;>
          exact .inl ⟨ks,rfl⟩
      · intro s m a b c d t r l f recs ks
        rw [d5] at f ⊢
        cases f; exact .inl ⟨ks,rfl⟩
      · intro s m a t r l f recs ks
        rw [d6] at f ⊢
        rw [show (F s).eval_state = s.eval_state from rfl]
        split at f <;> cases f <;> exact .inl ⟨ks,rfl⟩
      · intro s m a b c t r l f recs ks
        rw [d7] at f ⊢
        cases f; exact .inl ⟨ks,rfl⟩
      · intro s m a b t r l f recs ks
        rw [d8] at f ⊢
        split at f <;> cases f <;> exact .inl ⟨ks,rfl⟩
      · intro s m a b h t r l f recs ks
        rw [d9] at f ⊢
        split at f
        rename_i u v ev
        cases f
        rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
        · exact .inl ⟨ku,rfl⟩
        · exact .inr ⟨q,rfl,fr⟩
      · rintro s m a b ⟨g,h⟩ t r l f recs ks
        rw [d10] at f ⊢
        split at f <;> rename_i u v ev
        all_goals
          have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
          have ru := (fd _ _ _ _ _ ⟨ev,recs⟩).1
          rcases h _ _ l ev recs ks with ⟨ku,he⟩|⟨q,he,fr⟩ <;> rw [he]
          · try (cases f; exact .inl ⟨ku,rfl⟩)
            all_goals exact g _ _ ev _ _ le f ru ku
          · refine .inr ⟨q,rfl,trans fr ?_⟩
            try split at f
            all_goals first | (cases f; exact record_forward_refl _) | exact (fd _ _ _ _ _ ⟨f,ru⟩).2.1
  exact ⟨fun s m xs t r ⟨e,h,a⟩ => (all s.clock).1 s m xs t r (Nat.le_refl _) e h a,
    fun s m x ps v t r ⟨e,h,a⟩ => (all s.clock).2.1 s m x ps v t r (Nat.le_refl _) e h a,
    fun s m ds t r ⟨e,h,a⟩ => (all s.clock).2.2 s m ds t r (Nat.le_refl _) e h a⟩

/- HOL4: ptr_eq_lockstep i s t <=>
  (?po. t = s with ptr_eq_oracle := po) /\
  (!j. j + FST (FST ((orac_s s.eval_state).oracle 0)) <= i ==>
    s.ptr_eq_oracle j = t.ptr_eq_oracle j) -/
def ptr_eq_lockstep {φ : Type} (i : Nat) (s t : evalSem.state φ) : Prop :=
  (∃ po, t = { s with ptr_eq_oracle := po }) ∧
  ∀ j, j + ((orac_s s.eval_state).oracle 0).1.1 ≤ i → s.ptr_eq_oracle j = t.ptr_eq_oracle j

/- HOL4: ptr_eq_lockstep i s t ==>
  t.eval_state = s.eval_state /\ t.refs = s.refs /\ t.clock = s.clock /\
  t.ffi = s.ffi /\ t.next_type_stamp = s.next_type_stamp /\
  t.next_exn_stamp = s.next_exn_stamp -/
theorem ptr_eq_lockstep_simps {φ : Type} (i : Nat) (s t : evalSem.state φ) :
    ptr_eq_lockstep i s t →
    t.eval_state = s.eval_state ∧ t.refs = s.refs ∧ t.clock = s.clock ∧
    t.ffi = s.ffi ∧ t.next_type_stamp = s.next_type_stamp ∧
    t.next_exn_stamp = s.next_exn_stamp := by
  rintro ⟨⟨_,rfl⟩,_⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/- HOL4: ptr_eq_lockstep i s t /\ FST (FST ((orac_s s.eval_state).oracle 0)) <= i ==>
  s.ptr_eq_oracle 0 = t.ptr_eq_oracle 0 -/
theorem ptr_eq_lockstep_0 {φ : Type} (i : Nat) (s t : evalSem.state φ) :
    ptr_eq_lockstep i s t ∧ ((orac_s s.eval_state).oracle 0).1.1 ≤ i →
    s.ptr_eq_oracle 0 = t.ptr_eq_oracle 0 := by
  exact fun h => h.1.2 0 (by simpa using h.2)

/- HOL4: ptr_eq_lockstep i s t /\ FST (FST ((orac_s s.eval_state).oracle 0)) <= i ==>
  ptr_eq_lockstep i
    (s with ptr_eq_oracle :=
      (0 =+ misc$shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle)
    (t with ptr_eq_oracle :=
      (0 =+ misc$shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle) -/
theorem ptr_eq_lockstep_step {φ : Type} (i : Nat) (s t : evalSem.state φ) :
    ptr_eq_lockstep i s t ∧ ((orac_s s.eval_state).oracle 0).1.1 ≤ i →
    ptr_eq_lockstep i
      { s with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle }
      { t with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle } := by
  intro h
  have e := ptr_eq_lockstep_0 i s t h
  obtain ⟨⟨⟨po,rfl⟩,f⟩,_⟩ := h
  refine ⟨⟨_,rfl⟩,?_⟩
  intro j hj
  simp only [UPDATE] at *
  split
  · rw [e]
  · exact f j hj

/- HOL4: do_eval vs es = SOME (env1, decs, es1) /\ is_record ^ci es ==>
  FST (FST ((orac_s es1).oracle 0)) = FST (FST ((orac_s es).oracle 0)) + 1 -/
theorem do_eval_record_count {config : Type} (ci : compiler_instance config) (vs : List v)
    (es es1 : Option eval_state) (env1 : sem_env v) (decs : List dec) :
    evalSem.do_eval vs es = some (env1, decs, es1) ∧ is_record ci es →
    ((orac_s es1).oracle 0).1.1 = ((orac_s es).oracle 0).1.1 + 1 := by
  rintro ⟨h,r⟩
  obtain ⟨o,rfl⟩ := is_record_IMP _ _ r
  change o.custom_do_eval = _ at r
  simp only [evalSem.do_eval,r] at h
  split at h <;> try contradiction
  rename_i i u ds e
  split at h <;> try contradiction
  cases h
  unfold do_eval_record at e
  simp only at e
  repeat' first | split at e | contradiction | simp only [ite_eq_iff] at e
  all_goals cases e; simp [orac_s,evalSem.add_env_generation]

/- HOL4: ptr_eq_lockstep i s t <=>
  (!j. j + FST (FST ((orac_s s.eval_state).oracle 0)) <= i ==>
    s.ptr_eq_oracle j = t.ptr_eq_oracle j) /\
  t.clock = s.clock /\ t.refs = s.refs /\ t.ffi = s.ffi /\
  t.next_type_stamp = s.next_type_stamp /\
  t.next_exn_stamp = s.next_exn_stamp /\ t.eval_state = s.eval_state -/
theorem ptr_eq_lockstep_alt {φ : Type} (i : Nat) (s t : evalSem.state φ) :
    ptr_eq_lockstep i s t ↔
    (∀ j, j + ((orac_s s.eval_state).oracle 0).1.1 ≤ i → s.ptr_eq_oracle j = t.ptr_eq_oracle j) ∧
    t.clock = s.clock ∧ t.refs = s.refs ∧ t.ffi = s.ffi ∧
    t.next_type_stamp = s.next_type_stamp ∧
    t.next_exn_stamp = s.next_exn_stamp ∧ t.eval_state = s.eval_state := by
  constructor
  · rintro ⟨⟨_,rfl⟩,f⟩
    exact ⟨f,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨f,h⟩
    refine ⟨⟨t.ptr_eq_oracle,?_⟩,f⟩
    cases s; cases t
    simp_all

/- HOL4: ptr_eq_lockstep i s t ==>
  ptr_eq_lockstep i (dec_clock s) (dec_clock t) -/
theorem ptr_eq_lockstep_dec_clock {φ : Type} (i : Nat) (s t : evalSem.state φ) :
    ptr_eq_lockstep i s t → ptr_eq_lockstep i (evalSem.dec_clock s) (evalSem.dec_clock t) := by
  rintro ⟨⟨_,rfl⟩,f⟩
  exact ⟨⟨_,rfl⟩,f⟩

/- HOL4: ptr_eq_settled i es es' <=>
  i < FST (FST ((orac_s es).oracle 0)) /\
  i < FST (FST ((orac_s es').oracle 0)) /\
  (!j. 0 < j /\ j <= i + 1 ==> (orac_s es).oracle j = (orac_s es').oracle j) -/
def ptr_eq_settled (i : Nat) (es es' : Option eval_state) : Prop :=
  i < ((orac_s es).oracle 0).1.1 ∧ i < ((orac_s es').oracle 0).1.1 ∧
  ∀ j, 0 < j ∧ j ≤ i + 1 → (orac_s es).oracle j = (orac_s es').oracle j

/- HOL4: ptr_eq_lockstep i s t /\ i < FST (FST ((orac_s s.eval_state).oracle 0)) ==>
  ptr_eq_settled i s.eval_state t.eval_state -/
theorem ptr_eq_lockstep_settled {φ : Type} (i : Nat) (s t : evalSem.state φ) :
    ptr_eq_lockstep i s t ∧ i < ((orac_s s.eval_state).oracle 0).1.1 →
    ptr_eq_settled i s.eval_state t.eval_state := by
  rintro ⟨⟨⟨_,rfl⟩,_⟩,h⟩
  exact ⟨h,h,fun _ _ => rfl⟩

/- HOL4: ptr_eq_lockstep i s t /\
  FST (FST ((orac_s es1).oracle 0)) =
    FST (FST ((orac_s s.eval_state).oracle 0)) + 1 ==>
  ptr_eq_lockstep i
    (s with <| eval_state := es1;
               ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>)
    (t with <| eval_state := es1;
               ptr_eq_oracle := shift_seq 1 t.ptr_eq_oracle |>) -/
theorem ptr_eq_lockstep_eval {φ : Type} (i : Nat) (s t : evalSem.state φ) (es1 : Option eval_state) :
    ptr_eq_lockstep i s t ∧
    ((orac_s es1).oracle 0).1.1 = ((orac_s s.eval_state).oracle 0).1.1 + 1 →
    ptr_eq_lockstep i
      { s with eval_state := es1, ptr_eq_oracle := misc.shift_seq 1 s.ptr_eq_oracle }
      { t with eval_state := es1, ptr_eq_oracle := misc.shift_seq 1 t.ptr_eq_oracle } := by
  rintro ⟨⟨⟨_,rfl⟩,f⟩,h⟩
  refine ⟨⟨_,rfl⟩,?_⟩
  intro j hj
  change j + ((orac_s es1).oracle 0).1.1 ≤ i at hj
  exact f (j+1) (by omega)

/- HOL4: ptr_eq_lockstep i s t ==>
  (s.ptr_eq_oracle 0 0 = t.ptr_eq_oracle 0 0 /\
   ptr_eq_lockstep i
     (s with ptr_eq_oracle :=
       (0 =+ shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle)
     (t with ptr_eq_oracle :=
       (0 =+ shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle)) \/
  ptr_eq_settled i s.eval_state t.eval_state -/
theorem ptr_eq_lockstep_ptr_eq {φ : Type} (i : Nat) (s t : evalSem.state φ) :
    ptr_eq_lockstep i s t →
    ((s.ptr_eq_oracle 0 0 ↔ t.ptr_eq_oracle 0 0) ∧
      ptr_eq_lockstep i
        { s with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (s.ptr_eq_oracle 0)) s.ptr_eq_oracle }
        { t with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle }) ∨
    ptr_eq_settled i s.eval_state t.eval_state := by
  intro h
  by_cases k : ((orac_s s.eval_state).oracle 0).1.1 ≤ i
  · exact .inl ⟨by rw [ptr_eq_lockstep_0 i s t ⟨h,k⟩],ptr_eq_lockstep_step i s t ⟨h,k⟩⟩
  · exact .inr (ptr_eq_lockstep_settled i s t ⟨h,by omega⟩)

/- HOL4: (dec_clock s).eval_state = s.eval_state -/
theorem dec_clock_eval_state {φ : Type} (s : evalSem.state φ) :
    (evalSem.dec_clock s).eval_state = s.eval_state := by
  rfl

/- HOL4: (ptr_eq_settled i (reset_env_generation es1 es2) es3 <=>
    ptr_eq_settled i es2 es3) /\
  (ptr_eq_settled i es3 (reset_env_generation es1 es2) <=>
    ptr_eq_settled i es3 es2) -/
theorem ptr_eq_settled_reset (i : Nat) (es1 es2 es3 : Option eval_state) :
    (ptr_eq_settled i (evalSem.reset_env_generation es1 es2) es3 ↔ ptr_eq_settled i es2 es3) ∧
    (ptr_eq_settled i es3 (evalSem.reset_env_generation es1 es2) ↔ ptr_eq_settled i es3 es2) := by
  have e : (orac_s (evalSem.reset_env_generation es1 es2)).oracle = (orac_s es2).oracle := by
    rcases es1 with _|(_|_|_|_) <;> rcases es2 with _|(_|_|_|_) <;> rfl
  simp only [ptr_eq_settled,e,and_self,iff_self]

/- HOL4: ptr_eq_lockstep i s t /\
  FST (FST ((orac_s es2).oracle 0)) =
    FST (FST ((orac_s s.eval_state).oracle 0)) ==>
  ptr_eq_lockstep i (s with eval_state := es2) (t with eval_state := es2) -/
theorem ptr_eq_lockstep_eval_state {φ : Type} (i : Nat) (s t : evalSem.state φ)
    (es2 : Option eval_state) :
    ptr_eq_lockstep i s t ∧
    ((orac_s es2).oracle 0).1.1 = ((orac_s s.eval_state).oracle 0).1.1 →
    ptr_eq_lockstep i { s with eval_state := es2 } { t with eval_state := es2 } := by
  rintro ⟨⟨⟨_,rfl⟩,f⟩,h⟩
  refine ⟨⟨_,rfl⟩,?_⟩
  intro j hj
  apply f
  rw [← h]
  exact hj

/- HOL4: ptr_eq_settled i es es' /\ record_forward es es2 /\ record_forward es' es2' ==>
  ptr_eq_settled i es2 es2' -/
theorem ptr_eq_settled_forward (i : Nat) (es es' es2 es2' : Option eval_state) :
    ptr_eq_settled i es es' ∧ record_forward es es2 ∧ record_forward es' es2' →
    ptr_eq_settled i es2 es2' := by
  have move (a b : Option eval_state) (h : i < ((orac_s a).oracle 0).1.1) (f : record_forward a b) :
      i < ((orac_s b).oracle 0).1.1 ∧ ∀ j, 0 < j ∧ j ≤ i+1 → (orac_s b).oracle j = (orac_s a).oracle j := by
    rcases a with _|(_|_|_|_) <;> rcases b with _|(_|_|_|_) <;>
      simp [record_forward,orac_s] at f h ⊢ <;> try assumption
    exact ⟨Nat.lt_of_lt_of_le h f.1,fun j p q => f.2 j p (by omega)⟩
  rintro ⟨⟨a,b,g⟩,f,k⟩
  obtain ⟨u,p⟩ := move _ _ a f
  obtain ⟨w,q⟩ := move _ _ b k
  exact ⟨u,w,fun j h => (p j h).trans ((g j h).trans (q j h).symm)⟩

/- HOL4: declare_env es env = SOME (x, es2) ==>
  (orac_s es2).oracle = (orac_s es).oracle -/
theorem declare_env_orac (es es2 : Option eval_state) (env : sem_env v) (x : v) :
    evalSem.declare_env es env = some (x, es2) → (orac_s es2).oracle = (orac_s es).oracle := by
  rcases es with _|(_|_|_|_) <;> simp [evalSem.declare_env]
  all_goals try split
  all_goals simp_all [orac_s]
  all_goals rintro _ rfl; rfl

/- HOL4: evaluate ^s env (REVERSE es) = (q, r) /\ is_record ^ci s.eval_state /\
  evaluate s env [App op es] = (s', res) ==>
  record_forward q.eval_state s'.eval_state -/
theorem evaluate_App_record_forward {config φ : Type} (ci : compiler_instance config)
    (s q s' : evalSem.state φ) (env : sem_env v) (es : List exp) (o' : op) (r res : result (List v) v) :
    evalSem.evaluate s env (REVERSE es) = (q, r) ∧ is_record ci s.eval_state ∧
    evalSem.evaluate s env [App o' es] = (s', res) →
    record_forward q.eval_state s'.eval_state := by
  rintro ⟨ev,h,app⟩
  obtain ⟨E,_,D⟩ := evaluate_is_record_forward (φ := φ) ci
  exact (keepsApp _ _ _ _ _ _ _ _ ev app
    (fun _ _ _ _ _ _ e r => E _ _ _ _ _ ⟨e,r⟩)
    (fun _ _ _ _ _ _ e r => D _ _ _ _ _ ⟨e,r⟩)
    (E _ _ _ _ _ ⟨ev,h⟩).1).2.1

/- HOL4: (! ^s env exps s' res t t' res'.
  ptr_eq_lockstep i s t /\
  evaluate s env exps = (s', res) /\
  evaluate t env exps = (t', res') /\
  is_record ci s.eval_state
  ==>
  (ptr_eq_lockstep i s' t' /\ res' = res) \/
  ptr_eq_settled i s'.eval_state t'.eval_state)
  /\
  (! ^s env x pes err_x s' res t t' res'.
  ptr_eq_lockstep i s t /\
  evaluate_match s env x pes err_x = (s', res) /\
  evaluate_match t env x pes err_x = (t', res') /\
  is_record ci s.eval_state
  ==>
  (ptr_eq_lockstep i s' t' /\ res' = res) \/
  ptr_eq_settled i s'.eval_state t'.eval_state)
  /\
  (! ^s env decs s' res t t' res'.
  ptr_eq_lockstep i s t /\
  evaluate_decs s env decs = (s', res) /\
  evaluate_decs t env decs = (t', res') /\
  is_record ci s.eval_state
  ==>
  (ptr_eq_lockstep i s' t' /\ res' = res) \/
  ptr_eq_settled i s'.eval_state t'.eval_state) -/
set_option maxHeartbeats 5000000 in
theorem evaluate_ptr_eq_prefix {config φ : Type} (ci : compiler_instance config) (i : Nat) :
    (∀ (s : evalSem.state φ) env exps s' res t t' res',
      ptr_eq_lockstep i s t ∧
      evalSem.evaluate s env exps = (s', res) ∧
      evalSem.evaluate t env exps = (t', res') ∧
      is_record ci s.eval_state →
      (ptr_eq_lockstep i s' t' ∧ res' = res) ∨ ptr_eq_settled i s'.eval_state t'.eval_state) ∧
    (∀ (s : evalSem.state φ) env x pes err_x s' res t t' res',
      ptr_eq_lockstep i s t ∧
      evalSem.evaluate_match s env x pes err_x = (s', res) ∧
      evalSem.evaluate_match t env x pes err_x = (t', res') ∧
      is_record ci s.eval_state →
      (ptr_eq_lockstep i s' t' ∧ res' = res) ∨ ptr_eq_settled i s'.eval_state t'.eval_state) ∧
    (∀ (s : evalSem.state φ) env decs s' res t t' res',
      ptr_eq_lockstep i s t ∧
      evaluate_decs s env decs = (s', res) ∧
      evaluate_decs t env decs = (t', res') ∧
      is_record ci s.eval_state →
      (ptr_eq_lockstep i s' t' ∧ res' = res) ∨ ptr_eq_settled i s'.eval_state t'.eval_state) := by
  by_cases ne : Nonempty φ
  case neg =>
    refine ⟨?_,?_,?_⟩ <;> intro s <;> exact (ne ⟨s.ffi.ffi_state⟩).elim
  letI := ne
  obtain ⟨fe,fm,fd⟩ := evaluate_is_record_forward (φ := φ) ci
  have step {x y a b} (e : ptr_eq_settled i x y) (p : record_forward x a)
      (q : record_forward y b) := ptr_eq_settled_forward i x y a b ⟨e,p,q⟩
  have recL {s t : evalSem.state φ} (h : is_record ci s.eval_state) (g : ptr_eq_lockstep i s t) :
      is_record ci t.eval_state := by rw [(ptr_eq_lockstep_simps _ _ _ g).1]; exact h
  let P := fun n (s : evalSem.state φ) m xs => ∀ t r, s.clock ≤ n →
    evalSem.evaluate s m xs = (t,r) → is_record ci s.eval_state →
      ∀ s' t' r', ptr_eq_lockstep i s s' → evalSem.evaluate s' m xs = (t',r') →
      (ptr_eq_lockstep i t t' ∧ r' = r) ∨ ptr_eq_settled i t.eval_state t'.eval_state
  let Q := fun n (s : evalSem.state φ) m x ps v => ∀ t r, s.clock ≤ n →
    evalSem.evaluate_match s m x ps v = (t,r) → is_record ci s.eval_state →
      ∀ s' t' r', ptr_eq_lockstep i s s' → evalSem.evaluate_match s' m x ps v = (t',r') →
      (ptr_eq_lockstep i t t' ∧ r' = r) ∨ ptr_eq_settled i t.eval_state t'.eval_state
  let R := fun n (s : evalSem.state φ) m xs => ∀ t r, s.clock ≤ n →
    evaluate_decs s m xs = (t,r) → is_record ci s.eval_state →
      ∀ s' t' r', ptr_eq_lockstep i s s' → evaluate_decs s' m xs = (t',r') →
      (ptr_eq_lockstep i t t' ∧ r' = r) ∨ ptr_eq_settled i t.eval_state t'.eval_state
  have all : ∀ n : Nat, (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) ∧
      (∀ s m ds, R n s m ds) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have E : (∀ s m xs, P n s m xs) ∧ (∀ s m x ps v, Q n s m x ps v) := by
        apply evalSem.evaluate_ind
        obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := evalSem.evaluate_def (φ := φ)
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro s m t r l f recs s' t' r' lock f'
          rw [e0] at f f'
          cases f; cases f'; exact .inl ⟨lock,rfl⟩
        · rintro s m a b xs ⟨g,h⟩ t r l f recs s' t' r' lock f'
          rw [e1] at f f'
          generalize ev : evalSem.evaluate s m [a] = pair at f
          generalize ev' : evalSem.evaluate s' m [a] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            cases y with
            | Rerr => cases f; cases f'; exact .inl ⟨lu,rfl⟩
            | Rval v =>
              simp only at f f'
              split at f <;> rename_i z w run <;> split at f' <;> rename_i z' w' run'
              all_goals
                cases f; cases f'
                rcases g _ _ ev _ _ le run ru _ _ _ lu run' with ⟨ls,eq⟩|st
                · cases eq <;> exact .inl ⟨ls,rfl⟩
                · exact .inr st
          · refine .inr (step settled ?_ ?_)
            · cases y <;> simp only at f
              all_goals repeat' first
                | (cases f; exact record_forward_refl _)
                | exact (fe _ _ _ _ _ ⟨f,ru⟩).2.1
                | (split at f <;> rename_i run <;> cases f <;> exact (fe _ _ _ _ _ ⟨run,ru⟩).2.1)
                | split at f
            · cases y' <;> simp only at f'
              all_goals repeat' first
                | (cases f'; exact record_forward_refl _)
                | exact (fe _ _ _ _ _ ⟨f',ru'⟩).2.1
                | (split at f' <;> rename_i run <;> cases f' <;> exact (fe _ _ _ _ _ ⟨run,ru'⟩).2.1)
                | split at f'
        · intro s m a t r l f recs s' t' r' lock f'
          rw [e2] at f f'
          cases f; cases f'; exact .inl ⟨lock,rfl⟩
        · intro s m a h t r l f recs s' t' r' lock f'
          rw [e3] at f f'
          generalize ev : evalSem.evaluate s m [a] = pair at f
          generalize ev' : evalSem.evaluate s' m [a] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            cases y <;> cases f <;> cases f' <;> exact .inl ⟨lu,rfl⟩
          · cases y <;> cases y' <;> simp only at f f'
            all_goals cases f; cases f'; exact .inr settled
        · rintro s m a ps ⟨g,h⟩ t r l f recs s' t' r' lock f'
          rw [e4] at f f'
          generalize ev : evalSem.evaluate s m [a] = pair at f
          generalize ev' : evalSem.evaluate s' m [a] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            rcases y with _|(_|_) <;> simp only at f f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            rw [(ptr_eq_lockstep_simps _ _ _ lu).2.1] at f'
            split at f <;> rename_i cond
            all_goals simp only [cond,↓reduceIte] at f'
            all_goals try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            exact g _ _ ⟨ev,cond⟩ _ _ le f ru _ _ _ lu f'
          · refine .inr (step settled ?_ ?_)
            · rcases y with _|(_|_) <;> simp only at f
              all_goals repeat' first
                | (cases f; exact record_forward_refl _)
                | exact (fm _ _ _ _ _ _ _ ⟨f,ru⟩).2.1
                | (split at f <;> rename_i run <;> cases f <;> exact (fe _ _ _ _ _ ⟨run,ru⟩).2.1)
                | split at f
            · rcases y' with _|(_|_) <;> simp only at f'
              all_goals repeat' first
                | (cases f'; exact record_forward_refl _)
                | exact (fm _ _ _ _ _ _ _ ⟨f',ru'⟩).2.1
                | (split at f' <;> rename_i run <;> cases f' <;> exact (fe _ _ _ _ _ ⟨run,ru'⟩).2.1)
                | split at f'
        · intro s m c xs h t r l f recs s' t' r' lock f'
          rw [e5] at f f'
          split at f
          · rename_i yes
            rw [if_pos yes] at f'
            generalize ev : evalSem.evaluate s m (REVERSE xs) = pair at f
            generalize ev' : evalSem.evaluate s' m (REVERSE xs) = pair' at f'
            obtain ⟨u,y⟩ := pair
            obtain ⟨u',y'⟩ := pair'
            have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
            have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
            have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
            rcases h yes _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
            · subst y'
              cases y <;> simp only at f f' <;> try (split at f <;> rename_i eq <;> rw [eq] at f')
              all_goals cases f; cases f'; exact .inl ⟨lu,rfl⟩
            · cases y <;> cases y' <;> simp only at f f'
              all_goals try split at f
              all_goals try split at f'
              all_goals cases f; cases f'; exact .inr settled
          · rename_i no
            rw [if_neg no] at f'
            cases f; cases f'; exact .inl ⟨lock,rfl⟩
        · intro s m a t r l f recs s' t' r' lock f'
          rw [e6] at f f'
          split at f <;> rename_i se <;> rw [se] at f' <;> cases f <;> cases f' <;> exact .inl ⟨lock,rfl⟩
        · intro s m a b t r l f recs s' t' r' lock f'
          rw [e7] at f f'
          cases f; cases f'; exact .inl ⟨lock,rfl⟩
        · rintro s m o xs ⟨_,_,h⟩ t r l f recs s' t' r' lock f'
          obtain ⟨u,y,ev⟩ : ∃ u y, evalSem.evaluate s m (REVERSE xs) = (u,y) := ⟨_,_,rfl⟩
          obtain ⟨u',y',ev'⟩ : ∃ u' y', evalSem.evaluate s' m (REVERSE xs) = (u',y') := ⟨_,_,rfl⟩
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            rw [e8,ev] at f
            rw [e8,ev'] at f'
            cases y with
            | Rerr => cases f; cases f'; exact .inl ⟨lu,rfl⟩
            | Rval vs =>
              simp only at f f'
              obtain ⟨es,refs,clk,ffiEq,_⟩ := ptr_eq_lockstep_simps _ _ _ lu
              have E0 := fun (q : evalSem.state φ) (lt : q.clock < u.clock) =>
                (ih _ (Nat.lt_of_lt_of_le lt le)).1 q
              have D0 := fun (q : evalSem.state φ) (lt : q.clock < u.clock) =>
                (ih _ (Nat.lt_of_lt_of_le lt le)).2.2 q
              split at f
              · rename_i op
                rw [if_pos op,clk] at f'
                split at f <;> rename_i eq <;> rw [eq] at f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
                split at f
                · rename_i z
                  simp only [z,↓reduceIte] at f'
                  cases f; cases f'; exact .inl ⟨lu,rfl⟩
                · rename_i z
                  simp only [z,↓reduceIte] at f'
                  exact E0 (evalSem.dec_clock u) (by simp [evalSem.dec_clock]; omega) _ _ _ _
                    (Nat.le_refl _) f ru _ _ _ (ptr_eq_lockstep_dec_clock _ _ _ lu) f'
              rename_i op
              rw [if_neg op] at f'
              split at f
              · rename_i th
                rw [if_pos th,refs,clk] at f'
                split at f <;> rename_i eq <;> rw [eq] at f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
                simp only at f'
                split at f <;> rename_i app <;> rw [app] at f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
                split at f
                · rename_i z
                  simp only [z,↓reduceIte] at f'
                  cases f; cases f'; exact .inl ⟨lu,rfl⟩
                rename_i z
                simp only [z,↓reduceIte] at f'
                have ea := E0 (evalSem.dec_clock u) (by simp [evalSem.dec_clock]; omega)
                split at f <;> rename_i w x run <;> split at f' <;> rename_i w' x' run'
                all_goals
                  rcases ea _ _ _ _ (Nat.le_refl _) run ru _ _ _ (ptr_eq_lockstep_dec_clock _ _ _ lu) run'
                    with ⟨lw,eqr⟩|st
                  · cases eqr
                    all_goals try (cases f; cases f'; exact .inl ⟨lw,rfl⟩)
                    all_goals
                      rw [(ptr_eq_lockstep_simps _ _ _ lw).2.1] at f'
                      split at f <;> rename_i upd <;> rw [upd] at f' <;> cases f <;> cases f'
                      · exact .inl ⟨lw,rfl⟩
                      · obtain ⟨⟨_,rfl⟩,g⟩ := lw
                        exact .inl ⟨⟨⟨_,rfl⟩,g⟩,rfl⟩
                  · try split at f
                    all_goals try split at f'
                    all_goals cases f; cases f'; exact .inr st
              rename_i th
              rw [if_neg th] at f'
              split at f
              · rename_i eval
                rw [if_pos eval] at f'
                obtain ⟨p,init,fail,ret⟩ := is_record_do_eval_init (ffi := φ) ci _ ru
                have d := evalSemProps.do_eval_res_not_EvalRun u (REVERSE vs)
                  ⟨is_record_not_EvalRun _ _ ru,p⟩
                have d' := evalSemProps.do_eval_res_not_EvalRun u' (REVERSE vs)
                  (by rw [es]; exact ⟨is_record_not_EvalRun _ _ ru,p⟩)
                simp only [d,d',es,init,fail,ret] at f f'
                generalize ev1 : evalSem.do_eval (REVERSE vs) u.eval_state = ans at f f'
                rcases ans with _|⟨m1,ds,a⟩
                · cases f; cases f'; exact .inl ⟨lu,rfl⟩
                let q := {u with eval_state := a, ptr_eq_oracle := shift_seq 1 u.ptr_eq_oracle}
                let q' := {u' with eval_state := a, ptr_eq_oracle := shift_seq 1 u'.ptr_eq_oracle}
                have lq : ptr_eq_lockstep i q q' := ptr_eq_lockstep_eval i u u' a
                  ⟨lu,do_eval_record_count _ _ _ _ _ _ ⟨ev1,ru⟩⟩
                have rq := (insert_do_eval ci (orac_s a).oracle _ _ _ _ _ ⟨ev1,ru⟩).1
                simp only at f f'
                split at f
                · rename_i z
                  rw [if_pos (show u'.clock = 0 by rw [clk]; exact z)] at f'
                  cases f; cases f'; exact .inl ⟨lq,rfl⟩
                rename_i z
                rw [if_neg (show u'.clock ≠ 0 by rw [clk]; exact z)] at f'
                generalize run : evaluate_decs (evalSem.dec_clock q) m1 ds = pair at f
                generalize run' : evaluate_decs (evalSem.dec_clock q') m1 ds = pair' at f'
                obtain ⟨w,x⟩ := pair
                obtain ⟨w',x'⟩ := pair'
                have da := D0 (evalSem.dec_clock q) (by simp [q,evalSem.dec_clock]; omega)
                rcases da _ _ _ _ (Nat.le_refl _) run rq _ _ _ (ptr_eq_lockstep_dec_clock _ _ _ lq) run'
                  with ⟨lw,eqr⟩|st
                · subst x'
                  rcases x with _|(_|_) <;> simp only at f f'
                  · rw [(ptr_eq_lockstep_simps _ _ _ lw).1] at f'
                    split at f <;> rename_i decl <;> rw [decl] at f' <;> cases f <;> cases f'
                    · exact .inl ⟨lw,rfl⟩
                    · rename_i nm a'
                      have ro := (reset_env_generation_orac_eqs ci (orac_s a').oracle a u.eval_state a').2.2.2.2.2
                      exact .inl ⟨ptr_eq_lockstep_eval_state i w w' _ ⟨lw,by rw [ro,declare_env_orac _ _ _ _ decl]⟩,rfl⟩
                  · rw [(ptr_eq_lockstep_simps _ _ _ lw).1] at f'
                    cases f; cases f'
                    have ro := (reset_env_generation_orac_eqs ci (orac_s a).oracle a u.eval_state w.eval_state).2.2.2.2.2
                    exact .inl ⟨ptr_eq_lockstep_eval_state i w w' _ ⟨lw,by rw [ro]⟩,rfl⟩
                  · cases f; cases f'; exact .inl ⟨lw,rfl⟩
                · refine .inr (step st ?_ ?_)
                  · rcases x with _|(_|_) <;> simp only at f
                    · split at f
                      · cases f; exact record_forward_refl _
                      · rename_i nm a' decl
                        cases f
                        exact ((reset_env_generation_orac_eqs ci (orac_s a).oracle w.eval_state u.eval_state a').2.1).mpr
                          (keepsDecl decl (fd _ _ _ _ _ ⟨run,rq⟩).1).2.1
                    · cases f
                      exact ((reset_env_generation_orac_eqs ci (orac_s a).oracle w.eval_state u.eval_state w.eval_state).2.1).mpr
                        (record_forward_refl _)
                    · cases f; exact record_forward_refl _
                  · rcases x' with _|(_|_) <;> simp only at f'
                    · split at f'
                      · cases f'; exact record_forward_refl _
                      · rename_i nm a' decl
                        cases f'
                        exact ((reset_env_generation_orac_eqs ci (orac_s a).oracle w'.eval_state u.eval_state a').2.1).mpr
                          (keepsDecl decl (fd _ _ _ _ _ ⟨run',rq⟩).1).2.1
                    · cases f'
                      exact ((reset_env_generation_orac_eqs ci (orac_s a).oracle w'.eval_state u.eval_state w'.eval_state).2.1).mpr
                        (record_forward_refl _)
                    · cases f'; exact record_forward_refl _
              rename_i eval
              rw [if_neg eval] at f'
              split at f
              · rename_i ptr
                rw [if_pos ptr] at f'
                split at f <;> rename_i eq <;> rw [eq] at f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
                simp only at f'
                split at f <;> rename_i cmp <;> rw [cmp] at f' <;> cases f <;> cases f'
                · rcases ptr_eq_lockstep_ptr_eq _ _ _ lu with ⟨e,g⟩|st
                  · exact .inl ⟨g,by rw [e]⟩
                  · exact .inr st
                · exact .inl ⟨lu,rfl⟩
              · rename_i ptr
                rw [if_neg ptr,refs,ffiEq] at f'
                split at f <;> rename_i app <;> rw [app] at f' <;> cases f <;> cases f'
                · exact .inl ⟨lu,rfl⟩
                · obtain ⟨⟨_,rfl⟩,g⟩ := lu
                  exact .inl ⟨⟨⟨_,rfl⟩,g⟩,rfl⟩
          · exact .inr (step settled (evaluate_App_record_forward _ _ _ _ _ _ _ _ _ ⟨ev,recs,f⟩)
              (evaluate_App_record_forward _ _ _ _ _ _ _ _ _ ⟨ev',recL recs lock,f'⟩))
        · rintro s m a b c ⟨g,h⟩ t r l f recs s' t' r' lock f'
          rw [e9] at f f'
          generalize ev : evalSem.evaluate s m [b] = pair at f
          generalize ev' : evalSem.evaluate s' m [b] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            cases y <;> simp only at f f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            split at f <;> rename_i cond <;> rw [cond] at f'
            all_goals try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            exact g _ _ _ ⟨ev,cond⟩ _ _ le f ru _ _ _ lu f'
          · refine .inr (step settled ?_ ?_)
            · cases y <;> simp only at f
              all_goals repeat' first
                | (cases f; exact record_forward_refl _)
                | exact (fe _ _ _ _ _ ⟨f,ru⟩).2.1
                | (split at f <;> rename_i run <;> cases f <;> exact (fe _ _ _ _ _ ⟨run,ru⟩).2.1)
                | split at f
            · cases y' <;> simp only at f'
              all_goals repeat' first
                | (cases f'; exact record_forward_refl _)
                | exact (fe _ _ _ _ _ ⟨f',ru'⟩).2.1
                | (split at f' <;> rename_i run <;> cases f' <;> exact (fe _ _ _ _ _ ⟨run,ru'⟩).2.1)
                | split at f'
        · rintro s m a b c ⟨g,h⟩ t r l f recs s' t' r' lock f'
          rw [e10] at f f'
          generalize ev : evalSem.evaluate s m [a] = pair at f
          generalize ev' : evalSem.evaluate s' m [a] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            cases y <;> simp only at f f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            split at f <;> rename_i cond <;> rw [cond] at f'
            all_goals try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            exact g _ _ _ ⟨ev,cond⟩ _ _ le f ru _ _ _ lu f'
          · refine .inr (step settled ?_ ?_)
            · cases y <;> simp only at f
              all_goals repeat' first
                | (cases f; exact record_forward_refl _)
                | exact (fe _ _ _ _ _ ⟨f,ru⟩).2.1
                | (split at f <;> rename_i run <;> cases f <;> exact (fe _ _ _ _ _ ⟨run,ru⟩).2.1)
                | split at f
            · cases y' <;> simp only at f'
              all_goals repeat' first
                | (cases f'; exact record_forward_refl _)
                | exact (fe _ _ _ _ _ ⟨f',ru'⟩).2.1
                | (split at f' <;> rename_i run <;> cases f' <;> exact (fe _ _ _ _ _ ⟨run,ru'⟩).2.1)
                | split at f'
        · rintro s m a b ⟨g,h⟩ t r l f recs s' t' r' lock f'
          rw [e11] at f f'
          generalize ev : evalSem.evaluate s m [a] = pair at f
          generalize ev' : evalSem.evaluate s' m [a] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            cases y <;> simp only at f f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            rw [(ptr_eq_lockstep_simps _ _ _ lu).2.1] at f'
            split at f <;> rename_i cond
            all_goals simp only [cond,↓reduceIte] at f'
            all_goals try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            exact g _ _ ⟨ev,cond⟩ _ _ le f ru _ _ _ lu f'
          · refine .inr (step settled ?_ ?_)
            · cases y <;> simp only at f
              all_goals repeat' first
                | (cases f; exact record_forward_refl _)
                | exact (fm _ _ _ _ _ _ _ ⟨f,ru⟩).2.1
                | (split at f <;> rename_i run <;> cases f <;> exact (fe _ _ _ _ _ ⟨run,ru⟩).2.1)
                | split at f
            · cases y' <;> simp only at f'
              all_goals repeat' first
                | (cases f'; exact record_forward_refl _)
                | exact (fm _ _ _ _ _ _ _ ⟨f',ru'⟩).2.1
                | (split at f' <;> rename_i run <;> cases f' <;> exact (fe _ _ _ _ _ ⟨run,ru'⟩).2.1)
                | split at f'
        · rintro s m a b c ⟨g,h⟩ t r l f recs s' t' r' lock f'
          rw [e12] at f f'
          generalize ev : evalSem.evaluate s m [b] = pair at f
          generalize ev' : evalSem.evaluate s' m [b] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            cases y <;> simp only at f f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
            exact g _ _ ev _ _ le f ru _ _ _ lu f'
          · refine .inr (step settled ?_ ?_)
            · cases y <;> simp only at f
              all_goals repeat' first
                | (cases f; exact record_forward_refl _)
                | exact (fe _ _ _ _ _ ⟨f,ru⟩).2.1
                | (split at f <;> rename_i run <;> cases f <;> exact (fe _ _ _ _ _ ⟨run,ru⟩).2.1)
                | split at f
            · cases y' <;> simp only at f'
              all_goals repeat' first
                | (cases f'; exact record_forward_refl _)
                | exact (fe _ _ _ _ _ ⟨f',ru'⟩).2.1
                | (split at f' <;> rename_i run <;> cases f' <;> exact (fe _ _ _ _ _ ⟨run,ru'⟩).2.1)
                | split at f'
        · intro s m a b h t r l f recs s' t' r' lock f'
          rw [e13] at f f'
          split at f
          · rename_i yes
            rw [if_pos yes] at f'
            exact h yes _ _ l f recs _ _ _ lock f'
          · rename_i no
            rw [if_neg no] at f'
            cases f; cases f'; exact .inl ⟨lock,rfl⟩
        · intro s m a b h t r l f recs s' t' r' lock f'
          rw [e14] at f f'
          exact h _ _ l f recs _ _ _ lock f'
        · intro s m a b h t r l f recs s' t' r' lock f'
          rw [e15] at f f'
          exact h _ _ l f recs _ _ _ lock f'
        · intro s m a b h t r l f recs s' t' r' lock f'
          rw [e16] at f f'
          split at f <;> rename_i se <;> rw [se] at f'
          · cases f; cases f'; exact .inl ⟨lock,rfl⟩
          · rename_i u
            exact h _ se _ _ l f recs _ _ _ lock f'
        · intro s m a b h t r l f recs s' t' r' lock f'
          rw [e17] at f f'
          generalize ev : evalSem.evaluate s m [a] = pair at f
          generalize ev' : evalSem.evaluate s' m [a] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            cases y <;> simp only at f f'
            · split at f <;> rename_i c <;> simp only [c,↓reduceIte] at f' <;> cases f <;> cases f' <;> exact .inl ⟨lu,rfl⟩
            · cases f; cases f'; exact .inl ⟨lu,rfl⟩
          · cases y <;> cases y' <;> simp only at f f'
            all_goals try split at f
            all_goals try split at f'
            all_goals cases f; cases f'; exact .inr settled
        · intro s m a b t r l f recs s' t' r' lock f'
          rw [e18] at f f'
          cases f; cases f'; exact .inl ⟨lock,rfl⟩
        · rintro s m x p a ps v ⟨g,h⟩ t r l f recs s' t' r' lock f'
          rw [e19] at f f'
          split at f
          · rename_i yes
            rw [if_pos yes,(ptr_eq_lockstep_simps _ _ _ lock).2.1] at f'
            split at f <;> rename_i se <;> rw [se] at f'
            · exact h ⟨yes,se⟩ _ _ l f recs _ _ _ lock f'
            · cases f; cases f'; exact .inl ⟨lock,rfl⟩
            · rename_i z
              exact g _ ⟨yes,se⟩ _ _ l f recs _ _ _ lock f'
          · rename_i no
            rw [if_neg no] at f'
            cases f; cases f'; exact .inl ⟨lock,rfl⟩
      refine ⟨E.1,E.2,?_⟩
      apply evalSem.evaluate_decs_ind
      obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10⟩ := evalSem.evaluate_decs_def (φ := φ)
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro s m t r l f recs s' t' r' lock f'
        rw [d0] at f f'
        cases f; cases f'; exact .inl ⟨lock,rfl⟩
      · rintro s m a b xs ⟨g,h⟩ t r l f recs s' t' r' lock f'
        rw [d1] at f f'
        generalize ev : evaluate_decs s m [a] = pair at f
        generalize ev' : evaluate_decs s' m [a] = pair' at f'
        obtain ⟨u,y⟩ := pair
        obtain ⟨u',y'⟩ := pair'
        have ru := (fd _ _ _ _ _ ⟨ev,recs⟩).1
        have ru' := (fd _ _ _ _ _ ⟨ev',recL recs lock⟩).1
        have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
        rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
        · subst y'
          cases y with
          | Rerr => cases f; cases f'; exact .inl ⟨lu,rfl⟩
          | Rval v =>
            simp only at f f'
            generalize run : evaluate_decs u (extend_dec_env v m) (b::xs) = z at f
            generalize run' : evaluate_decs u' (extend_dec_env v m) (b::xs) = z' at f'
            obtain ⟨q,w⟩ := z
            obtain ⟨q',w'⟩ := z'
            cases f; cases f'
            rcases g _ _ ev _ _ le run ru _ _ _ lu run' with ⟨ls,eq⟩|st
            · cases eq; exact .inl ⟨ls,rfl⟩
            · exact .inr st
        · refine .inr (step settled ?_ ?_)
          · cases y with
            | Rerr => cases f; exact record_forward_refl _
            | Rval v =>
              simp only at f
              generalize run : evaluate_decs u (extend_dec_env v m) (b::xs) = z at f
              obtain ⟨q,w⟩ := z
              cases f
              exact (fd _ _ _ _ _ ⟨run,ru⟩).2.1
          · cases y' with
            | Rerr => cases f'; exact record_forward_refl _
            | Rval v =>
              simp only at f'
              generalize run : evaluate_decs u' (extend_dec_env v m) (b::xs) = z at f'
              obtain ⟨q,w⟩ := z
              cases f'
              exact (fd _ _ _ _ _ ⟨run,ru'⟩).2.1
      · intro s m a b c t r l f recs s' t' r' lock f'
        rw [d2] at f f'
        split at f
        · rename_i yes
          rw [if_pos yes] at f'
          generalize ev : evalSem.evaluate s m [c] = pair at f
          generalize ev' : evalSem.evaluate s' m [c] = pair' at f'
          obtain ⟨u,y⟩ := pair
          obtain ⟨u',y'⟩ := pair'
          have ru := (fe _ _ _ _ _ ⟨ev,recs⟩).1
          have ru' := (fe _ _ _ _ _ ⟨ev',recL recs lock⟩).1
          have le := Nat.le_trans (evalSem.evaluate_clock.1 _ _ _ _ _ ev) l
          rcases E.1 _ _ _ _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
          · subst y'
            cases y <;> cases f <;> cases f' <;> exact .inl ⟨lu,by first | rfl | rw [(ptr_eq_lockstep_simps _ _ _ lu).2.1]⟩
          · cases y <;> cases y' <;> simp only at f f'
            all_goals cases f; cases f'; exact .inr settled
        · rename_i no
          rw [if_neg no] at f'
          cases f; cases f'; exact .inl ⟨lock,rfl⟩
      · intro s m a b t r l f recs s' t' r' lock f'
        rw [d3] at f f'
        cases f; cases f'; exact .inl ⟨lock,rfl⟩
      · intro s m a b t r l f recs s' t' r' lock f'
        rw [d4] at f f'
        split at f <;> rename_i cond <;> simp only [cond,↓reduceIte] at f' <;> cases f <;> cases f'
        · obtain ⟨⟨_,rfl⟩,eq⟩ := lock
          exact .inl ⟨⟨⟨_,rfl⟩,eq⟩,rfl⟩
        · exact .inl ⟨lock,rfl⟩
      · intro s m a b c d t r l f recs s' t' r' lock f'
        rw [d5] at f f'
        cases f; cases f'; exact .inl ⟨lock,rfl⟩
      · intro s m a t r l f recs s' t' r' lock f'
        rw [d6] at f f'
        rw [(ptr_eq_lockstep_simps _ _ _ lock).1] at f'
        split at f <;> rename_i se <;> rw [se] at f'
        · cases f; cases f'; exact .inl ⟨lock,rfl⟩
        · rename_i x es
          cases f; cases f'
          exact .inl ⟨ptr_eq_lockstep_eval_state _ _ _ _ ⟨lock,by rw [declare_env_orac _ _ _ _ se]⟩,rfl⟩
      · intro s m a b c t r l f recs s' t' r' lock f'
        rw [d7] at f f'
        cases f; cases f'
        obtain ⟨⟨_,rfl⟩,eq⟩ := lock
        exact .inl ⟨⟨⟨_,rfl⟩,eq⟩,rfl⟩
      · intro s m a b t r l f recs s' t' r' lock f'
        rw [d8] at f f'
        split at f <;> rename_i se <;> rw [se] at f' <;> cases f <;> cases f' <;> exact .inl ⟨lock,rfl⟩
      · intro s m a b h t r l f recs s' t' r' lock f'
        rw [d9] at f f'
        generalize ev : evaluate_decs s m b = pair at f
        generalize ev' : evaluate_decs s' m b = pair' at f'
        obtain ⟨u,y⟩ := pair
        obtain ⟨u',y'⟩ := pair'
        have ru := (fd _ _ _ _ _ ⟨ev,recs⟩).1
        have ru' := (fd _ _ _ _ _ ⟨ev',recL recs lock⟩).1
        have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
        rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
        · subst y'
          cases f; cases f'; exact .inl ⟨lu,rfl⟩
        · cases f; cases f'; exact .inr settled
      · rintro s m a b ⟨g,h⟩ t r l f recs s' t' r' lock f'
        rw [d10] at f f'
        generalize ev : evaluate_decs s m a = pair at f
        generalize ev' : evaluate_decs s' m a = pair' at f'
        obtain ⟨u,y⟩ := pair
        obtain ⟨u',y'⟩ := pair'
        have ru := (fd _ _ _ _ _ ⟨ev,recs⟩).1
        have ru' := (fd _ _ _ _ _ ⟨ev',recL recs lock⟩).1
        have le := Nat.le_trans (evalSem.evaluate_clock.2.2 _ _ _ _ _ ev) l
        rcases h _ _ l ev recs _ _ _ lock ev' with ⟨lu,ey⟩|settled
        · subst y'
          cases y <;> simp only at f f' <;> try (cases f; cases f'; exact .inl ⟨lu,rfl⟩)
          exact g _ _ ev _ _ le f ru _ _ _ lu f'
        · refine .inr (step settled ?_ ?_)
          · cases y <;> simp only at f
            all_goals repeat' first
              | (cases f; exact record_forward_refl _)
              | exact (fd _ _ _ _ _ ⟨f,ru⟩).2.1
              | (split at f <;> rename_i run <;> cases f <;> exact (fd _ _ _ _ _ ⟨run,ru⟩).2.1)
              | split at f
          · cases y' <;> simp only at f'
            all_goals repeat' first
              | (cases f'; exact record_forward_refl _)
              | exact (fd _ _ _ _ _ ⟨f',ru'⟩).2.1
              | (split at f' <;> rename_i run <;> cases f' <;> exact (fd _ _ _ _ _ ⟨run,ru'⟩).2.1)
              | split at f'
  exact ⟨fun s m xs t r s' t' r' ⟨l,e,g,h⟩ => (all s.clock).1 s m xs t r (Nat.le_refl _) e h _ _ _ l g,
    fun s m x ps v t r s' t' r' ⟨l,e,g,h⟩ => (all s.clock).2.1 s m x ps v t r (Nat.le_refl _) e h _ _ _ l g,
    fun s m ds t r s' t' r' ⟨l,e,g,h⟩ => (all s.clock).2.2 s m ds t r (Nat.le_refl _) e h _ _ _ l g⟩

/- HOL4: evaluate_decs s env decs = (s', res) /\
  evaluate_decs (s with clock := k) env decs = (s'', res') /\
  is_record ^ci s.eval_state /\
  j < FST (FST ((orac_s s'.eval_state).oracle 0)) /\
  j < FST (FST ((orac_s s''.eval_state).oracle 0)) ==>
  (orac_s s'.eval_state).oracle (j + 1) =
    (orac_s s''.eval_state).oracle (j + 1) -/
theorem evaluate_decs_clock_record_common_prefix {φ config : Type} (ci : compiler_instance config)
    (s s' s'' : evalSem.state φ) (env : sem_env v) (decs : List dec) (k j : Nat)
    (res res' : result (sem_env v) v) :
    evaluate_decs s env decs = (s', res) ∧
    evaluate_decs { s with clock := k } env decs = (s'', res') ∧
    is_record ci s.eval_state ∧
    j < ((orac_s s'.eval_state).oracle 0).1.1 ∧
    j < ((orac_s s''.eval_state).oracle 0).1.1 →
    (orac_s s'.eval_state).oracle (j + 1) = (orac_s s''.eval_state).oracle (j + 1) := by
  rintro ⟨a,b,recS,hl,hr⟩
  have forward (u w : evalSem.state φ) (r : result (sem_env v) v) (n : Nat)
      (ev : evaluate_decs u env decs = (w,r)) (h : is_record ci u.eval_state) (le : n ≤ u.clock) :
      record_forward (evaluate_decs {u with clock := n} env decs).1.eval_state w.eval_state := by
    have g := (evaluate_record_suffix ci (u.clock - n)).2.2 u env decs w r ⟨ev,h,by omega⟩
    dsimp only at g
    rw [show u.clock - (u.clock - n) = n by omega] at g
    rcases g with ⟨_,e⟩|⟨z,e,f⟩
    · rw [e]; exact record_forward_refl _
    · rw [e]; exact f
  have eq (u w : Option eval_state) (f : record_forward u w)
      (h : is_record ci u) (hj : j < ((orac_s u).oracle 0).1.1) :
      (orac_s u).oracle (j+1) = (orac_s w).oracle (j+1) := by
    obtain ⟨o,rfl⟩ := is_record_IMP _ _ h
    obtain ⟨o',rfl,_,g⟩ := f
    exact (g _ ⟨Nat.zero_lt_succ _,Nat.succ_lt_succ hj⟩).symm
  rcases Nat.le_total k s.clock with le|le
  · have f := forward _ _ _ k a recS le
    rw [b] at f
    exact (eq _ _ f ((evaluate_is_record_forward ci).2.2 _ _ _ _ _ ⟨b,recS⟩).1 hr).symm
  · have f := forward _ _ _ s.clock b recS le
    change record_forward (evaluate_decs s env decs).1.eval_state s''.eval_state at f
    rw [a] at f
    exact eq _ _ f ((evaluate_is_record_forward ci).2.2 _ _ _ _ _ ⟨a,recS⟩).1 hl

/- HOL4: extract_oracle s env decs n =
    case (OLEAST k. ?s' res.
      evaluate_decs (s with clock := k) env decs = (s', res) /\
        n < FST (FST ((orac_s (s'.eval_state)).oracle 0))
    ) of
    | NONE => NONE
    | SOME k =>
      let (s', _) = evaluate_decs (s with clock := k) env decs in
        SOME ((orac_s s'.eval_state).oracle (n + 1)) -/
def extract_oracle {φ : Type} (s : evalSem.state φ) (env : sem_env v) (decs : List dec) (n : Nat) :
    Option compiler_args :=
  match OLEAST (fun k => ∃ s' res, evaluate_decs { s with clock := k } env decs = (s', res) ∧
      n < ((orac_s s'.eval_state).oracle 0).1.1) with
  | none => none
  | some k => some ((orac_s (evaluate_decs { s with clock := k } env decs).1.eval_state).oracle (n + 1))

/- HOL4: recorded_orac_wf compiler orac /\
  i <= FST (FST (orac 0)) /\
  0 < i ==>
  compiler (orac i) <> NONE -/
theorem recorded_orac_wf_defined {α : Type} (compiler : compiler_args → Option (v × α))
    (orac : eval_oracle_fun) (i : Nat) :
    recorded_orac_wf compiler orac ∧ i ≤ (orac 0).1.1 ∧ 0 < i → compiler (orac i) ≠ none := by
  rintro ⟨h,e,p⟩
  rcases Nat.eq_or_lt_of_le e with rfl|l
  · obtain ⟨x,hx,_⟩ := h.1 p
    simp [hx]
  · obtain ⟨x,hx,_⟩ := h.2 i ⟨l,p⟩
    simp [hx]

/- HOL4: evaluate_decs (t with clock := k) env decs = (t', res) /\
  s_rel ^ci s t /\
  (!i r. extract_oracle t env decs i = SOME r /\ ci_comp ci r <> NONE ==>
    orac i = r) ==>
  orac_agrees orac (t'.eval_state) -/
theorem extract_oracle_agrees {φ config : Type} (ci : compiler_instance config)
    (s t t' : evalSem.state φ) (k : Nat) (env : sem_env v) (decs : List dec)
    (res : result (sem_env v) v) (orac : eval_oracle_fun) :
    evaluate_decs { t with clock := k } env decs = (t', res) ∧
    s_rel ci s t ∧
    (∀ i r, extract_oracle t env decs i = some r ∧ mk_compiler_fun_from_ci ci r ≠ none → orac i = r) →
    orac_agrees orac t'.eval_state := by
  rintro ⟨ev,h,agree⟩
  have recT : is_record ci t.eval_state ∧ recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s t.eval_state).oracle := by
    obtain ⟨d,o,rs,rfl,_,_,a,_,_,_,_,_,_,_,b⟩ := h
    exact ⟨a,b⟩
  obtain ⟨r,_,wf⟩ := (evaluate_is_record_forward ci).2.2 _ _ _ _ _ ⟨ev,recT.1⟩
  have valid := wf recT.2
  obtain ⟨o,ho⟩ := is_record_IMP _ _ r
  rw [ho]
  intro j hj
  change j < (o.oracle 0).1.1 at hj
  apply agree
  constructor
  · have l : j < ((orac_s t'.eval_state).oracle 0).1.1 := by rw [ho]; exact hj
    unfold extract_oracle
    split
    · rename_i f
      unfold OLEAST at f
      rw [if_pos ⟨k,t',res,ev,l⟩] at f
      contradiction
    · rename_i m f
      obtain ⟨⟨u,res',g,p⟩,_⟩ := OLEAST_SOME_IMP _ _ f
      have eq := evaluate_decs_clock_record_common_prefix ci _ _ _ env decs m j _ _
        ⟨ev,g,recT.1,l,p⟩
      rw [ho] at eq
      rw [g]
      exact congrArg some eq.symm
  · rw [ho] at valid
    exact recorded_orac_wf_defined _ o.oracle (j+1) ⟨valid,hj,by omega⟩

/- HOL4: ptr_eq_lockstep i s t /\ is_record ^ci s.eval_state /\
  evaluate_decs s env decs = (s', res) /\
  evaluate_decs t env decs = (t', res') ==>
  (i < FST (FST ((orac_s s'.eval_state).oracle 0)) <=>
   i < FST (FST ((orac_s t'.eval_state).oracle 0))) /\
  (i < FST (FST ((orac_s s'.eval_state).oracle 0)) ==>
   (orac_s s'.eval_state).oracle (i + 1) =
   (orac_s t'.eval_state).oracle (i + 1)) -/
theorem evaluate_decs_ptr_eq_count {φ config : Type} (ci : compiler_instance config) (i : Nat)
    (s t s' t' : evalSem.state φ) (env : sem_env v) (decs : List dec) (res res' : result (sem_env v) v) :
    ptr_eq_lockstep i s t ∧ is_record ci s.eval_state ∧
    evaluate_decs s env decs = (s', res) ∧
    evaluate_decs t env decs = (t', res') →
    (i < ((orac_s s'.eval_state).oracle 0).1.1 ↔ i < ((orac_s t'.eval_state).oracle 0).1.1) ∧
    (i < ((orac_s s'.eval_state).oracle 0).1.1 →
      (orac_s s'.eval_state).oracle (i + 1) = (orac_s t'.eval_state).oracle (i + 1)) := by
  rintro ⟨h,k,a,b⟩
  rcases (evaluate_ptr_eq_prefix ci i).2.2 s env decs s' res t t' res' ⟨h,a,b,k⟩ with ⟨g,_⟩|g
  · rw [(ptr_eq_lockstep_simps _ _ _ g).1]; simp
  · exact ⟨iff_of_true g.1 g.2.1,fun _ => g.2.2 _ ⟨by omega,by omega⟩⟩

/- HOL4: get_oracle ci s env decs =
    let es_record = EvalOracle <|
      oracle := K ((0,0), ci.config_v ci.init_state, []);
      custom_do_eval := do_eval_record ci;
      envs := [[]]; generation := 0|> in
    extract_oracle (s with eval_state := SOME es_record) env decs -/
def get_oracle {config φ : Type} (ci : compiler_instance config) (s : evalSem.state φ) (env : sem_env v)
    (decs : List dec) : Nat → Option compiler_args :=
  let es_record := EvalOracle {
    oracle := K ((0, 0), ci.config_v ci.init_state, [])
    custom_do_eval := do_eval_record ci
    envs := [[]]
    generation := 0 }
  extract_oracle { s with eval_state := some es_record } env decs

/- HOL4: (!j. j <= i ==> po j = po' j) ==>
  get_oracle ^ci (s with ptr_eq_oracle := po) env prog i =
  get_oracle ci (s with ptr_eq_oracle := po') env prog i -/
theorem get_oracle_ptr_eq_prefix {φ config : Type} (ci : compiler_instance config) (i : Nat)
    (po po' : Nat → Nat → Prop) (s : evalSem.state φ) (env : sem_env v) (prog : List dec) :
    (∀ j, j ≤ i → po j = po' j) →
    get_oracle ci { s with ptr_eq_oracle := po } env prog i =
    get_oracle ci { s with ptr_eq_oracle := po' } env prog i := by
  intro h
  let o : eval_oracle_state := ⟨K ((0,0),ci.config_v ci.init_state,[]),do_eval_record ci,[[]],0⟩
  let u := {s with ptr_eq_oracle := po, eval_state := some (EvalOracle o)}
  let w := {s with ptr_eq_oracle := po', eval_state := some (EvalOracle o)}
  have step (k : Nat) := evaluate_decs_ptr_eq_count ci i {u with clock := k} {w with clock := k}
    _ _ env prog _ _ ⟨⟨⟨po',rfl⟩,fun j hj => h j hj⟩,rfl,rfl,rfl⟩
  let pred := fun (a : evalSem.state φ) k => ∃ t r, evaluate_decs {a with clock := k} env prog = (t,r) ∧
    i < ((orac_s t.eval_state).oracle 0).1.1
  have pe (a : evalSem.state φ) (k : Nat) : pred a k ↔
      i < ((orac_s (evaluate_decs {a with clock := k} env prog).1.eval_state).oracle 0).1.1 := by
    constructor
    · rintro ⟨t,r,e,l⟩; rw [e]; exact l
    · exact fun l => ⟨_,_,rfl,l⟩
  have eq : pred u = pred w := by
    funext k
    exact propext ((pe u k).trans ((step k).1.trans (pe w k).symm))
  change extract_oracle u env prog i = extract_oracle w env prog i
  unfold extract_oracle
  change (match OLEAST (pred u) with
    | none => none
    | some k => some ((orac_s (evaluate_decs {u with clock := k} env prog).1.eval_state).oracle (i+1))) = _
  rw [eq]
  cases e : OLEAST (pred w) with
  | none => rfl
  | some k =>
    have g := (pe w k).mp (OLEAST_SOME_IMP _ _ e).1
    exact congrArg some ((step k).2 ((step k).1.mpr g))

/- HOL4: syn_of ci s env prog i =
    case get_oracle ci s env prog i of
      SOME (id, v, ds) => (id, ds)
    | NONE => ((0, 0), []) -/
def syn_of {config φ : Type} (ci : compiler_instance config) (s : evalSem.state φ) (env : sem_env v)
    (prog : List dec) (i : Nat) : (Nat × Nat) × List dec :=
  match get_oracle ci s env prog i with
  | some (env_id, _, ds) => (env_id, ds)
  | none => ((0, 0), [])

/- HOL4: put_oracle ci orac = (insert_oracle ci orac
    (SOME (EvalOracle <| oracle := K ((0,0), ci.config_v ci.init_state, []);
      custom_do_eval := do_eval_record ci;
      envs := [[]]; generation := 0|>))
  ) -/
def put_oracle {config : Type} (ci : compiler_instance config) (orac : eval_oracle_fun) : Option eval_state :=
  insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac
    (some (EvalOracle {
      oracle := K ((0, 0), ci.config_v ci.init_state, [])
      custom_do_eval := do_eval_record ci
      envs := [[]]
      generation := 0 }))

/- HOL4: precond_eval_state orac ci s env decs = (case s.eval_state of
    | NONE => T
    | SOME (EvalDecs eds) => init_eval_decs_ok ci eds /\
        (orac_extended_wf (ci_comp ci) orac) /\
        (!i r x. get_oracle ci s env decs i = SOME r /\ ci_comp ci r = SOME x ==>
            orac i = r)
    | SOME (EvalOracle _) => F
    | SOME (EvalRun _) => F
    | SOME (EvalPending _) => F
  ) -/
def precond_eval_state {config φ : Type} (orac : eval_oracle_fun) (ci : compiler_instance config)
    (s : evalSem.state φ) (env : sem_env v) (decs : List dec) : Prop :=
  match s.eval_state with
  | none => True
  | some (EvalDecs eds) => init_eval_decs_ok ci eds ∧
      orac_extended_wf (mk_compiler_fun_from_ci ci) orac ∧
      ∀ i r x, get_oracle ci s env decs i = some r ∧ mk_compiler_fun_from_ci ci r = some x → orac i = r
  | some (EvalOracle _) => False
  | some (EvalRun _) => False
  | some (EvalPending _) => False

/- HOL4: result_rel r_rel e_rel r r' ==>
  ((?x. r = Rval x) \/ (?y. r = Rerr (Rraise y)) \/ (?a. r = Rerr (Rabort a))) -/
theorem result_rel_IMP_cases {α β γ δ : Type} (r_rel : α → β → Prop) (e_rel : γ → δ → Prop)
    (r : result α γ) (r' : result β δ) :
    semanticPrimitivesProps.result_rel r_rel e_rel r r' →
    (∃ x, r = Rval x) ∨ (∃ y, r = Rerr (Rraise y)) ∨ (∃ a, r = Rerr (Rabort a)) := by
  rcases r with _|(_|_) <;> simp

/- HOL4: !k. s_rel ci s t ==> s_rel ci (s with clock := k) (t with clock := k) -/
theorem s_rel_clock2 {config φ : Type} (ci : compiler_instance config) (s t : evalSem.state φ) :
    ∀ k, s_rel ci s t → s_rel ci { s with clock := k } { t with clock := k } := by
  rintro k ⟨d,o,rs,rfl,h⟩
  exact ⟨d,o,rs,rfl,h⟩

/- HOL4: IS_SOME (extract_oracle s env decs (SUC i)) ==>
  IS_SOME (extract_oracle s env decs i) -/
theorem extract_oracle_SOME_SUC {φ : Type} (s : evalSem.state φ) (env : sem_env v) (decs : List dec)
    (i : Nat) :
    IS_SOME (extract_oracle s env decs (i + 1)) → IS_SOME (extract_oracle s env decs i) := by
  have spec (n : Nat) : IS_SOME (extract_oracle s env decs n) ↔
      ∃ k s' res, evaluate_decs {s with clock := k} env decs = (s',res) ∧
        n < ((orac_s s'.eval_state).oracle 0).1.1 := by
    unfold extract_oracle OLEAST
    by_cases h : ∃ k s' res, evaluate_decs {s with clock := k} env decs = (s',res) ∧
        n < ((orac_s s'.eval_state).oracle 0).1.1
    · rw [if_pos h]; exact iff_of_true True.intro h
    · rw [if_neg h]; exact iff_of_false id h
  rw [spec,spec]
  rintro ⟨k,u,r,e,l⟩
  exact ⟨k,u,r,e,by omega⟩

/- HOL4: extract_oracle t env decs 0 = SOME r /\
  ~ semantics_determ s env decs Fail /\
  s_rel ci s t /\
  nsAll (K concrete_v) env.v ==>
  FST (SND r) = ci.config_v ci.init_state -/
theorem extract_oracle_0_st {config φ : Type} (ci : compiler_instance config) (s t : evalSem.state φ)
    (env : sem_env v) (decs : List dec) (r : compiler_args) :
    extract_oracle t env decs 0 = some r ∧
    ¬ evalSem.semantics_determ s env decs ffi.behaviour.Fail ∧
    s_rel ci s t ∧
    nsAll (K evalSem.concrete_v) env.v →
    r.2.1 = ci.config_v ci.init_state := by
  rintro ⟨e,ok,h,c⟩
  have runs (k : Nat) (u : evalSem.state φ) (res : result (sem_env v) v)
      (ev : evaluate_decs {t with clock := k} env decs = (u,res)) :
      ∃ w, s_rel ci w u := by
    generalize a : evaluate_decs {s with clock := k} env decs = q
    obtain ⟨w,b⟩ := q
    have good : b ≠ Rerr (Rabort Rtype_error) := by
      intro bad
      exact ok ⟨k,by simp [evalSem.evaluate_prog_with_clock,a,bad]⟩
    obtain ⟨_,z,b',g,sr,_⟩ := (eval_simulation (α := Unit) ci).2.2 _ _ _ _ _ _ _
      ⟨a,s_rel_clock2 ci s t k h,env_rel_concrete_v _ _ c,good⟩
    rw [ev] at g
    cases g
    exact ⟨_,sr⟩
  have pick (n : Nat) (q : compiler_args) (e : extract_oracle t env decs n = some q) :
      ∃ k u res, evaluate_decs {t with clock := k} env decs = (u,res) ∧
        n < ((orac_s u.eval_state).oracle 0).1.1 ∧ q = (orac_s u.eval_state).oracle (n+1) := by
    unfold extract_oracle at e
    split at e <;> try contradiction
    rename_i k hk
    obtain ⟨⟨u,res,ev,l⟩,_⟩ := OLEAST_SOME_IMP _ _ hk
    cases e
    exact ⟨_,_,_,ev,l,by rw [ev]⟩
  obtain ⟨k,u,res,g,l,rfl⟩ := pick 0 r e
  obtain ⟨_,d,o,rs,rfl,_,_,_,_,_,_,_,init,_⟩ := runs k u res g
  exact init l

/- HOL4: orac_agrees orac t.eval_state ==>
  s_rel ci s t ==>
  i < FST (FST ((orac_s t.eval_state).oracle 0)) ==>
  orac i = (orac_s t.eval_state).oracle (i + 1) -/
theorem orac_agrees_s_rel_IMP {config φ : Type} (ci : compiler_instance config)
    (s t : evalSem.state φ) (orac : eval_oracle_fun) (i : Nat) :
    orac_agrees orac t.eval_state →
    s_rel ci s t →
    i < ((orac_s t.eval_state).oracle 0).1.1 →
    orac i = (orac_s t.eval_state).oracle (i + 1) := by
  rintro h ⟨d,o,rs,rfl,_⟩ k
  exact h i k

/- HOL4: IS_SOME (extract_oracle t env decs (SUC i)) /\
  s_rel ci s t /\
  nsAll (K concrete_v) env.v /\
  ~ semantics_determ s env decs Fail ==>
  ?r r' x. extract_oracle t env decs (SUC i) = SOME r' /\
  extract_oracle t env decs i = SOME r /\
  ci_comp ci r = SOME x /\
  FST (SND r') = FST x -/
theorem extract_oracle_SUC_st {config φ : Type} (ci : compiler_instance config)
    (s t : evalSem.state φ) (env : sem_env v) (decs : List dec) (i : Nat) :
    IS_SOME (extract_oracle t env decs (i + 1)) ∧
    s_rel ci s t ∧
    nsAll (K evalSem.concrete_v) env.v ∧
    ¬ evalSem.semantics_determ s env decs ffi.behaviour.Fail →
    ∃ r r' x, extract_oracle t env decs (i + 1) = some r' ∧
      extract_oracle t env decs i = some r ∧
      mk_compiler_fun_from_ci ci r = some x ∧
      r'.2.1 = x.1 := by
  rintro ⟨e,h,c,ok⟩
  have runs (k : Nat) (u : evalSem.state φ) (res : result (sem_env v) v)
      (ev : evaluate_decs {t with clock := k} env decs = (u,res)) :
      ∃ w, s_rel ci w u := by
    generalize a : evaluate_decs {s with clock := k} env decs = q
    obtain ⟨w,b⟩ := q
    have good : b ≠ Rerr (Rabort Rtype_error) := by
      intro bad
      exact ok ⟨k,by simp [evalSem.evaluate_prog_with_clock,a,bad]⟩
    obtain ⟨_,z,b',g,sr,_⟩ := (eval_simulation (α := Unit) ci).2.2 _ _ _ _ _ _ _
      ⟨a,s_rel_clock2 ci s t k h,env_rel_concrete_v _ _ c,good⟩
    rw [ev] at g
    cases g
    exact ⟨_,sr⟩
  have pick (n : Nat) (q : compiler_args) (e : extract_oracle t env decs n = some q) :
      ∃ k u res, evaluate_decs {t with clock := k} env decs = (u,res) ∧
        n < ((orac_s u.eval_state).oracle 0).1.1 ∧ q = (orac_s u.eval_state).oracle (n+1) := by
    unfold extract_oracle at e
    split at e <;> try contradiction
    rename_i k hk
    obtain ⟨⟨u,res,ev,l⟩,_⟩ := OLEAST_SOME_IMP _ _ hk
    cases e
    exact ⟨_,_,_,ev,l,by rw [ev]⟩
  have e' := extract_oracle_SOME_SUC _ _ _ _ e
  cases a : extract_oracle t env decs (i+1) with
  | none => simp [a,IS_SOME] at e
  | some q =>
    cases b : extract_oracle t env decs i with
    | none => simp [b,IS_SOME] at e'
    | some r =>
      obtain ⟨k,u,res,ev,l,eq⟩ := pick (i+1) q a
      obtain ⟨m,w,res',g,p,eq'⟩ := pick i r b
      have rt : is_record ci t.eval_state := by
        obtain ⟨_,_,_,rfl,_,_,z,_⟩ := h
        exact z
      have same := evaluate_decs_clock_record_common_prefix ci _ _ _ env decs m i _ _
        ⟨ev,g,rt,by omega,p⟩
      have wf : recorded_orac_wf (mk_compiler_fun_from_ci ci) (orac_s u.eval_state).oracle := by
        obtain ⟨_,d,o,rs,rfl,_,_,_,_,_,_,_,_,_,_,valid⟩ := runs k u res ev
        exact valid
      obtain ⟨x,hx,z⟩ := wf.2 (i+1) ⟨l,by omega⟩
      exact ⟨r,q,x,rfl,rfl,by rw [eq',← same]; exact hx,by rw [eq]; exact z⟩

/- HOL4: nsAll (K concrete_v) env.v /\
  s.refs = [] /\
  s.eval_state = SOME (EvalDecs eds) /\ init_eval_decs_ok ci eds /\
  ~ semantics_determ s env decs Fail ==>
  (!r. get_oracle ci s env decs 0 = SOME r ==>
    FST (SND r) = ci.config_v ci.init_state) /\
  (!i r'. get_oracle ci s env decs (SUC i) = SOME r' ==>
    (?r x. get_oracle ci s env decs i = SOME r /\ ci_comp ci r = SOME x /\
        FST (SND r') = FST x)) -/
theorem get_oracle_props {config φ : Type} (ci : compiler_instance config) (s : evalSem.state φ)
    (env : sem_env v) (decs : List dec) (eds : eval_decs_state) :
    nsAll (K evalSem.concrete_v) env.v ∧
    s.refs = [] ∧
    s.eval_state = some (EvalDecs eds) ∧ init_eval_decs_ok ci eds ∧
    ¬ evalSem.semantics_determ s env decs ffi.behaviour.Fail →
    (∀ r, get_oracle ci s env decs 0 = some r → r.2.1 = ci.config_v ci.init_state) ∧
    (∀ i r', get_oracle ci s env decs (i + 1) = some r' →
      ∃ r x, get_oracle ci s env decs i = some r ∧ mk_compiler_fun_from_ci ci r = some x ∧
        r'.2.1 = x.1) := by
  rintro ⟨c,refs,es,⟨decode,compiler,st,ctr⟩,ok⟩
  let o : eval_oracle_state := ⟨K ((0,0),ci.config_v ci.init_state,[]),do_eval_record ci,[[]],0⟩
  let t := {s with eval_state := some (EvalOracle o)}
  have h : s_rel ci s t := by
    refine ⟨eds,o,s.refs,rfl,?_,es,rfl,st,decode,compiler,fun _ => st,?_,ctr,by exact Nat.zero_lt_succ _,?_⟩
    · rw [refs]; trivial
    · simp [o,K]
    · simp [o,recorded_orac_wf,K]
  constructor
  · intro r e
    exact extract_oracle_0_st ci s t env decs r ⟨e,ok,h,c⟩
  · intro i r' e
    change extract_oracle t env decs (i+1) = _ at e
    obtain ⟨r,q,x,f,g,a,b⟩ := extract_oracle_SUC_st ci s t env decs i ⟨by rw [e]; trivial,h,c,ok⟩
    rw [e] at f
    cases f
    exact ⟨r,x,g,a,b⟩

/- HOL4: precond_eval_state orac ci s1 env decs /\
  evaluate_prog_with_clock s1 env k decs = (ffi, res) /\
  res <> Rerr (Rabort Rtype_error) /\
  s1.refs = [] /\
  nsAll (K concrete_v) env.v /\
  ~ semantics_determ s1 env decs Fail
  ==>
  ?res'.
  evaluate_prog_with_clock
    (s1 with eval_state := put_oracle ci orac)
    env k decs = (ffi, res') /\
  result_rel (K (K T)) (K (K T)) res res' -/
theorem evaluate_prog_with_clock_put_oracle {config φ : Type} (ci : compiler_instance config)
    (orac : eval_oracle_fun) (s1 : evalSem.state φ) (env : sem_env v) (decs : List dec) (k : Nat)
    (ffi1 : ffi.ffi_state φ) (res : result (sem_env v) v) :
    precond_eval_state orac ci s1 env decs ∧
    evalSem.evaluate_prog_with_clock s1 env k decs = (ffi1, res) ∧
    res ≠ Rerr (Rabort Rtype_error) ∧
    s1.refs = [] ∧
    nsAll (K evalSem.concrete_v) env.v ∧
    ¬ evalSem.semantics_determ s1 env decs ffi.behaviour.Fail →
    ∃ res',
      evalSem.evaluate_prog_with_clock { s1 with eval_state := put_oracle ci orac } env k decs =
        (ffi1, res') ∧
      semanticPrimitivesProps.result_rel (K (K True)) (K (K True)) res res' := by
  rintro ⟨pre,h,ne,refs,c,_⟩
  unfold evalSem.evaluate_prog_with_clock at h ⊢
  generalize ev : evaluate_decs {s1 with clock := k} env decs = z at h
  obtain ⟨u,r⟩ := z
  cases h
  cases es : s1.eval_state with
  | none =>
    have e := ((evalSemProps.eval_no_eval_simulation (put_oracle ci orac)).2.2 _ _ _ _ _
      ⟨ev,es,ne⟩).2
    refine ⟨res,?_,?_⟩
    · rw [e]
    · rcases res with _|(_|_) <;> simp [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel,K]
  | some d =>
    cases d <;> simp only [precond_eval_state,es] at pre <;> try contradiction
    rename_i eds
    obtain ⟨⟨decode,compiler,st,ctr⟩,wf,agree⟩ := pre
    let o : eval_oracle_state := ⟨K ((0,0),ci.config_v ci.init_state,[]),do_eval_record ci,[[]],0⟩
    let t := {s1 with eval_state := some (EvalOracle o)}
    have h : s_rel ci s1 t := by
      refine ⟨eds,o,s1.refs,rfl,?_,es,rfl,st,decode,compiler,fun _ => st,?_,ctr,by exact Nat.zero_lt_succ _,?_⟩
      · rw [refs]; trivial
      · simp [o,K]
      · simp [o,recorded_orac_wf,K]
    obtain ⟨_,z,b,g,sr,_,rr,_⟩ := (eval_simulation (α := Unit) ci).2.2 _ _ _ _ _ _ _
      ⟨ev,s_rel_clock2 ci s1 t k h,env_rel_concrete_v _ _ c,ne⟩
    have good : b ≠ Rerr (Rabort Rtype_error) := by
      rintro rfl
      rcases res with _|(_|_) <;> simp_all only [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]
      contradiction
    have ag := extract_oracle_agrees ci s1 t z k env decs b orac ⟨g,h,by
      rintro i a ⟨e,n⟩
      cases v : mk_compiler_fun_from_ci ci a with
      | none => contradiction
      | some x => exact agree i a x ⟨e,v⟩⟩
    have ie := (insert_oracle_correct ci orac).2.2 _ _ _ _ _ ⟨g,rfl,ag,wf,good⟩
    refine ⟨b,?_,?_⟩
    · change (match evaluate_decs { {t with clock := k} with eval_state := insert_gen_oracle ci ci.decs_compile (Prod.fst ∘ Prod.fst) orac t.eval_state } env decs with
        | (st',r') => (st'.ffi,r')) = _
      simp only at ie
      simp only
      rw [ie]
      obtain ⟨_,_,_,rfl,_⟩ := sr
      rfl
    · rcases res with _|(_|_) <;> rcases b with _|(_|_) <;>
        simp_all only [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel,K]

/- HOL4: ~ semantics_determ s1 env decs Fail /\
  semantics_determ (s1 with eval_state := put_oracle ci orac)
    env decs outcome /\
  precond_eval_state orac ^ci s1 env decs /\
  s1.refs = [] /\
  nsAll (K concrete_v) env.v
  ==>
  semantics_determ s1 env decs outcome -/
theorem oracle_semantics_prog {φ config : Type} (ci : compiler_instance config)
    (orac : eval_oracle_fun) (s1 : evalSem.state φ) (env : sem_env v) (decs : List dec)
    (oc : ffi.behaviour) :
    ¬ evalSem.semantics_determ s1 env decs ffi.behaviour.Fail ∧
    evalSem.semantics_determ { s1 with eval_state := put_oracle ci orac } env decs oc ∧
    precond_eval_state orac ci s1 env decs ∧
    s1.refs = [] ∧
    nsAll (K evalSem.concrete_v) env.v →
    evalSem.semantics_determ s1 env decs oc := by
  rintro ⟨ok,out,pre,refs,c⟩
  let t := {s1 with eval_state := put_oracle ci orac}
  have run (k : Nat) : ∃ f r r', evalSem.evaluate_prog_with_clock s1 env k decs = (f,r) ∧
      evalSem.evaluate_prog_with_clock t env k decs = (f,r') ∧
      semanticPrimitivesProps.result_rel (K (K True)) (K (K True)) r r' := by
    generalize h : evalSem.evaluate_prog_with_clock s1 env k decs = z
    obtain ⟨f,r⟩ := z
    have good : r ≠ Rerr (Rabort Rtype_error) := fun e => ok ⟨k,by rw [h]; exact e⟩
    obtain ⟨r',g,q⟩ := evaluate_prog_with_clock_put_oracle ci orac s1 env decs k f r
      ⟨pre,h,good,refs,c,ok⟩
    exact ⟨f,r,r',rfl,g,q⟩
  cases oc with
  | Fail =>
    obtain ⟨k,h⟩ := out
    obtain ⟨f,r,r',e,g,q⟩ := run k
    change (evalSem.evaluate_prog_with_clock t env k decs).2 = _ at h
    rw [g] at h
    change r' = _ at h
    subst r'
    exact False.elim (ok ⟨k,by
      rw [e]
      rcases r with _|(_|_) <;> simp_all [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]⟩)
  | Diverge io =>
    have eq : ∀ k, evalSem.evaluate_prog_with_clock s1 env k decs =
        evalSem.evaluate_prog_with_clock t env k decs := by
      intro k
      obtain ⟨f,h⟩ := out.1 k
      obtain ⟨a,r,r',e,g,q⟩ := run k
      change evalSem.evaluate_prog_with_clock t env k decs = _ at h
      rw [g] at h
      cases h
      rw [e,g]
      rcases r with _|(_|_) <;> simp_all [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel]
    rw [evalSem.semantics_determ]
    simp only [eq]
    exact out
  | Terminate oc io =>
    obtain ⟨k,f,r,h,a,b,d⟩ := out
    obtain ⟨f',x,y,e,g,q⟩ := run k
    change evalSem.evaluate_prog_with_clock t env k decs = _ at h
    rw [g] at h
    cases h
    refine ⟨_,_,_,e,?_,b,?_⟩
    all_goals rcases x with _|(_|_) <;> rcases r with _|(_|_) <;>
      simp [semanticPrimitivesProps.result_rel,semanticPrimitivesProps.exc_rel] at q <;>
      subst_vars <;> first | assumption | simp
    all_goals simpa using a

end source_eval_oracleProof
