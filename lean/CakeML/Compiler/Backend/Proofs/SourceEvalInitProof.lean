import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Compiler.Backend.SourceEvalInit
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Compiler.Backend.Proofs.SourceAdjustDecsProof
import CakeML.Compiler.Backend.Proofs.SourceEvalSemProof

noncomputable section
open Classical
namespace source_eval_initProof
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init

open semanticPrimitives hiding state
abbrev IdN := «namespace».id modN varN
abbrev Fr := fmap Nat Nat
abbrev EnvV := sem_env v
/- HOL4: Overload compile_funs = “MAP (λ(f:mlstring,x:mlstring,e). (rename f, rename x, compile_exp e))” -/
abbrev compile_funs (fs : List (varN × varN × exp)) :=
  fs.map fun (f,x,e) => (rename f,rename x,compile_exp e)
/- HOL4: Definition ns_rel_def:
  ns_rel R X (ns1:(mlstring,mlstring,'a) namespace)
             (ns2:(mlstring,mlstring,'b) namespace) ⇔
    (∀id. OPTREL R (nsLookup ns1 id) (nsLookup ns2 (rename_id id))) ∧
    (∀p. nsLookupMod ns1 p = NONE ⇔ nsLookupMod ns2 p = NONE) ∧
    (∀id x. nsLookup ns2 id = SOME x ⇒ (∃id0. id = rename_id id0) ∨ id ∈ X)
End -/
def ns_rel {α β : Type} (R : α → β → Prop) (X : set IdN)
    (a : «namespace» modN varN α) (b : «namespace» modN varN β) :=
  (∀ i, OPTREL R (nsLookup a i) (nsLookup b (rename_id i))) ∧
  (∀ p, nsLookupMod a p = none ↔ nsLookupMod b p = none) ∧
  ∀ i x, nsLookup b i = some x → (∃ j, i = rename_id j) ∨ X i
/- HOL4: Overload prelude_names = “{Short «$init»; Short «$eval»}” -/
abbrev prelude_names {α : Type} : set («namespace».id α varN) :=
  INSERT (Short (mlit "$init")) (INSERT (Short (mlit "$eval")) EMPTY)
/- HOL4: Inductive v_rel:
[~Litv:]
  (∀fr pe l. v_rel fr pe (Litv l) (Litv l))
[~Conv:]
  (∀fr pe t xs ys.
     LIST_REL (v_rel fr pe) xs ys ⇒ v_rel fr pe (Conv t xs) (Conv t ys))
[~Vectorv:]
  (∀fr pe xs ys.
     LIST_REL (v_rel fr pe) xs ys ⇒ v_rel fr pe (Vectorv xs) (Vectorv ys))
[~Loc:]
  (∀fr pe b l1 l2.
     FLOOKUP fr l1 = SOME l2 ⇒ v_rel fr pe (Loc b l1) (Loc b l2))
[~Closure:]
  (∀fr pe env1 env2 n e.
     env_rel fr pe env1 env2 ⇒
     v_rel fr pe (Closure env1 n e) (Closure env2 (rename n) (compile_exp e)))
[~Recclosure:]
  (∀fr pe env1 env2 funs n.
     env_rel fr pe env1 env2 ⇒
     v_rel fr pe (Recclosure env1 funs n)
                 (Recclosure env2 (compile_funs funs) (rename n)))
[~Env:]
  (∀fr pe env1 env2 id.
     env_rel fr pe env1 env2 ⇒ v_rel fr pe (Env env1 id) (Env env2 id))
[~env_rel:]
  (∀fr pe env1 env2.
     env2.c = env1.c ∧
     ns_rel (v_rel fr pe) prelude_names env1.v env2.v ∧
     nsLookup env2.v (Short «$init») = SOME (Closure pe «x» init_body) ∧
     nsLookup env2.v (Short «$eval») = SOME (Closure pe «x» eval_body) ⇒
     env_rel fr pe env1 env2)
End -/
def closed_rel (fr : Fr) (pe : EnvV) (R : v → v → Prop) (E : EnvV → EnvV → Prop) :=
  (∀ l, R (Litv l) (Litv l)) ∧
  (∀ c xs ys, LIST_REL R xs ys → R (Conv c xs) (Conv c ys)) ∧
  (∀ xs ys, LIST_REL R xs ys → R (Vectorv xs) (Vectorv ys)) ∧
  (∀ b i j, FLOOKUP fr i = some j → R (Loc b i) (Loc b j)) ∧
  (∀ a b n e, E a b → R (Closure a n e) (Closure b (rename n) (compile_exp e))) ∧
  (∀ a b fs n, E a b → R (Recclosure a fs n) (Recclosure b (compile_funs fs) (rename n))) ∧
  (∀ a b i, E a b → R (Env a i) (Env b i)) ∧
  ∀ a b : EnvV, b.c = a.c ∧ ns_rel R prelude_names a.v b.v ∧
    nsLookup b.v (Short (mlit "$init")) = some (Closure pe (mlit "x") init_body) ∧
    nsLookup b.v (Short (mlit "$eval")) = some (Closure pe (mlit "x") eval_body) → E a b
def v_rel (fr : Fr) (pe : EnvV) (x y : v) := ∀ R E, closed_rel fr pe R E → R x y
def env_rel (fr : Fr) (pe a b : EnvV) := ∀ R E, closed_rel fr pe R E → E a b
/- HOL4: Definition nenv_rel_def:
  nenv_rel fr pe (env1:v sem_env) (env2:v sem_env) ⇔
    env2.c = env1.c ∧ ns_rel (v_rel fr pe) {} env1.v env2.v
End -/
def nenv_rel (fr : Fr) (pe a b : EnvV) := b.c = a.c ∧ ns_rel (v_rel fr pe) EMPTY a.v b.v
/- HOL4: Definition ref_rel_def:
  ref_rel f (Refv v) (Refv w) = f v w ∧
  ref_rel f (Varray vs) (Varray ws) = LIST_REL f vs ws ∧
  ref_rel f (W8array a) (W8array b) = (a = b) ∧
  ref_rel f (Thunk m1 v1) (Thunk m2 v2) = (m1 = m2 ∧ f v1 v2) ∧
  ref_rel f _ _ = F
End -/
def ref_rel {α β : Type} (f : α → β → Prop) : store_v α → store_v β → Prop
  | Refv x,Refv y => f x y
  | Varray xs,Varray ys => LIST_REL f xs ys
  | W8array a,W8array b => a = b
  | .Thunk m x,.Thunk n y => m = n ∧ f x y
  | _,_ => False
/- HOL4: Definition refs_rel_def:
  refs_rel fr pe (refs1:v store_v list) (refs2:v store_v list) ⇔
    FDOM fr = count (LENGTH refs1) ∧
    (∀n. n < LENGTH refs1 ⇒
         ∃m. FLOOKUP fr n = SOME m ∧ m < LENGTH refs2 ∧
             ref_rel (v_rel fr pe) (EL n refs1) (EL m refs2)) ∧
    (∀n1 n2 m. FLOOKUP fr n1 = SOME m ∧ FLOOKUP fr n2 = SOME m ⇒ n1 = n2)
End -/
def refs_rel (fr : Fr) (pe : EnvV) (a b : store v) :=
  FDOM fr = count a.length ∧
  (∀ n, n < a.length → ∃ m, FLOOKUP fr n = some m ∧ m < b.length ∧
    ref_rel (v_rel fr pe) (EL n a) (EL m b)) ∧
  ∀ i j m, FLOOKUP fr i = some m ∧ FLOOKUP fr j = some m → i = j
/- HOL4: Definition prelude_loc_def:
  prelude_loc pe n =
    case nsLookup pe.v (Short n) of SOME (Loc _ p) => p | _ => 0
End -/
def prelude_loc (pe : EnvV) (n : varN) :=
  match nsLookup pe.v (Short n) with
  | some (Loc _ p) => p
  | _ => 0
/- HOL4: Definition prelude_vals_def:
  prelude_vals pe (refs:v store_v list) =
    MAP (λn. EL (prelude_loc pe n) refs) [«pending»; «state»; «compiler»]
End -/
def prelude_vals (pe : EnvV) (refs : store v) :=
  [mlit "pending",mlit "state",mlit "compiler"].map fun n => EL (prelude_loc pe n) refs
/- HOL4: Definition prelude_ok_def:
  prelude_ok fr pe (refs:v store_v list) ⇔
    (∀n. MEM n [«pending»; «state»; «compiler»] ⇒
         nsLookup pe.v (Short n) = SOME (Loc T (prelude_loc pe n)) ∧
         prelude_loc pe n < LENGTH refs ∧
         prelude_loc pe n ∉ FRANGE fr) ∧
    ALL_DISTINCT (MAP (prelude_loc pe) [«pending»; «state»; «compiler»])
End -/
def prelude_ok {α : Type} (fr : fmap α Nat) (pe : EnvV) (refs : store v) :=
  let ns := [mlit "pending",mlit "state",mlit "compiler"]
  (∀ n, n ∈ ns → nsLookup pe.v (Short n) = some (Loc True (prelude_loc pe n)) ∧
    prelude_loc pe n < refs.length ∧ ¬ FRANGE fr (prelude_loc pe n)) ∧
  ALL_DISTINCT (ns.map (prelude_loc pe))
/- HOL4: Definition eval_rel_def:
  (eval_rel C fr pe (SOME (EvalPending r)) (t:'ffi evalSem$state) ⇔
     t.eval_state = SOME (EvalDecs (adjust_decs inc_compile_decs C r)) ∧
     decs_factor inc_compile_decs C r ∧
     EL (prelude_loc pe «pending») t.refs = Refv (Litv (IntLit 1)) ∧
     (∃v. EL (prelude_loc pe «state») t.refs = Refv v) ∧
     (∃v. EL (prelude_loc pe «compiler») t.refs = Refv v)) ∧
  (eval_rel C fr pe (SOME (EvalRun r)) t ⇔
     (∃cl0. t.eval_state =
              SOME (EvalDecs (adjust_decs inc_compile_decs C
                                (r with closure := cl0)))) ∧
     decs_factor inc_compile_decs C r ∧
     EL (prelude_loc pe «pending») t.refs = Refv (Litv (IntLit 0)) ∧
     (∃v. EL (prelude_loc pe «state») t.refs = Refv v ∧
          v_rel fr pe r.compiler_state v) ∧
     (∃c'. EL (prelude_loc pe «compiler») t.refs = Refv c' ∧
           v_rel fr pe r.closure c' ∧
           compiler_closure r.compiler r.decode_decs r.compiler_state
             r.closure (:'ffi))) ∧
  (eval_rel C fr pe es t ⇔ F)
End -/
def eval_rel {φ : Type} (C : compiler_fun) (fr : Fr) (pe : EnvV) (es : Option eval_state) (t : state φ) :=
  let atRef := fun n => EL (prelude_loc pe (mlit n)) t.refs
  match es with
  | some (EvalPending r) =>
    t.eval_state = some (EvalDecs (adjust_decs inc_compile_decs C r)) ∧
    decs_factor inc_compile_decs C r ∧ atRef "pending" = Refv (Litv (IntLit 1)) ∧
    (∃ x, atRef "state" = Refv x) ∧ (∃ x, atRef "compiler" = Refv x)
  | some (EvalRun r) =>
    (∃ cl, t.eval_state = some (EvalDecs (adjust_decs inc_compile_decs C {r with closure := cl}))) ∧
    decs_factor inc_compile_decs C r ∧ atRef "pending" = Refv (Litv (IntLit 0)) ∧
    (∃ x, atRef "state" = Refv x ∧ v_rel fr pe r.compiler_state x) ∧
    (∃ x, atRef "compiler" = Refv x ∧ v_rel fr pe r.closure x ∧
      compiler_closure r.compiler r.decode_decs r.compiler_state r.closure (itself.the_value : itself φ))
  | _ => False
/- HOL4: Definition state_rel_def:
  state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ⇔
    t.clock = s.clock ∧ t.ffi = s.ffi ∧
    t.next_type_stamp = s.next_type_stamp ∧
    t.next_exn_stamp = s.next_exn_stamp ∧
    t.ptr_eq_oracle = s.ptr_eq_oracle ∧
    refs_rel fr pe s.refs t.refs ∧ prelude_ok fr pe t.refs ∧
    (if s.eval_state = NONE then
       ¬H ∧ G = (t.eval_state, prelude_vals pe t.refs)
     else H ∧ eval_rel C fr pe s.eval_state t)
End -/
def state_rel {φ : Type} (H : Prop) (G : Option eval_state × store v) (C : compiler_fun)
    (fr : Fr) (pe : EnvV) (s t : state φ) :=
  t.clock = s.clock ∧ t.ffi = s.ffi ∧ t.next_type_stamp = s.next_type_stamp ∧
  t.next_exn_stamp = s.next_exn_stamp ∧ t.ptr_eq_oracle = s.ptr_eq_oracle ∧
  refs_rel fr pe s.refs t.refs ∧ prelude_ok fr pe t.refs ∧
  (if s.eval_state = none then ¬H ∧ G = (t.eval_state,prelude_vals pe t.refs)
   else H ∧ eval_rel C fr pe s.eval_state t)
/- HOL4: Definition res_rel_def[simp]:
  (res_rel f g (Rval e) (Rval e1) ⇔ f e e1) ∧
  (res_rel f g (Rerr (Rraise e)) (Rerr (Rraise e1)) ⇔ g e e1) ∧
  (res_rel f g (Rerr (Rabort e)) (Rerr (Rabort e1)) ⇔ e = e1) ∧
  (res_rel f g x y ⇔ F)
End -/
def res_rel {α β γ δ : Type} (f : α → β → Prop) (g : γ → δ → Prop) : result α γ → result β δ → Prop
  | Rval x,Rval y => f x y
  | Rerr (Rraise x),Rerr (Rraise y) => g x y
  | Rerr (Rabort x),Rerr (Rabort y) => x = y
  | _,_ => False
/- HOL4: Definition exp_sim_def:
  exp_sim H (:'ffi) ⇔
    ∀(s:'ffi evalSem$state) env es s1 r G C fr pe t env2.
      evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) ∧
      state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ⇒
      ∃ck fr1 t1 r1.
        evaluate (t with clock := t.clock + ck) env2 (MAP compile_exp es) =
          (t1,r1) ∧
        fr ⊑ fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
        res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1
End -/
def exp_sim {φ : Type} (H : Prop) (_ : itself φ) :=
  ∀ (s : state φ) env es s1 r G C fr pe t env2,
    evalSem.evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) ∧
    state_rel H G C fr pe s t ∧ env_rel fr pe env env2 →
    ∃ ck fr1 t1 r1, evalSem.evaluate {t with clock := t.clock+ck} env2 (es.map compile_exp) = (t1,r1) ∧
      SUBMAP fr fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧ res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1
/- HOL4: Definition init_es_def:
  init_es C (EvalPending r) = EvalDecs (adjust_decs inc_compile_decs C r) ∧
  init_es C (EvalDecs r) = EvalDecs r ∧
  init_es C (EvalRun r) = EvalRun r ∧
  init_es C (EvalOracle x) = EvalOracle x
End -/
def init_es (C : compiler_fun) : eval_state → eval_state
  | EvalPending r => EvalDecs (adjust_decs inc_compile_decs C r)
  | x => x
/- HOL4: Definition init_factor_st_def:
  init_factor_st C (s:'ffi evalSem$state) ⇔
    case s.eval_state of
    | NONE => T
    | SOME (EvalPending r) => decs_factor inc_compile_decs C r
    | SOME _ => F
End -/
def init_factor_st {φ : Type} (C : compiler_fun) (s : state φ) :=
  match s.eval_state with
  | none => True
  | some (EvalPending r) => decs_factor inc_compile_decs C r
  | _ => False

open ffi misc semanticPrimitivesProps

/- HOL4: explode (rename n) =
    case explode n of #"$"::_ => #"$"::explode n | _ => explode n -/
theorem explode_rename (n : mlstring) :
    explode (rename n) =
          match explode n with
          | c :: _ => if c = HOL.chr '$' then HOL.chr '$' :: explode n else explode n
          | [] => explode n := by
  unfold rename
  cases h : explode n <;> simp [h]
  split <;> simp [explode_implode,h]

/- HOL4: rename x = rename y ⇔ x = y -/
theorem rename_11 :
    ∀ x y,
      rename x = rename y ↔ x = y := by
  intro x y
  rw [← explode_11, explode_rename, explode_rename, ← explode_11 x y]
  cases explode x <;> cases explode y <;> simp <;> grind

/- HOL4: rename n ≠ «$init» ∧ rename n ≠ «$eval» ∧
  «$init» ≠ rename n ∧ «$eval» ≠ rename n -/
theorem rename_not_prelude :
    ∀ n,
      rename n ≠ (mlit "$init") ∧ rename n ≠ (mlit "$eval") ∧
      (mlit "$init") ≠ rename n ∧ (mlit "$eval") ≠ rename n := by
  intro n
  have aux (c : HOL.char) (l : List HOL.char) (hc : c ≠ HOL.chr '$') :
      rename n ≠ implode (HOL.chr '$' :: c :: l) := by
    rw [Ne, ← explode_11, explode_rename, explode_implode (_ :: _ :: _)]
    cases explode n <;> grind
  have a : rename n ≠ mlit "$init" :=
    aux (HOL.chr 'i') (HOL.lit "nit") (by decide)
  have b : rename n ≠ mlit "$eval" :=
    aux (HOL.chr 'e') (HOL.lit "val") (by decide)
  exact ⟨a,b,Ne.symm a,Ne.symm b⟩

/- HOL4: ∀x y. rename_id x = rename_id y ⇔ x = y -/
theorem rename_id_11 {α : Type} :
    ∀ (x : «namespace».id α varN) y, rename_id x = rename_id y ↔ x = y := by
  intro x
  induction x <;> intro y <;> cases y <;> simp_all [rename_id,rename_11]

/- HOL4: rename_id id ≠ Short «$init» ∧ rename_id id ≠ Short «$eval» -/
theorem rename_id_not_prelude {α : Type} :
    ∀ (id : «namespace».id α varN),
      rename_id id ≠ Short (mlit "$init") ∧ rename_id id ≠ Short (mlit "$eval") := by
  intro i
  cases i <;> simp [rename_id,rename_not_prelude]

/- HOL4: ∀id. id_to_mods (rename_id id) = id_to_mods id -/
theorem id_to_mods_rename_id {α : Type} :
    ∀ (id : «namespace».id α varN), id_to_mods (rename_id id) = id_to_mods id := by
  intro i
  induction i <;> simp_all [rename_id,id_to_mods]

/- HOL4: MAP (λ(f,x,e). f) (compile_funs funs) = MAP rename (MAP (λ(f,x,e). f) funs) -/
theorem MAP_FST_compile_funs :
    ∀ funs,
      MAP (fun (f,x,e) => f) (compile_funs funs) = MAP rename (MAP (fun (f,x,e) => f) funs) := by
  intro fs
  simp [MAP,compile_funs,Function.comp_def]

/- HOL4: ALL_DISTINCT (MAP rename xs) = ALL_DISTINCT xs -/
theorem ALL_DISTINCT_MAP_rename :
    ∀ xs,
      ALL_DISTINCT (MAP rename xs) = ALL_DISTINCT xs := by
  intro xs
  induction xs <;> simp_all [MAP,ALL_DISTINCT,rename_11]

/- HOL4: find_recfun (rename n) (compile_funs funs) =
  OPTION_MAP (λ(x,e). (rename x, compile_exp e)) (find_recfun n funs) -/
theorem find_recfun_compile_funs :
    ∀ n funs,
      find_recfun (rename n) (compile_funs funs) =
      OPTION_MAP (fun (x,e) => (rename x, compile_exp e)) (find_recfun n funs) := by
  intro n fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨f,x,e⟩
    simp [compile_funs] at ih
    simp [compile_funs,find_recfun,rename_11,ih,OPTION_MAP]
    split <;> simp_all [OPTION_MAP]

/- HOL4: (∀p. pat_bindings (compile_pat p) = MAP rename (pat_bindings p)) ∧
  (∀ps. pats_bindings (MAP compile_pat ps) = MAP rename (pats_bindings ps)) -/
theorem pat_bindings_compile_pat :
    (∀ p, pat_bindings (compile_pat p) = MAP rename (pat_bindings p)) ∧
      (∀ ps, pats_bindings (MAP compile_pat ps) = MAP rename (pats_bindings ps)) := by
  have one (p : pat) : pat_bindings (compile_pat p) = MAP rename (pat_bindings p) := by
    induction p using pat.rec (motive_2 := fun ps =>
        pats_bindings (MAP compile_pat ps) = MAP rename (pats_bindings ps)) <;>
      simp_all [MAP,compile_pat,pat_bindings,pats_bindings]
  refine ⟨one,?_⟩
  intro ps
  induction ps <;> simp_all [MAP,pats_bindings]

/- HOL4: ALL_DISTINCT (pat_bindings (compile_pat p)) = ALL_DISTINCT (pat_bindings p) -/
theorem ALL_DISTINCT_pat_bindings_compile_pat :
    ∀ p,
      ALL_DISTINCT (pat_bindings (compile_pat p)) = ALL_DISTINCT (pat_bindings p) := by
  intro p
  rw [pat_bindings_compile_pat.1, ALL_DISTINCT_MAP_rename]

/- HOL4: ∀e envc. check_exp_constructors envc (compile_exp e) =
           check_exp_constructors envc e -/
theorem check_exp_constructors_compile_exp :
    ∀ e envc, check_exp_constructors envc (compile_exp e) =
               check_exp_constructors envc e := by
  have map_all {α β : Type} (f : α → β) (p : β → Prop) (q : α → Prop) (l : List α)
      (h : ∀ x ∈ l, p (f x) = q x) : EVERY p (l.map f) = EVERY q l := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map,EVERY,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
  intro e
  induction e using compile_exp.induct <;> intro envc <;> revert map_all <;>
    simp only [compile_exp,check_exp_constructors, *,if_true,EVERY,do_con_check,
      LENGTH,List.length_map,true_and,and_true]
  all_goals intro map_all
  case' case10 o es h ih =>
    rw [compile_exp.eq_def]
    simp only [if_neg h,check_exp_constructors]
  all_goals
    first
    | trivial
    | (split <;> simp_all only [check_exp_constructors])
    | (congr 1; apply map_all; intros; solve_by_elim)
    | (apply map_all; intros; solve_by_elim)

/- HOL4: nsLookup (nsAppend a b) (Short n) =
    case nsLookup a (Short n) of NONE => nsLookup b (Short n) | r => r -/
theorem nsLookup_nsAppend_Short {α β γ : Type} :
    ∀ (a : «namespace» α β γ) b n,
      nsLookup (nsAppend a b) (Short n) =
        match nsLookup a (Short n) with | none => nsLookup b (Short n) | r => r := by
  rintro ⟨a,b⟩ ⟨c,d⟩ n
  induction a <;> simp_all [nsAppend,nsLookup,ALOOKUP]
  split <;> simp_all

/- HOL4: nsLookup a (Long m id) =
    case nsLookupMod a [m] of NONE => NONE | SOME x => nsLookup x id -/
theorem nsLookup_Long {α β γ : Type} :
    ∀ (a : «namespace» α β γ) m id,
      nsLookup a (Long m id) =
        match nsLookupMod a [m] with | none => none | some x => nsLookup x id := by
  rintro ⟨a,b⟩ m i
  simp [nsLookup,nsLookupMod]
  cases ALOOKUP b m <;> rfl

/- HOL4: nsLookupMod a (m::p) =
    case nsLookupMod a [m] of NONE => NONE | SOME x => nsLookupMod x p -/
theorem nsLookupMod_cons {α β γ : Type} :
    ∀ (a : «namespace» α β γ) m p,
      nsLookupMod a (m::p) =
        match nsLookupMod a [m] with | none => none | some x => nsLookupMod x p := by
  rintro ⟨a,b⟩ m p
  simp [nsLookupMod]
  cases ALOOKUP b m <;> rfl

/- HOL4: nsLookupMod (nsAppend a b) [m] =
    case nsLookupMod a [m] of NONE => nsLookupMod b [m] | r => r -/
theorem nsLookupMod_nsAppend_sing {α β γ : Type} :
    ∀ (a : «namespace» α β γ) b m,
      nsLookupMod (nsAppend a b) [m] =
        match nsLookupMod a [m] with | none => nsLookupMod b [m] | r => r := by
  rintro ⟨a,b⟩ ⟨c,d⟩ m
  induction b <;> simp_all [nsAppend,nsLookupMod,ALOOKUP]
  grind

/- HOL4: (∀x y. R x y ⇒ R' x y) ⇒ ns_rel R X a b ⇒ ns_rel R' X a b -/
theorem ns_rel_mono {α β : Type} :
    ∀ (R : α → β → Prop) R' X a b,
      (∀ x y, R x y → R' x y) → ns_rel R X a b → ns_rel R' X a b := by
  rintro R T X a b h ⟨hr,hb,hc⟩
  refine ⟨fun i => ?_,hb,hc⟩
  specialize hr i
  generalize nsLookup a i = u, nsLookup b (rename_id i) = w at *
  cases u <;> cases w <;> simp_all [OPTREL]

/- HOL4: ns_rel R {} a1 a2 ∧ ns_rel R X b1 b2 ⇒
  ns_rel R X (nsAppend a1 b1) (nsAppend a2 b2) -/
theorem ns_rel_nsAppend {α β : Type} :
    ∀ (R : α → β → Prop) a1 a2 X b1 b2,
      ns_rel R EMPTY a1 a2 ∧ ns_rel R X b1 b2 →
      ns_rel R X (nsAppend a1 b1) (nsAppend a2 b2) := by
  rintro R a b X c d ⟨⟨ha,hm,hb⟩,⟨hc,hn,hd⟩⟩
  have long (m : modN) (i : IdN) :
      nsLookup (nsAppend a c) (Long m i) =
        if nsLookupMod a [m] = none then nsLookup c (Long m i) else nsLookup a (Long m i) := by
    rw [nsLookup_Long,nsLookupMod_nsAppend_sing,nsLookup_Long,nsLookup_Long]
    cases nsLookupMod a [m] <;> rfl
  have long' (m : modN) (i : IdN) :
      nsLookup (nsAppend b d) (Long m i) =
        if nsLookupMod b [m] = none then nsLookup d (Long m i) else nsLookup b (Long m i) := by
    rw [nsLookup_Long,nsLookupMod_nsAppend_sing,nsLookup_Long,nsLookup_Long]
    cases nsLookupMod b [m] <;> rfl
  refine ⟨?_,?_,?_⟩
  · rintro (n | ⟨m,i⟩)
    · specialize ha (Short n)
      simp only [rename_id,nsLookup_nsAppend_Short] at ha ⊢
      cases e : nsLookup a (Short n) <;> cases f : nsLookup b (Short (rename n)) <;>
        rw [e,f] at ha <;> first | exact ha | contradiction | exact hc (Short n)
    · rw [rename_id,long,long']
      simp only [hm]
      split <;> first | exact hc (Long m i) | exact ha (Long m i)
  · rintro (_ | ⟨m,p⟩)
    · simp [nsLookupMod]
    · rw [nsLookupMod_cons, nsLookupMod_cons (nsAppend b d),
        nsLookupMod_nsAppend_sing,nsLookupMod_nsAppend_sing]
      have h := hm (m::p)
      have k := hn (m::p)
      rw [nsLookupMod_cons,nsLookupMod_cons b] at h
      rw [nsLookupMod_cons,nsLookupMod_cons d] at k
      have he := hm [m]
      cases e : nsLookupMod a [m] <;> cases f : nsLookupMod b [m] <;> simp_all
  · intro i y h
    have prev (hy : nsLookup b i = some y) : (∃ j, i = rename_id j) ∨ X i := by
      rcases hb i y hy with g|g
      · exact .inl g
      · contradiction
    cases i with
    | Short n =>
      rw [nsLookup_nsAppend_Short] at h
      split at h
      · exact hd _ _ h
      · exact prev (by grind)
    | Long m i =>
      rw [long'] at h
      split at h
      · exact hd _ _ h
      · exact prev h

/- HOL4: ns_rel R {} a1 a2 ⇒
  nsLookup (nsAppend a2 b2) (Short «$init») = nsLookup b2 (Short «$init») ∧
  nsLookup (nsAppend a2 b2) (Short «$eval») = nsLookup b2 (Short «$eval») -/
theorem ns_rel_nsAppend_prelude {α β : Type} :
    ∀ (R : α → β → Prop) a1 a2 b2,
      ns_rel R EMPTY a1 a2 →
      nsLookup (nsAppend a2 b2) (Short (mlit "$init")) = nsLookup b2 (Short (mlit "$init")) ∧
      nsLookup (nsAppend a2 b2) (Short (mlit "$eval")) = nsLookup b2 (Short (mlit "$eval")) := by
  rintro R a b c ⟨_,_,h⟩
  rw [nsLookup_nsAppend_Short,nsLookup_nsAppend_Short]
  constructor
  · cases e : nsLookup b (Short (mlit "$init")) with
    | none => rfl
    | some x =>
      rcases h _ _ e with ⟨i,hi⟩ | hf
      · exact ((rename_id_not_prelude i).1 hi.symm).elim
      · exact False.elim hf
  · cases e : nsLookup b (Short (mlit "$eval")) with
    | none => rfl
    | some x =>
      rcases h _ _ e with ⟨i,hi⟩ | hf
      · exact ((rename_id_not_prelude i).2 hi.symm).elim
      · exact False.elim hf

/- HOL4: LIST_REL (λ(n1,x1) (n2,x2). n2 = rename n1 ∧ R x1 x2) l1 l2 ⇒
  ns_rel R {} (alist_to_ns l1) (alist_to_ns l2) -/
theorem ns_rel_alist_to_ns {α β : Type} :
    ∀ (R : α → β → Prop) l1 l2,
      LIST_REL (fun (n1,x1) (n2,x2) => n2 = rename n1 ∧ R x1 x2) l1 l2 →
      ns_rel R EMPTY (alist_to_ns l1) (alist_to_ns l2) := by
  intro R l
  induction l with
  | nil =>
    intro r hr
    cases r <;> try contradiction
    refine ⟨?_,?_,?_⟩
    · intro i
      cases i <;> simp [alist_to_ns,nsLookup,ALOOKUP,rename_id,OPTREL]
    · intro p
      cases p <;> simp [nsLookupMod,alist_to_ns,ALOOKUP]
    · intro i x h
      cases i <;> simp [nsLookup,alist_to_ns,ALOOKUP] at h
  | cons a l ih =>
    rcases a with ⟨n,x⟩
    rintro (_|⟨⟨k,y⟩,r⟩) h
    · contradiction
    obtain ⟨⟨rfl,hxy⟩,ht⟩ := h
    obtain ⟨hl,_,hb⟩ := ih _ ht
    refine ⟨?_,?_,?_⟩
    · rintro (m | ⟨m,i⟩)
      · by_cases e : n = m
        · subst m
          simpa [alist_to_ns,nsLookup,ALOOKUP,rename_id,OPTREL] using hxy
        · simpa [alist_to_ns,nsLookup,ALOOKUP,rename_id,rename_11,e,Ne.symm e] using hl (Short m)
      · simp [alist_to_ns,nsLookup,ALOOKUP,rename_id,OPTREL]
    · intro p
      cases p <;> simp [nsLookupMod,alist_to_ns,ALOOKUP]
    · rintro (m | ⟨m,i⟩) z hz
      · by_cases e : m = rename n
        · exact .inl ⟨Short n, by rw [e]; rfl⟩
        · apply hb _ z
          simpa [nsLookup,alist_to_ns,ALOOKUP,e,Ne.symm e] using hz
      · simp [nsLookup,alist_to_ns,ALOOKUP] at hz

/- HOL4: nsBind n v ns = nsAppend (alist_to_ns [(n,v)]) ns -/
theorem nsBind_alist {α β γ : Type} :
    ∀ n v (ns : «namespace» α β γ),
      nsBind n v ns = nsAppend (alist_to_ns [(n,v)]) ns := by
  rintro n v ⟨a,b⟩
  rfl

/- HOL4: nsSing n v = alist_to_ns [(n,v)] -/
theorem nsSing_alist {α β γ : Type} :
    ∀ n v,
      (nsSing n v : «namespace» α β γ) = alist_to_ns [(n,v)] := by
  intros
  rfl

/- HOL4: nsEmpty = alist_to_ns [] -/
theorem nsEmpty_alist {α β γ : Type} :
    (nsEmpty : «namespace» α β γ) = alist_to_ns [] := by
  rfl

/- HOL4: R x1 x2 ∧ ns_rel R X a1 a2 ⇒
  ns_rel R X (nsBind n x1 a1) (nsBind (rename n) x2 a2) -/
theorem ns_rel_nsBind {α β : Type} :
    ∀ (R : α → β → Prop) x1 x2 X a1 a2 n,
      R x1 x2 ∧ ns_rel R X a1 a2 →
      ns_rel R X (nsBind n x1 a1) (nsBind (rename n) x2 a2) := by
  rintro R x y X a b n ⟨h,hr⟩
  rw [nsBind_alist,nsBind_alist]
  exact ns_rel_nsAppend _ _ _ _ _ _ ⟨ns_rel_alist_to_ns _ _ _ ⟨⟨rfl,h⟩,trivial⟩,hr⟩

/- HOL4: ns_rel R {} a1 a2 ⇒ ns_rel R {} (nsLift mn a1) (nsLift mn a2) -/
theorem ns_rel_nsLift {α β : Type} :
    ∀ (R : α → β → Prop) a1 a2 mn,
      ns_rel R EMPTY a1 a2 → ns_rel R EMPTY (nsLift mn a1) (nsLift mn a2) := by
  rintro R a b m ⟨hr,hm,hb⟩
  refine ⟨?_,?_,?_⟩
  · rintro (n|⟨k,i⟩)
    · simp [nsLift,nsLookup,rename_id,ALOOKUP,OPTREL]
    · by_cases h : k = m
      · subst k
        simpa [nsLift,nsLookup,rename_id,ALOOKUP] using hr i
      · simp [nsLift,nsLookup,rename_id,ALOOKUP,h,Ne.symm h,OPTREL]
  · rintro (_|⟨k,p⟩)
    · simp [nsLookupMod]
    · by_cases h : k = m
      · subst k
        simpa [nsLift,nsLookupMod,ALOOKUP] using hm p
      · simp [nsLift,nsLookupMod,ALOOKUP,h,Ne.symm h]
  · rintro (n|⟨k,i⟩) y h
    · simp [nsLift,nsLookup,ALOOKUP] at h
    · by_cases e : k = m
      · subst k
        simp [nsLift,nsLookup,ALOOKUP] at h
        rcases hb i y h with ⟨j,rfl⟩ | g
        · exact .inl ⟨Long m j,rfl⟩
        · contradiction
      · simp [nsLift,nsLookup,ALOOKUP,e,Ne.symm e] at h

/- HOL4: ∀p a m id. nsLookupMod a p = SOME m ⇒
    nsLookup m id = nsLookup a (FOLDR Long id p) -/
theorem nsLookupMod_SOME_nsLookup {α β γ : Type} :
    ∀ p (a : «namespace» α β γ) m id, nsLookupMod a p = some m →
        nsLookup m id = nsLookup a (FOLDR Long id p) := by
  intro p
  induction p with
  | nil => simp [nsLookupMod,FOLDR]; grind
  | cons x p ih =>
    intro a m i h
    rw [nsLookupMod_cons] at h
    simp only [FOLDR,List.foldr_cons,nsLookup_Long]
    cases he : nsLookupMod a [x] <;> simp [he] at h
    exact ih _ _ _ h

/- HOL4: ∀p a m q. nsLookupMod a p = SOME m ⇒
    nsLookupMod m q = nsLookupMod a (p ++ q) -/
theorem nsLookupMod_SOME_nsLookupMod {α β γ : Type} :
    ∀ p (a : «namespace» α β γ) m q, nsLookupMod a p = some m →
        nsLookupMod m q = nsLookupMod a (p ++ q) := by
  intro p
  induction p with
  | nil => simp [nsLookupMod]; grind
  | cons x p ih =>
    intro a m q h
    rw [nsLookupMod_cons] at h
    rw [List.cons_append,nsLookupMod_cons]
    cases he : nsLookupMod a [x] <;> simp [he] at h
    exact ih _ _ _ h

/- HOL4: ∀p. rename_id (FOLDR Long id p) = FOLDR Long (rename_id id) p -/
theorem rename_id_FOLDR_Long {α : Type} :
    ∀ (id : «namespace».id α varN),
      ∀ p, rename_id (FOLDR Long id p) = FOLDR Long (rename_id id) p := by
  intro i p
  induction p <;> simp_all [FOLDR,rename_id]

/- HOL4: ∀p id id0. FOLDR Long id p = rename_id id0 ⇒ ∃id1. id = rename_id id1 -/
theorem FOLDR_Long_eq_rename_id {α : Type} :
    ∀ p (id : «namespace».id α varN) id0, FOLDR Long id p = rename_id id0 → ∃ id1, id = rename_id id1 := by
  intro p
  induction p with
  | nil => exact fun i j h => ⟨j,h⟩
  | cons x p ih =>
    intro i j h
    cases j <;> simp [FOLDR,rename_id] at h
    exact ih _ _ h.2

/- HOL4: ns_rel R X a1 a2 ∧ (∀x. x ∈ X ⇒ ∃n. x = Short n) ∧
  nsOpen p a1 = SOME m1 ⇒
  ∃m2. nsOpen p a2 = SOME m2 ∧ ns_rel R {} m1 m2 -/
theorem ns_rel_nsOpen {α β : Type} :
    ∀ (R : α → β → Prop) X a1 a2 p m1,
      ns_rel R X a1 a2 ∧ (∀ x, x ∈ X → ∃ n, x = Short n) ∧
      nsOpen p a1 = some m1 →
      ∃ m2, nsOpen p a2 = some m2 ∧ ns_rel R EMPTY m1 m2 := by
  rintro R X a b p c ⟨⟨hr,hm,hb⟩,hx,h⟩
  unfold nsOpen at h ⊢
  split at h <;> try contradiction
  rename_i hp
  rw [if_neg hp]
  cases e : nsLookupMod b p with
  | none => exact False.elim (by rw [(hm p).mpr e] at h; contradiction)
  | some d =>
    refine ⟨d,rfl,?_,?_,?_⟩
    · intro i
      rw [nsLookupMod_SOME_nsLookup p a c i h,nsLookupMod_SOME_nsLookup p b d _ e,
        ← rename_id_FOLDR_Long]
      exact hr _
    · intro q
      rw [nsLookupMod_SOME_nsLookupMod p a c q h,nsLookupMod_SOME_nsLookupMod p b d q e]
      exact hm _
    · intro i y hy
      rw [nsLookupMod_SOME_nsLookup p b d _ e] at hy
      rcases hb _ _ hy with ⟨j,hj⟩ | g
      · exact .inl (FOLDR_Long_eq_rename_id _ _ _ hj)
      · obtain ⟨n,hn⟩ := hx _ g
        cases p <;> simp_all [NULL,FOLDR]

/- HOL4: ∀l. (∀f. MEM f (MAP (λ(f,x,e). f) l) ⇒
           R (Recclosure env1 funs f) (Recclosure env2 funs2 (rename f))) ∧
      ns_rel R X a1 a2 ⇒
      ns_rel R X
        (FOLDR (λ(f,x,e) env'. nsBind f (Recclosure env1 funs f) env') a1 l)
        (FOLDR (λ(f,x,e) env'. nsBind f (Recclosure env2 funs2 f) env') a2
           (compile_funs l)) -/
theorem ns_rel_FOLDR_rec :
    ∀ R env1 funs env2 funs2 X a1 a2,
      ∀ l, (∀ f, MEM f (MAP (fun (f,x,e) => f) l) →
               R (Recclosure env1 funs f) (Recclosure env2 funs2 (rename f))) ∧
          ns_rel R X a1 a2 →
          ns_rel R X
            (FOLDR (fun (f,x,e) env' => nsBind f (Recclosure env1 funs f) env') a1 l)
            (FOLDR (fun (f,x,e) env' => nsBind f (Recclosure env2 funs2 f) env') a2
               (compile_funs l)) := by
  intro R e f d g X a b l
  induction l with
  | nil => exact fun h => h.2
  | cons z l ih =>
    rcases z with ⟨n,x,u⟩
    rintro ⟨hr,h⟩
    apply ns_rel_nsBind
    exact ⟨hr _ (by simp [MAP,MEM]),ih ⟨fun v hv => hr _ (by simp [MAP,MEM] at *; exact Or.inr hv),h⟩⟩

/- HOL4: (∀f. MEM f (MAP (λ(f,x,e). f) funs) ⇒
       R (Recclosure env1 funs f)
         (Recclosure env2 (compile_funs funs) (rename f))) ∧
  ns_rel R X a1 a2 ⇒
  ns_rel R X (build_rec_env funs env1 a1)
             (build_rec_env (compile_funs funs) env2 a2) -/
theorem ns_rel_build_rec_env :
    ∀ R env1 funs env2 X a1 a2,
      (∀ f, MEM f (MAP (fun (f,x,e) => f) funs) →
           R (Recclosure env1 funs f)
             (Recclosure env2 (compile_funs funs) (rename f))) ∧
      ns_rel R X a1 a2 →
      ns_rel R X (build_rec_env funs env1 a1)
                 (build_rec_env (compile_funs funs) env2 a2) := by
  intro R a fs b X x y
  exact ns_rel_FOLDR_rec R a fs b (compile_funs fs) X x y fs

/- HOL4: (v_rel fr pe (Conv opt vs) v ⇔ ∃ys. v = Conv opt ys ∧ LIST_REL (v_rel fr pe) vs ys) ∧
  (v_rel fr pe (Closure env n x) v ⇔ ∃env2. v = Closure env2 (rename n) (compile_exp x) ∧ env_rel fr pe env env2) ∧
  (v_rel fr pe (Recclosure env f n) v ⇔ ∃env2. v = Recclosure env2 (compile_funs f) (rename n) ∧ env_rel fr pe env env2) ∧
  (v_rel fr pe (Vectorv vs) v ⇔ ∃ys. v = Vectorv ys ∧ LIST_REL (v_rel fr pe) vs ys) ∧
  (v_rel fr pe (Litv lit) v ⇔ v = Litv lit) ∧
  (v_rel fr pe (Loc b loc) v ⇔ ∃l2. v = Loc b l2 ∧ FLOOKUP fr loc = SOME l2) ∧
  (v_rel fr pe (Env env ns) v ⇔ ∃env2. v = Env env2 ns ∧ env_rel fr pe env env2) -/
end source_eval_initProof

namespace Aux.M8PartB
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open source_eval_initProof

theorem listMono {α β : Type} {R S : α → β → Prop} (f : ∀ x y, R x y → S x y)
    {xs ys} (h : LIST_REL R xs ys) : LIST_REL S xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim h
    | cons y ys => exact ⟨f _ _ h.1, ih h.2⟩

theorem baseClosed (fr pe) : closed_rel fr pe (v_rel fr pe) (env_rel fr pe) := by
  refine ⟨fun l R E c => c.1 l, ?_, ?_, fun b i j h R E c => c.2.2.2.1 b i j h,
    ?_, ?_, ?_, ?_⟩
  · exact fun a xs ys h R E c => c.2.1 a xs ys (listMono (fun _ _ p => p R E c) h)
  · exact fun xs ys h R E c => c.2.2.1 xs ys (listMono (fun _ _ p => p R E c) h)
  · exact fun a b n e h R E c => c.2.2.2.2.1 a b n e (h R E c)
  · exact fun a b fs n h R E c => c.2.2.2.2.2.1 a b fs n (h R E c)
  · exact fun a b i h R E c => c.2.2.2.2.2.2.1 a b i (h R E c)
  · rintro a b ⟨ha,hb,hc⟩ R E c
    exact c.2.2.2.2.2.2.2 a b ⟨ha, ns_rel_mono _ _ _ _ _ (fun _ _ p => p R E c) hb,hc⟩

def shape (fr : Fr) (pe : EnvV) (x y : v) : Prop :=
  match x with
  | Litv l => y = Litv l
  | Conv c xs => ∃ ys, y = Conv c ys ∧ LIST_REL (v_rel fr pe) xs ys
  | Vectorv xs => ∃ ys, y = Vectorv ys ∧ LIST_REL (v_rel fr pe) xs ys
  | Loc b i => ∃ j, y = Loc b j ∧ FLOOKUP fr i = some j
  | Closure a n e => ∃ b, y = Closure b (rename n) (compile_exp e) ∧ env_rel fr pe a b
  | Recclosure a fs n => ∃ b, y = Recclosure b (compile_funs fs) (rename n) ∧ env_rel fr pe a b
  | Env a i => ∃ b, y = Env b i ∧ env_rel fr pe a b

theorem valueShape (fr pe x y) : v_rel fr pe x y ↔ shape fr pe x y := by
  obtain ⟨lit,con,vec,loc,cl,reccl,en,env⟩ := baseClosed fr pe
  have back : ∀ a b, shape fr pe a b → v_rel fr pe a b := by
    intro a b h
    cases a <;> simp only [shape] at h
    all_goals first | (subst b; apply lit) | (obtain ⟨_,rfl,p⟩ := h; first
      | exact con _ _ _ p | exact vec _ _ p | exact loc _ _ _ p
      | exact cl _ _ _ _ p | exact reccl _ _ _ _ p | exact en _ _ _ p)
  refine ⟨fun h => h (shape fr pe) (env_rel fr pe) ?_,back x y⟩
  refine ⟨fun _ => rfl, fun _ _ ys p => ⟨ys,rfl,listMono back p⟩,
    fun _ ys p => ⟨ys,rfl,listMono back p⟩, fun _ _ j p => ⟨j,rfl,p⟩,
    fun _ b _ _ p => ⟨b,rfl,p⟩, fun _ b _ _ p => ⟨b,rfl,p⟩, fun _ b _ p => ⟨b,rfl,p⟩,?_⟩
  rintro a b ⟨ha,hb,hc⟩
  exact env a b ⟨ha,ns_rel_mono _ _ _ _ _ back hb,hc⟩

end Aux.M8PartB

namespace source_eval_initProof
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps
open Aux.M8PartB

theorem v_rel_def :
    ∀ fr pe opt vs v env n x f lit b loc ns,
      (v_rel fr pe (Conv opt vs) v ↔ ∃ ys, v = Conv opt ys ∧ LIST_REL (v_rel fr pe) vs ys) ∧
      (v_rel fr pe (Closure env n x) v ↔ ∃ env2, v = Closure env2 (rename n) (compile_exp x) ∧ env_rel fr pe env env2) ∧
      (v_rel fr pe (Recclosure env f n) v ↔ ∃ env2, v = Recclosure env2 (compile_funs f) (rename n) ∧ env_rel fr pe env env2) ∧
      (v_rel fr pe (Vectorv vs) v ↔ ∃ ys, v = Vectorv ys ∧ LIST_REL (v_rel fr pe) vs ys) ∧
      (v_rel fr pe (Litv lit) v ↔ v = Litv lit) ∧
      (v_rel fr pe (Loc b loc) v ↔ ∃ l2, v = Loc b l2 ∧ FLOOKUP fr loc = some l2) ∧
      (v_rel fr pe (Env env ns) v ↔ ∃ env2, v = Env env2 ns ∧ env_rel fr pe env env2) := by
  intros
  exact ⟨valueShape .., valueShape .., valueShape .., valueShape ..,
    valueShape .., valueShape .., valueShape ..⟩

/- HOL4: env_rel fr pe env1 env2 ⇔
  env2.c = env1.c ∧ ns_rel (v_rel fr pe) prelude_names env1.v env2.v ∧
  nsLookup env2.v (Short «$init») = SOME (Closure pe «x» init_body) ∧
  nsLookup env2.v (Short «$eval») = SOME (Closure pe «x» eval_body) -/
theorem env_rel_def :
    ∀ fr pe env1 env2,
      env_rel fr pe env1 env2 ↔
      env2.c = env1.c ∧ ns_rel (v_rel fr pe) prelude_names env1.v env2.v ∧
      nsLookup env2.v (Short (mlit "$init")) = some (Closure pe (mlit "x") init_body) ∧
      nsLookup env2.v (Short (mlit "$eval")) = some (Closure pe (mlit "x") eval_body) := by
  intro fr pe a b
  obtain ⟨lit,con,vec,loc,cl,reccl,en,env⟩ := baseClosed fr pe
  refine ⟨?_,env a b⟩
  let E := fun x y : EnvV => y.c = x.c ∧ ns_rel (v_rel fr pe) prelude_names x.v y.v ∧
    nsLookup y.v (Short (mlit "$init")) = some (Closure pe (mlit "x") init_body) ∧
    nsLookup y.v (Short (mlit "$eval")) = some (Closure pe (mlit "x") eval_body)
  intro h
  exact h _ E ⟨lit,con,vec,loc,fun x y n e p => cl x y n e (env x y p),
    fun x y fs n p => reccl x y fs n (env x y p),fun x y i p => en x y i (env x y p),
    fun _ _ p => p⟩

/- HOL4: (∀fr pe v1 v2. v_rel fr pe v1 v2 ⇒
     ∀fr'. fr ⊑ fr' ⇒ v_rel fr' pe v1 v2) ∧
  (∀fr pe env1 env2. env_rel fr pe env1 env2 ⇒
     ∀fr'. fr ⊑ fr' ⇒ env_rel fr' pe env1 env2) -/
theorem v_rel_SUBMAP :
    (∀ fr pe v1 v2, v_rel fr pe v1 v2 →
         ∀ fr', SUBMAP fr fr' → v_rel fr' pe v1 v2) ∧
      (∀ fr pe env1 env2, env_rel fr pe env1 env2 →
         ∀ fr', SUBMAP fr fr' → env_rel fr' pe env1 env2) := by
  have mono (fr pe fr') (h : SUBMAP fr fr') (R E) (hc : closed_rel fr' pe R E) :
      closed_rel fr pe R E := by
    obtain ⟨a,b,c,d,e,f,g,k⟩ := hc
    refine ⟨a,b,c,?_,e,f,g,k⟩
    intro v i j hi
    apply d
    unfold FLOOKUP at *
    specialize h i (by simp [FDOM,hi])
    cases hj : fr'.look i <;> simp_all [FAPPLY,FDOM]
  exact ⟨fun fr pe x y hv fr' h R E hc => hv R E (mono fr pe fr' h R E hc),
         fun fr pe x y hv fr' h R E hc => hv R E (mono fr pe fr' h R E hc)⟩

/- HOL4: (∀fr1 pe v1 v2. v_rel fr1 pe v1 v2 ⇒
     ∀fr w. fr ⊑ fr1 ∧ v_rel fr pe v1 w ⇒ v_rel fr pe v1 v2) ∧
  (∀fr1 pe env1 env2. env_rel fr1 pe env1 env2 ⇒
     ∀fr env3. fr ⊑ fr1 ∧ env_rel fr pe env1 env3 ⇒ env_rel fr pe env1 env2) -/
theorem v_rel_restrict :
    (∀ fr1 pe v1 v2, v_rel fr1 pe v1 v2 →
         ∀ fr w, SUBMAP fr fr1 ∧ v_rel fr pe v1 w → v_rel fr pe v1 v2) ∧
      (∀ fr1 pe env1 env2, env_rel fr1 pe env1 env2 →
         ∀ fr env3, SUBMAP fr fr1 ∧ env_rel fr pe env1 env3 → env_rel fr pe env1 env2) := by
  have restrict (fr1 pe) (fr : Fr) (hs : SUBMAP fr fr1) :
      closed_rel fr1 pe
        (fun x y => ∀ z, v_rel fr pe x z → v_rel fr pe x y)
        (fun a b => ∀ c, env_rel fr pe a c → env_rel fr pe a b) := by
    have lists {xs ys zs}
        (h : LIST_REL (fun x y => ∀ z, v_rel fr pe x z → v_rel fr pe x y) xs ys)
        (k : LIST_REL (v_rel fr pe) xs zs) : LIST_REL (v_rel fr pe) xs ys := by
      induction xs generalizing ys zs with
      | nil => cases ys <;> exact h
      | cons x xs ih =>
        cases ys <;> cases zs <;> try contradiction
        exact ⟨h.1 _ k.1,ih h.2 k.2⟩
    obtain ⟨lit,con,vec,loc,cl,reccl,en,env⟩ := baseClosed fr pe
    refine ⟨fun l _ _ => lit l, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c xs ys h z hz
      obtain ⟨zs,_,p⟩ := (valueShape _ _ _ _).mp hz
      exact con _ _ _ (lists h p)
    · intro xs ys h z hz
      obtain ⟨zs,_,p⟩ := (valueShape _ _ _ _).mp hz
      exact vec _ _ (lists h p)
    · intro b i j h z hz
      obtain ⟨k,_,p⟩ := (valueShape _ _ _ _).mp hz
      apply loc
      unfold FLOOKUP at *
      have e : k = j := by simpa [FAPPLY,p,h] using (hs i (by simp [FDOM,p])).2
      exact p.trans (congrArg some e)
    · intro a b n e h z hz
      obtain ⟨c,_,p⟩ := (valueShape _ _ _ _).mp hz
      exact cl _ _ _ _ (h c p)
    · intro a b fs n h z hz
      obtain ⟨c,_,p⟩ := (valueShape _ _ _ _).mp hz
      exact reccl _ _ _ _ (h c p)
    · intro a b i h z hz
      obtain ⟨c,_,p⟩ := (valueShape _ _ _ _).mp hz
      exact en _ _ _ (h c p)
    · rintro a b ⟨hc,⟨hv,hm,hd⟩,hp⟩ c h
      refine env a b ⟨hc,⟨?_,hm,hd⟩,hp⟩
      intro i
      have hw := ((env_rel_def _ _ _ _).mp h).2.1.1 i
      specialize hv i
      generalize nsLookup a.v i = x at hv hw ⊢
      generalize nsLookup b.v (rename_id i) = y at hv ⊢
      generalize nsLookup c.v (rename_id i) = z at hw
      cases x <;> cases y <;> cases z <;> simp only [OPTREL] at *
      all_goals first | contradiction | trivial | exact hv _ hw
  exact ⟨fun fr1 pe x y h fr z p => h _ _ (restrict fr1 pe fr p.1) z p.2,
    fun fr1 pe a b h fr c p => h _ _ (restrict fr1 pe fr p.1) c p.2⟩

/- HOL4: nenv_rel fr pe n1 n2 ∧ env_rel fr pe e1 e2 ⇒
  env_rel fr pe (extend_dec_env n1 e1) (extend_dec_env n2 e2) -/
theorem env_rel_extend_dec_env :
    ∀ fr pe n1 n2 e1 e2,
      nenv_rel fr pe n1 n2 ∧ env_rel fr pe e1 e2 →
      env_rel fr pe (extend_dec_env n1 e1) (extend_dec_env n2 e2) := by
  rintro fr pe a b x y ⟨⟨hc,hn⟩,h⟩
  rw [env_rel_def] at h ⊢
  obtain ⟨ht,hr,hi,he⟩ := h
  obtain ⟨u,w⟩ := ns_rel_nsAppend_prelude _ _ _ y.v hn
  exact ⟨by simp [extend_dec_env,hc,ht],ns_rel_nsAppend _ _ _ _ _ _ ⟨hn,hr⟩,u.trans hi,w.trans he⟩

/- HOL4: nenv_rel fr pe n1 n2 ∧ nenv_rel fr pe m1 m2 ⇒
  nenv_rel fr pe (extend_dec_env n1 m1) (extend_dec_env n2 m2) -/
theorem nenv_rel_extend_dec_env :
    ∀ fr pe n1 n2 m1 m2,
      nenv_rel fr pe n1 n2 ∧ nenv_rel fr pe m1 m2 →
      nenv_rel fr pe (extend_dec_env n1 m1) (extend_dec_env n2 m2) := by
  rintro fr pe a b x y ⟨⟨hc,hn⟩,ht,hr⟩
  exact ⟨by simp [extend_dec_env,hc,ht],ns_rel_nsAppend _ _ _ _ _ _ ⟨hn,hr⟩⟩

/- HOL4: env_rel fr pe e1 e2 ∧ v_rel fr pe x1 x2 ⇒
  env_rel fr pe (e1 with v := nsBind n x1 e1.v)
                (e2 with v := nsBind (rename n) x2 e2.v) -/
theorem env_rel_nsBind :
    ∀ fr pe e1 e2 x1 x2 n,
      env_rel fr pe e1 e2 ∧ v_rel fr pe x1 x2 →
      env_rel fr pe ({ e1 with v := nsBind n x1 e1.v })
                    ({ e2 with v := nsBind (rename n) x2 e2.v }) := by
  rintro fr pe a b x y n ⟨h,hr⟩
  rw [env_rel_def] at h ⊢
  obtain ⟨hc,hn,hi,he⟩ := h
  refine ⟨hc,ns_rel_nsBind _ _ _ _ _ _ _ ⟨hr,hn⟩,?_,?_⟩
  all_goals simp [nsBind_alist,nsLookup_nsAppend_Short,alist_to_ns,nsLookup,ALOOKUP,rename_not_prelude] at * <;> assumption

/- HOL4: env_rel fr pe e1 e2 ∧ v_rel fr pe x1 x2 ⇒
  env_rel fr pe (e1 with v := nsOptBind xo x1 e1.v)
                (e2 with v := nsOptBind (OPTION_MAP rename xo) x2 e2.v) -/
theorem env_rel_nsOptBind :
    ∀ fr pe e1 e2 x1 x2 xo,
      env_rel fr pe e1 e2 ∧ v_rel fr pe x1 x2 →
      env_rel fr pe ({ e1 with v := nsOptBind xo x1 e1.v })
                    ({ e2 with v := nsOptBind (OPTION_MAP rename xo) x2 e2.v }) := by
  rintro fr pe a b x y (_|n) h
  · exact h.1
  · exact env_rel_nsBind _ _ _ _ _ _ _ h

/- HOL4: env_rel fr pe e1 e2 ∧
  LIST_REL (λ(n1,x1) (n2,x2). n2 = rename n1 ∧ v_rel fr pe x1 x2) bs1 bs2 ⇒
  env_rel fr pe (e1 with v := nsAppend (alist_to_ns bs1) e1.v)
                (e2 with v := nsAppend (alist_to_ns bs2) e2.v) -/
theorem env_rel_alist_to_ns :
    ∀ fr pe e1 e2 bs1 bs2,
      env_rel fr pe e1 e2 ∧
      LIST_REL (fun (n1,x1) (n2,x2) => n2 = rename n1 ∧ v_rel fr pe x1 x2) bs1 bs2 →
      env_rel fr pe ({ e1 with v := nsAppend (alist_to_ns bs1) e1.v })
                    ({ e2 with v := nsAppend (alist_to_ns bs2) e2.v }) := by
  rintro fr pe a b x y ⟨h,hr⟩
  rw [env_rel_def] at h ⊢
  obtain ⟨ht,hv,hi,he⟩ := h
  have hn := ns_rel_alist_to_ns _ _ _ hr
  obtain ⟨u,w⟩ := ns_rel_nsAppend_prelude _ _ _ b.v hn
  exact ⟨ht,ns_rel_nsAppend _ _ _ _ _ _ ⟨hn,hv⟩,u.trans hi,w.trans he⟩

/- HOL4: nsLookup (build_rec_env (compile_funs funs) env base) (Short «$init») =
  nsLookup base (Short «$init») ∧
  nsLookup (build_rec_env (compile_funs funs) env base) (Short «$eval») =
  nsLookup base (Short «$eval») -/
theorem nsLookup_build_rec_env_prelude :
    ∀ funs env base,
      nsLookup (build_rec_env (compile_funs funs) env base) (Short (mlit "$init")) =
      nsLookup base (Short (mlit "$init")) ∧
      nsLookup (build_rec_env (compile_funs funs) env base) (Short (mlit "$eval")) =
      nsLookup base (Short (mlit "$eval")) := by
  intro fs env base
  unfold build_rec_env
  suffices ∀ l : List (varN × varN × exp), ∀ f : List (varN × varN × exp),
      nsLookup (FOLDR (fun (n,_,_) e => nsBind n (Recclosure env f n) e) base (compile_funs l)) (Short (mlit "$init")) = nsLookup base (Short (mlit "$init")) ∧
      nsLookup (FOLDR (fun (n,_,_) e => nsBind n (Recclosure env f n) e) base (compile_funs l)) (Short (mlit "$eval")) = nsLookup base (Short (mlit "$eval")) from this fs _
  intro l f
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons z l ih =>
    rcases z with ⟨n,x,e⟩
    simp [FOLDR,compile_funs,nsBind_alist,nsLookup_nsAppend_Short,alist_to_ns,nsLookup,ALOOKUP,rename_not_prelude] at *
    exact ih

/- HOL4: env_rel fr pe e1 e2 ∧ env_rel fr pe cl1 cl2 ⇒
  env_rel fr pe (e1 with v := build_rec_env funs cl1 e1.v)
                (e2 with v := build_rec_env (compile_funs funs) cl2 e2.v) -/
theorem env_rel_build_rec_env :
    ∀ fr pe e1 e2 cl1 cl2 funs,
      env_rel fr pe e1 e2 ∧ env_rel fr pe cl1 cl2 →
      env_rel fr pe ({ e1 with v := build_rec_env funs cl1 e1.v })
                    ({ e2 with v := build_rec_env (compile_funs funs) cl2 e2.v }) := by
  rintro fr pe a b x y fs ⟨h,hc⟩
  rw [env_rel_def] at h ⊢
  obtain ⟨ht,hr,hi,he⟩ := h
  obtain ⟨u,w⟩ := nsLookup_build_rec_env_prelude fs y b.v
  refine ⟨ht,ns_rel_build_rec_env _ _ _ _ _ _ _ ⟨?_,hr⟩,u.trans hi,w.trans he⟩
  intro f _ R E hR
  exact hR.2.2.2.2.2.1 _ _ _ _ (hc R E hR)

/- HOL4: env_rel fr pe cl1 cl2 ⇒
  nenv_rel fr pe <| v := build_rec_env funs cl1 nsEmpty; c := nsEmpty |>
                 <| v := build_rec_env (compile_funs funs) cl2 nsEmpty;
                    c := nsEmpty |> -/
theorem nenv_rel_build_rec_env :
    ∀ fr pe cl1 cl2 funs,
      env_rel fr pe cl1 cl2 →
      nenv_rel fr pe { v := build_rec_env funs cl1 nsEmpty, c := nsEmpty }
                     { v := build_rec_env (compile_funs funs) cl2 nsEmpty,
                        c := nsEmpty } := by
  intro fr pe a b fs hc
  refine ⟨rfl,ns_rel_build_rec_env _ _ _ _ _ _ _ ⟨?_,ns_rel_alist_to_ns _ [] [] trivial⟩⟩
  intro f _ R E hR
  exact hR.2.2.2.2.2.1 _ _ _ _ (hc R E hR)

/- HOL4: LIST_REL (λ(n1,x1) (n2,x2). n2 = rename n1 ∧ v_rel fr pe x1 x2) bs1 bs2 ⇒
  nenv_rel fr pe <| v := alist_to_ns bs1; c := c |>
                 <| v := alist_to_ns bs2; c := c |> -/
theorem nenv_rel_alist_to_ns :
    ∀ fr pe bs1 bs2 c,
      LIST_REL (fun (n1,x1) (n2,x2) => n2 = rename n1 ∧ v_rel fr pe x1 x2) bs1 bs2 →
      nenv_rel fr pe { v := alist_to_ns bs1, c := c }
                     { v := alist_to_ns bs2, c := c } := by
  intro fr pe a b c h
  exact ⟨rfl,ns_rel_alist_to_ns _ _ _ h⟩

/- HOL4: nenv_rel fr pe <| v := nsEmpty; c := c |> <| v := nsEmpty; c := c |> -/
theorem nenv_rel_nsEmpty :
    ∀ fr pe c,
      nenv_rel fr pe { v := nsEmpty, c := c } { v := nsEmpty, c := c } := by
  intro fr pe c
  exact nenv_rel_alist_to_ns fr pe [] [] c trivial

/- HOL4: v_rel fr pe x1 x2 ⇒
  nenv_rel fr pe <| v := nsSing n x1; c := nsEmpty |>
                 <| v := nsSing (rename n) x2; c := nsEmpty |> -/
theorem nenv_rel_nsSing :
    ∀ fr pe n x1 x2,
      v_rel fr pe x1 x2 →
      nenv_rel fr pe { v := nsSing n x1, c := nsEmpty }
                     { v := nsSing (rename n) x2, c := nsEmpty } := by
  intro fr pe n x y h
  exact nenv_rel_alist_to_ns fr pe [(n,x)] [(rename n,y)] nsEmpty ⟨⟨rfl,h⟩,trivial⟩

/- HOL4: nenv_rel fr pe n1 n2 ⇒
  nenv_rel fr pe <| v := nsLift mn n1.v; c := nsLift mn n1.c |>
                 <| v := nsLift mn n2.v; c := nsLift mn n2.c |> -/
theorem nenv_rel_nsLift :
    ∀ fr pe n1 n2 mn,
      nenv_rel fr pe n1 n2 →
      nenv_rel fr pe { v := nsLift mn n1.v, c := nsLift mn n1.c }
                     { v := nsLift mn n2.v, c := nsLift mn n2.c } := by
  rintro fr pe a b m ⟨h,r⟩
  exact ⟨by simp [h],ns_rel_nsLift _ _ _ _ r⟩

/- HOL4: env_rel fr pe e1 e2 ∧ open_dec_env path e1 = SOME o1 ⇒
  ∃o2. open_dec_env path e2 = SOME o2 ∧ nenv_rel fr pe o1 o2 -/
theorem env_rel_open_dec_env :
    ∀ fr pe e1 e2 path o1,
      env_rel fr pe e1 e2 ∧ open_dec_env path e1 = some o1 →
      ∃ o2, open_dec_env path e2 = some o2 ∧ nenv_rel fr pe o1 o2 := by
  rintro fr pe a b p o ⟨h,e⟩
  obtain ⟨hc,hr,_⟩ := (env_rel_def _ _ _ _).mp h
  unfold open_dec_env at e ⊢
  split at e <;> try contradiction
  rename_i v hv
  have short : ∀ x : IdN, x ∈ prelude_names → ∃ n, x = Short n := by
    rintro x (rfl | rfl | h) <;> first | exact ⟨_,rfl⟩ | contradiction
  obtain ⟨w,hw,hm⟩ := ns_rel_nsOpen _ _ _ _ _ _ ⟨hr,short,hv⟩
  rw [hw,hc]
  split at e <;> try contradiction
  rename_i c he
  cases e
  exact ⟨⟨w,c⟩,by simp [he],rfl,hm⟩

/- HOL4: nenv_rel fr pe n1 n2 ∧ fr ⊑ fr' ⇒ nenv_rel fr' pe n1 n2 -/
theorem nenv_rel_SUBMAP :
    ∀ fr pe n1 n2 fr',
      nenv_rel fr pe n1 n2 ∧ SUBMAP fr fr' → nenv_rel fr' pe n1 n2 := by
  rintro fr pe a b fr' ⟨⟨hc,hr⟩,h⟩
  exact ⟨hc,ns_rel_mono _ _ _ _ _ (fun _ _ hv => v_rel_SUBMAP.1 _ _ _ _ hv _ h) hr⟩

/- HOL4: env_rel fr pe e1 e2 ∧ fr ⊑ fr' ⇒ env_rel fr' pe e1 e2 -/
theorem env_rel_SUBMAP :
    ∀ fr pe e1 e2 fr',
      env_rel fr pe e1 e2 ∧ SUBMAP fr fr' → env_rel fr' pe e1 e2 := by
  rintro fr pe a b fr' ⟨hr,h⟩
  exact v_rel_SUBMAP.2 _ _ _ _ hr _ h

/- HOL4: ref_rel P x y ∧ (∀a b. P a b ⇒ Q a b) ⇒ ref_rel Q x y -/
theorem ref_rel_mono {α β : Type} :
    ∀ (P : α → β → Prop) Q x y,
      ref_rel P x y ∧ (∀ a b, P a b → Q a b) → ref_rel Q x y := by
  rintro P Q x y ⟨hr,h⟩
  have aux (xs ys) (r : LIST_REL P xs ys) : LIST_REL Q xs ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> exact r
    | cons x xs ih =>
      cases ys with
      | nil => exact False.elim r
      | cons y ys => exact ⟨h _ _ r.1,ih _ r.2⟩
  cases x <;> cases y <;> simp [ref_rel] at * <;> grind

/- HOL4: res_rel f g (Rerr (Rabort a)) r ⇔ r = Rerr (Rabort a) -/
theorem res_rel_abort {α β γ δ : Type} :
    ∀ (f : α → β → Prop) (g : γ → δ → Prop) a r,
      res_rel f g (Rerr (Rabort a)) r ↔ r = Rerr (Rabort a) := by
  rintro f g a (x | (y | b)) <;> simp [res_rel,eq_comm]

/- HOL4: res_rel f g (Rval x) r ⇔ ∃y. r = Rval y ∧ f x y -/
theorem res_rel_Rval {α β γ δ : Type} :
    ∀ (f : α → β → Prop) (g : γ → δ → Prop) x r,
      res_rel f g (Rval x) r ↔ ∃ y, r = Rval y ∧ f x y := by
  rintro f g a (x | (y | b)) <;> simp [res_rel]

/- HOL4: res_rel f g (Rerr (Rraise x)) r ⇔ ∃y. r = Rerr (Rraise y) ∧ g x y -/
theorem res_rel_Rraise {α β γ δ : Type} :
    ∀ (f : α → β → Prop) (g : γ → δ → Prop) x r,
      res_rel f g (Rerr (Rraise x)) r ↔ ∃ y, r = Rerr (Rraise y) ∧ g x y := by
  rintro f g a (x | (y | b)) <;> simp [res_rel]

/- HOL4: LIST_REL (v_rel fr pe) xs ys ∧ fr ⊑ fr' ⇒ LIST_REL (v_rel fr' pe) xs ys -/
theorem LIST_REL_v_rel_SUBMAP :
    ∀ fr pe xs ys fr',
      LIST_REL (v_rel fr pe) xs ys ∧ SUBMAP fr fr' → LIST_REL (v_rel fr' pe) xs ys := by
  rintro fr pe xs ys fr' ⟨hr,h⟩
  induction xs generalizing ys with
  | nil => cases ys <;> exact hr
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim hr
    | cons y ys => exact ⟨v_rel_SUBMAP.1 _ _ _ _ hr.1 _ h,ih _ hr.2⟩

/- HOL4: v_rel fr pe v w ⇒ (v = Boolv b ⇔ w = Boolv b) -/
theorem v_rel_Boolv :
    ∀ fr pe v w b,
      v_rel fr pe v w → (v = Boolv b ↔ w = Boolv b) := by
  intro fr pe x y b h
  rw [valueShape] at h
  unfold Boolv
  split <;> cases x <;> simp only [shape] at h
  all_goals first | subst y | obtain ⟨_,rfl,hr⟩ := h
  all_goals simp
  all_goals
    rename_i xs ys
    cases xs <;> cases ys <;> simp_all [LIST_REL]

/- HOL4: (∀v. data_v v ⇒ ∀w. v_rel fr pe v w ⇔ w = v) ∧
  (∀vs. data_v_list vs ⇒ ∀ws. LIST_REL (v_rel fr pe) vs ws ⇔ ws = vs) -/
theorem data_v_v_rel :
    ∀ fr pe,
      (∀ v, data_v v → ∀ w, v_rel fr pe v w ↔ w = v) ∧
      (∀ vs, data_v_list vs → ∀ ws, LIST_REL (v_rel fr pe) vs ws ↔ ws = vs) := by
  intro fr pe
  have vs (xs : List v) (h : data_v_list xs)
      (ih : ∀ x ∈ xs, data_v x → ∀ y, v_rel fr pe x y ↔ y = x) :
      ∀ ys, LIST_REL (v_rel fr pe) xs ys ↔ ys = xs := by
    induction xs with
    | nil => intro ys; cases ys <;> simp [LIST_REL]
    | cons a xs rec =>
      intro ys
      cases ys with
      | nil => simp [LIST_REL]
      | cons b ys =>
        simp only [LIST_REL,List.cons.injEq, ih a (by simp) h.1,
          rec h.2 (fun x hx => ih x (by simp [hx]))]
  have vals (x : v) : data_v x → ∀ y, v_rel fr pe x y ↔ y = x := by
    induction x using (_root_.measure (fun a : v => sizeOf a)).wf.induction with
    | h x ih =>
      intro hx y
      rw [valueShape]
      cases x <;> simp only [shape,data_v] at hx ⊢ <;> try contradiction
      all_goals
        rename_i xs
        have e := vs xs hx (fun a ha => ih a (by
          change sizeOf a < sizeOf _
          exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem ha) (by simp <;> omega)))
        simp [e]
  exact ⟨vals,fun xs h => vs xs h (fun x _ => vals x)⟩

/- HOL4: ∀vs. data_v_list vs = EVERY data_v vs -/
theorem data_v_list_EVERY :
    ∀ vs, data_v_list vs = EVERY data_v vs := by
  intro xs
  induction xs <;> simp_all [EVERY,data_v_list]

/- HOL4: data_v (Litv l) ∧
  (data_v (Conv t vs) ⇔ EVERY data_v vs) ∧
  (data_v (Vectorv vs) ⇔ EVERY data_v vs) ∧
  ¬data_v (Loc b n) ∧ ¬data_v (Closure env x e) ∧
  ¬data_v (Recclosure env funs f) ∧ ¬data_v (Env env id) -/
theorem data_v_simps :
    ∀ l t vs b n env x e funs f id,
      data_v (Litv l) ∧
      (data_v (Conv t vs) ↔ EVERY data_v vs) ∧
      (data_v (Vectorv vs) ↔ EVERY data_v vs) ∧
      ¬data_v (Loc b n) ∧ ¬data_v (Closure env x e) ∧
      ¬data_v (Recclosure env funs f) ∧ ¬data_v (Env env id) := by
  intros
  simp [data_v,data_v_list_EVERY]

/- HOL4: ∀v xs. v_to_list v = SOME xs ∧ EVERY data_v xs ⇒ data_v v -/
theorem v_to_list_data_v :
    ∀ v xs, v_to_list v = some xs ∧ EVERY data_v xs → data_v v := by
  intro x
  induction x using v_to_list.induct <;> rintro xs ⟨h,hx⟩ <;>
    rw [v_to_list] at h <;> first | assumption | contradiction | simp_all
  · trivial
  · rename_i e ih
    subst xs
    exact ⟨hx.1,ih hx.2,trivial⟩

/- HOL4: ∀xs ws. maybe_all_list (MAP v_to_word64 xs) = SOME ws ⇒ EVERY data_v xs -/
theorem maybe_all_list_v_to_word64 :
    ∀ xs ws, maybe_all_list (MAP v_to_word64 xs) = some ws → EVERY data_v xs := by
  intro xs
  induction xs with
  | nil => exact fun _ _ => trivial
  | cons a xs ih =>
    intro ws h
    simp only [MAP,List.map_cons,v_to_word64] at h
    split at h <;> try contradiction
    rw [maybe_all_list] at h
    split at h <;> try contradiction
    rename_i e
    exact ⟨trivial,ih _ e⟩

/- HOL4: v_to_word64_list v = SOME ws ⇒ data_v v -/
theorem v_to_word64_list_data_v :
    ∀ v ws,
      v_to_word64_list v = some ws → data_v v := by
  intro x ws h
  unfold v_to_word64_list at h
  split at h <;> try contradiction
  exact v_to_list_data_v _ _ ⟨by assumption,maybe_all_list_v_to_word64 _ _ h⟩

/- HOL4: (∀v1 w1 v2 w2.
     v_rel fr pe v1 v2 ∧ v_rel fr pe w1 w2 ∧
     (∀n1 n2 m. FLOOKUP fr n1 = SOME m ∧ FLOOKUP fr n2 = SOME m ⇒ n1 = n2) ⇒
     do_eq v1 w1 = do_eq v2 w2) ∧
  (∀vs1 ws1 vs2 ws2.
     LIST_REL (v_rel fr pe) vs1 vs2 ∧ LIST_REL (v_rel fr pe) ws1 ws2 ∧
     (∀n1 n2 m. FLOOKUP fr n1 = SOME m ∧ FLOOKUP fr n2 = SOME m ⇒ n1 = n2) ⇒
     do_eq_list vs1 ws1 = do_eq_list vs2 ws2) -/
theorem do_eq_rel :
    ∀ fr pe,
      (∀ v1 w1 v2 w2,
         v_rel fr pe v1 v2 ∧ v_rel fr pe w1 w2 ∧
         (∀ n1 n2 m, FLOOKUP fr n1 = some m ∧ FLOOKUP fr n2 = some m → n1 = n2) →
         do_eq v1 w1 = do_eq v2 w2) ∧
      (∀ vs1 ws1 vs2 ws2,
         LIST_REL (v_rel fr pe) vs1 vs2 ∧ LIST_REL (v_rel fr pe) ws1 ws2 ∧
         (∀ n1 n2 m, FLOOKUP fr n1 = some m ∧ FLOOKUP fr n2 = some m → n1 = n2) →
         do_eq_list vs1 ws1 = do_eq_list vs2 ws2) := by
  intro fr pe
  have len {xs ys} (p : LIST_REL (v_rel fr pe) xs ys) :
      LENGTH xs = LENGTH ys ∧ NULL xs = NULL ys := by
    induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH,NULL]
    rename_i ih
    exact (ih p.2).1
  have lists {xs ys us ws} (hx : LIST_REL (v_rel fr pe) xs us)
      (hy : LIST_REL (v_rel fr pe) ys ws)
      (ih : ∀ x ∈ xs, ∀ y u w, v_rel fr pe x u → v_rel fr pe y w →
        do_eq x y = do_eq u w) :
      do_eq_list xs ys = do_eq_list us ws := by
    induction xs generalizing us ys ws with
    | nil => cases us <;> cases ys <;> cases ws <;> first | contradiction | rfl
    | cons x xs rec =>
      cases us <;> cases ys <;> cases ws <;> first | contradiction | rfl |
        (rw [do_eq_list,do_eq_list,ih x (by simp) _ _ _ hx.1 hy.1,
          rec hx.2 hy.2 (fun a ha => ih a (by simp [ha]))])
  have vals (inj : ∀ i j m, FLOOKUP fr i = some m ∧ FLOOKUP fr j = some m → i = j)
      (x : v) : ∀ y u w, v_rel fr pe x u → v_rel fr pe y w → do_eq x y = do_eq u w := by
    induction x using (_root_.measure (fun a : v => sizeOf a)).wf.induction with
    | h x ih =>
      intro y u w hx hy
      rw [valueShape] at hx hy
      cases x <;> cases y <;> simp only [shape] at hx hy
      all_goals first | subst u | obtain ⟨_,rfl,p⟩ := hx
      all_goals first | subst w | obtain ⟨_,rfl,q⟩ := hy
      all_goals try rfl
      case Loc.Loc =>
        rename_i _ i _ j k l
        have eq : (i = j) = (k = l) := by
          apply propext
          constructor
          · rintro rfl
            exact Option.some.inj (p.symm.trans q)
          · rintro rfl
            exact inj _ _ _ ⟨p,q⟩
        simp only [do_eq,eq]
      all_goals
        have h := lists p q (fun a ha => ih a (by
          change sizeOf a < sizeOf _
          exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem ha) (by simp <;> omega)))
        simp only [do_eq,(len p).1,(len p).2,(len q).1,(len q).2,h]
  exact ⟨fun x y u w h => vals h.2.2 x y u w h.1 h.2.1,
    fun xs ys us ws h => lists h.1 h.2.1 (fun a _ => vals h.2.2 a)⟩

/- HOL4: (∀v1 w1 v2 w2.
     v_rel fr pe v1 v2 ∧ v_rel fr pe w1 w2 ∧
     (∀n1 n2 m. FLOOKUP fr n1 = SOME m ∧ FLOOKUP fr n2 = SOME m ⇒ n1 = n2) ⇒
     do_compare v1 w1 = do_compare v2 w2) ∧
  (∀vs1 ws1 vs2 ws2.
     LIST_REL (v_rel fr pe) vs1 vs2 ∧ LIST_REL (v_rel fr pe) ws1 ws2 ∧
     (∀n1 n2 m. FLOOKUP fr n1 = SOME m ∧ FLOOKUP fr n2 = SOME m ⇒ n1 = n2) ⇒
     do_compare_list vs1 ws1 = do_compare_list vs2 ws2) -/
theorem do_compare_rel :
    ∀ fr pe,
      (∀ v1 w1 v2 w2,
         v_rel fr pe v1 v2 ∧ v_rel fr pe w1 w2 ∧
         (∀ n1 n2 m, FLOOKUP fr n1 = some m ∧ FLOOKUP fr n2 = some m → n1 = n2) →
         do_compare v1 w1 = do_compare v2 w2) ∧
      (∀ vs1 ws1 vs2 ws2,
         LIST_REL (v_rel fr pe) vs1 vs2 ∧ LIST_REL (v_rel fr pe) ws1 ws2 ∧
         (∀ n1 n2 m, FLOOKUP fr n1 = some m ∧ FLOOKUP fr n2 = some m → n1 = n2) →
         do_compare_list vs1 ws1 = do_compare_list vs2 ws2) := by
  intro fr pe
  have len {xs ys} (p : LIST_REL (v_rel fr pe) xs ys) :
      LENGTH xs = LENGTH ys ∧ NULL xs = NULL ys := by
    induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH,NULL]
    rename_i ih
    exact (ih p.2).1
  have lists {xs ys us ws} (hx : LIST_REL (v_rel fr pe) xs us)
      (hy : LIST_REL (v_rel fr pe) ys ws)
      (ih : ∀ x ∈ xs, ∀ y u w, v_rel fr pe x u → v_rel fr pe y w →
        do_compare x y = do_compare u w) :
      do_compare_list xs ys = do_compare_list us ws := by
    induction xs generalizing us ys ws with
    | nil => cases us <;> cases ys <;> cases ws <;> first | contradiction | rfl
    | cons x xs rec =>
      cases us <;> cases ys <;> cases ws <;> first | contradiction | rfl |
        (rw [do_compare_list,do_compare_list,ih x (by simp) _ _ _ hx.1 hy.1,
          rec hx.2 hy.2 (fun a ha => ih a (by simp [ha]))])
  have vals (inj : ∀ i j m, FLOOKUP fr i = some m ∧ FLOOKUP fr j = some m → i = j)
      (x : v) : ∀ y u w, v_rel fr pe x u → v_rel fr pe y w → do_compare x y = do_compare u w := by
    induction x using (_root_.measure (fun a : v => sizeOf a)).wf.induction with
    | h x ih =>
      intro y u w hx hy
      rw [valueShape] at hx hy
      cases x <;> cases y <;> simp only [shape] at hx hy
      all_goals first | subst u | obtain ⟨_,rfl,p⟩ := hx
      all_goals first | subst w | obtain ⟨_,rfl,q⟩ := hy
      all_goals try rfl
      case Loc.Loc =>
        rename_i _ i _ j k l
        have eq : (i = j) = (k = l) := by
          apply propext
          constructor
          · rintro rfl
            exact Option.some.inj (p.symm.trans q)
          · rintro rfl
            exact inj _ _ _ ⟨p,q⟩
        simp only [do_compare,eq]
      all_goals
        have h := lists p q (fun a ha => ih a (by
          change sizeOf a < sizeOf _
          exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem ha) (by simp <;> omega)))
        simp only [do_compare,(len p).1,(len p).2,(len q).1,(len q).2,h]
  exact ⟨fun x y u w h => vals h.2.2 x y u w h.1 h.2.1,
    fun xs ys us ws h => lists h.1 h.2.1 (fun a _ => vals h.2.2 a)⟩

/- HOL4: refs_rel fr pe refs1 refs2 ∧ FLOOKUP fr n = SOME m ∧
  store_lookup n refs1 = SOME x ⇒
  ∃y. store_lookup m refs2 = SOME y ∧ ref_rel (v_rel fr pe) x y -/
theorem refs_rel_store_lookup :
    ∀ fr pe refs1 refs2 n m x,
      refs_rel fr pe refs1 refs2 ∧ FLOOKUP fr n = some m ∧
      store_lookup n refs1 = some x →
      ∃ y, store_lookup m refs2 = some y ∧ ref_rel (v_rel fr pe) x y := by
  rintro fr pe a b n m x ⟨⟨_,hr,_⟩,h,he⟩
  unfold store_lookup at *
  split at he
  · rename_i hn
    obtain ⟨k,hk,hl,hv⟩ := hr n hn
    have hkm := Option.some.inj (hk.symm.trans h)
    subst m
    cases Option.some.inj he
    exact ⟨_,if_pos hl,hv⟩
  · contradiction

/- HOL4: (∀envC refs1 p v1 bs1 refs2 v2 bs2.
     pmatch envC refs1 p v1 bs1 ≠ Match_type_error ∧
     refs_rel fr pe refs1 refs2 ∧ v_rel fr pe v1 v2 ∧
     LIST_REL (λ(n1,x1) (n2,x2). n2 = rename n1 ∧ v_rel fr pe x1 x2) bs1 bs2 ⇒
     case pmatch envC refs1 p v1 bs1 of
     | No_match => pmatch envC refs2 (compile_pat p) v2 bs2 = No_match
     | Match bs1' =>
         ∃bs2'. pmatch envC refs2 (compile_pat p) v2 bs2 = Match bs2' ∧
                LIST_REL (λ(n1,x1) (n2,x2). n2 = rename n1 ∧ v_rel fr pe x1 x2)
                  bs1' bs2'
     | Match_type_error => F) ∧
  (∀envC refs1 ps vs1 bs1 refs2 vs2 bs2.
     pmatch_list envC refs1 ps vs1 bs1 ≠ Match_type_error ∧
     refs_rel fr pe refs1 refs2 ∧ LIST_REL (v_rel fr pe) vs1 vs2 ∧
     LIST_REL (λ(n1,x1) (n2,x2). n2 = rename n1 ∧ v_rel fr pe x1 x2) bs1 bs2 ⇒
     case pmatch_list envC refs1 ps vs1 bs1 of
     | No_match =>
         pmatch_list envC refs2 (MAP compile_pat ps) vs2 bs2 = No_match
     | Match bs1' =>
         ∃bs2'. pmatch_list envC refs2 (MAP compile_pat ps) vs2 bs2 = Match bs2' ∧
                LIST_REL (λ(n1,x1) (n2,x2). n2 = rename n1 ∧ v_rel fr pe x1 x2)
                  bs1' bs2'
     | Match_type_error => F) -/
set_option maxHeartbeats 2000000 in
theorem pmatch_rel :
    ∀ fr pe,
      (∀ envC refs1 p v1 bs1 refs2 v2 bs2,
         pmatch envC refs1 p v1 bs1 ≠ Match_type_error ∧
         refs_rel fr pe refs1 refs2 ∧ v_rel fr pe v1 v2 ∧
         LIST_REL (fun (n1,x1) (n2,x2) => n2 = rename n1 ∧ v_rel fr pe x1 x2) bs1 bs2 →
         match pmatch envC refs1 p v1 bs1 with
         | No_match => pmatch envC refs2 (compile_pat p) v2 bs2 = No_match
         | Match bs1' =>
             ∃ bs2', pmatch envC refs2 (compile_pat p) v2 bs2 = Match bs2' ∧
                    LIST_REL (fun (n1,x1) (n2,x2) => n2 = rename n1 ∧ v_rel fr pe x1 x2)
                      bs1' bs2'
         | Match_type_error => False) ∧
      (∀ envC refs1 ps vs1 bs1 refs2 vs2 bs2,
         pmatch_list envC refs1 ps vs1 bs1 ≠ Match_type_error ∧
         refs_rel fr pe refs1 refs2 ∧ LIST_REL (v_rel fr pe) vs1 vs2 ∧
         LIST_REL (fun (n1,x1) (n2,x2) => n2 = rename n1 ∧ v_rel fr pe x1 x2) bs1 bs2 →
         match pmatch_list envC refs1 ps vs1 bs1 with
         | No_match =>
             pmatch_list envC refs2 (MAP compile_pat ps) vs2 bs2 = No_match
         | Match bs1' =>
             ∃ bs2', pmatch_list envC refs2 (MAP compile_pat ps) vs2 bs2 = Match bs2' ∧
                    LIST_REL (fun (n1,x1) (n2,x2) => n2 = rename n1 ∧ v_rel fr pe x1 x2)
                      bs1' bs2'
         | Match_type_error => False) := by
  intro fr pe
  let B := fun bs cs => LIST_REL (fun (n,x) (m,y) => m = rename n ∧ v_rel fr pe x y) bs cs
  let R := fun (a b : match_result (List (varN × v))) =>
    match a with
    | No_match => b = No_match
    | Match bs => ∃ cs, b = Match cs ∧ B bs cs
    | Match_type_error => False
  let One := fun p => ∀ c s x bs t y cs, pmatch c s p x bs ≠ Match_type_error →
    refs_rel fr pe s t → v_rel fr pe x y → B bs cs →
    R (pmatch c s p x bs) (pmatch c t (compile_pat p) y cs)
  let Many := fun ps => ∀ c s xs bs t ys cs, pmatch_list c s ps xs bs ≠ Match_type_error →
    refs_rel fr pe s t → LIST_REL (v_rel fr pe) xs ys → B bs cs →
    R (pmatch_list c s ps xs bs) (pmatch_list c t (MAP compile_pat ps) ys cs)
  have nil : Many [] := by
    intro c s xs bs t ys cs h hr hv hb
    cases xs <;> cases ys <;> simp [pmatch_list,LIST_REL,R,MAP] at h hv ⊢
    exact hb
  have cons (p ps) (hp : One p) (ih : Many ps) : Many (p::ps) := by
    intro c s xs bs t ys cs h hr hv hb
    cases xs with
    | nil => exact (h (by simp [pmatch_list])).elim
    | cons x xs =>
      cases ys with
      | nil => exact False.elim hv
      | cons y ys =>
        rw [pmatch_list] at h
        simp only [MAP,List.map_cons,pmatch_list]
        cases e : pmatch c s p x bs with
        | Match_type_error => simp [e] at h
        | Match bs' =>
          have he := hp c s x bs t y cs (by simp [e]) hr hv.1 hb
          simp only [e,R] at he
          obtain ⟨cs',hc,hb'⟩ := he
          simp only [hc]
          exact ih c s xs bs' t ys cs' (by simpa [e] using h) hr hv.2 hb'
        | No_match =>
          have he := hp c s x bs t y cs (by simp [e]) hr hv.1 hb
          simp only [e,R] at he
          simp only [he]
          have hn : pmatch_list c s ps xs bs ≠ Match_type_error := by
            intro bad
            simp [e,bad] at h
          have hi := ih c s xs bs t ys cs hn hr hv.2 hb
          cases k : pmatch_list c s ps xs bs with
          | Match_type_error => contradiction
          | No_match =>
            simp only [k,R] at hi
            simp [hi,R]
          | Match zs =>
            simp only [k,R] at hi
            obtain ⟨_,hk,_⟩ := hi
            simp [hk,R]
  have one (p) : One p := by
    induction p using pat.rec (motive_2 := Many) with
    | nil => exact nil
    | cons p ps h ih => exact cons p ps h ih
    | Pany =>
      intro c s x bs t y cs h hr hv hb
      simp [pmatch,compile_pat,R,hb]
    | Pvar n =>
      intro c s x bs t y cs h hr hv hb
      rw [pmatch,compile_pat,pmatch]
      exact ⟨_,rfl,⟨rfl,hv⟩,hb⟩
    | Plit l =>
      intro c s x bs t y cs h hr hv hb
      cases x <;> simp only [pmatch,ne_eq,not_true_eq_false] at h <;> try contradiction
      have e : y = Litv _ := (valueShape ..).mp hv
      subst y
      simp only [compile_pat,pmatch]
      split
      · exact ⟨cs,rfl,hb⟩
      · split
        · rfl
        · simp_all
    | Pcon tag ps ih =>
      intro c s x bs t y cs h hr hv hb
      cases x <;> try (solve | cases tag <;> simp [pmatch] at h)
      rename_i stamp xs
      obtain ⟨ys,rfl,rel⟩ := (valueShape ..).mp hv
      have len : LENGTH ys = LENGTH xs := by
        clear h hv
        induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH]
      have ml : LENGTH (ps.map compile_pat) = LENGTH ps := by simp [LENGTH]
      cases tag <;> cases stamp <;>
        simp only [pmatch,compile_pat,len,ml] at h ⊢
      all_goals
        repeat' (split at h <;> try simp only [*])
        all_goals first | contradiction | exact rfl | exact ih c s xs bs t ys cs h hr rel hb
    | Pref p ih =>
      intro c s x bs t y cs h hr hv hb
      cases x <;> try (solve | simp [pmatch] at h)
      rename_i b n
      obtain ⟨m,rfl,hm⟩ := (valueShape ..).mp hv
      rw [pmatch] at h
      split at h <;> try contradiction
      rename_i z hz
      obtain ⟨w,hw,rel⟩ := refs_rel_store_lookup _ _ _ _ _ _ _ ⟨hr,hm,hz⟩
      cases w <;> simp only [ref_rel] at rel <;> try contradiction
      simp only [compile_pat,pmatch,hz,hw]
      exact ih _ _ _ _ _ _ _ h hr rel hb
    | Pas p n ih =>
      intro c s x bs t y cs h hr hv hb
      rw [pmatch] at h
      rw [compile_pat,pmatch,pmatch]
      exact ih _ _ _ _ _ _ _ h hr hv ⟨⟨rfl,hv⟩,hb⟩
    | Ptannot p a ih =>
      intro c s x bs t y cs h hr hv hb
      rw [pmatch] at h
      rw [compile_pat,pmatch,pmatch]
      exact ih _ _ _ _ _ _ _ h hr hv hb
  have many (ps) : Many ps := by
    induction ps with
    | nil => exact nil
    | cons p ps ih => exact cons p ps (one p) ih
  exact ⟨fun c s p x bs t y cs ⟨h,hr,hv,hb⟩ => one p c s x bs t y cs h hr hv hb,
    fun c s ps xs bs t ys cs ⟨h,hr,hv,hb⟩ => many ps c s xs bs t ys cs h hr hv hb⟩


/- HOL4: ∀pats.
    can_pmatch_all envC refs1 pats v1 ∧
    refs_rel fr pe refs1 refs2 ∧ v_rel fr pe v1 v2 ⇒
    can_pmatch_all envC refs2 (MAP compile_pat pats) v2 -/
theorem can_pmatch_all_rel :
    ∀ envC refs1 v1 fr pe refs2 v2,
      ∀ pats,
        can_pmatch_all envC refs1 pats v1 ∧
        refs_rel fr pe refs1 refs2 ∧ v_rel fr pe v1 v2 →
        can_pmatch_all envC refs2 (MAP compile_pat pats) v2 := by
  intro c a x fr pe b y ps
  induction ps with
  | nil => exact fun _ => trivial
  | cons p ps ih =>
    rintro ⟨h,hs,hx⟩
    rw [can_pmatch_all] at h
    split at h <;> try contradiction
    rename_i hn
    have e := (pmatch_rel fr pe).1 c a p x [] b y [] ⟨hn,hs,hx,trivial⟩
    have ne : pmatch c b (compile_pat p) y [] ≠ Match_type_error := by
      split at e
      · rw [e]; simp
      · obtain ⟨_,he,_⟩ := e
        rw [he]; simp
      · contradiction
    simp only [MAP,List.map_cons,can_pmatch_all,if_neg ne]
    exact ih ⟨h,hs,hx⟩

/- HOL4: do_opapp vs1 = SOME (env1,e) ∧ LIST_REL (v_rel fr pe) vs1 vs2 ⇒
  ∃env2. do_opapp vs2 = SOME (env2,compile_exp e) ∧ env_rel fr pe env1 env2 -/
theorem do_opapp_rel :
    ∀ vs1 env1 e fr pe vs2,
      do_opapp vs1 = some (env1,e) ∧ LIST_REL (v_rel fr pe) vs1 vs2 →
      ∃ env2, do_opapp vs2 = some (env2,compile_exp e) ∧ env_rel fr pe env1 env2 := by
  rintro xs a e fr pe ys ⟨h,hr⟩
  unfold do_opapp at h
  split at h <;> try contradiction
  · cases h
    rcases ys with _ | ⟨u,_ | ⟨w,_ | ⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨b,rfl,hb⟩ := (valueShape _ _ _ _).mp hr.1
    exact ⟨_,rfl,env_rel_nsBind _ _ _ _ _ _ _ ⟨hb,hr.2.1⟩⟩
  · rename_i env fs n x
    split at h <;> try contradiction
    rename_i hd
    split at h <;> try contradiction
    rename_i k body hf
    cases h
    rcases ys with _ | ⟨u,_ | ⟨w,_ | ⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨b,rfl,hb⟩ := (valueShape _ _ _ _).mp hr.1
    have he := env_rel_build_rec_env fr pe env b env b fs ⟨hb,hb⟩
    refine ⟨_,?_,env_rel_nsBind _ _ _ _ _ _ k ⟨he,hr.2.1⟩⟩
    have hh : ALL_DISTINCT (MAP Prod.fst (compile_funs fs)) := by
      rw [MAP_FST_compile_funs,ALL_DISTINCT_MAP_rename]
      exact hd
    simp only [do_opapp,find_recfun_compile_funs,hf,OPTION_MAP]
    rw [if_pos hh]

/- HOL4: build_conv envc cn vs1 = SOME v1 ∧ LIST_REL (v_rel fr pe) vs1 vs2 ⇒
  ∃v2. build_conv envc cn vs2 = SOME v2 ∧ v_rel fr pe v1 v2 -/
theorem build_conv_rel :
    ∀ envc cn vs1 v1 fr pe vs2,
      build_conv envc cn vs1 = some v1 ∧ LIST_REL (v_rel fr pe) vs1 vs2 →
      ∃ v2, build_conv envc cn vs2 = some v2 ∧ v_rel fr pe v1 v2 := by
  rintro c n xs a fr pe ys ⟨h,hr⟩
  unfold build_conv at *
  split at h <;> try split at h
  all_goals first | contradiction | (cases h; exact ⟨_,rfl,(baseClosed fr pe).2.1 _ _ _ hr⟩)

/- HOL4: state_rel H G C fr pe s t ∧ fr ⊑ fr1 ∧ refs_rel fr1 pe refs1 refs2 ∧
  LENGTH t.refs ≤ LENGTH refs2 ∧
  (∀p. p < LENGTH t.refs ∧ p ∉ FRANGE fr ⇒
       EL p refs2 = EL p t.refs ∧ p ∉ FRANGE fr1) ⇒
  state_rel H G C fr1 pe (s with refs := refs1) (t with refs := refs2) -/
theorem state_rel_update_refs {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) fr1 refs1 refs2,
      state_rel H G C fr pe s t ∧ SUBMAP fr fr1 ∧ refs_rel fr1 pe refs1 refs2 ∧
      LENGTH t.refs ≤ LENGTH refs2 ∧
      (∀ p, p < LENGTH t.refs ∧ p ∉ FRANGE fr →
           EL p refs2 = EL p t.refs ∧ p ∉ FRANGE fr1) →
      state_rel H G C fr1 pe ({ s with refs := refs1 }) ({ t with refs := refs2 }) := by
  rintro H G C fr pe s t fr1 a b ⟨⟨h1,h2,h3,h4,h5,_,⟨ho,hd⟩,he⟩,hs,hr,hl,hp⟩
  have keep (n) (hn : n ∈ [mlit "pending",mlit "state",mlit "compiler"]) :=
    hp _ (ho n hn).2
  refine ⟨h1,h2,h3,h4,h5,hr,⟨fun n hn => ⟨(ho n hn).1,
    Nat.lt_of_lt_of_le (ho n hn).2.1 hl,(keep n hn).2⟩,hd⟩,?_⟩
  have p := (keep (mlit "pending") (by simp)).1
  have q := (keep (mlit "state") (by simp)).1
  have r := (keep (mlit "compiler") (by simp)).1
  cases e : s.eval_state with
  | none => simpa [e,prelude_vals,p,q,r] using he
  | some st =>
    cases st <;> simp [e,eval_rel,p,q,r] at he ⊢
    all_goals
      first
      | exact he
      | (obtain ⟨hh,ha,hb,hc,⟨x,hx,hv⟩,y,hy,hw,hz⟩ := he
         exact ⟨hh,ha,hb,hc,⟨x,hx,v_rel_SUBMAP.1 _ _ _ _ hv _ hs⟩,
           y,hy,v_rel_SUBMAP.1 _ _ _ _ hw _ hs,hz⟩)

/- HOL4: state_rel H G C fr pe s t ∧ FLOOKUP fr n = SOME m ∧
  store_lookup n s.refs = SOME x ⇒
  ∃y. store_lookup m t.refs = SOME y ∧ ref_rel (v_rel fr pe) x y -/
theorem state_rel_store_lookup {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) n m x,
      state_rel H G C fr pe s t ∧ FLOOKUP fr n = some m ∧
      store_lookup n s.refs = some x →
      ∃ y, store_lookup m t.refs = some y ∧ ref_rel (v_rel fr pe) x y := by
  rintro H G C fr pe s t n m x ⟨h,hm,hx⟩
  exact refs_rel_store_lookup _ _ _ _ _ _ _ ⟨h.2.2.2.2.2.1,hm,hx⟩

/- HOL4: state_rel H G C fr pe s t ∧ FLOOKUP fr n = SOME m ∧
  store_lookup n s.refs = SOME (Refv v) ⇒
  ∃w. store_lookup m t.refs = SOME (Refv w) ∧ v_rel fr pe v w -/
theorem state_rel_lookup_Refv {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) n m v,
      state_rel H G C fr pe s t ∧ FLOOKUP fr n = some m ∧
      store_lookup n s.refs = some (Refv v) →
      ∃ w, store_lookup m t.refs = some (Refv w) ∧ v_rel fr pe v w := by
  rintro H G C fr pe s t n m x h
  obtain ⟨y,hy,hr⟩ := state_rel_store_lookup _ _ _ _ _ _ _ _ _ _ h
  cases y <;> simp_all [ref_rel]

/- HOL4: state_rel H G C fr pe s t ∧ FLOOKUP fr n = SOME m ∧
  store_lookup n s.refs = SOME (W8array ws) ⇒
  store_lookup m t.refs = SOME (W8array ws) -/
theorem state_rel_lookup_W8array {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) n m ws,
      state_rel H G C fr pe s t ∧ FLOOKUP fr n = some m ∧
      store_lookup n s.refs = some (W8array ws) →
      store_lookup m t.refs = some (W8array ws) := by
  rintro H G C fr pe s t n m x h
  obtain ⟨y,hy,hr⟩ := state_rel_store_lookup _ _ _ _ _ _ _ _ _ _ h
  cases y <;> simp_all [ref_rel]

/- HOL4: state_rel H G C fr pe s t ∧ FLOOKUP fr n = SOME m ∧
  store_lookup n s.refs = SOME (Varray vs) ⇒
  ∃ws. store_lookup m t.refs = SOME (Varray ws) ∧ LIST_REL (v_rel fr pe) vs ws -/
theorem state_rel_lookup_Varray {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) n m vs,
      state_rel H G C fr pe s t ∧ FLOOKUP fr n = some m ∧
      store_lookup n s.refs = some (Varray vs) →
      ∃ ws, store_lookup m t.refs = some (Varray ws) ∧ LIST_REL (v_rel fr pe) vs ws := by
  rintro H G C fr pe s t n m x h
  obtain ⟨y,hy,hr⟩ := state_rel_store_lookup _ _ _ _ _ _ _ _ _ _ h
  cases y <;> simp_all [ref_rel]

/- HOL4: state_rel H G C fr pe s t ∧ FLOOKUP fr n = SOME m ∧
  store_assign n x s.refs = SOME refs1 ∧ ref_rel (v_rel fr pe) x y ⇒
  ∃refs2. store_assign m y t.refs = SOME refs2 ∧
          state_rel H G C fr pe (s with refs := refs1) (t with refs := refs2) -/
theorem state_rel_store_assign {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) n m x refs1 y,
      state_rel H G C fr pe s t ∧ FLOOKUP fr n = some m ∧
      store_assign n x s.refs = some refs1 ∧ ref_rel (v_rel fr pe) x y →
      ∃ refs2, store_assign m y t.refs = some refs2 ∧
              state_rel H G C fr pe ({ s with refs := refs1 }) ({ t with refs := refs2 }) := by
  rintro H G C fr pe s t n m x a y ⟨hs,hf,hx,hxy⟩
  have len (l : store v) (i : Nat) (z) : (LUPDATE z i l).length = l.length := by
    induction l generalizing i <;> cases i <;> simp_all [LUPDATE]
  have el (l : store v) (i j : Nat) (z) (hj : j < l.length) :
      EL j (LUPDATE z i l) = if j = i then z else EL j l := by
    induction l generalizing i j <;> cases i <;> cases j <;> simp_all [LUPDATE,EL,HD,TL]
  unfold store_assign at hx ⊢
  split at hx <;> try contradiction
  rename_i ht
  cases hx
  obtain ⟨hd,hl,hi⟩ := hs.2.2.2.2.2.1
  obtain ⟨k,hk,hm,hr⟩ := hl n ht.1
  cases Option.some.inj (hf.symm.trans hk)
  have ty : store_v_same_type (EL m t.refs) y := by
    have ht' := ht.2
    generalize EL n s.refs = u at ht' hr
    generalize EL m t.refs = w at hr ⊢
    cases u <;> cases w <;> simp only [ref_rel] at hr <;> try contradiction
    all_goals
      cases x <;> cases y <;> simp only [ref_rel] at hxy <;> try contradiction
    all_goals
      first
      | exact ht'
      | (obtain ⟨rfl,_⟩ := hr
         first
         | (rename_i mode _ _ _ _ _ _ _; cases mode <;> exact ht')
         | (rename_i mode _ _ _ _ _; cases mode <;> exact ht'))
  rw [if_pos ⟨hm,ty⟩]
  refine ⟨_,rfl,state_rel_update_refs _ _ _ _ _ _ _ _ _ _
    ⟨hs,fun _ h => ⟨h,rfl⟩,⟨by rwa [len],?_,hi⟩,by simp [LENGTH,len],?_⟩⟩
  · intro i hi'
    rw [len] at hi'
    obtain ⟨j,hj,hb,hv⟩ := hl i hi'
    refine ⟨j,hj,by rwa [len],?_⟩
    rw [el _ _ _ _ hi',el _ _ _ _ hb]
    have he : i = n ↔ j = m :=
      ⟨by rintro rfl; exact Option.some.inj (hj.symm.trans hf),
       by rintro rfl; exact hi _ _ _ ⟨hj,hf⟩⟩
    simp only [he]
    split <;> assumption
  · rintro p ⟨hp,hn⟩
    have ne : p ≠ m := by
      rintro rfl
      apply hn
      unfold FLOOKUP at hf
      exact ⟨n,by simp [FDOM,hf],by simp [FAPPLY,hf]⟩
    exact ⟨by rw [el _ _ _ _ hp,if_neg ne],hn⟩

/- HOL4: state_rel H G C fr pe s t ∧ FLOOKUP fr n = SOME m ∧
  store_assign n (W8array ws) s.refs = SOME refs1 ⇒
  ∃refs2. store_assign m (W8array ws) t.refs = SOME refs2 ∧
          state_rel H G C fr pe (s with refs := refs1) (t with refs := refs2) -/
theorem state_rel_assign_W8array {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) n m ws refs1,
      state_rel H G C fr pe s t ∧ FLOOKUP fr n = some m ∧
      store_assign n (W8array ws) s.refs = some refs1 →
      ∃ refs2, store_assign m (W8array ws) t.refs = some refs2 ∧
              state_rel H G C fr pe ({ s with refs := refs1 }) ({ t with refs := refs2 }) := by
  rintro H G C fr pe s t n m ws r ⟨h,hf,ha⟩
  exact state_rel_store_assign H G C fr pe s t n m _ _ (W8array ws) ⟨h,hf,ha,rfl⟩

/- HOL4: ref_rel (v_rel fr pe) x y ∧ fr ⊑ fr1 ⇒ ref_rel (v_rel fr1 pe) x y -/
theorem ref_rel_SUBMAP :
    ∀ fr pe x y fr1,
      ref_rel (v_rel fr pe) x y ∧ SUBMAP fr fr1 → ref_rel (v_rel fr1 pe) x y := by
  rintro fr pe x y fr' ⟨h,hs⟩
  exact ref_rel_mono _ _ _ _ ⟨h,fun _ _ hr => v_rel_SUBMAP.1 _ _ _ _ hr _ hs⟩

/- HOL4: state_rel H G C fr pe s t ∧ ref_rel (v_rel fr pe) x y ⇒
  ∃fr1. fr ⊑ fr1 ∧
        state_rel H G C fr1 pe (s with refs := s.refs ++ [x])
                               (t with refs := t.refs ++ [y]) ∧
        FLOOKUP fr1 (LENGTH s.refs) = SOME (LENGTH t.refs) -/
theorem state_rel_store_alloc {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) x y,
      state_rel H G C fr pe s t ∧ ref_rel (v_rel fr pe) x y →
      ∃ fr1, SUBMAP fr fr1 ∧
            state_rel H G C fr1 pe ({ s with refs := s.refs ++ [x] })
                                   ({ t with refs := t.refs ++ [y] }) ∧
            FLOOKUP fr1 (LENGTH s.refs) = some (LENGTH t.refs) := by
  rintro H G C fr pe s t x y ⟨hs,hxy⟩
  obtain ⟨hd,hl,hi⟩ := hs.2.2.2.2.2.1
  let u := FUPDATE fr (s.refs.length,t.refs.length)
  have dom (i) : FDOM fr i ↔ i < s.refs.length := by rw [hd]; rfl
  have sub : SUBMAP fr u := by
    intro i h
    have ne := Nat.ne_of_lt ((dom i).mp h)
    simpa [u,FUPDATE,FDOM,FAPPLY,ne] using h
  have look (i) (h : i < s.refs.length) : FLOOKUP u i = FLOOKUP fr i := by
    simp [u,FLOOKUP,FUPDATE,Nat.ne_of_lt h]
  have bound (i m) (h : FLOOKUP fr i = some m) : m < t.refs.length := by
    have he := (dom i).mp (by unfold FLOOKUP at h; simp [FDOM,h])
    obtain ⟨_,e,hb,_⟩ := hl i he
    cases Option.some.inj (h.symm.trans e)
    exact hb
  have el (l : store v) (z i) (h : i < l.length) : EL i (l ++ [z]) = EL i l := by
    induction l generalizing i <;> cases i <;> simp_all [EL,HD,TL]
  have last (l : store v) (z) : EL l.length (l ++ [z]) = z := by
    induction l <;> simp_all [EL,HD,TL]
  refine ⟨u,sub,state_rel_update_refs _ _ _ _ _ _ _ _ _ _
    ⟨hs,sub,⟨?_,?_,?_⟩,by simp [LENGTH],?_⟩,by simp [LENGTH,u,FLOOKUP,FUPDATE]⟩
  · funext i
    apply propext
    change FDOM u i ↔ i < (s.refs ++ [x]).length
    by_cases e : i = s.refs.length
    · simp [u,FDOM,FUPDATE,e]
    · have h : FDOM u i = FDOM fr i := by simp [u,FUPDATE,FDOM,e]
      rw [h,dom]
      simp; omega
  · intro i h
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    by_cases e : i = s.refs.length
    · subst i
      exact ⟨t.refs.length,by simp [u,FLOOKUP,FUPDATE],by simp,by
        rw [last,last]; exact ref_rel_SUBMAP _ _ _ _ _ ⟨hxy,sub⟩⟩
    · have hn : i < s.refs.length := by omega
      obtain ⟨j,hj,hb,hv⟩ := hl i hn
      exact ⟨j,(look i hn).trans hj,by simp; omega,by
        rw [el _ _ _ hn,el _ _ _ hb]; exact ref_rel_SUBMAP _ _ _ _ _ ⟨hv,sub⟩⟩
  · rintro i j m ⟨a,b⟩
    simp only [u,FUPDATE,FLOOKUP] at a b
    split at a <;> split at b
    · exact (by grind)
    · cases a
      exact False.elim (Nat.lt_irrefl _ (bound _ _ b))
    · cases b
      exact False.elim (Nat.lt_irrefl _ (bound _ _ a))
    · exact hi _ _ _ ⟨a,b⟩
  · rintro p ⟨hp,hn⟩
    refine ⟨el _ _ _ hp,?_⟩
    rintro ⟨i,hi,he⟩
    by_cases e : i = s.refs.length
    · simp [u,FUPDATE,FAPPLY,e] at he
      exact Nat.ne_of_lt hp he.symm
    · exact hn ⟨i,by simpa [u,FUPDATE,FDOM,e] using hi,by simpa [u,FUPDATE,FAPPLY,e] using he⟩

/- HOL4: data_v v ⇒ v_rel fr pe v v -/
theorem v_rel_data_v_refl :
    ∀ fr pe v,
      data_v v → v_rel fr pe v v := by
  intro fr pe v hv
  exact ((data_v_v_rel fr pe).1 v hv v).mpr rfl

/- HOL4: data_v v ⇒ (v_rel fr pe v w ⇔ w = v) -/
theorem v_rel_data_v :
    ∀ fr pe v w,
      data_v v → (v_rel fr pe v w ↔ w = v) := by
  intro fr pe v w h
  exact (data_v_v_rel fr pe).1 v h w

/- HOL4: data_v sub_exn_v ∧ data_v div_exn_v ∧ data_v chr_exn_v ∧ data_v bind_exn_v -/
theorem data_v_exn_values :
    data_v sub_exn_v ∧ data_v div_exn_v ∧ data_v chr_exn_v ∧ data_v bind_exn_v := by
  exact ⟨trivial,trivial,trivial,trivial⟩

/- HOL4: ∀xs ys. LIST_REL (v_rel fr pe) xs ys ⇒
          v_rel fr pe (list_to_v xs) (list_to_v ys) -/
theorem v_rel_list_to_v :
    ∀ fr pe,
      ∀ xs ys, LIST_REL (v_rel fr pe) xs ys →
              v_rel fr pe (list_to_v xs) (list_to_v ys) := by
  intro fr pe xs
  induction xs with
  | nil =>
    rintro (_|y) h
    · exact fun R E hc => hc.2.1 _ _ _ trivial
    · exact False.elim h
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) h
    · exact False.elim h
    · intro R E hc
      exact hc.2.1 _ _ _ ⟨h.1 R E hc,ih _ h.2 R E hc,trivial⟩

/- HOL4: ∀v xs w. v_to_list v = SOME xs ∧ v_rel fr pe v w ⇒
           ∃ys. v_to_list w = SOME ys ∧ LIST_REL (v_rel fr pe) xs ys -/
theorem v_rel_v_to_list :
    ∀ fr pe,
      ∀ v xs w, v_to_list v = some xs ∧ v_rel fr pe v w →
               ∃ ys, v_to_list w = some ys ∧ LIST_REL (v_rel fr pe) xs ys := by
  intro fr pe x
  induction x using v_to_list.induct <;> rintro xs w ⟨h,hw⟩ <;>
    rw [v_to_list] at h <;> first | assumption | contradiction | simp_all
  · have e := (data_v_v_rel fr pe).1 _ (by trivial) w |>.mp hw
    subst w
    exact ⟨[], by simp [v_to_list], trivial⟩
  · rename_i a t vs ht ih
    obtain ⟨ys,rfl,hr⟩ := (valueShape _ _ _ _).mp hw
    rcases ys with _ | ⟨u,_ | ⟨z,_ | ⟨_,_⟩⟩⟩ <;> simp only [LIST_REL, and_false] at hr
    obtain ⟨zs,hz,hl⟩ := ih vs z rfl hr.2.1
    subst xs
    exact ⟨u::zs,by simp [v_to_list,hz],hr.1,hl⟩

/- HOL4: ∀v cs w. v_to_char_list v = SOME cs ∧ v_rel fr pe v w ⇒
           v_to_char_list w = SOME cs -/
theorem v_rel_v_to_char_list :
    ∀ fr pe,
      ∀ v cs w, v_to_char_list v = some cs ∧ v_rel fr pe v w →
               v_to_char_list w = some cs := by
  intro fr pe x cs w
  rintro ⟨h,hr⟩
  have hd : data_v x := by
    clear hr
    induction x using v_to_char_list.induct generalizing cs <;>
      rw [v_to_char_list] at h <;> first | assumption | contradiction | trivial | simp_all
    rename_i e ih
    exact ⟨trivial,ih,trivial⟩
  rwa [(v_rel_data_v _ _ _ _ hd).mp hr]

/- HOL4: ∀vs str ws. vs_to_string vs = SOME str ∧ LIST_REL (v_rel fr pe) vs ws ⇒
              vs_to_string ws = SOME str -/
theorem v_rel_vs_to_string :
    ∀ fr pe,
      ∀ vs str ws, vs_to_string vs = some str ∧ LIST_REL (v_rel fr pe) vs ws →
                  vs_to_string ws = some str := by
  intro fr pe xs
  induction xs using vs_to_string.induct <;> rintro str ys ⟨h,hr⟩ <;>
    rw [vs_to_string] at h <;> first | assumption | contradiction | simp_all
  · cases ys <;> simp_all [LIST_REL,vs_to_string]
  · cases ys with
    | nil => contradiction
    | cons y ys =>
      rename_i s xs u e ih
      have hy : y = Litv (StrLit s) := (valueShape _ _ _ _).mp hr.1
      subst y
      rw [vs_to_string,ih u ys rfl hr.2]
      simp_all

/- HOL4: v_rel fr pe v w ⇒ (check_type ty w ⇔ check_type ty v) ∧
                    (check_type ty v ⇒ w = v) -/
theorem v_rel_check_type :
    ∀ fr pe v w ty,
      v_rel fr pe v w → (check_type ty w ↔ check_type ty v) ∧
                        (check_type ty v → w = v) := by
  intro fr pe x y ty h
  have lit (l : lit) : y = Litv l ↔ x = Litv l := by
    rw [valueShape] at h
    cases x <;> simp only [shape] at h
    all_goals first | subst y | obtain ⟨_,rfl,_⟩ := h
    all_goals simp
  have bool := fun b => (v_rel_Boolv fr pe x y b h).symm
  cases ty <;> try (rename_i w; cases w)
  all_goals simp only [check_type,lit,bool,true_and,iff_self]
  all_goals first
    | (rintro (h | h); exact ((bool _).mpr h).trans h.symm; exact ((bool _).mpr h).trans h.symm)
    | (rintro ⟨_,h⟩; exact ((lit _).mpr h).trans h.symm)

/- HOL4: LIST_REL (v_rel fr pe) vs ws ∧ EVERY (check_type ty) vs ⇒ ws = vs -/
theorem LIST_REL_check_type :
    ∀ fr pe vs ws ty,
      LIST_REL (v_rel fr pe) vs ws ∧ EVERY (check_type ty) vs → ws = vs := by
  intro fr pe xs
  induction xs with
  | nil => rintro (_|y) ty ⟨h,_⟩ <;> first | rfl | exact False.elim h
  | cons x xs ih =>
    rintro (_|⟨y,ys⟩) ty ⟨h,hc⟩
    · exact False.elim h
    · rw [(v_rel_check_type _ _ _ _ _ h.1).2 hc.1, ih ys ty ⟨h.2,hc.2⟩]

/- HOL4: v_rel fr pe v w ⇒ dest_Litv w = dest_Litv v -/
theorem v_rel_dest_Litv :
    ∀ fr pe v w,
      v_rel fr pe v w → dest_Litv w = dest_Litv v := by
  intro fr pe x y h
  rw [valueShape] at h
  cases x <;> simp only [shape] at h
  all_goals first | subst y | obtain ⟨_,rfl,_⟩ := h
  all_goals rfl

/- HOL4: v_rel fr pe v1 w1 ∧ v_rel fr pe v2 w2 ∧
  do_test test ty v1 v2 = Eq_val b ⇒
  do_test test ty w1 w2 = Eq_val b -/
theorem do_test_rel :
    ∀ fr pe v1 w1 v2 w2 test ty b,
      v_rel fr pe v1 w1 ∧ v_rel fr pe v2 w2 ∧
      do_test test ty v1 v2 = Eq_val b →
      do_test test ty w1 w2 = Eq_val b := by
  rintro fr pe x u y w test ty b ⟨hx,hy,h⟩
  cases test with
  | Equal =>
    rw [do_test] at h
    split at h
    · rename_i hc
      rw [(v_rel_check_type _ _ _ _ _ hx).2 hc.1, (v_rel_check_type _ _ _ _ _ hy).2 hc.2,
        do_test, if_pos hc]
      exact h
    · contradiction
  | _ =>
    unfold do_test at h ⊢
    simpa only [v_rel_dest_Litv _ _ _ _ hx, v_rel_dest_Litv _ _ _ _ hy] using h

/- HOL4: data_v (Boolv b) -/
theorem data_v_Boolv :
    ∀ b,
      data_v (Boolv b) := by
  intro b
  simp [Boolv,data_v,data_v_list]
  split <;> trivial

/- HOL4: ∀xs. data_v (list_to_v xs) ⇔ EVERY data_v xs -/
theorem data_v_list_to_v :
    ∀ xs, data_v (list_to_v xs) ↔ EVERY data_v xs := by
  intro xs
  induction xs <;> simp_all [list_to_v,data_v,data_v_list,EVERY]

/- HOL4: do_arith a ty vs = SOME r ⇒ data_v (case r of INL x => x | INR x => x) -/
theorem do_arith_data_v :
    ∀ a ty vs r,
      do_arith a ty vs = some r → data_v (match r with | Sum.inl x => x | Sum.inr x => x) := by
  intro a ty vs r h
  unfold do_arith at h
  split at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    all_goals
      cases h
      first
      | trivial
      | (apply (show ∀ p, data_v (Boolv p) from by
          intro p; unfold Boolv; split <;> trivial))
      | (rename_i v1 v2 _; by_cases he : v2 = 0 <;> simp [he,div_exn_v,data_v,data_v_list])

/- HOL4: do_conversion v ty1 ty2 = SOME r ⇒
  data_v (case r of INL x => x | INR x => x) -/
theorem do_conversion_data_v :
    ∀ v ty1 ty2 r,
      do_conversion v ty1 ty2 = some r →
      data_v (match r with | Sum.inl x => x | Sum.inr x => x) := by
  intro x t u r h
  unfold do_conversion at h
  split at h <;> try contradiction
  all_goals first | (cases h; trivial) | (dsimp only at h; split at h <;> cases h <;> trivial)

/- HOL4: state_rel H G C fr pe s t ∧ v_rel fr pe v w ⇒
  index_witness_length t.refs w = index_witness_length s.refs v -/
theorem state_rel_index_witness_length {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) v w,
      state_rel H G C fr pe s t ∧ v_rel fr pe v w →
      index_witness_length t.refs w = index_witness_length s.refs v := by
  rintro H G C fr pe s t x y ⟨hs,h⟩
  have len {xs ys} (p : LIST_REL (v_rel fr pe) xs ys) : LENGTH ys = LENGTH xs := by
    induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH]
  rw [valueShape] at h
  cases x <;> simp only [shape] at h
  all_goals first | subst y | obtain ⟨_,rfl,hr⟩ := h
  all_goals try rfl
  · rename_i l
    cases l <;> rfl
  · rename_i b n m
    have hn : n < s.refs.length := by
      have hd : FDOM fr n := by unfold FLOOKUP at hr; simp [FDOM,hr]
      rw [hs.2.2.2.2.2.1.1] at hd
      exact hd
    obtain ⟨w,hw,he⟩ := state_rel_store_lookup H G C fr pe s t n m (EL n s.refs)
      ⟨hs,hr,if_pos hn⟩
    rw [index_witness_length,index_witness_length,hw,show store_lookup n s.refs = _ from if_pos hn]
    generalize EL n s.refs = val at he ⊢
    cases w <;> cases val <;> simp_all [ref_rel]
    rw [len he]
  · simp [index_witness_length,len hr]

/- HOL4: state_rel H G C fr pe s t ∧ LIST_REL (v_rel fr pe) vs ws ⇒
  unsafe_index_bound t.refs ws = unsafe_index_bound s.refs vs -/
theorem state_rel_unsafe_index_bound {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) vs ws,
      state_rel H G C fr pe s t ∧ LIST_REL (v_rel fr pe) vs ws →
      unsafe_index_bound t.refs ws = unsafe_index_bound s.refs vs := by
  rintro H G C fr pe s t xs ys ⟨hs,h⟩
  rcases xs with _ | ⟨x,_ | ⟨_,_⟩⟩ <;> rcases ys with _ | ⟨y,_ | ⟨_,_⟩⟩ <;>
    simp only [LIST_REL,and_false] at h <;> try rfl
  rw [unsafe_index_bound,unsafe_index_bound,state_rel_index_witness_length H G C fr pe s t x y ⟨hs,h.1⟩]

/- HOL4: (copy_array (xs,off) len NONE = SOME zs ∧ LIST_REL R xs ys ⇒
   ∃zs'. copy_array (ys,off) len NONE = SOME zs' ∧ LIST_REL R zs zs') ∧
  (copy_array (xs,off) len NONE = NONE ∧ LIST_REL R xs ys ⇒
   copy_array (ys,off) len NONE = NONE) ∧
  (copy_array (xs,off) len (SOME (ds,doff)) = SOME zs ∧
   LIST_REL R xs ys ∧ LIST_REL R ds es ⇒
   ∃zs'. copy_array (ys,off) len (SOME (es,doff)) = SOME zs' ∧
         LIST_REL R zs zs') ∧
  (copy_array (xs,off) len (SOME (ds,doff)) = NONE ∧
   LIST_REL R xs ys ∧ LIST_REL R ds es ⇒
   copy_array (ys,off) len (SOME (es,doff)) = NONE) -/
theorem copy_array_rel_imp {α β : Type} :
    ∀ xs off len zs (R : α → β → Prop) ys ds doff es,
      (copy_array (xs,off) len none = some zs ∧ LIST_REL R xs ys →
       ∃ zs', copy_array (ys,off) len none = some zs' ∧ LIST_REL R zs zs') ∧
      (copy_array (xs,off) len none = none ∧ LIST_REL R xs ys →
       copy_array (ys,off) len none = none) ∧
      (copy_array (xs,off) len (some (ds,doff)) = some zs ∧
       LIST_REL R xs ys ∧ LIST_REL R ds es →
       ∃ zs', copy_array (ys,off) len (some (es,doff)) = some zs' ∧
             LIST_REL R zs zs') ∧
      (copy_array (xs,off) len (some (ds,doff)) = none ∧
       LIST_REL R xs ys ∧ LIST_REL R ds es →
       copy_array (ys,off) len (some (es,doff)) = none) := by
  intro xs off len zs R ys ds doff es
  have length (a b) (h : LIST_REL R a b) : LENGTH a = LENGTH b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all [LIST_REL,LENGTH]
    | cons x a ih =>
      cases b with
      | nil => contradiction
      | cons y b => exact congrArg Nat.succ (ih b h.2)
  have slices (n : Nat) (a b) (h : LIST_REL R a b) :
      LIST_REL R (TAKE n a) (TAKE n b) ∧ LIST_REL R (DROP n a) (DROP n b) := by
    induction n generalizing a b with
    | zero => exact ⟨trivial,h⟩
    | succ n ih =>
      cases a <;> cases b <;> try contradiction
      · simp [TAKE,DROP,LIST_REL]
      · obtain ⟨t,d⟩ := ih _ _ h.2
        exact ⟨⟨h.1,t⟩,d⟩
  have app (a b c d) (h : LIST_REL R a b) (k : LIST_REL R c d) :
      LIST_REL R (a ++ c) (b ++ d) := by
    induction a generalizing b with
    | nil => cases b <;> first | exact k | contradiction
    | cons x a ih =>
      cases b with
      | nil => contradiction
      | cons y b => exact ⟨h.1,ih b h.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨e,h⟩
    simp only [copy_array,← length _ _ h] at e ⊢
    split at e <;> try contradiction
    next h1 =>
      rw [if_neg h1]
      cases e
      exact ⟨_,rfl,(slices _ _ _ (slices _ _ _ h).2).1⟩
  · rintro ⟨e,h⟩
    simpa [copy_array,← length _ _ h] using e
  · rintro ⟨e,h,k⟩
    simp only [copy_array,← length _ _ h,← length _ _ k] at e ⊢
    split at e <;> try contradiction
    next h1 =>
      rw [if_neg h1]
      split at e <;> try contradiction
      next h2 =>
        rw [if_neg h2]
        cases e
        exact ⟨_,rfl,app _ _ _ _ (app _ _ _ _ (slices _ _ _ k).1
          (slices _ _ _ (slices _ _ _ h).2).1) (slices _ _ _ k).2⟩
  · rintro ⟨e,h,k⟩
    simpa [copy_array,← length _ _ h,← length _ _ k] using e

/- HOL4: state_rel H G C fr pe s t ∧ v_rel fr pe v1 w1 ∧ v_rel fr pe v2 w2 ⇒
  do_eq w1 w2 = do_eq v1 v2 -/
theorem state_rel_do_eq {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) v1 w1 v2 w2,
      state_rel H G C fr pe s t ∧ v_rel fr pe v1 w1 ∧ v_rel fr pe v2 w2 →
      do_eq w1 w2 = do_eq v1 v2 := by
  rintro H G C fr pe s t x u y w ⟨hs,hx,hy⟩
  exact ((do_eq_rel fr pe).1 x y u w ⟨hx,hy,hs.2.2.2.2.2.1.2.2⟩).symm

/- HOL4: state_rel H G C fr pe s t ∧ v_rel fr pe v1 w1 ∧ v_rel fr pe v2 w2 ⇒
  do_compare w1 w2 = do_compare v1 v2 -/
theorem state_rel_do_compare {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) v1 w1 v2 w2,
      state_rel H G C fr pe s t ∧ v_rel fr pe v1 w1 ∧ v_rel fr pe v2 w2 →
      do_compare w1 w2 = do_compare v1 v2 := by
  rintro H G C fr pe s t x u y w ⟨hs,hx,hy⟩
  exact ((do_compare_rel fr pe).1 x y u w ⟨hx,hy,hs.2.2.2.2.2.1.2.2⟩).symm

/- HOL4: state_rel H G C fr pe s t ∧ LIST_REL (v_rel fr pe) vs ws ⇒
  case dest_thunk vs s.refs of
  | BadRef => dest_thunk ws t.refs = BadRef
  | NotThunk => dest_thunk ws t.refs = NotThunk
  | IsThunk m v => ∃w. dest_thunk ws t.refs = IsThunk m w ∧ v_rel fr pe v w -/
theorem dest_thunk_rel {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) vs ws,
      state_rel H G C fr pe s t ∧ LIST_REL (v_rel fr pe) vs ws →
      match dest_thunk vs s.refs with
      | BadRef => dest_thunk ws t.refs = BadRef
      | NotThunk => dest_thunk ws t.refs = NotThunk
      | IsThunk m v => ∃ w, dest_thunk ws t.refs = IsThunk m w ∧ v_rel fr pe v w := by
  rintro H G C fr pe s t xs ys ⟨hs,h⟩
  rcases xs with _|⟨x,_|⟨_,_⟩⟩ <;> rcases ys with _|⟨y,_|⟨_,_⟩⟩ <;>
    simp only [LIST_REL,and_false] at h <;> try rfl
  have hv := (valueShape fr pe x y).mp h.1
  clear h
  cases x <;> simp only [shape] at hv
  all_goals try subst y
  all_goals try obtain ⟨_,rfl,hr⟩ := hv
  all_goals try rfl
  rename_i b n m
  have hn : n < s.refs.length := by
    have hd : FDOM fr n := by unfold FLOOKUP at hr; simp [FDOM,hr]
    rw [hs.2.2.2.2.2.1.1] at hd
    exact hd
  have hx : store_lookup n s.refs = some (EL n s.refs) := if_pos hn
  obtain ⟨w,hw,he⟩ := state_rel_store_lookup H G C fr pe s t n m _ ⟨hs,hr,hx⟩
  rw [dest_thunk,hx]
  generalize EL n s.refs = z at he ⊢
  cases z <;> cases w <;> simp [dest_thunk,hw,ref_rel] at he ⊢
  all_goals try contradiction
  case Thunk.Thunk =>
    obtain ⟨rfl,he⟩ := he
    rename_i mode _ _
    cases mode <;> by_cases e : b <;> simp [e,he]
  case cons.cons.cons.cons => cases x <;> cases y <;> rfl

/- HOL4: state_rel H G C fr pe s t ∧ v_rel fr pe v w ∧
  ¬bad_thunk_update m v s.refs ⇒
  ¬bad_thunk_update m w t.refs -/
theorem state_rel_bad_thunk_update {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) v w m,
      state_rel H G C fr pe s t ∧ v_rel fr pe v w ∧
      ¬bad_thunk_update m v s.refs →
      ¬bad_thunk_update m w t.refs := by
  rintro H G C fr pe s t x y m ⟨hs,hv,h⟩ ⟨rfl,hn⟩
  have hx : dest_thunk [x] s.refs = NotThunk := by
    apply Classical.byContradiction
    intro e
    exact h ⟨rfl,e⟩
  have hy := dest_thunk_rel H G C fr pe s t [x] [y] ⟨hs,hv,trivial⟩
  rw [hx] at hy
  exact hn hy

/- HOL4: state_rel H G C fr pe s t ∧ LIST_REL (v_rel fr pe) vs ws ∧
  LIST_REL (v_rel fr pe) xs ys ∧ update_thunk vs s.refs xs = SOME refs1 ⇒
  ∃refs2. update_thunk ws t.refs ys = SOME refs2 ∧
          state_rel H G C fr pe (s with refs := refs1) (t with refs := refs2) -/
theorem state_rel_update_thunk {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) vs ws xs ys refs1,
      state_rel H G C fr pe s t ∧ LIST_REL (v_rel fr pe) vs ws ∧
      LIST_REL (v_rel fr pe) xs ys ∧ update_thunk vs s.refs xs = some refs1 →
      ∃ refs2, update_thunk ws t.refs ys = some refs2 ∧
              state_rel H G C fr pe ({ s with refs := refs1 }) ({ t with refs := refs2 }) := by
  rintro H G C fr pe s t vs ws xs ys a ⟨hs,hr,hx,hu⟩
  unfold update_thunk at hu
  split at hu <;> try contradiction
  rename_i b i x
  split at hu <;> try contradiction
  rename_i hb
  split at hu <;> try contradiction
  rename_i hn
  rcases ws with _|⟨w,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
  rcases ys with _|⟨y,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hx
  obtain ⟨j,rfl,hj⟩ := (valueShape _ _ _ _).mp hr.1
  have dst := dest_thunk_rel H G C fr pe s t [x] [y] ⟨hs,hx⟩
  rw [hn] at dst
  rw [update_thunk,if_neg hb,dst]
  exact state_rel_store_assign H G C fr pe s t i j (.Thunk Evaluated x) a (.Thunk Evaluated y)
    ⟨hs,hj,hu,rfl,hx.1⟩

/- HOL4: state_rel H G C fr pe s t ⇒ t.ffi = s.ffi -/
theorem state_rel_ffi {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ),
      state_rel H G C fr pe s t → t.ffi = s.ffi := by
  exact fun _ _ _ _ _ _ _ h => h.2.1

/- HOL4: state_rel H G C fr pe ((s:'ffi evalSem$state) with refs := r1)
                        (t with refs := r2) ⇒
  state_rel H G C fr pe (s with <| refs := r1; ffi := (f:'ffi ffi_state) |>)
                        (t with <| refs := r2; ffi := f |>) -/
theorem state_rel_update_ffi {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) r1 r2 (f : ffi_state φ),
      state_rel H G C fr pe ({ s with refs := r1 })
                            ({ t with refs := r2 }) →
      state_rel H G C fr pe ({ s with  refs := r1, ffi := f  })
                            ({ t with  refs := r2, ffi := f  }) := by
  intros
  simp_all [state_rel,eval_rel]

/- HOL4: (t:'ffi evalSem$state).ffi = f ⇒
  t with <| refs := r; ffi := f |> = t with refs := r ∧
  t with ffi := f = t ∧
  t with refs := t.refs = t -/
theorem state_with_ffi {φ : Type} :
    ∀ (t : state φ) f r,
      t.ffi = f →
      { t with  refs := r, ffi := f  } = { t with refs := r } ∧
      { t with ffi := f } = t ∧
      { t with refs := t.refs } = t := by
  rintro t f r rfl
  exact ⟨rfl,rfl,rfl⟩

/- HOL4: op = Opref ∨ op = Opassign ∨ op = Opderef ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_refs {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = Opref ∨ op = Opassign ∨ op = Opderef →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs a f r ws (rfl|rfl|rfl) ⟨h,hs,hr⟩
  · rcases vs with _|⟨x,_|⟨_,_⟩⟩ <;> try (change none = some _ at h; contradiction)
    change some ((s.refs ++ [Refv x],s.ffi),Rval (Loc True (LENGTH s.refs))) = some _ at h
    cases h
    rcases ws with _|⟨y,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨g,hg,ht,hk⟩ := state_rel_store_alloc H G C fr pe s t (Refv x) (Refv y) ⟨hs,hr.1⟩
    exact ⟨g,t.refs ++ [Refv y],Rval (Loc True (LENGTH t.refs)),by rw [← hs.2.1]; rfl,
      hg,state_rel_update_ffi _ _ _ _ _ s t _ _ _ ht,(baseClosed g pe).2.2.2.1 _ _ _ hk⟩
  · have app (u : state φ) (xs) : do_app (u.refs,u.ffi) Opassign xs =
        match xs with
        | [Loc _ n,x] =>
          match store_assign n (Refv x) u.refs with
          | some l => some ((l,u.ffi),Rval (Conv none []))
          | none => none
        | _ => none := by
      cases xs with
      | nil => rfl
      | cons v xs =>
        cases v <;> try rfl
        rcases xs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
    rw [app] at h
    split at h <;> try contradiction
    rename_i b n x
    split at h <;> try contradiction
    rename_i l hl
    cases h
    rcases ws with _|⟨w,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨m,rfl,hm⟩ := (valueShape _ _ _ _).mp hr.1
    obtain ⟨l',hl',ht⟩ := state_rel_store_assign H G C fr pe s t n m (Refv x) _ (Refv y)
      ⟨hs,hm,hl,hr.2.1⟩
    exact ⟨fr,l',Rval (Conv none []),by rw [app]; simp only [hl',hs.2.1],
      fun _ h => ⟨h,rfl⟩,state_rel_update_ffi _ _ _ _ _ s t _ _ _ ht,
      v_rel_data_v_refl fr pe (Conv none []) trivial⟩
  · have app (u : state φ) (xs) : do_app (u.refs,u.ffi) Opderef xs =
        match xs with
        | [Loc _ n] =>
          match store_lookup n u.refs with
          | some (Refv x) => some ((u.refs,u.ffi),Rval x)
          | _ => none
        | _ => none := by
      cases xs with
      | nil => rfl
      | cons v xs => cases v <;> cases xs <;> rfl
    rw [app] at h
    split at h <;> try contradiction
    rename_i b n
    split at h <;> try contradiction
    rename_i x hx
    cases h
    rcases ws with _|⟨w,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨m,rfl,hm⟩ := (valueShape _ _ _ _).mp hr.1
    obtain ⟨y,hy,hv⟩ := state_rel_lookup_Refv H G C fr pe s t n m x ⟨hs,hm,hx⟩
    exact ⟨fr,t.refs,Rval y,by rw [app]; simp only [hy,hs.2.1],fun _ h => ⟨h,rfl⟩,
      state_rel_update_ffi _ _ _ _ _ s t _ _ _ hs,hv⟩

end source_eval_initProof

namespace Aux.M8PartB
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps
open source_eval_initProof

/-- A primitive step that reads one byte array and either answers or replaces the array. -/
def byteStep {φ : Type} (F : List word8 → Option (result v v ⊕ List word8)) (n : Nat)
    (a : store v) (f : ffi_state φ) : Option ((store v × ffi_state φ) × result v v) :=
  match store_lookup n a with
  | some (W8array ws) =>
    match F ws with
    | none => none
    | some (.inl r) => some ((a,f),r)
    | some (.inr l) =>
      match store_assign n (W8array l) a with
      | none => none
      | some b => some ((b,f),Rval (Conv none []))
  | _ => none

/-- The same shape for an array of values. -/
def arrayStep {φ : Type} (F : List v → Option (result v v ⊕ List v)) (n : Nat)
    (a : store v) (f : ffi_state φ) : Option ((store v × ffi_state φ) × result v v) :=
  match store_lookup n a with
  | some (Varray ws) =>
    match F ws with
    | none => none
    | some (.inl r) => some ((a,f),r)
    | some (.inr l) =>
      match store_assign n (Varray l) a with
      | none => none
      | some b => some ((b,f),Rval (Conv none []))
  | _ => none

def plain (r : result v v) : Prop :=
  match r with
  | Rval x => data_v x
  | Rerr (Rraise x) => data_v x
  | _ => False

theorem plainRel (fr pe r) (h : plain r) : res_rel (v_rel fr pe) (v_rel fr pe) r r := by
  rcases r with x | (x | x)
  · exact v_rel_data_v_refl fr pe x h
  · exact v_rel_data_v_refl fr pe x h
  · contradiction

theorem byteSim {φ : Type} (F : List word8 → Option (result v v ⊕ List word8))
    (hF : ∀ ws r, F ws = some (.inl r) → plain r)
    {H G C fr pe} {s t : state φ} {n m a f r} (hs : state_rel H G C fr pe s t)
    (hm : FLOOKUP fr n = some m)
    (h : byteStep F n s.refs s.ffi = some ((a,f),r)) :
    ∃ fr1 b r2, byteStep F m t.refs t.ffi = some ((b,f),r2) ∧ SUBMAP fr fr1 ∧
      state_rel H G C fr1 pe {s with refs := a, ffi := f} {t with refs := b, ffi := f} ∧
      res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  unfold byteStep at h ⊢
  split at h <;> try contradiction
  rename_i ws hw
  rw [state_rel_lookup_W8array H G C fr pe s t n m ws ⟨hs,hm,hw⟩,hs.2.1]
  dsimp only
  cases hr : F ws with
  | none => rw [hr] at h; contradiction
  | some z =>
    rw [hr] at h
    cases z with
    | inl r' =>
      cases h
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
        plainRel _ _ _ (hF _ _ hr)⟩
    | inr l =>
      dsimp only at h ⊢
      cases hb : store_assign n (W8array l) s.refs with
      | none => rw [hb] at h; contradiction
      | some b =>
        rw [hb] at h
        cases h
        obtain ⟨c,hc,hs'⟩ := state_rel_assign_W8array H G C fr pe s t n m l _ ⟨hs,hm,hb⟩
        rw [hc]
        exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs',
          v_rel_data_v_refl fr pe (Conv none []) trivial⟩

/-- Related answers of two array steps. -/
def answers (fr : Fr) (pe : EnvV) (x y : Option (result v v ⊕ List v)) : Prop :=
  match x with
  | none => True
  | some (.inl r) => ∃ q, y = some (.inl q) ∧ res_rel (v_rel fr pe) (v_rel fr pe) r q
  | some (.inr l) => ∃ k, y = some (.inr k) ∧ LIST_REL (v_rel fr pe) l k

theorem arraySim {φ : Type} (F K : List v → Option (result v v ⊕ List v))
    {H G C fr pe} (hF : ∀ xs ys, LIST_REL (v_rel fr pe) xs ys → answers fr pe (F xs) (K ys))
    {s t : state φ} {n m a f r} (hs : state_rel H G C fr pe s t)
    (hm : FLOOKUP fr n = some m)
    (h : arrayStep F n s.refs s.ffi = some ((a,f),r)) :
    ∃ fr1 b r2, arrayStep K m t.refs t.ffi = some ((b,f),r2) ∧ SUBMAP fr fr1 ∧
      state_rel H G C fr1 pe {s with refs := a, ffi := f} {t with refs := b, ffi := f} ∧
      res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  unfold arrayStep at h ⊢
  split at h <;> try contradiction
  rename_i ws hw
  obtain ⟨xs,hx,p⟩ := state_rel_lookup_Varray H G C fr pe s t n m ws ⟨hs,hm,hw⟩
  rw [hx,hs.2.1]
  dsimp only
  have hz := hF ws xs p
  cases hr : F ws with
  | none => rw [hr] at h; contradiction
  | some z =>
    rw [hr] at h hz
    cases z with
    | inl r' =>
      cases h
      obtain ⟨q,hq,hv⟩ := hz
      rw [hq]
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,hv⟩
    | inr l =>
      obtain ⟨k,hk,hv⟩ := hz
      rw [hk]
      dsimp only at h ⊢
      cases hb : store_assign n (Varray l) s.refs with
      | none => rw [hb] at h; contradiction
      | some b =>
        rw [hb] at h
        cases h
        obtain ⟨c,hc,hs'⟩ := state_rel_store_assign H G C fr pe s t n m (Varray l) _ (Varray k)
          ⟨hs,hm,hb,hv⟩
        rw [hc]
        exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs',
          v_rel_data_v_refl fr pe (Conv none []) trivial⟩

theorem locShape {fr pe b n y} (h : v_rel fr pe (Loc b n) y) :
    ∃ m, y = Loc b m ∧ FLOOKUP fr n = some m := (valueShape ..).mp h

theorem litShape {fr pe l y} (h : v_rel fr pe (Litv l) y) : y = Litv l := (valueShape ..).mp h

theorem vecShape {fr pe l y} (h : v_rel fr pe (Vectorv l) y) :
    ∃ m, y = Vectorv m ∧ LIST_REL (v_rel fr pe) l m := (valueShape ..).mp h

theorem listLength {α β : Type} {R : α → β → Prop} {xs ys} (p : LIST_REL R xs ys) :
    LENGTH ys = LENGTH xs := by
  induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH]

theorem listEl {fr pe} (n : Nat) {xs ys} (p : LIST_REL (v_rel fr pe) xs ys) (hn : n < LENGTH xs) :
    v_rel fr pe (EL n xs) (EL n ys) := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp [LIST_REL,LENGTH] at p hn
    exact p.1
  | succ n ih =>
    cases xs <;> cases ys <;> simp [LIST_REL,LENGTH] at p hn
    exact ih p.2 hn

theorem listUpdate {fr pe} (n : Nat) {xs ys x y} (p : LIST_REL (v_rel fr pe) xs ys)
    (h : v_rel fr pe x y) : LIST_REL (v_rel fr pe) (LUPDATE x n xs) (LUPDATE y n ys) := by
  induction n generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp [LIST_REL,LUPDATE] at p ⊢
    exact ⟨h,p.2⟩
  | succ n ih =>
    cases xs <;> cases ys <;> simp [LIST_REL,LUPDATE] at p ⊢
    exact ⟨p.1,ih p.2⟩

theorem listReplicate {fr pe} (n : Nat) {x y} (h : v_rel fr pe x y) :
    LIST_REL (v_rel fr pe) (REPLICATE n x) (REPLICATE n y) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h,ih⟩

end Aux.M8PartB

namespace source_eval_initProof
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps
open Aux.M8PartB

local macro "byteEq" : tactic => `(tactic| (
  unfold byteStep
  delta do_app
  dsimp only
  generalize store_lookup _ _ = q
  rcases q with _ | (_ | _ | _ | _) <;> try rfl
  all_goals
    try dsimp only
    grind))

local macro "arrayEq" : tactic => `(tactic| (
  unfold arrayStep
  delta do_app
  dsimp only
  generalize store_lookup _ _ = q
  rcases q with _ | (_ | _ | _ | _) <;> try rfl
  all_goals
    try dsimp only
    grind))

local macro "noArgs" h:ident : tactic => `(tactic| (change none = some _ at $h:ident; contradiction))
set_option hygiene false in
local macro "popAny" : tactic => `(tactic| (rcases vs with _|⟨x,vs⟩ <;> try noArgs h))
set_option hygiene false in
local macro "popVal" : tactic => `(tactic| (popAny; cases x <;> try noArgs h))
set_option hygiene false in
local macro "popLit" : tactic => `(tactic| (popVal; rename_i l; cases l <;> try noArgs h))
set_option hygiene false in
local macro "endArgs" : tactic => `(tactic| (cases vs <;> try noArgs h))
local macro "byteEnd" F:ident app:ident hs:ident hm:ident h:ident : tactic => `(tactic| (
    rw [$app:ident] at $h ⊢
    refine byteSim $F ?_ $hs $hm $h
    intro ws r
    unfold $F
    repeat' split
    all_goals first | (intro e; cases e; done) | (intro e; cases e; first | trivial | apply data_v_Boolv)))

/- HOL4: op = Aw8alloc ∨ op = Aw8sub ∨ op = Aw8sub_unsafe ∨ op = Aw8length ∨
  op = Aw8update ∨ op = Aw8update_unsafe ∨ op = Aw8subBit ∨
  op = Aw8subBit_unsafe ∨ op = Aw8updateBit ∨ op = Aw8updateBit_unsafe ∨
  op = Aw8ScanEq ∨ op = Aw8ScanNeq ∨ op = XorAw8Str_unsafe ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_byte_arrays {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = Aw8alloc ∨ op = Aw8sub ∨ op = Aw8sub_unsafe ∨ op = Aw8length ∨
      op = Aw8update ∨ op = Aw8update_unsafe ∨ op = Aw8subBit ∨
      op = Aw8subBit_unsafe ∨ op = Aw8updateBit ∨ op = Aw8updateBit_unsafe ∨
      op = Aw8ScanEq ∨ op = Aw8ScanNeq ∨ op = XorAw8Str_unsafe →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs1 ffi1 r ws ho ⟨h,hs,hr⟩
  have li {b n i} (hv : LIST_REL (v_rel fr pe) [Loc b n,Litv i] ws) :
      ∃ m, ws = [Loc b m,Litv i] ∧ FLOOKUP fr n = some m := by
    rcases ws with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hv
    obtain ⟨m,rfl,hm⟩ := locShape hv.1
    cases litShape hv.2.1
    exact ⟨m,rfl,hm⟩
  have lix {b n i x} (hv : LIST_REL (v_rel fr pe) [Loc b n,Litv i,x] ws) :
      ∃ m y, ws = [Loc b m,Litv i,y] ∧ FLOOKUP fr n = some m ∧ v_rel fr pe x y := by
    rcases ws with _|⟨x,_|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hv
    obtain ⟨m,rfl,hm⟩ := locShape hv.1
    cases litShape hv.2.1
    exact ⟨m,_,rfl,hm,hv.2.2.1⟩
  have scan {b n i j k} (hv : LIST_REL (v_rel fr pe) [Litv i,Litv j,Litv k,Loc b n] ws) :
      ∃ m, ws = [Litv i,Litv j,Litv k,Loc b m] ∧ FLOOKUP fr n = some m := by
    rcases ws with _|⟨x,_|⟨y,_|⟨z,_|⟨w,_|⟨_,_⟩⟩⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hv
    obtain ⟨m,rfl,hm⟩ := locShape hv.2.2.2.1
    cases litShape hv.1
    cases litShape hv.2.1
    cases litShape hv.2.2.1
    exact ⟨m,rfl,hm⟩
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have shape : ∃ i w, vs = [Litv (IntLit i),Litv (Word8 w)] := by
      popLit; popLit; endArgs
      exact ⟨_,_,rfl⟩
    obtain ⟨i,w,rfl⟩ := shape
    rcases ws with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    cases litShape hr.1
    cases litShape hr.2.1
    delta do_app at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hi
      rw [if_pos hi,hs.2.1]
      cases h
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
        v_rel_data_v_refl fr pe sub_exn_v (by trivial)⟩
    · rename_i hi
      rw [if_neg hi]
      simp only [store_alloc,Option.some.injEq,Prod.mk.injEq] at h ⊢
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      obtain ⟨g,hg,ht,hk⟩ := state_rel_store_alloc H G C fr pe s t (W8array _) (W8array _)
        ⟨hs,(rfl : REPLICATE (Num (ABS (I i))) w = _)⟩
      exact ⟨g,_,_,⟨⟨rfl,hs.2.1⟩,rfl⟩,hg,state_rel_update_ffi _ _ _ _ _ s t _ _ _ ht,
        (baseClosed g pe).2.2.2.1 _ _ _ hk⟩
  · have shape : ∃ b n i, vs = [Loc b n,Litv (IntLit i)] := by
      popVal; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨b,n,i,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := li hr
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      if i < 0 then some (.inl (Rerr (Rraise sub_exn_v)))
      else if Num (ABS (I i)) ≥ LENGTH ws then some (.inl (Rerr (Rraise sub_exn_v)))
      else some (.inl (Rval (Litv (Word8 (EL (Num (ABS (I i))) ws)))))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8sub [Loc b k,Litv (IntLit i)] =
        byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n i, vs = [Loc b n,Litv (IntLit i)] := by
      popVal; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨b,n,i,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := li hr
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      if i < 0 then none
      else if Num (ABS (I i)) ≥ LENGTH ws then none
      else some (.inl (Rval (Litv (Word8 (EL (Num (ABS (I i))) ws)))))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8sub_unsafe [Loc b k,Litv (IntLit i)] =
        byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n, vs = [Loc b n] := by
      popVal; endArgs
      exact ⟨_,_,rfl⟩
    obtain ⟨b,n,rfl⟩ := shape
    rcases ws with _|⟨x,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨m,rfl,hm⟩ := locShape hr.1
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      some (.inl (Rval (Litv (IntLit (int_of_num (LENGTH ws))))))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8length [Loc b k] =
        byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n i w, vs = [Loc b n,Litv (IntLit i),Litv (Word8 w)] := by
      popVal; popLit; popLit; endArgs
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨b,n,i,w,rfl⟩ := shape
    obtain ⟨m,y,rfl,hm,hy⟩ := lix hr
    cases litShape hy
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      if i < 0 then some (.inl (Rerr (Rraise sub_exn_v)))
      else if Num (ABS (I i)) ≥ LENGTH ws then some (.inl (Rerr (Rraise sub_exn_v)))
      else some (.inr (LUPDATE w (Num (ABS (I i))) ws))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8update [Loc b k,Litv (IntLit i),Litv (Word8 w)] =
        byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n i w, vs = [Loc b n,Litv (IntLit i),Litv (Word8 w)] := by
      popVal; popLit; popLit; endArgs
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨b,n,i,w,rfl⟩ := shape
    obtain ⟨m,y,rfl,hm,hy⟩ := lix hr
    cases litShape hy
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      if i < 0 then none
      else if Num (ABS (I i)) ≥ LENGTH ws then none
      else some (.inr (LUPDATE w (Num (ABS (I i))) ws))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8update_unsafe [Loc b k,Litv (IntLit i),Litv (Word8 w)] =
        byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n i, vs = [Loc b n,Litv (IntLit i)] := by
      popVal; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨b,n,i,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := li hr
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
        some (.inl (Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8)))))
      else some (.inl (Rerr (Rraise sub_exn_v)))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8subBit [Loc b k,Litv (IntLit i)] =
        byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n i, vs = [Loc b n,Litv (IntLit i)] := by
      popVal; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨b,n,i,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := li hr
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
        some (.inl (Rval (Boolv (fcp_index (EL (Num i / 8) ws) (Num i % 8)))))
      else none
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8subBit_unsafe [Loc b k,Litv (IntLit i)] =
        byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n i x, vs = [Loc b n,Litv (IntLit i),x] := by
      popVal; popLit; popAny; endArgs
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨b,n,i,x,rfl⟩ := shape
    obtain ⟨m,y,rfl,hm,hy⟩ := lix hr
    let F : v → List word8 → Option (result v v ⊕ List word8) := fun x ws =>
      if ¬ (x = Boolv True ∨ x = Boolv False) then none
      else if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) then
        some (.inr (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) ws)) (Num i / 8) ws))
      else some (.inl (Rerr (Rraise sub_exn_v)))
    have app (u : state φ) k x : do_app (u.refs,u.ffi) Aw8updateBit [Loc b k,Litv (IntLit i),x] =
        byteStep (F x) k u.refs u.ffi := by
      unfold F
      byteEq
    have same : F x = F y := by
      unfold F
      simp only [v_rel_Boolv fr pe x y _ hy]
    rw [app] at h ⊢
    rw [same] at h
    refine byteSim (F y) ?_ hs hm h
    intro ws r
    unfold F
    repeat' split
    all_goals first | (intro e; cases e; done) | (intro e; cases e; trivial)
  · have shape : ∃ b n i x, vs = [Loc b n,Litv (IntLit i),x] := by
      popVal; popLit; popAny; endArgs
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨b,n,i,x,rfl⟩ := shape
    obtain ⟨m,y,rfl,hm,hy⟩ := lix hr
    let F : v → List word8 → Option (result v v ⊕ List word8) := fun x ws =>
      if 0 ≤ i ∧ i < 8 * (LENGTH ws : Int) ∧ (x = Boolv True ∨ x = Boolv False) then
        some (.inr (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) ws)) (Num i / 8) ws))
      else none
    have app (u : state φ) k x : do_app (u.refs,u.ffi) Aw8updateBit_unsafe [Loc b k,Litv (IntLit i),x] =
        byteStep (F x) k u.refs u.ffi := by
      unfold F
      byteEq
    have same : F x = F y := by
      unfold F
      simp only [v_rel_Boolv fr pe x y _ hy]
    rw [app] at h ⊢
    rw [same] at h
    refine byteSim (F y) ?_ hs hm h
    intro ws r
    unfold F
    repeat' split
    all_goals first | (intro e; cases e; done) | (intro e; cases e; trivial)
  · have shape : ∃ i j w b n, vs = [Litv (IntLit i),Litv (IntLit j),Litv (Word8 w),Loc b n] := by
      popLit; popLit; popLit; popVal; endArgs
      exact ⟨_,_,_,_,_,rfl⟩
    obtain ⟨i,j,w,b,n,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := scan hr
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      if 0 ≤ i ∧ i ≤ (LENGTH ws : Int) ∧ 0 ≤ j ∧ j ≤ (LENGTH ws : Int) then
        some (.inl (Rval (Litv (IntLit ((if Num j ≤ Num i then Num j else Num i +
              LENGTH (SPLITP (fun x => x = w) (DROP (Num i) (TAKE (Num j) ws))).1 : Nat) : Int)))))
      else some (.inl (Rerr (Rraise sub_exn_v)))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8ScanEq
        [Litv (IntLit i),Litv (IntLit j),Litv (Word8 w),Loc b k] = byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ i j w b n, vs = [Litv (IntLit i),Litv (IntLit j),Litv (Word8 w),Loc b n] := by
      popLit; popLit; popLit; popVal; endArgs
      exact ⟨_,_,_,_,_,rfl⟩
    obtain ⟨i,j,w,b,n,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := scan hr
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      if 0 ≤ i ∧ i ≤ (LENGTH ws : Int) ∧ 0 ≤ j ∧ j ≤ (LENGTH ws : Int) then
        some (.inl (Rval (Litv (IntLit ((if Num j ≤ Num i then Num j else Num i +
              LENGTH (SPLITP (fun x => x ≠ w) (DROP (Num i) (TAKE (Num j) ws))).1 : Nat) : Int)))))
      else some (.inl (Rerr (Rraise sub_exn_v)))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Aw8ScanNeq
        [Litv (IntLit i),Litv (IntLit j),Litv (Word8 w),Loc b k] = byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n i, vs = [Loc b n,Litv (StrLit i)] := by
      popVal; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨b,n,i,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := li hr
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      match xor_bytes (MAP (n2w ∘ ORD) (explode i)) ws with
      | none => none
      | some k => some (.inr k)
    have app (u : state φ) k : do_app (u.refs,u.ffi) XorAw8Str_unsafe [Loc b k,Litv (StrLit i)] =
        byteStep F k u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h

/- HOL4: op = CopyStrStr ∨ op = CopyStrAw8 ∨ op = CopyAw8Str ∨ op = CopyAw8Aw8 ∨
  op = CopyVecVec ∨ op = CopyVecArr ∨ op = CopyArrVec ∨ op = CopyArrArr ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_copy {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = CopyStrStr ∨ op = CopyStrAw8 ∨ op = CopyAw8Str ∨ op = CopyAw8Aw8 ∨
      op = CopyVecVec ∨ op = CopyVecArr ∨ op = CopyArrVec ∨ op = CopyArrArr →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs1 ffi1 r ws ho ⟨h,hs,hr⟩
  have three {x i j} (hv : LIST_REL (v_rel fr pe) [x,Litv i,Litv j] ws) :
      ∃ y, ws = [y,Litv i,Litv j] ∧ v_rel fr pe x y := by
    rcases ws with _|⟨x,_|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hv
    cases litShape hv.2.1
    cases litShape hv.2.2.1
    exact ⟨_,rfl,hv.1⟩
  have five {x i j b n k} (hv : LIST_REL (v_rel fr pe) [x,Litv i,Litv j,Loc b n,Litv k] ws) :
      ∃ y m, ws = [y,Litv i,Litv j,Loc b m,Litv k] ∧ v_rel fr pe x y ∧ FLOOKUP fr n = some m := by
    rcases ws with _|⟨x,_|⟨y,_|⟨z,_|⟨w,_|⟨u,_|⟨_,_⟩⟩⟩⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hv
    cases litShape hv.2.1
    cases litShape hv.2.2.1
    obtain ⟨m,rfl,hm⟩ := locShape hv.2.2.2.1
    cases litShape hv.2.2.2.2.1
    exact ⟨_,_,rfl,hv.1,hm⟩
  have same := state_rel_update_ffi H G C fr pe s t s.refs t.refs s.ffi hs
  have sub : SUBMAP fr fr := fun _ k => ⟨k,rfl⟩
  have onto (i j k : Int) (xs ys : List v) (p : LIST_REL (v_rel fr pe) xs ys) (as bs)
      (q : LIST_REL (v_rel fr pe) as bs) :
      answers fr pe
        (match copy_array (xs,i) j (some (as,k)) with
         | none => some (.inl (Rerr (Rraise sub_exn_v)))
         | some l => some (.inr l))
        (match copy_array (ys,i) j (some (bs,k)) with
         | none => some (.inl (Rerr (Rraise sub_exn_v)))
         | some l => some (.inr l)) := by
    obtain ⟨_,_,c,d⟩ := copy_array_rel_imp xs i j
      ((copy_array (xs,i) j (some (as,k))).getD []) (v_rel fr pe) ys as k bs
    cases e : copy_array (xs,i) j (some (as,k)) with
    | none =>
      rw [d ⟨e,p,q⟩]
      exact ⟨_,rfl,v_rel_data_v_refl fr pe sub_exn_v (by trivial)⟩
    | some l =>
      rw [e] at c
      obtain ⟨l',e',p'⟩ := c ⟨rfl,p,q⟩
      rw [e']
      exact ⟨_,rfl,p'⟩
  have out (i j : Int) (xs ys : List v) (p : LIST_REL (v_rel fr pe) xs ys) :
      res_rel (v_rel fr pe) (v_rel fr pe)
        (match copy_array (xs,i) j none with
         | none => Rerr (Rraise sub_exn_v)
         | some l => Rval (Vectorv l))
        (match copy_array (ys,i) j none with
         | none => Rerr (Rraise sub_exn_v)
         | some l => Rval (Vectorv l)) := by
    obtain ⟨c,d,_,_⟩ := copy_array_rel_imp xs i j
      ((copy_array (xs,i) j none).getD []) (v_rel fr pe) ys [] 0 []
    cases e : copy_array (xs,i) j none with
    | none =>
      rw [d ⟨e,p⟩]
      exact v_rel_data_v_refl fr pe sub_exn_v (by trivial)
    | some l =>
      rw [e] at c
      obtain ⟨l',e',p'⟩ := c ⟨rfl,p⟩
      rw [e']
      exact (valueShape ..).mpr ⟨_,rfl,p'⟩
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have shape : ∃ a i j, vs = [Litv (StrLit a),Litv (IntLit i),Litv (IntLit j)] := by
      popLit; popLit; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨a,i,j,rfl⟩ := shape
    obtain ⟨y,rfl,hy⟩ := three hr
    cases litShape hy
    delta do_app at h ⊢
    dsimp only at h ⊢
    cases h
    rw [hs.2.1]
    refine ⟨fr,_,_,rfl,sub,same,plainRel _ _ _ ?_⟩
    split <;> trivial
  · have shape : ∃ a i j b n k, vs = [Litv (StrLit a),Litv (IntLit i),Litv (IntLit j),Loc b n,Litv (IntLit k)] := by
      popLit; popLit; popLit; popVal; popLit; endArgs
      exact ⟨_,_,_,_,_,_,rfl⟩
    obtain ⟨a,i,j,b,n,k,rfl⟩ := shape
    obtain ⟨y,m,rfl,hy,hm⟩ := five hr
    cases litShape hy
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      match copy_array (explode a,i) j (some (ws_to_chars ws,k)) with
      | none => some (.inl (Rerr (Rraise sub_exn_v)))
      | some cs => some (.inr (chars_to_ws cs))
    have app (u : state φ) l : do_app (u.refs,u.ffi) CopyStrAw8
        [Litv (StrLit a),Litv (IntLit i),Litv (IntLit j),Loc b l,Litv (IntLit k)] = byteStep F l u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ b n i j, vs = [Loc b n,Litv (IntLit i),Litv (IntLit j)] := by
      popVal; popLit; popLit; endArgs
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨b,n,i,j,rfl⟩ := shape
    obtain ⟨y,rfl,hy⟩ := three hr
    obtain ⟨m,rfl,hm⟩ := locShape hy
    let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
      some (.inl (match copy_array (ws,i) j none with
      | none => Rerr (Rraise sub_exn_v)
      | some cs => Rval (Litv (StrLit (implode (ws_to_chars cs))))))
    have app (u : state φ) l : do_app (u.refs,u.ffi) CopyAw8Str
        [Loc b l,Litv (IntLit i),Litv (IntLit j)] = byteStep F l u.refs u.ffi := by
      unfold F
      byteEq
    byteEnd F app hs hm h
  · have shape : ∃ c n i j b l k, vs = [Loc c n,Litv (IntLit i),Litv (IntLit j),Loc b l,Litv (IntLit k)] := by
      popVal; popLit; popLit; popVal; popLit; endArgs
      exact ⟨_,_,_,_,_,_,_,rfl⟩
    obtain ⟨c,n,i,j,b,l,k,rfl⟩ := shape
    obtain ⟨y,m,rfl,hy,hm⟩ := five hr
    obtain ⟨p,rfl,hp⟩ := locShape hy
    cases hl : store_lookup n s.refs with
    | none =>
      delta do_app at h
      simp only [hl] at h
      contradiction
    | some z =>
      cases z with
      | W8array as =>
        have hl' := state_rel_lookup_W8array H G C fr pe s t n p as ⟨hs,hp,hl⟩
        let F : List word8 → Option (result v v ⊕ List word8) := fun ws =>
          match copy_array (as,i) j (some (ws,k)) with
          | none => some (.inl (Rerr (Rraise sub_exn_v)))
          | some cs => some (.inr cs)
        have app (u : state φ) p l (hu : store_lookup p u.refs = some (W8array as)) :
            do_app (u.refs,u.ffi) CopyAw8Aw8
            [Loc c p,Litv (IntLit i),Litv (IntLit j),Loc b l,Litv (IntLit k)] = byteStep F l u.refs u.ffi := by
          unfold F byteStep
          delta do_app
          simp only [hu]
          generalize store_lookup l _ = q
          rcases q with _ | (_ | _ | _ | _) <;> try rfl
          dsimp only
          grind
        rw [app _ _ _ hl] at h
        rw [app _ _ _ hl']
        refine byteSim F ?_ hs hm h
        intro ws r
        unfold F
        split <;> intro e <;> cases e
        trivial
      | _ =>
        delta do_app at h
        simp only [hl] at h
        contradiction
  · have shape : ∃ a i j, vs = [Vectorv a,Litv (IntLit i),Litv (IntLit j)] := by
      popVal; popLit; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨a,i,j,rfl⟩ := shape
    obtain ⟨y,rfl,hy⟩ := three hr
    obtain ⟨m,rfl,hm⟩ := vecShape hy
    delta do_app at h ⊢
    dsimp only at h ⊢
    cases h
    rw [hs.2.1]
    exact ⟨fr,_,_,rfl,sub,same,out _ _ _ _ hm⟩
  · have shape : ∃ a i j b n k, vs = [Vectorv a,Litv (IntLit i),Litv (IntLit j),Loc b n,Litv (IntLit k)] := by
      popVal; popLit; popLit; popVal; popLit; endArgs
      exact ⟨_,_,_,_,_,_,rfl⟩
    obtain ⟨a,i,j,b,n,k,rfl⟩ := shape
    obtain ⟨y,m,rfl,hy,hm⟩ := five hr
    obtain ⟨d,rfl,hd⟩ := vecShape hy
    let F : List v → List v → Option (result v v ⊕ List v) := fun a ws =>
      match copy_array (a,i) j (some (ws,k)) with
      | none => some (.inl (Rerr (Rraise sub_exn_v)))
      | some cs => some (.inr cs)
    have app (u : state φ) l a : do_app (u.refs,u.ffi) CopyVecArr
        [Vectorv a,Litv (IntLit i),Litv (IntLit j),Loc b l,Litv (IntLit k)] = arrayStep (F a) l u.refs u.ffi := by
      unfold F
      arrayEq
    rw [app] at h ⊢
    exact arraySim (F a) (F d) (onto i j k a d hd) hs hm h
  · have shape : ∃ b n i j, vs = [Loc b n,Litv (IntLit i),Litv (IntLit j)] := by
      popVal; popLit; popLit; endArgs
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨b,n,i,j,rfl⟩ := shape
    obtain ⟨y,rfl,hy⟩ := three hr
    obtain ⟨m,rfl,hm⟩ := locShape hy
    let F : List v → Option (result v v ⊕ List v) := fun ws =>
      some (.inl (match copy_array (ws,i) j none with
      | none => Rerr (Rraise sub_exn_v)
      | some cs => Rval (Vectorv cs)))
    have app (u : state φ) l : do_app (u.refs,u.ffi) CopyArrVec
        [Loc b l,Litv (IntLit i),Litv (IntLit j)] = arrayStep F l u.refs u.ffi := by
      unfold F
      arrayEq
    rw [app] at h ⊢
    exact arraySim F F (fun xs ys p => ⟨_,rfl,out i j xs ys p⟩) hs hm h
  · have shape : ∃ c n i j b l k, vs = [Loc c n,Litv (IntLit i),Litv (IntLit j),Loc b l,Litv (IntLit k)] := by
      popVal; popLit; popLit; popVal; popLit; endArgs
      exact ⟨_,_,_,_,_,_,_,rfl⟩
    obtain ⟨c,n,i,j,b,l,k,rfl⟩ := shape
    obtain ⟨y,m,rfl,hy,hm⟩ := five hr
    obtain ⟨p,rfl,hp⟩ := locShape hy
    cases hl : store_lookup n s.refs with
    | none =>
      delta do_app at h
      simp only [hl] at h
      contradiction
    | some z =>
      cases z with
      | Varray as =>
        obtain ⟨bs,hl',hb⟩ := state_rel_lookup_Varray H G C fr pe s t n p as ⟨hs,hp,hl⟩
        let F : List v → List v → Option (result v v ⊕ List v) := fun as ws =>
          match copy_array (as,i) j (some (ws,k)) with
          | none => some (.inl (Rerr (Rraise sub_exn_v)))
          | some cs => some (.inr cs)
        have app (u : state φ) p l as (hu : store_lookup p u.refs = some (Varray as)) :
            do_app (u.refs,u.ffi) CopyArrArr
            [Loc c p,Litv (IntLit i),Litv (IntLit j),Loc b l,Litv (IntLit k)] = arrayStep (F as) l u.refs u.ffi := by
          unfold F arrayStep
          delta do_app
          simp only [hu]
          generalize store_lookup l _ = q
          rcases q with _ | (_ | _ | _ | _) <;> try rfl
          dsimp only
          grind
        rw [app _ _ _ _ hl] at h
        rw [app _ _ _ _ hl']
        exact arraySim (F as) (F bs) (onto i j k as bs hb) hs hm h
      | _ =>
        delta do_app at h
        simp only [hl] at h
        contradiction

/- HOL4: op = Implode ∨ op = Explode ∨ op = Strsub ∨ op = Strsub_unsafe ∨
  op = Strlen ∨ op = Strcat ∨ op = StrScanEq ∨ op = StrScanNeq ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
set_option maxHeartbeats 4500000 in
theorem op_str {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = Implode ∨ op = Explode ∨ op = Strsub ∨ op = Strsub_unsafe ∨
      op = Strlen ∨ op = Strcat ∨ op = StrScanEq ∨ op = StrScanNeq →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs1 ffi1 r ws ho ⟨h,hs,hr⟩
  have literals (xs : List lit) (ys : List v)
      (rel : LIST_REL (v_rel fr pe) (xs.map Litv) ys) : ys = xs.map Litv := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [LIST_REL]
    | cons x xs ih =>
      cases ys with
      | nil => exact False.elim rel
      | cons y ys =>
        have hy : y = Litv x := (valueShape ..).mp rel.1
        exact congr (congrArg List.cons hy) (ih ys rel.2)
  have same := state_rel_update_ffi H G C fr pe s t s.refs t.refs s.ffi hs
  have sub : SUBMAP fr fr := fun _ k => ⟨k,rfl⟩
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases vs with _|⟨x,_|⟨_,_⟩⟩ <;> try (change none = some _ at h; contradiction)
    rcases ws with _|⟨y,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    delta do_app at h ⊢
    dsimp only at h ⊢
    split at h <;> try contradiction
    rename_i cs hc
    have hy := v_rel_v_to_char_list _ _ _ _ _ ⟨hc,hr.1⟩
    cases h
    rw [hy,hs.2.1]
    exact ⟨fr,_,_,rfl,sub,same,v_rel_data_v_refl fr pe (Litv _) (by trivial)⟩
  · have shape : ∃ a, vs = [Litv (StrLit a)] := by
      rcases vs with _|⟨x,_|⟨_,_⟩⟩ <;> try (change none = some _ at h; contradiction)
      cases x <;> try (change none = some _ at h; contradiction)
      rename_i l
      cases l <;> try (change none = some _ at h; contradiction)
      exact ⟨_,rfl⟩
    obtain ⟨a,rfl⟩ := shape
    have he := literals [StrLit a] ws hr
    subst ws
    dsimp only [List.map]
    delta do_app at h ⊢
    dsimp only at h ⊢
    rw [hs.2.1]
    repeat' (split at h <;> try simp only [*])
    all_goals
      first | contradiction | cases h
    all_goals
      refine ⟨fr,_,_,rfl,sub,same,?_⟩
      simp only [res_rel]
      apply v_rel_data_v_refl
      first
      | trivial
      | rw [data_v_list_to_v]
        apply (Aux.EVERY_iff _ _).mpr
        intro x hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        trivial
  · have shape : ∃ a b, vs = [Litv (StrLit a), Litv (IntLit b)] := by
      rcases vs with _|⟨x0,t1⟩ <;> try (change none = some _ at h; contradiction)
      cases x0 <;> try (change none = some _ at h; contradiction)
      rename_i l0
      cases l0 <;> try (change none = some _ at h; contradiction)
      rcases t1 with _|⟨x1,t2⟩ <;> try (change none = some _ at h; contradiction)
      cases x1 <;> try (change none = some _ at h; contradiction)
      rename_i l1
      cases l1 <;> try (change none = some _ at h; contradiction)
      cases t2 <;> try (change none = some _ at h; contradiction)
      exact ⟨_,_,rfl⟩
    obtain ⟨a,b,rfl⟩ := shape
    have he := literals [StrLit a, IntLit b] ws hr
    subst ws
    dsimp only [List.map]
    delta do_app at h ⊢
    dsimp only at h ⊢
    rw [hs.2.1]
    repeat' (split at h <;> try simp only [*])
    all_goals
      first | contradiction | cases h
    all_goals
      refine ⟨fr,_,_,rfl,sub,same,?_⟩
      simp only [res_rel]
      apply v_rel_data_v_refl
      first
      | trivial
      | rw [data_v_list_to_v]
        apply (Aux.EVERY_iff _ _).mpr
        intro x hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        trivial
  · have shape : ∃ a b, vs = [Litv (StrLit a), Litv (IntLit b)] := by
      rcases vs with _|⟨x0,t1⟩ <;> try (change none = some _ at h; contradiction)
      cases x0 <;> try (change none = some _ at h; contradiction)
      rename_i l0
      cases l0 <;> try (change none = some _ at h; contradiction)
      rcases t1 with _|⟨x1,t2⟩ <;> try (change none = some _ at h; contradiction)
      cases x1 <;> try (change none = some _ at h; contradiction)
      rename_i l1
      cases l1 <;> try (change none = some _ at h; contradiction)
      cases t2 <;> try (change none = some _ at h; contradiction)
      exact ⟨_,_,rfl⟩
    obtain ⟨a,b,rfl⟩ := shape
    have he := literals [StrLit a, IntLit b] ws hr
    subst ws
    dsimp only [List.map]
    delta do_app at h ⊢
    dsimp only at h ⊢
    rw [hs.2.1]
    repeat' (split at h <;> try simp only [*])
    all_goals
      first | contradiction | cases h
    all_goals
      refine ⟨fr,_,_,rfl,sub,same,?_⟩
      simp only [res_rel]
      apply v_rel_data_v_refl
      first
      | trivial
      | rw [data_v_list_to_v]
        apply (Aux.EVERY_iff _ _).mpr
        intro x hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        trivial
  · have shape : ∃ a, vs = [Litv (StrLit a)] := by
      rcases vs with _|⟨x0,t1⟩ <;> try (change none = some _ at h; contradiction)
      cases x0 <;> try (change none = some _ at h; contradiction)
      rename_i l0
      cases l0 <;> try (change none = some _ at h; contradiction)
      cases t1 <;> try (change none = some _ at h; contradiction)
      exact ⟨_,rfl⟩
    obtain ⟨a,rfl⟩ := shape
    have he := literals [StrLit a] ws hr
    subst ws
    dsimp only [List.map]
    delta do_app at h ⊢
    dsimp only at h ⊢
    rw [hs.2.1]
    repeat' (split at h <;> try simp only [*])
    all_goals
      first | contradiction | cases h
    all_goals
      refine ⟨fr,_,_,rfl,sub,same,?_⟩
      simp only [res_rel]
      apply v_rel_data_v_refl
      first
      | trivial
      | rw [data_v_list_to_v]
        apply (Aux.EVERY_iff _ _).mpr
        intro x hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        trivial
  · rcases vs with _|⟨x,_|⟨_,_⟩⟩ <;> try (change none = some _ at h; contradiction)
    rcases ws with _|⟨y,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    delta do_app at h ⊢
    dsimp only at h ⊢
    split at h <;> try contradiction
    rename_i xs hx
    split at h <;> try contradiction
    rename_i str hstr
    obtain ⟨ys,hy,hrel⟩ := v_rel_v_to_list _ _ _ _ _ ⟨hx,hr.1⟩
    have hz := v_rel_vs_to_string _ _ _ _ _ ⟨hstr,hrel⟩
    cases h
    simp only [hy,hz,hs.2.1]
    exact ⟨fr,_,_,rfl,sub,same,v_rel_data_v_refl fr pe (Litv _) (by trivial)⟩
  · have shape : ∃ a b c d, vs = [Litv (IntLit a), Litv (IntLit b), Litv (ast.Char c), Litv (StrLit d)] := by
      rcases vs with _|⟨x0,t1⟩ <;> try (change none = some _ at h; contradiction)
      cases x0 <;> try (change none = some _ at h; contradiction)
      rename_i l0
      cases l0 <;> try (change none = some _ at h; contradiction)
      rcases t1 with _|⟨x1,t2⟩ <;> try (change none = some _ at h; contradiction)
      cases x1 <;> try (change none = some _ at h; contradiction)
      rename_i l1
      cases l1 <;> try (change none = some _ at h; contradiction)
      rcases t2 with _|⟨x2,t3⟩ <;> try (change none = some _ at h; contradiction)
      cases x2 <;> try (change none = some _ at h; contradiction)
      rename_i l2
      cases l2 <;> try (change none = some _ at h; contradiction)
      rcases t3 with _|⟨x3,t4⟩ <;> try (change none = some _ at h; contradiction)
      cases x3 <;> try (change none = some _ at h; contradiction)
      rename_i l3
      cases l3 <;> try (change none = some _ at h; contradiction)
      cases t4 <;> try (change none = some _ at h; contradiction)
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨a,b,c,d,rfl⟩ := shape
    have he := literals [IntLit a, IntLit b, ast.Char c, StrLit d] ws hr
    subst ws
    dsimp only [List.map]
    delta do_app at h ⊢
    dsimp only at h ⊢
    rw [hs.2.1]
    repeat' (split at h <;> try simp only [*])
    all_goals
      first | contradiction | cases h
    all_goals
      refine ⟨fr,_,_,rfl,sub,same,?_⟩
      simp only [res_rel]
      apply v_rel_data_v_refl
      first
      | trivial
      | rw [data_v_list_to_v]
        apply (Aux.EVERY_iff _ _).mpr
        intro x hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        trivial
  · have shape : ∃ a b c d, vs = [Litv (IntLit a), Litv (IntLit b), Litv (ast.Char c), Litv (StrLit d)] := by
      rcases vs with _|⟨x0,t1⟩ <;> try (change none = some _ at h; contradiction)
      cases x0 <;> try (change none = some _ at h; contradiction)
      rename_i l0
      cases l0 <;> try (change none = some _ at h; contradiction)
      rcases t1 with _|⟨x1,t2⟩ <;> try (change none = some _ at h; contradiction)
      cases x1 <;> try (change none = some _ at h; contradiction)
      rename_i l1
      cases l1 <;> try (change none = some _ at h; contradiction)
      rcases t2 with _|⟨x2,t3⟩ <;> try (change none = some _ at h; contradiction)
      cases x2 <;> try (change none = some _ at h; contradiction)
      rename_i l2
      cases l2 <;> try (change none = some _ at h; contradiction)
      rcases t3 with _|⟨x3,t4⟩ <;> try (change none = some _ at h; contradiction)
      cases x3 <;> try (change none = some _ at h; contradiction)
      rename_i l3
      cases l3 <;> try (change none = some _ at h; contradiction)
      cases t4 <;> try (change none = some _ at h; contradiction)
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨a,b,c,d,rfl⟩ := shape
    have he := literals [IntLit a, IntLit b, ast.Char c, StrLit d] ws hr
    subst ws
    dsimp only [List.map]
    delta do_app at h ⊢
    dsimp only at h ⊢
    rw [hs.2.1]
    repeat' (split at h <;> try simp only [*])
    all_goals
      first | contradiction | cases h
    all_goals
      refine ⟨fr,_,_,rfl,sub,same,?_⟩
      simp only [res_rel]
      apply v_rel_data_v_refl
      first
      | trivial
      | rw [data_v_list_to_v]
        apply (Aux.EVERY_iff _ _).mpr
        intro x hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        trivial


/- HOL4: op = ListAppend ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_lists {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = ListAppend →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs f r ws rfl ⟨h,hs,hr⟩
  have app (st : state φ) (x y) : do_app (st.refs,st.ffi) ListAppend [x,y] =
      match v_to_list x,v_to_list y with
      | some xs,some ys => some ((st.refs,st.ffi),Rval (list_to_v (xs ++ ys)))
      | _,_ => none := by rfl
  rcases vs with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> try (change none = some _ at h; contradiction)
  rw [app] at h
  split at h <;> try contradiction
  rename_i xs ys hx hy
  cases h
  rcases ws with _|⟨u,_|⟨w,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
  obtain ⟨us,hu,hu'⟩ := v_rel_v_to_list fr pe x xs u ⟨hx,hr.1⟩
  obtain ⟨zs,hz,hz'⟩ := v_rel_v_to_list fr pe y ys w ⟨hy,hr.2.1⟩
  have both : LIST_REL (v_rel fr pe) (xs ++ ys) (us ++ zs) := by
    clear hx hu
    induction xs generalizing us with
    | nil => cases us <;> first | exact hz' | contradiction
    | cons x xs ih =>
      cases us <;> first | contradiction | exact ⟨hu'.1,ih _ hu'.2⟩
  refine ⟨fr,t.refs,Rval (list_to_v (us ++ zs)),?_,fun _ h => ⟨h,rfl⟩,
    state_rel_update_ffi H G C fr pe s t _ _ _ hs,v_rel_list_to_v _ _ _ _ both⟩
  rw [app,hu,hz,hs.2.1]

/- HOL4: op = VfromList ∨ op = Vsub ∨ op = Vsub_unsafe ∨ op = Vlength ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_vectors {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = VfromList ∨ op = Vsub ∨ op = Vsub_unsafe ∨ op = Vlength →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs f r ws ho ⟨h,hs,hr⟩
  have len {xs ys} (p : LIST_REL (v_rel fr pe) xs ys) : LENGTH ys = LENGTH xs := by
    induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH]
  have elem (n : Nat) {xs ys} (p : LIST_REL (v_rel fr pe) xs ys) (hn : n < LENGTH xs) :
      v_rel fr pe (EL n xs) (EL n ys) := by
    induction n generalizing xs ys with
    | zero =>
      cases xs <;> cases ys <;> simp [LIST_REL,LENGTH] at p hn
      exact p.1
    | succ n ih =>
      cases xs <;> cases ys <;> simp [LIST_REL,LENGTH] at p hn
      exact ih p.2 hn
  rcases ho with rfl | rfl | rfl | rfl
  · rcases vs with _|⟨x,_|⟨_,_⟩⟩ <;> try (change none = some _ at h; contradiction)
    rcases ws with _|⟨y,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    have app (st : state φ) x : do_app (st.refs,st.ffi) VfromList [x] =
        match v_to_list x with
        | some l => some ((st.refs,st.ffi),Rval (Vectorv l))
        | none => none := by rfl
    rw [app] at h
    split at h <;> try contradiction
    rename_i xs hx
    cases h
    obtain ⟨ys,hy,p⟩ := v_rel_v_to_list fr pe x xs y ⟨hx,hr.1⟩
    rw [app,hy,hs.2.1]
    exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
      (valueShape fr pe (Vectorv xs) (Vectorv ys)).mpr ⟨ys,rfl,p⟩⟩
  · rcases vs with _ | ⟨x,rest⟩ <;> try (change none = some _ at h; contradiction)
    cases x <;> try (change none = some _ at h; contradiction)
    rename_i xs
    rcases rest with _ | ⟨y,tail⟩ <;> try (change none = some _ at h; contradiction)
    cases y <;> try (change none = some _ at h; contradiction)
    rename_i lit
    cases lit <;> try (change none = some _ at h; contradiction)
    rename_i i
    cases tail <;> try (change none = some _ at h; contradiction)
    rcases ws with _ | ⟨u,_|⟨w,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨ys,rfl,p⟩ := (valueShape fr pe (Vectorv xs) u).mp hr.1
    have ew : w = Litv (IntLit i) := (valueShape ..).mp hr.2.1
    subst w
    have app (st : state φ) l : do_app (st.refs,st.ffi) Vsub [Vectorv l,Litv (IntLit i)] =
        if i < 0 then some ((st.refs,st.ffi), Rerr (Rraise sub_exn_v))
        else if Num (ABS (I i)) ≥ LENGTH l then some ((st.refs,st.ffi), Rerr (Rraise sub_exn_v))
        else some ((st.refs,st.ffi),Rval (EL (Num (ABS (I i))) l)) := by rfl
    rw [app] at h
    rw [app,len p,hs.2.1]
    split at h
    · rw [if_pos (by assumption)]
      cases h
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
        v_rel_data_v_refl fr pe sub_exn_v (by trivial)⟩
    rw [if_neg (by assumption)]
    split at h
    · rw [if_pos (by assumption)]
      cases h
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
        v_rel_data_v_refl fr pe sub_exn_v (by trivial)⟩
    rename_i hi
    rw [if_neg hi]
    cases h
    exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
      elem _ p (Nat.lt_of_not_ge hi)⟩
  · rcases vs with _ | ⟨x,rest⟩ <;> try (change none = some _ at h; contradiction)
    cases x <;> try (change none = some _ at h; contradiction)
    rename_i xs
    rcases rest with _ | ⟨y,tail⟩ <;> try (change none = some _ at h; contradiction)
    cases y <;> try (change none = some _ at h; contradiction)
    rename_i lit
    cases lit <;> try (change none = some _ at h; contradiction)
    rename_i i
    cases tail <;> try (change none = some _ at h; contradiction)
    rcases ws with _ | ⟨u,_|⟨w,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨ys,rfl,p⟩ := (valueShape fr pe (Vectorv xs) u).mp hr.1
    have ew : w = Litv (IntLit i) := (valueShape ..).mp hr.2.1
    subst w
    have app (st : state φ) l : do_app (st.refs,st.ffi) Vsub_unsafe [Vectorv l,Litv (IntLit i)] =
        if 0 ≤ i ∧ Num i < LENGTH l then some ((st.refs,st.ffi),Rval (EL (Num i) l))
        else none := by rfl
    rw [app] at h
    rw [app,len p,hs.2.1]
    split at h <;> try contradiction
    rename_i hi
    rw [if_pos hi]
    cases h
    exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
      elem _ p hi.2⟩
  · rcases vs with _|⟨x,rest⟩ <;> try (change none = some _ at h; contradiction)
    cases x <;> try (change none = some _ at h; contradiction)
    rename_i xs
    cases rest <;> try (change none = some _ at h; contradiction)
    rcases ws with _|⟨y,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨ys,rfl,p⟩ := (valueShape fr pe (Vectorv xs) y).mp hr.1
    have app (st : state φ) l : do_app (st.refs,st.ffi) Vlength [Vectorv l] =
        some ((st.refs,st.ffi),Rval (Litv (IntLit (int_of_num (LENGTH l))))) := by rfl
    rw [app] at h
    cases h
    rw [app,len p,hs.2.1]
    exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
      v_rel_data_v_refl fr pe (Litv _) (by trivial)⟩

/- HOL4: op = Aalloc ∨ op = AallocEmpty ∨ op = AallocFixed ∨ op = Asub ∨
  op = Asub_unsafe ∨ op = Alength ∨ op = Aupdate ∨ op = Aupdate_unsafe ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_arrays {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = Aalloc ∨ op = AallocEmpty ∨ op = AallocFixed ∨ op = Asub ∨
      op = Asub_unsafe ∨ op = Alength ∨ op = Aupdate ∨ op = Aupdate_unsafe →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs1 ffi1 r ws ho ⟨h,hs,hr⟩
  have li {b n i} (hv : LIST_REL (v_rel fr pe) [Loc b n,Litv i] ws) :
      ∃ m, ws = [Loc b m,Litv i] ∧ FLOOKUP fr n = some m := by
    rcases ws with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hv
    obtain ⟨m,rfl,hm⟩ := locShape hv.1
    cases litShape hv.2.1
    exact ⟨m,rfl,hm⟩
  have lix {b n i x} (hv : LIST_REL (v_rel fr pe) [Loc b n,Litv i,x] ws) :
      ∃ m y, ws = [Loc b m,Litv i,y] ∧ FLOOKUP fr n = some m ∧ v_rel fr pe x y := by
    rcases ws with _|⟨x,_|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hv
    obtain ⟨m,rfl,hm⟩ := locShape hv.1
    cases litShape hv.2.1
    exact ⟨m,_,rfl,hm,hv.2.2.1⟩
  have fresh (xs ys : List v) (p : LIST_REL (v_rel fr pe) xs ys) :
      ∃ fr1 refs2 r2, some ((t.refs ++ [Varray ys],t.ffi),(Rval (Loc True (LENGTH t.refs)) : result v v)) =
          some ((refs2,s.ffi),r2) ∧ SUBMAP fr fr1 ∧
        state_rel H G C fr1 pe {s with refs := s.refs ++ [Varray xs], ffi := s.ffi}
          {t with refs := refs2, ffi := s.ffi} ∧
        res_rel (v_rel fr1 pe) (v_rel fr1 pe) (Rval (Loc True (LENGTH s.refs))) r2 := by
    obtain ⟨g,hg,ht,hk⟩ := state_rel_store_alloc H G C fr pe s t (Varray xs) (Varray ys) ⟨hs,p⟩
    exact ⟨g,_,Rval (Loc True (LENGTH t.refs)),by rw [hs.2.1],hg,state_rel_update_ffi _ _ _ _ _ s t _ _ _ ht,
      (baseClosed g pe).2.2.2.1 _ _ _ hk⟩
  have bad : res_rel (v_rel fr pe) (v_rel fr pe) (Rerr (Rraise sub_exn_v)) (Rerr (Rraise sub_exn_v)) :=
    v_rel_data_v_refl fr pe sub_exn_v (by trivial)
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have shape : ∃ i x, vs = [Litv (IntLit i),x] := by
      popLit; popAny; endArgs
      exact ⟨_,_,rfl⟩
    obtain ⟨i,x,rfl⟩ := shape
    rcases ws with _|⟨x',_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    cases litShape hr.1
    delta do_app at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hi
      rw [if_pos hi,hs.2.1]
      cases h
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,bad⟩
    · rename_i hi
      rw [if_neg hi]
      simp only [store_alloc] at h ⊢
      cases h
      exact fresh _ _ (listReplicate _ hr.2.1)
  · have shape : vs = [Conv none []] := by
      popVal
      rename_i o l
      cases o <;> try noArgs h
      cases l <;> try noArgs h
      endArgs
      rfl
    subst vs
    rcases ws with _|⟨x,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    cases (v_rel_data_v fr pe _ _ (by trivial)).mp hr.1
    delta do_app at h ⊢
    simp only [store_alloc] at h ⊢
    cases h
    exact fresh [] [] trivial
  · have app (u : state φ) l : do_app (u.refs,u.ffi) AallocFixed l =
        some ((u.refs ++ [Varray l],u.ffi),Rval (Loc True (LENGTH u.refs))) := by
      rfl
    rw [app] at h ⊢
    cases h
    exact fresh _ _ hr
  · have shape : ∃ b n i, vs = [Loc b n,Litv (IntLit i)] := by
      popVal; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨b,n,i,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := li hr
    let F : List v → Option (result v v ⊕ List v) := fun ws =>
      if i < 0 then some (.inl (Rerr (Rraise sub_exn_v)))
      else if Num (ABS (I i)) ≥ LENGTH ws then some (.inl (Rerr (Rraise sub_exn_v)))
      else some (.inl (Rval (EL (Num (ABS (I i))) ws)))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Asub [Loc b k,Litv (IntLit i)] =
        arrayStep F k u.refs u.ffi := by
      unfold F
      arrayEq
    rw [app] at h ⊢
    refine arraySim F F ?_ hs hm h
    intro xs ys p
    unfold F
    rw [listLength p]
    split
    · exact ⟨_,rfl,bad⟩
    · split
      · exact ⟨_,rfl,bad⟩
      · exact ⟨_,rfl,listEl _ p (by omega)⟩
  · have shape : ∃ b n i, vs = [Loc b n,Litv (IntLit i)] := by
      popVal; popLit; endArgs
      exact ⟨_,_,_,rfl⟩
    obtain ⟨b,n,i,rfl⟩ := shape
    obtain ⟨m,rfl,hm⟩ := li hr
    let F : List v → Option (result v v ⊕ List v) := fun ws =>
      if i < 0 then none
      else if Num (ABS (I i)) ≥ LENGTH ws then none
      else some (.inl (Rval (EL (Num (ABS (I i))) ws)))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Asub_unsafe [Loc b k,Litv (IntLit i)] =
        arrayStep F k u.refs u.ffi := by
      unfold F
      arrayEq
    rw [app] at h ⊢
    refine arraySim F F ?_ hs hm h
    intro xs ys p
    unfold F
    rw [listLength p]
    split
    · trivial
    · split
      · trivial
      · exact ⟨_,rfl,listEl _ p (by omega)⟩
  · have shape : ∃ b n, vs = [Loc b n] := by
      popVal; endArgs
      exact ⟨_,_,rfl⟩
    obtain ⟨b,n,rfl⟩ := shape
    rcases ws with _|⟨x,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨m,rfl,hm⟩ := locShape hr.1
    let F : List v → Option (result v v ⊕ List v) := fun ws =>
      some (.inl (Rval (Litv (IntLit (int_of_num (LENGTH ws))))))
    have app (u : state φ) k : do_app (u.refs,u.ffi) Alength [Loc b k] =
        arrayStep F k u.refs u.ffi := by
      unfold F
      arrayEq
    rw [app] at h ⊢
    refine arraySim F F ?_ hs hm h
    intro xs ys p
    unfold F
    rw [listLength p]
    exact ⟨_,rfl,v_rel_data_v_refl fr pe (Litv _) (by trivial)⟩
  · have shape : ∃ b n i x, vs = [Loc b n,Litv (IntLit i),x] := by
      popVal; popLit; popAny; endArgs
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨b,n,i,x,rfl⟩ := shape
    obtain ⟨m,y,rfl,hm,hy⟩ := lix hr
    let F : v → List v → Option (result v v ⊕ List v) := fun x ws =>
      if i < 0 then some (.inl (Rerr (Rraise sub_exn_v)))
      else if Num (ABS (I i)) ≥ LENGTH ws then some (.inl (Rerr (Rraise sub_exn_v)))
      else some (.inr (LUPDATE x (Num (ABS (I i))) ws))
    have app (u : state φ) k x : do_app (u.refs,u.ffi) Aupdate [Loc b k,Litv (IntLit i),x] =
        arrayStep (F x) k u.refs u.ffi := by
      unfold F
      arrayEq
    rw [app] at h ⊢
    refine arraySim (F x) (F y) ?_ hs hm h
    intro xs ys p
    unfold F
    rw [listLength p]
    split
    · exact ⟨_,rfl,bad⟩
    · split
      · exact ⟨_,rfl,bad⟩
      · exact ⟨_,rfl,listUpdate _ p hy⟩
  · have shape : ∃ b n i x, vs = [Loc b n,Litv (IntLit i),x] := by
      popVal; popLit; popAny; endArgs
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨b,n,i,x,rfl⟩ := shape
    obtain ⟨m,y,rfl,hm,hy⟩ := lix hr
    let F : v → List v → Option (result v v ⊕ List v) := fun x ws =>
      if i < 0 then none
      else if Num (ABS (I i)) ≥ LENGTH ws then none
      else some (.inr (LUPDATE x (Num (ABS (I i))) ws))
    have app (u : state φ) k x : do_app (u.refs,u.ffi) Aupdate_unsafe [Loc b k,Litv (IntLit i),x] =
        arrayStep (F x) k u.refs u.ffi := by
      unfold F
      arrayEq
    rw [app] at h ⊢
    refine arraySim (F x) (F y) ?_ hs hm h
    intro xs ys p
    unfold F
    rw [listLength p]
    split
    · trivial
    · split
      · trivial
      · exact ⟨_,rfl,listUpdate _ p hy⟩

/- HOL4: op = Equality ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_eq {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = Equality →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs f r ws rfl ⟨h,hs,hr⟩
  have app (st : state φ) (x y) : do_app (st.refs,st.ffi) Equality [x,y] =
      match do_eq x y with
      | Eq_type_error => none
      | Eq_val b => some ((st.refs,st.ffi),Rval (Boolv b)) := by
    rfl
  rcases vs with _ | ⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> try (change none = some _ at h; contradiction)
  rw [app] at h
  split at h <;> try contradiction
  rename_i b hb
  cases h
  rcases ws with _ | ⟨u,_|⟨w,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
  have e := state_rel_do_eq H G C fr pe s t x u y w ⟨hs,hr.1,hr.2.1⟩
  refine ⟨fr,t.refs,Rval (Boolv b),?_,fun _ h => ⟨h,rfl⟩,
    state_rel_update_ffi H G C fr pe s t _ _ _ hs,?_⟩
  · rw [app,e,hb,hs.2.1]
  · exact v_rel_data_v_refl fr pe _ (data_v_Boolv b)

/- HOL4: op = PolyCompare ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_poly_compare {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = PolyCompare →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs f r ws rfl ⟨h,hs,hr⟩
  have app (st : state φ) (x y) : do_app (st.refs,st.ffi) PolyCompare [x,y] =
      match do_compare x y with
      | Cmp_type_error => none
      | Cmp_val b => some ((st.refs,st.ffi),Rval (Litv (IntLit b))) := by
    rfl
  rcases vs with _ | ⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> try (change none = some _ at h; contradiction)
  rw [app] at h
  split at h <;> try contradiction
  rename_i b hb
  cases h
  rcases ws with _ | ⟨u,_|⟨w,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
  have e := state_rel_do_compare H G C fr pe s t x u y w ⟨hs,hr.1,hr.2.1⟩
  refine ⟨fr,t.refs,Rval (Litv (IntLit b)),?_,fun _ h => ⟨h,rfl⟩,
    state_rel_update_ffi H G C fr pe s t _ _ _ hs,?_⟩
  · rw [app,e,hb,hs.2.1]
  · exact v_rel_data_v_refl fr pe _ (show data_v (Litv (IntLit b)) from trivial)

/- HOL4: (∃a ty. op = Arith a ty) ∨ (∃ty1 ty2. op = FromTo ty1 ty2) ∨
  (∃test ty. op = Test test ty) ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_arith {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      (∃ a ty, op = Arith a ty) ∨ (∃ ty1 ty2, op = FromTo ty1 ty2) ∨
      (∃ test ty, op = Test test ty) →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs f r ws ho ⟨h,hs,hr⟩
  rcases ho with ⟨a,ty,rfl⟩ | ⟨ty,ty',rfl⟩ | ⟨tst,ty,rfl⟩
  · have app (st : state φ) : do_app (st.refs,st.ffi) (Arith a ty) vs =
        if EVERY (check_type ty) vs then
          match do_arith a ty vs with
          | some (.inr v) => some ((st.refs,st.ffi),Rval v)
          | some (.inl v) => some ((st.refs,st.ffi),Rerr (Rraise v))
          | none => none
        else none := by rfl
    rw [app] at h
    split at h <;> try contradiction
    rename_i hc
    rw [LIST_REL_check_type _ _ _ _ _ ⟨hr,hc⟩,app,if_pos hc]
    split at h <;> try contradiction
    all_goals
      rename_i v hv
      cases h
      rw [hs.2.1]
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
        v_rel_data_v_refl fr pe v (do_arith_data_v _ _ _ _ hv)⟩
  · rcases vs with _ | ⟨x,_|⟨_,_⟩⟩ <;> try (change none = some _ at h; contradiction)
    rcases ws with _ | ⟨y,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    have app (st : state φ) : do_app (st.refs,st.ffi) (FromTo ty ty') [x] =
        if check_type ty x then
          match do_conversion x ty ty' with
          | some (.inr v) => some ((st.refs,st.ffi),Rval v)
          | some (.inl v) => some ((st.refs,st.ffi),Rerr (Rraise v))
          | none => none
        else none := by rfl
    rw [app] at h
    split at h <;> try contradiction
    rename_i hc
    rw [(v_rel_check_type _ _ _ _ _ hr.1).2 hc,app,if_pos hc]
    split at h <;> try contradiction
    all_goals
      rename_i v hv
      cases h
      rw [hs.2.1]
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
        v_rel_data_v_refl fr pe v (do_conversion_data_v _ _ _ _ hv)⟩
  · rcases vs with _ | ⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> try (change none = some _ at h; contradiction)
    rcases ws with _ | ⟨u,_|⟨w,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    have app (st : state φ) (x y) : do_app (st.refs,st.ffi) (Test tst ty) [x,y] =
        match do_test tst ty x y with
        | Eq_type_error => none
        | Eq_val b => some ((st.refs,st.ffi),Rval (Boolv b)) := by rfl
    rw [app] at h
    split at h <;> try contradiction
    rename_i b hb
    cases h
    rw [app,do_test_rel _ _ _ _ _ _ _ _ _ ⟨hr.1,hr.2.1,hb⟩,hs.2.1]
    exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
      v_rel_data_v_refl fr pe _ (data_v_Boolv b)⟩

/- HOL4: (∃a. op = UnsafeIndexArith a) ∨ (∃test. op = UnsafeIndexTest test) ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_unsafe_index {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      (∃ a, op = UnsafeIndexArith a) ∨ (∃ test, op = UnsafeIndexTest test) →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs f r ws ho ⟨h,hs,hr⟩
  have args (i j : Int) (xs : List v)
      (h : LIST_REL (v_rel fr pe) (Litv (IntLit i)::Litv (IntLit j)::xs) ws) :
      ∃ ys, ws = Litv (IntLit i)::Litv (IntLit j)::ys ∧
        unsafe_index_bound t.refs ys = unsafe_index_bound s.refs xs := by
    rcases ws with _|⟨x,_|⟨y,ys⟩⟩ <;> simp only [LIST_REL,and_false] at h
    exact ⟨ys,by rw [show x = Litv (IntLit i) from (valueShape ..).mp h.1,
      show y = Litv (IntLit j) from (valueShape ..).mp h.2.1],
      state_rel_unsafe_index_bound _ _ _ _ _ _ _ _ _ ⟨hs,h.2.2⟩⟩
  rcases ho with ⟨a,rfl⟩ | ⟨test,rfl⟩
  · have app (st : state φ) (l) : do_app (st.refs,st.ffi) (UnsafeIndexArith a) l =
        match do_unsafe_index_arith st.refs a l with
        | some (.inr v) => some ((st.refs,st.ffi),Rval v)
        | some (.inl v) => some ((st.refs,st.ffi),Rerr (Rraise v))
        | none => none := by rfl
    rw [app] at h ⊢
    have sim (z : v ⊕ v) (he : do_unsafe_index_arith s.refs a vs = some z) :
        do_unsafe_index_arith t.refs a ws = some z ∧ data_v (Sum.elim id id z) := by
      unfold do_unsafe_index_arith at he ⊢
      split at he <;> try contradiction
      obtain ⟨ys,rfl,hb⟩ := args _ _ _ hr
      constructor
      · simpa only [hb] using he
      split at he <;> try contradiction
      split at he <;> try contradiction
      split at he <;> try contradiction
      · split at he <;> try contradiction
        cases he
        trivial
      · rename_i exn hp
        cases he
        exact do_arith_data_v _ _ _ _ hp
    split at h <;> try contradiction
    all_goals
      rename_i z hz
      cases h
      obtain ⟨eq,hd⟩ := sim _ hz
      rw [eq,hs.2.1]
      exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
        v_rel_data_v_refl fr pe z hd⟩
  · have app (st : state φ) (l) : do_app (st.refs,st.ffi) (UnsafeIndexTest test) l =
        match do_unsafe_index_test st.refs test l with
        | some b => some ((st.refs,st.ffi),Rval (Boolv b))
        | none => none := by rfl
    rw [app] at h ⊢
    split at h <;> try contradiction
    rename_i b hb
    cases h
    have eq : do_unsafe_index_test t.refs test ws = some b := by
      unfold do_unsafe_index_test at hb ⊢
      split at hb <;> try contradiction
      obtain ⟨ys,rfl,he⟩ := args _ _ _ hr
      simpa only [he] using hb
    rw [eq,hs.2.1]
    exact ⟨fr,_,_,rfl,fun _ k => ⟨k,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,
      v_rel_data_v_refl fr pe _ (data_v_Boolv _)⟩

/- HOL4: op = ConfigGC ∨ (∃n. op = FFI n) ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_ffi {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = ConfigGC ∨ (∃ n, op = FFI n) →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs f r ws (rfl|⟨n,rfl⟩) ⟨h,hs,hr⟩
  · have app (u : state φ) (xs) : do_app (u.refs,u.ffi) ConfigGC xs =
        match xs with
        | [Litv (IntLit _),Litv (IntLit _)] => some ((u.refs,u.ffi),Rval (Conv none []))
        | _ => none := by
      rcases xs with _|⟨x,xs⟩ <;> try rfl
      cases x <;> try rfl
      rename_i l
      cases l <;> try rfl
      rcases xs with _|⟨y,ys⟩ <;> try rfl
      cases y <;> try rfl
      rename_i k
      cases k <;> cases ys <;> rfl
    rw [app] at h
    split at h <;> try contradiction
    cases h
    rcases ws with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    have ex := (valueShape _ _ _ _).mp hr.1
    have ey := (valueShape _ _ _ _).mp hr.2.1
    simp only [shape] at ex ey
    subst x y
    exact ⟨fr,t.refs,Rval (Conv none []),by rw [app,hs.2.1],fun _ h => ⟨h,rfl⟩,
      state_rel_update_ffi _ _ _ _ _ s t _ _ _ hs,v_rel_data_v_refl fr pe (Conv none []) trivial⟩
  · have app (u : state φ) (xs) : do_app (u.refs,u.ffi) (FFI n) xs =
        match xs with
        | [Litv (StrLit conf),Loc _ i] =>
          match store_lookup i u.refs with
          | some (W8array bs) =>
            match call_FFI u.ffi (ExtCall n) (MAP (n2w ∘ ORD) (explode conf)) bs with
            | FFI_return g cs =>
              match store_assign i (W8array cs) u.refs with
              | some l => some ((l,g),Rval (Conv none []))
              | none => none
            | FFI_final out => some ((u.refs,u.ffi),Rerr (Rabort (Rffi_error out)))
          | _ => none
        | _ => none := by
      rcases xs with _|⟨x,xs⟩ <;> try rfl
      cases x <;> try rfl
      rename_i l
      cases l <;> try rfl
      rcases xs with _|⟨y,ys⟩ <;> try rfl
      cases y <;> cases ys <;> rfl
    rw [app] at h
    split at h <;> try contradiction
    rename_i conf b i
    split at h <;> try contradiction
    rename_i bs hb
    rcases ws with _|⟨x,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    have ex : x = Litv (StrLit conf) := (valueShape _ _ _ _).mp hr.1
    subst x
    obtain ⟨j,rfl,hj⟩ := (valueShape _ _ _ _).mp hr.2.1
    have ht := state_rel_lookup_W8array H G C fr pe s t i j bs ⟨hs,hj,hb⟩
    split at h
    · rename_i g cs hc
      split at h <;> try contradiction
      rename_i l hl
      obtain ⟨l',hl',hs'⟩ := state_rel_assign_W8array H G C fr pe s t i j cs l ⟨hs,hj,hl⟩
      cases h
      exact ⟨fr,l',Rval (Conv none []),by rw [app]; simp only [ht,hs.2.1,hc,hl'],
        fun _ h => ⟨h,rfl⟩,state_rel_update_ffi _ _ _ _ _ s t _ _ _ hs',
        v_rel_data_v_refl fr pe (Conv none []) trivial⟩
    · rename_i out hc
      cases h
      exact ⟨fr,t.refs,Rerr (Rabort (Rffi_error out)),by rw [app]; simp only [ht,hs.2.1,hc],
        fun _ h => ⟨h,rfl⟩,state_rel_update_ffi _ _ _ _ _ s t _ _ _ hs,rfl⟩

/- HOL4: op = Env_id ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_env_id {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      op = Env_id →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs refs f r ws rfl ⟨h,hs,hr⟩
  have app (st : state φ) (xs) : do_app (st.refs,st.ffi) Env_id xs =
      match xs with
      | [Env _ (gen,i)] => some ((st.refs,st.ffi),Rval (Conv none [nat_to_v gen,nat_to_v i]))
      | [Conv none [a,b]] => some ((st.refs,st.ffi),Rval (Conv none [a,b]))
      | _ => none := by
    rcases xs with _|⟨x,_|⟨_,_⟩⟩ <;> try rfl
    all_goals cases x <;> try rfl
    all_goals rename_i c l; cases c <;> try rfl
    all_goals rcases l with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> rfl
  rw [app] at h
  split at h <;> try contradiction
  all_goals
    cases h
    rcases ws with _|⟨w,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨z,rfl,hz⟩ := (valueShape _ _ _ _).mp hr.1
  · rw [app,hs.2.1]
    refine ⟨fr,t.refs,_,rfl,fun _ h => ⟨h,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,?_⟩
    apply (baseClosed fr pe).2.1
    exact ⟨(baseClosed fr pe).1 _,(baseClosed fr pe).1 _,trivial⟩
  · rcases z with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hz
    rw [app,hs.2.1]
    refine ⟨fr,t.refs,_,rfl,fun _ h => ⟨h,rfl⟩,state_rel_update_ffi H G C fr pe s t _ _ _ hs,?_⟩
    apply (baseClosed fr pe).2.1
    exact hz

/- HOL4: (∃th_op. op = ThunkOp th_op) ⇒
  do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem op_thunk {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      (∃ th_op, op = ThunkOp th_op) →
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  rintro H G C fr pe s t op vs a f r ws ⟨th,rfl⟩ ⟨h,hs,hr⟩
  have app (u : state φ) xs : do_app (u.refs,u.ffi) (ThunkOp th) xs =
      semanticPrimitives.thunk_op (u.refs,u.ffi) th xs := by rfl
  rw [app] at h ⊢
  unfold semanticPrimitives.thunk_op at h ⊢
  split at h <;> try contradiction
  · rename_i m x
    split at h <;> try contradiction
    rename_i hn
    cases h
    rcases ws with _|⟨y,_|⟨_,_⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    have hb := state_rel_bad_thunk_update H G C fr pe s t x y m ⟨hs,hr.1,hn⟩
    obtain ⟨g,hg,ht,hk⟩ := state_rel_store_alloc H G C fr pe s t (.Thunk m x) (.Thunk m y)
      ⟨hs,rfl,hr.1⟩
    exact ⟨g,t.refs ++ [.Thunk m y],Rval (Loc False (LENGTH t.refs)),
      by simp [hb,store_alloc,hs.2.1],hg,state_rel_update_ffi _ _ _ _ _ s t _ _ _ ht,
      (baseClosed g pe).2.2.2.1 _ _ _ hk⟩
  · rename_i m b i x
    split at h <;> try contradiction
    rename_i he
    split at h <;> try contradiction
    rename_i hn
    split at h <;> try contradiction
    rename_i l hl
    rcases ws with _|⟨w,_|⟨y,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hr
    obtain ⟨j,rfl,hj⟩ := (valueShape _ _ _ _).mp hr.1
    have hb := state_rel_bad_thunk_update H G C fr pe s t x y m ⟨hs,hr.2.1,hn⟩
    obtain ⟨l',hl',ht⟩ := state_rel_store_assign H G C fr pe s t i j (.Thunk m x) l (.Thunk m y)
      ⟨hs,hj,hl,rfl,hr.2.1⟩
    cases h
    exact ⟨fr,l',Rval (Conv none []),by simp [he,hb,hl',hs.2.1],fun _ h => ⟨h,rfl⟩,
      state_rel_update_ffi _ _ _ _ _ s t _ _ _ ht,v_rel_data_v_refl fr pe (Conv none []) trivial⟩

/- HOL4: do_app (s.refs,s.ffi) op vs = SOME ((refs1,ffi1),r) ∧
   state_rel H G C fr pe (s:'ffi evalSem$state) (t:'ffi evalSem$state) ∧
   LIST_REL (v_rel fr pe) vs ws ⇒
   ∃fr1 refs2 r2.
     do_app (t.refs,t.ffi) op ws = SOME ((refs2,ffi1),r2) ∧
     fr ⊑ fr1 ∧
     state_rel H G C fr1 pe (s with <| refs := refs1; ffi := ffi1 |>)
                            (t with <| refs := refs2; ffi := ffi1 |>) ∧
     res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 -/
theorem do_app_rel {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) op vs refs1 ffi1 r ws,
      do_app (s.refs,s.ffi) op vs = some ((refs1,ffi1),r) ∧
       state_rel H G C fr pe s t ∧
       LIST_REL (v_rel fr pe) vs ws →
       ∃ fr1 refs2 r2,
         do_app (t.refs,t.ffi) op ws = some ((refs2,ffi1),r2) ∧
         SUBMAP fr fr1 ∧
         state_rel H G C fr1 pe ({ s with  refs := refs1, ffi := ffi1  })
                                ({ t with  refs := refs2, ffi := ffi1  }) ∧
         res_rel (v_rel fr1 pe) (v_rel fr1 pe) r r2 := by
  intro H G C fr pe s t op vs a f r ws h
  cases op with
  | Opref | Opassign | Opderef =>
    exact op_refs H G C fr pe s t _ vs a f r ws (by simp) h
  | Aw8alloc | Aw8sub | Aw8sub_unsafe | Aw8length | Aw8update | Aw8update_unsafe | Aw8subBit | Aw8subBit_unsafe | Aw8updateBit | Aw8updateBit_unsafe | Aw8ScanEq | Aw8ScanNeq | XorAw8Str_unsafe =>
    exact op_byte_arrays H G C fr pe s t _ vs a f r ws (by simp) h
  | CopyStrStr | CopyStrAw8 | CopyAw8Str | CopyAw8Aw8 | CopyVecVec | CopyVecArr | CopyArrVec | CopyArrArr =>
    exact op_copy H G C fr pe s t _ vs a f r ws (by simp) h
  | Implode | Explode | Strsub | Strsub_unsafe | Strlen | Strcat | StrScanEq | StrScanNeq =>
    exact op_str H G C fr pe s t _ vs a f r ws (by simp) h
  | ListAppend =>
    exact op_lists H G C fr pe s t _ vs a f r ws (by simp) h
  | VfromList | Vsub | Vsub_unsafe | Vlength =>
    exact op_vectors H G C fr pe s t _ vs a f r ws (by simp) h
  | Aalloc | AallocEmpty | AallocFixed | Asub | Asub_unsafe | Alength | Aupdate | Aupdate_unsafe =>
    exact op_arrays H G C fr pe s t _ vs a f r ws (by simp) h
  | Equality =>
    exact op_eq H G C fr pe s t _ vs a f r ws (by simp) h
  | PolyCompare =>
    exact op_poly_compare H G C fr pe s t _ vs a f r ws (by simp) h
  | Arith _ _ | FromTo _ _ | Test _ _ =>
    exact op_arith H G C fr pe s t _ vs a f r ws (by simp) h
  | UnsafeIndexArith _ | UnsafeIndexTest _ =>
    exact op_unsafe_index H G C fr pe s t _ vs a f r ws (by simp) h
  | ConfigGC | FFI _ =>
    exact op_ffi H G C fr pe s t _ vs a f r ws (by simp) h
  | Env_id =>
    exact op_env_id H G C fr pe s t _ vs a f r ws (by simp) h
  | ThunkOp _ =>
    exact op_thunk H G C fr pe s t _ vs a f r ws (by simp) h
  | Eval | PtrEq | Opapp =>
    have he := h.1
    change none = some _ at he
    contradiction

/- HOL4: (t:'ffi evalSem$state) with clock := t.clock = t ∧
  t with <| clock := t.clock; next_type_stamp := n |> =
    t with next_type_stamp := n ∧
  t with <| clock := t.clock; next_exn_stamp := n |> =
    t with next_exn_stamp := n ∧
  t with <| clock := t.clock; eval_state := es |> = t with eval_state := es -/
theorem with_clock_same {φ : Type} :
    ∀ (t : state φ) n es,
      { t with clock := t.clock } = t ∧
      { t with  clock := t.clock, next_type_stamp := n  } =
        { t with next_type_stamp := n } ∧
      { t with  clock := t.clock, next_exn_stamp := n  } =
        { t with next_exn_stamp := n } ∧
      { t with  clock := t.clock, eval_state := es  } = { t with eval_state := es } := by
  intros
  exact ⟨rfl,rfl,rfl,rfl⟩

/- HOL4: (∀(s:'ffi evalSem$state) env es s1 r extra.
     evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate (s with clock := s.clock + extra) env es =
       (s1 with clock := s1.clock + extra,r)) ∧
  (∀(s:'ffi evalSem$state) env v pes err_v s2 r2 extra.
     evaluate_match s env v pes err_v = (s2,r2) ∧
     r2 ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate_match (s with clock := s.clock + extra) env v pes err_v =
       (s2 with clock := s2.clock + extra,r2)) ∧
  (∀(s:'ffi evalSem$state) env ds s3 r3 extra.
     evaluate_decs s env ds = (s3,r3) ∧ r3 ≠ Rerr (Rabort Rtimeout_error) ⇒
     evaluate_decs (s with clock := s.clock + extra) env ds =
       (s3 with clock := s3.clock + extra,r3)) -/
theorem lift_clock {φ : Type} :
    (∀ (s : state φ) env es s1 r extra,
         evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtimeout_error) →
         evaluate ({ s with clock := s.clock + extra }) env es =
           ({ s1 with clock := s1.clock + extra },r)) ∧
      (∀ (s : state φ) env v pes err_v s2 r2 extra,
         evaluate_match s env v pes err_v = (s2,r2) ∧
         r2 ≠ Rerr (Rabort Rtimeout_error) →
         evaluate_match ({ s with clock := s.clock + extra }) env v pes err_v =
           ({ s2 with clock := s2.clock + extra },r2)) ∧
      (∀ (s : state φ) env ds s3 r3 extra,
         evaluate_decs s env ds = (s3,r3) ∧ r3 ≠ Rerr (Rabort Rtimeout_error) →
         evaluate_decs ({ s with clock := s.clock + extra }) env ds =
           ({ s3 with clock := s3.clock + extra },r3)) := by
  exact ⟨fun _ _ _ _ _ k => (evalSemProps.evaluate_add_to_clock_all k).1 _ _ _ _ _,
         fun _ _ _ _ _ _ _ k => (evalSemProps.evaluate_add_to_clock_all k).2.1 _ _ _ _ _ _ _,
         fun _ _ _ _ _ k => (evalSemProps.evaluate_add_to_clock_all k).2.2 _ _ _ _ _⟩

/- HOL4: ∀s env es s1 r. evaluate (s:'ffi evalSem$state) env es = (s1,r) ⇒
    r ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀extra. evaluate (s with clock := s.clock + extra) env es =
              (s1 with clock := s1.clock + extra,r) -/
theorem lift_exp {φ : Type} :
    ∀ (s : state φ) env es s1 r, evaluate s env es = (s1,r) →
        r ≠ Rerr (Rabort Rtimeout_error) →
        ∀ extra, evaluate ({ s with clock := s.clock + extra }) env es =
                  ({ s1 with clock := s1.clock + extra },r) := by
  exact fun _ _ _ _ _ h hn k => lift_clock.1 _ _ _ _ _ k ⟨h,hn⟩

/- HOL4: ∀s env v pes err_v s1 r.
    evaluate_match (s:'ffi evalSem$state) env v pes err_v = (s1,r) ⇒
    r ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀extra. evaluate_match (s with clock := s.clock + extra) env v pes err_v =
              (s1 with clock := s1.clock + extra,r) -/
theorem lift_match {φ : Type} :
    ∀ (s : state φ) env v pes err_v s1 r,
        evaluate_match s env v pes err_v = (s1,r) →
        r ≠ Rerr (Rabort Rtimeout_error) →
        ∀ extra, evaluate_match ({ s with clock := s.clock + extra }) env v pes err_v =
                  ({ s1 with clock := s1.clock + extra },r) := by
  exact fun _ _ _ _ _ _ _ h hn k => lift_clock.2.1 _ _ _ _ _ _ _ k ⟨h,hn⟩

/- HOL4: ∀s env ds s1 r. evaluate_decs (s:'ffi evalSem$state) env ds = (s1,r) ⇒
    r ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀extra. evaluate_decs (s with clock := s.clock + extra) env ds =
              (s1 with clock := s1.clock + extra,r) -/
theorem lift_decs {φ : Type} :
    ∀ (s : state φ) env ds s1 r, evaluate_decs s env ds = (s1,r) →
        r ≠ Rerr (Rabort Rtimeout_error) →
        ∀ extra, evaluate_decs ({ s with clock := s.clock + extra }) env ds =
                  ({ s1 with clock := s1.clock + extra },r) := by
  exact fun _ _ _ _ _ h hn k => lift_clock.2.2 _ _ _ _ _ k ⟨h,hn⟩

/- HOL4: state_rel H G C fr pe s t ⇒
  state_rel H G C fr pe (s with clock := k) (t with clock := k) -/
theorem state_rel_clock {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) k,
      state_rel H G C fr pe s t →
      state_rel H G C fr pe ({ s with clock := k }) ({ t with clock := k }) := by
  intros
  simp_all [state_rel,eval_rel]

/- HOL4: state_rel H G C fr pe s t ⇒
  state_rel H G C fr pe (s with next_type_stamp := n)
                        (t with next_type_stamp := n) ∧
  state_rel H G C fr pe (s with next_exn_stamp := n)
                        (t with next_exn_stamp := n) ∧
  state_rel H G C fr pe (s with ptr_eq_oracle := po)
                        (t with ptr_eq_oracle := po) -/
theorem state_rel_stamps {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) n po,
      state_rel H G C fr pe s t →
      state_rel H G C fr pe ({ s with next_type_stamp := n })
                            ({ t with next_type_stamp := n }) ∧
      state_rel H G C fr pe ({ s with next_exn_stamp := n })
                            ({ t with next_exn_stamp := n }) ∧
      state_rel H G C fr pe ({ s with ptr_eq_oracle := po })
                            ({ t with ptr_eq_oracle := po }) := by
  intros
  simp_all [state_rel,eval_rel]

/- HOL4: state_rel H G C fr pe s t ⇒
  s.eval_state = NONE ∨
  ∃r. s.eval_state = SOME (EvalPending r) ∨ s.eval_state = SOME (EvalRun r) -/
theorem state_rel_eval_state {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ),
      state_rel H G C fr pe s t →
      s.eval_state = none ∨
      ∃ r, s.eval_state = some (EvalPending r) ∨ s.eval_state = some (EvalRun r) := by
  rintro H G C fr pe s t ⟨_,_,_,_,_,_,_,h⟩
  cases e : s.eval_state with
  | none => exact Or.inl rfl
  | some v => cases v <;> simp_all [eval_rel]

/- HOL4: state_rel H G C fr pe (s:'ffi evalSem$state) t ⇒
  (LENGTH xs ≠ 1 ⇒ do_eval_init xs s.eval_state (:'ffi) = NONE) ∧
  (LENGTH xs ≠ 2 ⇒ do_eval_fail xs s.eval_state = NONE) ∧
  (LENGTH xs ≠ 2 ⇒ do_eval_res xs s = (s,Rerr (Rabort Rtype_error))) -/
theorem state_rel_eval_arity {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) xs,
      state_rel H G C fr pe s t →
      (LENGTH xs ≠ 1 → evalSem.do_eval_init xs s.eval_state (itself.the_value : itself φ) = none) ∧
      (LENGTH xs ≠ 2 → do_eval_fail xs s.eval_state = none) ∧
      (LENGTH xs ≠ 2 → do_eval_res xs s = (s,Rerr (Rabort Rtype_error))) := by
  intro H G C fr pe s t xs h
  have init : LENGTH xs ≠ 1 → evalSem.do_eval_init xs s.eval_state (itself.the_value : itself φ) = none := by
    intro hn
    unfold evalSem.do_eval_init
    split <;> first | rfl | exact False.elim (hn rfl)
  refine ⟨init,?_⟩
  have run (r : eval_decs_state) (hn : LENGTH xs ≠ 2) : do_eval_run xs r = none := by
    unfold do_eval_run
    split <;> first | rfl | exact False.elim (hn rfl)
  rcases state_rel_eval_state _ _ _ _ _ _ _ h with e | ⟨r,e|e⟩
  · simp [do_eval_fail,do_eval_res,e,evalSem.do_eval]
  · constructor <;> intro hn
    · simp only [do_eval_fail,e]
      split <;> first | rfl | exact False.elim (hn rfl)
    · simp [do_eval_res,e,evalSem.do_eval]
  · constructor <;> intro hn <;> simp [do_eval_fail,do_eval_res,e,evalSem.do_eval,run _ hn]

/- HOL4: refs_rel fr pe refs1 refs2 ∧ p ∉ FRANGE fr ⇒
  refs_rel fr pe refs1 (LUPDATE x p refs2) -/
theorem refs_rel_LUPDATE :
    ∀ fr pe refs1 refs2 p x,
      refs_rel fr pe refs1 refs2 ∧ p ∉ FRANGE fr →
      refs_rel fr pe refs1 (LUPDATE x p refs2) := by
  rintro fr pe a b p x ⟨⟨hd,hl,hi⟩,hn⟩
  have len (l : store v) (i : Nat) : (LUPDATE x i l).length = l.length := by
    induction l generalizing i <;> cases i <;> simp_all [LUPDATE]
  have el (l : store v) (i j : Nat) (ne : i ≠ j) : EL j (LUPDATE x i l) = EL j l := by
    induction l generalizing i j <;> cases i <;> cases j <;> simp_all [LUPDATE,EL,HD,TL]
  refine ⟨hd,fun n h => ?_,hi⟩
  obtain ⟨m,hm,he,hr⟩ := hl n h
  have ne : p ≠ m := by
    rintro rfl
    apply hn
    unfold FLOOKUP at hm
    exact ⟨n,by simp [FDOM,hm],by simp [FAPPLY,hm]⟩
  exact ⟨m,hm,by rwa [len],by rwa [el _ _ _ ne]⟩

/- HOL4: state_rel H G C fr pe (s:'ffi evalSem$state) t ∧
  do_eval_init [v] s.eval_state (:'ffi) = SOME es ∧ v_rel fr pe v w ⇒
  ∃refs.
    evaluate t (pe with v := nsBind «x» w pe.v) [init_body] =
      (t with refs := refs,Rval [Conv NONE []]) ∧
    state_rel H G C fr pe (s with eval_state := SOME es) (t with refs := refs) -/
end source_eval_initProof

namespace Aux.M8PartB
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps source_eval_initProof

theorem pairMatch {φ : Type} (t : state φ) (pe : EnvV) (x y : v) (a b : varN)
    (e : exp) (ne : b ≠ a) :
    evaluate t {pe with v := nsBind (mlit "x") (Conv none [x,y]) pe.v}
      [Mat (Ident (Short (mlit "x"))) [(Pcon none [Pvar a,Pvar b],e)]] =
    evaluate t {pe with v := nsBind b y (nsBind a x
      (nsBind (mlit "x") (Conv none [x,y]) pe.v))} [e] := by
  have hx : ∀ w, nsLookup (nsBind (mlit "x") w pe.v) (Short (mlit "x")) = some w := by
    simp [namespaceProps.Aux.nsLookup_nsBind_eq]
  rw [evaluate.eq_12,evaluate.eq_7]
  dsimp only
  rw [hx]
  simp only [fix_clock,ite_self]
  simp [can_pmatch_all,MAP,HD,pmatch,pmatch_list,evaluate_match,ALL_DISTINCT,
    LENGTH,pat_bindings,pats_bindings,ne]
  cases pe with | mk vs cs => cases vs; rfl

theorem readRef {φ : Type} (t : state φ) (e : EnvV) (n : varN) (l : Nat) (x : v)
    (hx : nsLookup e.v (Short n) = some (Loc True l)) (hl : l < t.refs.length)
    (he : EL l t.refs = Refv x) :
    evaluate t e [App Opderef [Ident (Short n)]] = (t,Rval [x]) := by
  have app : do_app (t.refs,t.ffi) Opderef [Loc True l] = some ((t.refs,t.ffi),Rval x) := by
    delta do_app
    dsimp only
    rw [store_lookup,if_pos hl,he]
  rw [evaluate.eq_9, show REVERSE [Ident (Short n)] = [Ident (Short n)] from rfl,
    evaluate.eq_7,hx]
  simp [fix_clock,REVERSE,app,evaluate.list_result]

theorem refLen (x : v) (n : Nat) (xs : store v) :
    (LUPDATE (Refv x) n xs).length = xs.length := by
  induction xs generalizing n <;> cases n <;> simp_all [LUPDATE]

theorem refAt (x : v) (n : Nat) (xs : store v) (h : n < xs.length) :
    EL n (LUPDATE (Refv x) n xs) = Refv x := by
  induction xs generalizing n <;> cases n <;> simp_all [LUPDATE,EL,HD,TL]

theorem refOther (x : v) (n : Nat) (xs : store v) (m : Nat) (h : m ≠ n) :
    EL m (LUPDATE (Refv x) n xs) = EL m xs := by
  induction xs generalizing n m <;> cases n <;> cases m <;> simp_all [LUPDATE,EL,HD,TL]

theorem writeRef {φ : Type} (t : state φ) (e : EnvV) (n : varN) (l : Nat) (x y : v)
    (a : exp) (hx : nsLookup e.v (Short n) = some (Loc True l)) (hl : l < t.refs.length)
    (he : EL l t.refs = Refv x) (ha : evaluate t e [a] = (t,Rval [y])) :
    evaluate t e [App Opassign [Ident (Short n),a]] =
      ({t with refs := LUPDATE (Refv y) l t.refs},Rval [Conv none []]) := by
  have app : do_app (t.refs,t.ffi) Opassign [Loc True l,y] =
      some ((LUPDATE (Refv y) l t.refs,t.ffi),Rval (Conv none [])) := by
    delta do_app
    dsimp only
    rw [store_assign,if_pos ⟨hl,by rw [he]; trivial⟩]
  rw [evaluate.eq_9,show REVERSE [Ident (Short n),a] = [a,Ident (Short n)] from rfl,
    evaluate.eq_2,ha]
  simp only [fix_clock,ite_self]
  rw [evaluate.eq_7,hx]
  simp [fix_clock,HD,REVERSE,app,evaluate.list_result]

end Aux.M8PartB

namespace source_eval_initProof
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps Aux.M8PartB

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem evaluate_init_body {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) v es w,
      state_rel H G C fr pe s t ∧
      evalSem.do_eval_init [v] s.eval_state (itself.the_value : itself φ) = some es ∧ v_rel fr pe v w →
      ∃ refs,
        evaluate t ({ pe with v := nsBind (mlit "x") w pe.v }) [init_body] =
          ({ t with refs := refs },Rval [Conv none []]) ∧
        state_rel H G C fr pe ({ s with eval_state := some es }) ({ t with refs := refs }) := by
  rintro H G C fr pe s t v es w ⟨hs,hi,hv⟩
  unfold evalSem.do_eval_init at hi
  split at hi <;> try contradiction
  rename_i r st cl he hx
  split at hi <;> try contradiction
  rename_i good
  cases hi
  obtain ⟨rfl,cc⟩ := good
  cases hx
  obtain ⟨ys,rfl,hy⟩ := (valueShape ..).mp hv
  rcases ys with _ | ⟨a,_ | ⟨b,_ | ⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_true,and_false] at hy
  obtain ⟨h1,h2,h3,h4,h5,hr,ok,rel⟩ := hs
  rw [he,if_neg (by simp)] at rel
  obtain ⟨hh,ht,hf,hp,⟨sa,hs⟩,⟨ca,hc⟩⟩ := rel
  have pp := ok.1 (mlit "pending") (by simp)
  have ps := ok.1 (mlit "state") (by simp)
  have pc := ok.1 (mlit "compiler") (by simp)
  have dis := ok.2
  simp [ALL_DISTINCT] at dis
  obtain ⟨⟨d1,d2⟩,d3⟩ := dis
  let xs := LUPDATE (Refv (Litv (IntLit 0))) (prelude_loc pe (mlit "pending")) t.refs
  let ys := LUPDATE (Refv a) (prelude_loc pe (mlit "state")) xs
  let zs := LUPDATE (Refv b) (prelude_loc pe (mlit "compiler")) ys
  refine ⟨zs,?_,h1,h2,h3,h4,h5,?_,?_,?_⟩
  ·
    have ne0 : mlit "c" ≠ mlit "s" := by
      intro e
      exact (by decide : HOL.chr 'c' ≠ HOL.chr 's') (congrArg (fun z => HD (explode z)) e)
    have ne1 : mlit "pending" ≠ mlit "c" := by
      intro e
      exact (by decide : HOL.chr 'p' ≠ HOL.chr 'c') (congrArg (fun z => HD (explode z)) e)
    have ne2 : mlit "pending" ≠ mlit "s" := by
      intro e
      exact (by decide : HOL.chr 'p' ≠ HOL.chr 's') (congrArg (fun z => HD (explode z)) e)
    have ne3 : mlit "pending" ≠ mlit "x" := by
      intro e
      exact (by decide : HOL.chr 'p' ≠ HOL.chr 'x') (congrArg (fun z => HD (explode z)) e)
    have ne4 : mlit "state" ≠ mlit "c" := by
      intro e
      exact (by decide : HOL.chr 's' ≠ HOL.chr 'c') (congrArg (fun z => HD (explode z)) e)
    have ne5 : mlit "state" ≠ mlit "s" := by
      intro e
      exact (by decide : 5 ≠ 1) (congrArg (fun z => (explode z).length) e)
    have ne6 : mlit "state" ≠ mlit "x" := by
      intro e
      exact (by decide : HOL.chr 's' ≠ HOL.chr 'x') (congrArg (fun z => HD (explode z)) e)
    have ne7 : mlit "s" ≠ mlit "c" := by
      intro e
      exact (by decide : HOL.chr 's' ≠ HOL.chr 'c') (congrArg (fun z => HD (explode z)) e)
    have ne8 : mlit "compiler" ≠ mlit "c" := by
      intro e
      exact (by decide : 8 ≠ 1) (congrArg (fun z => (explode z).length) e)
    have ne9 : mlit "compiler" ≠ mlit "s" := by
      intro e
      exact (by decide : HOL.chr 'c' ≠ HOL.chr 's') (congrArg (fun z => HD (explode z)) e)
    have ne10 : mlit "compiler" ≠ mlit "x" := by
      intro e
      exact (by decide : HOL.chr 'c' ≠ HOL.chr 'x') (congrArg (fun z => HD (explode z)) e)
    rw [init_body,pairMatch _ _ _ _ _ _ _ ne0,evaluate.eq_13,
      writeRef _ _ _ _ _ (Litv (IntLit 0)) _ _ pp.2.1 hp (evaluate.eq_3 ..)]
    · simp only [fix_clock,ite_self,nsOptBind]
      rw [evaluate.eq_13,writeRef _ _ _ _ sa a _ _ _ _ _]
      · simp only [fix_clock,ite_self,nsOptBind]
        apply writeRef _ _ _ _ ca b
        · simp [namespaceProps.Aux.nsLookup_nsBind_eq,ne8,ne9,ne10,pc.1]
        · simp [refLen,pc.2.1]
        · rw [refOther _ _ _ _ (Ne.symm d3),refOther _ _ _ _ (Ne.symm d2)]
          exact hc
        · simp [evaluate.eq_7,namespaceProps.Aux.nsLookup_nsBind_eq]
      · simp [namespaceProps.Aux.nsLookup_nsBind_eq,ne4,ne5,ne6,ps.1]
      · simp [refLen,ps.2.1]
      · rw [refOther _ _ _ _ (Ne.symm d1)]
        exact hs
      · simp [evaluate.eq_7,namespaceProps.Aux.nsLookup_nsBind_eq,ne7]
    · simp [namespaceProps.Aux.nsLookup_nsBind_eq,ne1,ne2,ne3,pp.1]
  · exact refs_rel_LUPDATE _ _ _ _ _ _ ⟨refs_rel_LUPDATE _ _ _ _ _ _
      ⟨refs_rel_LUPDATE _ _ _ _ _ _ ⟨hr,pp.2.2⟩,ps.2.2⟩,pc.2.2⟩
  · simpa only [prelude_ok,zs,ys,xs,refLen] using ok
  · simp only [Option.some_ne_none,if_false]
    refine ⟨hh,⟨r.closure,ht⟩,hf,?_,⟨a,?_,hy.1⟩,⟨b,?_,hy.2,cc⟩⟩
    · exact (refOther _ _ _ _ d2).trans ((refOther _ _ _ _ d1).trans (refAt _ _ _ pp.2.1))
    · exact (refOther _ _ _ _ d3).trans (refAt _ _ _ (by simp [xs,refLen,ps.2.1]))
    · exact refAt _ _ _ (by simp [ys,xs,refLen,pc.2.1])

/- HOL4: state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ∧
  declare_env s.eval_state env = SOME (x,es1) ⇒
  ∃x2 es2. declare_env t.eval_state env2 = SOME (x2,es2) ∧
           v_rel fr pe x x2 ∧
           state_rel H G C fr pe (s with eval_state := es1)
                                 (t with eval_state := es2) -/
theorem state_rel_declare_env {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) env env2 x es1,
      state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ∧
      evalSem.declare_env s.eval_state env = some (x,es1) →
      ∃ x2 es2, evalSem.declare_env t.eval_state env2 = some (x2,es2) ∧
               v_rel fr pe x x2 ∧
               state_rel H G C fr pe ({ s with eval_state := es1 })
                                     ({ t with eval_state := es2 }) := by
  rintro H G C fr pe s t env env2 x es1 ⟨⟨a,b,c,d,e,f,g,h⟩,he,hx⟩
  cases hs : s.eval_state with
  | none => simp [hs,evalSem.declare_env] at hx
  | some st =>
    cases st <;> simp [hs,eval_rel] at h
    all_goals
      simp [evalSem.declare_env,hs] at hx
      obtain ⟨rfl,rfl⟩ := hx
    · obtain ⟨hh,⟨cl,ht⟩,rest⟩ := h
      rw [ht]
      refine ⟨_,_,rfl,(valueShape ..).mpr ⟨_,rfl,he⟩,a,b,c,d,e,f,g,?_⟩
      simp only [reduceCtorEq,if_false]
      exact ⟨hh,⟨cl,rfl⟩,rest⟩
    · obtain ⟨hh,ht,rest⟩ := h
      rw [ht]
      refine ⟨_,_,rfl,(valueShape ..).mpr ⟨_,rfl,he⟩,a,b,c,d,e,f,g,?_⟩
      simp only [reduceCtorEq,if_false]
      exact ⟨hh,rfl,rest⟩

/- HOL4: env_rel fr pe env env2 ∧ nsLookup env.v id = SOME v ⇒
  ∃v2. nsLookup env2.v (rename_id id) = SOME v2 ∧ v_rel fr pe v v2 -/
theorem env_rel_lookup :
    ∀ fr pe env env2 id v,
      env_rel fr pe env env2 ∧ nsLookup env.v id = some v →
      ∃ v2, nsLookup env2.v (rename_id id) = some v2 ∧ v_rel fr pe v v2 := by
  rintro fr pe e e' i x ⟨h,he⟩
  have hr := ((env_rel_def _ _ _ _).mp h).2.1.1 i
  rw [he] at hr
  cases hw : nsLookup e'.v (rename_id i) <;> simp_all [OPTREL]

/- HOL4: v_rel fr pe v w ∧ do_if v e1 e2 = SOME e ⇒
  do_if w (compile_exp e1) (compile_exp e2) = SOME (compile_exp e) -/
theorem do_if_rel :
    ∀ fr pe v w e1 e2 e,
      v_rel fr pe v w ∧ do_if v e1 e2 = some e →
      do_if w (compile_exp e1) (compile_exp e2) = some (compile_exp e) := by
  rintro fr pe v w l e x ⟨h,he⟩
  have ht := v_rel_Boolv fr pe v w True h
  have hf := v_rel_Boolv fr pe v w False h
  unfold do_if at *
  grind

/- HOL4: v_rel fr pe v w ∧ do_log l v e = SOME (Exp e1) ⇒
  do_log l w (compile_exp e) = SOME (Exp (compile_exp e1)) -/
theorem do_log_rel_Exp :
    ∀ fr pe v w l e e1,
      v_rel fr pe v w ∧ do_log l v e = some (Exp e1) →
      do_log l w (compile_exp e) = some (Exp (compile_exp e1)) := by
  rintro fr pe v w l e x ⟨h,he⟩
  have ht := v_rel_Boolv fr pe v w True h
  have hf := v_rel_Boolv fr pe v w False h
  unfold do_log at *
  grind

/- HOL4: v_rel fr pe v w ∧ do_log l v e = SOME (Val v1) ⇒
  do_log l w (compile_exp e) = SOME (Val w) ∧ v1 = v -/
theorem do_log_rel_Val :
    ∀ fr pe v w l e v1,
      v_rel fr pe v w ∧ do_log l v e = some (Val v1) →
      do_log l w (compile_exp e) = some (Val w) ∧ v1 = v := by
  rintro fr pe v w l e x ⟨h,he⟩
  have ht := v_rel_Boolv fr pe v w True h
  have hf := v_rel_Boolv fr pe v w False h
  unfold do_log at *
  grind

/- HOL4: (∀(s:'ffi evalSem$state) env es s1 r.
     evaluate s env es = (s1,r) ⇒
     ∀x. s.eval_state = SOME (EvalRun x) ⇒ ∃y. s1.eval_state = SOME (EvalRun y)) ∧
  (∀(s:'ffi evalSem$state) env v pes err_v s1 r.
     evaluate_match s env v pes err_v = (s1,r) ⇒
     ∀x. s.eval_state = SOME (EvalRun x) ⇒ ∃y. s1.eval_state = SOME (EvalRun y)) ∧
  (∀(s:'ffi evalSem$state) env ds s1 r.
     evaluate_decs s env ds = (s1,r) ⇒
     ∀x. s.eval_state = SOME (EvalRun x) ⇒ ∃y. s1.eval_state = SOME (EvalRun y)) -/
end source_eval_initProof

namespace Aux.M8PartB
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps source_eval_initProof

def running (es : Option eval_state) := ∃ y, es = some (EvalRun y)

theorem runDecl {es e v es'} (h : running es) (hd : evalSem.declare_env es e = some (v,es')) :
    running es' := by
  obtain ⟨x,rfl⟩ := h
  cases hd
  exact ⟨_,rfl⟩

theorem runReset {es es'} (h : running es') :
    running (evalSem.reset_env_generation es es') := by
  obtain ⟨x,rfl⟩ := h
  rcases es with _ | (_|_|_|_) <;> exact ⟨_,rfl⟩

theorem runInit {φ : Type} {es} (vs : List v) (h : running es) :
    evalSem.do_eval_init vs es (itself.the_value : itself φ) = none := by
  obtain ⟨x,rfl⟩ := h
  rfl

theorem runRes {φ : Type} {s : state φ} (vs : List v) (h : running s.eval_state) :
    running (do_eval_res vs s).1.eval_state := by
  obtain ⟨r,hr⟩ := h
  unfold do_eval_res
  rw [hr,show evalSem.do_eval vs (some (EvalRun r)) = none from rfl]
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,hr⟩

end Aux.M8PartB

namespace source_eval_initProof
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps Aux.M8PartB

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem evaluate_EvalRun {φ : Type} :
    (∀ (s : state φ) env es s1 r,
         evaluate s env es = (s1,r) →
         ∀ x, s.eval_state = some (EvalRun x) → ∃ y, s1.eval_state = some (EvalRun y)) ∧
      (∀ (s : state φ) env v pes err_v s1 r,
         evaluate_match s env v pes err_v = (s1,r) →
         ∀ x, s.eval_state = some (EvalRun x) → ∃ y, s1.eval_state = some (EvalRun y)) ∧
      (∀ (s : state φ) env ds s1 r,
         evaluate_decs s env ds = (s1,r) →
         ∀ x, s.eval_state = some (EvalRun x) → ∃ y, s1.eval_state = some (EvalRun y)) := by
  by_cases non : Nonempty φ
  case neg =>
    refine ⟨?_,?_,?_⟩ <;> intro s <;> exact (non ⟨s.ffi.ffi_state⟩).elim
  have main := full_evaluate_ind (φ := φ)
    (fun s e xs => running s.eval_state → running (evaluate s e xs).1.eval_state)
    (fun s e x ps v => running s.eval_state → running (evaluate_match s e x ps v).1.eval_state)
    (fun s e ds => running s.eval_state → running (evaluate_decs s e ds).1.eval_state)
  obtain ⟨eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8,eq9,eq10,eq11,eq12,eq13,eq14,eq15,eq16,eq17,eq18,eq19,eq20,eq21,eq22,eq23,eq24,eq25,eq26,eq27,eq28,eq29,eq30,eq31⟩ := full_evaluate_def (φ := φ)
  obtain ⟨expR,matR,decR⟩ := main (by
    repeat' apply And.intro
    all_goals intros
    all_goals first | rw [eq1] | rw [eq2] | rw [eq3] | rw [eq4] | rw [eq5] | rw [eq6] | rw [eq7] | rw [eq8] | rw [eq9] | rw [eq10] | rw [eq11] | rw [eq12] | rw [eq13] | rw [eq14] | rw [eq15] | rw [eq16] | rw [eq17] | rw [eq18] | rw [eq19] | rw [eq20] | rw [eq21] | rw [eq22] | rw [eq23] | rw [eq24] | rw [eq25] | rw [eq26] | rw [eq27] | rw [eq28] | rw [eq29] | rw [eq30] | rw [eq31]
    all_goals
      clear main eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12 eq13 eq14 eq15 eq16 eq17 eq18 eq19 eq20 eq21 eq22 eq23 eq24 eq25 eq26 eq27 eq28 eq29 eq30 eq31
    rotate_left 8
    ·   rename_i st env op es h r
        have ra := h.2.2.2 r
        obtain ⟨app,ev,th,_⟩ := h
        split
        · rename_i u vs hu
          rw [hu] at ra
          change running u.eval_state at ra
          have ini := runInit (φ := φ) (REVERSE vs) ra
          have rs := runRes (s := u) (REVERSE vs) ra
          rw [ini]
          dsimp only
          split
          · split <;> try exact ra
            split <;> try exact ra
            exact app _ _ _ _ _ _ ⟨hu,rfl,by assumption,by assumption,rfl,by assumption⟩ ra
          split
          · split <;> try exact ra
            split <;> try exact ra
            split <;> try exact ra
            rename_i fn hd _ e f ha hn
            have p := th _ _ _ _ _ _ _ _ ⟨hu,rfl,by assumption,by assumption,hd,rfl,ha,rfl,hn⟩ ra
            split <;> rename_i eq <;> rw [eq] at p
            · split <;> exact p
            · exact p
          split
          · split <;> try exact ra
            split <;> rename_i hd <;> rw [hd] at rs
            · split <;> try exact rs
              have p := ev _ _ _ _ _ _ _ _ ⟨hu,rfl,by assumption,by assumption,by assumption,
                ini,by assumption,hd,rfl,rfl,by assumption⟩ rs
              split <;> rename_i eq <;> rw [eq] at p
              · split
                · exact p
                · exact runReset (runDecl p (by assumption))
              · exact runReset p
              · exact p
            · exact rs
          repeat' split
          all_goals exact ra
        · rename_i eq
          rw [eq] at ra
          exact ra
    all_goals grind only [dec_clock,runDecl,runReset])
  refine ⟨?_,?_,?_⟩
  · intro s e xs u r h x hx
    have p := expR s e xs ⟨x,hx⟩
    rw [h] at p
    exact p
  · intro s e x ps v u r h y hy
    have p := matR s e x ps v ⟨y,hy⟩
    rw [h] at p
    exact p
  · intro s e ds u r h x hx
    have p := decR s e ds ⟨x,hx⟩
    rw [h] at p
    exact p


/- HOL4: ref_rel (v_rel fr1 pe) x y ∧ fr ⊑ fr1 ∧ ref_rel (v_rel fr pe) x z ⇒
  ref_rel (v_rel fr pe) x y -/
theorem ref_rel_restrict :
    ∀ fr1 pe x y fr z,
      ref_rel (v_rel fr1 pe) x y ∧ SUBMAP fr fr1 ∧ ref_rel (v_rel fr pe) x z →
      ref_rel (v_rel fr pe) x y := by
  rintro fr1 pe x y fr z ⟨h,hs,hz⟩
  have base := fun a b h c k => v_rel_restrict.1 fr1 pe a b h fr c ⟨hs,k⟩
  have lists (a b c) (p : LIST_REL (v_rel fr1 pe) a b) (q : LIST_REL (v_rel fr pe) a c) :
      LIST_REL (v_rel fr pe) a b := by
    induction a generalizing b c with
    | nil => cases b <;> exact p
    | cons x xs ih =>
      cases b <;> cases c <;> try contradiction
      exact ⟨base _ _ p.1 _ q.1, ih _ _ p.2 q.2⟩
  cases x <;> cases y <;> cases z <;> simp only [ref_rel] at * <;>
    first | assumption | exact base _ _ h _ hz | exact lists _ _ _ h hz |
      exact ⟨h.1,base _ _ h.2 _ hz.2⟩

/- HOL4: refs_rel fr pe refs1 refs2 ∧ fr ⊑ fr1 ∧
  refs_rel fr1 pe (refs1 ++ extra) refs3 ⇒
  refs_rel fr pe refs1 refs3 -/
theorem refs_rel_restrict :
    ∀ fr pe refs1 refs2 fr1 extra refs3,
      refs_rel fr pe refs1 refs2 ∧ SUBMAP fr fr1 ∧
      refs_rel fr1 pe (refs1 ++ extra) refs3 →
      refs_rel fr pe refs1 refs3 := by
  rintro fr pe a b fr1 ex c ⟨⟨hd,hl,hi⟩,hs,_,hl',_⟩
  refine ⟨hd,fun n hn => ?_,hi⟩
  obtain ⟨m,hm,_,hr⟩ := hl n hn
  obtain ⟨k,hk,hc,hr'⟩ := hl' n (by simp; omega)
  have hmk : m = k := by
    unfold FLOOKUP at hm hk
    simpa [FAPPLY,hm,hk] using (hs n (by simp [FDOM,hm])).2
  subst k
  have el (xs : store v) (i) (h : i < xs.length) : EL i (xs ++ ex) = EL i xs := by
    induction xs generalizing i <;> cases i <;> simp_all [EL,HD,TL]
  rw [el a n hn] at hr'
  exact ⟨m,hm,hc,ref_rel_restrict _ _ _ _ _ _ ⟨hr',hs,hr⟩⟩

/- HOL4: prelude_ok fr1 pe refs ∧ fr ⊑ fr1 ⇒ prelude_ok fr pe refs -/
theorem prelude_ok_SUBMAP {α : Type} :
    ∀ fr1 pe refs (fr : fmap α Nat),
      prelude_ok fr1 pe refs ∧ SUBMAP fr fr1 → prelude_ok fr pe refs := by
  rintro fr1 pe refs fr ⟨⟨h,hd⟩,hs⟩
  refine ⟨fun n hn => ?_,hd⟩
  obtain ⟨a,b,c⟩ := h n hn
  refine ⟨a,b,?_⟩
  rintro ⟨k,hk,e⟩
  exact c ⟨k,(hs k hk).1,(hs k hk).2.symm.trans e⟩

/- HOL4: eval_rel C fr pe es (t:'ffi evalSem$state) ∧
  (t1:'ffi evalSem$state).eval_state = t.eval_state ∧
  prelude_vals pe t1.refs = prelude_vals pe t.refs ⇒
  eval_rel C fr pe es t1 -/
theorem eval_rel_cong {φ : Type} :
    ∀ C fr pe es (t : state φ) (t1 : state φ),
      eval_rel C fr pe es t ∧
      t1.eval_state = t.eval_state ∧
      prelude_vals pe t1.refs = prelude_vals pe t.refs →
      eval_rel C fr pe es t1 := by
  rintro C fr pe es t u ⟨h,he,hp⟩
  simp [prelude_vals] at hp
  rcases es with _|(_|_|_) <;> simp_all [eval_rel]

/- HOL4: state_rel H G C fr pe s (t:'ffi evalSem$state) ⇒
  state_rel F (t.eval_state,prelude_vals pe t.refs) C fr pe
    (s with <| clock := k; eval_state := NONE |>) (t with clock := k) -/
theorem state_rel_no_eval {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) k,
      state_rel H G C fr pe s t →
      state_rel False (t.eval_state,prelude_vals pe t.refs) C fr pe
        ({ s with  clock := k, eval_state := none  }) ({ t with clock := k }) := by
  intros
  simp_all [state_rel]

/- HOL4: state_rel H G C fr pe s (t:'ffi evalSem$state) ∧ fr ⊑ fr1 ∧
  state_rel F (t.eval_state,prelude_vals pe t.refs) C fr1 pe
    (s with <| clock := k; refs := s.refs ++ refs; eval_state := NONE;
               ptr_eq_oracle := po |>) t1 ⇒
  state_rel H G C fr pe (s with ptr_eq_oracle := po) (t1 with clock := s.clock) -/
theorem state_rel_restore {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) fr1 k refs po t1,
      state_rel H G C fr pe s t ∧ SUBMAP fr fr1 ∧
      state_rel False (t.eval_state,prelude_vals pe t.refs) C fr1 pe
        ({ s with  clock := k, refs := s.refs ++ refs, eval_state := none,
                   ptr_eq_oracle := po  }) t1 →
      state_rel H G C fr pe ({ s with ptr_eq_oracle := po }) ({ t1 with clock := s.clock }) := by
  rintro H G C fr pe s t fr1 k refs po t1 ⟨h,sub,ht⟩
  obtain ⟨_,_,_,_,_,hr,_,he⟩ := h
  obtain ⟨_,hf',ha',hb',hp,hr',ho,he'⟩ := ht
  simp only [if_true,Prod.mk.injEq] at he'
  refine ⟨rfl,hf',ha',hb',hp,
    refs_rel_restrict _ _ _ _ _ _ _ ⟨hr,sub,hr'⟩,prelude_ok_SUBMAP _ _ _ _ ⟨ho,sub⟩,?_⟩
  change (if s.eval_state = none then ¬H ∧ G = (t1.eval_state,prelude_vals pe t1.refs)
    else H ∧ eval_rel C fr pe s.eval_state {t1 with clock := s.clock})
  split at he <;> rename_i h
  · rw [if_pos h,← he'.2.1,← he'.2.2]
    exact he
  · rw [if_neg h]
    exact ⟨he.1,eval_rel_cong _ _ _ _ t _ ⟨he.2,he'.2.1.symm,he'.2.2.symm⟩⟩

/- HOL4: eval_fail_ptr_eq vs (SOME (EvalPending r)) refs po (:'ffi) = po -/
theorem eval_fail_ptr_eq_EvalPending {φ : Type} :
    ∀ vs r refs po,
      eval_fail_ptr_eq vs (some (EvalPending r)) refs po (itself.the_value : itself φ) = po := by
  intros
  rfl

/- HOL4: state_rel H G C fr pe (s:'ffi evalSem$state) t ∧
  s.eval_state = SOME (EvalPending r) ⇒
  evaluate t (pe with v := nsBind «x» (Conv NONE [w1; w2]) pe.v) [eval_body] =
    (t,Rval [Conv NONE [w1; Litv (StrLit «Compiler error»)]]) -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem evaluate_eval_body_pending {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) r w1 w2,
      state_rel H G C fr pe s t ∧
      s.eval_state = some (EvalPending r) →
      evaluate t ({ pe with v := nsBind (mlit "x") (Conv none [w1, w2]) pe.v }) [eval_body] =
        (t,Rval [Conv none [w1, Litv (StrLit (mlit "Compiler error"))]]) := by
  rintro H G C fr pe s t r x y ⟨hs,he⟩
  have hp := hs.2.2.2.2.2.2.1.1 (mlit "pending") (by simp)
  have rel := hs.2.2.2.2.2.2.2
  rw [he,if_neg (by simp)] at rel
  have hp' := rel.2.2.2.1
  have ne0 : mlit "decs" ≠ mlit "env" := by
    intro e
    exact (by decide : HOL.chr 'd' ≠ HOL.chr 'e') (congrArg (fun z => HD (explode z)) e)
  have ne1 : mlit "pending" ≠ mlit "decs" := by
    intro e
    exact (by decide : HOL.chr 'p' ≠ HOL.chr 'd') (congrArg (fun z => HD (explode z)) e)
  have ne2 : mlit "pending" ≠ mlit "env" := by
    intro e
    exact (by decide : HOL.chr 'p' ≠ HOL.chr 'e') (congrArg (fun z => HD (explode z)) e)
  have ne3 : mlit "pending" ≠ mlit "x" := by
    intro e
    exact (by decide : HOL.chr 'p' ≠ HOL.chr 'x') (congrArg (fun z => HD (explode z)) e)
  have ne4 : mlit "env" ≠ mlit "decs" := by
    intro e
    exact (by decide : HOL.chr 'e' ≠ HOL.chr 'd') (congrArg (fun z => HD (explode z)) e)
  rw [eval_body,pairMatch _ _ _ _ _ _ _ ne0,evaluate.eq_12,
    readRef _ _ _ _ _ _ hp.2.1 hp']
  · simp [fix_clock,can_pmatch_all,MAP,HD,pmatch,lit_same_type,evaluate_match,ALL_DISTINCT,
      pat_bindings,namespaceProps.alist_to_ns_nil,(namespaceProps.nsAppend_nsEmpty _).2,
      eval_fail,evaluate.eq_6,do_con_check,REVERSE]
    rw [evaluate.eq_2,evaluate.eq_3]
    simp [fix_clock,evaluate.eq_7,namespaceProps.Aux.nsLookup_nsBind_eq,ne4,HD,build_conv,REVERSE]
  · simp [namespaceProps.Aux.nsLookup_nsBind_eq,ne1,ne2,ne3,hp.1]

/- HOL4: exp_sim F (:'ffi) ∧ state_rel H G C fr pe (s:'ffi evalSem$state) t ∧
  compiler_closure comp dec st0 c (:'ffi) ∧ compiler_reach comp st0 st_v ∧
  v_rel fr pe c c' ∧
  data_v st_v ∧ data_v decs_v ∧ dec decs_v = SOME decs ⇒
  ∃env e ck t1 res.
    do_opapp [c'; Conv NONE [Conv NONE [nat_to_v gen; nat_to_v id];
                             st_v; decs_v]] = SOME (env,e) ∧
    (∀k. evaluate (t with clock := ck + k) env [e] = (t1 with clock := k,res)) ∧
    t1.eval_state = t.eval_state ∧
    state_rel H G C fr pe
      (s with ptr_eq_oracle :=
         closure_ptr_eq c (Conv NONE [Conv NONE [nat_to_v gen; nat_to_v id];
                                      st_v; decs_v])
           s.refs s.ptr_eq_oracle (:'ffi))
      (t1 with clock := s.clock) ∧
    (comp ((gen,id),st_v,decs) = NONE ⇒ res = Rerr (Rraise bind_exn_v)) ∧
    (∀st_v2 bs ws.
       comp ((gen,id),st_v,decs) = SOME (st_v2,bs,ws) ∧ data_v st_v2 ⇒
       ∃bs_v ws_v. res = Rval [Conv NONE [st_v2; bs_v; ws_v]] ∧
                   v_to_mlstring bs_v = SOME bs ∧
                   v_to_word64_list ws_v = SOME ws) -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem compiler_closure_run {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) comp dec st0 c st_v c' decs_v decs gen id,
      exp_sim False (itself.the_value : itself φ) ∧ state_rel H G C fr pe s t ∧
      compiler_closure comp dec st0 c (itself.the_value : itself φ) ∧ compiler_reach comp st0 st_v ∧
      v_rel fr pe c c' ∧
      data_v st_v ∧ data_v decs_v ∧ dec decs_v = some decs →
      ∃ env e ck, ∃ t1 : state φ, ∃ res,
        do_opapp [c', Conv none [Conv none [nat_to_v gen, nat_to_v id],
                                 st_v, decs_v]] = some (env,e) ∧
        (∀ k, evaluate ({ t with clock := ck + k }) env [e] = ({ t1 with clock := k },res)) ∧
        t1.eval_state = t.eval_state ∧
        state_rel H G C fr pe
          ({ s with ptr_eq_oracle := closure_ptr_eq c (Conv none [Conv none [nat_to_v gen, nat_to_v id], st_v, decs_v]) s.refs s.ptr_eq_oracle (itself.the_value : itself φ) })
          ({ t1 with clock := s.clock }) ∧
        (comp ((gen,id),st_v,decs) = none → res = Rerr (Rraise bind_exn_v)) ∧
        (∀ st_v2 bs ws,
           comp ((gen,id),st_v,decs) = some (st_v2,bs,ws) ∧ data_v st_v2 →
           ∃ bs_v ws_v, res = Rval [Conv none [st_v2, bs_v, ws_v]] ∧
                       v_to_mlstring bs_v = some bs ∧
                       v_to_word64_list ws_v = some ws) := by
  rintro H G C fr pe s t comp dec st0 c st c' dv ds g i ⟨sim,hs,hc,reach,vc,dst,ddv,decode⟩
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  let arg := Conv none [Conv none [nat_to_v g,nat_to_v i],st,dv]
  have da : data_v arg := by simp [arg,data_v,data_v_list,nat_to_v,dst,ddv]
  obtain ⟨env,e,app,body⟩ := hc g i st dv ds ⟨reach,dst,ddv,decode⟩
  obtain ⟨en,app',he⟩ := do_opapp_rel _ _ _ fr pe [c',arg]
    ⟨app,vc,v_rel_data_v_refl _ _ _ da,trivial⟩
  obtain ⟨k,refs,po,r,run,out⟩ := body s.refs s.ptr_eq_oracle
  have nr : ∀ a, r ≠ Rerr (Rabort a) := by
    intro a
    split at out
    · simp [out]
    · obtain ⟨_,_,hr,_⟩ := out
      simp [hr]
  have ptr := evalSemProps.closure_ptr_eq_thm (φ := φ) _ _ _ _ _ _ _ _ _ _
    ⟨app,nr _,run⟩
  let u : semanticPrimitives.state φ := ⟨k,s.refs,s.ffi,s.next_type_stamp,s.next_exn_stamp,
    none,s.ptr_eq_oracle,fun _ => (False,fun _ _ _ => 0)⟩
  have ev := (source_eval_semProof.evaluate_to_evalSem_NONE (φ := φ)).1 _ _ _ _ _
    ⟨run u ⟨rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨extra,fr1,t1,r1,ev',sub,h1,res⟩ := sim _ _ _ _ _ _ _ _ _ _ _
    ⟨ev.2,nr _,state_rel_no_eval _ _ _ _ _ _ _ k hs,he⟩
  have ht : t1.clock = 0 := h1.1
  have es := h1.2.2.2.2.2.2.2
  simp only [source_eval_semProof.to_evalSem,Option.map_none,if_true,Prod.mk.injEq] at es
  have nt : r1 ≠ Rerr (Rabort Rtimeout_error) := by
    intro hr
    subst r1
    rcases r with _ | (_ | a) <;> simp [res_rel] at res
    exact nr a rfl
  refine ⟨_,_,k+extra,t1,r1,app',?_,es.2.1.symm,?_,?_,?_⟩
  · intro n
    have evn := lift_exp _ _ _ _ _ ev' nt n
    rw [ht,Nat.zero_add] at evn
    exact evn
  · rw [ptr]
    exact state_rel_restore _ _ _ _ _ _ _ fr1 0 refs po t1 ⟨hs,sub,h1⟩
  · intro h
    rw [h] at out
    subst r
    rcases r1 with _ | (x | _) <;> simp [res_rel] at res ⊢
    exact (v_rel_data_v _ _ _ _ data_v_exn_values.2.2.2).mp res
  · rintro st2 bs ws ⟨h,ds2⟩
    rw [h] at out
    obtain ⟨b,w,rfl,hb,hw⟩ := out
    have db : data_v b := by unfold v_to_mlstring at hb; split at hb <;> first | contradiction | trivial
    have dw := v_to_word64_list_data_v _ _ hw
    have dr : data_v (Conv none [st2,b,w]) := by simp [data_v,data_v_list,ds2,db,dw]
    rcases r1 with xs | (_ | _) <;> try contradiction
    obtain rfl := ((data_v_v_rel fr1 pe).2 [_] ⟨dr,trivial⟩ xs).mp res
    exact ⟨b,w,rfl,hb,hw⟩

/- HOL4: (∀v. data_v v ⇒ concrete_v v) ∧
  (∀vs. data_v_list vs ⇒ concrete_v_list vs) -/
theorem data_v_concrete_v :
    (∀ v, data_v v → concrete_v v) ∧
      (∀ vs, data_v_list vs → concrete_v_list vs) := by
  have vals (x : v) : data_v x → concrete_v x := by
    induction x using (_root_.measure (fun a : v => sizeOf a)).wf.induction with
    | h x ih =>
      intro hx
      cases x <;> simp only [data_v, concrete_v] at hx ⊢ <;> try contradiction
      all_goals
        rename_i xs
        have sub : ∀ a ∈ xs, data_v a → concrete_v a := fun a ha => ih a (by
          change sizeOf a < sizeOf _
          exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem ha) (by simp <;> omega))
        clear ih
        induction xs <;> simp_all [data_v_list,concrete_v_list]
  refine ⟨vals,?_⟩
  intro xs
  induction xs <;> simp_all [data_v_list,concrete_v_list]

/- HOL4: exp_sim F (:'ffi) ∧ state_rel H G C fr pe (s:'ffi evalSem$state) t ∧
  s.eval_state = SOME (EvalRun r) ∧ env_rel fr pe env1 env2 ∧
  r.decode_decs decs_v = SOME decs ∧ data_v decs_v ∧
  data_v r.compiler_state ⇒
  let env_pe = pe with v := nsBind «x» (Conv NONE [Env env2 id; decs_v]) pe.v in
  (r.compiler (id,r.compiler_state,decs) = NONE ⇒
   ∃ck t1.
     (∀k. evaluate (t with clock := ck + k) env_pe [eval_body] =
            (t1 with clock := k,
             Rval [Conv NONE [Env env2 id; Litv (StrLit «Compiler error»)]])) ∧
     state_rel H G C fr pe
       (s with ptr_eq_oracle :=
          eval_fail_ptr_eq [Env env1 id; decs_v] s.eval_state s.refs
            s.ptr_eq_oracle (:'ffi))
       (t1 with clock := s.clock)) ∧
  (∀st_v2 rest.
     r.compiler (id,r.compiler_state,decs) = SOME (st_v2,rest) ∧
     data_v st_v2 ⇒
     ∃ck t1.
       state_rel H G C fr pe
         (s with <| eval_state :=
                      SOME (EvalRun (add_decs_generation
                                       (r with compiler_state := st_v2)));
                    ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>)
         (t1 with clock := s.clock) ∧
       evaluate (t with clock := ck) env_pe [eval_body] =
         (t1 with clock := 0,Rerr (Rabort Rtimeout_error)) ∧
       ∀k. evaluate (t with clock := ck + k + 1) env_pe [eval_body] =
             case evaluate_decs (t1 with clock := k) env2
                    (MAP compile_dec decs) of
             | (st2,Rval env3) =>
                 (case declare_env st2.eval_state (extend_dec_env env3 env2) of
                  | NONE => (st2,Rerr (Rabort Rtype_error))
                  | SOME (x,es2) =>
                      (st2 with eval_state :=
                         reset_env_generation t.eval_state es2,
                       Rval [Conv NONE [x; Litv (StrLit «»)]]))
             | (st2,Rerr (Rraise v)) =>
                 (st2 with eval_state :=
                    reset_env_generation t.eval_state st2.eval_state,
                  Rerr (Rraise v))
             | (st2,Rerr (Rabort a)) => (st2,Rerr (Rabort a))) -/
end source_eval_initProof

namespace Aux.M8PartB
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps source_eval_initProof

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem runBody {φ : Type} (pe : EnvV) (t u : state φ) (env : EnvV) (g i : Nat)
    (dv st cl : v) (env' : EnvV) (e : exp) (ck k : Nat) (res : result (List v) v)
    (hp : ∀ n, n ∈ [mlit "pending",mlit "state",mlit "compiler"] →
      nsLookup pe.v (Short n) = some (Loc True (prelude_loc pe n)))
    (rp : store_lookup (prelude_loc pe (mlit "pending")) t.refs = some (Refv (Litv (IntLit 0))))
    (rs : store_lookup (prelude_loc pe (mlit "state")) t.refs = some (Refv st))
    (rc : store_lookup (prelude_loc pe (mlit "compiler")) t.refs = some (Refv cl))
    (app : do_opapp [cl, Conv none [Conv none [nat_to_v g,nat_to_v i],st,dv]] = some (env',e))
    (hu : ∃ z, u.eval_state = some (EvalDecs z))
    (ev : evaluate {t with clock := ck+k} env' [e] = ({u with clock := k},res)) :
    let run := evaluate {t with clock := ck+1+k}
      {pe with v := nsBind (mlit "x") (Conv none [Env env (g,i),dv]) pe.v} [eval_body]
    (res = Rerr (Rraise bind_exn_v) → run = ({u with clock := k},
      Rval [Conv none [Env env (g,i),Litv (StrLit (mlit "Compiler error"))]])) ∧
    (∀ st2 bs ws refs, res = Rval [Conv none [st2,bs,ws]] →
      store_assign (prelude_loc pe (mlit "state")) (Refv st2) u.refs = some refs →
      ∀ a b ds, do_eval_res [Env env (g,i),st,dv,st2,bs,ws] {u with clock := k,refs := refs} =
        (a,Rval (env,ds)) → a.clock = k → a.eval_state = some (EvalDecs b) →
      run = if k = 0 then (a,Rerr (Rabort Rtimeout_error)) else
        match evaluate_decs (dec_clock a) env ds with
        | (s,Rval v) =>
          match evalSem.declare_env s.eval_state (extend_dec_env v env) with
          | none => (s,Rerr (Rabort Rtype_error))
          | some (x,es) => ({s with eval_state := evalSem.reset_env_generation u.eval_state es},
                Rval [Conv none [x,Litv (StrLit (mlit ""))]])
        | (s,Rerr (Rraise v)) =>
          ({s with eval_state := evalSem.reset_env_generation u.eval_state s.eval_state},Rerr (Rraise v))
        | (s,Rerr (Rabort a)) => (s,Rerr (Rabort a))) := by
  letI : Nonempty φ := ⟨t.ffi.ffi_state⟩
  obtain ⟨_,cons,lite,_,handleE,con,identE,_,appE,_,_,mat,letE,_,_,_,_,_,_,pm,_⟩ :=
    full_evaluate_def (φ := φ)
  have pp := hp (mlit "pending") (by simp)
  have ps := hp (mlit "state") (by simp)
  have pc := hp (mlit "compiler") (by simp)
  have dr (n x) (h : store_lookup n t.refs = some (Refv x)) :
      do_app (t.refs,t.ffi) Opderef [Loc True n] = some ((t.refs,t.ffi),Rval x) := by
    delta do_app
    dsimp only
    rw [h]
  have eid : do_app (t.refs,t.ffi) Env_id [Env env (g,i)] =
      some ((t.refs,t.ffi),Rval (Conv none [nat_to_v g,nat_to_v i])) := rfl
  have step : ck+1+k = ck+k+1 := by omega
  have z0 : mlit "pending" ≠ mlit "decs" :=
    fun h => (by decide : HOL.lit "pending" ≠ HOL.lit "decs") (congrArg explode h)
  have z1 : mlit "pending" ≠ mlit "env" :=
    fun h => (by decide : HOL.lit "pending" ≠ HOL.lit "env") (congrArg explode h)
  have z2 : mlit "pending" ≠ mlit "x" :=
    fun h => (by decide : HOL.lit "pending" ≠ HOL.lit "x") (congrArg explode h)
  have z3 : mlit "state" ≠ mlit "decs" :=
    fun h => (by decide : HOL.lit "state" ≠ HOL.lit "decs") (congrArg explode h)
  have z4 : mlit "state" ≠ mlit "env" :=
    fun h => (by decide : HOL.lit "state" ≠ HOL.lit "env") (congrArg explode h)
  have z5 : mlit "state" ≠ mlit "x" :=
    fun h => (by decide : HOL.lit "state" ≠ HOL.lit "x") (congrArg explode h)
  have z6 : mlit "compiler" ≠ mlit "decs" :=
    fun h => (by decide : HOL.lit "compiler" ≠ HOL.lit "decs") (congrArg explode h)
  have z7 : mlit "compiler" ≠ mlit "env" :=
    fun h => (by decide : HOL.lit "compiler" ≠ HOL.lit "env") (congrArg explode h)
  have z8 : mlit "compiler" ≠ mlit "x" :=
    fun h => (by decide : HOL.lit "compiler" ≠ HOL.lit "x") (congrArg explode h)
  have z9 : mlit "decs" ≠ mlit "env" :=
    fun h => (by decide : HOL.lit "decs" ≠ HOL.lit "env") (congrArg explode h)
  have z10 : mlit "env" ≠ mlit "decs" :=
    fun h => (by decide : HOL.lit "env" ≠ HOL.lit "decs") (congrArg explode h)
  have z11 : mlit "state" ≠ mlit "st" :=
    fun h => (by decide : HOL.lit "state" ≠ HOL.lit "st") (congrArg explode h)
  have z12 : mlit "compiler" ≠ mlit "st" :=
    fun h => (by decide : HOL.lit "compiler" ≠ HOL.lit "st") (congrArg explode h)
  have z13 : mlit "env" ≠ mlit "st" :=
    fun h => (by decide : HOL.lit "env" ≠ HOL.lit "st") (congrArg explode h)
  have z14 : mlit "decs" ≠ mlit "st" :=
    fun h => (by decide : HOL.lit "decs" ≠ HOL.lit "st") (congrArg explode h)
  have z15 : mlit "ws" ≠ mlit "bs" :=
    fun h => (by decide : HOL.lit "ws" ≠ HOL.lit "bs") (congrArg explode h)
  have z16 : mlit "ws" ≠ mlit "st2" :=
    fun h => (by decide : HOL.lit "ws" ≠ HOL.lit "st2") (congrArg explode h)
  have z17 : mlit "bs" ≠ mlit "st2" :=
    fun h => (by decide : HOL.lit "bs" ≠ HOL.lit "st2") (congrArg explode h)
  have z18 : mlit "state" ≠ mlit "ws" :=
    fun h => (by decide : HOL.lit "state" ≠ HOL.lit "ws") (congrArg explode h)
  have z19 : mlit "state" ≠ mlit "bs" :=
    fun h => (by decide : HOL.lit "state" ≠ HOL.lit "bs") (congrArg explode h)
  have z20 : mlit "state" ≠ mlit "st2" :=
    fun h => (by decide : HOL.lit "state" ≠ HOL.lit "st2") (congrArg explode h)
  have z21 : mlit "st2" ≠ mlit "ws" :=
    fun h => (by decide : HOL.lit "st2" ≠ HOL.lit "ws") (congrArg explode h)
  have z22 : mlit "st2" ≠ mlit "bs" :=
    fun h => (by decide : HOL.lit "st2" ≠ HOL.lit "bs") (congrArg explode h)
  have z23 : mlit "env" ≠ mlit "ws" :=
    fun h => (by decide : HOL.lit "env" ≠ HOL.lit "ws") (congrArg explode h)
  have z24 : mlit "env" ≠ mlit "bs" :=
    fun h => (by decide : HOL.lit "env" ≠ HOL.lit "bs") (congrArg explode h)
  have z25 : mlit "env" ≠ mlit "st2" :=
    fun h => (by decide : HOL.lit "env" ≠ HOL.lit "st2") (congrArg explode h)
  have z26 : mlit "st" ≠ mlit "ws" :=
    fun h => (by decide : HOL.lit "st" ≠ HOL.lit "ws") (congrArg explode h)
  have z27 : mlit "st" ≠ mlit "bs" :=
    fun h => (by decide : HOL.lit "st" ≠ HOL.lit "bs") (congrArg explode h)
  have z28 : mlit "st" ≠ mlit "st2" :=
    fun h => (by decide : HOL.lit "st" ≠ HOL.lit "st2") (congrArg explode h)
  have z29 : mlit "decs" ≠ mlit "ws" :=
    fun h => (by decide : HOL.lit "decs" ≠ HOL.lit "ws") (congrArg explode h)
  have z30 : mlit "decs" ≠ mlit "bs" :=
    fun h => (by decide : HOL.lit "decs" ≠ HOL.lit "bs") (congrArg explode h)
  have z31 : mlit "decs" ≠ mlit "st2" :=
    fun h => (by decide : HOL.lit "decs" ≠ HOL.lit "st2") (congrArg explode h)
  have z32 : mlit "bs" ≠ mlit "ws" :=
    fun h => (by decide : HOL.lit "bs" ≠ HOL.lit "ws") (congrArg explode h)
  dsimp only
  simp [eval_body,mat,cons,identE,lite,letE,appE,con,handleE,pm,can_pmatch_all,MAP,pmatch,
    pmatch_list,LENGTH,pat_bindings,pats_bindings,ALL_DISTINCT,namespaceProps.alist_to_ns_cons,
    namespaceProps.alist_to_ns_nil,namespaceProps.nsAppend_nsBind,(namespaceProps.nsAppend_nsEmpty _).2,
    namespaceProps.Aux.nsLookup_nsBind_eq,nsOptBind,REVERSE,HD,do_con_check,build_conv,
    z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,
    pp,ps,pc,dr _ _ rp,dr _ _ rs,dr _ _ rc,eid,step,app,dec_clock,ev,evaluate.list_result]
  constructor
  · rintro rfl
    simp [mat,cons,identE,lite,letE,appE,con,handleE,pm,can_pmatch_all,MAP,pmatch,
      pmatch_list,LENGTH,pat_bindings,pats_bindings,ALL_DISTINCT,namespaceProps.alist_to_ns_cons,
      namespaceProps.alist_to_ns_nil,namespaceProps.nsAppend_nsBind,(namespaceProps.nsAppend_nsEmpty _).2,
      namespaceProps.Aux.nsLookup_nsBind_eq,nsOptBind,REVERSE,HD,do_con_check,build_conv,eval_fail,lit_same_type,
      z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,ps,dec_clock,evaluate.list_result]
  · rintro st2 bs ws refs rfl hw a b ds hd ha hb
    have wr : do_app (u.refs,u.ffi) Opassign [Loc True (prelude_loc pe (mlit "state")),st2] =
        some ((refs,u.ffi),Rval (Conv none [])) := by
      delta do_app
      dsimp only
      rw [hw]
    obtain ⟨z,hz⟩ := hu
    simp [mat,cons,identE,lite,letE,appE,con,handleE,pm,can_pmatch_all,MAP,pmatch,
      pmatch_list,LENGTH,pat_bindings,pats_bindings,ALL_DISTINCT,namespaceProps.alist_to_ns_cons,
      namespaceProps.alist_to_ns_nil,namespaceProps.nsAppend_nsBind,(namespaceProps.nsAppend_nsEmpty _).2,
      namespaceProps.Aux.nsLookup_nsBind_eq,nsOptBind,REVERSE,HD,do_con_check,build_conv,eval_fail,lit_same_type,
      z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,ps,dec_clock,evaluate.list_result,wr,hd,ha]
    simp only [hz,evalSem.do_eval_init,do_eval_fail,eval_result]
    by_cases hk : k = 0
    · rw [if_pos hk,if_pos hk]
    rw [if_neg hk,if_neg hk]
    generalize evaluate_decs _ _ _ = q
    rcases q with ⟨s,v | (x | err)⟩
    · cases hd : evalSem.declare_env s.eval_state (extend_dec_env v env) with
      | none => simp [hd]
      | some p => rcases p with ⟨x,es⟩; simp [hd,HD]
    · rfl
    · rfl
end Aux.M8PartB

namespace source_eval_initProof
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps Aux.M8PartB

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem evaluate_eval_body_run {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) r env1 env2 decs_v decs id,
      exp_sim False (itself.the_value : itself φ) ∧ state_rel H G C fr pe s t ∧
      s.eval_state = some (EvalRun r) ∧ env_rel fr pe env1 env2 ∧
      r.decode_decs decs_v = some decs ∧ data_v decs_v ∧
      data_v r.compiler_state →
      let env_pe := { pe with v := nsBind (mlit "x") (Conv none [Env env2 id, decs_v]) pe.v }
      (r.compiler (id,r.compiler_state,decs) = none →
       ∃ ck, ∃ t1 : state φ,
         (∀ k, evaluate ({ t with clock := ck + k }) env_pe [eval_body] =
                ({ t1 with clock := k },
                 Rval [Conv none [Env env2 id, Litv (StrLit (mlit "Compiler error"))]])) ∧
         state_rel H G C fr pe
           ({ s with ptr_eq_oracle := eval_fail_ptr_eq [Env env1 id, decs_v] s.eval_state s.refs s.ptr_eq_oracle (itself.the_value : itself φ) })
           ({ t1 with clock := s.clock })) ∧
      (∀ st_v2 rest,
         r.compiler (id,r.compiler_state,decs) = some (st_v2,rest) ∧
         data_v st_v2 →
         ∃ ck, ∃ t1 : state φ,
           state_rel H G C fr pe
             ({ s with  eval_state :=
                          some (EvalRun (add_decs_generation
                                           ({ r with compiler_state := st_v2 }))),
                        ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle  })
             ({ t1 with clock := s.clock }) ∧
           evaluate ({ t with clock := ck }) env_pe [eval_body] =
             ({ t1 with clock := 0 },Rerr (Rabort Rtimeout_error)) ∧
           ∀ k, evaluate ({ t with clock := ck + k + 1 }) env_pe [eval_body] =
                 match evaluate_decs ({ t1 with clock := k }) env2
                        (MAP compile_dec decs) with
                 | (st2,Rval env3) =>
                     (match evalSem.declare_env st2.eval_state (extend_dec_env env3 env2) with
                      | none => (st2,Rerr (Rabort Rtype_error))
                      | some (x,es2) =>
                          ({ st2 with eval_state := evalSem.reset_env_generation t.eval_state es2 },
                           Rval [Conv none [x, Litv (StrLit (mlit ""))]]))
                 | (st2,Rerr (Rraise v)) =>
                     ({ st2 with eval_state := evalSem.reset_env_generation t.eval_state st2.eval_state },
                      Rerr (Rraise v))
                 | (st2,Rerr (Rabort a)) => (st2,Rerr (Rabort a))) := by
  rintro H G C fr pe s t r env1 env2 dv ds ⟨g,i⟩ ⟨sim,hs,he,_,hd,dd,dst⟩
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  have ok := hs.2.2.2.2.2.2.1
  have rel := hs.2.2.2.2.2.2.2
  rw [he,if_neg (by simp)] at rel
  obtain ⟨hh,⟨cl0,ht⟩,hf,hp,⟨x,hx,hv⟩,⟨cl,hc,hcl,hcc⟩⟩ := rel
  obtain rfl := (v_rel_data_v _ _ _ _ dst).mp hv
  obtain ⟨env,e,ck,u,res,app,run,hu,st,fail,succ⟩ :=
    compiler_closure_run H G C fr pe s t r.compiler r.decode_decs r.compiler_state
      r.closure r.compiler_state cl dv ds g i ⟨sim,hs,hcc,.refl,hcl,dst,dd,hd⟩
  have look (n x) (hn : n ∈ [mlit "pending",mlit "state",mlit "compiler"])
      (h : EL (prelude_loc pe n) t.refs = Refv x) :
      store_lookup (prelude_loc pe n) t.refs = some (Refv x) := by
    rw [store_lookup,if_pos (ok.1 n hn).2.1,h]
  have act (k) := runBody pe t u env2 g i dv r.compiler_state cl env e ck k res
    (fun n hn => (ok.1 n hn).1) (look _ _ (by simp) hp) (look _ _ (by simp) hx)
    (look _ _ (by simp) hc) app ⟨_,hu.trans ht⟩ (run k)
  dsimp only
  constructor
  · intro ha
    refine ⟨ck+1,u,fun k => (act k).1 (fail ha),?_⟩
    rw [he] at st ⊢
    exact st
  · rintro st2 ⟨bs,ws⟩ ⟨ha,ds2⟩
    obtain ⟨v1,v2,hr,hb,hw⟩ := succ _ _ _ ⟨ha,ds2⟩
    obtain ⟨_,ff,ty,ex,po,refs,ok',rel'⟩ := st
    dsimp only at rel'
    rw [he,if_neg (by simp)] at rel'
    obtain ⟨_,_,_,hp',⟨v',hv',_⟩,⟨c',hc',vc',_⟩⟩ := rel'
    have ps := ok'.1 (mlit "state") (by simp)
    let xs := LUPDATE (Refv st2) (prelude_loc pe (mlit "state")) u.refs
    have write : store_assign (prelude_loc pe (mlit "state")) (Refv st2) u.refs = some xs := by
      dsimp only at hv'
      rw [store_assign,if_pos ⟨ps.2.1,by rw [hv']; trivial⟩]
    let r' := add_decs_generation {r with compiler_state := st2}
    let b := adjust_decs inc_compile_decs C {r' with closure := cl0}
    let a := {u with eval_state := some (EvalDecs b),refs := xs,ptr_eq_oracle := shift_seq 1 u.ptr_eq_oracle}
    have run2 (k) : do_eval_res [Env env2 (g,i),r.compiler_state,dv,st2,v1,v2]
        {u with clock := k,refs := xs} =
        ({a with clock := k},Rval (env2,MAP compile_dec ds)) := by
      have agree := (hf (g,i) r.compiler_state ds).symm.trans ha
      simp [do_eval_res,hu,ht,evalSem.do_eval,adjust_decs,hd,data_v_concrete_v.1 _ dd,
        compiler_agrees,agree,hb,hw,data_v_concrete_v.1 _ ds2,data_v_concrete_v.1 _ dst]
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    have transition (k) := (act k).2 _ _ _ _ hr write _ b _ (run2 k) rfl rfl
    refine ⟨ck+1,a,?_,?_,?_⟩
    · obtain ⟨m,hm⟩ := evalSemProps.compiler_closure_ptr_eq (φ := φ) _ _ _ _ _ _ _ g i s.refs
        s.ptr_eq_oracle ⟨hcc,.refl,dst,dd,hd⟩
      have dis := ok'.2
      simp [ALL_DISTINCT] at dis
      obtain ⟨⟨d1,_⟩,d2⟩ := dis
      refine ⟨rfl,ff,ty,ex,?_,refs_rel_LUPDATE _ _ _ _ _ _ ⟨refs,ps.2.2⟩,?_,?_⟩
      · change shift_seq 1 u.ptr_eq_oracle = shift_seq 1 s.ptr_eq_oracle
        dsimp only at po
        rw [po,hm,evalSemProps.shift_seq_skip_ptr_eq]
      · simpa only [a,xs,prelude_ok,refLen] using ok'
      · simp only [Option.some_ne_none,if_false]
        refine ⟨hh,⟨cl0,rfl⟩,hf,?_,⟨st2,refAt _ _ _ ps.2.1,v_rel_data_v_refl _ _ _ ds2⟩,
          ⟨c',?_,vc',evalSemProps.compiler_closure_reach _ _ _ _ _ ⟨hcc,.step .refl ha⟩⟩⟩
        · exact (refOther _ _ _ _ d1).trans hp'
        · exact (refOther _ _ _ _ (Ne.symm d2)).trans hc'
    · exact transition 0
    · intro k
      rw [Nat.add_assoc (ck+1) k 1,transition,if_neg (by omega),hu]
      rfl

/- HOL4: state_rel H G C fr pe s (t:'ffi evalSem$state) ∧
  s.eval_state = SOME (EvalRun y) ⇒
  state_rel H G C fr pe
    (s with eval_state :=
       reset_env_generation (SOME (EvalRun p)) s.eval_state)
    (t with eval_state :=
       reset_env_generation
         (SOME (EvalDecs (adjust_decs inc_compile_decs C (p with closure := cl))))
         t.eval_state) -/
theorem state_rel_reset_env_generation {φ : Type} :
    ∀ H G C fr pe (s : state φ) (t : state φ) y p cl,
      state_rel H G C fr pe s t ∧
      s.eval_state = some (EvalRun y) →
      state_rel H G C fr pe
        ({ s with eval_state := evalSem.reset_env_generation (some (EvalRun p)) s.eval_state })
        ({ t with eval_state := evalSem.reset_env_generation (some (EvalDecs (adjust_decs inc_compile_decs C ({ p with closure := cl })))) t.eval_state }) := by
  rintro H G C fr pe s t y p cl ⟨⟨a,b,c,d,e,f,g,h⟩,hs⟩
  simp [hs,eval_rel] at h
  obtain ⟨hh,⟨cl',ht⟩,rest⟩ := h
  rw [hs,ht]
  refine ⟨a,b,c,d,e,f,g,?_⟩
  simp only [evalSem.reset_env_generation,reduceCtorEq,if_false]
  exact ⟨hh,⟨cl',rfl⟩,rest⟩

/- HOL4: ∀n vs env.
    pmatch_list envC st (REPLICATE n Pany) vs env =
    if LENGTH vs = n then Match env else Match_type_error -/
theorem pmatch_list_REPLICATE_Pany :
    ∀ envC st,
      ∀ n vs env,
        pmatch_list envC st (REPLICATE n Pany) vs env =
        if LENGTH vs = n then Match env else Match_type_error := by
  intro c s n
  induction n with
  | zero => intro vs e; cases vs <;> simp [REPLICATE,pmatch_list,LENGTH]
  | succ n ih =>
    intro vs e
    cases vs <;> simp [REPLICATE,pmatch_list,pmatch,LENGTH,ih]

/- HOL4: (∀c sa x y. v_rel fr pe x y ∧ check_shape c sa x ⇒ check_shape c sa y) ∧
  (∀c sas xs ys.
     LIST_REL (v_rel fr pe) xs ys ∧ check_shapes c sas xs ⇒
     check_shapes c sas ys) -/
theorem v_rel_check_shape :
    ∀ fr pe,
      (∀ c sa x y, v_rel fr pe x y ∧ check_shape c sa x → check_shape c sa y) ∧
      (∀ c sas xs ys,
         LIST_REL (v_rel fr pe) xs ys ∧ check_shapes c sas xs →
         check_shapes c sas ys) := by
  intro fr pe
  have one (c : «namespace» mlstring mlstring (Nat × stamp)) (sa : shape_assert) :
      ∀ x y, v_rel fr pe x y ∧ check_shape c sa x → check_shape c sa y := by
    induction sa using shape_assert.rec (motive_2 := fun sas =>
      ∀ xs ys, LIST_REL (v_rel fr pe) xs ys ∧ check_shapes c sas xs → check_shapes c sas ys) with
    | AnyA => intros; trivial
    | PrimA ty =>
      rintro x y ⟨h,hc⟩
      rw [check_shape] at hc ⊢
      rw [(v_rel_check_type _ _ _ _ ty h).2 hc]
      exact hc
    | ConsA cn =>
      rintro x y ⟨h,hc⟩
      rw [check_shape] at hc ⊢
      cases x <;> try (exact False.elim (hc rfl))
      rename_i opt xs
      cases opt <;> try (exact False.elim (hc rfl))
      obtain ⟨ys,rfl,p⟩ := (valueShape ..).mp h
      have len : LENGTH ys = LENGTH xs := by
        clear hc h
        induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL,LENGTH]
      simpa only [pmatch,pmatch_list_REPLICATE_Pany,len] using hc
    | TupleA sas ih =>
      rintro x y ⟨h,hc⟩
      cases x <;> simp only [check_shape] at hc <;> try contradiction
      rename_i opt xs
      cases opt <;> simp only [check_shape] at hc <;> try contradiction
      obtain ⟨ys,rfl,p⟩ := (valueShape ..).mp h
      exact ih xs ys ⟨p,hc⟩
    | ListA sa ih =>
      rintro x y ⟨h,hc⟩
      rw [check_shape] at hc ⊢
      split at hc <;> try contradiction
      rename_i xs hx
      obtain ⟨ys,hy,p⟩ := v_rel_v_to_list fr pe x xs y ⟨hx,h⟩
      rw [hy]
      clear hx hy h
      induction xs generalizing ys with
      | nil => cases ys <;> first | trivial | contradiction
      | cons a xs it =>
        cases ys with
        | nil => contradiction
        | cons b ys => exact ⟨ih a b ⟨p.1,hc.1⟩,it hc.2 ys p.2⟩
    | nil xs ys h =>
      revert xs ys
      rintro (_|⟨x,xs⟩) (_|⟨y,ys⟩) ⟨h,hc⟩ <;> first | trivial | contradiction
    | cons sa sas ha ht xs ys h =>
      revert xs ys
      rintro (_|⟨x,xs⟩) (_|⟨y,ys⟩) ⟨h,hc⟩ <;> try contradiction
      exact ⟨ha x y ⟨h.1,hc.1⟩,ht xs ys ⟨h.2,hc.2⟩⟩
  refine ⟨one,?_⟩
  intro c sas
  induction sas with
  | nil =>
    rintro (_|⟨x,xs⟩) (_|⟨y,ys⟩) ⟨h,hc⟩ <;> first | trivial | contradiction
  | cons sa sas ih =>
    rintro (_|⟨x,xs⟩) (_|⟨y,ys⟩) ⟨h,hc⟩ <;> try contradiction
    exact ⟨one c sa x y ⟨h.1,hc.1⟩,ih xs ys ⟨h.2,hc.2⟩⟩

/- HOL4: (H ⇒ exp_sim F (:'ffi)) ⇒
  (∀(s:'ffi evalSem$state) env es s1 r.
     evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
     ∀G C fr pe t env2.
       state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ⇒
       ∃ck fr1 t1 r1.
         evaluate (t with clock := t.clock + ck) env2 (MAP compile_exp es) =
           (t1,r1) ∧
         fr ⊑ fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
         res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1) ∧
  (∀(s:'ffi evalSem$state) env v pes err_v s1 r.
     evaluate_match s env v pes err_v = (s1,r) ∧
     r ≠ Rerr (Rabort Rtype_error) ⇒
     ∀G C fr pe t env2 v2 err_v2.
       state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ∧
       v_rel fr pe v v2 ∧ v_rel fr pe err_v err_v2 ⇒
       ∃ck fr1 t1 r1.
         evaluate_match (t with clock := t.clock + ck) env2 v2
           (MAP (λ(p,e). (compile_pat p, compile_exp e)) pes) err_v2 =
           (t1,r1) ∧
         fr ⊑ fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
         res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1) ∧
  (∀(s:'ffi evalSem$state) env ds s1 r.
     evaluate_decs s env ds = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
     ∀G C fr pe t env2.
       state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ⇒
       ∃ck fr1 t1 r1.
         evaluate_decs (t with clock := t.clock + ck) env2
           (MAP compile_dec ds) = (t1,r1) ∧
         fr ⊑ fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
         res_rel (nenv_rel fr1 pe) (v_rel fr1 pe) r r1) -/
end source_eval_initProof

namespace Aux.M8PartB
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps source_eval_initProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def ExpCase {φ : Type} (H : Prop) (s : state φ) (env : EnvV) (es : List exp) :=
  ∀ s1 r,
         evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) →
         ∀ G C fr pe (t : state φ) env2,
           state_rel H G C fr pe s t ∧ env_rel fr pe env env2 →
           ∃ ck fr1 t1 r1,
             evaluate ({ t with clock := t.clock + ck }) env2 (MAP compile_exp es) =
               (t1,r1) ∧
             SUBMAP fr fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
             res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1

def MatchCase {φ : Type} (H : Prop) (s : state φ) (env : EnvV) (v : semanticPrimitives.v) (pes : List (pat × exp)) (err_v : semanticPrimitives.v) :=
  ∀ s1 r,
         evaluate_match s env v pes err_v = (s1,r) ∧
         r ≠ Rerr (Rabort Rtype_error) →
         ∀ G C fr pe (t : state φ) env2 v2 err_v2,
           state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ∧
           v_rel fr pe v v2 ∧ v_rel fr pe err_v err_v2 →
           ∃ ck fr1 t1 r1,
             evaluate_match ({ t with clock := t.clock + ck }) env2 v2
               (MAP (fun (p,e) => (compile_pat p, compile_exp e)) pes) err_v2 =
               (t1,r1) ∧
             SUBMAP fr fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
             res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1

def DecCase {φ : Type} (H : Prop) (s : state φ) (env : EnvV) (ds : List dec) :=
  ∀ s1 r,
         evaluate_decs s env ds = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) →
         ∀ G C fr pe (t : state φ) env2,
           state_rel H G C fr pe s t ∧ env_rel fr pe env env2 →
           ∃ ck fr1 t1 r1,
             evaluate_decs ({ t with clock := t.clock + ck }) env2
               (MAP compile_dec ds) = (t1,r1) ∧
             SUBMAP fr fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
             res_rel (nenv_rel fr1 pe) (v_rel fr1 pe) r r1

theorem reflMap (fr : Fr) : SUBMAP fr fr := fun _ h => ⟨h,rfl⟩

theorem transMap {a b c : Fr} (p : SUBMAP a b) (q : SUBMAP b c) : SUBMAP a c :=
  fun x h => ⟨(q x (p x h).1).1,(p x h).2.trans (q x (p x h).1).2⟩

theorem clockJoin {φ : Type} {s u : state φ} {e es k xs}
    (h : evaluate {s with clock := s.clock+k} e es = (u,Rval xs)) (n : Nat) :
    evaluate {s with clock := s.clock+(k+n)} e es = ({u with clock := u.clock+n},Rval xs) := by
  rw [← Nat.add_assoc]
  exact lift_exp _ _ _ _ _ h (by simp) n

theorem decJoin {φ : Type} {s u : state φ} {e es k xs}
    (h : evaluate_decs {s with clock := s.clock+k} e es = (u,Rval xs)) (n : Nat) :
    evaluate_decs {s with clock := s.clock+(k+n)} e es = ({u with clock := u.clock+n},Rval xs) := by
  rw [← Nat.add_assoc]
  exact lift_decs _ _ _ _ _ h (by simp) n

theorem headRel {φ : Type} {s u : state φ} {env e xs ys fr pe}
    (ev : evaluate s env [e] = (u,Rval xs)) (h : LIST_REL (v_rel fr pe) xs ys) :
    v_rel fr pe (HD xs) (HD ys) := by
  obtain ⟨x,rfl⟩ := evalSemProps.evaluate_sing _ _ _ _ _ ev
  cases ys <;> simp [LIST_REL,HD] at *
  exact h.1

theorem reverseRel {fr pe xs ys} (h : LIST_REL (v_rel fr pe) xs ys) :
    LIST_REL (v_rel fr pe) (REVERSE xs) (REVERSE ys) := by
  have snoc {a b x y} (ha : LIST_REL (v_rel fr pe) a b) (hx : v_rel fr pe x y) :
      LIST_REL (v_rel fr pe) (a ++ [x]) (b ++ [y]) := by
    induction a generalizing b <;> cases b <;> simp_all [LIST_REL]
  induction xs generalizing ys with
  | nil => cases ys <;> first | contradiction | trivial
  | cons x xs ih =>
    cases ys <;> simp only [LIST_REL] at h
    simp only [REVERSE,List.reverse_cons]
    exact snoc (ih h.2) h.1

theorem argFailure {φ : Type} [Nonempty φ] (s u : state φ) (e : EnvV) es err
    (h : evaluate s e (MAP compile_exp (REVERSE es)) = (u,Rerr err)) :
    evaluate s e (MAP compile_exp [App Eval es]) = (u,Rerr err) := by
  obtain ⟨_,cons,_,_,_,con,_,_,app,_⟩ := full_evaluate_def (φ := φ)
  rcases es with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;>
    simp [compile_exp,MAP,REVERSE,app,cons,con,do_con_check] at h ⊢ <;> rw [h]

theorem argInit {φ : Type} [Nonempty φ] (s u : state φ) (e pe : EnvV) es w
    (h : evaluate s e (MAP compile_exp (REVERSE es)) = (u,Rval [w]))
    (hs : u.clock ≠ 0)
    (he : nsLookup e.v (Short (mlit "$init")) = some (Closure pe (mlit "x") init_body)) :
    evaluate s e (MAP compile_exp [App Eval es]) =
      evaluate (dec_clock u) {pe with v := nsBind (mlit "x") w pe.v} [init_body] := by
  have len := evalSemProps.evaluate_length.1 _ _ _ _ _ h
  simp [MAP,LENGTH,REVERSE] at len
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len.symm
  obtain ⟨_,cons,_,_,_,_,identE,_,app,_⟩ := full_evaluate_def (φ := φ)
  simp [MAP,REVERSE] at h
  simp [compile_exp,MAP,REVERSE,app,cons,identE,h,he,HD,do_opapp,hs]

theorem argPair {φ : Type} [Nonempty φ] (s u : state φ) (e pe : EnvV) es w v
    (h : evaluate s e (MAP compile_exp (REVERSE es)) = (u,Rval [v,w]))
    (hs : u.clock ≠ 0)
    (he : nsLookup e.v (Short (mlit "$eval")) = some (Closure pe (mlit "x") eval_body)) :
    evaluate s e (MAP compile_exp [App Eval es]) =
      evaluate (dec_clock u) {pe with v := nsBind (mlit "x") (Conv none [w,v]) pe.v} [eval_body] := by
  have len := evalSemProps.evaluate_length.1 _ _ _ _ _ h
  rcases es with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩ <;> simp [MAP,LENGTH,REVERSE] at len
  obtain ⟨_,cons,_,_,_,con,identE,_,app,_⟩ := full_evaluate_def (φ := φ)
  simp [MAP,REVERSE] at h
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,if_true,app,REVERSE,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.cons_append]
  rw [cons,con]
  simp [do_con_check,REVERSE,h,identE,he,HD,build_conv,do_opapp,hs]

theorem pairCall {φ : Type} [Nonempty φ] {t b : state φ} {en pe : EnvV} {es ys k w v}
    (h : evaluate {t with clock := t.clock+k} en (MAP compile_exp (REVERSE es)) = (b,Rval ys))
    (hy : REVERSE ys = [w,v])
    (he : nsLookup en.v (Short (mlit "$eval")) = some (Closure pe (mlit "x") eval_body)) (j : Nat) :
    evaluate {t with clock := t.clock+(k+(j+1))} en (MAP compile_exp [App Eval es]) =
      evaluate {b with clock := b.clock+j} {pe with v := nsBind (mlit "x") (Conv none [w,v]) pe.v} [eval_body] := by
  have hy' : ys = [v,w] := by simpa [REVERSE] using congrArg List.reverse hy
  subst ys
  rw [argPair _ _ _ _ _ _ _ (clockJoin h (j+1)) (by dsimp; omega) he]
  simp [dec_clock]

/- Empty expression list -/
theorem simCase1 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v), ExpCase H st env [] := by
  rintro s env  u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  cases ev
  exact ⟨0,fr,_,_,rfl,reflMap _,hs,trivial⟩

/- Expression sequence -/
theorem simCase2 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) e1 e2 es,
           (∀ st' v3 v1, evaluate st env [e1] = (st',v3) ∧ v3 = Rval v1 → ExpCase H st' env (e2::es)) ∧ ExpCase H st env [e1] →
           ExpCase H st env (e1::e2::es) := by
  rintro s env e e2 es ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  have next := step _ _ _ ⟨h,rfl⟩
  have hen := env_rel_SUBMAP _ _ _ _ _ ⟨he,sub⟩
  have hy' := headRel h hy
  split at ev <;> rename_i d vs hd <;> cases ev
  · obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨hd,by simp⟩ _ _ _ _ _ _ ⟨st,hen⟩
    obtain ⟨zs,rfl,hz'⟩ := (res_rel_Rval ..).mp hz
    refine ⟨k+j,f,c,Rval (HD ys :: zs),?_,transMap sub sub',st',
      ⟨v_rel_SUBMAP.1 _ _ _ _ hy' _ sub',hz'⟩⟩
    simp only [MAP,List.map_cons] at hc
    rw [clockJoin hb j]
    dsimp only
    rw [hc]
  · obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨hd,nr⟩ _ _ _ _ _ _ ⟨st,hen⟩
    refine ⟨k+j,f,c,z,?_,transMap sub sub',st',hz⟩
    simp only [MAP,List.map_cons] at hc
    rw [clockJoin hb j]
    dsimp only
    rw [hc]
    cases z <;> cases vs <;> first | contradiction | rfl

/- Literal -/
theorem simCase3 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) l, ExpCase H st env [Lit l] := by
  rintro s env l u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  cases ev
  exact ⟨0,fr,_,_,rfl,reflMap _,hs,⟨v_rel_data_v_refl _ _ _ trivial,trivial⟩⟩

/- Raise -/
theorem simCase4 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) e, ExpCase H st env [e] → ExpCase H st env [Raise e] := by
  rintro s env e ih u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  cases ev
  exact ⟨k,m,b,Rerr (Rraise (HD ys)),by rw [hb],sub,st,headRel h hy⟩

/- Exception handler -/
theorem simCase5 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) e pes,
           (∀ st' v2 v4 v,
              evaluate st env [e] = (st',v2) ∧ v2 = Rerr v4 ∧ v4 = Rraise v ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) v →
              MatchCase H st' env v pes v) ∧ ExpCase H st env [e] →
           ExpCase H st env [Handle e pes] := by
  rintro s env e ps ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  · rename_i a xs h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
    obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
    simp only [MAP,List.map_cons,List.map_nil] at hb
    exact ⟨k,m,b,Rval ys,by rw [hb],sub,st,hy⟩
  case h_3 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    obtain rfl := (res_rel_abort ..).mp rel
    simp only [MAP,List.map_cons,List.map_nil] at hb
    exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a x h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨y,rfl,hy⟩ := (res_rel_Rraise ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  split at ev
  case isFalse => cases ev; contradiction
  rename_i good
  have chk := can_pmatch_all_rel _ _ _ _ _ _ _ _ ⟨good,st.2.2.2.2.2.1,hy⟩
  have next := step _ _ _ _ ⟨h,rfl,rfl,good⟩
  obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨ev,nr⟩ _ _ _ _ _ _ _ _
    ⟨st,env_rel_SUBMAP _ _ _ _ _ ⟨he,sub⟩,hy,hy⟩
  refine ⟨k+j,f,c,z,?_,transMap sub sub',st',hz⟩
  have hj := lift_exp _ _ _ _ _ hb (by simp) j
  simp only [Nat.add_assoc] at hj
  rw [hj]
  simp only [MAP,List.map_map,Function.comp_def,((env_rel_def ..).mp he).1] at chk ⊢
  rw [if_pos chk]
  exact hc

/- Constructor -/
theorem simCase6 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) cn es, (do_con_check env.c cn (LENGTH es) → ExpCase H st env (REVERSE es)) → ExpCase H st env [Con cn es] := by
  rintro s env cn es step u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case isFalse => cases ev; contradiction
  rename_i hcon
  have ih := step hcon
  have chk : do_con_check en.c cn (LENGTH (List.map compile_exp es)) := by
    simpa [LENGTH,((env_rel_def ..).mp he).1] using hcon
  simp only [if_pos chk, REVERSE,List.map_reverse]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,REVERSE,List.map_reverse] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,REVERSE,List.map_reverse] at hb
  split at ev
  · cases ev; contradiction
  rename_i v hv
  cases ev
  obtain ⟨w,hw,hw'⟩ := build_conv_rel _ _ _ _ _ _ _ ⟨hv,reverseRel hy⟩
  refine ⟨k,m,b,Rval [w],?_,sub,st,⟨hw',trivial⟩⟩
  rw [hb]
  dsimp only
  rw [((env_rel_def ..).mp he).1,hw]

/- Variable lookup -/
theorem simCase7 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) n, ExpCase H st env [Ident n] := by
  rintro s env n u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  · cases ev; contradiction
  rename_i x h
  cases ev
  obtain ⟨w,hw,rel⟩ := env_rel_lookup _ _ _ _ _ _ ⟨he,h⟩
  rw [hw]
  exact ⟨0,fr,_,_,rfl,reflMap _,hs,⟨rel,trivial⟩⟩

/- Closure -/
theorem simCase8 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) x e, ExpCase H st env [Fun x e] := by
  rintro s env n e u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  cases ev
  exact ⟨0,fr,_,_,rfl,reflMap _,hs,⟨(valueShape ..).mpr ⟨en,rfl,he⟩,trivial⟩⟩

/- Eval uses the prelude closures. The extra tick pays for the call itself. -/
theorem simEval {φ : Type} [Nonempty φ] {H : Prop} (sim : H → exp_sim False (itself.the_value : itself φ)) :
    ∀ (st : state φ) (env : sem_env v) op es, op = Eval →
           (∀ st' v11 vs v env' e,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op = Opapp ∧ do_opapp (REVERSE vs) = some v ∧
              v = (env',e) ∧ st'.clock ≠ 0 →
              ExpCase H (dec_clock st') env' [e]) ∧
           (∀ st' v11 vs st1 v3 v5 env1 decs,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op = Eval ∧
              do_eval_init (REVERSE vs) st'.eval_state (itself.the_value : itself φ) = none ∧ do_eval_fail (REVERSE vs) st'.eval_state = none ∧
              do_eval_res (REVERSE vs) st' = (st1,v3) ∧ v3 = Rval v5 ∧ v5 = (env1,decs) ∧ st1.clock ≠ 0 →
              DecCase H (dec_clock st1) env1 decs) ∧
           (∀ st' v11 vs v2 v v' env' e,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op = ThunkOp ForceThunk ∧
              dest_thunk (REVERSE vs) st'.refs = IsThunk v2 v ∧ v2 = NotEvaluated ∧ do_opapp [v, Conv none []] = some v' ∧
              v' = (env',e) ∧ st'.clock ≠ 0 →
              ExpCase H (dec_clock st') env' [e]) ∧ ExpCase H st env (REVERSE es) →
           ExpCase H st env [App op es] := by
  rintro s env op es ho ⟨app,de,th,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  subst op
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    rcases q with _ | e
    · cases err <;> contradiction
    exact ⟨k,m,b,_,argFailure _ _ _ _ _ hb,sub,st,rel⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  have rev := reverseRel hy
  have hp := ((env_rel_def ..).mp he).2.2
  simp only [reduceCtorEq,if_false,if_true] at ev
  split at ev
  case h_2 =>
    rename_i es' init
    cases ev
    have len : LENGTH (REVERSE xs) = 1 := by
      apply Classical.byContradiction
      intro ne
      have bad := (state_rel_eval_arity _ _ _ _ _ _ _ _ st).1 ne
      rw [init] at bad
      contradiction
    generalize hx : REVERSE xs = vs at rev init len
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨y,hy'⟩ := List.length_eq_one_iff.mp (listLength rev)
    have : ys = [y] := by simpa [REVERSE] using congrArg List.reverse hy'
    subst ys
    change LIST_REL _ [x] [y] at rev
    obtain ⟨refs,hi,hr⟩ := evaluate_init_body _ _ _ _ _ _ _ _ _ _ ⟨st,init,rev.1⟩
    refine ⟨k+1,m,_,Rval [Conv none []],?_,sub,hr,⟨v_rel_data_v_refl _ _ _ trivial,trivial⟩⟩
    rw [argInit _ _ _ _ _ _ (clockJoin hb 1) (by simp) hp.1]
    simpa [dec_clock] using hi
  rename_i init
  have len : LENGTH (REVERSE xs) = 2 := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,hf,hr⟩ := state_rel_eval_arity _ _ _ _ _ _ _ _ st
    rw [hf ne,hr ne] at ev
    cases ev
    contradiction
  generalize hx : REVERSE xs = vs at rev init len ev
  have ly := listLength rev
  rw [len] at ly
  rcases vs with _ | ⟨x,_ | ⟨dv,_ | ⟨_,_⟩⟩⟩ <;> simp [LENGTH] at len
  generalize hy' : REVERSE ys = ws at ly rev
  rcases ws with _ | ⟨y,_ | ⟨dw,_ | ⟨_,_⟩⟩⟩ <;> simp [LENGTH] at ly
  have call := pairCall hb hy' hp.2
  rcases state_rel_eval_state _ _ _ _ _ _ _ st with none | ⟨p,pend|run⟩
  · simp [none,do_eval_fail,do_eval_res,evalSem.do_eval] at ev
    obtain ⟨rfl,rfl⟩ := ev
    contradiction
  · rw [pend] at ev
    simp only [do_eval_fail,eval_fail_ptr_eq] at ev
    rw [← pend] at ev
    cases ev
    refine ⟨k+(0+1),m,b,Rval [Conv none [y,Litv (StrLit (mlit "Compiler error"))]],?_,sub,st,?_⟩
    · rw [call]
      exact evaluate_eval_body_pending _ _ _ _ _ _ _ _ _ _ ⟨st,pend⟩
    · exact ⟨(valueShape ..).mpr ⟨_,rfl,rev.1,v_rel_data_v_refl _ _ _ trivial,trivial⟩,trivial⟩
  · have hh := st.2.2.2.2.2.2.2
    rw [run,if_neg (by simp)] at hh
    obtain ⟨cl,ht⟩ := hh.2.1
    have der : ∃ ans, do_eval_run [x,dv] p = some ans := by
      cases hr : do_eval_run [x,dv] p with
      | some ans => exact ⟨_,rfl⟩
      | none =>
        simp [do_eval_fail,do_eval_res,run,evalSem.do_eval,hr] at ev
        exact (nr ev.2.symm).elim
    obtain ⟨ans,hr⟩ := der
    cases x <;> try contradiction
    rename_i env1 id
    obtain ⟨env2,rfl,er⟩ := (valueShape ..).mp rev.1
    unfold do_eval_run at hr
    dsimp only at hr
    split at hr <;> try contradiction
    rename_i ds hd
    split at hr <;> try contradiction
    rename_i data
    obtain ⟨dd,dp⟩ := not_not.mp data
    have dvEq := (v_rel_data_v _ _ _ _ dd).mp rev.2.1
    subst dw
    have body := evaluate_eval_body_run _ _ _ _ _ _ _ _ _ _ _ _ id
      ⟨sim hh.1,st,run,er,hd,dd,dp⟩
    have result : ∀ x y, v_rel m pe x y →
        v_rel m pe (Conv none [x,Litv (StrLit (mlit "Compiler error"))])
          (Conv none [y,Litv (StrLit (mlit "Compiler error"))]) :=
      fun x y r => (valueShape ..).mpr ⟨_,rfl,r,v_rel_data_v_refl _ _ _ trivial,trivial⟩
    split at hr
    · rename_i fail
      obtain ⟨j,c,hc,sc⟩ := body.1 fail
      have hf : do_eval_fail [Env env1 id,dv] a.eval_state =
          some (Conv none [Env env1 id,Litv (StrLit (mlit "Compiler error"))]) := by
        simp [run,do_eval_fail,do_eval_run,hd,dd,dp,fail]
      rw [hf] at ev
      cases ev
      refine ⟨k+(j+1),m,_,Rval [Conv none [Env env2 id,Litv (StrLit (mlit "Compiler error"))]],?_,sub,sc,⟨result _ _ rev.1,trivial⟩⟩
      rw [call,st.1,Nat.add_comm a.clock j]
      exact hc _
    rename_i st2 bs ws success
    split at hr <;> try contradiction
    rename_i dst
    obtain ⟨j,c,sc,timeout,hc⟩ := body.2 _ _ ⟨success,dst⟩
    let p' := add_decs_generation {p with compiler_state := st2}
    let a' := {a with eval_state := some (EvalRun p'),ptr_eq_oracle := shift_seq 1 a.ptr_eq_oracle}
    have hf : do_eval_fail [Env env1 id,dv] a.eval_state = none := by
      simp [run,do_eval_fail,do_eval_run,hd,dd,dp,success,dst]
    have hd' : do_eval_res [Env env1 id,dv] a = (a',Rval (env1,ds)) := by
      simp [do_eval_res,run,evalSem.do_eval,do_eval_run,hd,dd,dp,success,dst,a',p']
    rw [hf,hd'] at ev
    dsimp only at ev
    split at ev
    · rename_i zero
      obtain ⟨eu,er⟩ := Prod.mk.inj ev
      subst u r
      change a.clock = 0 at zero
      refine ⟨k+(j+1),m,{c with clock := 0},Rerr (Rabort Rtimeout_error),?_,sub,?_,rfl⟩
      · rw [call,st.1,zero,Nat.zero_add]
        exact timeout
      · rw [← zero]
        exact sc
    rename_i nz
    change a.clock ≠ 0 at nz
    specialize de a (Rval xs) xs
    rw [hx] at de
    have next := de _ _ _ _ _ ⟨h,rfl,by simp,by simp,rfl,init,hf,hd',rfl,rfl,nz⟩
    have sr : state_rel H G C m pe (dec_clock a') {c with clock := a.clock-1} :=
      state_rel_clock _ _ _ _ _ a' {c with clock := a.clock} (a.clock-1) sc
    have act (n : Nat) := hc (a.clock-1+n)
    have add (n : Nat) : b.clock+(j+n) = j+(a.clock-1+n)+1 := by rw [st.1]; omega
    split at ev
    · rename_i d out hv
      split at ev
      · cases ev; contradiction
      rename_i x es2 decl
      cases ev
      obtain ⟨n,f,t1,z,hz,sf,sc',hr'⟩ := next _ _ ⟨hv,by simp⟩ _ _ _ _ _ _ ⟨sr,er⟩
      obtain ⟨out',rfl,rel⟩ := (res_rel_Rval ..).mp hr'
      obtain ⟨x',es',decl',vx,sdecl⟩ := state_rel_declare_env _ _ _ _ _ _ _ _ _ _ _
        ⟨sc',env_rel_extend_dec_env _ _ _ _ _ _ ⟨rel,env_rel_SUBMAP _ _ _ _ _ ⟨er,sf⟩⟩,decl⟩
      obtain ⟨y,hy⟩ := evaluate_EvalRun.2.2 _ _ _ _ _ hv p' rfl
      have hes : ∃ w, es2 = some (EvalRun w) := runDecl (es := d.eval_state) ⟨_,hy⟩ decl
      obtain ⟨w,hw⟩ := hes
      have reset := state_rel_reset_env_generation _ _ _ _ _ _ _ w p cl ⟨sdecl,hw⟩
      rw [run]
      refine ⟨k+(j+n+1),f,{t1 with eval_state := evalSem.reset_env_generation b.eval_state es'},
        Rval [Conv none [x',Litv (StrLit (mlit ""))]],?_,transMap sub sf,?_,?_⟩
      · rw [call,add,act]
        dsimp only at hz
        rw [hz]
        dsimp only
        rw [decl']
      · rw [ht]; exact reset
      · exact ⟨(valueShape ..).mpr ⟨_,rfl,vx,v_rel_data_v_refl _ _ _ trivial,trivial⟩,trivial⟩
    · rename_i d x hv
      cases ev
      obtain ⟨n,f,t1,z,hz,sf,sc',hr'⟩ := next _ _ ⟨hv,by simp⟩ _ _ _ _ _ _ ⟨sr,er⟩
      obtain ⟨y,rfl,rel⟩ := (res_rel_Rraise ..).mp hr'
      obtain ⟨w,hw⟩ := evaluate_EvalRun.2.2 _ _ _ _ _ hv p' rfl
      have reset := state_rel_reset_env_generation _ _ _ _ _ _ _ w p cl ⟨sc',hw⟩
      rw [run]
      refine ⟨k+(j+n+1),f,{t1 with eval_state := evalSem.reset_env_generation b.eval_state t1.eval_state},
        Rerr (Rraise y),?_,transMap sub sf,?_,rel⟩
      · rw [call,add,act]
        dsimp only at hz
        rw [hz]
      · rw [ht]; exact reset
    · rename_i d err hv
      cases ev
      have ne : err ≠ Rtype_error := by simpa using nr
      obtain ⟨n,f,t1,z,hz,sf,sc',hr'⟩ := next _ _ ⟨hv,by simp [ne]⟩ _ _ _ _ _ _ ⟨sr,er⟩
      obtain rfl := (res_rel_abort ..).mp hr'
      refine ⟨k+(j+n+1),f,t1,Rerr (Rabort err),?_,transMap sub sf,sc',rfl⟩
      rw [call,add,act]
      dsimp only at hz
      rw [hz]

/- The other operations evaluate the compiled argument list directly. -/
theorem simOther {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) op es, op ≠ Eval →
           (∀ st' v11 vs v env' e,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op = Opapp ∧ do_opapp (REVERSE vs) = some v ∧
              v = (env',e) ∧ st'.clock ≠ 0 →
              ExpCase H (dec_clock st') env' [e]) ∧
           (∀ st' v11 vs st1 v3 v5 env1 decs,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op = Eval ∧
              do_eval_init (REVERSE vs) st'.eval_state (itself.the_value : itself φ) = none ∧ do_eval_fail (REVERSE vs) st'.eval_state = none ∧
              do_eval_res (REVERSE vs) st' = (st1,v3) ∧ v3 = Rval v5 ∧ v5 = (env1,decs) ∧ st1.clock ≠ 0 →
              DecCase H (dec_clock st1) env1 decs) ∧
           (∀ st' v11 vs v2 v v' env' e,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op = ThunkOp ForceThunk ∧
              dest_thunk (REVERSE vs) st'.refs = IsThunk v2 v ∧ v2 = NotEvaluated ∧ do_opapp [v, Conv none []] = some v' ∧
              v' = (env',e) ∧ st'.clock ≠ 0 →
              ExpCase H (dec_clock st') env' [e]) ∧ ExpCase H st env (REVERSE es) →
           ExpCase H st env [App op es] := by
  rintro s env op es ho ⟨app,de,th,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp.eq_def (App op es),if_neg ho,eqn,REVERSE]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,REVERSE,List.map_reverse] at hb

    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,REVERSE,List.map_reverse] at hb
  have rev := reverseRel hy
  unfold REVERSE at rev
  have val (j : Nat) := clockJoin hb j

  split at ev
  · rename_i opapp
    split at ev
    · cases ev; contradiction
    rename_i env' e ha
    obtain ⟨en',ht,hr⟩ := do_opapp_rel _ _ _ _ _ _ ⟨ha,rev⟩
    simp only [if_pos opapp]
    split at ev
    · rename_i zero
      cases ev
      refine ⟨k,m,b,Rerr (Rabort Rtimeout_error),?_,sub,st,rfl⟩
      rw [hb]
      dsimp only
      simp only [ht,if_pos (st.1.trans zero)]
    rename_i nz
    have ih' := app _ _ _ _ _ _ ⟨h,rfl,opapp,ha,rfl,nz⟩
    have sr : state_rel H G C m pe (dec_clock a) (dec_clock b) := by
      unfold dec_clock
      rw [st.1]
      exact state_rel_clock _ _ _ _ _ _ _ _ st
    obtain ⟨j,f,c,z,hc,sf,sc,hz⟩ := ih' _ _ ⟨ev,nr⟩ _ _ _ _ _ _ ⟨sr,hr⟩
    refine ⟨k+j,f,c,z,?_,transMap sub sf,sc,hz⟩
    rw [val j]
    dsimp only
    simp only [ht,if_neg (show b.clock+j ≠ 0 by rw [st.1];omega)]
    simp only [dec_clock,MAP,List.map_cons,List.map_nil] at hc ⊢
    rwa [show b.clock+j-1 = b.clock-1+j by rw [st.1]; omega]
  rename_i na
  simp only [if_neg na]
  split at ev
  · rename_i force
    have dest := dest_thunk_rel _ _ _ _ _ _ _ _ _ ⟨st,rev⟩
    simp only [if_pos force]
    split at ev <;> try (cases ev; contradiction)
    · rename_i v hd
      cases ev
      rw [hd] at dest
      obtain ⟨w,hw,hv⟩ := dest
      exact ⟨k,m,b,Rval [w],by rw [hb]; dsimp only; rw [hw],sub,st,⟨hv,trivial⟩⟩
    rename_i v hd
    rw [hd] at dest
    obtain ⟨w,hw,hv⟩ := dest
    split at ev
    · cases ev; contradiction
    rename_i env' e ha
    obtain ⟨en',ht,hr⟩ := do_opapp_rel _ _ _ m pe [w,Conv none []]
      ⟨ha,hv,v_rel_data_v_refl _ _ _ trivial,trivial⟩
    split at ev
    · rename_i zero
      cases ev
      refine ⟨k,m,b,Rerr (Rabort Rtimeout_error),?_,sub,st,rfl⟩
      rw [hb]
      simp only [hw,ht,if_pos (st.1.trans zero)]
    rename_i nz
    have next := th _ _ _ _ _ _ _ _ ⟨h,rfl,na,force,hd,rfl,ha,rfl,nz⟩
    have sr : state_rel H G C m pe (dec_clock a) (dec_clock b) := by
      unfold dec_clock
      rw [st.1]
      exact state_rel_clock _ _ _ _ _ _ _ _ st
    split at ev
    · rename_i d vs hx
      split at ev
      · cases ev; contradiction
      rename_i refs hu
      cases ev
      obtain ⟨j,f,c,z,hc,sf,sc,hz⟩ := next _ _ ⟨hx,by simp⟩ _ _ _ _ _ _ ⟨sr,hr⟩
      obtain ⟨ws,rfl,hws⟩ := (res_rel_Rval ..).mp hz
      obtain ⟨rs,hu',sr'⟩ := state_rel_update_thunk _ _ _ _ _ _ _ _ _ _ _ _
        ⟨sc,LIST_REL_v_rel_SUBMAP _ _ _ _ _ ⟨rev,sf⟩,hws,hu⟩
      refine ⟨k+j,f,_,Rval ws,?_,transMap sub sf,sr',hws⟩
      rw [val j]
      simp only [hw,ht,if_neg (show b.clock+j ≠ 0 by rw [st.1];omega)]
      simp only [dec_clock,MAP,List.map_cons,List.map_nil] at hc ⊢
      rw [show b.clock+j-1 = b.clock-1+j by rw [st.1]; omega,hc]
      dsimp only
      rw [hu']
    · rename_i d err hx
      cases ev
      obtain ⟨j,f,c,z,hc,sf,sc,hz⟩ := next _ _ ⟨hx,nr⟩ _ _ _ _ _ _ ⟨sr,hr⟩
      refine ⟨k+j,f,c,z,?_,transMap sub sf,sc,hz⟩
      rw [val j]
      simp only [hw,ht,if_neg (show b.clock+j ≠ 0 by rw [st.1];omega)]
      simp only [dec_clock,MAP,List.map_cons,List.map_nil] at hc ⊢
      rw [show b.clock+j-1 = b.clock-1+j by rw [st.1]; omega,hc]
      cases z <;> cases err <;> first | contradiction | rfl
  rename_i nt
  simp only [if_neg nt,if_neg ho]
  split at ev
  · rename_i ptr
    simp only [if_pos ptr]
    split at ev <;> try (cases ev; contradiction)
    rename_i x y heq
    change REVERSE xs = _ at heq
    change LIST_REL _ (REVERSE xs) _ at rev
    rw [heq] at rev
    generalize heq' : ys.reverse = ws at rev ⊢
    rcases ws with _|⟨p,_|⟨q,_|⟨_,_⟩⟩⟩ <;> simp only [LIST_REL,and_false,and_true] at rev
    have eq := state_rel_do_eq _ _ _ _ _ _ _ _ _ _ _ ⟨st,rev.1,rev.2⟩
    split at ev <;> cases ev <;> try contradiction
    rename_i bit test
    refine ⟨k,m,_,Rval [Boolv (bit ∧ a.ptr_eq_oracle 0 0)],?_,sub,
      (state_rel_stamps _ _ _ _ _ _ _ 0 (UPDATE 0 (shift_seq 1 (a.ptr_eq_oracle 0)) a.ptr_eq_oracle) st).2.2,
      ⟨v_rel_data_v_refl _ _ _ (data_v_Boolv _),trivial⟩⟩
    rw [hb]
    simp only [heq',eq,test,st.2.2.2.2.1]
  · rename_i np
    split at ev
    · cases ev; contradiction
    rename_i refs f r' ha
    cases ev
    obtain ⟨fr',refs',r2,ha',ext,sr,hr⟩ := do_app_rel _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨ha,st,rev⟩
    refine ⟨k,fr',_,evaluate.list_result r2,?_,transMap sub ext,sr,?_⟩
    · rw [hb]
      simp only [if_neg np,ha']
    · rcases r' with x | (x|x) <;> rcases r2 with y | (y|y) <;> first | contradiction | exact hr | exact ⟨hr,trivial⟩


/- Logical operation -/
theorem simCase10 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) lop e1 e2,
           (∀ st' v3 v1 v1' e,
              evaluate st env [e1] = (st',v3) ∧ v3 = Rval v1 ∧ do_log lop (HD v1) e2 = some v1' ∧ v1' = Exp e →
              ExpCase H st' env [e]) ∧ ExpCase H st env [e1] →
           ExpCase H st env [Log lop e1 e2] := by
  rintro s env l x y ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  split at ev
  · cases ev; contradiction
  · rename_i e hi
    have te := do_log_rel_Exp _ _ _ _ _ _ _ ⟨headRel h hy,hi⟩
    have next := step _ _ _ _ _ ⟨h,rfl,hi,rfl⟩
    obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨ev,nr⟩ _ _ _ _ _ _ ⟨st,env_rel_SUBMAP _ _ _ _ _ ⟨he,sub⟩⟩
    refine ⟨k+j,f,c,z,?_,transMap sub sub',st',hz⟩
    rw [clockJoin hb j]
    dsimp only
    rw [te]
    exact hc
  · rename_i e hi
    cases ev
    obtain ⟨te,rfl⟩ := do_log_rel_Val _ _ _ _ _ _ _ ⟨headRel h hy,hi⟩
    refine ⟨k,m,b,Rval [HD ys],?_,sub,st,⟨headRel h hy,trivial⟩⟩
    rw [hb]
    dsimp only
    rw [te]

/- Conditional -/
theorem simCase11 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) e1 e2 e3,
           (∀ st' v2 v e, evaluate st env [e1] = (st',v2) ∧ v2 = Rval v ∧ do_if (HD v) e2 e3 = some e → ExpCase H st' env [e]) ∧
           ExpCase H st env [e1] →
           ExpCase H st env [If e1 e2 e3] := by
  rintro s env x y z ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  split at ev
  · cases ev; contradiction
  rename_i e hi
  have te := do_if_rel _ _ _ _ _ _ _ ⟨headRel h hy,hi⟩
  have next := step _ _ _ _ ⟨h,rfl,hi⟩
  obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨ev,nr⟩ _ _ _ _ _ _ ⟨st,env_rel_SUBMAP _ _ _ _ _ ⟨he,sub⟩⟩
  refine ⟨k+j,f,c,z,?_,transMap sub sub',st',hz⟩
  rw [clockJoin hb j]
  dsimp only
  rw [te]
  exact hc

/- Pattern matching -/
theorem simCase12 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) e pes,
           (∀ st' v2 v,
              evaluate st env [e] = (st',v2) ∧ v2 = Rval v ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD v) →
              MatchCase H st' env (HD v) pes bind_exn_v) ∧ ExpCase H st env [e] →
           ExpCase H st env [Mat e pes] := by
  rintro s env e ps ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  split at ev
  case isFalse => cases ev; contradiction
  rename_i good
  have chk := can_pmatch_all_rel _ _ _ _ _ _ _ _ ⟨good,st.2.2.2.2.2.1,headRel h hy⟩
  have next := step _ _ _ ⟨h,rfl,good⟩
  obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨ev,nr⟩ _ _ _ _ _ _ _ _
    ⟨st,env_rel_SUBMAP _ _ _ _ _ ⟨he,sub⟩,headRel h hy,v_rel_data_v_refl _ _ _ data_v_exn_values.2.2.2⟩
  refine ⟨k+j,f,c,z,?_,transMap sub sub',st',hz⟩
  rw [clockJoin hb j]
  simp only [MAP,List.map_map,Function.comp_def,((env_rel_def ..).mp he).1] at chk ⊢
  rw [if_pos chk]
  exact hc

/- Let binding -/
theorem simCase13 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) xo e1 e2,
           (∀ st' v2 v, evaluate st env [e1] = (st',v2) ∧ v2 = Rval v → ExpCase H st' {env with v := nsOptBind xo (HD v) env.v} [e2]) ∧
           ExpCase H st env [e1] →
           ExpCase H st env [Let xo e1 e2] := by
  rintro s env x y z ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  have next := step _ _ _ ⟨h,rfl⟩
  have h2 := env_rel_nsOptBind _ _ _ _ _ _ x ⟨env_rel_SUBMAP _ _ _ _ _ ⟨he,sub⟩,headRel h hy⟩
  obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨ev,nr⟩ _ _ _ _ _ _ ⟨st,h2⟩
  refine ⟨k+j,f,c,z,?_,transMap sub sub',st',hz⟩
  rw [clockJoin hb j]
  exact hc

/- Recursive binding -/
theorem simCase14 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) funs e,
           (ALL_DISTINCT (MAP (fun (x,_,_) => x) funs) → ExpCase H st {env with v := build_rec_env funs env env.v} [e]) →
           ExpCase H st env [Letrec funs e] := by
  rintro s env fs e ih u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  have names : ALL_DISTINCT (MAP (fun (x,_,_) => x) (compile_funs fs)) =
      ALL_DISTINCT (MAP (fun (x,_,_) => x) fs) := by
    simpa [compile_funs,MAP,Function.comp_def] using
      ALL_DISTINCT_MAP_rename (MAP (fun (x,_,_) => x) fs)
  split at ev
  case isFalse => cases ev; contradiction
  rename_i hd
  simp only [if_pos (Eq.mpr names hd)]
  exact ih hd _ _ ⟨ev,nr⟩ _ _ _ _ _ _ ⟨hs,env_rel_build_rec_env _ _ _ _ _ _ _ ⟨he,he⟩⟩

/- Type annotation -/
theorem simCase15 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) e t, ExpCase H st env [e] → ExpCase H st env [Tannot e t] := by
  rintro s env e ty ih u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp]
  exact ih u r ⟨ev,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩

/- Location annotation -/
theorem simCase16 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) e l, ExpCase H st env [e] → ExpCase H st env [Lannot e l] := by
  rintro s env e l ih u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp]
  exact ih u r ⟨ev,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩

/- Open expression -/
theorem simCase17 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) path e,
           (∀ opened, open_dec_env path env = some opened → ExpCase H st (extend_dec_env opened env) [e]) → ExpCase H st env [Open path e] := by
  rintro s env p e ih u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  · cases ev; contradiction
  rename_i x h
  obtain ⟨w,hw,rel⟩ := env_rel_open_dec_env _ _ _ _ _ _ ⟨he,h⟩
  simp only [hw]
  exact ih _ h _ _ ⟨ev,nr⟩ _ _ _ _ _ _ ⟨hs,env_rel_extend_dec_env _ _ _ _ _ _ ⟨rel,he⟩⟩

/- Shape assertion -/
theorem simCase18 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) e sa, ExpCase H st env [e] → ExpCase H st env [Assert e sa] := by
  rintro s env e sa ih u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  split at ev <;> cases ev
  · rename_i hp
    refine ⟨k,m,b,_,?_,sub,st,show res_rel _ _ _ (Rval ys) from hy⟩
    rw [hb]
    dsimp only
    rw [((env_rel_def ..).mp he).1,if_pos ((v_rel_check_shape ..).1 _ _ _ _ ⟨headRel h hy,hp⟩)]
  · contradiction

/- Empty match -/
theorem simCase19 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) v err_v, MatchCase H st env v [] err_v := by
  rintro s env x err u r ⟨ev,nr⟩ G C fr pe t en y z ⟨hs,he,hx,hz⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  cases ev
  exact ⟨0,fr,_,_,rfl,reflMap _,hs,hz⟩

/- Match clause -/
theorem simCase20 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) v p e pes err_v,
           (∀ env_v',
              ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = Match env_v' →
              ExpCase H st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]) ∧
           (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match → MatchCase H st env v pes err_v) →
           MatchCase H st env v ((p,e)::pes) err_v := by
  rintro s env x p e ps err ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en y z ⟨hs,he,hx,hz⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  simp only [ALL_DISTINCT_pat_bindings_compile_pat,((env_rel_def ..).mp he).1]
  split at ev
  case isFalse => cases ev; contradiction
  rename_i dist
  simp only [if_pos dist]
  have hpm := (pmatch_rel fr pe).1 env.c s.refs p x [] t.refs y []
  split at ev <;> rename_i h
  all_goals first | (cases ev; contradiction) | skip
  all_goals
    specialize hpm ⟨by rw [h]; simp,hs.2.2.2.2.2.1,hx,trivial⟩
    rw [h] at hpm
  · rw [show pmatch _ _ _ _ _ = No_match from hpm]
    exact ih ⟨dist,h⟩ _ _ ⟨ev,nr⟩ _ _ _ _ _ _ _ _ ⟨hs,he,hx,hz⟩
  · obtain ⟨bs,hb,hrel⟩ := hpm
    rw [hb]
    rw [← ((env_rel_def ..).mp he).1]
    exact step _ ⟨dist,h⟩ _ _ ⟨ev,nr⟩ _ _ _ _ _ _ ⟨hs,env_rel_alist_to_ns _ _ _ _ _ _ ⟨he,hrel⟩⟩

/- Empty declaration list -/
theorem simCase21 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v), DecCase H st env [] := by
  rintro s env  u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  cases ev
  exact ⟨0,fr,_,_,rfl,reflMap _,hs,nenv_rel_nsEmpty ..⟩

/- Declaration sequence -/
theorem simCase22 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) d1 d2 ds,
           (∀ st1 v1 env1, evaluate_decs st env [d1] = (st1,v1) ∧ v1 = Rval env1 → DecCase H st1 (extend_dec_env env1 env) (d2::ds)) ∧
           DecCase H st env [d1] →
           DecCase H st env (d1::d2::ds) := by
  rintro s env x y ds ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  have next := step _ _ _ ⟨h,rfl⟩
  split at ev
  rename_i a2 r2 h2
  cases ev
  have ne : r2 ≠ Rerr (Rabort Rtype_error) := by rintro rfl; exact nr rfl
  obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨h2,ne⟩ _ _ _ _ _ _ ⟨st,
    env_rel_extend_dec_env _ _ _ _ _ _ ⟨hy,env_rel_SUBMAP _ _ _ _ _ ⟨he,sub⟩⟩⟩
  refine ⟨k+j,f,c,combine_dec_result ys z,?_,transMap sub sub',st',?_⟩
  · simp only [MAP,List.map_cons] at hc
    rw [decJoin hb j]
    dsimp only
    rw [hc]
  · rcases r2 with v | (v | v) <;> rcases z with w | (w | w) <;> try contradiction
    · exact nenv_rel_extend_dec_env _ _ _ _ _ _ ⟨hz,nenv_rel_SUBMAP _ _ _ _ _ ⟨hy,sub'⟩⟩
    · exact hz
    · exact hz

/- Value declaration -/
theorem simCase23 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) locs p e,
           (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e → ExpCase H st env [e]) → DecCase H st env [Dlet locs p e] := by
  rintro s env l p e step u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  simp only [ALL_DISTINCT_pat_bindings_compile_pat,check_exp_constructors_compile_exp,((env_rel_def ..).mp he).1]
  split at ev
  case isFalse => cases ev; contradiction
  rename_i good
  simp only [if_pos good]
  have ih := step good
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simpa using nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  cases ev
  have hpm := (pmatch_rel m pe).1 env.c u.refs p (HD xs) [] b.refs (HD ys) []
  generalize hp : pmatch env.c u.refs p (HD xs) [] = v at nr ⊢
  cases v <;> try contradiction
  all_goals
    specialize hpm ⟨by rw [hp]; simp,st.2.2.2.2.2.1,headRel h hy,trivial⟩
    rw [hp] at hpm
  · refine ⟨k,m,b,Rerr (Rraise bind_exn_v),?_,sub,st,v_rel_data_v_refl _ _ _ data_v_exn_values.2.2.2⟩
    rw [hb]
    dsimp only
    rw [show pmatch _ _ _ _ _ = No_match from hpm]
  · obtain ⟨bs,hw,hr⟩ := hpm
    refine ⟨k,m,b,Rval {v := alist_to_ns bs,c := nsEmpty},?_,sub,st,nenv_rel_alist_to_ns _ _ _ _ _ hr⟩
    rw [hb]
    dsimp only
    rw [hw]

/- Recursive declaration -/
theorem simCase24 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) locs funs, DecCase H st env [Dletrec locs funs] := by
  rintro s env l fs u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  have names : ALL_DISTINCT (MAP (fun (x,_,_) => x) (compile_funs fs)) =
      ALL_DISTINCT (MAP (fun (x,_,_) => x) fs) := by
    simpa [compile_funs,MAP,Function.comp_def] using
      ALL_DISTINCT_MAP_rename (MAP (fun (x,_,_) => x) fs)
  have props : EVERY (fun (_,_,e) => check_exp_constructors en.c e) (compile_funs fs) =
      EVERY (fun (_,_,e) => check_exp_constructors env.c e) fs := by
    clear ev names
    induction fs with
    | nil => rfl
    | cons a fs ih =>
      rcases a with ⟨n,x,e⟩
      simp only [compile_funs,List.map_cons,EVERY,check_exp_constructors_compile_exp,
        ((env_rel_def ..).mp he).1] at ih ⊢
      rw [ih]
  cases ev
  split at nr
  · rename_i hd
    have ha := And.intro (Eq.mpr names hd.1) (Eq.mpr props hd.2)
    simp only [if_pos ha,if_pos hd]
    exact ⟨0,fr,_,_,rfl,reflMap _,hs,nenv_rel_build_rec_env _ _ _ _ _ he⟩
  · contradiction

/- Type declaration -/
theorem simCase25 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) locs tds, DecCase H st env [Dtype locs tds] := by
  rintro s env l ds u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev <;> cases ev
  · rename_i hd
    simp only [if_pos hd,hs.2.2.1]
    exact ⟨0,fr,_,_,rfl,reflMap _,(state_rel_stamps _ _ _ _ _ _ _ _ s.ptr_eq_oracle hs).1,nenv_rel_nsEmpty ..⟩
  · contradiction

/- Type abbreviation -/
theorem simCase26 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) locs tvs tn t, DecCase H st env [Dtabbrev locs tvs tn t] := by
  rintro s env l vs n ty u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  cases ev
  exact ⟨0,fr,_,_,rfl,reflMap _,hs,nenv_rel_nsEmpty ..⟩

/- Environment declaration -/
theorem simCase27 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) n, DecCase H st env [Denv n] := by
  rintro s env n u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  · cases ev; contradiction
  rename_i x a h
  cases ev
  obtain ⟨w,b,hw,rel,ht⟩ := state_rel_declare_env _ _ _ _ _ _ _ _ _ _ _ ⟨hs,he,h⟩
  rw [hw]
  exact ⟨0,fr,_,_,rfl,reflMap _,ht,nenv_rel_nsSing _ _ _ _ _ rel⟩

/- Exception declaration -/
theorem simCase28 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) locs cn ts, DecCase H st env [Dexn locs cn ts] := by
  rintro s env l n ts u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  cases ev
  refine ⟨0,fr,_,_,rfl,reflMap _,?_,?_⟩
  · simpa only [hs.2.2.2.1] using (state_rel_stamps _ _ _ _ _ _ _ (s.next_exn_stamp+1) s.ptr_eq_oracle hs).2.1
  · rw [hs.2.2.2.1]
    exact nenv_rel_nsEmpty ..

/- Open declaration -/
theorem simCase29 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) locs path, DecCase H st env [Dopen locs path] := by
  rintro s env l path u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  · cases ev; contradiction
  rename_i x h
  cases ev
  obtain ⟨w,hw,rel⟩ := env_rel_open_dec_env _ _ _ _ _ _ ⟨he,h⟩
  rw [hw]
  exact ⟨0,fr,_,_,rfl,reflMap _,hs,rel⟩

/- Module declaration -/
theorem simCase30 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) mn ds, DecCase H st env ds → DecCase H st env [Dmod mn ds] := by
  rintro s env mn ds ih u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  rename_i a z h
  cases ev
  have ne : z ≠ Rerr (Rabort Rtype_error) := by rintro rfl; exact nr rfl
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,ne⟩ _ _ _ _ _ _ ⟨hs,he⟩
  simp only [MAP] at hb
  rcases z with v | (v | v) <;> rcases q with w | (w | w) <;> try contradiction
  · exact ⟨k,m,b,Rval {v := nsLift mn w.v,c := nsLift mn w.c},by rw [hb],sub,st,nenv_rel_nsLift _ _ _ _ _ rel⟩
  · exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,rel⟩
  · exact ⟨k,m,b,Rerr (Rabort w),by rw [hb],sub,st,rel⟩

/- Local declaration -/
theorem simCase31 {φ : Type} [Nonempty φ] {H : Prop} :
    ∀ (st : state φ) (env : sem_env v) lds ds,
           (∀ st1 v1 env1, evaluate_decs st env lds = (st1,v1) ∧ v1 = Rval env1 → DecCase H st1 (extend_dec_env env1 env) ds) ∧ DecCase H st env lds →
           DecCase H st env [Dlocal lds ds] := by
  rintro s env ls ds ⟨step,ih⟩ u r ⟨ev,nr⟩ G C fr pe t en ⟨hs,he⟩
  have eqn := (full_evaluate_def (φ := φ)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [eqn] at ev
  simp only [MAP,List.map_cons,List.map_nil,compile_exp,compile_dec]
  simp only [eqn]
  split at ev
  case h_2 =>
    rename_i a err h
    cases ev
    obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,nr⟩ _ _ _ _ _ _ ⟨hs,he⟩
    simp only [MAP,List.map_cons,List.map_nil] at hb
    rcases err with err|err
    · obtain ⟨w,rfl,hw⟩ := (res_rel_Rraise ..).mp rel
      exact ⟨k,m,b,Rerr (Rraise w),by rw [hb],sub,st,hw⟩
    · obtain rfl := (res_rel_abort ..).mp rel
      exact ⟨k,m,b,Rerr (Rabort err),by rw [hb],sub,st,rfl⟩
  rename_i a xs h
  obtain ⟨k,m,b,q,hb,sub,st,rel⟩ := ih _ _ ⟨h,by simp⟩ _ _ _ _ _ _ ⟨hs,he⟩
  obtain ⟨ys,rfl,hy⟩ := (res_rel_Rval ..).mp rel
  simp only [MAP,List.map_cons,List.map_nil] at hb
  have next := step _ _ _ ⟨h,rfl⟩
  obtain ⟨j,f,c,z,hc,sub',st',hz⟩ := next _ _ ⟨ev,nr⟩ _ _ _ _ _ _ ⟨st,env_rel_extend_dec_env _ _ _ _ _ _ ⟨hy,env_rel_SUBMAP _ _ _ _ _ ⟨he,sub⟩⟩⟩
  refine ⟨k+j,f,c,z,?_,transMap sub sub',st',hz⟩
  rw [decJoin hb j]
  exact hc

end Aux.M8PartB

namespace source_eval_initProof
open HOL ast mlstring «namespace» evalSem source_adjust_decsProof source_eval_init
open semanticPrimitives hiding state
open ffi misc semanticPrimitivesProps Aux.M8PartB

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem compile_evaluate_lemma {φ : Type} :
    ∀ H,
      (H → exp_sim False (itself.the_value : itself φ)) →
      (∀ (s : state φ) env es s1 r,
         evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) →
         ∀ G C fr pe (t : state φ) env2,
           state_rel H G C fr pe s t ∧ env_rel fr pe env env2 →
           ∃ ck fr1 t1 r1,
             evaluate ({ t with clock := t.clock + ck }) env2 (MAP compile_exp es) =
               (t1,r1) ∧
             SUBMAP fr fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
             res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1) ∧
      (∀ (s : state φ) env v pes err_v s1 r,
         evaluate_match s env v pes err_v = (s1,r) ∧
         r ≠ Rerr (Rabort Rtype_error) →
         ∀ G C fr pe (t : state φ) env2 v2 err_v2,
           state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ∧
           v_rel fr pe v v2 ∧ v_rel fr pe err_v err_v2 →
           ∃ ck fr1 t1 r1,
             evaluate_match ({ t with clock := t.clock + ck }) env2 v2
               (MAP (fun (p,e) => (compile_pat p, compile_exp e)) pes) err_v2 =
               (t1,r1) ∧
             SUBMAP fr fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
             res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1) ∧
      (∀ (s : state φ) env ds s1 r,
         evaluate_decs s env ds = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) →
         ∀ G C fr pe (t : state φ) env2,
           state_rel H G C fr pe s t ∧ env_rel fr pe env env2 →
           ∃ ck fr1 t1 r1,
             evaluate_decs ({ t with clock := t.clock + ck }) env2
               (MAP compile_dec ds) = (t1,r1) ∧
             SUBMAP fr fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧
             res_rel (nenv_rel fr1 pe) (v_rel fr1 pe) r r1) := by
  intro H sim
  by_cases non : Nonempty φ
  case neg =>
    refine ⟨?_,?_,?_⟩ <;> intro s <;> exact (non ⟨s.ffi.ffi_state⟩).elim
  apply full_evaluate_ind (ExpCase H) (MatchCase H) (DecCase H)
  refine ⟨simCase1,simCase2,simCase3,simCase4,simCase5,simCase6,simCase7,simCase8,?_,
    simCase10,simCase11,simCase12,simCase13,simCase14,simCase15,simCase16,simCase17,
    simCase18,simCase19,simCase20,simCase21,simCase22,simCase23,simCase24,simCase25,
    simCase26,simCase27,simCase28,simCase29,simCase30,simCase31⟩
  intro s env op es
  by_cases h : op = Eval
  · exact simEval sim s env op es h
  · exact simOther s env op es h

/- HOL4: exp_sim F (:'ffi) -/
theorem exp_sim_F {φ : Type} :
    exp_sim False (itself.the_value : itself φ) := by
  rintro s env es s1 r G C fr pe t env2 ⟨he,hn,hs,hr⟩
  exact (compile_evaluate_lemma (φ := φ) False False.elim).1 _ _ _ _ _
    ⟨he,hn⟩ _ _ _ _ _ _ ⟨hs,hr⟩

/- HOL4: (∀s env es s1 r.
     evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
     ∀G C fr pe t env2.
       state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ⇒
       ∃ck fr1 t1 r1.
         evaluate (t with clock := t.clock + ck) env2 (MAP compile_exp es) = (t1,r1) ∧ fr ⊑ fr1 ∧
         state_rel H G C fr1 pe s1 t1 ∧ res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1) ∧
  (∀s env v pes err_v s1 r.
     evaluate_match s env v pes err_v = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
     ∀G C fr pe t env2 v2 err_v2.
       state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ∧ v_rel fr pe v v2 ∧ v_rel fr pe err_v err_v2 ⇒
       ∃ck fr1 t1 r1.
         evaluate_match (t with clock := t.clock + ck) env2 v2 (MAP (λ(p,e). (compile_pat p,compile_exp e)) pes) err_v2 =
         (t1,r1) ∧ fr ⊑ fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧ res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1) ∧
  ∀s env ds s1 r.
    evaluate_decs s env ds = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
    ∀G C fr pe t env2.
      state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ⇒
      ∃ck fr1 t1 r1.
        evaluate_decs (t with clock := t.clock + ck) env2 (MAP compile_dec ds) = (t1,r1) ∧ fr ⊑ fr1 ∧
        state_rel H G C fr1 pe s1 t1 ∧ res_rel (nenv_rel fr1 pe) (v_rel fr1 pe) r r1 -/
theorem compile_evaluate {φ : Type} :
    ∀ H,
      (∀ (s : state φ) env es s1 r,
         evaluate s env es = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) →
         ∀ G C fr pe t env2,
           state_rel H G C fr pe s t ∧ env_rel fr pe env env2 →
           ∃ ck fr1 t1 r1,
             evaluate ({ t with clock := t.clock + ck }) env2 (MAP compile_exp es) = (t1,r1) ∧ SUBMAP fr fr1 ∧
             state_rel H G C fr1 pe s1 t1 ∧ res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1) ∧
      (∀ (s : state φ) env v pes err_v s1 r,
         evaluate_match s env v pes err_v = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) →
         ∀ G C fr pe t env2 v2 err_v2,
           state_rel H G C fr pe s t ∧ env_rel fr pe env env2 ∧ v_rel fr pe v v2 ∧ v_rel fr pe err_v err_v2 →
           ∃ ck fr1 t1 r1,
             evaluate_match ({ t with clock := t.clock + ck }) env2 v2 (MAP (fun (p,e) => (compile_pat p,compile_exp e)) pes) err_v2 =
             (t1,r1) ∧ SUBMAP fr fr1 ∧ state_rel H G C fr1 pe s1 t1 ∧ res_rel (LIST_REL (v_rel fr1 pe)) (v_rel fr1 pe) r r1) ∧
      ∀ (s : state φ) env ds s1 r,
        evaluate_decs s env ds = (s1,r) ∧ r ≠ Rerr (Rabort Rtype_error) →
        ∀ G C fr pe t env2,
          state_rel H G C fr pe s t ∧ env_rel fr pe env env2 →
          ∃ ck fr1 t1 r1,
            evaluate_decs ({ t with clock := t.clock + ck }) env2 (MAP compile_dec ds) = (t1,r1) ∧ SUBMAP fr fr1 ∧
            state_rel H G C fr1 pe s1 t1 ∧ res_rel (nenv_rel fr1 pe) (v_rel fr1 pe) r r1 := by
  exact fun H => compile_evaluate_lemma H (fun _ => exp_sim_F)

/- HOL4: ¬semantics_determ (s:'ffi evalSem$state) env p Fail ∧
  (∀k ffi r.
     evaluate_prog_with_clock s env k p = (ffi,r) ∧
     r ≠ Rerr (Rabort Rtype_error) ⇒
     ∃ck r'.
       evaluate_prog_with_clock (s':'ffi evalSem$state) env' (k + ck) p' =
         (ffi,r') ∧
       ∀a. r' = Rerr (Rabort a) ⇔ r = Rerr (Rabort a)) ⇒
  semantics_determ s' env' p' = semantics_determ s env p -/
theorem semantics_determ_clock_extra_rel {φ : Type} :
    ∀ (s : state φ) env p (s' : state φ) env' p',
      ¬semantics_determ s env p Fail ∧
      (∀ k ffi r,
         evaluate_prog_with_clock s env k p = (ffi,r) ∧
         r ≠ Rerr (Rabort Rtype_error) →
         ∃ ck r',
           evaluate_prog_with_clock s' env' (k + ck) p' =
             (ffi,r') ∧
           ∀ a, r' = Rerr (Rabort a) ↔ r = Rerr (Rabort a)) →
      semantics_determ s' env' p' = semantics_determ s env p := by
  rintro s env p t en q ⟨nf,sim⟩
  obtain ⟨b,h⟩ := evalSemProps.semantics_determ_total s env p
  cases b with
  | Fail => exact (nf h).elim
  | Diverge l =>
    apply evalSemProps.semantics_determ_clock_extra s t env p en q
    refine ⟨nf,?_⟩
    intro k _
    obtain ⟨f,hk⟩ := h.1 k
    obtain ⟨ck,r,hr,ha⟩ := sim k _ _ ⟨hk,by simp⟩
    exact ⟨ck,by rw [hr,hk,(ha _).mpr rfl]⟩
  | Terminate oc io =>
    have ht : semantics_determ t en q (Terminate oc io) := by
      obtain ⟨k,f,r,hk,ho,hi,hn⟩ := h
      obtain ⟨ck,r',hr,ha⟩ := sim k _ _ ⟨hk,hn⟩
      refine ⟨_,_,_,hr,?_,hi,fun e => hn ((ha _).mp e)⟩
      rcases r with _ | (_ | a) <;> rcases r' with _ | (_ | d)
      all_goals first
        | have bad := (ha _).mp rfl; cases bad
        | have bad := (ha _).mpr rfl; cases bad
        | exact ⟨by simp, ho.2⟩
      exact ho
    funext b
    apply propext
    constructor
    · intro hb
      rw [evalSemProps.semantics_determ_deterministic t en q _ _ ⟨hb,ht⟩]
      exact h
    · intro hb
      rw [evalSemProps.semantics_determ_deterministic s env p _ _ ⟨hb,h⟩]
      exact ht

/- HOL4: check_exp_constructors envc (Con NONE [Fun «x» init_body; Fun «x» eval_body]) -/
theorem check_exp_constructors_prelude :
    ∀ envc,
      check_exp_constructors envc (Con none [Fun (mlit "x") init_body, Fun (mlit "x") eval_body]) := by
  intro envc
  simp [check_exp_constructors,init_body,eval_body,eval_fail,do_con_check,EVERY]

/- HOL4: ∃pe.
    (∀c. evaluate_decs ((t:'ffi evalSem$state) with clock := c) env [prelude] =
           (t with <| clock := c;
                      refs := t.refs ++ [Refv (Litv (IntLit 1));
                                         [HOL4 proof text removed]
                                         Refv (Litv (IntLit 0))] |>,
            Rval <| v := nsBind «$eval» (Closure pe «x» eval_body)
                           [HOL4 proof text removed]
                    c := nsEmpty |>)) ∧
    nsLookup pe.v (Short «pending») = SOME (Loc T (LENGTH t.refs)) ∧
    nsLookup pe.v (Short «state») = SOME (Loc T (LENGTH t.refs + 1)) ∧
    nsLookup pe.v (Short «compiler») = SOME (Loc T (LENGTH t.refs + 2)) -/
set_option maxHeartbeats 3000000 in
theorem evaluate_prelude {φ : Type} :
    ∀ (t : state φ) env,
      ∃ pe,
        (∀ c, evaluate_decs ({ t with clock := c }) env [prelude] =
               ({ t with  clock := c,
                          refs := t.refs ++ [Refv (Litv (IntLit 1)),
                                             Refv (Litv (IntLit 0)),
                                             Refv (Litv (IntLit 0))]  },
                Rval { v := nsBind (mlit "$eval") (Closure pe (mlit "x") eval_body)
                               (nsBind (mlit "$init") (Closure pe (mlit "x") init_body) nsEmpty),
                        c := nsEmpty })) ∧
        nsLookup pe.v (Short (mlit "pending")) = some (Loc True (LENGTH t.refs)) ∧
        nsLookup pe.v (Short (mlit "state")) = some (Loc True (LENGTH t.refs + 1)) ∧
        nsLookup pe.v (Short (mlit "compiler")) = some (Loc True (LENGTH t.refs + 2)) := by
  intro t env
  let pe := extend_dec_env
    { v := alist_to_ns [(mlit "compiler",Loc True (LENGTH t.refs + 2)),
        (mlit "state",Loc True (LENGTH t.refs + 1)),(mlit "pending",Loc True (LENGTH t.refs))],
      c := nsEmpty } env
  refine ⟨pe,?_,?_⟩
  · intro c
    have alloc : ∀ (xs : store v) (f : ffi_state φ) x,
        do_app (xs,f) Opref [x] = some ((xs ++ [Refv x],f),Rval (Loc True (LENGTH xs))) :=
      fun _ _ _ => rfl
    have ne : mlit "$eval" ≠ mlit "$init" := by
      intro e
      exact (by decide : HOL.chr 'e' ≠ HOL.chr 'i') (congrArg (fun z => HD (TL (explode z))) e)
    have step : ∀ (u : state φ) e n i,
        evaluate_decs u e [Dlet NoLocs (Pvar n) (App Opref [Lit (IntLit i)])] =
        ({u with refs := u.refs ++ [Refv (Litv (IntLit i))]},
         Rval { v := alist_to_ns [(n,Loc True (LENGTH u.refs))], c := nsEmpty }) := by
      intro u e n i
      rw [evaluate_decs.eq_3, if_pos (by simp [pat_bindings,ALL_DISTINCT,check_exp_constructors,EVERY]),
          evaluate.eq_9]
      rw [show REVERSE [Lit (IntLit i)] = [Lit (IntLit i)] from rfl]
      rw [evaluate.eq_3]
      simp [fix_clock,REVERSE,alloc,evaluate.list_result,pmatch,HD]
    rw [prelude,evaluate_decs.eq_11,evaluate_decs.eq_2,step]
    simp only [fix_clock,ite_self]
    rw [evaluate_decs.eq_2,step]
    simp only [fix_clock,ite_self]
    rw [step]
    simp only [combine_dec_result,fix_clock,ite_self]
    rw [evaluate_decs.eq_3,if_pos (by simp [check_exp_constructors_prelude,
      pat_bindings,pats_bindings,ALL_DISTINCT,ne]),evaluate.eq_6]
    simp only [do_con_check,if_true,REVERSE,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
    rw [evaluate.eq_2,evaluate.eq_8]
    simp only [fix_clock,ite_self]
    rw [evaluate.eq_8]
    simp [HD,REVERSE,build_conv,pmatch,pmatch_list,LENGTH]
    rfl
  · rcases env with ⟨⟨vs,ms⟩,cs⟩
    have cs1 : mlit "compiler" ≠ mlit "state" := by
      intro e
      exact (by decide : HOL.chr 'c' ≠ HOL.chr 's') (congrArg (fun z => HD (explode z)) e)
    have cp : mlit "compiler" ≠ mlit "pending" := by
      intro e
      exact (by decide : HOL.chr 'c' ≠ HOL.chr 'p') (congrArg (fun z => HD (explode z)) e)
    have sp : mlit "state" ≠ mlit "pending" := by
      intro e
      exact (by decide : HOL.chr 's' ≠ HOL.chr 'p') (congrArg (fun z => HD (explode z)) e)
    simp [cs1,cp,sp,pe,extend_dec_env,alist_to_ns,nsAppend,nsLookup,ALOOKUP]

/- HOL4: env.v = nsEmpty ⇒
  env_rel fr pe env
    (extend_dec_env
       [HOL4 proof text removed]
                 [HOL4 proof text removed]
          c := nsEmpty |> env) -/
theorem env_rel_prelude :
    ∀ env fr pe,
      env.v = nsEmpty →
      env_rel fr pe env
        (extend_dec_env
           { v := nsBind (mlit "$eval") (Closure pe (mlit "x") eval_body)
                     (nsBind (mlit "$init") (Closure pe (mlit "x") init_body) nsEmpty),
              c := nsEmpty } env) := by
  intro env fr pe he R E h
  apply h.2.2.2.2.2.2.2
  have ne : mlit "$init" ≠ mlit "$eval" := by
    intro eq
    have h : HOL.chr 'i' = HOL.chr 'e' := congrArg (fun s => HD (TL (explode s))) eq
    exact (by decide : HOL.chr 'i' ≠ HOL.chr 'e') h
  simp only [extend_dec_env,he,(namespaceProps.nsAppend_nsEmpty _).1,
    (namespaceProps.nsAppend_nsEmpty _).2]
  refine ⟨trivial,⟨?_,?_,?_⟩,?_,?_⟩
  · intro i
    obtain ⟨hi,hj⟩ := rename_id_not_prelude i
    simp [namespaceProps.Aux.nsLookup_nsBind_eq,hi,hj,namespaceProps.nsLookup_nsEmpty,OPTREL]
  · intro p
    cases p <;> simp [namespaceProps.Aux.nsLookupMod_nsBind,namespaceProps.Aux.nsLookupMod_nil]
  · intro i x hx
    right
    simp only [namespaceProps.Aux.nsLookup_nsBind_eq,namespaceProps.nsLookup_nsEmpty] at hx
    split at hx
    · exact .inr (.inl (by assumption))
    · split at hx
      · exact .inl (by assumption)
      · contradiction
  · simp [namespaceProps.Aux.nsLookup_nsBind_eq,ne]
  · simp [namespaceProps.Aux.nsLookup_nsBind_eq]

/- HOL4: init_factor_st C (s:'ffi evalSem$state) ∧ s.refs = [] ∧
  nsLookup pe.v (Short «pending») = SOME (Loc T 0) ∧
  nsLookup pe.v (Short «state») = SOME (Loc T 1) ∧
  nsLookup pe.v (Short «compiler») = SOME (Loc T 2) ⇒
  state_rel (s.eval_state ≠ NONE)
    (OPTION_MAP (init_es C) s.eval_state,
     prelude_vals pe [Refv (Litv (IntLit 1)); Refv (Litv (IntLit 0));
                      Refv (Litv (IntLit 0))])
    C FEMPTY pe s
    (s with <| eval_state updated_by OPTION_MAP (init_es C);
               [HOL4 proof text removed]
                        Refv (Litv (IntLit 0))] |>) -/
theorem state_rel_prelude {φ : Type} :
    ∀ C (s : state φ) pe,
      init_factor_st C s ∧ s.refs = [] ∧
      nsLookup pe.v (Short (mlit "pending")) = some (Loc True 0) ∧
      nsLookup pe.v (Short (mlit "state")) = some (Loc True 1) ∧
      nsLookup pe.v (Short (mlit "compiler")) = some (Loc True 2) →
      state_rel (s.eval_state ≠ none)
        (OPTION_MAP (init_es C) s.eval_state,
         prelude_vals pe [Refv (Litv (IntLit 1)), Refv (Litv (IntLit 0)),
                          Refv (Litv (IntLit 0))])
        C FEMPTY pe s
        ({ s with  eval_state := OPTION_MAP (init_es C) s.eval_state,
                   refs := [Refv (Litv (IntLit 1)), Refv (Litv (IntLit 0)),
                            Refv (Litv (IntLit 0))]  }) := by
  rintro C s pe ⟨h,h0,hp,hs,hc⟩
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · simp [refs_rel,h0,FEMPTY,FLOOKUP]
    funext i
    simp [FDOM,count]
  · simp [prelude_ok,prelude_loc,hp,hs,hc,FRANGE,FDOM,FEMPTY,ALL_DISTINCT]
  · unfold init_factor_st at h
    cases he : s.eval_state with
    | none => simp [he]
    | some es =>
      rw [he] at h
      cases es <;> try contradiction
      simp [eval_rel,init_es,OPTION_MAP,h,prelude_loc,hp,hs,hc,EL,HD,TL]

/- HOL4: init_factor_st C (s:'ffi evalSem$state) ∧ env.v = nsEmpty ∧ s.refs = [] ∧
  ¬semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
  semantics_determ (s with eval_state updated_by OPTION_MAP (init_es C))
    env (compile_decs prog) outcome -/
theorem compile_semantics {φ : Type} :
    ∀ C (s : state φ) env prog outcome,
      init_factor_st C s ∧ env.v = nsEmpty ∧ s.refs = [] ∧
      ¬semantics_determ s env prog Fail ∧
      semantics_determ s env prog outcome →
      semantics_determ ({ s with eval_state := OPTION_MAP (init_es C) s.eval_state })
        env (compile_decs prog) outcome := by
  rintro C s env prog outcome ⟨hi,he,hr,nf,ho⟩
  let t := { s with eval_state := OPTION_MAP (init_es C) s.eval_state }
  obtain ⟨pe,hp,h1,h2,h3⟩ := evaluate_prelude t env
  change t.refs = [] at hr
  rw [hr] at h1 h2 h3 hp
  have rel := state_rel_prelude C s pe ⟨hi,hr,h1,h2,h3⟩
  have same : semantics_determ t env (compile_decs prog) = semantics_determ s env prog := by
    apply semantics_determ_clock_extra_rel
    refine ⟨nf,?_⟩
    rintro k f r ⟨ev,ok⟩
    unfold evaluate_prog_with_clock at ev ⊢
    cases hs : evaluate_decs {s with clock := k} env prog with
    | mk s1 z =>
      rw [hs] at ev
      cases ev
      obtain ⟨ck,fr,t1,r1,ht,_,st,res⟩ := (compile_evaluate _).2.2 _ _ _ _ _ ⟨hs,ok⟩
        _ _ _ _ _ _ ⟨state_rel_clock _ _ _ _ _ _ _ k rel,env_rel_prelude env _ pe he⟩
      refine ⟨ck,?_⟩
      rw [compile_decs,evalSemProps.evaluate_decs_cons,hr,hp]
      dsimp only [List.nil_append]
      dsimp only at ht
      rw [show List.map compile_dec prog = MAP compile_dec prog from rfl, ht, st.2.1]
      refine ⟨_,rfl,?_⟩
      intro a
      rcases r with _ | (_ | b) <;> rcases r1 with _ | (_ | d) <;>
        simp [res_rel,combine_dec_result] at res ⊢
      rw [res]
  exact same.symm ▸ ho

end source_eval_initProof
