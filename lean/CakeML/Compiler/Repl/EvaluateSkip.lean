import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.EvaluateSkipDefs
import CakeML.Compiler.Repl.EvaluateSkipBase
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.Pure.Mlstring
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace evaluate_skip
set_option autoImplicit false
open HOL
open ast (Eval Opapp Pany Pcon arith dec exp lop op pat prim_type shape_assert test)
open evaluate (evaluate evaluate_decs evaluate_match list_result)
open ffi (ffi_state)
open ml_translator (no_closures)
open mlstring (mlstring)
open semanticPrimitives (Boolv Closure Conv Env Litv Loc Match Match_type_error Rabort Recclosure Rerr Val Vectorv abort bool_type_num can_pmatch_all check_exp_constructors check_shape check_shapes check_type cmp_result declare_env dest_Litv dest_thunk dest_thunk_ret do_app do_arith do_compare do_compare_list do_con_check do_eq do_eq_list do_log do_opapp do_test eq_result error_result exp_or_val extend_dec_env index_witness_length list_to_v list_type_num match_result one_con_check open_dec_env pmatch pmatch_list result sem_env source_eval_state stamp state store_assign store_lookup store_v unsafe_index_bound update_thunk v v_to_char_list v_to_list vs_to_string)
open sum (SUM_REL)

/- HOL4: xs ≠ [] ⇔ ∃y ys. xs = y::ys -/
theorem NOT_NIL_CONS {α : Type} [Nonempty α] (xs : List α) : (¬xs = []) = ∃ y ys, xs = y :: ys := by
  replayed

/- HOL4: ref_rel P v w ∧ (∀v w. P v w ⇒ Q v w) ⇒ ref_rel Q v w -/
theorem ref_rel_mono {α β : Type} [Nonempty α] [Nonempty β] (P : α → β → Prop) (v : store_v α) (w : store_v β) (Q : α → β → Prop) :
    (ref_rel P v w ∧ ∀ (v : α) (w : β), P v w → Q v w) → ref_rel Q v w := by
  replayed

/- HOL4: (∀x. P x x) ⇒ ref_rel P x x -/
theorem ref_rel_refl {α : Type} [Nonempty α] (P : α → α → Prop) (x : store_v α) :
    (∀ (x : α), P x x) → ref_rel P x x := by
  replayed

/- HOL4: res_rel R Q (Rerr (Rabort x)) r ⇔ r = Rerr (Rabort x) -/
theorem res_rel_abort {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (R : α → β → Prop) (Q : γ → δ → Prop) (x : abort) (r : result β δ) :
    res_rel R Q (Rerr (Rabort x)) r = (r = Rerr (Rabort x)) := by
  replayed

/- HOL4: ∀ft fe x y. stamp_rel ft fe x y ⇒ ∀ft1 fe1. ft ⊑ ft1 ∧ fe ⊑ fe1 ⇒ stamp_rel ft1 fe1 x y -/
theorem stamp_rel_update (ft : fmap Nat Nat) (fe : fmap Nat Nat) (x : stamp) (y : stamp) :
    stamp_rel ft fe x y → ∀ (ft1 fe1 : fmap Nat Nat), SUBMAP ft ft1 ∧ SUBMAP fe fe1 → stamp_rel ft1 fe1 x y := by
  replayed

/- HOL4: ctor_rel ft fe envc1 envc2 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ⇒ ctor_rel ft1 fe1 envc1 envc2 -/
theorem ctor_rel_update (ft : fmap Nat Nat) (fe : fmap Nat Nat) (envc1 : «namespace».namespace mlstring mlstring (Nat × stamp)) (envc2 : «namespace».namespace mlstring mlstring (Nat × stamp)) (ft1 : fmap Nat Nat) (fe1 : fmap Nat Nat) :
    ctor_rel ft fe envc1 envc2 ∧ SUBMAP ft ft1 ∧ SUBMAP fe fe1 → ctor_rel ft1 fe1 envc1 envc2 := by
  replayed

/- HOL4: ∀fr ft fe env1 env2.
    env_rel fr ft fe env1 env2 ⇒ ∀fr1 ft1 fe1. fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ⇒ env_rel fr1 ft1 fe1 env1 env2 -/
theorem env_rel_update (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env1 : sem_env v) (env2 : sem_env v) :
    env_rel fr ft fe env1 env2 →
      ∀ (fr1 ft1 fe1 : fmap Nat Nat), SUBMAP fr fr1 ∧ SUBMAP ft ft1 ∧ SUBMAP fe fe1 → env_rel fr1 ft1 fe1 env1 env2 := by
  replayed

/- HOL4: ∀fr ft fe v w. v_rel fr ft fe v w ⇒ ∀fr1 ft1 fe1. fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ⇒ v_rel fr1 ft1 fe1 v w -/
theorem v_rel_update (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (v : semanticPrimitives.v) (w : semanticPrimitives.v) :
    v_rel fr ft fe v w →
      ∀ (fr1 ft1 fe1 : fmap Nat Nat), SUBMAP fr fr1 ∧ SUBMAP ft ft1 ∧ SUBMAP fe fe1 → v_rel fr1 ft1 fe1 v w := by
  replayed

/- HOL4: ctor_rel ft fe x1.c x2.c ∧ ctor_rel ft fe y1.c y2.c ⇒ ctor_rel ft fe (nsAppend x1.c y1.c) (nsAppend x2.c y2.c) -/
theorem ctor_rel_nsAppend {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (ft : fmap Nat Nat) (fe : fmap Nat Nat) (x1 : sem_env α) (x2 : sem_env β) (y1 : sem_env γ) (y2 : sem_env δ) :
    ctor_rel ft fe (sem_env.c x1) (sem_env.c x2) ∧ ctor_rel ft fe (sem_env.c y1) (sem_env.c y2) →
      ctor_rel ft fe («namespace».nsAppend (sem_env.c x1) (sem_env.c y1))
        («namespace».nsAppend (sem_env.c x2) (sem_env.c y2)) := by
  replayed

/- HOL4: env_rel fr ft fe env1 env2 ∧ env_rel fr ft fe env1' env2' ⇒ env_rel fr ft fe (env1' +++ env1) (env2' +++ env2) -/
theorem env_rel_extend_dec_env (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env1 : sem_env v) (env2 : sem_env v) (env1' : sem_env v) (env2' : sem_env v) :
    env_rel fr ft fe env1 env2 ∧ env_rel fr ft fe env1' env2' →
      env_rel fr ft fe (extend_dec_env env1' env1) (extend_dec_env env2' env2) := by
  replayed

/- HOL4: ∀m. ∃y. ∀x. x ∈ FRANGE m ⇒ x < y -/
theorem fmap_greatest {α : Type} [Nonempty α] (m : fmap α Nat) : ∃ y, ∀ (x : Nat), IN x (FRANGE m) → x < y := by
  replayed

/- HOL4: (∀envC s p v ws res.
     pmatch envC s p v ws = res ⇒
     ∀envC' s' v' ws' res' ns ms.
       ctor_rel ft fe envC envC' ∧ v_rel fr ft fe v v' ∧ INJ (FAPPLY ft) (FDOM ft) ns ∧ INJ (FAPPLY fe) (FDOM fe) ms ∧
       LIST_REL (λ(n,v) (m,w). n = m ∧ v_rel fr ft fe v w) ws ws' ∧ pmatch envC' s' p v' ws' = res' ∧
       (∀n. if n < LENGTH s then ∃m. FLOOKUP fr n = SOME m ∧ m < LENGTH s' ∧ ref_rel (v_rel fr ft fe) s❲n❳ s'❲m❳
            else FLOOKUP fr n = NONE) ⇒
       match_res_rel (λenv env'. LIST_REL (λ(n,v) (m,w). n = m ∧ v_rel fr ft fe v w) env env') res res') ∧
  ∀envC s ps vs ws res.
    pmatch_list envC s ps vs ws = res ⇒
    ∀envC' s' vs' ws' res' ns ms.
      INJ (FAPPLY ft) (FDOM ft) ns ∧ INJ (FAPPLY fe) (FDOM fe) ms ∧ ctor_rel ft fe envC envC' ∧
      LIST_REL (v_rel fr ft fe) vs vs' ∧ LIST_REL (λ(n,v) (m,w). n = m ∧ v_rel fr ft fe v w) ws ws' ∧
      pmatch_list envC' s' ps vs' ws' = res' ∧
      (∀n. if n < LENGTH s then ∃m. FLOOKUP fr n = SOME m ∧ m < LENGTH s' ∧ ref_rel (v_rel fr ft fe) s❲n❳ s'❲m❳
           else FLOOKUP fr n = NONE) ⇒
      match_res_rel (λenv env'. LIST_REL (λ(n,v) (m,w). n = m ∧ v_rel fr ft fe v w) env env') res res' -/
theorem pmatch_update (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) :
    (∀ (envC : «namespace».namespace mlstring mlstring (Nat × stamp)) (s : List (store_v v)) (p : pat) (v : v)
        (ws : List (mlstring × semanticPrimitives.v)) (res : match_result (List (mlstring × semanticPrimitives.v))),
        pmatch envC s p v ws = res →
          ∀ (envC' : «namespace».namespace mlstring mlstring (Nat × stamp)) (s' : List (store_v semanticPrimitives.v))
            (v' : semanticPrimitives.v) (ws' : List (mlstring × semanticPrimitives.v))
            (res' : match_result (List (mlstring × semanticPrimitives.v))) (ns ms : Nat → Prop),
            (ctor_rel ft fe envC envC' ∧
                v_rel fr ft fe v v' ∧
                  INJ (FAPPLY ft) (FDOM ft) ns ∧
                    INJ (FAPPLY fe) (FDOM fe) ms ∧
                      LIST_REL (fun (n, v) => fun (m, w) => n = m ∧ v_rel fr ft fe v w) ws ws' ∧
                        pmatch envC' s' p v' ws' = res' ∧
                          ∀ (n : Nat),
                            if n < LENGTH s then
                              ∃ m, FLOOKUP fr n = some m ∧ m < LENGTH s' ∧ ref_rel (v_rel fr ft fe) (EL n s) (EL m s')
                            else FLOOKUP fr n = none) →
              match_res_rel (fun env env' => LIST_REL (fun (n, v) => fun (m, w) => n = m ∧ v_rel fr ft fe v w) env env')
                res res') ∧
      ∀ (envC : «namespace».namespace mlstring mlstring (Nat × stamp)) (s : List (store_v v)) (ps : List pat)
        (vs : List v) (ws : List (mlstring × v)) (res : match_result (List (mlstring × v))),
        pmatch_list envC s ps vs ws = res →
          ∀ (envC' : «namespace».namespace mlstring mlstring (Nat × stamp)) (s' : List (store_v v)) (vs' : List v)
            (ws' : List (mlstring × v)) (res' : match_result (List (mlstring × v))) (ns ms : Nat → Prop),
            (INJ (FAPPLY ft) (FDOM ft) ns ∧
                INJ (FAPPLY fe) (FDOM fe) ms ∧
                  ctor_rel ft fe envC envC' ∧
                    LIST_REL (v_rel fr ft fe) vs vs' ∧
                      LIST_REL (fun (n, v) => fun (m, w) => n = m ∧ v_rel fr ft fe v w) ws ws' ∧
                        pmatch_list envC' s' ps vs' ws' = res' ∧
                          ∀ (n : Nat),
                            if n < LENGTH s then
                              ∃ m, FLOOKUP fr n = some m ∧ m < LENGTH s' ∧ ref_rel (v_rel fr ft fe) (EL n s) (EL m s')
                            else FLOOKUP fr n = none) →
              match_res_rel (fun env env' => LIST_REL (fun (n, v) => fun (m, w) => n = m ∧ v_rel fr ft fe v w) env env')
                res res' := by
  replayed_by_kernel

/- HOL4: nsAll2 (λid. R) env env1 ⇒ OPTREL (nsAll2 (λid. R)) (nsOpen path env) (nsOpen path env1) -/
theorem nsAll2_const_nsOpen {δ γ β α : Type} [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (R : γ → δ → Prop) (env : «namespace».namespace α β γ) (env1 : «namespace».namespace α β δ) (path : List α) :
    «namespace».nsAll2 (fun id => R) env env1 →
      OPTREL («namespace».nsAll2 fun id => R) («namespace».nsOpen path env) («namespace».nsOpen path env1) := by
  replayed

/- HOL4: (∀v0 v1 v2 res s1 l fr ft fe t env1.
     evaluate v0 v1 v2 = (s1,res) ∧ state_rel l fr ft fe v0 t ∧ env_rel fr ft fe v1 env1 ⇒
     ∃fr1 ft1 fe1 t1 res1.
       fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ∧ state_rel l fr1 ft1 fe1 s1 t1 ∧ evaluate t env1 v2 = (t1,res1) ∧
       res_rel (LIST_REL (v_rel fr1 ft1 fe1)) (v_rel fr1 ft1 fe1) res res1) ∧
  (∀v0 v1 v2 v3 v4 res s1 l fr ft fe t env1 w errw.
     evaluate_match v0 v1 v2 v3 v4 = (s1,res) ∧ state_rel l fr ft fe v0 t ∧ env_rel fr ft fe v1 env1 ∧
     v_rel fr ft fe v2 w ∧ v_rel fr ft fe v4 errw ⇒
     ∃fr1 ft1 fe1 t1 res1.
       fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ∧ state_rel l fr1 ft1 fe1 s1 t1 ∧ evaluate_match t env1 w v3 errw = (t1,res1) ∧
       res_rel (LIST_REL (v_rel fr1 ft1 fe1)) (v_rel fr1 ft1 fe1) res res1) ∧
  ∀v0 v1 v2 res s1 l fr ft fe t env1.
    evaluate_decs v0 v1 v2 = (s1,res) ∧ state_rel l fr ft fe v0 t ∧ env_rel fr ft fe v1 env1 ⇒
    ∃fr1 ft1 fe1 t1 res1.
      fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ∧ state_rel l fr1 ft1 fe1 s1 t1 ∧ evaluate_decs t env1 v2 = (t1,res1) ∧
      res_rel (λenv' env1'. env_rel fr1 ft1 fe1 env' env1') (v_rel fr1 ft1 fe1) res res1 -/
theorem evaluate_update {ffi : Type} [Nonempty ffi] :
    (∀ (v0 : state ffi) (v1 : sem_env v) (v2 : List exp) (res : result (List v) v) (s1 : state ffi) (l : Nat)
        (fr ft fe : fmap Nat Nat) (t : state ffi) (env1 : sem_env v),
        evaluate v0 v1 v2 = (s1, res) ∧ state_rel l fr ft fe v0 t ∧ env_rel fr ft fe v1 env1 →
          ∃ fr1 ft1 fe1 t1 res1,
            SUBMAP fr fr1 ∧
              SUBMAP ft ft1 ∧
                SUBMAP fe fe1 ∧
                  state_rel l fr1 ft1 fe1 s1 t1 ∧
                    evaluate t env1 v2 = (t1, res1) ∧
                      res_rel (LIST_REL (v_rel fr1 ft1 fe1)) (v_rel fr1 ft1 fe1) res res1) ∧
      (∀ (v0 : state ffi) (v1 : sem_env v) (v2 : v) (v3 : List (pat × exp)) (v4 : v) (res : result (List v) v)
          (s1 : state ffi) (l : Nat) (fr ft fe : fmap Nat Nat) (t : state ffi) (env1 : sem_env v) (w errw : v),
          evaluate_match v0 v1 v2 v3 v4 = (s1, res) ∧
              state_rel l fr ft fe v0 t ∧ env_rel fr ft fe v1 env1 ∧ v_rel fr ft fe v2 w ∧ v_rel fr ft fe v4 errw →
            ∃ fr1 ft1 fe1 t1 res1,
              SUBMAP fr fr1 ∧
                SUBMAP ft ft1 ∧
                  SUBMAP fe fe1 ∧
                    state_rel l fr1 ft1 fe1 s1 t1 ∧
                      evaluate_match t env1 w v3 errw = (t1, res1) ∧
                        res_rel (LIST_REL (v_rel fr1 ft1 fe1)) (v_rel fr1 ft1 fe1) res res1) ∧
        ∀ (v0 : state ffi) (v1 : sem_env v) (v2 : List dec) (res : result (sem_env v) v) (s1 : state ffi) (l : Nat)
          (fr ft fe : fmap Nat Nat) (t : state ffi) (env1 : sem_env v),
          evaluate_decs v0 v1 v2 = (s1, res) ∧ state_rel l fr ft fe v0 t ∧ env_rel fr ft fe v1 env1 →
            ∃ fr1 ft1 fe1 t1 res1,
              SUBMAP fr fr1 ∧
                SUBMAP ft ft1 ∧
                  SUBMAP fe fe1 ∧
                    state_rel l fr1 ft1 fe1 s1 t1 ∧
                      evaluate_decs t env1 v2 = (t1, res1) ∧
                        res_rel (fun env' env1' => env_rel fr1 ft1 fe1 env' env1') (v_rel fr1 ft1 fe1) res res1 := by
  replayed

/- HOL4: ∀ps envc1 s v envc2 t w ms ns.
    ctor_rel ft fe envc1 envc2 ∧ INJ (FAPPLY ft) (FDOM ft) ns ∧ INJ (FAPPLY fe) (FDOM fe) ms ∧
    (∀n. if n < LENGTH s then ∃m. FLOOKUP fr n = SOME m ∧ m < LENGTH t ∧ ref_rel (v_rel fr ft fe) s❲n❳ t❲m❳
         else FLOOKUP fr n = NONE) ∧ v_rel fr ft fe v w ⇒
    (can_pmatch_all envc1 s ps v ⇔ can_pmatch_all envc2 t ps w) -/
theorem can_pmatch_all_thm (ft : fmap Nat Nat) (fe : fmap Nat Nat) (fr : fmap Nat Nat) (ps : List pat) (envc1 : «namespace».namespace mlstring mlstring (Nat × stamp)) (s : List (store_v v)) (v : semanticPrimitives.v) (envc2 : «namespace».namespace mlstring mlstring (Nat × stamp)) (t : List (store_v semanticPrimitives.v)) (w : semanticPrimitives.v) (ms : Nat → Prop) (ns : Nat → Prop) :
    ctor_rel ft fe envc1 envc2 ∧
        INJ (FAPPLY ft) (FDOM ft) ns ∧
          INJ (FAPPLY fe) (FDOM fe) ms ∧
            (∀ (n : Nat),
                if n < LENGTH s then
                  ∃ m, FLOOKUP fr n = some m ∧ m < LENGTH t ∧ ref_rel (v_rel fr ft fe) (EL n s) (EL m t)
                else FLOOKUP fr n = none) ∧
              v_rel fr ft fe v w →
      can_pmatch_all envc1 s ps v = can_pmatch_all envc2 t ps w := by
  replayed

/- HOL4: state_rel l fr ft fe s t ∧ FLOOKUP fr n = SOME m ⇒
  OPTREL (ref_rel (v_rel fr ft fe)) (store_lookup n s.refs) (store_lookup m t.refs) -/
theorem state_rel_store_lookup {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (n : Nat) (m : Nat) :
    state_rel l fr ft fe s t ∧ FLOOKUP fr n = some m →
      OPTREL (ref_rel (v_rel fr ft fe)) (store_lookup n (state.refs s)) (store_lookup m (state.refs t)) := by
  replayed

/- HOL4: state_rel l fr ft fe s t ∧ FLOOKUP fr n = SOME m ∧ ref_rel (v_rel fr ft fe) v w ⇒
  OPTREL (λr1 r2. state_rel l fr ft fe (s with refs := r1) (t with refs := r2)) (store_assign n v s.refs)
    (store_assign m w t.refs) -/
theorem state_rel_store_assign {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (n : Nat) (m : Nat) (v : store_v semanticPrimitives.v) (w : store_v semanticPrimitives.v) :
    state_rel l fr ft fe s t ∧ FLOOKUP fr n = some m ∧ ref_rel (v_rel fr ft fe) v w →
      OPTREL (fun r1 r2 => state_rel l fr ft fe { s with refs := r1 } { t with refs := r2 })
        (store_assign n v (state.refs s)) (store_assign m w (state.refs t)) := by
  replayed

/- HOL4: ∀x1 res1 x2 res2.
    v_rel fr ft fe x1 x2 ∧ v_to_list x1 = res1 ∧ v_to_list x2 = res2 ∧ INJ (FAPPLY ft) (FDOM ft) (count ns) ∧
    FLOOKUP ft list_type_num = SOME list_type_num ∧ list_type_num < ns ⇒
    OPTREL (LIST_REL (v_rel fr ft fe)) res1 res2 -/
theorem v_rel_v_to_list (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (ns : Nat) (x1 : v) (res1 : Option (List v)) (x2 : v) (res2 : Option (List v)) :
    v_rel fr ft fe x1 x2 ∧
        v_to_list x1 = res1 ∧
          v_to_list x2 = res2 ∧
            INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ FLOOKUP ft list_type_num = some list_type_num ∧ list_type_num < ns →
      OPTREL (LIST_REL (v_rel fr ft fe)) res1 res2 := by
  replayed

/- HOL4: ∀n vs env. pmatch_list envC st (REPLICATE n Pany) vs env = if LENGTH vs = n then Match env else Match_type_error -/
theorem pmatch_list_REPLICATE_Pany (envC : «namespace».namespace mlstring mlstring (Nat × stamp)) (st : List (store_v v)) (n : Nat) (vs : List v) (env : List (mlstring × v)) :
    pmatch_list envC st (REPLICATE n Pany) vs env = if LENGTH vs = n then Match env else Match_type_error := by
  replayed

/- HOL4: pmatch envC st (Pcon (SOME cn) (REPLICATE n Pany)) v [] = pmatch envC [] (Pcon (SOME cn) (REPLICATE n Pany)) v [] -/
theorem pmatch_ConsA_store (envC : «namespace».namespace mlstring mlstring (Nat × stamp)) (st : List (store_v v)) (cn : «namespace».id mlstring mlstring) (n : Nat) (v : semanticPrimitives.v) :
    pmatch envC st (Pcon (some cn) (REPLICATE n Pany)) v [] = pmatch envC [] (Pcon (some cn) (REPLICATE n Pany)) v [] := by
  replayed

/- HOL4: state_rel l fr ft fe s t ⇒
  (∀c sa x c' y. ctor_rel ft fe c c' ∧ v_rel fr ft fe x y ⇒ (check_shape c sa x ⇔ check_shape c' sa y)) ∧
  ∀c sas xs c' ys. ctor_rel ft fe c c' ∧ LIST_REL (v_rel fr ft fe) xs ys ⇒ (check_shapes c sas xs ⇔ check_shapes c' sas ys) -/
theorem check_shape_update {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) :
    state_rel l fr ft fe s t →
      (∀ (c : «namespace».namespace mlstring mlstring (Nat × stamp)) (sa : shape_assert) (x : v)
          (c' : «namespace».namespace mlstring mlstring (Nat × stamp)) (y : v),
          ctor_rel ft fe c c' ∧ v_rel fr ft fe x y → check_shape c sa x = check_shape c' sa y) ∧
        ∀ (c : «namespace».namespace mlstring mlstring (Nat × stamp)) (sas : List shape_assert) (xs : List v)
          (c' : «namespace».namespace mlstring mlstring (Nat × stamp)) (ys : List v),
          ctor_rel ft fe c c' ∧ LIST_REL (v_rel fr ft fe) xs ys → check_shapes c sas xs = check_shapes c' sas ys := by
  replayed

/- HOL4: ∀x1 res1 x2 res2.
    LIST_REL (v_rel fr ft fe) x1 x2 ∧ vs_to_string x1 = res1 ∧ vs_to_string x2 = res2 ∧
    INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ FLOOKUP ft list_type_num = SOME list_type_num ∧ list_type_num < ns ⇒
    res1 = res2 -/
theorem v_rel_vs_to_string (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (ns : Nat) (x1 : List v) (res1 : Option mlstring) (x2 : List v) (res2 : Option mlstring) :
    LIST_REL (v_rel fr ft fe) x1 x2 ∧
        vs_to_string x1 = res1 ∧
          vs_to_string x2 = res2 ∧
            INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ FLOOKUP ft list_type_num = some list_type_num ∧ list_type_num < ns →
      res1 = res2 := by
  replayed

/- HOL4: ∀x1 xs1 x2 xs2.
    v_to_list x1 = SOME xs1 ∧ v_to_list x2 = SOME xs2 ∧ LIST_REL (v_rel fr ft fe) xs1 xs2 ∧
    FLOOKUP ft list_type_num = SOME list_type_num ⇒
    v_rel fr ft fe (list_to_v xs1) (list_to_v xs2) -/
theorem v_rel_list_to_v (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (x1 : v) (xs1 : List v) (x2 : v) (xs2 : List v) :
    v_to_list x1 = some xs1 ∧
        v_to_list x2 = some xs2 ∧ LIST_REL (v_rel fr ft fe) xs1 xs2 ∧ FLOOKUP ft list_type_num = some list_type_num →
      v_rel fr ft fe (list_to_v xs1) (list_to_v xs2) := by
  replayed

/- HOL4: ∀x1 res1 x2 res2.
    v_rel fr ft fe x1 x2 ∧ v_to_char_list x1 = res1 ∧ v_to_char_list x2 = res2 ∧ INJ (FAPPLY ft) (FDOM ft) (count ns) ∧
    FLOOKUP ft list_type_num = SOME list_type_num ∧ list_type_num < ns ⇒
    res1 = res2 -/
theorem v_rel_v_to_char_list (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (ns : Nat) (x1 : v) (res1 : Option (List char)) (x2 : v) (res2 : Option (List char)) :
    v_rel fr ft fe x1 x2 ∧
        v_to_char_list x1 = res1 ∧
          v_to_char_list x2 = res2 ∧
            INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ FLOOKUP ft list_type_num = some list_type_num ∧ list_type_num < ns →
      res1 = res2 := by
  replayed

/- HOL4: ∀xs. v_to_list (list_to_v xs) = SOME xs -/
theorem v_to_list_list_to_v (xs : List v) : v_to_list (list_to_v xs) = some xs := by
  replayed

/- HOL4: ∀f s x y. INJ f s t ∧ x ∈ s ∧ y ∈ s ⇒ (f x = f y ⇔ x = y) -/
theorem INJ_EQ_11_alt {α β : Type} [Nonempty α] [Nonempty β] (t : β → Prop) (f : α → β) (s : α → Prop) (x : α) (y : α) :
    INJ f s t ∧ IN x s ∧ IN y s → (f x = f y) = (x = y) := by
  replayed

/- HOL4: (∀x1 y1 x2 y2.
     v_rel fr ft fe x1 x2 ∧ v_rel fr ft fe y1 y2 ∧ FLOOKUP ft bool_type_num = SOME bool_type_num ∧
     INJ (FAPPLY fr) (FDOM fr) (count rs) ∧ INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ INJ (FAPPLY fe) (FDOM fe) (count ms) ⇒
     do_eq x1 y1 = do_eq x2 y2) ∧
  ∀x1 y1 x2 y2.
    LIST_REL (v_rel fr ft fe) x1 x2 ∧ LIST_REL (v_rel fr ft fe) y1 y2 ∧ FLOOKUP ft bool_type_num = SOME bool_type_num ∧
    INJ (FAPPLY fr) (FDOM fr) (count rs) ∧ INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ INJ (FAPPLY fe) (FDOM fe) (count ms) ⇒
    do_eq_list x1 y1 = do_eq_list x2 y2 -/
theorem v_rel_do_eq (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (rs : Nat) (ns : Nat) (ms : Nat) :
    (∀ (x1 y1 x2 y2 : v),
        v_rel fr ft fe x1 x2 ∧
            v_rel fr ft fe y1 y2 ∧
              FLOOKUP ft bool_type_num = some bool_type_num ∧
                INJ (FAPPLY fr) (FDOM fr) (count rs) ∧
                  INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ INJ (FAPPLY fe) (FDOM fe) (count ms) →
          do_eq x1 y1 = do_eq x2 y2) ∧
      ∀ (x1 y1 x2 y2 : List v),
        LIST_REL (v_rel fr ft fe) x1 x2 ∧
            LIST_REL (v_rel fr ft fe) y1 y2 ∧
              FLOOKUP ft bool_type_num = some bool_type_num ∧
                INJ (FAPPLY fr) (FDOM fr) (count rs) ∧
                  INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ INJ (FAPPLY fe) (FDOM fe) (count ms) →
          do_eq_list x1 y1 = do_eq_list x2 y2 := by
  replayed

/- HOL4: (∀x1 y1 x2 y2.
     v_rel fr ft fe x1 x2 ∧ v_rel fr ft fe y1 y2 ∧ FLOOKUP ft bool_type_num = SOME bool_type_num ∧
     INJ (FAPPLY fr) (FDOM fr) (count rs) ∧ INJ (FAPPLY ft) (FDOM ft) (count ns) ∧
     INJ (FAPPLY fe) (FDOM fe) (count ms) ∧ (∀n1 n2. n1 ∈ FDOM fe ∧ n2 ∈ FDOM fe ⇒ (fe⟨n1⟩ < fe⟨n2⟩ ⇔ n1 < n2)) ⇒
     do_compare x1 y1 = do_compare x2 y2) ∧
  ∀x1 y1 x2 y2.
    LIST_REL (v_rel fr ft fe) x1 x2 ∧ LIST_REL (v_rel fr ft fe) y1 y2 ∧ FLOOKUP ft bool_type_num = SOME bool_type_num ∧
    INJ (FAPPLY fr) (FDOM fr) (count rs) ∧ INJ (FAPPLY ft) (FDOM ft) (count ns) ∧ INJ (FAPPLY fe) (FDOM fe) (count ms) ∧
    (∀n1 n2. n1 ∈ FDOM fe ∧ n2 ∈ FDOM fe ⇒ (fe⟨n1⟩ < fe⟨n2⟩ ⇔ n1 < n2)) ⇒
    do_compare_list x1 y1 = do_compare_list x2 y2 -/
theorem v_rel_do_compare (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (rs : Nat) (ns : Nat) (ms : Nat) :
    (∀ (x1 y1 x2 y2 : v),
        (v_rel fr ft fe x1 x2 ∧
            v_rel fr ft fe y1 y2 ∧
              FLOOKUP ft bool_type_num = some bool_type_num ∧
                INJ (FAPPLY fr) (FDOM fr) (count rs) ∧
                  INJ (FAPPLY ft) (FDOM ft) (count ns) ∧
                    INJ (FAPPLY fe) (FDOM fe) (count ms) ∧
                      ∀ (n1 n2 : Nat), IN n1 (FDOM fe) ∧ IN n2 (FDOM fe) → (FAPPLY fe n1 < FAPPLY fe n2) = (n1 < n2)) →
          do_compare x1 y1 = do_compare x2 y2) ∧
      ∀ (x1 y1 x2 y2 : List v),
        (LIST_REL (v_rel fr ft fe) x1 x2 ∧
            LIST_REL (v_rel fr ft fe) y1 y2 ∧
              FLOOKUP ft bool_type_num = some bool_type_num ∧
                INJ (FAPPLY fr) (FDOM fr) (count rs) ∧
                  INJ (FAPPLY ft) (FDOM ft) (count ns) ∧
                    INJ (FAPPLY fe) (FDOM fe) (count ms) ∧
                      ∀ (n1 n2 : Nat), IN n1 (FDOM fe) ∧ IN n2 (FDOM fe) → (FAPPLY fe n1 < FAPPLY fe n2) = (n1 < n2)) →
          do_compare_list x1 y1 = do_compare_list x2 y2 := by
  replayed

/- HOL4: state_rel l fr ft fe s t ⇒ v_rel fr ft fe v1 w1 ⇒ (check_type ty v1 ⇔ check_type ty w1) -/
theorem v_rel_IMP_check_type_eq {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (v1 : v) (w1 : v) (ty : prim_type) :
    state_rel l fr ft fe s t → v_rel fr ft fe v1 w1 → check_type ty v1 = check_type ty w1 := by
  replayed

/- HOL4: v_rel fr ft fe v1 w1 ⇒ dest_Litv v1 = dest_Litv w1 -/
theorem v_rel_IMP_dest_Litv_eq (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (v1 : v) (w1 : v) :
    v_rel fr ft fe v1 w1 → dest_Litv v1 = dest_Litv w1 := by
  replayed

/- HOL4: do_test test ty v1 v2 = res ∧ v_rel fr ft fe v1 w1 ∧ v_rel fr ft fe v2 w2 ∧ state_rel l fr ft fe s t ⇒ do_test test ty w1 w2 = res -/
theorem do_test_thm {α : Type} [Nonempty α] (test : ast.test) (ty : prim_type) (v1 : v) (v2 : v) (res : eq_result) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (w1 : v) (w2 : v) (l : Nat) (s : state α) (t : state α) :
    do_test test ty v1 v2 = res ∧ v_rel fr ft fe v1 w1 ∧ v_rel fr ft fe v2 w2 ∧ state_rel l fr ft fe s t →
      do_test test ty w1 w2 = res := by
  replayed

/- HOL4: state_rel l fr ft fe s t ∧ LIST_REL (v_rel fr ft fe) vs ws ∧ EVERY (check_type ty) vs ⇒
  OPTREL (v_rel fr ft fe +++ v_rel fr ft fe) (do_arith a ty vs) (do_arith a ty ws) -/
theorem do_arith_update {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (vs : List v) (ws : List v) (ty : prim_type) (a : arith) :
    state_rel l fr ft fe s t ∧ LIST_REL (v_rel fr ft fe) vs ws ∧ EVERY (check_type ty) vs →
      OPTREL (SUM_REL (v_rel fr ft fe) (v_rel fr ft fe)) (do_arith a ty vs) (do_arith a ty ws) := by
  replayed

/- HOL4: state_rel l fr ft fe s t ∧ v_rel fr ft fe v1 v2 ⇒ ∀b. v1 = Boolv b ⇔ v2 = Boolv b -/
theorem v_rel_Boolv {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (v1 : v) (v2 : v) :
    state_rel l fr ft fe s t ∧ v_rel fr ft fe v1 v2 → ∀ (b : Prop), (v1 = Boolv b) = (v2 = Boolv b) := by
  replayed

/- HOL4: state_rel l fr ft fe s t ∧ v_rel fr ft fe v w ⇒ index_witness_length s.refs v = index_witness_length t.refs w -/
theorem state_rel_index_witness_length {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (v : semanticPrimitives.v) (w : semanticPrimitives.v) :
    state_rel l fr ft fe s t ∧ v_rel fr ft fe v w →
      index_witness_length (state.refs s) v = index_witness_length (state.refs t) w := by
  replayed

/- HOL4: state_rel l fr ft fe s t ∧ LIST_REL (v_rel fr ft fe) vs ws ⇒
  unsafe_index_bound s.refs vs = unsafe_index_bound t.refs ws -/
theorem state_rel_unsafe_index_bound {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (vs : List v) (ws : List v) :
    state_rel l fr ft fe s t ∧ LIST_REL (v_rel fr ft fe) vs ws →
      unsafe_index_bound (state.refs s) vs = unsafe_index_bound (state.refs t) ws := by
  replayed

/- HOL4: ∃fr1 ft1 fe1. fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 -/
theorem exists_SUBMAP {φ ε δ γ β α : Type} [Nonempty φ] [Nonempty ε] [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (fr : fmap α β) (ft : fmap γ δ) (fe : fmap ε φ) :
    ∃ fr1 ft1 fe1, SUBMAP fr fr1 ∧ SUBMAP ft ft1 ∧ SUBMAP fe fe1 := by
  replayed

/- HOL4: do_app (s.refs,s.ffi) op vs = res ∧ state_rel l fr ft fe s t ∧ LIST_REL (v_rel fr ft fe) vs ws ∧ op ≠ Opapp ∧
  op ≠ Eval ⇒
  ∃fr1 ft1 fe1 res1.
    do_app (t.refs,t.ffi) op ws = res1 ∧ fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ∧
    OPTREL
      (λ((refs1,ffi1),res) ((refs1',ffi1'),res1).
         ∃s1 t1.
           s1.refs = refs1 ∧ s1.ffi = ffi1 ∧ t1.refs = refs1' ∧ t1.ffi = ffi1' ∧ s1.next_exn_stamp = s.next_exn_stamp ∧
           t1.next_exn_stamp = t.next_exn_stamp ∧ s1.next_type_stamp = s.next_type_stamp ∧
           t1.next_type_stamp = t.next_type_stamp ∧ state_rel l fr1 ft1 fe1 s1 t1 ∧
           res_rel (v_rel fr1 ft1 fe1) (v_rel fr1 ft1 fe1) res res1) res res1 -/
theorem do_app_update {α : Type} [Nonempty α] (s : state α) (op : ast.op) (vs : List v) (res : Option ((List (store_v v) × ffi_state α) × result v v)) (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (t : state α) (ws : List v) :
    do_app (state.refs s, state.ffi s) op vs = res ∧
        state_rel l fr ft fe s t ∧ LIST_REL (v_rel fr ft fe) vs ws ∧ ¬op = Opapp ∧ ¬op = Eval →
      ∃ fr1 ft1 fe1 res1,
        do_app (state.refs t, state.ffi t) op ws = res1 ∧
          SUBMAP fr fr1 ∧
            SUBMAP ft ft1 ∧
              SUBMAP fe fe1 ∧
                OPTREL
                  (fun ((refs1, ffi1), res) => fun ((refs1', ffi1'), res1) =>
                    ∃ s1 t1,
                      state.refs s1 = refs1 ∧
                        state.ffi s1 = ffi1 ∧
                          state.refs t1 = refs1' ∧
                            state.ffi t1 = ffi1' ∧
                              state.next_exn_stamp s1 = state.next_exn_stamp s ∧
                                state.next_exn_stamp t1 = state.next_exn_stamp t ∧
                                  state.next_type_stamp s1 = state.next_type_stamp s ∧
                                    state.next_type_stamp t1 = state.next_type_stamp t ∧
                                      state_rel l fr1 ft1 fe1 s1 t1 ∧
                                        res_rel (v_rel fr1 ft1 fe1) (v_rel fr1 ft1 fe1) res res1)
                  res res1 := by
  replayed_by_kernel

/- HOL4: res_rel R1 R2 x y ⇒ res_rel (LIST_REL R1) R2 (list_result x) (list_result y) -/
theorem res_rel_list_result {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (R1 : α → β → Prop) (R2 : γ → δ → Prop) (x : result α γ) (y : result β δ) :
    res_rel R1 R2 x y → res_rel (LIST_REL R1) R2 (list_result x) (list_result y) := by
  replayed

/- HOL4: res_rel R1 R2 x y ∧ (∀x y. R1 x y ⇒ Q1 x y) ∧ (∀x y. R2 x y ⇒ Q2 x y) ⇒ res_rel Q1 Q2 x y -/
theorem res_rel_mono {α β γ δ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (R1 : α → β → Prop) (R2 : γ → δ → Prop) (x : result α γ) (y : result β δ) (Q1 : α → β → Prop) (Q2 : γ → δ → Prop) :
    (res_rel R1 R2 x y ∧ (∀ (x : α) (y : β), R1 x y → Q1 x y) ∧ ∀ (x : γ) (y : δ), R2 x y → Q2 x y) → res_rel Q1 Q2 x y := by
  replayed

/- HOL4: state_rel l fr ft fe s t ∧ LIST_REL (v_rel fr ft fe) vs ws ∧ dest_thunk vs s.refs = t1 ⇒
  ∃t2. dest_thunk ws t.refs = t2 ∧ thunk_rel (v_rel fr ft fe) t1 t2 -/
theorem state_rel_dest_thunk {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (vs : List v) (ws : List v) (t1 : dest_thunk_ret) :
    state_rel l fr ft fe s t ∧ LIST_REL (v_rel fr ft fe) vs ws ∧ dest_thunk vs (state.refs s) = t1 →
      ∃ t2, dest_thunk ws (state.refs t) = t2 ∧ thunk_rel (v_rel fr ft fe) t1 t2 := by
  replayed

/- HOL4: fr1 ⊑ fr2 ∧ state_rel l fr2 ft2 fe2 s t ∧ LIST_REL (v_rel fr1 ft1 fe1) vs1 ws1 ∧
  LIST_REL (v_rel fr2 ft2 fe2) vs2 ws2 ∧ update_thunk vs1 s.refs vs2 = NONE ⇒
  update_thunk ws1 t.refs ws2 = NONE -/
theorem state_rel_update_thunk_NONE {α : Type} [Nonempty α] (fr1 : fmap Nat Nat) (fr2 : fmap Nat Nat) (l : Nat) (ft2 : fmap Nat Nat) (fe2 : fmap Nat Nat) (s : state α) (t : state α) (ft1 : fmap Nat Nat) (fe1 : fmap Nat Nat) (vs1 : List v) (ws1 : List v) (vs2 : List v) (ws2 : List v) :
    SUBMAP fr1 fr2 ∧
        state_rel l fr2 ft2 fe2 s t ∧
          LIST_REL (v_rel fr1 ft1 fe1) vs1 ws1 ∧
            LIST_REL (v_rel fr2 ft2 fe2) vs2 ws2 ∧ update_thunk vs1 (state.refs s) vs2 = none →
      update_thunk ws1 (state.refs t) ws2 = none := by
  replayed

/- HOL4: fr1 ⊑ fr2 ∧ state_rel l fr2 ft2 fe2 s t ∧ update_thunk vs1 s.refs vs2 = SOME refs1 ∧
  LIST_REL (v_rel fr1 ft1 fe1) vs1 a1 ∧ LIST_REL (v_rel fr2 ft2 fe2) vs2 a2 ⇒
  ∃refs2. update_thunk a1 t.refs a2 = SOME refs2 ∧ state_rel l fr2 ft2 fe2 (s with refs := refs1) (t with refs := refs2) -/
theorem state_rel_update_thunk_SOME {α : Type} [Nonempty α] (fr1 : fmap Nat Nat) (fr2 : fmap Nat Nat) (l : Nat) (ft2 : fmap Nat Nat) (fe2 : fmap Nat Nat) (s : state α) (t : state α) (vs1 : List v) (vs2 : List v) (refs1 : List (store_v v)) (ft1 : fmap Nat Nat) (fe1 : fmap Nat Nat) (a1 : List v) (a2 : List v) :
    SUBMAP fr1 fr2 ∧
        state_rel l fr2 ft2 fe2 s t ∧
          update_thunk vs1 (state.refs s) vs2 = some refs1 ∧
            LIST_REL (v_rel fr1 ft1 fe1) vs1 a1 ∧ LIST_REL (v_rel fr2 ft2 fe2) vs2 a2 →
      ∃ refs2,
        update_thunk a1 (state.refs t) a2 = some refs2 ∧
          state_rel l fr2 ft2 fe2 { s with refs := refs1 } { t with refs := refs2 } := by
  replayed

/- HOL4: do_opapp vs = res1 ∧ LIST_REL (v_rel fr ft fe) vs ws ⇒
  (let res2 = do_opapp ws in OPTREL (λ(env1,x1) (env2,x2). env_rel fr ft fe env1 env2 ∧ x1 = x2) res1 res2) -/
theorem do_opapp_update (vs : List v) (res1 : Option (sem_env v × exp)) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (ws : List v) :
    do_opapp vs = res1 ∧ LIST_REL (v_rel fr ft fe) vs ws →
      let res2 := do_opapp ws;
      OPTREL (fun (env1, x1) => fun (env2, x2) => env_rel fr ft fe env1 env2 ∧ x1 = x2) res1 res2 := by
  replayed_by_kernel

/- HOL4: state_rel l fr ft fe s t ∧ v_rel fr ft fe v1 v2 ∧ do_log lop v1 x = res ⇒
  case res of
    NONE => do_log lop v2 x = res
  | SOME (Exp v6) => do_log lop v2 x = res
  | SOME (Val v) => ∃w. do_log lop v2 x = SOME (Val w) ∧ v_rel fr ft fe v w -/
theorem v_rel_do_log {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (v1 : v) (v2 : v) (lop : ast.lop) (x : exp) (res : Option exp_or_val) :
    state_rel l fr ft fe s t ∧ v_rel fr ft fe v1 v2 ∧ do_log lop v1 x = res →
      match res with
      | none => do_log lop v2 x = res
      | some v3 =>
        match v3 with
        | .Exp _ => do_log lop v2 x = res
        | .Val v => ∃ w, do_log lop v2 x = some (Val w) ∧ v_rel fr ft fe v w := by
  replayed_by_kernel

/- HOL4: state_rel l fr ft fe s t ⇒
  state_rel l fr
    (ft ⊌ FUN_FMAP (λn. n − s.next_type_stamp + t.next_type_stamp) (IMAGE ($+ s.next_type_stamp) (count extra))) fe
    (s with next_type_stamp := extra + s.next_type_stamp) (t with next_type_stamp := extra + t.next_type_stamp) -/
theorem state_rel_with_next_type_stamp {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (extra : Nat) :
    state_rel l fr ft fe s t →
      state_rel l fr
        (FUNION ft
          (FUN_FMAP (fun n => n - state.next_type_stamp s + state.next_type_stamp t)
            (IMAGE (HAdd.hAdd (state.next_type_stamp s)) (count extra))))
        fe { s with next_type_stamp := extra + state.next_type_stamp s }
        { t with next_type_stamp := extra + state.next_type_stamp t } := by
  replayed

/- HOL4: state_rel l fr ft fe s t ⇒
  state_rel l fr ft
    (fe ⊌ FUN_FMAP (λn. n − s.next_exn_stamp + t.next_exn_stamp) (IMAGE ($+ s.next_exn_stamp) (count extra)))
    (s with next_exn_stamp := extra + s.next_exn_stamp) (t with next_exn_stamp := extra + t.next_exn_stamp) -/
theorem state_rel_with_next_exn_stamp {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (extra : Nat) :
    state_rel l fr ft fe s t →
      state_rel l fr ft
        (FUNION fe
          (FUN_FMAP (fun n => n - state.next_exn_stamp s + state.next_exn_stamp t)
            (IMAGE (HAdd.hAdd (state.next_exn_stamp s)) (count extra))))
        { s with next_exn_stamp := extra + state.next_exn_stamp s }
        { t with next_exn_stamp := extra + state.next_exn_stamp t } := by
  replayed

/- HOL4: state_rel l fr ft fe s t ⇒ (∀env. declare_env s.eval_state env = NONE) ∧ ∀env. declare_env t.eval_state env = NONE -/
theorem state_rel_declare_env {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) :
    state_rel l fr ft fe s t →
      (∀ (env : sem_env v), declare_env (state.eval_state s) env = none) ∧
        ∀ (env : sem_env v), declare_env (state.eval_state t) env = none := by
  replayed

/- HOL4: ∀s env decs t s1 res fr ft fe env1 l.
    evaluate_decs s env decs = (s1,res) ∧ state_rel l fr ft fe s t ∧ env_rel fr ft fe env env1 ⇒
    ∃t1 res1 fr1 ft1 fe1.
      fr ⊑ fr1 ∧ ft ⊑ ft1 ∧ fe ⊑ fe1 ∧ evaluate_decs t env1 decs = (t1,res1) ∧ state_rel l fr1 ft1 fe1 s1 t1 ∧
      res_rel (λenv' env1'. env_rel fr1 ft1 fe1 (env' +++ env) (env1' +++ env1)) (v_rel fr1 ft1 fe1) res res1 -/
theorem evaluate_decs_skip {α : Type} [Nonempty α] (s : state α) (env : sem_env v) (decs : List dec) (t : state α) (s1 : state α) (res : result (sem_env v) v) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (env1 : sem_env v) (l : Nat) :
    evaluate_decs s env decs = (s1, res) ∧ state_rel l fr ft fe s t ∧ env_rel fr ft fe env env1 →
      ∃ t1 res1 fr1 ft1 fe1,
        SUBMAP fr fr1 ∧
          SUBMAP ft ft1 ∧
            SUBMAP fe fe1 ∧
              evaluate_decs t env1 decs = (t1, res1) ∧
                state_rel l fr1 ft1 fe1 s1 t1 ∧
                  res_rel (fun env' env1' => env_rel fr1 ft1 fe1 (extend_dec_env env' env) (extend_dec_env env1' env1))
                    (v_rel fr1 ft1 fe1) res res1 := by
  replayed

/- HOL4: ∀value.
    no_closures value ⇒ ∀fr ft fe left right. v_rel fr ft fe value left ∧ v_rel fr ft fe value right ⇒ left = right -/
theorem v_rel_no_closures_functional (value : v) :
    no_closures value →
      ∀ (fr ft fe : fmap Nat Nat) (left right : v), v_rel fr ft fe value left ∧ v_rel fr ft fe value right → left = right := by
  replayed

/- HOL4: state_rel l fr ft fe s t ∧ FLOOKUP fr n = SOME m ∧ ref_rel (v_rel fr ft fe) value physical_value ∧
  store_assign m physical_value t.refs = SOME physical_refs ⇒
  ∃refs.
    store_assign n value s.refs = SOME refs ∧ state_rel l fr ft fe (s with refs := refs) (t with refs := physical_refs) -/
theorem state_rel_store_assign_success {α : Type} [Nonempty α] (l : Nat) (fr : fmap Nat Nat) (ft : fmap Nat Nat) (fe : fmap Nat Nat) (s : state α) (t : state α) (n : Nat) (m : Nat) (value : store_v v) (physical_value : store_v v) (physical_refs : List (store_v v)) :
    state_rel l fr ft fe s t ∧
        FLOOKUP fr n = some m ∧
          ref_rel (v_rel fr ft fe) value physical_value ∧
            store_assign m physical_value (state.refs t) = some physical_refs →
      ∃ refs,
        store_assign n value (state.refs s) = some refs ∧
          state_rel l fr ft fe { s with refs := refs } { t with refs := physical_refs } := by
  replayed
end evaluate_skip
