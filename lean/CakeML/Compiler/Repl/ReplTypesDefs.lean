import CakeML.Prelude.M25Library
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Semantics
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Compiler.Inference.InferProps
import CakeML.Translator.MlProg
import CakeML.Compiler.Repl.EvaluateSkipDefs
import CakeML.Compiler.Repl.EvaluateInitDefs
import CakeML.Compiler.Repl.ReplInputInvariantDefs
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.TypeSystem
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Inference.InferT
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_types
open HOL
open ast (StrLit dec locs)
open envRel (ienv_to_tenv)
open evaluate (evaluate_decs)
open ffi (ffi_state)
open infer (inf_env infertype_prog_inc init_config start_type_id)
open inferSound (set_ids)
open infer_t (Infer_Tapp infer_t)
open ml_monadBase (M_success exc)
open ml_prog (init_env init_state)
open mlstring (mlstring)
open primTypes (prim_tenv)
open repl_inputInvariant (initial_input_certificate trusted_input_value)
open semanticPrimitives (Boolv Conv ExnStamp Litv Loc Refv Rerr Rraise Rval error_result extend_dec_env result sem_env stamp state store_assign store_lookup store_v v)
open typeSoundInvariants (Ref_t store_t)
open typeSystem (Tapp Tbool_num Texn_num Tlist_num Tref_num Tstring_num extend_dec_tenv t type_ds type_env)

inductive simple_type where | Bool | Str | Exn
  deriving Inhabited

/- HOL4: to_type Bool = Infer_Tapp [] Tbool_num ∧ to_type Str = Infer_Tapp [] Tstring_num ∧
  to_type Exn = Infer_Tapp [] Texn_num -/
def to_type : simple_type → infer_t
  | simple_type.Bool => Infer_Tapp [] Tbool_num
  | simple_type.Str => Infer_Tapp [] Tstring_num
  | simple_type.Exn => Infer_Tapp [] Texn_num

/- HOL4: ∀types env name ty loc.
    check_ref_types types env (name,ty,loc) ⇔
    nsLookup types.inf_v name = SOME (0,Infer_Tapp [to_type ty] Tref_num) ∧ nsLookup env.v name = SOME (Loc T loc) -/
def check_ref_types : inf_env → sem_env v → «namespace».id mlstring mlstring × simple_type × Nat → Prop
  | types, env, (name, ty, loc) =>
    «namespace».nsLookup (inf_env.inf_v types) name = some (0, Infer_Tapp [to_type ty] Tref_num) ∧
      «namespace».nsLookup (sem_env.v env) name = some (Loc True loc)

/- HOL4: ∀old_ienv old_next_id new_ienv new_next_id.
    roll_back (old_ienv,old_next_id) (new_ienv,new_next_id) = (old_ienv,new_next_id) -/
def roll_back : inf_env × Nat → inf_env × Nat → inf_env × Nat
  | (old_ienv, old_next_id), (new_ienv, new_next_id) => (old_ienv, new_next_id)

/- HOL4: ∀catalogue slots.
    (∀ffi rs decs types s env ck b.
       infertype_prog_inc (init_config,start_type_id) decs = M_success types ∧
       evaluate_decs (init_state ffi with clock := ck) init_env decs = (s,Rval env) ∧
       EVERY (check_ref_types (FST types) (env +++ init_env)) rs ∧
       initial_input_certificate catalogue slots (set_ids start_type_id (SND types)) (ienv_to_tenv (FST types)) s
         (env +++ init_env) ⇒
       repl_types catalogue slots b (ffi,rs) (types,s,env +++ init_env)) ∧
    (∀ffi rs types junk ck t e s env.
       repl_types catalogue slots T (ffi,rs) (types,s,env) ⇒
       repl_types catalogue slots T (ffi,rs)
         (types,
          s with
          <|refs := s.refs ++ junk; clock := s.clock − ck; next_type_stamp := s.next_type_stamp + t;
            next_exn_stamp := s.next_exn_stamp + e|>,env)) ∧
    (∀ffi rs decs types new_types s env new_env new_s b.
       repl_types catalogue slots b (ffi,rs) (types,s,env) ∧ infertype_prog_inc types decs = M_success new_types ∧
       evaluate_decs s env decs = (new_s,Rval new_env) ⇒
       repl_types catalogue slots b (ffi,rs) (new_types,new_s,new_env +++ env)) ∧
    (∀ffi rs decs types new_types s env e new_s b.
       repl_types catalogue slots b (ffi,rs) (types,s,env) ∧ infertype_prog_inc types decs = M_success new_types ∧
       evaluate_decs s env decs = (new_s,Rerr (Rraise e)) ⇒
       repl_types catalogue slots b (ffi,rs) (roll_back types new_types,new_s,env)) ∧
    (∀ffi rs decs types new_types s env e new_s name loc new_store b.
       repl_types catalogue slots b (ffi,rs) (types,s,env) ∧ infertype_prog_inc types decs = M_success new_types ∧
       evaluate_decs s env decs = (new_s,Rerr (Rraise e)) ∧ MEM (name,Exn,loc) rs ∧
       store_assign loc (Refv e) new_s.refs = SOME new_store ⇒
       repl_types catalogue slots b (ffi,rs) (roll_back types new_types,new_s with refs := new_store,env)) ∧
    (∀ffi rs types s env t name loc new_store b.
       repl_types catalogue slots b (ffi,rs) (types,s,env) ∧ MEM (name,Str,loc) rs ∧
       store_assign loc (Refv (Litv (StrLit t))) s.refs = SOME new_store ⇒
       repl_types catalogue slots b (ffi,rs) (types,s with refs := new_store,env)) ∧
    (∀ffi rs types s env value loc ty new_store b.
       repl_types catalogue slots b (ffi,rs) (types,s,env) ∧ FLOOKUP slots loc = SOME ty ∧
       trusted_input_value catalogue ty value ∧ store_assign loc (Refv value) s.refs = SOME new_store ⇒
       repl_types catalogue slots b (ffi,rs) (types,s with refs := new_store,env)) ∧
    ∀ffi rs types s env po eo b.
      repl_types catalogue slots b (ffi,rs) (types,s,env) ⇒
      repl_types catalogue slots b (ffi,rs) (types,s with <|ptr_eq_oracle := po; eval_oracle := eo|>,env) -/
inductive repl_types : {ffiT : Type} →
  fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop) →
    fmap Nat t →
      Prop →
        ffi_state ffiT × List («namespace».id mlstring mlstring × simple_type × Nat) →
          (inf_env × Nat) × state ffiT × sem_env v → Prop where
  | rule1 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (decs : List dec)
        (types : inf_env × Nat) (s : state ffiT) (env : sem_env v) (ck : Nat) (b : Prop),
        infertype_prog_inc (init_config, start_type_id) decs = M_success types ∧
            evaluate_decs { init_state ffi with clock := ck } init_env decs = (s, Rval env) ∧
              EVERY (check_ref_types (Prod.fst types) (extend_dec_env env init_env)) rs ∧
                initial_input_certificate catalogue slots (set_ids start_type_id (Prod.snd types))
                  (ienv_to_tenv (Prod.fst types)) s (extend_dec_env env init_env) →
          repl_types catalogue slots b (ffi, rs) (types, s, extend_dec_env env init_env)
  | rule2 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat)
        (junk : List (store_v v)) (ck t e : Nat) (s : state ffiT) (env : sem_env v),
        repl_types catalogue slots True (ffi, rs) (types, s, env) →
          repl_types catalogue slots True (ffi, rs)
            (types,
              { s with clock := state.clock s - ck, refs := APPEND (state.refs s) junk, next_type_stamp := state.next_type_stamp s + t, next_exn_stamp := state.next_exn_stamp s + e },
              env)
  | rule3 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (decs : List dec)
        (types new_types : inf_env × Nat) (s : state ffiT) (env new_env : sem_env v) (new_s : state ffiT) (b : Prop),
        repl_types catalogue slots b (ffi, rs) (types, s, env) →
          infertype_prog_inc types decs = M_success new_types →
            evaluate_decs s env decs = (new_s, Rval new_env) →
              repl_types catalogue slots b (ffi, rs) (new_types, new_s, extend_dec_env new_env env)
  | rule4 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (decs : List dec)
        (types new_types : inf_env × Nat) (s : state ffiT) (env : sem_env v) (e : v) (new_s : state ffiT) (b : Prop),
        repl_types catalogue slots b (ffi, rs) (types, s, env) →
          infertype_prog_inc types decs = M_success new_types →
            evaluate_decs s env decs = (new_s, Rerr (Rraise e)) →
              repl_types catalogue slots b (ffi, rs) (roll_back types new_types, new_s, env)
  | rule5 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (decs : List dec)
        (types new_types : inf_env × Nat) (s : state ffiT) (env : sem_env v) (e : v) (new_s : state ffiT)
        (name : «namespace».id mlstring mlstring) (loc : Nat) (new_store : List (store_v v)) (b : Prop),
        repl_types catalogue slots b (ffi, rs) (types, s, env) →
          infertype_prog_inc types decs = M_success new_types →
            evaluate_decs s env decs = (new_s, Rerr (Rraise e)) →
              MEM (name, simple_type.Exn, loc) rs →
                store_assign loc (Refv e) (state.refs new_s) = some new_store →
                  repl_types catalogue slots b (ffi, rs) (roll_back types new_types, { new_s with refs := new_store }, env)
  | rule6 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat)
        (s : state ffiT) (env : sem_env v) (t : mlstring) (name : «namespace».id mlstring mlstring) (loc : Nat)
        (new_store : List (store_v v)) (b : Prop),
        repl_types catalogue slots b (ffi, rs) (types, s, env) →
          MEM (name, simple_type.Str, loc) rs →
            store_assign loc (Refv (Litv (StrLit t))) (state.refs s) = some new_store →
              repl_types catalogue slots b (ffi, rs) (types, { s with refs := new_store }, env)
  | rule7 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat)
        (s : state ffiT) (env : sem_env v) (value : v) (loc : Nat) (ty : t) (new_store : List (store_v v)) (b : Prop),
        repl_types catalogue slots b (ffi, rs) (types, s, env) →
          FLOOKUP slots loc = some ty →
            trusted_input_value catalogue ty value →
              store_assign loc (Refv value) (state.refs s) = some new_store →
                repl_types catalogue slots b (ffi, rs) (types, { s with refs := new_store }, env)
  | rule8 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat)
        (s : state ffiT) (env : sem_env v) (po : Nat → Nat → Prop)
        (eo : Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v → Prop × (v → List (store_v v) → (Nat → Nat → Prop) → Nat))
        (b : Prop),
        repl_types catalogue slots b (ffi, rs) (types, s, env) →
          repl_types catalogue slots b (ffi, rs) (types, { s with ptr_eq_oracle := po, eval_oracle := eo }, env)

/- HOL4: to_type_TS Bool = Tapp [] Tbool_num ∧ to_type_TS Str = Tapp [] Tstring_num ∧ to_type_TS Exn = Tapp [] Texn_num -/
def to_type_TS : simple_type → t
  | simple_type.Bool => Tapp [] Tbool_num
  | simple_type.Str => Tapp [] Tstring_num
  | simple_type.Exn => Tapp [] Texn_num

/- HOL4: ∀types env name ty loc.
    check_ref_types_TS types env (name,ty,loc) ⇔
    nsLookup types.v name = SOME (0,Tapp [to_type_TS ty] Tref_num) ∧ nsLookup env.v name = SOME (Loc T loc) -/
def check_ref_types_TS : type_env → sem_env v → «namespace».id mlstring mlstring × simple_type × Nat → Prop
  | types, env, (name, ty, loc) =>
    «namespace».nsLookup (type_env.v types) name = some (0, Tapp [to_type_TS ty] Tref_num) ∧
      «namespace».nsLookup (sem_env.v env) name = some (Loc True loc)

/- HOL4: ∀refs name ty loc.
    ref_lookup_ok refs (name,ty,loc) ⇔
    ∃v. store_lookup loc refs = SOME (Refv v) ∧ (ty = Bool ⇒ v = Boolv T ∨ v = Boolv F) ∧
        (ty = Str ⇒ ∃t. v = Litv (StrLit t)) ∧ (ty = Exn ⇒ ∃s ls. v = Conv (SOME (ExnStamp s)) ls) -/
def ref_lookup_ok : List (store_v v) → «namespace».id mlstring mlstring × simple_type × Nat → Prop
  | refs, (name, ty, loc) =>
    ∃ v,
      store_lookup loc refs = some (Refv v) ∧
        (ty = simple_type.Bool → v = Boolv True ∨ v = Boolv False) ∧
          (ty = simple_type.Str → ∃ t, v = Litv (StrLit t)) ∧
            (ty = simple_type.Exn → ∃ s ls, v = Conv (some (ExnStamp s)) ls)

/- HOL4: ∀rs tenvS. primitive_slots_hold rs tenvS ⇔ EVERY (λ(name,ty,loc). FLOOKUP tenvS loc = SOME (Ref_t (to_type_TS ty))) rs -/
def primitive_slots_hold {α β : Type} (rs : List (α × simple_type × β)) (tenvS : fmap β store_t) : Prop :=
  EVERY (fun (_, (ty, loc)) => FLOOKUP tenvS loc = some (Ref_t (to_type_TS ty))) rs

/- HOL4: ∀catalogue slots.
    (∀ffi rs decs tids tenv s env ck.
       type_ds T prim_tenv decs tids tenv ∧ DISJOINT tids {Tlist_num; Tbool_num; Texn_num} ∧
       evaluate_decs (init_state ffi with clock := ck) init_env decs = (s,Rval env) ∧
       EVERY (check_ref_types_TS (extend_dec_tenv tenv prim_tenv) (env +++ init_env)) rs ∧
       initial_input_certificate catalogue slots tids (extend_dec_tenv tenv prim_tenv) s (env +++ init_env) ⇒
       repl_types_TS catalogue slots (ffi,rs) (tids,extend_dec_tenv tenv prim_tenv,s,env +++ init_env)) ∧
    (∀ffi rs decs tids tenv s env new_tids new_tenv new_env new_s.
       repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s,env) ∧ type_ds T tenv decs new_tids new_tenv ∧
       DISJOINT tids new_tids ∧ evaluate_decs s env decs = (new_s,Rval new_env) ⇒
       repl_types_TS catalogue slots (ffi,rs) (tids ∪ new_tids,extend_dec_tenv new_tenv tenv,new_s,new_env +++ env)) ∧
    (∀ffi rs decs tids tenv s env new_tids new_tenv new_s e.
       repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s,env) ∧ type_ds T tenv decs new_tids new_tenv ∧
       DISJOINT tids new_tids ∧ evaluate_decs s env decs = (new_s,Rerr (Rraise e)) ⇒
       repl_types_TS catalogue slots (ffi,rs) (tids ∪ new_tids,tenv,new_s,env)) ∧
    (∀ffi rs decs tids tenv s env new_tids new_tenv new_s e name loc new_store.
       repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s,env) ∧ type_ds T tenv decs new_tids new_tenv ∧
       DISJOINT tids new_tids ∧ evaluate_decs s env decs = (new_s,Rerr (Rraise e)) ∧ MEM (name,Exn,loc) rs ∧
       store_assign loc (Refv e) new_s.refs = SOME new_store ⇒
       repl_types_TS catalogue slots (ffi,rs) (tids ∪ new_tids,tenv,new_s with refs := new_store,env)) ∧
    (∀ffi rs tids tenv s env t name loc new_store.
       repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s,env) ∧ MEM (name,Str,loc) rs ∧
       store_assign loc (Refv (Litv (StrLit t))) s.refs = SOME new_store ⇒
       repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s with refs := new_store,env)) ∧
    (∀ffi rs tids tenv s env value loc ty new_store.
       repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s,env) ∧ FLOOKUP slots loc = SOME ty ∧
       trusted_input_value catalogue ty value ∧ store_assign loc (Refv value) s.refs = SOME new_store ⇒
       repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s with refs := new_store,env)) ∧
    ∀ffi rs tids tenv s env po eo.
      repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s,env) ⇒
      repl_types_TS catalogue slots (ffi,rs) (tids,tenv,s with <|ptr_eq_oracle := po; eval_oracle := eo|>,env) -/
inductive repl_types_TS : {ffiT : Type} →
  fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop) →
    fmap Nat t →
      ffi_state ffiT × List («namespace».id mlstring mlstring × simple_type × Nat) →
        (Nat → Prop) × type_env × state ffiT × sem_env v → Prop where
  | rule1 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (decs : List dec)
        (tids : Nat → Prop) (tenv : type_env) (s : state ffiT) (env : sem_env v) (ck : Nat),
        type_ds True prim_tenv decs tids tenv ∧
            DISJOINT tids (INSERT Tlist_num (INSERT Tbool_num (INSERT Texn_num EMPTY))) ∧
              evaluate_decs { init_state ffi with clock := ck } init_env decs = (s, Rval env) ∧
                EVERY (check_ref_types_TS (extend_dec_tenv tenv prim_tenv) (extend_dec_env env init_env)) rs ∧
                  initial_input_certificate catalogue slots tids (extend_dec_tenv tenv prim_tenv) s
                    (extend_dec_env env init_env) →
          repl_types_TS catalogue slots (ffi, rs) (tids, extend_dec_tenv tenv prim_tenv, s, extend_dec_env env init_env)
  | rule2 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (decs : List dec)
        (tids : Nat → Prop) (tenv : type_env) (s : state ffiT) (env : sem_env v) (new_tids : Nat → Prop)
        (new_tenv : type_env) (new_env : sem_env v) (new_s : state ffiT),
        repl_types_TS catalogue slots (ffi, rs) (tids, tenv, s, env) →
          type_ds True tenv decs new_tids new_tenv →
            DISJOINT tids new_tids →
              evaluate_decs s env decs = (new_s, Rval new_env) →
                repl_types_TS catalogue slots (ffi, rs)
                  (UNION tids new_tids, extend_dec_tenv new_tenv tenv, new_s, extend_dec_env new_env env)
  | rule3 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (decs : List dec)
        (tids : Nat → Prop) (tenv : type_env) (s : state ffiT) (env : sem_env v) (new_tids : Nat → Prop)
        (new_tenv : type_env) (new_s : state ffiT) (e : v),
        repl_types_TS catalogue slots (ffi, rs) (tids, tenv, s, env) →
          type_ds True tenv decs new_tids new_tenv →
            DISJOINT tids new_tids →
              evaluate_decs s env decs = (new_s, Rerr (Rraise e)) →
                repl_types_TS catalogue slots (ffi, rs) (UNION tids new_tids, tenv, new_s, env)
  | rule4 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (decs : List dec)
        (tids : Nat → Prop) (tenv : type_env) (s : state ffiT) (env : sem_env v) (new_tids : Nat → Prop)
        (new_tenv : type_env) (new_s : state ffiT) (e : v) (name : «namespace».id mlstring mlstring) (loc : Nat)
        (new_store : List (store_v v)),
        repl_types_TS catalogue slots (ffi, rs) (tids, tenv, s, env) →
          type_ds True tenv decs new_tids new_tenv →
            DISJOINT tids new_tids →
              evaluate_decs s env decs = (new_s, Rerr (Rraise e)) →
                MEM (name, simple_type.Exn, loc) rs →
                  store_assign loc (Refv e) (state.refs new_s) = some new_store →
                    repl_types_TS catalogue slots (ffi, rs)
                      (UNION tids new_tids, tenv, { new_s with refs := new_store }, env)
  | rule5 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (tids : Nat → Prop)
        (tenv : type_env) (s : state ffiT) (env : sem_env v) (t : mlstring) (name : «namespace».id mlstring mlstring)
        (loc : Nat) (new_store : List (store_v v)),
        repl_types_TS catalogue slots (ffi, rs) (tids, tenv, s, env) →
          MEM (name, simple_type.Str, loc) rs →
            store_assign loc (Refv (Litv (StrLit t))) (state.refs s) = some new_store →
              repl_types_TS catalogue slots (ffi, rs) (tids, tenv, { s with refs := new_store }, env)
  | rule6 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (tids : Nat → Prop)
        (tenv : type_env) (s : state ffiT) (env : sem_env v) (value : v) (loc : Nat) (ty : t)
        (new_store : List (store_v v)),
        repl_types_TS catalogue slots (ffi, rs) (tids, tenv, s, env) →
          FLOOKUP slots loc = some ty →
            trusted_input_value catalogue ty value →
              store_assign loc (Refv value) (state.refs s) = some new_store →
                repl_types_TS catalogue slots (ffi, rs) (tids, tenv, { s with refs := new_store }, env)
  | rule7 : ∀ {ffiT : Type} (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t)
        (ffi : ffi_state ffiT) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (tids : Nat → Prop)
        (tenv : type_env) (s : state ffiT) (env : sem_env v) (po : Nat → Nat → Prop)
        (eo : Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v → Prop × (v → List (store_v v) → (Nat → Nat → Prop) → Nat)),
        repl_types_TS catalogue slots (ffi, rs) (tids, tenv, s, env) →
          repl_types_TS catalogue slots (ffi, rs) (tids, tenv, { s with ptr_eq_oracle := po, eval_oracle := eo }, env)

end repl_types
