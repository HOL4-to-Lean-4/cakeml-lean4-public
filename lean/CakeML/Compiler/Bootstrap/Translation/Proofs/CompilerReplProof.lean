import CakeML.Prelude.M25Library
import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerReplProofDefs
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Proofs.SourceEvalOracleProof
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Semantics.Evaluate
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Repl.ReplTypes
import CakeML.Compiler.Repl.ReplCheckAndTweak
import CakeML.Compiler.Repl.ReplInit
import CakeML.Compiler.Repl.ReplInputRepresentation
import CakeML.Basis.AstProg
import CakeML.Basis.CommandLineProg
import CakeML.Compiler.Printing.AddPrintVals
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.Serialiser.BackendEncDec
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Bootstrap.Translation.InferProg
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.MlProg
import CakeML.Basis.MlbasicsProg
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.PrintingProg
import CakeML.Compiler.Repl.ReplDecsAllowed
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Compiler.Repl.ReplInputMetadata
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.Translator.StdPrelude
import CakeML.Semantics.TypeSystem
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_replProof
set_option autoImplicit false
open HOL
open AstProg (DEC_TYPE DEC_v)
open CommandLineProg (CommandLine_arguments_v)
open addPrintVals (type_names)
open asm (asm_config)
open ast (App Con Fun Ident Let Lit Mat Opapp Pcon Pvar Raise StrLit dec exp locs op pat)
open backend (config)
open backend_enc_dec (encode_backend_config)
open compiler_mainProg (COMPILER_MAINPROG_COMPILER_HOST_TYPE compiler_fun_v compiler_host compiler_mainProg_env_7 compiler_mainProg_env_8 compiler_mainprog_compiler_for_eval_v eval_prim_v eval_v has_repl_flag host_config main_host_v repl_v start_repl_v)
open evalSem (compiler_closure compiler_reach)
open evaluate (dec_clock evaluate evaluate_decs)
open ffi (ffi_state final_event)
open from_labProg (BACKEND_CONFIG_TYPE BACKEND_CONFIG_v)
open infer (inf_env infertype_prog_inc)
open inferProg (INFER_INF_ENV_TYPE)
open ml_monadBase (M_success exc)
open ml_prog (init_env merge_env nsLookup_Short)
open ml_translator (Arrow CHAR LIST_TYPE LIST_v NUM PAIR_TYPE STRING_TYPE WORD)
open mlbasicsProg (eq_v)
open mlstring (implode mlstring)
open printingProg (ADDPRINTVALS_TYPE_NAMES_TYPE)
open repl_decs_allowed (decs_allowed)
open repl_init_types (repl_prog_types)
open repl_inputMetadata (repl_input_catalogue repl_input_slots)
open repl_inputRepresentation (repl_rs)
open repl_moduleProg (Repl_charsFrom_v repl_moduleProg_env_24)
open repl_types (repl_types simple_type)
open semanticPrimitives (Closure Conv Env ExnStamp Litv Rabort Rerr Rffi_error Rraise Rtimeout_error Rtype_error Rval TypeStamp abort build_rec_env data_v do_opapp error_result extend_dec_env result sem_env source_eval_state stamp state store_v v v_to_mlstring v_to_word64_list)
open source_eval_oracleProof (v_fun_abs)
open std_prelude (SUM_TYPE)
open typeSystem (t)

/- HOL4: LIST_TYPE DEC_TYPE decs decs_v ⇒ ∀x. LIST_v DEC_v x = decs_v ⇔ x = decs -/
theorem LIST_TYPE_AST_DEC_IMP (decs : List dec) (decs_v : v) :
    LIST_TYPE DEC_TYPE decs decs_v → ∀ (x : List dec), (LIST_v DEC_v x = decs_v) = (x = decs) := by
  replayed

/- HOL4: BACKEND_CONFIG_TYPE c v ⇒ ∀x. BACKEND_CONFIG_v x = v ⇔ x = c -/
theorem BACKEND_CONFIG_IMP (c : config) (v : semanticPrimitives.v) :
    BACKEND_CONFIG_TYPE c v → ∀ (x : config), (BACKEND_CONFIG_v x = v) = (x = c) := by
  replayed

/- HOL4: BACKEND_CONFIG_TYPE s1 s1_v ⇒ v_fun_abs 𝕌(:backend$config) BACKEND_CONFIG_v s1_v = SOME s1 -/
theorem v_fun_abs_BACKEND_CONFIG_v (s1 : config) (s1_v : v) :
    BACKEND_CONFIG_TYPE s1 s1_v → v_fun_abs UNIV BACKEND_CONFIG_v s1_v = some s1 := by
  replayed

/- HOL4: ∀ws ws_v. LIST_TYPE WORD ws ws_v ⇒ v_to_word64_list ws_v = SOME ws -/
theorem v_to_word64_list_thm (ws : List (word (Fin 64))) (ws_v : v) :
    LIST_TYPE WORD ws ws_v → v_to_word64_list ws_v = some ws := by
  replayed

/- HOL4: ∀bs bs_v. STRING_TYPE bs bs_v ⇒ v_to_mlstring bs_v = SOME bs -/
theorem v_to_mlstring_thm (bs : mlstring) (bs_v : v) : STRING_TYPE bs bs_v → v_to_mlstring bs_v = some bs := by
  replayed

/- HOL4: evaluate st env [Con NONE xs] =
  case evaluate st env (REVERSE xs) of
    (st',Rval vs) => (st',Rval [Conv NONE (REVERSE vs)])
  | (st',Rerr v8) => (st',Rerr v8) -/
theorem evaluate_Con {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (xs : List exp) :
    evaluate st env [Con none xs] =
      match evaluate st env (REVERSE xs) with
      | (st', v2) =>
        match v2 with
        | .Rval vs => (st', Rval [Conv none (REVERSE vs)])
        | .Rerr v8 => (st', Rerr v8) := by
  replayed_by_kernel

/- HOL4: evaluate st env [Var n] = case nsLookup env.v n of NONE => (st,Rerr (Rabort Rtype_error)) | SOME v => (st,Rval [v]) -/
theorem evaluate_Var {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (n : «namespace».id mlstring mlstring) :
    evaluate st env [Ident n] =
      match «namespace».nsLookup (sem_env.v env) n with
      | none => (st, Rerr (Rabort Rtype_error))
      | some v => (st, Rval [v]) := by
  replayed_by_kernel

/- HOL4: evaluate st env [Lit n] = (st,Rval [Litv n]) -/
theorem evaluate_Lit {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (n : ast.lit) :
    evaluate st env [Lit n] = (st, Rval [Litv n]) := by
  replayed

/- HOL4: (∀st env. evaluate st env [] = (st,Rval [])) ∧
  ∀st es env e2 e1.
    evaluate st env (e1::e2::es) =
    case evaluate st env [e1] of
      (st',Rval v1) =>
        (case evaluate st' env (e2::es) of (st'',Rval vs) => (st'',Rval (HD v1::vs)) | (st'',Rerr v8) => (st'',Rerr v8))
    | (st',Rerr v10) => (st',Rerr v10) -/
theorem evaluate_list {ffi : Type} [Nonempty ffi] :
    (∀ (st : state ffi) (env : sem_env v), evaluate st env [] = (st, Rval [])) ∧
      ∀ (st : state ffi) (es : List exp) (env : sem_env v) (e2 e1 : exp),
        evaluate st env (e1 :: e2 :: es) =
          match evaluate st env [e1] with
          | (st', v3) =>
            match v3 with
            | .Rval v1 =>
              (match evaluate st' env (e2 :: es) with
              | (st'', v2) =>
                match v2 with
                | .Rval vs => (st'', Rval (HD v1 :: vs))
                | .Rerr v8 => (st'', Rerr v8))
            | .Rerr v10 => (st', Rerr v10) := by
  replayed_by_kernel

/- HOL4: evaluate st env [App Opapp [f; x]] =
  case
    case evaluate st env [x] of
      (st',Rval v1) =>
        (case evaluate st' env [f] of (st'',Rval vs) => (st'',Rval (HD v1::vs)) | (st'',Rerr v8) => (st'',Rerr v8))
    | (st',Rerr v10) => (st',Rerr v10)
  of
    (st',Rval vs) =>
      (case do_opapp (REVERSE vs) of
         NONE => (st',Rerr (Rabort Rtype_error))
       | SOME (env',e) =>
         if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e])
  | (st',Rerr v17) => (st',Rerr v17) -/
theorem evaluate_App_Opapp {ffi : Type} [Nonempty ffi] (st : state ffi) (env : sem_env v) (f : exp) (x : exp) :
    evaluate st env [App Opapp [f, x]] =
      match
        match evaluate st env [x] with
        | (st', v3) =>
          match v3 with
          | .Rval v1 =>
            (match evaluate st' env [f] with
            | (st'', v2) =>
              match v2 with
              | .Rval vs => (st'', Rval (HD v1 :: vs))
              | .Rerr v8 => (st'', Rerr v8))
          | .Rerr v10 => (st', Rerr v10) with
      | (st', v11) =>
        match v11 with
        | .Rval vs =>
          (match do_opapp (REVERSE vs) with
          | none => (st', Rerr (Rabort Rtype_error))
          | some v =>
            match v with
            | (env', e) =>
              if state.clock st' = 0 then (st', Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e])
        | .Rerr v17 => (st', Rerr v17) := by
  replayed_by_kernel

/- HOL4: ∀x v s.
    (a ⟶ b) f vv ∧ a x v ⇒
    ∃env exp junk u ck s1 res po.
      do_opapp [vv; v] = SOME (env,exp) ∧ b (f x) u ∧ evaluate s env [exp] = (s1,res) ∧
      (res ≠ Rerr (Rabort Rtimeout_error) ⇒
       s1 = s with <|clock := s.clock − ck; refs := s.refs ++ junk; ptr_eq_oracle := po|> ∧ res = Rval [u]) -/
theorem Arrow_IMP {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (a : α → v → Prop) (b : β → v → Prop) (f : α → β) (vv : v) (x : α) (v : semanticPrimitives.v) (s : state ffi) :
    Arrow a b f vv ∧ a x v →
      ∃ env exp junk u ck s1 res po,
        do_opapp [vv, v] = some (env, exp) ∧
          b (f x) u ∧
            evaluate s env [exp] = (s1, res) ∧
              (¬res = Rerr (Rabort Rtimeout_error) →
                s1 = { s with clock := state.clock s - ck, refs := APPEND (state.refs s) junk, ptr_eq_oracle := po } ∧
                  res = Rval [u]) := by
  replayed

/- HOL4: evaluate s0 env xs = (s1,res) ∧ s0.eval_state = NONE ∧ s1.ffi = s0.ffi ∧ s1.next_type_stamp = s0.next_type_stamp ∧
  s1.next_exn_stamp = s0.next_exn_stamp ∧ (∀outcome. res ≠ Rerr (Rabort (Rffi_error outcome))) ∧ s.eval_state = NONE ∧
  s.refs = s0.refs ∧ s.ptr_eq_oracle = s0.ptr_eq_oracle ∧ s.clock = s0.clock ⇒
  evaluate s env xs = (s with <|refs := s1.refs; clock := s1.clock; ptr_eq_oracle := s1.ptr_eq_oracle|>,res) -/
theorem evaluate_transfer {α ffi : Type} [Nonempty α] [Nonempty ffi] (s0 : state α) (env : sem_env v) (xs : List exp) (s1 : state α) (res : result (List v) v) (s : state ffi) :
    evaluate s0 env xs = (s1, res) ∧
        state.eval_state s0 = none ∧
          state.ffi s1 = state.ffi s0 ∧
            state.next_type_stamp s1 = state.next_type_stamp s0 ∧
              state.next_exn_stamp s1 = state.next_exn_stamp s0 ∧
                (∀ (outcome : final_event), ¬res = Rerr (Rabort (Rffi_error outcome))) ∧
                  state.eval_state s = none ∧
                    state.refs s = state.refs s0 ∧
                      state.ptr_eq_oracle s = state.ptr_eq_oracle s0 ∧ state.clock s = state.clock s0 →
      evaluate s env xs =
        ({ s with clock := state.clock s1, refs := state.refs s1, ptr_eq_oracle := state.ptr_eq_oracle s1 }, res) := by
  replayed

/- HOL4: (a ⟶ b) f vv ∧ a x v ⇒
  ∃env exp.
    do_opapp [vv; v] = SOME (env,exp) ∧
    ∀refs po. ∃junk po' u.
      b (f x) u ∧
      ∀k. ∃ck. ∀s.
        s.eval_state = NONE ∧ s.refs = refs ∧ s.ptr_eq_oracle = po ⇒
        evaluate (s with clock := ck) env [exp] =
        (s with <|clock := k; refs := refs ++ junk; ptr_eq_oracle := po'|>,Rval [u]) -/
theorem Arrow_IMP_exact {α β ffi : Type} [Nonempty α] [Nonempty β] [Nonempty ffi] (a : α → v → Prop) (b : β → v → Prop) (f : α → β) (vv : v) (x : α) (v : semanticPrimitives.v) :
    Arrow a b f vv ∧ a x v →
      ∃ env exp,
        do_opapp [vv, v] = some (env, exp) ∧
          ∀ (refs : List (store_v semanticPrimitives.v)) (po : Nat → Nat → Prop),
            ∃ junk po' u,
              b (f x) u ∧
                ∀ (k : Nat),
                  ∃ ck,
                    ∀ (s : state ffi),
                      state.eval_state s = none ∧ state.refs s = refs ∧ state.ptr_eq_oracle s = po →
                        evaluate { s with clock := ck } env [exp] =
                          ({ s with clock := k, refs := APPEND refs junk, ptr_eq_oracle := po' }, Rval [u]) := by
  replayed

/- HOL4: ∀v0. data_v (DEC_v v0) -/
theorem data_v_DEC_v (v0 : dec) : data_v (DEC_v v0) := by
  replayed

/- HOL4: ∀x. data_v (BACKEND_CONFIG_v x) -/
theorem data_v_BACKEND_CONFIG_v (x : config) : data_v (BACKEND_CONFIG_v x) := by
  replayed

/- HOL4: (∀y. data_v (f0 y)) ⇒ ∀x. data_v (LIST_v f0 x) -/
theorem data_v_LIST_v {α : Type} [Nonempty α] (f0 : α → v) :
    (∀ (y : α), data_v (f0 y)) → ∀ (x : List α), data_v (LIST_v f0 x) := by
  replayed

/- HOL4: LIST_TYPE DEC_TYPE decs decs_v ∧ decs_allowed decs ⇒
  data_v decs_v ∧ v_fun_abs decs_allowed (LIST_v DEC_v) decs_v = SOME decs -/
theorem LIST_TYPE_DEC_TYPE_decode (decs : List dec) (decs_v : v) :
    LIST_TYPE DEC_TYPE decs decs_v ∧ decs_allowed decs →
      data_v decs_v ∧ v_fun_abs decs_allowed (LIST_v DEC_v) decs_v = some decs := by
  replayed

/- HOL4: nsLookup_Short (nsBind n v e) m = (if n = m then SOME v else nsLookup_Short e m) ∧ nsLookup_Short nsEmpty m = NONE -/
theorem nsLookup_Short_nsBind {ε δ γ β α : Type} [Nonempty ε] [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (n : γ) (v : α) (e : «namespace».namespace β γ α) (m : γ) :
    (nsLookup_Short («namespace».nsBind n v e) m = if n = m then some v else nsLookup_Short e m) ∧
      (nsLookup_Short («namespace».nsEmpty : «namespace».namespace ε γ δ) m : Option δ) = none := by
  replayed

/- HOL4: nsLookup_Short (merge_env compiler_mainProg_env_8 init_env).v «=» = SOME eq_v ∧
  nsLookup_Short (merge_env compiler_mainProg_env_8 init_env).v «eval_prim» = SOME eval_prim_v -/
theorem eval_env_lookups :
    nsLookup_Short (sem_env.v (merge_env compiler_mainProg_env_8 init_env)) (implode (lit "=")) = some eq_v ∧
      nsLookup_Short (sem_env.v (merge_env compiler_mainProg_env_8 init_env)) (implode (lit "eval_prim")) =
        some eval_prim_v := by
  replayed

/- HOL4: ∀st.
    st.eval_state = SOME s ∧ s.decode_decs = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
    s.env_id_counter = (cur_gen1,next_id1,next_gen1) ∧ decs_allowed decs ∧ nsLookup env.v (Short eval_str) = SOME eval_v ⇒
    nsLookup env.v (Short arg_str) = SOME (Conv NONE [Env env1 env_id; decs_v]) ∧ LIST_TYPE DEC_TYPE decs decs_v ∧
    (∀ck junk po st1 res.
       evaluate_decs
         (st with <|clock := st.clock − ck; refs := st.refs ++ junk; eval_state := NONE; ptr_eq_oracle := po|>) env1
         decs = (st1,res) ⇒
       res ≠ Rerr (Rabort Rtype_error)) ⇒
    ∃res s1 ck msg junk po.
      evaluate st env [App Opapp [Var (Short eval_str); Var (Short arg_str)]] = (s1,res) ∧
      (res ≠ Rerr (Rabort Rtimeout_error) ⇒
       res = Rval [Conv (SOME (TypeStamp «Compile_error» 188 0)) [Litv (StrLit msg)]] ∧
       s1 = st with <|clock := st.clock − ck; refs := st.refs ++ junk; ptr_eq_oracle := po|> ∨
       (∃f. res = Rerr (Rabort (Rffi_error f))) ∨
       (∃exn st7 ck1 ck2.
          evaluate_decs
            (st with <|clock := st.clock − ck1; refs := st.refs ++ junk; eval_state := NONE; ptr_eq_oracle := po|>) env1
            decs = (st7,Rerr (Rraise exn)) ∧ res = Rval [Conv (SOME (TypeStamp «Eval_exn» 188 2)) [exn]] ∧
          s1 =
          st7 with
          <|clock := st7.clock − ck2;
            eval_state :=
              SOME
                (s with
                 <|env_id_counter := (cur_gen1,next_id1,next_gen1 + 1); history := s.history ++ [(env_id,decs_v)]|>)|>) ∨
       ∃env2 st7 ck1 ck2.
         evaluate_decs
           (st with <|clock := st.clock − ck1; refs := st.refs ++ junk; eval_state := NONE; ptr_eq_oracle := po|>) env1
           decs = (st7,Rval env2) ∧
         res = Rval [Conv (SOME (TypeStamp «Eval_result» 188 1)) [Env (env2 +++ env1) (next_gen1,0)]] ∧
         s1 =
         st7 with
         <|clock := st7.clock − ck2;
           eval_state :=
             SOME
               (s with
                <|env_id_counter := (cur_gen1,next_id1,next_gen1 + 1); history := s.history ++ [(env_id,decs_v)]|>)|>) -/
theorem evaluate_eval {ffi : Type} [Nonempty ffi] (s : source_eval_state) (cur_gen1 : Nat) (next_id1 : Nat) (next_gen1 : Nat) (decs : List dec) (env : sem_env v) (eval_str : mlstring) (arg_str : mlstring) (env1 : sem_env v) (env_id : Nat × Nat) (decs_v : v) (st : state ffi) :
    state.eval_state st = some s ∧
        source_eval_state.decode_decs s = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
          source_eval_state.env_id_counter s = (cur_gen1, next_id1, next_gen1) ∧
            decs_allowed decs ∧ «namespace».nsLookup (sem_env.v env) («namespace».Short eval_str) = some eval_v →
      («namespace».nsLookup (sem_env.v env) («namespace».Short arg_str) = some (Conv none [Env env1 env_id, decs_v]) ∧
          LIST_TYPE DEC_TYPE decs decs_v ∧
            ∀ (ck : Nat) (junk : List (store_v v)) (po : Nat → Nat → Prop) (st1 : state ffi) (res : result (sem_env v) v),
              evaluate_decs
                    { st with
                      clock := state.clock st - ck, refs := APPEND (state.refs st) junk, eval_state := none,
                      ptr_eq_oracle := po }
                    env1 decs =
                  (st1, res) →
                ¬res = Rerr (Rabort Rtype_error)) →
        ∃ res s1 ck msg junk po,
          evaluate st env [App Opapp [Ident («namespace».Short eval_str), Ident («namespace».Short arg_str)]] =
              (s1, res) ∧
            (¬res = Rerr (Rabort Rtimeout_error) →
              res = Rval [Conv (some (TypeStamp (implode (lit "Compile_error")) 188 0)) [Litv (StrLit msg)]] ∧
                  s1 =
                    { st with clock := state.clock st - ck, refs := APPEND (state.refs st) junk, ptr_eq_oracle := po } ∨
                (∃ f, res = Rerr (Rabort (Rffi_error f))) ∨
                  (∃ exn st7 ck1 ck2,
                      evaluate_decs
                            { st with
                              clock := state.clock st - ck1, refs := APPEND (state.refs st) junk,
                              eval_state := none, ptr_eq_oracle := po }
                            env1 decs =
                          (st7, Rerr (Rraise exn)) ∧
                        res = Rval [Conv (some (TypeStamp (implode (lit "Eval_exn")) 188 2)) [exn]] ∧
                          s1 =
                            { st7 with
                              clock := state.clock st7 - ck2,
                              eval_state :=
                                some
                                  { s with
                                    env_id_counter := (cur_gen1, next_id1, next_gen1 + 1),
                                    history := APPEND (source_eval_state.history s) [(env_id, decs_v)] } }) ∨
                    ∃ env2 st7 ck1 ck2,
                      evaluate_decs
                            { st with
                              clock := state.clock st - ck1, refs := APPEND (state.refs st) junk,
                              eval_state := none, ptr_eq_oracle := po }
                            env1 decs =
                          (st7, Rval env2) ∧
                        res =
                            Rval
                              [Conv (some (TypeStamp (implode (lit "Eval_result")) 188 1))
                                  [Env (extend_dec_env env2 env1) (next_gen1, 0)]] ∧
                          s1 =
                            { st7 with
                              clock := state.clock st7 - ck2,
                              eval_state :=
                                some
                                  { s with
                                    env_id_counter := (cur_gen1, next_id1, next_gen1 + 1),
                                    history := APPEND (source_eval_state.history s) [(env_id, decs_v)] } }) := by
  replayed

/- HOL4: repl_types catalogue slots T (ffi,rs) (types,s,env) ∧ infertype_prog_inc types decs = M_success new_t ⇒
  evaluate_decs s env decs ≠ (new_s,Rerr (Rabort Rtype_error)) -/
theorem repl_types_alt {α : Type} [Nonempty α] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state α) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat) (s : state α) (env : sem_env v) (decs : List dec) (new_t : inf_env × Nat) (new_s : state α) :
    repl_types catalogue slots True (ffi, rs) (types, s, env) ∧ infertype_prog_inc types decs = M_success new_t →
      ¬evaluate_decs s env decs = (new_s, Rerr (Rabort Rtype_error)) := by
  replayed

/- HOL4: repl_types catalogue slots T (ffi,rs) (types,st with eval_state := NONE,env1) ⇒
  repl_types catalogue slots T (ffi,rs)
    (types,st with <|clock := st.clock − ck; refs := st.refs ++ junk; eval_state := NONE; ptr_eq_oracle := po|>,env1) -/
theorem repl_types_clock_refs {α : Type} [Nonempty α] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (ffi : ffi_state α) (rs : List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat) (st : state α) (env1 : sem_env v) (ck : Nat) (junk : List (store_v v)) (po : Nat → Nat → Prop) :
    repl_types catalogue slots True (ffi, rs) (types, { st with eval_state := none }, env1) →
      repl_types catalogue slots True (ffi, rs)
        (types,
          { st with
            clock := state.clock st - ck, refs := APPEND (state.refs st) junk, eval_state := none,
            ptr_eq_oracle := po },
          env1) := by
  replayed

/- HOL4: evaluate_decs s env xs = (s1,res) ⇒ s1.clock ≤ s.clock -/
theorem evaluate_clock_decs {ffi : Type} [Nonempty ffi] (s : state ffi) (env : sem_env v) (xs : List dec) (s1 : state ffi) (res : result (sem_env v) v) :
    evaluate_decs s env xs = (s1, res) → state.clock s1 ≤ state.clock s := by
  replayed

/- HOL4: evaluate_decs s env1 safe_decs = (s1,res) ∧ s.eval_state = NONE ∧ res ≠ Rerr (Rabort Rtype_error) ⇒
  evaluate_decs s env1 safe_decs = (s1 with eval_state := NONE,res) -/
theorem evaluate_decs_with_NONE {ffi : Type} [Nonempty ffi] (s : state ffi) (env1 : sem_env v) (safe_decs : List dec) (s1 : state ffi) (res : result (sem_env v) v) :
    evaluate_decs s env1 safe_decs = (s1, res) ∧ state.eval_state s = none ∧ ¬res = Rerr (Rabort Rtype_error) →
      evaluate_decs s env1 safe_decs = ({ s1 with eval_state := none }, res) := by
  replayed

/- HOL4: (STRING_TYPE --> SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse parse_v ∧ SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input input_v ∧
  nsLookup env.v (Short « v14») = SOME input_v ∧ nsLookup env.v (Short «parse») = SOME parse_v ∧ nsLookup env.c (Short «Inl») = SOME (1,repl_input_inl_stamp) ∧
  nsLookup env.c (Short «Inr») = SOME (1,repl_input_inr_stamp) ⇒
  ∃next_st result.
    evaluate st env [repl_input_case] = (next_st,result) ∧
    (result ≠ Rerr (Rabort Rtimeout_error) ⇒
     ∃ck junk po normalized_v.
       next_st = st with <|clock := st.clock − ck; refs := ... .refs ++ junk; ptr_eq_oracle := po|> ∧ result = Rval [normalized_v] ∧
       PAIR_TYPE (... ... ) STRING_TYPE (case input of INL text => (... ... ,text) | INR decs => (... ... ,«»)) normalized_v) -/
theorem evaluate_repl_input {ffi : Type} [Nonempty ffi] (parse : mlstring → mlstring ⊕ List dec) (parse_v : v) (input : mlstring ⊕ List dec) (input_v : v) (env : sem_env v) (st : state ffi) :
    Arrow STRING_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse parse_v ∧
        SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE) input input_v ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit " v14"))) = some input_v ∧
            «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "parse"))) = some parse_v ∧
              «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Inl"))) =
                  some (1, TypeStamp (implode (lit "Inl")) 4 0) ∧
                «namespace».nsLookup (sem_env.c env) («namespace».Short (implode (lit "Inr"))) =
                  some (1, TypeStamp (implode (lit "Inr")) 4 1) →
      ∃ next_st result,
        evaluate st env
              [Mat (Ident («namespace».Short (implode (lit " v14"))))
                  [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "text"))],
                      Let (some (implode (lit " v15")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "parse"))),
                            Ident («namespace».Short (implode (lit "text")))])
                        (Con none
                          [Ident («namespace».Short (implode (lit " v15"))),
                            Ident («namespace».Short (implode (lit "text")))])),
                    (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "decs"))],
                      Let (some (implode (lit " v16")))
                        (Con (some («namespace».Short (implode (lit "Inr"))))
                          [Ident («namespace».Short (implode (lit "decs")))])
                        (Con none [Ident («namespace».Short (implode (lit " v16"))), Lit (StrLit (implode []))]))]] =
            (next_st, result) ∧
          (¬result = Rerr (Rabort Rtimeout_error) →
            ∃ ck junk po normalized_v,
              next_st =
                  { st with clock := state.clock st - ck, refs := APPEND (state.refs st) junk, ptr_eq_oracle := po } ∧
                result = Rval [normalized_v] ∧
                  PAIR_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) STRING_TYPE
                    (match input with
                    | .inl text => (parse text, text)
                    | .inr decs => (Sum.inr decs, implode []))
                    normalized_v) := by
  replayed_by_kernel

/- HOL4: ∀st s repl_str arg_str env types cur_gen next_id next_gen env1 parse_v types_v env_v decs_v input_str_v types decs
      input_str env_id parse.
    st.eval_state = SOME s ∧ s.decode_decs = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
    s.env_id_counter = (cur_gen,next_id,next_gen) ∧ LIST_TYPE DEC_TYPE decs decs_v ∧ TYPES_TYPE types types_v ∧
    STRING_TYPE input_str input_str_v ∧ (STRING_TYPE ⟶ SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse parse_v ∧
    env_v = Env env1 env_id ∧
    repl_types repl_input_catalogue repl_input_slots T (ffi,repl_rs) (SND types,st with eval_state := NONE,env1) ∧
    nsLookup env.v repl_str = SOME repl_v ⇒
    nsLookup env.v arg_str = SOME (Conv NONE [parse_v; types_v; env_v; decs_v; input_str_v]) ⇒
    ∃res s1.
      evaluate st env [App Opapp [Var repl_str; Var arg_str]] = (s1,res) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
      ∀vs. res = Rval vs ⇒ vs = [Conv NONE []] -/
theorem evaluate_repl {α ffiT : Type} [Nonempty α] [Nonempty ffiT] (ffi : ffi_state ffiT) (st : state ffiT) (s : source_eval_state) (repl_str : «namespace».id mlstring mlstring) (arg_str : «namespace».id mlstring mlstring) (env : sem_env v) (types : α) (cur_gen : Nat) (next_id : Nat) (next_gen : Nat) (env1 : sem_env v) (parse_v : v) (types_v : v) (env_v : v) (decs_v : v) (input_str_v : v) :
    ∀ (types : type_names × inf_env × Nat) (decs : List dec) (input_str : mlstring) (env_id : Nat × Nat)
      (parse : mlstring → mlstring ⊕ List dec),
      state.eval_state st = some s ∧
          source_eval_state.decode_decs s = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
            source_eval_state.env_id_counter s = (cur_gen, next_id, next_gen) ∧
              LIST_TYPE DEC_TYPE decs decs_v ∧
                PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) types types_v ∧
                  STRING_TYPE input_str input_str_v ∧
                    Arrow STRING_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse parse_v ∧
                      env_v = Env env1 env_id ∧
                        repl_types repl_input_catalogue repl_input_slots True (ffi, repl_rs)
                            (Prod.snd types, { st with eval_state := none }, env1) ∧
                          «namespace».nsLookup (sem_env.v env) repl_str = some repl_v →
        «namespace».nsLookup (sem_env.v env) arg_str = some (Conv none [parse_v, types_v, env_v, decs_v, input_str_v]) →
          ∃ res s1,
            evaluate st env [App Opapp [Ident repl_str, Ident arg_str]] = (s1, res) ∧
              ¬res = Rerr (Rabort Rtype_error) ∧ ∀ (vs : List v), res = Rval vs → vs = [Conv none []] := by
  replayed

/- HOL4: ∃env e. do_opapp [compiler_fun_v; host_v] = SOME (env,Fun «» e) ∧ compiler_fun_cl host_v = Closure env «» e -/
theorem do_opapp_compiler_fun (host_v : v) :
    ∃ env e,
      do_opapp [compiler_fun_v, host_v] = some (env, Fun (implode []) e) ∧
        compiler_fun_cl host_v = Closure env (implode []) e := by
  replayed

/- HOL4: st.eval_state = SOME s ∧ s.decode_decs = v_fun_abs decs_allowed (LIST_v DEC_v) ∧ s.env_id_counter = (0,1,1) ∧
  TYPES_TYPE types types_v ∧ (STRING_TYPE ⟶ SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse parse_v ∧
  repl_types repl_input_catalogue repl_input_slots T (ffi,repl_rs) (SND types,st with eval_state := NONE,env1) ∧
  nsLookup env.v repl_str = SOME repl_v ⇒
  nsLookup env.v arg_str =
  SOME (Conv NONE [parse_v; types_v; Env env1 (0,0); Conv (SOME (TypeStamp «[]» 1 0)) []; Litv (StrLit «»)]) ⇒
  ∃res s1.
    evaluate st env [App Opapp [Var repl_str; Var arg_str]] = (s1,res) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
    ∀vs. res = Rval vs ⇒ vs = [Conv NONE []] -/
theorem evaluate_repl_thm {ffiT : Type} [Nonempty ffiT] (st : state ffiT) (s : source_eval_state) (types : type_names × inf_env × Nat) (types_v : v) (parse : mlstring → mlstring ⊕ List dec) (parse_v : v) (ffi : ffi_state ffiT) (env1 : sem_env v) (env : sem_env v) (repl_str : «namespace».id mlstring mlstring) (arg_str : «namespace».id mlstring mlstring) :
    state.eval_state st = some s ∧
        source_eval_state.decode_decs s = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
          source_eval_state.env_id_counter s = (0, 1, 1) ∧
            PAIR_TYPE ADDPRINTVALS_TYPE_NAMES_TYPE (PAIR_TYPE INFER_INF_ENV_TYPE NUM) types types_v ∧
              Arrow STRING_TYPE (SUM_TYPE STRING_TYPE (LIST_TYPE DEC_TYPE)) parse parse_v ∧
                repl_types repl_input_catalogue repl_input_slots True (ffi, repl_rs)
                    (Prod.snd types, { st with eval_state := none }, env1) ∧
                  «namespace».nsLookup (sem_env.v env) repl_str = some repl_v →
      «namespace».nsLookup (sem_env.v env) arg_str =
          some
            (Conv none
              [parse_v, types_v, Env env1 (0, 0), Conv (some (TypeStamp (implode (lit "[]")) 1 0)) [],
                Litv (StrLit (implode []))]) →
        ∃ res s1,
          evaluate st env [App Opapp [Ident repl_str, Ident arg_str]] = (s1, res) ∧
            ¬res = Rerr (Rabort Rtype_error) ∧ ∀ (vs : List v), res = Rval vs → vs = [Conv none []] := by
  replayed

/- HOL4: st.eval_state = SOME s ∧ s.decode_decs = v_fun_abs decs_allowed (LIST_v DEC_v) ∧ s.env_id_counter = (0,1,1) ∧
  LIST_TYPE STRING_TYPE cl cl_v ∧
  repl_types repl_input_catalogue repl_input_slots T (ffi,repl_rs)
    (repl_prog_types,st with eval_state := NONE,repl_init_env) ∧ nsLookup env.v start_repl_str = SOME start_repl_v ⇒
  nsLookup env.v arg_str = SOME cl_v ⇒
  ∃res s1.
    evaluate st env [App Opapp [Var start_repl_str; Var arg_str]] = (s1,res) ∧ res ≠ Rerr (Rabort Rtype_error) ∧
    ∀vs. res = Rval vs ⇒ vs = [Conv NONE []] -/
theorem evaluate_start_repl {ffiT : Type} [Nonempty ffiT] (st : state ffiT) (s : source_eval_state) (cl : List mlstring) (cl_v : v) (ffi : ffi_state ffiT) (env : sem_env v) (start_repl_str : «namespace».id mlstring mlstring) (arg_str : «namespace».id mlstring mlstring) :
    state.eval_state st = some s ∧
        source_eval_state.decode_decs s = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
          source_eval_state.env_id_counter s = (0, 1, 1) ∧
            LIST_TYPE STRING_TYPE cl cl_v ∧
              repl_types repl_input_catalogue repl_input_slots True (ffi, repl_rs)
                  (repl_prog_types, { st with eval_state := none }, merge_env repl_moduleProg_env_24 init_env) ∧
                «namespace».nsLookup (sem_env.v env) start_repl_str = some start_repl_v →
      «namespace».nsLookup (sem_env.v env) arg_str = some cl_v →
        ∃ res s1,
          evaluate st env [App Opapp [Ident start_repl_str, Ident arg_str]] = (s1, res) ∧
            ¬res = Rerr (Rabort Rtype_error) ∧ ∀ (vs : List v), res = Rval vs → vs = [Conv none []] := by
  replayed

/- HOL4: COMPILER_MAINPROG_COMPILER_HOST_TYPE host host_v ∧ st.eval_state = SOME s ∧ ¬s.initialised ∧
  s.init_ok (BACKEND_CONFIG_v conf) (compiler_fun_cl host_v) ∧ s.decode_decs = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
  s.env_id_counter = (0,1,1) ∧ has_repl_flag cl ∧
  do_opapp [CommandLine_arguments_v; Conv NONE []] = SOME (env_cl,e_cl) ∧
  evaluate (st with <|eval_state := NONE; clock := st.clock − 2|>) env_cl [e_cl] = (s_cl,res_cl) ∧
  (res_cl ≠ Rerr (Rabort Rtimeout_error) ⇒
   ∃cl_v.
     LIST_TYPE STRING_TYPE cl cl_v ∧ res_cl = Rval [cl_v] ∧
     ∀ck junk po1. ∃env_pr e_pr res_pr s_pr.
       do_opapp [Repl_charsFrom_v; Litv (StrLit «config_enc_str.txt»)] = SOME (env_pr,e_pr) ∧
       evaluate (s_cl with <|clock := s_cl.clock − (ck + 3); refs := s_cl.refs ++ junk; ptr_eq_oracle := po1|>) env_pr
         [e_pr] = (s_pr,res_pr) ∧
       (res_pr ≠ Rerr (Rabort Rtimeout_error) ⇒
        ∃pr_v.
          res_pr = Rval [pr_v] ∧ LIST_TYPE CHAR (encode_backend_config conf) pr_v ∧
          repl_types repl_input_catalogue repl_input_slots T (ffi,repl_rs) (repl_prog_types,s_pr,repl_init_env))) ∧
  nsLookup env.v main_host_str = SOME main_host_v ∧ nsLookup env.v arg_str = SOME (Conv NONE [host_v; Conv NONE []]) ∧
  evaluate st env [App Opapp [Var main_host_str; Var arg_str]] = (st1,res) ⇒
  res ≠ Rerr (Rabort Rtype_error) ∧ ∀vs. res = Rval vs ⇒ vs = [Conv NONE []] -/
theorem evaluate_main_host {ffiT : Type} [Nonempty ffiT] (host : compiler_host) (host_v : v) (st : state ffiT) (s : source_eval_state) (conf : config) (cl : List mlstring) (env_cl : sem_env v) (e_cl : exp) (s_cl : state ffiT) (res_cl : result (List v) v) (ffi : ffi_state ffiT) (env : sem_env v) (main_host_str : «namespace».id mlstring mlstring) (arg_str : «namespace».id mlstring mlstring) (st1 : state ffiT) (res : result (List v) v) :
    COMPILER_MAINPROG_COMPILER_HOST_TYPE host host_v ∧
        state.eval_state st = some s ∧
          ¬source_eval_state.initialised s ∧
            source_eval_state.init_ok s (BACKEND_CONFIG_v conf) (compiler_fun_cl host_v) ∧
              source_eval_state.decode_decs s = v_fun_abs decs_allowed (LIST_v DEC_v) ∧
                source_eval_state.env_id_counter s = (0, 1, 1) ∧
                  has_repl_flag cl ∧
                    do_opapp [CommandLine_arguments_v, Conv none []] = some (env_cl, e_cl) ∧
                      evaluate { st with clock := state.clock st - 2, eval_state := none } env_cl [e_cl] =
                          (s_cl, res_cl) ∧
                        (¬res_cl = Rerr (Rabort Rtimeout_error) →
                            ∃ cl_v,
                              LIST_TYPE STRING_TYPE cl cl_v ∧
                                res_cl = Rval [cl_v] ∧
                                  ∀ (ck : Nat) (junk : List (store_v v)) (po1 : Nat → Nat → Prop),
                                    ∃ env_pr e_pr res_pr s_pr,
                                      do_opapp [Repl_charsFrom_v, Litv (StrLit (implode (lit "config_enc_str.txt")))] =
                                          some (env_pr, e_pr) ∧
                                        evaluate
                                              { s_cl with
                                                clock := state.clock s_cl - (ck + 3),
                                                refs := APPEND (state.refs s_cl) junk, ptr_eq_oracle := po1 }
                                              env_pr [e_pr] =
                                            (s_pr, res_pr) ∧
                                          (¬res_pr = Rerr (Rabort Rtimeout_error) →
                                            ∃ pr_v,
                                              res_pr = Rval [pr_v] ∧
                                                LIST_TYPE CHAR (encode_backend_config conf) pr_v ∧
                                                  repl_types repl_input_catalogue repl_input_slots True (ffi, repl_rs)
                                                    (repl_prog_types, s_pr, merge_env repl_moduleProg_env_24 init_env))) ∧
                          «namespace».nsLookup (sem_env.v env) main_host_str = some main_host_v ∧
                            «namespace».nsLookup (sem_env.v env) arg_str = some (Conv none [host_v, Conv none []]) ∧
                              evaluate st env [App Opapp [Ident main_host_str, Ident arg_str]] = (st1, res) →
      ¬res = Rerr (Rabort Rtype_error) ∧ ∀ (vs : List v), res = Rval vs → vs = [Conv none []] := by
  replayed

/- HOL4: ∀xs. ¬NULL xs ⇒ xs = FRONT xs ++ [LAST xs] -/
theorem BUTLAST_LAST {α : Type} [Nonempty α] (xs : List α) : ¬NULL xs → xs = APPEND (FRONT xs) [LAST xs] := by
  replayed

/- HOL4: ∀st. compiler_reach (compiler_inst c) (BACKEND_CONFIG_v cfg0) st ⇒ ∃cfg. st = BACKEND_CONFIG_v cfg -/
theorem compiler_reach_BACKEND_CONFIG_v (c : asm_config) (cfg0 : config) (st : v) :
    compiler_reach (compiler_inst c) (BACKEND_CONFIG_v cfg0) st → ∃ cfg, st = BACKEND_CONFIG_v cfg := by
  replayed

/- HOL4: compiler_fun_cl host_v =
  Closure
    (merge_env compiler_mainProg_env_7 init_env with
     v :=
       nsBind «host» host_v
         (build_rec_env
            [(«compiler_fun»,«host»,
              Fun «»
                (Mat (Var (Short «»))
                   [(Pcon NONE [Pvar «id»; Pvar «st»; Pvar «decs»],
                     Let (SOME « v0») (Con NONE [Var (Short «st»); Var (Short «decs»)])
                       (Let (SOME « v1») (Con NONE [Var (Short «id»); Var (Short « v0»)])
                          (Let (SOME « v2»)
                             (App Opapp
                                [App Opapp [Var (Short «compiler_for_eval»); Var (Short «host»)]; Var (Short « v1»)])
                             (Mat (Var (Short « v2»))
                                [(Pcon (SOME (Short «None»)) [],
                                  Let (SOME « v3») (Con (SOME (Short «Bind»)) []) (Raise (Var (Short « v3»))));
                                 (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «st2»; Pcon NONE [Pvar «bs»; Pvar «ws»]]],
                                  Con NONE [Var (Short «st2»); Var (Short «bs»); Var (Short «ws»)])]))))]))]
            (merge_env compiler_mainProg_env_7 init_env) (merge_env compiler_mainProg_env_7 init_env).v)) «»
    (Mat (Var (Short «»))
       [(Pcon NONE [Pvar «id»; Pvar «st»; Pvar «decs»],
         Let (SOME « v0») (Con NONE [Var (Short «st»); Var (Short «decs»)])
           (Let (SOME « v1») (Con NONE [Var (Short «id»); Var (Short « v0»)])
              (Let (SOME « v2»)
                 (App Opapp [App Opapp [Var (Short «compiler_for_eval»); Var (Short «host»)]; Var (Short « v1»)])
                 (Mat (Var (Short « v2»))
                    [(Pcon (SOME (Short «None»)) [],
                      Let (SOME « v3») (Con (SOME (Short «Bind»)) []) (Raise (Var (Short « v3»))));
                     (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «st2»; Pcon NONE [Pvar «bs»; Pvar «ws»]]],
                      Con NONE [Var (Short «st2»); Var (Short «bs»); Var (Short «ws»)])]))))]) -/
theorem compiler_fun_cl_eq (host_v : v) :
    compiler_fun_cl host_v =
      Closure
        { merge_env compiler_mainProg_env_7 init_env with
          v :=
            «namespace».nsBind (implode (lit "host")) host_v
              (build_rec_env
                [(implode (lit "compiler_fun"), implode (lit "host"),
                    Fun (implode [])
                      (Mat (Ident («namespace».Short (implode [])))
                        [(Pcon none [Pvar (implode (lit "id")), Pvar (implode (lit "st")), Pvar (implode (lit "decs"))],
                            Let (some (implode (lit " v0")))
                              (Con none
                                [Ident («namespace».Short (implode (lit "st"))),
                                  Ident («namespace».Short (implode (lit "decs")))])
                              (Let (some (implode (lit " v1")))
                                (Con none
                                  [Ident («namespace».Short (implode (lit "id"))),
                                    Ident («namespace».Short (implode (lit " v0")))])
                                (Let (some (implode (lit " v2")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "compiler_for_eval"))),
                                          Ident («namespace».Short (implode (lit "host")))],
                                      Ident («namespace».Short (implode (lit " v1")))])
                                  (Mat (Ident («namespace».Short (implode (lit " v2"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Let (some (implode (lit " v3")))
                                          (Con (some («namespace».Short (implode (lit "Bind")))) [])
                                          (Raise (Ident («namespace».Short (implode (lit " v3")))))),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pcon none
                                              [Pvar (implode (lit "st2")),
                                                Pcon none [Pvar (implode (lit "bs")), Pvar (implode (lit "ws"))]]],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "st2"))),
                                            Ident («namespace».Short (implode (lit "bs"))),
                                            Ident («namespace».Short (implode (lit "ws")))])]))))]))]
                (merge_env compiler_mainProg_env_7 init_env) (sem_env.v (merge_env compiler_mainProg_env_7 init_env))) }
        (implode [])
        (Mat (Ident («namespace».Short (implode [])))
          [(Pcon none [Pvar (implode (lit "id")), Pvar (implode (lit "st")), Pvar (implode (lit "decs"))],
              Let (some (implode (lit " v0")))
                (Con none
                  [Ident («namespace».Short (implode (lit "st"))), Ident («namespace».Short (implode (lit "decs")))])
                (Let (some (implode (lit " v1")))
                  (Con none
                    [Ident («namespace».Short (implode (lit "id"))), Ident («namespace».Short (implode (lit " v0")))])
                  (Let (some (implode (lit " v2")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "compiler_for_eval"))),
                            Ident («namespace».Short (implode (lit "host")))],
                        Ident («namespace».Short (implode (lit " v1")))])
                    (Mat (Ident («namespace».Short (implode (lit " v2"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Let (some (implode (lit " v3"))) (Con (some («namespace».Short (implode (lit "Bind")))) [])
                            (Raise (Ident («namespace».Short (implode (lit " v3")))))),
                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                            [Pcon none
                                [Pvar (implode (lit "st2")),
                                  Pcon none [Pvar (implode (lit "bs")), Pvar (implode (lit "ws"))]]],
                          Con none
                            [Ident («namespace».Short (implode (lit "st2"))),
                              Ident («namespace».Short (implode (lit "bs"))),
                              Ident («namespace».Short (implode (lit "ws")))])]))))]) := by
  replayed_by_kernel

/- HOL4: (nsLookup (merge_env compiler_mainProg_env_7 init_env).v (Short «compiler_for_eval») = SOME compiler_mainprog_compiler_for_eval_v ∧
   nsLookup (merge_env compiler_mainProg_env_7 init_env).c (Short «None») = SOME (0,TypeStamp «None» 2 0) ∧
   nsLookup (merge_env compiler_mainProg_env_7 init_env).c (Short «Some») = SOME (1,TypeStamp «Some» 2 1) ∧
   nsLookup (merge_env compiler_mainProg_env_7 init_env).c (Short «Bind») = SOME (0,ExnStamp 0)) ∧
  nsLookup_Short (merge_env compiler_mainProg_env_7 init_env).v «compiler_for_eval» = SOME compiler_mainprog_compiler_for_eval_v ∧
  nsLookup_Short (merge_env compiler_mainProg_env_7 init_env).c «None» = SOME (0,TypeStamp «None» 2 0) ∧
  nsLookup_Short (merge_env compiler_mainProg_env_7 init_env).c «Some» = SOME (1,TypeStamp «Some» 2 1) ∧
  nsLookup_Short (merge_env compiler_mainProg_env_7 init_env).c «Bind» = SOME (0,ExnStamp 0) -/
theorem cl_env_lookups :
    («namespace».nsLookup (sem_env.v (merge_env compiler_mainProg_env_7 init_env))
            («namespace».Short (implode (lit "compiler_for_eval"))) =
          some compiler_mainprog_compiler_for_eval_v ∧
        «namespace».nsLookup (sem_env.c (merge_env compiler_mainProg_env_7 init_env))
              («namespace».Short (implode (lit "None"))) =
            some (0, TypeStamp (implode (lit "None")) 2 0) ∧
          «namespace».nsLookup (sem_env.c (merge_env compiler_mainProg_env_7 init_env))
                («namespace».Short (implode (lit "Some"))) =
              some (1, TypeStamp (implode (lit "Some")) 2 1) ∧
            «namespace».nsLookup (sem_env.c (merge_env compiler_mainProg_env_7 init_env))
                («namespace».Short (implode (lit "Bind"))) =
              some (0, ExnStamp 0)) ∧
      nsLookup_Short (sem_env.v (merge_env compiler_mainProg_env_7 init_env)) (implode (lit "compiler_for_eval")) =
          some compiler_mainprog_compiler_for_eval_v ∧
        nsLookup_Short (sem_env.c (merge_env compiler_mainProg_env_7 init_env)) (implode (lit "None")) =
            some (0, TypeStamp (implode (lit "None")) 2 0) ∧
          nsLookup_Short (sem_env.c (merge_env compiler_mainProg_env_7 init_env)) (implode (lit "Some")) =
              some (1, TypeStamp (implode (lit "Some")) 2 1) ∧
            nsLookup_Short (sem_env.c (merge_env compiler_mainProg_env_7 init_env)) (implode (lit "Bind")) =
              some (0, ExnStamp 0) := by
  replayed

/- HOL4: COMPILER_MAINPROG_COMPILER_HOST_TYPE host host_v ⇒
  compiler_closure (compiler_inst (host_config host)) (v_fun_abs decs_allowed (LIST_v DEC_v)) (BACKEND_CONFIG_v cfg0)
    (compiler_fun_cl host_v) (:'ffi) -/
theorem compiler_fun_cl_closure {ffi : Type} [Nonempty ffi] (host : compiler_host) (host_v : v) (cfg0 : config) :
    COMPILER_MAINPROG_COMPILER_HOST_TYPE host host_v →
      compiler_closure (compiler_inst (host_config host)) (v_fun_abs decs_allowed (LIST_v DEC_v)) (BACKEND_CONFIG_v cfg0)
        (compiler_fun_cl host_v) (itself.the_value : itself ffi) := by
  replayed

end compiler_replProof
