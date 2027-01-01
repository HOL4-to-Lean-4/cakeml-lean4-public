import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplInitDefs
import CakeML.Translator.MlProg
import CakeML.Compiler.Repl.ReplTypes
import CakeML.Basis.BasisFfi
import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Compiler.Repl.ReplInputRepresentation
import CakeML.Basis.CommandLineProg
import CakeML.Basis.CommandLineProof
import CakeML.Basis.TextIOProof
import CakeML.Semantics.Ast
import CakeML.Characteristic.CfApp
import CakeML.Characteristic.CfFFIType
import CakeML.Characteristic.CfHeapsBase
import CakeML.Characteristic.CfStore
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.FsFFI
import CakeML.Basis.FsFFIProps
import CakeML.Compiler.Inference.Infer
import CakeML.Translator.MlTranslator
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Repl.ReplInputInit
import CakeML.Compiler.Repl.ReplInputMetadata
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.TypeSystem
import CakeML.Replay.ReplProofsAll
import CakeML.Replay.ReplayedByKernel

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_init
set_option autoImplicit false
open HOL
open CommandLineProg (CommandLine_arguments_v)
open CommandLineProof (COMMANDLINE wfcl)
open TextIOProof (STDIO)
open ast (StrLit dec exp)
open basis_ffi (basis_ffi basis_proj1 basis_proj2)
open cfApp (app evaluate_ck)
open cfFFIType (ffi)
open cfHeapsBase (POSTv SPLIT3 STARPOST ffi_result heap_part res)
open cfStore (parts_ok st2heap)
open evaluate (evaluate evaluate_decs)
open ffi (ffi_state ffiname oracle_result)
open fsFFI (IO_fs file_content inode mode)
open fsFFIProps (STD_streams wfFS)
open infer (inf_env)
open ml_prog (Prog init_env init_state merge_env prog_syntax_ok)
open ml_translator (CHAR LIST_TYPE STRING_TYPE)
open mlstring (implode mlstring)
open repl_init_types (repl_prog_env repl_prog_types)
open repl_inputInit (input_repl_state)
open repl_inputMetadata (repl_input_catalogue repl_input_slots)
open repl_inputRepresentation (repl_rs)
open repl_moduleProg (Repl_charsFrom_v repl_moduleProg_env_24 repl_prog)
open repl_types (repl_types simple_type)
open semanticPrimitives (Conv Litv Rabort Rerr Rtimeout_error Rval abort combine_dec_result do_opapp error_result extend_dec_env result sem_env source_eval_state stamp state store_v v)
open set_sep (SPLIT STAR)
open typeSystem (t)

/- HOL4: repl_prog_st ext cl fs = input_repl_state (basis_ffi ext cl fs) -/
theorem repl_prog_st_input (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) :
    repl_prog_st ext cl fs = input_repl_state (basis_ffi ext cl fs) := by
  replayed

/- HOL4: $+++ = merge_env -/
theorem merge_env_intro : extend_dec_env = merge_env := by
  replayed

/- HOL4: repl_init_env = repl_prog_env -/
theorem repl_init_env_input : merge_env repl_moduleProg_env_24 init_env = repl_prog_env := by
  replayed

/- HOL4: ∀xs ys st env.
    evaluate_decs st env (xs ++ ys) =
    case evaluate_decs st env xs of
      (st1,Rval env1) => (case evaluate_decs st1 (env1 +++ env) ys of (st2,r) => (st2,combine_dec_result env1 r))
    | (st1,Rerr e) => (st1,Rerr e) -/
theorem evaluate_decs_append {α : Type} [Nonempty α] (xs : List dec) (ys : List dec) (st : state α) (env : sem_env v) :
    evaluate_decs st env (APPEND xs ys) =
      match evaluate_decs st env xs with
      | (st1, v1) =>
        match v1 with
        | .Rval env1 =>
          (match evaluate_decs st1 (extend_dec_env env1 env) ys with
          | (st2, r) => (st2, combine_dec_result env1 r))
        | .Rerr e => (st1, Rerr e) := by
  replayed_by_kernel

/- HOL4: app p f xs P Q ⇒ ∀H. app p f xs (P * H) (Q *+ H) -/
theorem app_frame {α : Type} [Nonempty α] (p : (α → fmap mlstring ffi) ×
  List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) (f : v) (xs : List v) (P : (heap_part → Prop) → Prop) (Q : res → (heap_part → Prop) → Prop) :
    app p f xs P Q → ∀ (H : (heap_part → Prop) → Prop), app p f xs (STAR P H) (STARPOST Q H) := by
  replayed

/- HOL4: app p f xs P ($POSTv Q) ⇒ ∀H. app p f xs (P * H) (POSTv v. Q v * H) -/
theorem app_frame_POSTv {α : Type} [Nonempty α] (p : (α → fmap mlstring ffi) ×
  List (List mlstring × (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → ffi → Option (ffi_result ffi)))) (f : v) (xs : List v) (P : (heap_part → Prop) → Prop) (Q : v → (heap_part → Prop) → Prop) :
    app p f xs P (POSTv Q) → ∀ (H : (heap_part → Prop) → Prop), app p f xs (STAR P H) (POSTv fun v => STAR (Q v) H) := by
  replayed

/- HOL4: SPLIT (st2heap (basis_proj1,basis_proj2) st) (h_i,h_k) ⇒
  (COMMANDLINE cl * STDIO fs) h_i ⇒
  ∃env exp h_f h_g v ck st'.
    SPLIT3 (st2heap (basis_proj1,basis_proj2) st') (h_f,h_k,h_g) ∧ do_opapp [CommandLine_arguments_v; Conv NONE []] = SOME (env,exp) ∧
    LIST_TYPE STRING_TYPE (TL cl) v ∧ (COMMANDLINE cl * STDIO fs) h_f ∧ ... ... env [exp] = (st',Rval [... ]) ∧ st'.next_type_stamp = st.next_type_stamp ∧
    st'.next_exn_stamp = st.next_exn_stamp -/
theorem CommandLine_arguments_lemma (st : state (List mlstring × IO_fs)) (h_i : heap_part → Prop) (h_k : heap_part → Prop) (cl : List mlstring) (fs : IO_fs) :
    SPLIT (st2heap (basis_proj1, basis_proj2) st) (h_i, h_k) →
      STAR (COMMANDLINE cl) (STDIO fs) h_i →
        ∃ env exp h_f h_g v ck st',
          SPLIT3 (st2heap (basis_proj1, basis_proj2) st') (h_f, h_k, h_g) ∧
            do_opapp [CommandLine_arguments_v, Conv none []] = some (env, exp) ∧
              LIST_TYPE STRING_TYPE (TL cl) v ∧
                STAR (COMMANDLINE cl) (STDIO fs) h_f ∧
                  evaluate_ck ck st env [exp] = (st', Rval [v]) ∧
                    state.next_type_stamp st' = state.next_type_stamp st ∧
                      state.next_exn_stamp st' = state.next_exn_stamp st := by
  replayed

/- HOL4: file_content fs «config_enc_str.txt» = SOME content ∧ hasFreeFD fs ∧ SPLIT (st2heap (basis_proj1,basis_proj2) st) (h_i,h_k) ∧ (COMMANDLINE cl * STDIO fs) h_i ⇒
  ∃env exp h_f h_g v ck st'.
    SPLIT3 (st2heap (basis_proj1,basis_proj2) st') (h_f,h_k,h_g) ∧ do_opapp [Repl_charsFrom_v; Litv (StrLit «config_enc_str.txt»)] = SOME (env,exp) ∧
    LIST_TYPE CHAR content v ∧ (COMMANDLINE cl * STDIO fs) h_f ∧ ... ... st env [exp] = (st',Rval [v]) ∧ st'.next_type_stamp = st.next_type_stamp ∧
    st'.next_exn_stamp = st.next_exn_stamp -/
theorem Repl_charsFrom_lemma (fs : IO_fs) (content : List char) (st : state (List mlstring × IO_fs)) (h_i : heap_part → Prop) (h_k : heap_part → Prop) (cl : List mlstring) :
    file_content fs (implode (lit "config_enc_str.txt")) = some content ∧
        CARD (LIST_TO_SET (MAP Prod.fst (IO_fs.infds fs))) < MIN (IO_fs.maxFD fs) (256 ^ 8) ∧
          SPLIT (st2heap (basis_proj1, basis_proj2) st) (h_i, h_k) ∧ STAR (COMMANDLINE cl) (STDIO fs) h_i →
      ∃ env exp h_f h_g v ck st',
        SPLIT3 (st2heap (basis_proj1, basis_proj2) st') (h_f, h_k, h_g) ∧
          do_opapp [Repl_charsFrom_v, Litv (StrLit (implode (lit "config_enc_str.txt")))] = some (env, exp) ∧
            LIST_TYPE CHAR content v ∧
              STAR (COMMANDLINE cl) (STDIO fs) h_f ∧
                evaluate_ck ck st env [exp] = (st', Rval [v]) ∧
                  state.next_type_stamp st' = state.next_type_stamp st ∧
                    state.next_exn_stamp st' = state.next_exn_stamp st := by
  replayed

/- HOL4: repl_types catalogue slots T x (types,s,env) ⇒
  ∀k. repl_types catalogue slots T x (types,s with clock := s.clock − k,env) -/
theorem repl_types_clock {α : Type} [Nonempty α] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (x : ffi_state α × List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat) (s : state α) (env : sem_env v) :
    repl_types catalogue slots True x (types, s, env) →
      ∀ (k : Nat), repl_types catalogue slots True x (types, { s with clock := state.clock s - k }, env) := by
  replayed

/- HOL4: repl_types catalogue slots T x (types,s,env) ⇒
  ∀junk. repl_types catalogue slots T x (types,s with refs := s.refs ++ junk,env) -/
theorem repl_types_refs {α : Type} [Nonempty α] (catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop)) (slots : fmap Nat t) (x : ffi_state α × List («namespace».id mlstring mlstring × simple_type × Nat)) (types : inf_env × Nat) (s : state α) (env : sem_env v) :
    repl_types catalogue slots True x (types, s, env) →
      ∀ (junk : List (store_v v)),
        repl_types catalogue slots True x (types, { s with refs := APPEND (state.refs s) junk }, env) := by
  replayed

/- HOL4: <|v := nsEmpty; c := nsEmpty|> +++ env = env -/
theorem extend_dec_env_empty (env : sem_env v) :
    extend_dec_env { v := «namespace».nsEmpty, c := «namespace».nsEmpty : sem_env v } env = env := by
  replayed

/- HOL4: parts_ok (basis_ffi ext cls fs) (basis_proj1,basis_proj2) -/
theorem parts_ok_basis_ffi (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cls : List mlstring) (fs : IO_fs) :
    parts_ok (basis_ffi ext cls fs) (basis_proj1, basis_proj2) := by
  replayed

/- HOL4: wfcl cl ∧ wfFS fs ∧ STD_streams fs ∧ (repl_prog_st ext cl fs).refs ≼ st.refs ∧ (repl_prog_st ext cl fs).ffi = st.ffi ⇒
  ∃h_i h_k. SPLIT (st2heap (basis_proj1,basis_proj2) st) (h_i,h_k) ∧ (COMMANDLINE cl * STDIO fs) h_i -/
theorem st2heap_basis (cl : List mlstring) (fs : IO_fs) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (st : state (List mlstring × IO_fs)) :
    wfcl cl ∧
        wfFS fs ∧
          STD_streams fs ∧
            isPREFIX (state.refs (repl_prog_st ext cl fs)) (state.refs st) ∧
              state.ffi (repl_prog_st ext cl fs) = state.ffi st →
      ∃ h_i h_k, SPLIT (st2heap (basis_proj1, basis_proj2) st) (h_i, h_k) ∧ STAR (COMMANDLINE cl) (STDIO fs) h_i := by
  replayed

/- HOL4: Prog init_env
    (init_state (basis_ffi ext cl fs) with
     <|eval_state := SOME (s with env_id_counter := ns); ptr_eq_oracle := po; eval_oracle := eo|>) xs env st ∧
  evaluate_decs
    (init_state (basis_ffi ext cl fs) with <|clock := ck; eval_state := SOME s; ptr_eq_oracle := po; eval_oracle := eo|>)
    init_env (xs ++ ys) = (s1,res) ∧ s.env_id_counter = ns ∧ repl_prog ≼ xs ∧ prog_syntax_ok repl_prog ∧
  (repl_prog_st ext cl fs).refs ≼ st.refs ∧ (repl_prog_st ext cl fs).next_type_stamp ≤ st.next_type_stamp ∧
  (repl_prog_st ext cl fs).next_exn_stamp ≤ st.next_exn_stamp ∧ st.ffi = (repl_prog_st ext cl fs).ffi ∧ wfcl cl ∧
  wfFS fs ∧ STD_streams fs ∧ hasFreeFD fs ∧ file_content fs «config_enc_str.txt» = SOME content ⇒
  res = Rerr (Rabort Rtimeout_error) ∨
  ∃ck1 r1 env_cl e_cl s_cl res_cl.
    evaluate_decs (st with clock := ck1) (merge_env env init_env) ys = (s1,r1) ∧ combine_dec_result env r1 = res ∧
    repl_types repl_input_catalogue repl_input_slots T (basis_ffi ext cl fs,repl_rs)
      (repl_prog_types,st with <|eval_state := NONE; clock := ck1|>,repl_init_env) ∧
    do_opapp [CommandLine_arguments_v; Conv NONE []] = SOME (env_cl,e_cl) ∧
    evaluate (st with <|eval_state := NONE; clock := ck1 − entry_cost|>) env_cl [e_cl] = (s_cl,res_cl) ∧
    (res_cl ≠ Rerr (Rabort Rtimeout_error) ⇒
     ∃cl_v.
       LIST_TYPE STRING_TYPE (TL cl) cl_v ∧ res_cl = Rval [cl_v] ∧
       ∀ck junk po1. ∃env_pr e_pr res_pr s_pr.
         do_opapp [Repl_charsFrom_v; Litv (StrLit «config_enc_str.txt»)] = SOME (env_pr,e_pr) ∧
         evaluate (s_cl with <|clock := s_cl.clock − (ck + 3); refs := s_cl.refs ++ junk; ptr_eq_oracle := po1|>) env_pr
           [e_pr] = (s_pr,res_pr) ∧
         (res_pr ≠ Rerr (Rabort Rtimeout_error) ⇒
          ∃pr_v.
            res_pr = Rval [pr_v] ∧ LIST_TYPE CHAR content pr_v ∧
            repl_types repl_input_catalogue repl_input_slots T (basis_ffi ext cl fs,repl_rs)
              (repl_prog_types,s_pr,repl_init_env))) -/
theorem repl_types_repl_prog (ns : Nat × Nat × Nat) (s : source_eval_state) (po : Nat → Nat → Prop) (eo : Prop × List ((Nat × Nat) × v) × (Nat × Nat) × v → Prop × (v → List (store_v v) → (Nat → Nat → Prop) → Nat)) (ext : ffiname → List mlstring × IO_fs → List (word (Fin 8)) → List (word (Fin 8)) → oracle_result (List mlstring × IO_fs)) (cl : List mlstring) (fs : IO_fs) (xs : List dec) (env : sem_env v) (st : state (List mlstring × IO_fs)) (ck : Nat) (ys : List dec) (s1 : state (List mlstring × IO_fs)) (res : result (sem_env v) v) (content : List char) (entry_cost : Nat) :
    Prog init_env
          { init_state (basis_ffi ext cl fs) with
            eval_state := some { s with env_id_counter := ns }, ptr_eq_oracle := po,
            eval_oracle := eo }
          xs env st ∧
        evaluate_decs
              { init_state (basis_ffi ext cl fs) with
                clock := ck, eval_state := some s, ptr_eq_oracle := po,
                eval_oracle := eo }
              init_env (APPEND xs ys) =
            (s1, res) ∧
          source_eval_state.env_id_counter s = ns ∧
            isPREFIX repl_prog xs ∧
              prog_syntax_ok repl_prog ∧
                isPREFIX (state.refs (repl_prog_st ext cl fs)) (state.refs st) ∧
                  state.next_type_stamp (repl_prog_st ext cl fs) ≤ state.next_type_stamp st ∧
                    state.next_exn_stamp (repl_prog_st ext cl fs) ≤ state.next_exn_stamp st ∧
                      state.ffi st = state.ffi (repl_prog_st ext cl fs) ∧
                        wfcl cl ∧
                          wfFS fs ∧
                            STD_streams fs ∧
                              CARD (LIST_TO_SET (MAP Prod.fst (IO_fs.infds fs))) < MIN (IO_fs.maxFD fs) (256 ^ 8) ∧
                                file_content fs (implode (lit "config_enc_str.txt")) = some content →
      res = Rerr (Rabort Rtimeout_error) ∨
        ∃ ck1 r1 env_cl e_cl s_cl res_cl,
          evaluate_decs { st with clock := ck1 } (merge_env env init_env) ys = (s1, r1) ∧
            combine_dec_result env r1 = res ∧
              repl_types repl_input_catalogue repl_input_slots True (basis_ffi ext cl fs, repl_rs)
                  (repl_prog_types, { st with clock := ck1, eval_state := none },
                    merge_env repl_moduleProg_env_24 init_env) ∧
                do_opapp [CommandLine_arguments_v, Conv none []] = some (env_cl, e_cl) ∧
                  evaluate { st with clock := ck1 - entry_cost, eval_state := none } env_cl [e_cl] = (s_cl, res_cl) ∧
                    (¬res_cl = Rerr (Rabort Rtimeout_error) →
                      ∃ cl_v,
                        LIST_TYPE STRING_TYPE (TL cl) cl_v ∧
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
                                          LIST_TYPE CHAR content pr_v ∧
                                            repl_types repl_input_catalogue repl_input_slots True
                                              (basis_ffi ext cl fs, repl_rs)
                                              (repl_prog_types, s_pr, merge_env repl_moduleProg_env_24 init_env))) := by
  replayed_by_kernel

end repl_init
