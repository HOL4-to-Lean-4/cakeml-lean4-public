import CakeML.Prelude.M21Library
import CakeML.Hol4.Lists
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Compiler.Parsing.Proofs.ParserProof
import CakeML.Compiler.Proofs.CompilerProofDefs
import CakeML.Compiler.Compiler
import CakeML.Semantics.Semantics
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Semantics.Proofs.TypeSoundInvariants
import CakeML.Compiler.Parsing.Proofs.PegSound
import CakeML.Compiler.Parsing.Proofs.PegComplete
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Compiler.Inference.Proofs.InferComplete
import CakeML.Compiler.Inference.InferProps
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProof
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.Parsing.CmlParse
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Semantics.LexerFun
import CakeML.Misc.Misc
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.StackToLab
import CakeML.Semantics.Tokens
import CakeML.Semantics.TypeSystem
import CakeML.Compiler.Inference.Proofs.TypeDCanon

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compilerProof
open HOL
open asm (asm_config)
open ast (dec)
open backendProof (heap_regs)
open backend_passes (compile_tap)
open cmlParse (parse_prog)
open compiler (compile_error)
open envRel (env_rel)
open ffi (behaviour ffi_state ffiname)
open infer (inf_env infertype_prog init_config start_type_id)
open inferProps (inf_set_tids_ienv)
open lab_to_target (shmem_info_num)
open lexer_fun (lexer_fun)
open misc (app_list)
open ml_monadBase (M_failure M_success exc)
open mlstring (mlstring)
open peg (Failure Success pegresult)
open primTypes (prim_sem_env prim_tenv prim_type_ids)
open semanticPrimitives (sem_env v)
open semantics (CannotParse Execute IllTyped can_type_prog parse semantics semantics_determ semantics_init semantics_prog semantics_t)
open semanticsProps (extend_with_resource_limit extend_with_resource_limit')
open targetSem (installed machine_config machine_sem)
open tokens (token)
open typeSystem (type_env)
open type_dCanon (set_tids_tenv)
open inferSound (infer_d_sound set_ids)
open inferComplete (infer_ds_complete)
open backendProof (compile_correct_no_eval extend_with_resource_limit_MONO)
open semanticsProps (extend_with_resource_limit'_SUBSET semantics_determ_SUBSET_semantics_prog)
open typeSound (semantics_type_sound)
open primSemEnv (prim_sem_env_eq prim_type_sound_invariants)
open infer (extend_dec_ienv infer_ds init_infer_state)
open compiler (parse_cml_input)
open envRel (env_rel_mods)
open namespaceProps (nsAll_alist_to_ns nsLookup_nsEmpty)
open typeSoundInvariants (tenv_ok)
open typeSystem (lookup_var lookup_varE prim_type_nums Tlist)
open «namespace» (nsEmpty nsLookup nsLookupMod)
open Hol4Facts (DISJOINT_SYM)
open Hol4Base (DISJOINT_EMPTY)
open inferProps (inf_set_tids inf_set_tids_subset set_tids set_tids_subset unconvert_t)

/-- The primitive types have the numbers below `start_type_id`. -/
theorem prim_type_ids_eq : prim_type_ids = count start_type_id := by
  funext i
  apply propext
  change i ∈ [6, 1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] ↔ i < 15
  simp
  omega

/-- Checks that primitive types have numbers below `start_type_id`. -/
local macro "prim_nums" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | decide | exact fun _ h => h.elim)

/-- The primitive environment only mentions primitive types. -/
theorem prim_tenv_tids : set_tids_tenv (count start_type_id) prim_tenv := by
  refine ⟨nsAll_alist_to_ns _ _ ?_, nsAll_alist_to_ns _ _ ?_, fun id x h => ?_⟩
  · simp [EVERY, set_tids_subset, set_tids, SUBSET, INSERT, BIGUNION, LIST_TO_SET, count]
    prim_nums
  · simp [EVERY, set_tids_subset, set_tids, Tlist, SUBSET, INSERT, BIGUNION, LIST_TO_SET, count]
    prim_nums
  · cases (nsLookup_nsEmpty id).symm.trans h

/-- The first environment of type inference only mentions primitive types. -/
theorem init_config_tids : inf_set_tids_ienv (count start_type_id) init_config := by
  refine ⟨nsAll_alist_to_ns _ _ ?_, nsAll_alist_to_ns _ _ ?_, fun id x h => ?_⟩
  · simp [EVERY, inf_set_tids_subset, unconvert_t, inf_set_tids, SUBSET, INSERT, BIGUNION, LIST_TO_SET, count]
    prim_nums
  · simp [EVERY, inf_set_tids_subset, unconvert_t, inf_set_tids, Tlist, SUBSET, INSERT, BIGUNION, LIST_TO_SET, count]
    prim_nums
  · cases (nsLookup_nsEmpty id).symm.trans h

/- HOL4: (parse_prog s = Failure y1 y2 ⇒ parse s = NONE) ∧ (parse_prog s = Success x1 a x2 ⇒ parse s = SOME a) -/
theorem parse_prog_correct (s : List (token × location.locs)) (y1 : location.locs) (y2 : List char) (x1 : List (token × location.locs)) (a : List dec) (x2 : Option (location.locs × List char)) :
    (parse_prog s = Failure y1 y2 → parse s = none) ∧ (parse_prog s = Success x1 a x2 → parse s = some a) := by
  constructor <;> intro h
  · exact (parserProof.parse_prog_correct0 s a y1 y2 x1 x2).1 h
  · exact ((parserProof.parse_prog_correct0 s a default default x1 x2).2 h).1

/- HOL4: env_rel st.tenv ienv ∧ st.type_ids = count start_type_id ∧ inf_set_tids_ienv (count start_type_id) ienv ∧
  set_tids_tenv (count start_type_id) st.tenv ⇒
  ∃c' x. infertype_prog ienv p = if can_type_prog st p then M_success c' else M_failure x -/
theorem infertype_prog_correct {α : Type} [Nonempty α] (st : semantics.state α) (ienv : inf_env) (p : List dec) :
    env_rel (semantics.state.tenv st) ienv ∧
        semantics.state.type_ids st = count start_type_id ∧
          inf_set_tids_ienv (count start_type_id) ienv ∧ set_tids_tenv (count start_type_id) (semantics.state.tenv st) →
      ∃ c' x, infertype_prog ienv p = if can_type_prog st p then M_success c' else M_failure x := by
  rintro ⟨hrel, hids, hienv, htenv⟩
  unfold infertype_prog can_type_prog
  rw [hids]
  let st0 := init_infer_state ⟨0, FEMPTY, start_type_id⟩
  cases h : infer_ds ienv p st0 with
  | mk r st1 =>
    cases r with
    | M_success ienv' =>
      obtain ⟨tenv', hty, -⟩ := infer_d_sound.2 p _ ienv st0 st1 ienv' ⟨h, hrel, Nat.le_refl _⟩
      have hdis : DISJOINT (count start_type_id) (set_ids st0.next_id st1.next_id) := by
        funext i
        simp [INTER, EMPTY, set_ids, count, st0, init_infer_state]
        omega
      exact ⟨extend_dec_ienv ienv' ienv, default, (if_pos ⟨_, _, hdis, hty⟩).symm⟩
    | M_failure x =>
      refine ⟨ienv, x, ?_⟩
      rw [if_neg]
      rintro ⟨ids, tenv', hdis, hty⟩
      obtain ⟨_, _, _, _, h', _⟩ := infer_ds_complete _ tenv' p ids ienv st0
        ⟨hty, hrel, hienv, htenv, (DISJOINT_SYM _ _).mp hdis, Nat.le_refl _⟩
      rw [h] at h'
      cases h'

/- HOL4: ∀asm_conf conf p res td. compile_tap asm_conf conf p = (res,td) ⇒ compile asm_conf conf p = res -/
theorem compile_tap_compile (asm_conf : asm_config) (conf : backend.config) (p : List dec) (res : Option (List (word (Fin 8)) × List Nat × backend.config)) (td : app_list mlstring) :
    compile_tap asm_conf conf p = (res, td) → backend.compile asm_conf conf p = res := by
  intro h
  rw [backend_passes.compile_alt, h]

/- HOL4: ∀st cc prelude input mc data_sp cbspace.
    initial_condition st cc mc ⇒
    case FST (compile cc prelude input) of
      M_success (code,data,c) =>
        ∃behaviours source_decs.
          semantics st prelude input = Execute behaviours ∧ parse (lexer_fun input) = SOME source_decs ∧
          ∀ms.
            installed code cbspace data data_sp c.lab_conf.ffi_names (heap_regs cc.backend_config.stack_conf.reg_names) mc c.lab_conf.shmem_extra ms ⇒
            ∃po.
              machine_sem mc st.sem_st.ffi ms ⊆
              extend_with_resource_limit' (is_safe_for_space (:α) st.sem_st.ffi po cc (prelude ++ source_decs) (read_limits cc mc ms))
                (semantics_determ (st.sem_st with ptr_eq_oracle := po) st.sem_env (prelude ++ source_decs))
    | M_failure (ParseError e) => semantics st prelude input = CannotParse
    | M_failure (TypeError e') => semantics st prelude input = IllTyped
    | M_failure AssembleError => T
    | M_failure (ConfigError e'') => T -/
theorem compile_correct_gen_determ {γ β α ffi : Type} [Nonempty γ] [Nonempty β] [Nonempty α] [Nonempty ffi] (st : semantics.state ffi) (cc : compiler.config) (prelude : List dec) (input : List char) (mc : machine_config α β γ) (data_sp : Nat) (cbspace : Nat) :
    initial_condition st cc mc →
      match Prod.fst (compiler.compile cc prelude input) with
      | .M_success v =>
        (match v with
        | (code, v3) =>
          match v3 with
          | (data, c) =>
            ∃ behaviours source_decs,
              semantics st prelude input = Execute behaviours ∧
                parse (lexer_fun input) = some source_decs ∧
                  ∀ (ms : β),
                    installed code cbspace data data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c))
                        (heap_regs
                          (stack_to_lab.recordtype.config.seldef.reg_names
                            (backend.config.stack_conf (compiler.config.backend_config cc))))
                        mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c)) ms →
                      ∃ po,
                        SUBSET (machine_sem mc (semanticPrimitives.state.ffi (semantics.state.sem_st st)) ms)
                          (extend_with_resource_limit'
                            (is_safe_for_space α (semanticPrimitives.state.ffi (semantics.state.sem_st st)) po cc
                              (APPEND prelude source_decs) (read_limits cc mc ms))
                            (semantics_determ { semantics.state.sem_st st with ptr_eq_oracle := po }
                              (semantics.state.sem_env st) (APPEND prelude source_decs))))
      | .M_failure v1 =>
        match v1 with
        | .ParseError _ => semantics st prelude input = CannotParse
        | .TypeError _ => semantics st prelude input = IllTyped
        | _ => True := by
  rintro ⟨hprim, ⟨ctMap, hinv, hfr⟩, hrel, hids, htenv, hienv, h1, h2, h3, h4, h5, hb, hmc, hinit⟩
  simp only [compiler.compile, parse_cml_input, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  -- parsing
  cases hp : parse_prog (lexer_fun input) with
  | Failure l e => simp [semantics, (parse_prog_correct _ _ _ default default none).1 hp]
  | Success rest prog e =>
    have hparse := (parse_prog_correct _ default default _ _ _).2 hp
    -- type inference
    obtain ⟨ienv, err, hinf⟩ := infertype_prog_correct st _ (APPEND prelude prog) ⟨hrel, hids, hienv, htenv⟩
    by_cases hty : can_type_prog st (APPEND prelude prog)
    case neg => simp [hinf, hty, semantics, hparse]
    simp only [hinf, if_pos hty]
    -- the backend
    cases hc : compile_tap cc.asm_config cc.backend_config (APPEND prelude prog) with
    | mk res td =>
      rcases res with _ | ⟨bytes, data, c⟩
      · trivial
      refine ⟨_, prog, by simp only [semantics, hparse]; exact if_pos hty, hparse, fun ms hms => ?_⟩
      have h := compile_correct_no_eval _ _ _ _ _ _ mc cbspace data_sp ms st.sem_st.ffi (compile_tap_compile _ _ _ _ _ hc)
      rw [← hprim] at h
      refine h ⟨?_, hb, hmc, hinit, hms⟩
      -- well-typed programs do not fail
      obtain ⟨ids, tenv', hdis, hds⟩ := hty
      obtain ⟨ht, hg, hct, hrest⟩ := hinv
      refine fun hf => semantics_type_sound _ _ _ _ True ctMap FEMPTY _ _ ids ⟨hf, hds, ht, hg, ⟨?_, hct.2⟩, hrest⟩ rfl
      funext i
      refine propext ⟨fun ⟨hi, hm⟩ => ?_, False.elim⟩
      exact (congrFun hdis i).mp ⟨hfr i hm, hi⟩

/- HOL4: extend_with_resource_limit' (b po) (semantics_determ (s with ptr_eq_oracle := po) env prog) ⊆
  extend_with_resource_limit' (∀po. b po) (semantics_prog s env prog) -/
theorem extend_with_resource_limit'_semantics_prog {α : Type} [Nonempty α] (b : (Nat → Nat → Prop) → Prop) (po : Nat → Nat → Prop) (s : semanticPrimitives.state α) (env : sem_env v) (prog : List dec) :
    SUBSET (extend_with_resource_limit' (b po) (semantics_determ { s with ptr_eq_oracle := po } env prog))
      (extend_with_resource_limit' (∀ (po : Nat → Nat → Prop), b po) (semantics_prog s env prog)) := by
  have hs := semantics_determ_SUBSET_semantics_prog s po env prog
  by_cases h : ∀ po, b po
  · simpa [extend_with_resource_limit', h] using hs
  · simp only [extend_with_resource_limit', if_neg h]
    exact fun x hx => extend_with_resource_limit_MONO _ _ hs _ (extend_with_resource_limit'_SUBSET _ _ _ hx)

/- HOL4: ∀st cc prelude input mc data_sp cbspace.
    initial_condition st cc mc ⇒
    case FST (compile cc prelude input) of
      M_success (code,data,c) =>
        ∃behaviours source_decs.
          semantics st prelude input = Execute behaviours ∧ parse (lexer_fun input) = SOME source_decs ∧
          ∀ms.
            installed code cbspace data data_sp c.lab_conf.ffi_names (heap_regs cc.backend_config.stack_conf.reg_names)
              mc c.lab_conf.shmem_extra ms ⇒
            machine_sem mc st.sem_st.ffi ms ⊆
            extend_with_resource_limit'
              (∀po. is_safe_for_space (:α) st.sem_st.ffi po cc (prelude ++ source_decs) (read_limits cc mc ms))
              (semantics_prog st.sem_st st.sem_env (prelude ++ source_decs))
    | M_failure (ParseError e) => semantics st prelude input = CannotParse
    | M_failure (TypeError e') => semantics st prelude input = IllTyped
    | M_failure AssembleError => T
    | M_failure (ConfigError e'') => T -/
theorem compile_correct_gen {α β γ ffi : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffi] (st : semantics.state ffi) (cc : compiler.config) (prelude : List dec) (input : List char) (mc : machine_config α β γ) (data_sp : Nat) (cbspace : Nat) :
    initial_condition st cc mc →
      match Prod.fst (compiler.compile cc prelude input) with
      | .M_success v =>
        (match v with
        | (code, v3) =>
          match v3 with
          | (data, c) =>
            ∃ behaviours source_decs,
              semantics st prelude input = Execute behaviours ∧
                parse (lexer_fun input) = some source_decs ∧
                  ∀ (ms : β),
                    installed code cbspace data data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c))
                        (heap_regs
                          (stack_to_lab.recordtype.config.seldef.reg_names
                            (backend.config.stack_conf (compiler.config.backend_config cc))))
                        mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c)) ms →
                      SUBSET (machine_sem mc (semanticPrimitives.state.ffi (semantics.state.sem_st st)) ms)
                        (extend_with_resource_limit'
                          (∀ (po : Nat → Nat → Prop),
                            is_safe_for_space α (semanticPrimitives.state.ffi (semantics.state.sem_st st)) po cc
                              (APPEND prelude source_decs) (read_limits cc mc ms))
                          (semantics_prog (semantics.state.sem_st st) (semantics.state.sem_env st)
                            (APPEND prelude source_decs))))
      | .M_failure v1 =>
        match v1 with
        | .ParseError _ => semantics st prelude input = CannotParse
        | .TypeError _ => semantics st prelude input = IllTyped
        | _ => True := by
  intro h
  have h := compile_correct_gen_determ st cc prelude input mc data_sp cbspace h
  revert h
  rcases (compiler.compile cc prelude input).1 with ⟨code, data, c⟩ | e
  · rintro ⟨behaviours, decs, hsem, hparse, h⟩
    refine ⟨behaviours, decs, hsem, hparse, fun ms hms x hx => ?_⟩
    obtain ⟨po, h⟩ := h ms hms
    exact extend_with_resource_limit'_semantics_prog _ po _ _ _ _ (h x hx)
  · exact id

/- HOL4: ∀ffi prelude input cc mc data_sp cbspace.
    config_ok cc mc ⇒
    case FST (compile cc prelude input) of
      M_success (code,data,c) =>
        ∃behaviours source_decs.
          semantics_init ffi prelude input = Execute behaviours ∧ parse (lexer_fun input) = SOME source_decs ∧
          ∀ms.
            installed code cbspace data data_sp c.lab_conf.ffi_names (heap_regs cc.backend_config.stack_conf.reg_names)
              mc c.lab_conf.shmem_extra ms ⇒
            machine_sem mc ffi ms ⊆
            extend_with_resource_limit'
              (∀po. is_safe_for_space (:α) ffi po cc (prelude ++ source_decs) (read_limits cc mc ms))
              (semantics_prog (FST (THE (prim_sem_env ffi))) (SND (THE (prim_sem_env ffi))) (prelude ++ source_decs))
    | M_failure (ParseError e) => semantics_init ffi prelude input = CannotParse
    | M_failure (TypeError e') => semantics_init ffi prelude input = IllTyped
    | M_failure AssembleError => T
    | M_failure (ConfigError e'') => T -/
theorem compile_correct_lemma {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (ffi : ffi_state ffiT) (prelude : List dec) (input : List char) (cc : compiler.config) (mc : machine_config α β γ) (data_sp : Nat) (cbspace : Nat) :
    config_ok cc mc →
      match Prod.fst (compiler.compile cc prelude input) with
      | .M_success v =>
        (match v with
        | (code, v3) =>
          match v3 with
          | (data, c) =>
            ∃ behaviours source_decs,
              semantics_init ffi prelude input = Execute behaviours ∧
                parse (lexer_fun input) = some source_decs ∧
                  ∀ (ms : β),
                    installed code cbspace data data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c))
                        (heap_regs
                          (stack_to_lab.recordtype.config.seldef.reg_names
                            (backend.config.stack_conf (compiler.config.backend_config cc))))
                        mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c)) ms →
                      SUBSET (machine_sem mc ffi ms)
                        (extend_with_resource_limit'
                          (∀ (po : Nat → Nat → Prop),
                            is_safe_for_space α ffi po cc (APPEND prelude source_decs) (read_limits cc mc ms))
                          (semantics_prog (Prod.fst (THE (prim_sem_env ffi))) (Prod.snd (THE (prim_sem_env ffi)))
                            (APPEND prelude source_decs))))
      | .M_failure v1 =>
        match v1 with
        | .ParseError _ => semantics_init ffi prelude input = CannotParse
        | .TypeError _ => semantics_init ffi prelude input = IllTyped
        | _ => True := by
  rintro ⟨hrel, hids, h⟩
  have hffi : (THE (prim_sem_env ffi)).1.ffi = ffi := by rw [prim_sem_env_eq]; rfl
  have hst : prim_type_ids = count start_type_id := prim_type_ids_eq
  have h := compile_correct_gen ⟨prim_tenv, prim_type_ids, (THE (prim_sem_env ffi)).1, (THE (prim_sem_env ffi)).2⟩
    cc prelude input mc data_sp cbspace ⟨by rw [hffi], ?_, hrel, hst, ?_, hst ▸ hids, h⟩
  · simpa only [hffi] using h
  · exact prim_type_sound_invariants ffi _ _ _ ⟨rfl, by simp [DISJOINT_EMPTY]⟩
  · exact prim_tenv_tids

/- HOL4: ∀ffi prelude input cc mc data_sp cbspace code data c c'.
    config_ok cc mc ⇒
    compile cc prelude input = (M_success (code,data,c),c') ⇒
    ∃behaviours source_decs.
      semantics_init ffi prelude input = Execute behaviours ∧ parse (lexer_fun input) = SOME source_decs ∧
      ∀ms.
        (∀po. is_safe_for_space (:α) ffi po cc (prelude ++ source_decs) (read_limits cc mc ms)) ∧
        installed code cbspace data data_sp c.lab_conf.ffi_names (heap_regs cc.backend_config.stack_conf.reg_names) mc
          c.lab_conf.shmem_extra ms ⇒
        machine_sem mc ffi ms ⊆
        semantics_prog (FST (THE (prim_sem_env ffi))) (SND (THE (prim_sem_env ffi))) (prelude ++ source_decs) -/
theorem compile_correct_safe_for_space {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (ffi : ffi_state ffiT) (prelude : List dec) (input : List char) (cc : compiler.config) (mc : machine_config α β γ) (data_sp : Nat) (cbspace : Nat) (code : List (word (Fin 8))) (data : List Nat) (c : backend.config) (c' : app_list mlstring) :
    config_ok cc mc →
      compiler.compile cc prelude input = (M_success (code, data, c), c') →
        ∃ behaviours source_decs,
          semantics_init ffi prelude input = Execute behaviours ∧
            parse (lexer_fun input) = some source_decs ∧
              ∀ (ms : β),
                (∀ (po : Nat → Nat → Prop),
                      is_safe_for_space α ffi po cc (APPEND prelude source_decs) (read_limits cc mc ms)) ∧
                    installed code cbspace data data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c))
                      (heap_regs
                        (stack_to_lab.recordtype.config.seldef.reg_names
                          (backend.config.stack_conf (compiler.config.backend_config cc))))
                      mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c)) ms →
                  SUBSET (machine_sem mc ffi ms)
                    (semantics_prog (Prod.fst (THE (prim_sem_env ffi))) (Prod.snd (THE (prim_sem_env ffi)))
                      (APPEND prelude source_decs)) := by
  intro h hc
  have h := compile_correct_lemma ffi prelude input cc mc data_sp cbspace h
  rw [hc] at h
  obtain ⟨behaviours, decs, hsem, hparse, h⟩ := h
  refine ⟨behaviours, decs, hsem, hparse, fun ms ⟨hsafe, hms⟩ => ?_⟩
  simpa only [extend_with_resource_limit', if_pos hsafe] using h ms hms

/- HOL4: ∀ffi prelude input cc mc data_sp cbspace.
    config_ok cc mc ⇒
    case FST (compile cc prelude input) of
      M_success (code,data,c) =>
        ∃behaviours.
          semantics_init ffi prelude input = Execute behaviours ∧
          ∀ms.
            installed code cbspace data data_sp c.lab_conf.ffi_names (heap_regs cc.backend_config.stack_conf.reg_names)
              mc c.lab_conf.shmem_extra ms ⇒
            machine_sem mc ffi ms ⊆ extend_with_resource_limit behaviours
    | M_failure (ParseError e) => semantics_init ffi prelude input = CannotParse
    | M_failure (TypeError e') => semantics_init ffi prelude input = IllTyped
    | M_failure AssembleError => T
    | M_failure (ConfigError e'') => T -/
theorem compile_correct {α β γ ffiT : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty ffiT] (ffi : ffi_state ffiT) (prelude : List dec) (input : List char) (cc : compiler.config) (mc : machine_config α β γ) (data_sp : Nat) (cbspace : Nat) :
    config_ok cc mc →
      match Prod.fst (compiler.compile cc prelude input) with
      | .M_success v =>
        (match v with
        | (code, v3) =>
          match v3 with
          | (data, c) =>
            ∃ behaviours,
              semantics_init ffi prelude input = Execute behaviours ∧
                ∀ (ms : β),
                  installed code cbspace data data_sp (lab_to_target.config.ffi_names (backend.config.lab_conf c))
                      (heap_regs
                        (stack_to_lab.recordtype.config.seldef.reg_names
                          (backend.config.stack_conf (compiler.config.backend_config cc))))
                      mc (lab_to_target.config.shmem_extra (backend.config.lab_conf c)) ms →
                    SUBSET (machine_sem mc ffi ms) (extend_with_resource_limit behaviours))
      | .M_failure v1 =>
        match v1 with
        | .ParseError _ => semantics_init ffi prelude input = CannotParse
        | .TypeError _ => semantics_init ffi prelude input = IllTyped
        | _ => True := by
  intro h
  have h := compile_correct_lemma ffi prelude input cc mc data_sp cbspace h
  revert h
  rcases (compiler.compile cc prelude input).1 with ⟨code, data, c⟩ | e
  · rintro ⟨behaviours, decs, hsem, hparse, h⟩
    refine ⟨behaviours, hsem, fun ms hms x hx => ?_⟩
    have hx := extend_with_resource_limit'_SUBSET _ _ _ (h ms hms x hx)
    simp only [semantics_init, semantics, hparse] at hsem
    split at hsem <;> cases hsem
    exact hx
  · exact id

/- HOL4: env_rel prim_tenv init_config ∧ inf_set_tids_ienv prim_type_ids init_config -/
theorem type_config_ok : env_rel prim_tenv init_config ∧ inf_set_tids_ienv prim_type_ids init_config := by
  have hok : tenv_ok prim_tenv := primSemEnv.Aux.prim_tenv_ok
  have hmods : env_rel_mods init_config prim_tenv := by
    refine ⟨fun path => ?_, fun mn i => iff_of_true (nsLookup_nsEmpty _) (nsLookup_nsEmpty _)⟩
    cases path <;> simp [init_config, prim_tenv, nsEmpty, nsLookupMod, ALOOKUP]
  refine ⟨⟨⟨?_, hok.2⟩, hok, hmods.1, ⟨rfl, rfl, hmods, ?_⟩, ⟨rfl, rfl, hmods, ?_⟩⟩,
    prim_type_ids_eq ▸ init_config_tids⟩
  · intro id x h; cases (nsLookup_nsEmpty id).symm.trans h
  · intro id x h; cases (nsLookup_nsEmpty id).symm.trans h
  · intro id tvs t h
    have h : nsLookup prim_tenv.v id = some (tvs, t) := by cases id <;> simpa [lookup_var, lookup_varE] using h
    cases (nsLookup_nsEmpty id).symm.trans h

end compilerProof
