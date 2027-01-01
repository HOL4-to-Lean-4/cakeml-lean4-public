import CakeML.Compiler.Bootstrap.Translation.Proofs.MainFlags
import CakeML.Compiler.Bootstrap.Translation.Proofs.CompilerCommonProgThms5
import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Basis.BasisProg
import CakeML.Basis.TextIOProof
import CakeML.Basis.CommandLineProof
import CakeML.Basis.StringProgSaved
import CakeML.Aux.M7PartC.Heap

noncomputable section
open Classical
set_option linter.unusedVariables false

/-! The specification of the compiler's main program for x64 and ARMv8. Proved by AI from milestone 16's facts about the functions that it calls. -/
namespace MainFacts
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open HOL
open compiler_mainProg
open CommandLineProof (COMMANDLINE)
open TextIOProof (STDIO get_stdin stdin_content)
open arm8_config (arm8_backend_config)
open arm8_target (arm8_config)
open asm (Arch64 arch_width asm_config)
open backend (config)
open backend_common (upper_n2w)
open cfApp (app)
open cfFFIType (ffi)
open cfHeapsBase (POSTv ffi_result heap_part res)
open compiler (full_compile)
open compiler_common (find_str parse_target)
open export_arm8 (arm8_export)
open fsFFI (IO_fs)
open misc (app_list)
open ml_translator (UNIT_TYPE)
open mlstring (implode mlstring)
open semanticPrimitives (Conv stamp v ws_to_chars)
open set_sep (STAR)

open from_wordProg (compiler_common_has_help_flag_v_thm compiler_common_has_version_flag_v_thm)
open compiler_commonProg (compiler_help_string_v_thm compiler_current_build_info_str_v_thm compiler_compile_main_v_thm compiler_commonprog_nonzero_exit_code_for_error_msg_v_thm)

section Proof
open mlstring ast «namespace» semanticPrimitives evaluate evaluateProps ml_prog
open cfHeapsBase cfStore cfApp cfNormalise cf set_sep Aux.M5PartD Aux.M7PartC
open ml_translator hiding Eq And

variable {φ : Type} {p : ffi_proj φ}

theorem frameGC {f x : v} {xs : List v} {H H1 H2 : hprop} {R R' : v → hprop}
    (h : app p f (x :: xs) H1 (POSTv R)) (hp : SEP_IMP H (STAR H1 H2))
    (hq : ∀ u, SEP_IMP (STAR (R u) H2) (STAR (R' u) GC)) :
    app p f (x :: xs) H (POSTv R') := by
  refine app_wgframe p _ _ _ _ _ _ _ h hp ?_
  intro r s hs
  cases r with
  | Val u => exact hq u s hs
  | _ =>
    obtain ⟨_, _, _, ⟨_, hf⟩, _⟩ := hs
    exact hf.elim

theorem noGC {H : hprop} : SEP_IMP H (STAR H GC) :=
  fun s hs => ⟨s, EMPTY, (SPLIT_emp2 _ _).mpr rfl, hs, ⟨emp, rfl⟩⟩

theorem hIfF {env : sem_env v} {n : mlstring} {a b : exp} {H : hprop} {Q : res → hprop} {c : Prop} {u : v}
    (hn : exp2v env (Var (Short n)) = some u) (hu : BOOL c u) (hc : ¬c)
    (h : htriple_valid p b env H Q) : htriple_valid p (If (Var (Short n)) a b) env H Q := by
  refine validOfEval ?_ h
  intro s
  have hb : u = Boolv False := by
    rw [hu, BOOL_v, eq_false hc]
  have ne : Boolv False ≠ Boolv True := by
    intro e
    simp [Boolv] at e
  rw [evaluate, (fix_clock_evaluate _ _ _ []).1, exp2v_evaluate _ _ _ _ hn]
  show (match hi : do_if u a b with
    | none => (s, Rerr (Rabort Rtype_error))
    | some e => evaluate s env [e]) = evaluate s env [b]
  have e : do_if u a b = some b := by simp [do_if, hb, ne]
  split <;> rename_i h' <;> rw [e] at h' <;> cases h'
  rfl

theorem hIfT {env : sem_env v} {n : mlstring} {a b : exp} {H : hprop} {Q : res → hprop} {c : Prop} {u : v}
    (hn : exp2v env (Var (Short n)) = some u) (hu : BOOL c u) (hc : c)
    (h : htriple_valid p a env H Q) : htriple_valid p (If (Var (Short n)) a b) env H Q := by
  refine validOfEval ?_ h
  intro s
  have hb : u = Boolv True := by
    rw [hu, BOOL_v, eq_true hc]
  have e : do_if u a b = some a := by simp [do_if, hb]
  rw [evaluate, (fix_clock_evaluate _ _ _ []).1, exp2v_evaluate _ _ _ _ hn]
  show (match hi : do_if u a b with
    | none => (s, Rerr (Rabort Rtype_error))
    | some e => evaluate s env [e]) = evaluate s env [a]
  split <;> rename_i h' <;> rw [e] at h' <;> cases h'
  rfl

theorem hPre {env : sem_env v} {a : exp} {H H' : hprop} {Q : res → hprop}
    (hp : SEP_IMP H H') (h : htriple_valid p a env H' Q) : htriple_valid p a env H Q :=
  fun s i k hs hi => h s i k hs (hp i hi)

theorem hFact {env : sem_env v} {a : exp} {H : hprop} {Q : res → hprop} {b : Prop}
    (hp : ∀ s, H s → b) (h : b → htriple_valid p a env H Q) : htriple_valid p a env H Q :=
  fun s i k hs hi => h (hp i hi) s i k hs hi

theorem condElim {b : Prop} {X : hprop} : ∀ s, STAR (set_sep.cond b) X s → b ∧ X s := by
  rintro s ⟨i, j, e, ⟨he, hb⟩, hx⟩
  have : j = s := e.1.symm ▸ by
    rw [he]; funext z; simp [UNION, EMPTY]
  exact ⟨hb, this ▸ hx⟩

theorem toGC {X Y : hprop} : SEP_IMP (STAR X Y) (STAR X GC) := by
  rintro s ⟨i, j, e, hx, hy⟩
  exact ⟨i, j, e, hx, ⟨Y, hy⟩⟩

theorem stdinEq (fs : IO_fs) (ll : llist Nat) (text : List char) (h : stdin_content fs = some text)
    (wf : fsFFIProps.wfFS { fs with numchars := ll }) : get_stdin fs = text := by
  unfold TextIOProof.stdin_content at h
  split at h
  · rename_i d
    obtain ⟨_, n, o, a, z⟩ := wf.1 0 (by
      change ((alist_to_fmap fs.infds).look 0).isSome = true
      rw [Aux.M7PartA.fmapLookup, d]; rfl)
    change ALOOKUP fs.infds 0 = _ at a
    rw [d] at a
    cases a
    change ((alist_to_fmap fs.inode_tbl).look _).isSome = true at z
    rw [Aux.M7PartA.fmapLookup] at z
    have hs : TextIOProof.stdin fs text 0 := by
      refine ⟨d, ?_⟩
      cases c : ALOOKUP fs.inode_tbl (fsFFI.inode.UStream (mlit "stdin")) with
      | none => simp [c] at z
      | some w => simp [c, THE] at h; rw [h]
    rw [TextIOProof.stdin_get_stdin fs text 0 hs]
    rfl
  · contradiction

theorem main_host_spec {ffi : Type} [Nonempty ffi] (host : compiler_host) (host_v : v) (cl : List mlstring) (fs : IO_fs) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    COMPILER_MAINPROG_COMPILER_HOST_TYPE host host_v ∧ ¬has_repl_flag (TL cl) ∧ IS_SOME (stdin_content fs) →
      app p main_host_v [Conv none [host_v, Conv none []]] (STAR (STDIO fs) (COMMANDLINE cl))
        (POSTv fun uv =>
          STAR (STAR (set_sep.cond (UNIT_TYPE () uv)) (STDIO (full_compile_host host (TL cl) (get_stdin fs) fs)))
            (COMMANDLINE cl)) := by
  rintro ⟨hhost, hrepl, hsome⟩
  obtain ⟨text, htext⟩ : ∃ text, stdin_content fs = some text := by
    cases h : stdin_content fs with
    | none => rw [h] at hsome; cases hsome
    | some t => exact ⟨t, rfl⟩
  unfold main_host_v
  refine Aux.M7PartA.appIntro (b := get_stdin fs = text) ?_ ?_
  · rintro s ⟨i, j, _, ⟨a, b, _, ⟨ll, c, d, _, _, _, hw⟩, _⟩, _⟩
    exact stdinEq fs ll text htext hw
  intro hget
  apply hRec
  refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
  -- v0 = ()
  refine hBind (hPure (Eval_Val_UNIT _)) ?_
  intro u0 hu0
  -- cl
  refine hThen (P := LIST_TYPE STRING_TYPE (TL cl)) (J := STAR (STDIO fs) (COMMANDLINE cl))
    (hCall1 (f := CommandLineProg.CommandLine_arguments_v) ((longLookup _ _ _).trans rfl) ((lookup _ _).trans rfl)
      (frameGC (H2 := STDIO fs)
        (CommandLineProof.CommandLine_arguments_spec p cl () u0 hu0) ?_ ?_)) ?_
  · rw [Aux.M5PartB.starComm]; exact fun _ h => h
  · intro u s h
    apply noGC
    rwa [Aux.M5PartB.starAssoc, Aux.M5PartB.starComm (COMMANDLINE cl)] at h
  intro clv hclv
  -- repl flag
  refine hBind (hPure (call (compiler_mainprog_has_repl_flag_v_thm (TL cl)) rfl (variableEval hclv rfl))) ?_
  intro u1 hu1
  refine hIfF ((lookup _ _).trans rfl) hu1 hrepl ?_
  -- help flag
  refine hBind (hPure (call (compiler_common_has_help_flag_v_thm (TL cl)) rfl (variableEval hclv rfl))) ?_
  intro u3 hu3
  by_cases hhelp : compiler_common.has_help_flag (TL cl)
  · refine hIfT ((lookup _ _).trans rfl) hu3 hhelp ?_
    have hF : full_compile_host host (TL cl) (get_stdin fs) fs =
        TextIOProof.add_stdo 1 (HOL.lit "stdout") fs compiler.help_string := by
      unfold full_compile_host; rw [if_pos hhelp]
    rw [hF]
    exact hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
      (frameGC (H2 := COMMANDLINE cl)
        (TextIOProof.print_spec p fs _ _ compiler_help_string_v_thm) (fun _ h => h) (fun _ => noGC))
  refine hIfF ((lookup _ _).trans rfl) hu3 hhelp ?_
  -- version flag
  refine hBind (hPure (call (compiler_common_has_version_flag_v_thm (TL cl)) rfl (variableEval hclv rfl))) ?_
  intro u4 hu4
  by_cases hver : compiler_common.has_version_flag (TL cl)
  · refine hIfT ((lookup _ _).trans rfl) hu4 hver ?_
    have hF : full_compile_host host (TL cl) (get_stdin fs) fs =
        TextIOProof.add_stdo 1 (HOL.lit "stdout") fs compiler.current_build_info_str := by
      unfold full_compile_host; rw [if_neg hhelp, if_pos hver]
    rw [hF]
    exact hCall1 ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
      (frameGC (H2 := COMMANDLINE cl)
        (TextIOProof.print_spec p fs _ _ compiler_current_build_info_str_v_thm) (fun _ h => h) (fun _ => noGC))
  refine hIfF ((lookup _ _).trans rfl) hu4 hver ?_
  obtain ⟨out, err, hcm⟩ : ∃ out err, compiler.compile_main (host_args host (TL cl)) text = (out, err) :=
    ⟨_, _, rfl⟩
  have hF : full_compile_host host (TL cl) (get_stdin fs) fs =
      TextIOProof.add_stdo 2 (HOL.lit "stderr")
        (TextIOProof.add_stdo 1 (HOL.lit "stdout") (fsFFIProps.fastForwardFD fs 0)
          (mlstring.concat (misc.append out))) err := by
    unfold full_compile_host; rw [if_neg hhelp, if_neg hver, hget, hcm]
  rw [hF]
  -- openStdIn
  refine hBind (hPure (Eval_Val_UNIT _)) ?_
  intro u6 hu6
  refine hLet (hCall1 (f := TextIOProg.TextIO_openStdIn_v) ((longLookup _ _ _).trans rfl) ((lookup _ _).trans rfl)
    (frameGC (H2 := COMMANDLINE cl)
      (TextIOProof.openStdIn_spec_str p fs text u6 ⟨htext, hu6⟩) (fun _ h => h) (fun _ => noGC))) ?_
  intro is
  -- inputAll
  refine hLet (hCall1 (f := TextIOProg.TextIO_inputAll_v) ((longLookup _ _ _).trans rfl) ((lookup _ _).trans rfl)
    (frameGC (H2 := COMMANDLINE cl)
      (TextIOProof.inputAll_spec p is fs 0 text) (fun _ h => h) (fun _ => noGC))) ?_
  intro u8
  refine hFact (b := STRING_TYPE (implode text) u8) ?_ ?_
  · rintro s ⟨i, j, _, ⟨a, b, _, ⟨c, d, _, hc8, _⟩, _⟩, _⟩
    exact hc8.2
  intro hu8
  -- explode, host_args, compile_main
  refine hBind (hPure (Eval_Arrow STRING_TYPE (LIST_TYPE CHAR) mlstring.explode _ _ _ (implode text)
    (longEval StringProg.string_explode_v_thm rfl) (variableEval hu8 rfl))) ?_
  intro u9 hu9
  refine hBind (hPure (Eval_Arrow (LIST_TYPE STRING_TYPE) (LIST_TYPE STRING_TYPE) (host_args host) _ _ _ (TL cl)
    (Eval_Arrow _ _ host_args _ _ _ host (variableEval compiler_mainprog_host_args_v_thm rfl)
      (variableEval hhost rfl)) (variableEval hclv rfl))) ?_
  intro u5 hu5
  refine hBind (hPure (Eval_Arrow (LIST_TYPE CHAR) (PAIR_TYPE (std_prelude.APP_LIST_TYPE STRING_TYPE) STRING_TYPE)
    (compiler.compile_main (host_args host (TL cl))) _ _ _ text
    (Eval_Arrow _ _ compiler.compile_main _ _ _ (host_args host (TL cl))
      (variableEval compiler_compile_main_v_thm rfl) (variableEval hu5 rfl))
    (variableEval (show LIST_TYPE CHAR text u9 by simpa [mlstring.explode_implode] using hu9) rfl))) ?_
  intro u10 hu10
  rw [hcm] at hu10
  obtain ⟨cv, ev, rfl, hc, he⟩ := hu10
  refine hMatch rfl (fun _ => rfl) (fun _ => rfl) ?_
  -- print_app_list
  refine hLet (hCall1 (f := basisProg.print_app_list_v) ((lookup _ _).trans rfl) ((lookup _ _).trans rfl)
    (frameGC (R' := fun u => STAR (STAR (set_sep.cond (UNIT_TYPE () u))
        (STDIO (TextIOProof.add_stdo 1 (HOL.lit "stdout") (fsFFIProps.fastForwardFD fs 0)
          (mlstring.concat (misc.append out))))) (COMMANDLINE cl))
      (H2 := STAR (TextIOProof.INSTREAM_STR 0 is [] (fsFFIProps.fastForwardFD fs 0)) (COMMANDLINE cl))
      (basisProg.print_app_list_spec p (fsFFIProps.fastForwardFD fs 0) out cv () hc) ?_ ?_)) ?_
  · intro s h
    obtain ⟨i, j, e, h1, h2⟩ := h
    rw [Aux.M5PartB.starAssoc] at h1
    have h3 : STAR (STAR (TextIOProof.INSTREAM_STR 0 is [] (fsFFIProps.fastForwardFD fs 0))
        (STDIO (fsFFIProps.fastForwardFD fs 0))) (COMMANDLINE cl) s := ⟨i, j, e, (condElim _ h1).2, h2⟩
    rwa [Aux.M5PartB.starComm (TextIOProof.INSTREAM_STR _ _ _ _), Aux.M5PartB.starAssoc] at h3
  · intro u s h
    apply toGC (Y := TextIOProof.INSTREAM_STR 0 is [] (fsFFIProps.fastForwardFD fs 0))
    rwa [Aux.M5PartB.starComm (TextIOProof.INSTREAM_STR _ _ _ _), ← Aux.M5PartB.starAssoc] at h
  intro u11
  refine hPre (H' := STAR (STDIO (TextIOProof.add_stdo 1 (HOL.lit "stdout") (fsFFIProps.fastForwardFD fs 0)
    (mlstring.concat (misc.append out)))) (COMMANDLINE cl)) ?_ ?_
  · intro s h
    rw [Aux.M5PartB.starAssoc] at h
    exact (condElim _ h).2
  -- stderr
  refine hLet (hCall (args := [_, _]) (f := TextIOProg.TextIO_output_v) (vs := [TextIOProg.stderr_v, ev])
    ((longLookup _ _ _).trans rfl) ?_
    (frameGC (H2 := COMMANDLINE cl)
      (TextIOProof.output_stderr_spec p _ ev err _ ⟨he, rfl⟩) (fun _ h => h) (fun _ => noGC))) ?_
  · have h1 : ∀ (env : sem_env v) (m n : mlstring) (w : v), longName env.v m n = some w →
        exp2v env (Var (Long m (Short n))) = some w := fun env m n w h => (longLookup _ _ _).trans h
    have h2 : ∀ (env : sem_env v) (n : mlstring) (w : v), getName env.v n = some w →
        exp2v env (Var (Short n)) = some w := fun env n w h => (lookup _ _).trans h
    simp only [exp2v_list]
    rw [h1 _ _ _ TextIOProg.stderr_v rfl, h2 _ _ ev rfl]
    rfl
  intro u12
  refine hPre (H' := STAR (STDIO (TextIOProof.add_stdo 2 (HOL.lit "stderr")
    (TextIOProof.add_stdo 1 (HOL.lit "stdout") (fsFFIProps.fastForwardFD fs 0)
      (mlstring.concat (misc.append out))) err)) (COMMANDLINE cl)) ?_ ?_
  · intro s h
    rw [Aux.M5PartB.starAssoc] at h
    exact (condElim _ h).2
  simp only [Aux.M5PartB.starAssoc]
  exact hPure (call (compiler_commonprog_nonzero_exit_code_for_error_msg_v_thm err) rfl (variableEval he rfl))

end Proof
end MainFacts
