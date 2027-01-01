import CakeML.Compiler.Bootstrap.Translation.CompilerMainProgDefs
import CakeML.Compiler.Bootstrap.Translation.Proofs.MainHostSpec

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace compiler_mainProg
set_option autoImplicit false
open HOL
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

/- HOL4: host_args HostX64 cl = cl -/
theorem host_args_x64 (cl : List mlstring) : host_args compiler_host.HostX64 cl = cl := by
  simp [host_args]

/- HOL4: find_str «--target=» cl = SOME target_name ⇒ host_args host cl = cl -/
theorem host_args_explicit (cl : List mlstring) (target_name : mlstring) (host : compiler_host) :
    find_str (implode (lit "--target=")) cl = some target_name → host_args host cl = cl := by
  intro h
  simp [host_args, h]

/- HOL4: find_str «--target=» cl = NONE ⇒
  parse_target (host_args HostArm8 cl) = INL (arm8_backend_config,arm8_export,arm8_config) -/
theorem host_args_arm8_default (cl : List mlstring) :
    find_str (implode (lit "--target=")) cl = none →
      parse_target (host_args compiler_host.HostArm8 cl) = Sum.inl (arm8_backend_config, arm8_export, arm8_config) := by
  intro h
  have h2 : find_str (implode (lit "--target=")) (implode (lit "--target=arm8") :: cl) = some (implode (lit "arm8")) := by
    have p : mlstring.isPrefix (implode (lit "--target=")) (implode (lit "--target=arm8")) :=
      (mlstring.isprefix_strcat _ _).2 ⟨implode (lit "arm8"), rfl⟩
    have e : mlstring.extract (implode (lit "--target=arm8")) (mlstring.strlen (implode (lit "--target="))) none = implode (lit "arm8") := by
      rw [Aux.PD_extract_eq]; rfl
    simp only [compiler_common.find_str, if_pos p, e]
  have ha : host_args compiler_host.HostArm8 cl = implode (lit "--target=arm8") :: cl := by
    simp [host_args, h]
  rw [ha]
  unfold compiler_common.parse_target
  rw [h2]
  have n1 : implode (lit "arm8") ≠ implode (lit "x64") := by
    intro hc
    have := congrArg (fun s => (mlstring.strlen s)) hc
    simp [mlstring.strlen_implode, lit] at this
    rw [show "arm8".length = 4 from rfl, show "x64".length = 3 from rfl] at this
    omega
  simp [n1]

/- HOL4: upper_n2w Arch64 = bitmap_to_word64 -/
theorem upper_n2w_Arch64 : upper_n2w Arch64 = bitmap_to_word64 := by
  funext n
  simp [upper_n2w, bitmap_to_word64]

/- HOL4: ws_to_chars [] = "" ∧ ws_to_chars (w::ws) = STRING (CHR (w2n w)) (ws_to_chars ws) -/
theorem ws_to_chars_eq (w : word (Fin 8)) (ws : List (word (Fin 8))) :
    ws_to_chars [] = [] ∧ ws_to_chars (w :: ws) = CHR (w2n w) :: ws_to_chars ws := by
  exact ⟨rfl, rfl⟩

/- HOL4: ∀ws. semanticprimitives_ws_to_chars_side ws -/
theorem semanticprimitives_ws_to_chars_side_thm (ws : List (word (Fin 8))) :
    semanticprimitives_ws_to_chars_side ws := by
  induction ws with
  | nil =>
    unfold semanticprimitives_ws_to_chars_side
    intro x xs h
    cases h
  | cons w ws ih =>
    unfold semanticprimitives_ws_to_chars_side
    intro x xs h
    cases h
    exact ⟨⟨trivial, Nat.lt_of_lt_of_eq (BitVec.isLt w) (show 2 ^ dimindex (Fin 8) = 256 by rw [Aux.dimindex_fin 8 (by omega)])⟩, ih⟩

/- HOL4: full_compile_host HostX64 cl inp fs = full_compile cl inp fs -/
theorem full_compile_host_x64 (cl : List mlstring) (inp : List char) (fs : IO_fs) :
    full_compile_host compiler_host.HostX64 cl inp fs = full_compile cl inp fs := by
  unfold full_compile_host compiler.full_compile
  rw [host_args_x64]

/- HOL4: COMPILER_MAINPROG_COMPILER_HOST_TYPE host host_v ∧ ¬has_repl_flag (TL cl) ∧ IS_SOME (stdin_content fs) ⇒
  app p main_host_v [Conv NONE [host_v; Conv NONE []]] (STDIO fs * COMMANDLINE cl)
    (POSTv uv. &UNIT_TYPE () uv * STDIO (full_compile_host host (TL cl) (get_stdin fs) fs) * COMMANDLINE cl) -/
theorem main_host_spec {ffi : Type} [Nonempty ffi] (host : compiler_host) (host_v : v) (cl : List mlstring) (fs : IO_fs) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    COMPILER_MAINPROG_COMPILER_HOST_TYPE host host_v ∧ ¬has_repl_flag (TL cl) ∧ IS_SOME (stdin_content fs) →
      app p main_host_v [Conv none [host_v, Conv none []]] (STAR (STDIO fs) (COMMANDLINE cl))
        (POSTv fun uv =>
          STAR (STAR (set_sep.cond (UNIT_TYPE () uv)) (STDIO (full_compile_host host (TL cl) (get_stdin fs) fs)))
            (COMMANDLINE cl)) :=
  MainFacts.main_host_spec host host_v cl fs p

/- HOL4: full_compile_host host cl inp (fs with numchars := ns) = full_compile_host host cl inp fs with numchars := ns -/
theorem full_compile_host_with_numchars (host : compiler_host) (cl : List mlstring) (inp : List char) (ns : llist Nat) (fs : IO_fs) :
    full_compile_host host cl inp { fs with numchars := ns } = { full_compile_host host cl inp fs with numchars := ns } := by
  unfold full_compile_host
  split
  · exact TextIOProof.add_stdo_with_numchars ..
  · split
    · exact TextIOProof.add_stdo_with_numchars ..
    · generalize compiler.compile_main (host_args host cl) inp = r
      obtain ⟨out, err⟩ := r
      dsimp only
      rw [fsFFIProps.fastForwardFD_with_numchars]
      exact (congrArg (fun z => TextIOProof.add_stdo 2 (lit "stderr") z err)
        (TextIOProof.add_stdo_with_numchars 1 (lit "stdout") (fsFFIProps.fastForwardFD fs 0) ns _)).trans
        (TextIOProof.add_stdo_with_numchars ..)

end compiler_mainProg
