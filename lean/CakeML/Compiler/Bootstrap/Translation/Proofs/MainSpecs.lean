import CakeML.Compiler.Bootstrap.Translation.CompilerMainProg
import CakeML.Compiler.Bootstrap.Translation.Proofs.MainHostSpec
import CakeML.Compiler.Bootstrap.Translation.CompilerX64ProgDefs
import CakeML.Compiler.Bootstrap.Translation.CompilerArm8ProgDefs
import CakeML.Compiler.Bootstrap.Translation.CompilerAg32ProgDefs
import CakeML.Basis.BasisFfi
import CakeML.Basis.TextIOProof
import CakeML.Basis.CommandLineProof
import CakeML.Basis.BasisProg
import CakeML.Aux.M6PartC.Calls

noncomputable section
open Classical
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace MainsAux
open HOL mlstring ast «namespace» semanticPrimitives evaluate set_sep cfHeapsBase cfHeaps cfApp cf cfNormalise
variable {φ : Type} {p : ffi_proj φ} {e : sem_env v} {H : hprop} {Q : res → hprop}

theorem bindCon {n : mlstring.mlstring} {cn : Option («namespace».id mlstring.mlstring mlstring.mlstring)} {xs : List exp}
    {b : exp} {ys : List v} {z : v}
    (hc : do_con_check e.c cn xs.length) (hx : exp2v_list e xs = some ys)
    (hz : build_conv e.c cn ys = some z)
    (hb : cf p b {e with v := nsOptBind (some n) z e.v} H Q) :
    cf p (Let (some n) (Con cn xs) b) e H Q := by
  rw [cf, if_neg (by simp [is_bound_Fun])]
  apply cfHeaps.local_elim
  refine ⟨POSTv fun x => STAR (set_sep.cond (x = z)) H, ⟨?_, ⟨fun _ _ h => h.2.elim, fun _ _ _ _ h => h.2.elim, fun _ _ h => h.2.elim⟩⟩, ?_⟩
  · rw [cf]
    apply cfHeaps.local_elim
    exact ⟨ys, z, hc, hz, hx, Aux.M6PartC.purePost (H := H) (P := fun x => x = z) rfl⟩
  · intro x
    change cf p b _ (STAR (set_sep.cond (x = z)) H) Q
    rw [Aux.M5PartB.starComm]
    refine cfHeaps.local_intro_prop _ _ _ _ (cf_local _ _ _) ?_
    intro h
    subst h
    exact hb

theorem wholeProg {fv : v} {cl : List mlstring} {fs fs' : fsFFI.IO_fs}
    (h : app (basis_ffi.basis_proj1, basis_ffi.basis_proj2) fv [Conv none []]
      (STAR (TextIOProof.STDIO fs) (CommandLineProof.COMMANDLINE cl))
      (POSTv fun uv => STAR (STAR (set_sep.cond (ml_translator.UNIT_TYPE () uv)) (TextIOProof.STDIO fs'))
        (CommandLineProof.COMMANDLINE cl)))
    (hn : ({fs' with numchars := fs.numchars} : fsFFI.IO_fs) = fs') :
    basis_ffi.whole_prog_spec fv cl fs none (Eq fs') := by
  refine ⟨fs', ?_, hn.symm⟩
  refine app_wgframe _ _ _ _ _ (set_sep.cond True) _ _ h ?_ ?_
  · intro s hs
    rw [Aux.M16PartQ.star_cond] at hs ⊢
    rw [Aux.M5PartB.starComm]
    exact hs
  · intro x s hs
    change STAR _ (set_sep.cond True) s at hs
    rw [Aux.M16PartQ.star_cond] at hs
    cases x
    case Val =>
      obtain ⟨⟨t, u, hsp, ht, hu⟩, _⟩ := hs
      exact ⟨t, u, hsp, ht, ⟨_, hu⟩⟩
    all_goals
      obtain ⟨⟨t, u, hsp, ht, hu⟩, _⟩ := hs

end MainsAux

namespace MainFacts.compiler_x64Prog
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfHeaps cfApp cf cfNormalise
open CommandLineProof (COMMANDLINE)
open TextIOProof (STDIO get_stdin stdin_content)
open compiler (full_compile)
open compiler_mainProg (has_repl_flag full_compile_host compiler_host main_host_v)
open fsFFI (IO_fs)
open basis_ffi (whole_prog_spec)
open ml_translator (UNIT_TYPE)
open _root_.compiler_x64Prog (main_v)

theorem main_spec {ffi : Type} [Nonempty ffi] (cl : List mlstring) (fs : IO_fs) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ¬has_repl_flag (TL cl) ∧ IS_SOME (stdin_content fs) →
      app p main_v [Conv none []] (STAR (STDIO fs) (COMMANDLINE cl))
        (POSTv fun uv =>
          STAR (STAR (set_sep.cond (UNIT_TYPE () uv)) (STDIO (full_compile (TL cl) (get_stdin fs) fs)))
            (COMMANDLINE cl)) := by
  intro h
  rw [← compiler_mainProg.full_compile_host_x64]
  unfold _root_.compiler_x64Prog.main_v
  apply Aux.M6PartC.recOne
  refine MainsAux.bindCon (ys := []) (z := Conv (some (TypeStamp (implode (lit "Hostx64")) 187 0)) [])
    (by simp only [do_con_check, Aux.M6PartC.lookup_eq]; exact rfl) rfl
    (by simp only [build_conv, Aux.M6PartC.lookup_eq]; exact rfl) ?_
  refine MainsAux.bindCon (ys := [Conv (some (TypeStamp (implode (lit "Hostx64")) 187 0)) [], Conv none []])
    trivial (by simp only [exp2v_list, exp2v, Aux.M6PartC.lookup_eq]; exact rfl) rfl ?_
  refine Aux.M6PartC.useApp (compiler_mainProg.main_host_spec compiler_host.HostX64 _ cl fs p ⟨rfl, h⟩) rfl ?_
    (by simp only [exp2v_list, exp2v, Aux.M6PartC.lookup_eq]; exact rfl)
  simp only [Aux.M6PartC.lookup_eq]
  exact rfl

theorem main_whole_prog_spec (cl : List mlstring) (fs : IO_fs) :
    ¬has_repl_flag (TL cl) ∧ IS_SOME (stdin_content fs) →
      whole_prog_spec main_v cl fs none (Eq (full_compile (TL cl) (get_stdin fs) fs)) := by
  intro h
  refine MainsAux.wholeProg (main_spec cl fs _ h) ?_
  rw [← compiler_mainProg.full_compile_host_x64]
  exact (compiler_mainProg.full_compile_host_with_numchars _ _ _ fs.numchars fs).symm

end MainFacts.compiler_x64Prog

namespace MainFacts.compiler_arm8Prog
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfHeaps cfApp cf cfNormalise
open CommandLineProof (COMMANDLINE)
open TextIOProof (STDIO get_stdin stdin_content)
open compiler (full_compile)
open compiler_mainProg (has_repl_flag full_compile_host compiler_host main_host_v)
open fsFFI (IO_fs)
open basis_ffi (whole_prog_spec)
open ml_translator (UNIT_TYPE)
open _root_.compiler_arm8Prog (main_v)

theorem main_spec {ffi : Type} [Nonempty ffi] (cl : List mlstring) (fs : IO_fs) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) :
    ¬has_repl_flag (TL cl) ∧ IS_SOME (stdin_content fs) →
      app p main_v [Conv none []] (STAR (STDIO fs) (COMMANDLINE cl))
        (POSTv fun uv =>
          STAR
            (STAR (set_sep.cond (UNIT_TYPE () uv))
              (STDIO (full_compile_host compiler_host.HostArm8 (TL cl) (get_stdin fs) fs)))
            (COMMANDLINE cl)) := by
  intro h
  unfold _root_.compiler_arm8Prog.main_v
  apply Aux.M6PartC.recOne
  refine MainsAux.bindCon (ys := []) (z := Conv (some (TypeStamp (implode (lit "Hostarm8")) 187 1)) [])
    (by simp only [do_con_check, Aux.M6PartC.lookup_eq]; exact rfl) rfl
    (by simp only [build_conv, Aux.M6PartC.lookup_eq]; exact rfl) ?_
  refine MainsAux.bindCon (ys := [Conv (some (TypeStamp (implode (lit "Hostarm8")) 187 1)) [], Conv none []])
    trivial (by simp only [exp2v_list, exp2v, Aux.M6PartC.lookup_eq]; exact rfl) rfl ?_
  refine Aux.M6PartC.useApp (compiler_mainProg.main_host_spec compiler_host.HostArm8 _ cl fs p ⟨rfl, h⟩) rfl ?_
    (by simp only [exp2v_list, exp2v, Aux.M6PartC.lookup_eq]; exact rfl)
  simp only [Aux.M6PartC.lookup_eq]
  exact rfl

theorem main_whole_prog_spec (cl : List mlstring) (fs : IO_fs) :
    ¬has_repl_flag (TL cl) ∧ IS_SOME (stdin_content fs) →
      whole_prog_spec main_v cl fs none (Eq (full_compile_host compiler_host.HostArm8 (TL cl) (get_stdin fs) fs)) := by
  intro h
  refine MainsAux.wholeProg (main_spec cl fs _ h) ?_
  exact (compiler_mainProg.full_compile_host_with_numchars _ _ _ fs.numchars fs).symm

end MainFacts.compiler_arm8Prog

open from_wordProg (compiler_common_has_help_flag_v_thm compiler_common_has_version_flag_v_thm)
open compiler_commonProg (compiler_help_string_v_thm compiler_current_build_info_str_v_thm compiler_compile_main_v_thm compiler_commonprog_nonzero_exit_code_for_error_msg_v_thm)

-- lookups in the environment of ag32's main
namespace MainsLook
open HOL mlstring «namespace» semanticPrimitives Aux.M6PartC
noncomputable abbrev E : sem_env v := ml_prog.merge_env compiler_commonProg.compiler_commonProg_env_48 ml_prog.init_env
noncomputable abbrev S (s : String) : «namespace».id mlstring mlstring := Short (implode (lit s))
noncomputable abbrev L (m s : String) : «namespace».id mlstring mlstring := Long (implode (lit m)) (Short (implode (lit s)))
theorem lk_arguments : lookup E.v (L "CommandLine" "arguments") = some CommandLineProg.CommandLine_arguments_v := by exact rfl
theorem lk_openStdIn : lookup E.v (L "TextIO" "openStdIn") = some TextIOProg.TextIO_openStdIn_v := by exact rfl
theorem lk_inputAll : lookup E.v (L "TextIO" "inputAll") = some TextIOProg.TextIO_inputAll_v := by exact rfl
theorem lk_output : lookup E.v (L "TextIO" "output") = some TextIOProg.TextIO_output_v := by exact rfl
theorem lk_stdErr : lookup E.v (L "TextIO" "stdErr") = some TextIOProg.stderr_v := by exact rfl
theorem lk_explode : lookup E.v (L "String" "explode") = some StringProg.string_explode_v := by exact rfl
theorem lk_print : lookup E.v (S "print") = some TextIOProg.TextIO_print_v := by exact rfl
theorem lk_help_flag : lookup E.v (S "compiler_common_has_help_flag") = some from_wordProg.compiler_common_has_help_flag_v := by exact rfl
theorem lk_version_flag : lookup E.v (S "compiler_common_has_version_flag") = some from_wordProg.compiler_common_has_version_flag_v := by exact rfl
theorem lk_help_string : lookup E.v (S "compiler_help_string") = some compiler_commonProg.compiler_help_string_v := by exact rfl
theorem lk_build_info : lookup E.v (S "compiler_current_build_info_str") = some compiler_commonProg.compiler_current_build_info_str_v := by exact rfl
theorem lk_compile_main : lookup E.v (S "compiler_compile_main") = some compiler_commonProg.compiler_compile_main_v := by exact rfl
theorem lk_print_app_list : lookup E.v (S "print_app_list") = some basisProg.print_app_list_v := by exact rfl
theorem lk_nonzero : lookup E.v (S "compiler_commonprog_nonzero_exit_code_for_error_msg") = some compiler_commonProg.compiler_commonprog_nonzero_exit_code_for_error_msg_v := by exact rfl
theorem peelS (n m : mlstring) (x : v) (env : «namespace» mlstring mlstring v) :
    lookup (nsBind n x env) (Short m) = if n = m then some x else lookup env (Short m) := by
  cases env
  simp [nsBind, lookup, findName, sameName_iff]

theorem peelN {n m : mlstring} {x : v} {env : «namespace» mlstring mlstring v} (h : sameName n m = false) :
    lookup (nsBind n x env) (Short m) = lookup env (Short m) := by
  rw [peelS, if_neg]
  intro e
  rw [(sameName_iff n m).mpr e] at h
  cases h

theorem peelY {n m : mlstring} {x : v} {env : «namespace» mlstring mlstring v} (h : sameName n m = true) :
    lookup (nsBind n x env) (Short m) = some x := by
  rw [peelS, if_pos ((sameName_iff n m).mp h)]

theorem peelL (n k : mlstring) (i : «namespace».id mlstring mlstring) (x : v) (env : «namespace» mlstring mlstring v) :
    lookup (nsBind n x env) (Long k i) = lookup env (Long k i) := by
  cases env
  rfl

macro "lk" : tactic => `(tactic|
  (simp (disch := decide) only [cfNormalise.exp2v_list, cfNormalise.exp2v, lookup_eq, peelN, peelY, peelL,
    build_rec_env, List.foldr, List.cons_append, List.nil_append, nsOptBind, ↓reduceIte, if_true, if_false, lk_arguments, lk_openStdIn, lk_inputAll, lk_output, lk_stdErr, lk_explode, lk_print, lk_help_flag, lk_version_flag, lk_help_string, lk_build_info, lk_compile_main, lk_print_app_list, lk_nonzero] <;> rfl))
end MainsLook

namespace MainsAux
open HOL mlstring ast «namespace» semanticPrimitives evaluate set_sep cfHeapsBase cfHeaps cfApp cf cfNormalise
open ml_translator (Arrow STRING_TYPE UNIT_TYPE BOOL CHAR LIST_TYPE)
variable {φ : Type} {p : ffi_proj φ} {e : sem_env v} {H : hprop} {Q : res → hprop}

theorem toGC {A B : hprop} (h : SEP_IMP A B) : SEP_IMP A (STAR B GC) :=
  fun s hs => ⟨s, EMPTY, (SPLIT_emp2 ..).mpr rfl, h s hs, ⟨emp, rfl⟩⟩

theorem dropGC {A B I : hprop} (h : A = STAR B I) : SEP_IMP A (STAR B GC) := by
  subst h
  rintro s ⟨t, u, hsp, ht, hu⟩
  exact ⟨t, u, hsp, ht, ⟨_, hu⟩⟩

theorem bindK {n : Option mlstring} {es : List exp} {b : exp} {K : v → hprop}
    (ha : cf p (App Opapp es) e H (POSTv K))
    (hb : ∀ x, cf p b {e with v := nsOptBind n x e.v} (K x) Q) :
    cf p (Let n (App Opapp es) b) e H Q := by
  rw [cf, if_neg (by cases n <;> simp [is_bound_Fun])]
  apply cfHeaps.local_elim
  exact ⟨_, ⟨ha, ⟨fun _ _ h => h.2.elim, fun _ _ _ _ h => h.2.elim, fun _ _ h => h.2.elim⟩⟩, hb⟩

theorem frame {f : v} {x : v} {xs : List v} {H1 H2 : hprop} {Q1 : v → hprop}
    (h : app p f (x :: xs) H1 (POSTv Q1)) (hH : SEP_IMP H (STAR H1 H2))
    (hQ : ∀ u, SEP_IMP (STAR (Q1 u) H2) (STAR (Q (Val u)) GC)) : app p f (x :: xs) H Q := by
  refine app_wgframe _ _ _ _ _ H2 _ _ h hH ?_
  intro r s hs
  cases r
  case Val u => exact hQ u s hs
  all_goals
    obtain ⟨t, u, hsp, ht, hu⟩ := hs
    exact False.elim ht.2

theorem pure1 {α β : Type} {A : α → v → Prop} {B : β → v → Prop} {f : α → β} {fv : v} {x : α} {xv : v}
    (hf : Arrow A B f fv) (hx : A x xv) (H : hprop) :
    app p fv [xv] H (POSTv fun u => STAR (set_sep.cond (B (f x) u)) H) := by
  refine frame (H1 := emp) (H2 := H) (Q1 := fun u => set_sep.cond (B (f x) u)) ?_ ?_ (fun _ => toGC (fun _ h => h))
  · rw [app]
    exact Arrow_IMP_app_basic p A B f fv hf x xv hx
  · intro s hs
    exact ⟨EMPTY, s, (SPLIT_emp1 _ _).mpr rfl, rfl, hs⟩

theorem pure2 {α β γ : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {f : α → β → γ}
    {fv : v} {x : α} {y : β} {xv yv : v} (hf : Arrow A (Arrow B C) f fv) (hx : A x xv) (hy : B y yv) (H : hprop) :
    app p fv [xv, yv] H (POSTv fun u => STAR (set_sep.cond (C (f x y) u)) H) := by
  have h1 := pure1 (p := p) hf hx H
  rw [app] at h1
  rw [app]
  intro i k s hs hi
  obtain ⟨e', a, r, j, g, h, h3, hop, hq, hev⟩ := h1 i k s hs hi
  refine ⟨e', a, r, j, g, h, h3, hop, ?_, hev⟩
  cases r
  case Val u =>
    change STAR (set_sep.cond _) H j at hq
    rw [Aux.M5PartB.starComm, Aux.M16PartQ.star_cond] at hq
    refine ⟨H, ?_⟩
    show STAR H (set_sep.cond _) j
    rw [Aux.M16PartQ.star_cond]
    exact ⟨hq.1, pure1 hq.2 hy H⟩
  all_goals exact False.elim hq.2

theorem cfIf {x t f : exp} {y : v} {b : Prop} (hx : exp2v e x = some y) (hb : BOOL b y)
    (ht : b → cf p t e H Q) (hf : ¬b → cf p f e H Q) : cf p (If x t f) e H Q := by
  rw [cf]
  apply cfHeaps.local_elim
  exact ⟨y, b, hx, hb, ht, hf⟩

theorem cfPair {x : exp} {n1 n2 : mlstring} {b : exp} {y1 y2 : v} (hn : n1 ≠ n2)
    (hx : exp2v e x = some (Conv none [y1, y2]))
    (hb : cf p b {e with v := nsBind n2 y2 (nsBind n1 y1 e.v)} H Q) :
    cf p (Mat x [(Pcon none [Pvar n1, Pvar n2], b)]) e H Q := by
  rw [cf]
  apply cfHeaps.local_elim
  refine ⟨_, hx, ?_⟩
  show cf_cases _ _ _ e H Q
  simp only [List.map, cf_cases]
  apply cfHeaps.local_elim
  have hm : v_of_pat_norest e.c (Pcon none [Pvar n1, Pvar n2]) [y1, y2] [] = some (Conv none [y1, y2]) := by
    simp [v_of_pat_norest, v_of_pat, v_of_pat_list]
  refine ⟨?_, ?_⟩
  · rw [if_pos ⟨_, _, hm⟩]
    intro is ws h
    have : is = [y1, y2] := by
      exact ((v_of_pat_norest_insts_unique _ _ _ _ _ h [y1, y2] []).mp hm).1.symm
    subst this
    exact ⟨by simp [can_pmatch_all], hb⟩
  · intro s
    unfold validate_pat
    exact ⟨by simp [pat_typechecks, pmatch, pmatch_list], by simp [pat_without_Pref_Pas],
      by simp [pat_bindings, pats_bindings, ALL_DISTINCT, hn, Ne.symm hn]⟩

theorem getStdin {fs : fsFFI.IO_fs} {text : List char} (h : TextIOProof.stdin_content fs = some text)
    {s : heap_part → Prop} (hs : TextIOProof.STDIO fs s) : TextIOProof.get_stdin fs = text := by
  obtain ⟨⟨ll, u⟩, _⟩ := (Aux.M16PartQ.star_cond _ _ _).mp hs
  have wf := ((Aux.M16PartQ.star_cond _ _ _).mp u).2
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
    cases c : ALOOKUP fs.inode_tbl (fsFFI.inode.UStream (mlit "stdin")) with
    | none => rw [c] at z; cases z
    | some content =>
      rw [c] at h
      have : content = text := Option.some.inj h
      subst this
      exact TextIOProof.stdin_get_stdin fs content 0 ⟨d, c⟩
  · cases h

theorem appPure {f x : v} {P : Prop} (hp : ∀ h, H h → P) (ha : P → app p f [x] H Q) : app p f [x] H Q := by
  rw [app]
  intro i k s hs hi
  have := ha (hp i hi)
  rw [app] at this
  exact this i k s hs hi

end MainsAux

namespace MainFacts.compiler_ag32Prog
open HOL mlstring ast «namespace» semanticPrimitives set_sep cfHeapsBase cfHeaps cfApp cf cfNormalise
open CommandLineProof (COMMANDLINE)
open TextIOProof (STDIO INSTREAM_STR get_stdin stdin_content)
open compiler (full_compile)
open fsFFI (IO_fs)
open fsFFIProps (fastForwardFD)
open basis_ffi (whole_prog_spec)
open ml_translator (UNIT_TYPE STRING_TYPE LIST_TYPE CHAR)
open _root_.compiler_ag32Prog (main_v)
open MainsLook Aux.M6PartC

theorem main_spec {ffi : Type} [Nonempty ffi] (fs : IO_fs) (p : (ffi → fmap mlstring cfFFIType.ffi) ×
  List
    (List mlstring ×
      (mlstring → List (word (Fin 8)) → List (word (Fin 8)) → cfFFIType.ffi → Option (ffi_result cfFFIType.ffi)))) (cl : List mlstring) :
    IS_SOME (stdin_content fs) →
      app p main_v [Conv none []] (STAR (STDIO fs) (COMMANDLINE cl))
        (POSTv fun uv =>
          STAR (STAR (set_sep.cond (UNIT_TYPE () uv)) (STDIO (full_compile (TL cl) (get_stdin fs) fs)))
            (COMMANDLINE cl)) := by
  intro hsome
  obtain ⟨text, htext⟩ : ∃ t, stdin_content fs = some t := by
    cases h : stdin_content fs with
    | none => rw [h] at hsome; cases hsome
    | some t => exact ⟨t, rfl⟩
  refine MainsAux.appPure (P := get_stdin fs = text) ?_ ?_
  · rintro h ⟨t, u, _, ht, _⟩
    exact MainsAux.getStdin htext ht
  intro hget
  rw [hget]
  unfold _root_.compiler_ag32Prog.main_v
  apply Aux.M6PartC.recOne
  refine MainsAux.bindCon (ys := []) (z := Conv none []) trivial (by simp only [exp2v_list]) rfl ?_
  -- arguments
  refine bindApp (P := LIST_TYPE STRING_TYPE (TL cl)) (K := STAR (STDIO fs) (COMMANDLINE cl))
    (useApp (MainsAux.frame (CommandLineProof.CommandLine_arguments_spec p cl () (Conv none []) rfl)
      (H := STAR (STDIO fs) (COMMANDLINE cl)) (H2 := STDIO fs)
      (fun s hs => by rw [Aux.M5PartB.starComm]; exact hs)
      (fun u => MainsAux.toGC (fun s hs => by
        rw [Aux.M5PartB.starAssoc, Aux.M5PartB.starComm (COMMANDLINE cl)] at hs; exact hs)))
      rfl (by lk)
      (by lk)) ?_
  intro clv hcl
  refine bindApp (P := ml_translator.BOOL (compiler_common.has_help_flag (TL cl)))
    (K := STAR (STDIO fs) (COMMANDLINE cl))
    (useApp (MainsAux.pure1 compiler_common_has_help_flag_v_thm hcl _) rfl
      (by lk) (by lk)) ?_
  intro hv hhv
  refine MainsAux.cfIf (y := hv) (b := compiler_common.has_help_flag (TL cl))
    (by lk) hhv (fun h1 => ?_) (fun h1 => ?_)
  · rw [show full_compile (TL cl) text fs = TextIOProof.add_stdout fs compiler.help_string by
      unfold compiler.full_compile; rw [if_pos h1]]
    exact useApp (MainsAux.frame (TextIOProof.print_spec p fs _ _ compiler_help_string_v_thm)
      (H2 := COMMANDLINE cl) (fun _ h => h) (fun _ => MainsAux.toGC (fun _ h => h))) rfl
      (by lk) (by lk)
  refine bindApp (P := ml_translator.BOOL (compiler_common.has_version_flag (TL cl)))
    (K := STAR (STDIO fs) (COMMANDLINE cl))
    (useApp (MainsAux.pure1 compiler_common_has_version_flag_v_thm hcl _) rfl
      (by lk) (by lk)) ?_
  intro vv hvv
  refine MainsAux.cfIf (y := vv) (b := compiler_common.has_version_flag (TL cl))
    (by lk) hvv (fun h2 => ?_) (fun h2 => ?_)
  · rw [show full_compile (TL cl) text fs = TextIOProof.add_stdout fs compiler.current_build_info_str by
      unfold compiler.full_compile; rw [if_neg h1, if_pos h2]]
    exact useApp (MainsAux.frame (TextIOProof.print_spec p fs _ _ compiler_current_build_info_str_v_thm)
      (H2 := COMMANDLINE cl) (fun _ h => h) (fun _ => MainsAux.toGC (fun _ h => h))) rfl
      (by lk) (by lk)
  refine MainsAux.bindCon (ys := []) (z := Conv none []) trivial (by simp only [exp2v_list]) rfl ?_
  -- openStdIn
  refine MainsAux.bindK (K := fun is => STAR (STAR (STDIO fs) (INSTREAM_STR 0 is text fs)) (COMMANDLINE cl))
    (useApp (MainsAux.frame (TextIOProof.openStdIn_spec_str p fs text (Conv none []) ⟨htext, rfl⟩)
      (H2 := COMMANDLINE cl) (fun _ h => h) (fun _ => MainsAux.toGC (fun _ h => h))) rfl
      (by lk) (by lk))
    (fun is => ?_)
  -- inputAll
  refine bindApp (P := STRING_TYPE (implode text)) (K := STAR (STDIO (fastForwardFD fs 0)) (COMMANDLINE cl))
    (useApp (MainsAux.frame (TextIOProof.inputAll_spec p is fs 0 text) (H2 := COMMANDLINE cl) (fun _ h => h)
      (fun _ => MainsAux.dropGC (I := INSTREAM_STR 0 is [] (fastForwardFD fs 0)) (by
        show STAR (STAR (STAR (set_sep.cond (STRING_TYPE (implode text) _)) (INSTREAM_STR 0 is [] (fastForwardFD fs 0)))
            (STDIO (fastForwardFD fs 0))) (COMMANDLINE cl) =
          STAR (STAR (set_sep.cond (STRING_TYPE (implode text) _)) (STAR (STDIO (fastForwardFD fs 0)) (COMMANDLINE cl)))
            (INSTREAM_STR 0 is [] (fastForwardFD fs 0))
        simp only [Aux.M5PartB.starAssoc]
        exact congrArg (STAR _) ((Aux.M5PartB.starComm _ _).trans (Aux.M5PartB.starAssoc _ _ _)))))
      rfl (by lk) (by lk)) ?_
  intro sv hsv
  -- explode
  refine bindApp (P := LIST_TYPE CHAR text) (K := STAR (STDIO (fastForwardFD fs 0)) (COMMANDLINE cl))
    (useApp (show app p StringProg.string_explode_v [sv] (STAR (STDIO (fastForwardFD fs 0)) (COMMANDLINE cl))
        (POSTv fun u => STAR (set_sep.cond (LIST_TYPE CHAR text u))
          (STAR (STDIO (fastForwardFD fs 0)) (COMMANDLINE cl))) by
      have h := MainsAux.pure1 (p := p) StringProg.string_explode_v_thm hsv
        (STAR (STDIO (fastForwardFD fs 0)) (COMMANDLINE cl))
      rwa [mlstring.explode_implode] at h) rfl
      (by lk) (by lk)) ?_
  intro ev hev
  -- compile_main
  refine bindApp (P := ml_translator.PAIR_TYPE (std_prelude.APP_LIST_TYPE STRING_TYPE) STRING_TYPE
      (compiler.compile_main (TL cl) text)) (K := STAR (STDIO (fastForwardFD fs 0)) (COMMANDLINE cl))
    (useApp (MainsAux.pure2 compiler_compile_main_v_thm hcl hev _) rfl
      (by lk) (by lk)) ?_
  intro rv hrv
  rw [show full_compile (TL cl) text fs = TextIOProof.add_stderr (TextIOProof.add_stdout (fastForwardFD fs 0)
      (mlstring.concat (misc.append (compiler.compile_main (TL cl) text).1))) (compiler.compile_main (TL cl) text).2 by
    unfold compiler.full_compile; rw [if_neg h1, if_neg h2]]
  revert hrv
  generalize compiler.compile_main (TL cl) text = res
  intro hrv
  obtain ⟨c, er, rfl, hc, he⟩ := hrv
  refine MainsAux.cfPair (y1 := c) (y2 := er) (fun hh => absurd (mlstring.implode.inj hh) (by decide)) (by lk) ?_
  -- print_app_list
  refine bindApp (P := UNIT_TYPE ())
    (K := STAR (STDIO (TextIOProof.add_stdout (fastForwardFD fs 0) (mlstring.concat (misc.append res.1))))
      (COMMANDLINE cl))
    (useApp (MainsAux.frame (basisProg.print_app_list_spec (β := Unit) p (fastForwardFD fs 0) res.1 c () hc)
      (H2 := COMMANDLINE cl) (fun _ h => h)
      (fun _ => MainsAux.toGC (fun s hs => by rw [Aux.M5PartB.starAssoc] at hs; exact hs))) rfl
      (by lk) (by lk)) ?_
  intro u1 _
  -- output stderr
  refine bindApp (P := UNIT_TYPE ())
    (K := STAR (STDIO (TextIOProof.add_stderr (TextIOProof.add_stdout (fastForwardFD fs 0)
      (mlstring.concat (misc.append res.1))) res.2)) (COMMANDLINE cl))
    (useApp (MainsAux.frame (TextIOProof.output_stderr_spec p _ er res.2 TextIOProg.stderr_v ⟨he, rfl⟩)
      (H2 := COMMANDLINE cl) (fun _ h => h)
      (fun _ => MainsAux.toGC (fun s hs => by rw [Aux.M5PartB.starAssoc] at hs; exact hs))) rfl
      (by lk)
      (by lk)) ?_
  intro u2 _
  -- exit code
  exact useApp (MainsAux.frame (MainsAux.pure1 compiler_commonprog_nonzero_exit_code_for_error_msg_v_thm he
      (STAR (STDIO (TextIOProof.add_stderr (TextIOProof.add_stdout (fastForwardFD fs 0)
        (mlstring.concat (misc.append res.1))) res.2)) (COMMANDLINE cl)))
      (H2 := set_sep.cond True) (fun s hs => (Aux.M16PartQ.star_cond _ _ _).mpr ⟨hs, trivial⟩)
      (fun _ => MainsAux.toGC (fun s hs => by
        rw [Aux.M16PartQ.star_cond] at hs
        show STAR (STAR _ _) _ s
        rw [Aux.M5PartB.starAssoc]; exact hs.1))) rfl
    (by lk) (by lk)

theorem main_whole_prog_spec (fs : IO_fs) (cl : List mlstring) :
    IS_SOME (stdin_content fs) → whole_prog_spec main_v cl fs none (Eq (full_compile (TL cl) (get_stdin fs) fs)) := by
  intro h
  refine MainsAux.wholeProg (main_spec fs _ cl h) ?_
  rw [← compiler_mainProg.full_compile_host_x64]
  exact (compiler_mainProg.full_compile_host_with_numchars _ _ _ fs.numchars fs).symm

end MainFacts.compiler_ag32Prog
