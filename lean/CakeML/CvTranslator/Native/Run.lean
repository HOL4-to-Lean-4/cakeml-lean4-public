import CakeML.CvTranslator.Native.Code
import CakeML.Compiler.Bootstrap.Translation.PackedCv
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.Compiler.Backend.X64.X64Config
import CakeML.Compiler.Backend.Serialiser.BackendEncDec
import CakeML.Translator.MlProg
set_option linter.unusedVariables false

/-! From an answer of the evaluator to HOL4's theorem about a compiled program. -/
namespace CvNative
open HOL basis_cv source_cv to_data_cv

theorem digitsV_den (b k n : Nat) (t : V) : (digitsV b k n t).den = HOL.Aux.digitsCv b k n t.den := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [digitsV, HOL.Aux.digitsCv, V.den, ih]

theorem packedV_den (b last : Nat) (l : List Nat) : (packedV b last l).den = HOL.Aux.packedCv b last l := by
  induction l with
  | nil => rfl
  | cons n l ih => cases l with
    | nil => simp only [packedV, HOL.Aux.packedCv, digitsV_den]; rfl
    | cons m l => simp only [packedV, HOL.Aux.packedCv, digitsV_den, ih]

/-- a tree of numbers from its value; `none` for a value that is no tree -/
def toSpt : V → Option (spt Nat)
  | .num 0 => some .LN
  | .pair (.num 1) (.num a) => some (.LS a)
  | .pair (.num 2) (.pair x y) => match toSpt x, toSpt y with
    | some s, some t => some (.BN s t)
    | _, _ => none
  | .pair (.num 3) (.pair x (.pair (.num a) y)) => match toSpt x, toSpt y with
    | some s, some t => some (.BS s a t)
    | _, _ => none
  | _ => none

/-- the register allocation from its value -/
def toOracle : V → Option (List (Option (spt Nat)))
  | .num 0 => some []
  | .pair (.num 0) l => match toOracle l with | some l => some (none :: l) | none => none
  | .pair (.pair (.num 1) t) l => match toSpt t, toOracle l with
    | some t, some l => some (some t :: l)
    | _, _ => none
  | _ => none

theorem toSpt_den (v : V) : ∀ t, toSpt v = some t → v.den = from_sptree_sptree_spt cv.Num t := by
  fun_induction toSpt v <;> intro t h <;> simp_all [V.den] <;> (try subst h) <;> simp_all [from_sptree_sptree_spt]

theorem toOracle_den (v : V) : ∀ l, toOracle v = some l → v.den = from_list (from_option (from_sptree_sptree_spt cv.Num)) l := by
  fun_induction toOracle v <;> intro t h <;> simp_all [V.den] <;> (try subst h) <;> simp_all [from_list, from_option]
  exact toSpt_den _ _ ‹_›

theorem set_oracle_cv (c : backend.config) (o : List (Option (spt Nat))) :
    from_backend_backend_config (backend.set_oracle c o) =
      backend_cv.cv_backend_set_oracle (from_backend_backend_config c) (from_list (from_option (from_sptree_sptree_spt cv.Num)) o) := by
  rcases c with ⟨a1, a2, a3, a4, ⟨w1, w2⟩, a6, a7, a8, a9, b1, b2⟩
  simp only [backend.set_oracle, from_backend_backend_config, backend_cv.cv_backend_set_oracle, cv_ispair, cv_fst, cv_snd, if_one,
    backend_cv.cv_backend_recordtype.config.seldef.word_to_word_conf, from_word_to_word_word_to_word_config]

/-- what HOL4 proves about the evaluator function `cv_compile_cake_x64` (theorem `compile_cake_x64_cv`) -/
def CompileCake : Prop := ∀ (syms : List (mlstring.mlstring × Nat × Nat)) (shmem_len : Nat) (p : List ast.dec) (ffi_names : List mlstring.mlstring) (conf_str : List char)
    (c : backend.config) (bytes_len : Nat) (bytes : List (word (Fin 8))) (bm_len : Nat) (bm : List Nat),
  to_option
      (to_pair (to_list to_word) (to_pair c2n (to_pair (to_list c2n) (to_pair c2n (to_pair (to_list to_mlstring_mlstring)
        (to_pair c2n (to_pair (to_list (to_pair to_mlstring_mlstring (to_pair c2n c2n))) (to_list to_char))))))))
      (backend_x64_cv.cv_compile_cake_x64 (from_backend_backend_config c) (from_list from_ast_ast_dec p)) =
    some (bytes, bytes_len, bm, bm_len, ffi_names, shmem_len, syms, conf_str) →
  ∃ c1 : backend.config, backend.compile x64_target.x64_config c p = some (bytes, bm, c1) ∧
    ffi_names = backend.ffinames_to_string_list (misc.the [] c1.lab_conf.ffi_names) ∧ syms = c1.symbols ∧
    LENGTH bytes = bytes_len ∧ LENGTH bm = bm_len ∧ LENGTH c1.lab_conf.shmem_extra = shmem_len ∧ ml_prog.prog_syntax_ok p ∧
    conf_str = backend_enc_dec.encode_backend_config c1

theorem compiled_of_run (H : CompileCake) {cfg : backend.config} {p : List ast.dec} {cV oV pV code data ffis conf : V} {nc nd k : Nat}
    (hc : cV.den = from_backend_backend_config cfg) (hp : pV.den = from_list from_ast_ast_dec p)
    (ho : (toOracle oV).isSome = true)
    (h : answer code nc data nd ffis conf (eval CvNative.code k [cV, oV, pV] mainE) = true) :
    ∃ (oracle : List (Option (spt Nat))) (info : backend.config) (syms : List (mlstring.mlstring × Nat × Nat)),
      backend.compile x64_target.x64_config (backend.set_oracle cfg oracle) p =
        some (to_list to_word code.den, to_list c2n data.den, info) ∧
      to_list to_mlstring_mlstring ffis.den = backend.ffinames_to_string_list (misc.the [] info.lab_conf.ffi_names) ∧ syms = info.symbols ∧
      LENGTH (to_list to_word code.den : List (word (Fin 8))) = nc ∧ LENGTH (to_list c2n data.den) = nd ∧ info.lab_conf.shmem_extra = [] ∧
      ml_prog.prog_syntax_ok p ∧ to_list to_char conf.den = backend_enc_dec.encode_backend_config info := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ho
  unfold answer at h
  split at h
  case h_2 => simp at h
  rename_i c n d m f s g hr
  simp only [Bool.and_eq_true, beq_iff, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  have e := (eval_sound CvNative.code F code_ok k).1 _ _ _ hr
  simp only [List.map_cons, List.map_nil, mainE_den, hc, hp, toOracle_den _ _ ho, ← set_oracle_cv] at e
  obtain ⟨c1, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H (to_list (to_pair to_mlstring_mlstring (to_pair c2n c2n)) s.den) 0 p (to_list to_mlstring_mlstring f.den)
    (to_list to_char g.den) (backend.set_oracle cfg o) n (to_list to_word c.den) m (to_list c2n d.den) (by rw [e]; rfl)
  refine ⟨o, c1, _, h1, h2, h3, h4, h5, ?_, h7, h8⟩
  cases hx : c1.lab_conf.shmem_extra with
  | nil => rfl
  | cons a l => rw [hx] at h6; simp [LENGTH] at h6

/-- `cv_copy c := t` gives the closed term `t` of the library, a list of numbers, a definition `c` that can be compiled, and proves `c = t` by unfolding -/
elab "cv_copy " n:ident " := " t:ident : command => Lean.Elab.Command.liftTermElabM do
  let t ← Lean.resolveGlobalConstNoOverload t
  let some (.defnInfo i) := (← Lean.getEnv).find? t | throwError "no definition"
  let nm := (← Lean.getCurrNamespace) ++ n.getId
  let d := Lean.Declaration.defnDecl { name := nm, levelParams := [], type := i.type, value := i.value, hints := .abbrev, safety := .safe }
  Lean.addDecl d; Lean.compileDecl d

end CvNative
