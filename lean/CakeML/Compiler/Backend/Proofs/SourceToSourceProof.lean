import CakeML.Compiler.Backend.Proofs.SourceLetProof
import CakeML.Compiler.Backend.Proofs.SourceDceProof
import CakeML.Compiler.Backend.Proofs.SourceLiftConstsProof
import CakeML.Compiler.Backend.Proofs.SourceAdjustDecsProof
import CakeML.Compiler.Backend.SourceToSource
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps

noncomputable section
open Classical
namespace source_to_sourceProof



open ffi HOL ast evalSem «namespace» source_adjust_decsProof

/- HOL4: env.v = nsEmpty ∧
  (∀x. s.eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev) ∧
  ¬semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
    semantics_determ s env
      (source_lift_consts$compile_decs
        (source_let$compile_decs (source_dce$compile_decs prog))) outcome -/
theorem compile_decs_semantics {φ : Type} (s : state φ) (env : semanticPrimitives.sem_env semanticPrimitives.v) (prog : List dec) (outcome : behaviour) :
    env.v = nsEmpty ∧
      (∀ x, s.eval_state = some x → ∃ ev, x = EvalDecs ev) ∧
      ¬semantics_determ s env prog Fail ∧
      semantics_determ s env prog outcome →
        semantics_determ s env
          (source_lift_consts.compile_decs
            (source_let.compile_decs (source_dce.compile_decs prog))) outcome := by
  rintro ⟨hv,he,hn,ho⟩
  haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  have safe {u : state φ} {ds} (h : semantics_determ u env ds outcome) :
      ¬ semantics_determ u env ds Fail := by
    intro hf
    have e := evalSemProps.semantics_determ_deterministic _ _ _ _ _ ⟨h,hf⟩
    exact hn (e ▸ ho)
  have h := source_dceProof.compile_semantics s env prog outcome ⟨hv,he,hn,ho⟩
  have l := source_letProof.compile_semantics s env _ outcome ⟨safe h,h⟩
  exact source_lift_constsProof.compile_semantics s env _ outcome ⟨he,safe l,l⟩

/- HOL4: adjust_decs g2 C2 (adjust_decs g1 C1 eds) = adjust_decs (g2 o g1) C2 eds -/
theorem adjust_decs_compose (g1 g2 : List dec → List dec) (C1 C2 : compiler_fun) (eds : eval_decs_state) :
    adjust_decs g2 C2 (adjust_decs g1 C1 eds) = adjust_decs (g2 ∘ g1) C2 eds := by
  simp [adjust_decs,Option.map_map]

/- HOL4: OPTION_MAP (adjust_es g2 C2) (OPTION_MAP (adjust_es g1 C1) x) =
  OPTION_MAP (adjust_es (g2 o g1) C2) x -/
theorem OPTION_MAP_adjust_es_compose (g1 g2 : List dec → List dec) (C1 C2 : compiler_fun) (x : Option eval_state) :
    OPTION_MAP (adjust_es g2 C2) (OPTION_MAP (adjust_es g1 C1) x) =
      OPTION_MAP (adjust_es (g2 ∘ g1) C2) x := by
  rcases x with _|(_|_|_) <;> simp [OPTION_MAP,adjust_es,adjust_decs_compose]

/- HOL4: OPTION_MAP (adjust_es g2 C2) o OPTION_MAP (adjust_es g1 C1) =
  OPTION_MAP (adjust_es (g2 o g1) C2) -/
theorem OPTION_MAP_adjust_es_o (g1 g2 : List dec → List dec) (C1 C2 : compiler_fun) :
    OPTION_MAP (adjust_es g2 C2) ∘ OPTION_MAP (adjust_es g1 C1) =
      OPTION_MAP (adjust_es (g2 ∘ g1) C2) := by
  funext x
  exact OPTION_MAP_adjust_es_compose _ _ _ _ x

/- HOL4: source_to_source$inc_compile =
    source_lift_consts$compile_decs o source_let$compile_decs -/
theorem inc_compile_eq :
    source_to_source.inc_compile =
        source_lift_consts.compile_decs ∘ source_let.compile_decs := by
  rfl

/- HOL4: decs_factor_st g C s ⇒ ∀x. s.eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev -/
theorem decs_factor_st_EvalDecs {φ : Type} (s : state φ) {α : Type} (g : List dec → α)
    (C : (Nat × Nat) × semanticPrimitives.v × α → Option (semanticPrimitives.v × mlstring.mlstring × List word64)) :
    decs_factor_st g C s → ∀ x, s.eval_state = some x → ∃ ev, x = EvalDecs ev := by
  intro h x hx
  cases x <;> simp_all [decs_factor_st,decs_factor_es]

/- HOL4: decs_factor_st source_to_source$inc_compile C s ∧
  ¬semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
    semantics_determ (s with eval_state updated_by
                        OPTION_MAP (adjust_es source_to_source$inc_compile C))
      env prog outcome -/
theorem inc_compile_semantics {φ : Type} (s : state φ) (C : compiler_fun) (env : semanticPrimitives.sem_env semanticPrimitives.v) (prog : List dec) (outcome : behaviour) :
    decs_factor_st source_to_source.inc_compile C s ∧
      ¬semantics_determ s env prog Fail ∧
      semantics_determ s env prog outcome →
        semantics_determ { s with eval_state := OPTION_MAP (adjust_es source_to_source.inc_compile C) s.eval_state }
          env prog outcome := by
  rintro ⟨hf,hn,ho⟩
  have safe {u : state φ} {ds} (h : semantics_determ u env ds outcome) :
      ¬ semantics_determ u env ds Fail := by
    intro hf
    have e := evalSemProps.semantics_determ_deterministic _ _ _ _ _ ⟨h,hf⟩
    exact hn (e ▸ ho)
  let D : compiler_fun := fun (a,b,ds) => C (a,b,source_lift_consts.compile_decs ds)
  have h1 : decs_factor_st source_let.compile_decs D s := by
    unfold decs_factor_st at *
    cases h : s.eval_state with
    | none => trivial
    | some x =>
      rw [h] at hf
      cases x <;> exact hf
  have hl := source_letProof.compile_semantics_decs D s env prog outcome ⟨h1,hn,ho⟩
  let t := s_adjust source_let.compile_decs D s
  have h2 : decs_factor_st source_lift_consts.compile_decs C t := by
    unfold decs_factor_st t s_adjust
    cases e : s.eval_state with
    | none => trivial
    | some x =>
      obtain ⟨r,rfl⟩ := decs_factor_st_EvalDecs _ _ _ hf _ e
      exact fun _ _ _ => rfl
  have hr := source_lift_constsProof.compile_semantics_decs (s := t) (env := env)
    (prog := prog) (outcome := outcome) C ⟨h2,safe hl,hl⟩
  rw [inc_compile_eq, ← OPTION_MAP_adjust_es_compose source_let.compile_decs source_lift_consts.compile_decs D C]
  exact hr

/- HOL4: env.v = nsEmpty ∧
  decs_factor_st source_to_source$inc_compile C s ∧
  ¬semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
    semantics_determ
      (s with eval_state updated_by
         OPTION_MAP (adjust_es source_to_source$inc_compile C))
      env (source_to_source$compile prog) outcome -/
theorem compile_semantics {φ : Type} (s : state φ) (C : compiler_fun) (env : semanticPrimitives.sem_env semanticPrimitives.v) (prog : List dec) (outcome : behaviour) :
    env.v = nsEmpty ∧
      decs_factor_st source_to_source.inc_compile C s ∧
      ¬semantics_determ s env prog Fail ∧
      semantics_determ s env prog outcome →
        semantics_determ
          { s with eval_state := OPTION_MAP (adjust_es source_to_source.inc_compile C) s.eval_state }
          env (source_to_source.compile prog) outcome := by
  rintro ⟨hv,hf,hn,ho⟩
  have safe {u : state φ} {ds} (h : semantics_determ u env ds outcome) :
      ¬ semantics_determ u env ds Fail := by
    intro hf
    have e := evalSemProps.semantics_determ_deterministic _ _ _ _ _ ⟨h,hf⟩
    exact hn (e ▸ ho)
  have h := compile_decs_semantics s env prog outcome ⟨hv,decs_factor_st_EvalDecs _ _ _ hf,hn,ho⟩
  exact inc_compile_semantics s C env _ outcome ⟨hf,safe h,h⟩

end source_to_sourceProof
