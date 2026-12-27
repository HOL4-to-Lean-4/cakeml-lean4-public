import CakeML.Compiler.Printing.PrintTweaks
import CakeML.Aux.M16PartZA.Printing

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace printingProg
open HOL
open addPrintVals (type_names)
open ast (dec locs)
open infer (inf_env infer_st init_infer_state)
open infer_t (infer_t)
open ml_monadBase (M_success exc)
open mlstring (mlstring)
open printTweaks (add_err_message add_print_features add_print_from_opts add_prints_from_opts)
open unify (t_wfs)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: ∀g ls. OPT_MMAP I (MAP g ls) = OPT_MMAP g ls -/
theorem OPT_MAP_I {β α : Type} (g : α → Option β) (ls : List α) : OPT_MMAP I (MAP g ls) = OPT_MMAP g ls := by
  induction ls <;> simp [MAP, OPT_MMAP, I, *]

/- HOL4: (∀s ds env inf_st x y. add_err_message s ds (env,inf_st) = (x,y) ∧ t_wfs inf_st.subst ⇒ t_wfs (SND y).subst) ∧
  (∀opts nm ds env inf_st x y. add_print_from_opts nm opts (ds,env,inf_st) = (x,y) ∧ t_wfs inf_st.subst ⇒ t_wfs (SND y).subst) ∧
  (∀xs ds env inf_st x y. add_prints_from_opts xs (ds,env,inf_st) = (x,y) ∧ t_wfs inf_st.subst ⇒ t_wfs (SND y).subst) ∧
  ∀st ds x. add_print_features st ds = M_success x ∧ t_wfs (init_infer_state <|next_id := SND (SND st)|>).subst ⇒ t_wfs (SND (SND (SND x))).subst -/
theorem t_wfs_inv :
    (∀ (s : mlstring) (ds : List dec) (env : inf_env) (inf_st : infer_st) (x : List dec) (y : inf_env × infer_st),
        add_err_message s ds (env, inf_st) = (x, y) ∧ t_wfs (infer_st.subst inf_st) →
          t_wfs (infer_st.subst (Prod.snd y))) ∧
      (∀ (opts : List dec) (nm : mlstring) (ds : List dec) (env : inf_env) (inf_st : infer_st) (x : List dec)
          (y : inf_env × infer_st),
          add_print_from_opts nm opts (ds, env, inf_st) = (x, y) ∧ t_wfs (infer_st.subst inf_st) →
            t_wfs (infer_st.subst (Prod.snd y))) ∧
        (∀ (xs : List (mlstring × List dec)) (ds : List dec) (env : inf_env) (inf_st : infer_st) (x : List dec)
            (y : inf_env × infer_st),
            add_prints_from_opts xs (ds, env, inf_st) = (x, y) ∧ t_wfs (infer_st.subst inf_st) →
              t_wfs (infer_st.subst (Prod.snd y))) ∧
          ∀ (st : type_names × inf_env × Nat) (ds : List dec) (x : List dec × type_names × inf_env × infer_st),
            add_print_features st ds = M_success x ∧
                t_wfs (infer_st.subst (init_infer_state { (ARB : infer_st) with next_id := Prod.snd (Prod.snd st) })) →
              t_wfs (infer_st.subst (Prod.snd (Prod.snd (Prod.snd x)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro s ds env st x y ⟨he, hw⟩
    have h := Aux.M16PartZA.err_preserves s ds (env, st) hw
    rw [he] at h
    exact h
  · rintro opts nm ds env st x y ⟨he, hw⟩
    have h := Aux.M16PartZA.opt_preserves nm opts (ds, env, st) hw
    rw [he] at h
    exact h
  · rintro opts ds env st x y ⟨he, hw⟩
    have h := Aux.M16PartZA.opts_preserves opts (ds, env, st) hw
    rw [he] at h
    exact h
  · rintro ⟨tn, env, id⟩ ds x ⟨he, hw⟩
    simp only [add_print_features] at he
    split at he
    · rename_i hs
      injection he with hx
      subst x
      apply Aux.M16PartZA.opts_preserves
      exact inferProps.infer_d_wfs.2 _ _ _ _ _ ⟨Prod.ext hs rfl, hw⟩
    · split at he
      · rename_i hs
        injection he with hx
        subst x
        apply Aux.M16PartZA.err_preserves
        exact inferProps.infer_d_wfs.2 _ _ _ _ _ ⟨Prod.ext hs rfl, hw⟩
      · contradiction

end printingProg
