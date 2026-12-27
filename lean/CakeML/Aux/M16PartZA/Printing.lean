import CakeML.Compiler.Printing.PrintTweaks
import CakeML.Compiler.Inference.InferProps

namespace Aux.M16PartZA

open infer (inf_env infer_st)
open ast (dec)
open mlstring (mlstring)
open printTweaks (add_err_message add_print_from_opts add_prints_from_opts)
open unify (t_wfs)

theorem err_preserves (s : mlstring) (ds : List dec) (st : inf_env × infer_st)
    (h : t_wfs st.2.subst) : t_wfs (add_err_message s ds st).2.2.subst := by
  rcases st with ⟨env, st⟩
  unfold add_err_message
  dsimp only
  cases he : infer.infer_ds env _ st with
  | mk res st' =>
    cases res with
    | M_success v => exact inferProps.infer_d_wfs.2 _ _ _ _ _ ⟨he, h⟩
    | M_failure e => exact h

theorem opt_preserves (nm : mlstring) (opts : List dec) (st : List dec × inf_env × infer_st)
    (h : t_wfs st.2.2.subst) : t_wfs (add_print_from_opts nm opts st).2.2.subst := by
  induction opts generalizing st with
  | nil =>
    rw [add_print_from_opts]
    exact err_preserves _ _ _ h
  | cons d ds ih =>
    rcases st with ⟨xs, env, st⟩
    rw [add_print_from_opts]
    dsimp only
    cases he : infer.infer_ds env [d] st with
    | mk res st' =>
      cases res with
      | M_success v => exact inferProps.infer_d_wfs.2 _ _ _ _ _ ⟨he, h⟩
      | M_failure e =>
        dsimp only
        apply ih
        exact err_preserves _ xs (env, st) h

theorem opts_preserves (opts : List (mlstring × List dec)) (st : List dec × inf_env × infer_st)
    (h : t_wfs st.2.2.subst) : t_wfs (add_prints_from_opts opts st).2.2.subst := by
  induction opts generalizing st with
  | nil => exact h
  | cons d ds ih =>
    rcases d with ⟨nm, os⟩
    rw [add_prints_from_opts]
    exact ih _ (opt_preserves _ _ _ h)

end Aux.M16PartZA
