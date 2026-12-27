import CakeML.Compiler.Inference.InferProps

namespace Aux.M16PartR
open infer inferProps unify ml_monadBase

theorem constraintWF {l a b st v u}
    (he : add_constraint l a b st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  obtain ⟨_, s, hs, rfl⟩ := (add_constraint_success ..).mp he
  exact t_unify_wfs _ _ _ _ ⟨hw, hs⟩

theorem constraintsWF {l a b st v u}
    (he : add_constraints l a b st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  rw [add_constraints_success] at he
  exact pure_add_constraints_wfs _ _ _ ⟨he.2.2.2.2, hw⟩

theorem freshWF {ε : Type} {st v u}
    (he : @fresh_uvar ε st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  rw [fresh_uvar_success] at he
  rw [he.2]
  exact hw

theorem manyWF {ε : Type} {n st v u}
    (he : @n_fresh_uvar ε n st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  rw [((n_fresh_uvar_success ..).mp he).2]
  exact hw

theorem lookupWF {α : Type} {l msg x env st v u}
    (he : @lookup_st_ex α infer_st l msg x env st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  rw [lookup_st_ex_success] at he
  rw [← he.2]
  exact hw

theorem annotWF {l msg env xs t st v u}
    (he : @type_name_check_subst infer_st l msg env xs t st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  rw [← type_name_check_subst_state.1 _ _ _ _ _ _ _ _ he]
  exact hw

theorem dupsWF {α β : Type} {l f xs st v u}
    (he : check_dups l (f : α → β) xs (st : infer_st) = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  rw [((check_dups_success ..).mp he).1]
  exact hw

theorem openWF {l path env st v u}
    (he : @infer_open infer_st l path env st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  rw [← Aux.M3PartB.openState he]
  exact hw

theorem initWF {ε : Type} {st v u}
    (he : @init_state ε st = (M_success v, u)) : t_wfs u.subst := by
  cases he
  exact t_wfs_init_infer_state _

theorem nextWF {ε : Type} {st v u}
    (he : @get_next_uvar ε st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst := by
  cases he
  exact hw

theorem pWF {l env p st v u}
    (he : infer_p l env p st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst :=
  infer_p_wfs.1 l env p st v.1 v.2 u ⟨hw, he⟩

theorem psWF {l env ps st v u}
    (he : infer_ps l env ps st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst :=
  infer_p_wfs.2 l env ps st v.1 v.2 u ⟨hw, he⟩

theorem shapeWF {l env sa t st v u}
    (he : infer_shape l env sa t st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst :=
  infer_shape_wfs.1 l env sa t st u ⟨he, hw⟩

theorem eWF {l env e st v u}
    (he : infer_e l env e st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst :=
  infer_e_wfs.1 l env e st u v ⟨he, hw⟩

theorem esWF {l env es st v u}
    (he : infer_es l env es st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst :=
  infer_e_wfs.2.1 l env es st u v ⟨he, hw⟩

theorem funsWF {l env fs st v u}
    (he : infer_funs l env fs st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst :=
  infer_e_wfs.2.2.2 l env fs st u v ⟨he, hw⟩

theorem dWF {env d st v u}
    (he : infer_d env d st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst :=
  infer_d_wfs.1 env d st v u ⟨he, hw⟩

theorem dsWF {env ds st v u}
    (he : infer_ds env ds st = (M_success v, u)) (hw : t_wfs st.subst) :
    t_wfs u.subst :=
  infer_d_wfs.2 env ds st v u ⟨he, hw⟩

end Aux.M16PartR
