import CakeML.Compiler.Inference.Infer
import CakeML.Prelude.M16Library
import CakeML.Aux.M16PartR.State

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace inferProg
open HOL
open ast (Aalloc AallocEmpty Alength App Assert Asub Aupdate Con ConsA CopyArrArr CopyArrVec CopyVecArr CopyVecVec Denv Dexn Dlet Dletrec Dlocal Dmod Dopen Dtabbrev Dtype Equality Fun Handle If Lannot Let Letrec ListA ListAppend Log Mat Opapp Opassign Opderef Open Opref Pany Pas Pcon PolyCompare Pref PrimA Ptannot PtrEq Raise Tannot TupleA VfromList Vlength Vsub ast_t dec exp locs lop op pat prim_type shape_assert)
open infer (add_constraint add_constraints check_dups extend_dec_ienv fresh_uvar get_next_uvar ienv_con_arity inf_env infer_d infer_ds infer_e infer_es infer_funs infer_open infer_p infer_ps infer_shape infer_st infer_type_subst init_infer_state init_state loc_err_info lookup_st_ex n_fresh_uvar op_simple_constraints start_type_id t_num_of type_name_check_subst)
open infer_t (Infer_Tapp id_to_string infer_t)
open misc (anub)
open ml_monadBase (M_failure M_success exc)
open mlint (num_to_str)
open mlstring (concat implode mlstring)
open typeSystem (Tarray_num Tbool_num Texn_num Tfn_num Tint_num Tlist_num Tref_num Ttup_num Tvector_num t)
open unify (t_unify t_wfs)

/- HOL4: ∀s v. t_vwalk_side s v ⇔ t_wfs s -/
def t_vwalk_side (s : fmap Nat infer_t) (v : Nat) : Prop := t_wfs s

/- HOL4: ∀s v. t_walkstar_side s v ⇔ t_wfs s -/
def t_walkstar_side (s : fmap Nat infer_t) (v : infer_t) : Prop := t_wfs s

/- HOL4: ∀s t v. t_oc_side s t v ⇔ t_wfs s -/
def t_oc_side (s : fmap Nat infer_t) (t : infer_t) (v : Nat) : Prop := t_wfs s

/- HOL4: ∀s t v. t_unify_side s t v ⇔ t_wfs s -/
def t_unify_side (s : fmap Nat infer_t) (t : infer_t) (v : infer_t) : Prop := t_wfs s

/- HOL4: ∀s t v. ts_unify_side s t v ⇔ t_wfs s -/
def ts_unify_side (s : fmap Nat infer_t) (t : List infer_t) (v : List infer_t) : Prop := t_wfs s

/- HOL4: ∀v2 v3 v4 v5. add_constraint_side v2 v3 v4 v5 ⇔ t_wfs v5.subst ∧ (t_unify v5.subst v3 v4 = NONE ⇒ t_wfs v5.subst) -/
def add_constraint_side (v2 : loc_err_info) (v3 : infer_t) (v4 : infer_t) (v5 : infer_st) : Prop :=
  t_wfs (infer_st.subst v5) ∧ (t_unify (infer_st.subst v5) v3 v4 = none → t_wfs (infer_st.subst v5))

/- HOL4: ∀a0 a1 a2 a3.
    add_constraints_side a0 a1 a2 a3 ⇔
    ∀x7_v14_ x6_v13_.
      a1 = x7_v14_::x6_v13_ ⇒
      ∀x5_v12_ x4_v11_.
        a2 = x5_v12_::x4_v11_ ⇒
        ∀x3_v10_ x2_v9_.
          add_constraint_side a0 x7_v14_ x5_v12_ a3 ∧
          (add_constraint a0 x7_v14_ x5_v12_ a3 = (x3_v10_,x2_v9_) ⇒
           ∀x1_v7_. x3_v10_ = M_success x1_v7_ ⇒ T ∧ add_constraints_side a0 x6_v13_ x4_v11_ x2_v9_) -/
def add_constraints_side (a0 : loc_err_info) (a1 : List infer_t) (a2 : List infer_t) (a3 : infer_st) : Prop :=
  ∀ (x7_v14_ : infer_t) (x6_v13_ : List infer_t),
    a1 = x7_v14_ :: x6_v13_ →
      ∀ (x5_v12_ : infer_t) (x4_v11_ : List infer_t),
        a2 = x5_v12_ :: x4_v11_ →
          ∀ (x3_v10_ : exc Unit (Option locs × mlstring)) (x2_v9_ : infer_st),
            add_constraint_side a0 x7_v14_ x5_v12_ a3 ∧
              (add_constraint a0 x7_v14_ x5_v12_ a3 = (x3_v10_, x2_v9_) →
                ∀ (x1_v7_ : Unit), x3_v10_ = M_success x1_v7_ → True ∧ add_constraints_side a0 x6_v13_ x4_v11_ x2_v9_)

/- HOL4: (∀a0 a1 a2 a3.
     infer_p_side a0 a1 a2 a3 ⇔
     ∀x27_v43_ x26_v42_ x25_v48_ x24_v54_ x23_v53_ x22_v69_ x21_v68_.
       (a2 = Pcon x27_v43_ x26_v42_ ⇒
        ∀x13_v41_.
          (x27_v43_ = NONE ⇒ T ∧ infer_ps_side a0 a1 x26_v42_ a3) ∧
          (x27_v43_ = SOME x13_v41_ ⇒
           ∀x12_v40_ x11_v39_.
             lookup_st_ex a0 «constructor» x13_v41_ a1.inf_c a3 = (x12_v40_,x11_v39_) ⇒
             ∀x10_v37_.
               x12_v40_ = M_success x10_v37_ ⇒
               ∀x9_v36_ x8_v35_.
                 (T ∧ infer_ps_side a0 a1 x26_v42_ x11_v39_) ∧
                 (infer_ps a0 a1 x26_v42_ x11_v39_ = (x9_v36_,x8_v35_) ⇒
                  ∀x7_v33_.
                    x9_v36_ = M_success x7_v33_ ⇒
                    ∀x6_v32_ x5_v31_.
                      n_fresh_uvar (LENGTH (FST x10_v37_)) x8_v35_ = (x6_v32_,x5_v31_) ⇒
                      ∀x4_v29_.
                        x6_v32_ = M_success x4_v29_ ⇒
                        ∀x3_v28_ x2_v27_.
                          (if LENGTH (FST x7_v33_) = LENGTH (FST (SND x10_v37_)) then (M_success (),x5_v31_)
                           else
                             (M_failure
                                (a0.loc,
                                 concat
                                   [«Constructor »; id_to_string x13_v41_; « given »; toString (LENGTH (FST x7_v33_));
                                    « arguments, but expected »; toString (LENGTH (FST (SND x10_v37_)))]),x5_v31_)) =
                          (x3_v28_,x2_v27_) ⇒
                          ∀x1_v25_.
                            x3_v28_ = M_success x1_v25_ ⇒
                            add_constraints_side a0 (FST x7_v33_)
                              (MAP (infer_type_subst (ZIP (FST x10_v37_,x4_v29_))) (FST (SND x10_v37_))) x2_v27_))) ∧
       (a2 = Pref x25_v48_ ⇒ T ∧ infer_p_side a0 a1 x25_v48_ a3) ∧
       (a2 = Pas x24_v54_ x23_v53_ ⇒ T ∧ infer_p_side a0 a1 x24_v54_ a3) ∧
       (a2 = Ptannot x22_v69_ x21_v68_ ⇒
        ∀x20_v67_ x19_v66_.
          (T ∧ infer_p_side a0 a1 x22_v69_ a3) ∧
          (infer_p a0 a1 x22_v69_ a3 = (x20_v67_,x19_v66_) ⇒
           ∀x18_v64_.
             x20_v67_ = M_success x18_v64_ ⇒
             ∀x17_v63_ x16_v62_.
               type_name_check_subst a0
                 (λx14_v55_.
                    concat
                      [«Type variable »; x14_v55_; « found in type annotation. »;
                       «Type variables are not supported in type annotations.»]) a1.inf_t [] x21_v68_ x19_v66_ =
               (x17_v63_,x16_v62_) ⇒
               ∀x15_v60_.
                 x17_v63_ = M_success x15_v60_ ⇒
                 add_constraint_side a0 (FST x18_v64_) (infer_type_subst [] x15_v60_) x16_v62_))) ∧
  ∀a4 a5 a6 a7.
    infer_ps_side a4 a5 a6 a7 ⇔
    ∀x5_v10_ x4_v9_.
      a6 = x5_v10_::x4_v9_ ⇒
      ∀x3_v8_ x2_v7_.
        (T ∧ infer_p_side a4 a5 x5_v10_ a7) ∧
        (infer_p a4 a5 x5_v10_ a7 = (x3_v8_,x2_v7_) ⇒
         ∀x1_v5_. x3_v8_ = M_success x1_v5_ ⇒ T ∧ infer_ps_side a4 a5 x4_v9_ x2_v7_) -/
mutual
def infer_p_side (a0 : loc_err_info) (a1 : inf_env) (a2 : pat) (a3 : infer_st) : Prop :=
  ∀ (x27_v43_ : Option («namespace».id mlstring mlstring)) (x26_v42_ : List pat) (x25_v48_ x24_v54_ : pat)
    (x23_v53_ : mlstring) (x22_v69_ : pat) (x21_v68_ : ast_t),
    (a2 = Pcon x27_v43_ x26_v42_ →
        ∀ (x13_v41_ : «namespace».id mlstring mlstring),
          (x27_v43_ = none → True ∧ infer_ps_side a0 a1 x26_v42_ a3) ∧
            (x27_v43_ = some x13_v41_ →
              ∀ (x12_v40_ : exc (List mlstring × List t × Nat) (Option locs × mlstring)) (x11_v39_ : infer_st),
                lookup_st_ex a0 (implode (lit "constructor")) x13_v41_ (inf_env.inf_c a1) a3 = (x12_v40_, x11_v39_) →
                  ∀ (x10_v37_ : List mlstring × List t × Nat),
                    x12_v40_ = M_success x10_v37_ →
                      ∀ (x9_v36_ : exc (List infer_t × List (mlstring × infer_t)) (Option locs × mlstring))
                        (x8_v35_ : infer_st),
                        (True ∧ infer_ps_side a0 a1 x26_v42_ x11_v39_) ∧
                          (infer_ps a0 a1 x26_v42_ x11_v39_ = (x9_v36_, x8_v35_) →
                            ∀ (x7_v33_ : List infer_t × List (mlstring × infer_t)),
                              x9_v36_ = M_success x7_v33_ →
                                ∀ (x6_v32_ : exc (List infer_t) (Option locs × mlstring)) (x5_v31_ : infer_st),
                                  n_fresh_uvar (LENGTH (Prod.fst x10_v37_)) x8_v35_ = (x6_v32_, x5_v31_) →
                                    ∀ (x4_v29_ : List infer_t),
                                      x6_v32_ = M_success x4_v29_ →
                                        ∀ (x3_v28_ : exc Unit (Option locs × mlstring)) (x2_v27_ : infer_st),
                                          (if LENGTH (Prod.fst x7_v33_) = LENGTH (Prod.fst (Prod.snd x10_v37_)) then
                                                (M_success PUnit.unit, x5_v31_)
                                              else
                                                (M_failure
                                                    (loc_err_info.loc a0,
                                                      concat
                                                        [implode (lit "Constructor "), id_to_string x13_v41_,
                                                          implode (lit " given "),
                                                          num_to_str (LENGTH (Prod.fst x7_v33_)),
                                                          implode (lit " arguments, but expected "),
                                                          num_to_str (LENGTH (Prod.fst (Prod.snd x10_v37_)))]),
                                                  x5_v31_)) =
                                              (x3_v28_, x2_v27_) →
                                            ∀ (x1_v25_ : Unit),
                                              x3_v28_ = M_success x1_v25_ →
                                                add_constraints_side a0 (Prod.fst x7_v33_)
                                                  (MAP (infer_type_subst (ZIP (Prod.fst x10_v37_, x4_v29_)))
                                                    (Prod.fst (Prod.snd x10_v37_)))
                                                  x2_v27_))) ∧
      (a2 = Pref x25_v48_ → True ∧ infer_p_side a0 a1 x25_v48_ a3) ∧
        (a2 = Pas x24_v54_ x23_v53_ → True ∧ infer_p_side a0 a1 x24_v54_ a3) ∧
          (a2 = Ptannot x22_v69_ x21_v68_ →
            ∀ (x20_v67_ : exc (infer_t × List (mlstring × infer_t)) (Option locs × mlstring)) (x19_v66_ : infer_st),
              (True ∧ infer_p_side a0 a1 x22_v69_ a3) ∧
                (infer_p a0 a1 x22_v69_ a3 = (x20_v67_, x19_v66_) →
                  ∀ (x18_v64_ : infer_t × List (mlstring × infer_t)),
                    x20_v67_ = M_success x18_v64_ →
                      ∀ (x17_v63_ : exc t (Option locs × mlstring)) (x16_v62_ : infer_st),
                        type_name_check_subst a0
                              (fun x14_v55_ =>
                                concat
                                  [implode (lit "Type variable "), x14_v55_,
                                    implode (lit " found in type annotation. "),
                                    implode (lit "Type variables are not supported in type annotations.")])
                              (inf_env.inf_t a1) [] x21_v68_ x19_v66_ =
                            (x17_v63_, x16_v62_) →
                          ∀ (x15_v60_ : t),
                            x17_v63_ = M_success x15_v60_ →
                              add_constraint_side a0 (Prod.fst x18_v64_) (infer_type_subst [] x15_v60_) x16_v62_))
def infer_ps_side (a4 : loc_err_info) (a5 : inf_env) (a6 : List pat) (a7 : infer_st) : Prop :=
  ∀ (x5_v10_ : pat) (x4_v9_ : List pat),
    a6 = x5_v10_ :: x4_v9_ →
      ∀ (x3_v8_ : exc (infer_t × List (mlstring × infer_t)) (Option locs × mlstring)) (x2_v7_ : infer_st),
        (True ∧ infer_p_side a4 a5 x5_v10_ a7) ∧
          (infer_p a4 a5 x5_v10_ a7 = (x3_v8_, x2_v7_) →
            ∀ (x1_v5_ : infer_t × List (mlstring × infer_t)),
              x3_v8_ = M_success x1_v5_ → True ∧ infer_ps_side a4 a5 x4_v9_ x2_v7_)
end

/- HOL4: (∀a0 a1 a2 a3 a4.
     infer_shape_side a0 a1 a2 a3 a4 ⇔
     ∀x19_v1_ x18_v6_ x17_v15_ x16_v24_.
       (a2 = PrimA x19_v1_ ⇒ add_constraint_side a0 a3 (Infer_Tapp [] (t_num_of x19_v1_)) a4) ∧
       (a2 = ConsA x18_v6_ ⇒
        ∀x3_v5_ x2_v4_.
          infer_p_side a0 a1 (Pcon (SOME x18_v6_) (REPLICATE (ienv_con_arity a1 x18_v6_) Pany)) a4 ∧
          (infer_p a0 a1 (Pcon (SOME x18_v6_) (REPLICATE (ienv_con_arity a1 x18_v6_) Pany)) a4 = (x3_v5_,x2_v4_) ⇒
           ∀x1_v2_. x3_v5_ = M_success x1_v2_ ⇒ add_constraint_side a0 a3 (FST x1_v2_) x2_v4_)) ∧
       (a2 = TupleA x17_v15_ ⇒
        ∀x9_v14_ x8_v13_.
          n_fresh_uvar (LENGTH x17_v15_) a4 = (x9_v14_,x8_v13_) ⇒
          ∀x7_v11_.
            x9_v14_ = M_success x7_v11_ ⇒
            ∀x6_v10_ x5_v9_.
              add_constraint_side a0 a3 (Infer_Tapp x7_v11_ Ttup_num) x8_v13_ ∧
              (add_constraint a0 a3 (Infer_Tapp x7_v11_ Ttup_num) x8_v13_ = (x6_v10_,x5_v9_) ⇒
               ∀x4_v7_. x6_v10_ = M_success x4_v7_ ⇒ T ∧ infer_shapes_side a0 a1 x17_v15_ x7_v11_ x5_v9_)) ∧
       (a2 = ListA x16_v24_ ⇒
        ∀x15_v23_ x14_v22_.
          fresh_uvar a4 = (x15_v23_,x14_v22_) ⇒
          ∀x13_v20_.
            x15_v23_ = M_success x13_v20_ ⇒
            ∀x12_v19_ x11_v18_.
              add_constraint_side a0 a3 (Infer_Tapp [x13_v20_] Tlist_num) x14_v22_ ∧
              (add_constraint a0 a3 (Infer_Tapp [x13_v20_] Tlist_num) x14_v22_ = (x12_v19_,x11_v18_) ⇒
               ∀x10_v16_. x12_v19_ = M_success x10_v16_ ⇒ T ∧ infer_shape_side a0 a1 x16_v24_ x13_v20_ x11_v18_))) ∧
  ∀a5 a6 a7 a8 a9.
    infer_shapes_side a5 a6 a7 a8 a9 ⇔
    ∀x7_v10_ x6_v9_.
      a7 = x7_v10_::x6_v9_ ⇒
      ∀x5_v8_ x4_v7_.
        a8 = x5_v8_::x4_v7_ ⇒
        ∀x3_v6_ x2_v5_.
          (T ∧ infer_shape_side a5 a6 x7_v10_ x5_v8_ a9) ∧
          (infer_shape a5 a6 x7_v10_ x5_v8_ a9 = (x3_v6_,x2_v5_) ⇒
           ∀x1_v3_. x3_v6_ = M_success x1_v3_ ⇒ T ∧ infer_shapes_side a5 a6 x6_v9_ x4_v7_ x2_v5_) -/
mutual
def infer_shape_side (a0 : loc_err_info) (a1 : inf_env) (a2 : shape_assert) (a3 : infer_t) (a4 : infer_st) : Prop :=
  ∀ (x19_v1_ : prim_type) (x18_v6_ : «namespace».id mlstring mlstring) (x17_v15_ : List shape_assert)
    (x16_v24_ : shape_assert),
    (a2 = PrimA x19_v1_ → add_constraint_side a0 a3 (Infer_Tapp [] (t_num_of x19_v1_)) a4) ∧
      (a2 = ConsA x18_v6_ →
          ∀ (x3_v5_ : exc (infer_t × List (mlstring × infer_t)) (Option locs × mlstring)) (x2_v4_ : infer_st),
            infer_p_side a0 a1 (Pcon (some x18_v6_) (REPLICATE (ienv_con_arity a1 x18_v6_) Pany)) a4 ∧
              (infer_p a0 a1 (Pcon (some x18_v6_) (REPLICATE (ienv_con_arity a1 x18_v6_) Pany)) a4 = (x3_v5_, x2_v4_) →
                ∀ (x1_v2_ : infer_t × List (mlstring × infer_t)),
                  x3_v5_ = M_success x1_v2_ → add_constraint_side a0 a3 (Prod.fst x1_v2_) x2_v4_)) ∧
        (a2 = TupleA x17_v15_ →
            ∀ (x9_v14_ : exc (List infer_t) (Option locs × mlstring)) (x8_v13_ : infer_st),
              n_fresh_uvar (LENGTH x17_v15_) a4 = (x9_v14_, x8_v13_) →
                ∀ (x7_v11_ : List infer_t),
                  x9_v14_ = M_success x7_v11_ →
                    ∀ (x6_v10_ : exc Unit (Option locs × mlstring)) (x5_v9_ : infer_st),
                      add_constraint_side a0 a3 (Infer_Tapp x7_v11_ Ttup_num) x8_v13_ ∧
                        (add_constraint a0 a3 (Infer_Tapp x7_v11_ Ttup_num) x8_v13_ = (x6_v10_, x5_v9_) →
                          ∀ (x4_v7_ : Unit),
                            x6_v10_ = M_success x4_v7_ → True ∧ infer_shapes_side a0 a1 x17_v15_ x7_v11_ x5_v9_)) ∧
          (a2 = ListA x16_v24_ →
            ∀ (x15_v23_ : exc infer_t (Option locs × mlstring)) (x14_v22_ : infer_st),
              fresh_uvar a4 = (x15_v23_, x14_v22_) →
                ∀ (x13_v20_ : infer_t),
                  x15_v23_ = M_success x13_v20_ →
                    ∀ (x12_v19_ : exc Unit (Option locs × mlstring)) (x11_v18_ : infer_st),
                      add_constraint_side a0 a3 (Infer_Tapp [x13_v20_] Tlist_num) x14_v22_ ∧
                        (add_constraint a0 a3 (Infer_Tapp [x13_v20_] Tlist_num) x14_v22_ = (x12_v19_, x11_v18_) →
                          ∀ (x10_v16_ : Unit),
                            x12_v19_ = M_success x10_v16_ → True ∧ infer_shape_side a0 a1 x16_v24_ x13_v20_ x11_v18_))
def infer_shapes_side (a5 : loc_err_info) (a6 : inf_env) (a7 : List shape_assert) (a8 : List infer_t) (a9 : infer_st) : Prop :=
  ∀ (x7_v10_ : shape_assert) (x6_v9_ : List shape_assert),
    a7 = x7_v10_ :: x6_v9_ →
      ∀ (x5_v8_ : infer_t) (x4_v7_ : List infer_t),
        a8 = x5_v8_ :: x4_v7_ →
          ∀ (x3_v6_ : exc Unit (Option locs × mlstring)) (x2_v5_ : infer_st),
            (True ∧ infer_shape_side a5 a6 x7_v10_ x5_v8_ a9) ∧
              (infer_shape a5 a6 x7_v10_ x5_v8_ a9 = (x3_v6_, x2_v5_) →
                ∀ (x1_v3_ : Unit), x3_v6_ = M_success x1_v3_ → True ∧ infer_shapes_side a5 a6 x6_v9_ x4_v7_ x2_v5_)
end

/- HOL4: ∀v511 v512 v514 v513.
    constrain_op_side v511 v512 v514 v513 ⇔
    ∀v509 v508.
      op_simple_constraints v512 = (v509,v508) ⇒
      ∀v507 v506.
        v508 = (v507,v506) ⇒
        (v509 ∧ LENGTH v514 = LENGTH v507 ⇒ add_constraints_side v511 v514 v507 v513) ∧
        (¬v509 ⇒
         (∀p_1 p_2. Equality = v512 ∧ [p_1; p_2] = v514 ⇒ add_constraint_side v511 p_1 p_2 v513) ∧
         ((∀p_1 p_2. Equality ≠ v512 ∨ [p_1; p_2] ≠ v514) ⇒
          (∀p_1 p_2. PolyCompare = v512 ∧ [p_1; p_2] = v514 ⇒ add_constraint_side v511 p_1 p_2 v513) ∧
          ((∀p_1 p_2. PolyCompare ≠ v512 ∨ [p_1; p_2] ≠ v514) ⇒
           (∀p_1 p_2. PtrEq = v512 ∧ [p_1; p_2] = v514 ⇒ add_constraint_side v511 p_1 p_2 v513) ∧
           ((∀p_1 p_2. PtrEq ≠ v512 ∨ [p_1; p_2] ≠ v514) ⇒
            (∀p_1 p_2.
               Opapp = v512 ∧ [p_1; p_2] = v514 ⇒
               ∀v57 v56.
                 fresh_uvar v513 = (v57,v56) ⇒
                 ∀v54. v57 = M_success v54 ⇒ add_constraint_side v511 p_1 (Infer_Tapp [p_2; v54] Tfn_num) v56) ∧
            ((∀p_1 p_2. Opapp ≠ v512 ∨ [p_1; p_2] ≠ v514) ⇒
             (∀p_1 p_2.
                Opassign = v512 ∧ [p_1; p_2] = v514 ⇒ add_constraint_side v511 p_1 (Infer_Tapp [p_2] Tref_num) v513) ∧
             ((∀p_1 p_2. Opassign ≠ v512 ∨ [p_1; p_2] ≠ v514) ∧ (∀vars. Opref ≠ v512 ∨ [vars] ≠ v514) ⇒
              (∀vars.
                 Opderef = v512 ∧ [vars] = v514 ⇒
                 ∀v86 v85.
                   fresh_uvar v513 = (v86,v85) ⇒
                   ∀v83. v86 = M_success v83 ⇒ add_constraint_side v511 vars (Infer_Tapp [v83] Tref_num) v85) ∧
              ((∀vars. Opderef ≠ v512 ∨ [vars] ≠ v514) ⇒
               (∀p_1 p_1' p_2.
                  CopyVecVec = v512 ∧ [p_1; p_1'; p_2] = v514 ⇒
                  ∀v113 v112.
                    fresh_uvar v513 = (v113,v112) ⇒
                    ∀v110.
                      v113 = M_success v110 ⇒
                      ∀v109 v108.
                        add_constraint_side v511 p_1 (Infer_Tapp [v110] Tvector_num) v112 ∧
                        (add_constraint v511 p_1 (Infer_Tapp [v110] Tvector_num) v112 = (v109,v108) ⇒
                         v109 = M_success () ⇒
                         ∀v105 v104.
                           add_constraint_side v511 p_1' (Infer_Tapp [] Tint_num) v108 ∧
                           (add_constraint v511 p_1' (Infer_Tapp [] Tint_num) v108 = (v105,v104) ⇒
                            v105 = M_success () ⇒
                            add_constraint_side v511 p_2 (Infer_Tapp [] Tint_num) v104))) ∧
               ((∀p_1 p_1' p_2. CopyVecVec ≠ v512 ∨ [p_1; p_1'; p_2] ≠ v514) ⇒
                (∀p_1 p_1' p_1'' p_1'³' p_2.
                   CopyVecArr = v512 ∧ [p_1; p_1'; p_1''; p_1'³'; p_2] = v514 ⇒
                   ∀v160 v159.
                     fresh_uvar v513 = (v160,v159) ⇒
                     ∀v157.
                       v160 = M_success v157 ⇒
                       ∀v156 v155.
                         add_constraint_side v511 p_1 (Infer_Tapp [v157] Tvector_num) v159 ∧
                         (add_constraint v511 p_1 (Infer_Tapp [v157] Tvector_num) v159 = (v156,v155) ⇒
                          v156 = M_success () ⇒
                          ∀v152 v151.
                            add_constraint_side v511 p_1' (Infer_Tapp [] Tint_num) v155 ∧
                            (add_constraint v511 p_1' (Infer_Tapp [] Tint_num) v155 = (v152,v151) ⇒
                             v152 = M_success () ⇒
                             ∀v148 v147.
                               add_constraint_side v511 p_1'' (Infer_Tapp [] Tint_num) v151 ∧
                               (add_constraint v511 p_1'' (Infer_Tapp [] Tint_num) v151 = (v148,v147) ⇒
                                v148 = M_success () ⇒
                                ∀v144 v143.
                                  add_constraint_side v511 p_1'³' (Infer_Tapp [v157] Tarray_num) v147 ∧
                                  (add_constraint v511 p_1'³' (Infer_Tapp [v157] Tarray_num) v147 = (v144,v143) ⇒
                                   v144 = M_success () ⇒
                                   add_constraint_side v511 p_2 (Infer_Tapp [] Tint_num) v143))))) ∧
                ((∀p_1 p_1' p_1'' p_1'³' p_2. CopyVecArr ≠ v512 ∨ [p_1; p_1'; p_1''; p_1'³'; p_2] ≠ v514) ⇒
                 (∀p_1 p_1' p_2.
                    CopyArrVec = v512 ∧ [p_1; p_1'; p_2] = v514 ⇒
                    ∀v195 v194.
                      fresh_uvar v513 = (v195,v194) ⇒
                      ∀v192.
                        v195 = M_success v192 ⇒
                        ∀v191 v190.
                          add_constraint_side v511 p_1 (Infer_Tapp [v192] Tarray_num) v194 ∧
                          (add_constraint v511 p_1 (Infer_Tapp [v192] Tarray_num) v194 = (v191,v190) ⇒
                           v191 = M_success () ⇒
                           ∀v187 v186.
                             add_constraint_side v511 p_1' (Infer_Tapp [] Tint_num) v190 ∧
                             (add_constraint v511 p_1' (Infer_Tapp [] Tint_num) v190 = (v187,v186) ⇒
                              v187 = M_success () ⇒
                              add_constraint_side v511 p_2 (Infer_Tapp [] Tint_num) v186))) ∧
                 ((∀p_1 p_1' p_2. CopyArrVec ≠ v512 ∨ [p_1; p_1'; p_2] ≠ v514) ⇒
                  (∀p_1 p_1' p_1'' p_1'³' p_2.
                     CopyArrArr = v512 ∧ [p_1; p_1'; p_1''; p_1'³'; p_2] = v514 ⇒
                     ∀v242 v241.
                       fresh_uvar v513 = (v242,v241) ⇒
                       ∀v239.
                         v242 = M_success v239 ⇒
                         ∀v238 v237.
                           add_constraint_side v511 p_1 (Infer_Tapp [v239] Tarray_num) v241 ∧
                           (add_constraint v511 p_1 (Infer_Tapp [v239] Tarray_num) v241 = (v238,v237) ⇒
                            v238 = M_success () ⇒
                            ∀v234 v233.
                              add_constraint_side v511 p_1' (Infer_Tapp [] Tint_num) v237 ∧
                              (add_constraint v511 p_1' (Infer_Tapp [] Tint_num) v237 = (v234,v233) ⇒
                               v234 = M_success () ⇒
                               ∀v230 v229.
                                 add_constraint_side v511 p_1'' (Infer_Tapp [] Tint_num) v233 ∧
                                 (add_constraint v511 p_1'' (Infer_Tapp [] Tint_num) v233 = (v230,v229) ⇒
                                  v230 = M_success () ⇒
                                  ∀v226 v225.
                                    add_constraint_side v511 p_1'³' (Infer_Tapp [v239] Tarray_num) v229 ∧
                                    (add_constraint v511 p_1'³' (Infer_Tapp [v239] Tarray_num) v229 = (v226,v225) ⇒
                                     v226 = M_success () ⇒
                                     add_constraint_side v511 p_2 (Infer_Tapp [] Tint_num) v225))))) ∧
                  ((∀p_1 p_1' p_1'' p_1'³' p_2. CopyArrArr ≠ v512 ∨ [p_1; p_1'; p_1''; p_1'³'; p_2] ≠ v514) ⇒
                   (∀vars.
                      VfromList = v512 ∧ [vars] = v514 ⇒
                      ∀v261 v260.
                        fresh_uvar v513 = (v261,v260) ⇒
                        ∀v258. v261 = M_success v258 ⇒ add_constraint_side v511 vars (Infer_Tapp [v258] Tlist_num) v260) ∧
                   ((∀vars. VfromList ≠ v512 ∨ [vars] ≠ v514) ⇒
                    (∀p_1 p_2.
                       Vsub = v512 ∧ [p_1; p_2] = v514 ⇒
                       ∀v280 v279.
                         fresh_uvar v513 = (v280,v279) ⇒
                         ∀v277.
                           v280 = M_success v277 ⇒
                           ∀v276 v275.
                             add_constraint_side v511 p_1 (Infer_Tapp [v277] Tvector_num) v279 ∧
                             (add_constraint v511 p_1 (Infer_Tapp [v277] Tvector_num) v279 = (v276,v275) ⇒
                              v276 = M_success () ⇒
                              add_constraint_side v511 p_2 (Infer_Tapp [] Tint_num) v275)) ∧
                    ((∀p_1 p_2. Vsub ≠ v512 ∨ [p_1; p_2] ≠ v514) ⇒
                     (∀vars.
                        Vlength = v512 ∧ [vars] = v514 ⇒
                        ∀v293 v292.
                          fresh_uvar v513 = (v293,v292) ⇒
                          ∀v290.
                            v293 = M_success v290 ⇒ add_constraint_side v511 vars (Infer_Tapp [v290] Tvector_num) v292) ∧
                     ((∀vars. Vlength ≠ v512 ∨ [vars] ≠ v514) ⇒
                      (∀p_1 p_2.
                         Aalloc = v512 ∧ [p_1; p_2] = v514 ⇒ add_constraint_side v511 p_1 (Infer_Tapp [] Tint_num) v513) ∧
                      ((∀p_1 p_2. Aalloc ≠ v512 ∨ [p_1; p_2] ≠ v514) ⇒
                       (∀vars.
                          AallocEmpty = v512 ∧ [vars] = v514 ⇒
                          ∀v317 v316.
                            fresh_uvar v513 = (v317,v316) ⇒
                            ∀v314. v317 = M_success v314 ⇒ add_constraint_side v511 vars (Infer_Tapp [] Ttup_num) v316) ∧
                       ((∀vars. AallocEmpty ≠ v512 ∨ [vars] ≠ v514) ⇒
                        (∀p_1 p_2.
                           Asub = v512 ∧ [p_1; p_2] = v514 ⇒
                           ∀v336 v335.
                             fresh_uvar v513 = (v336,v335) ⇒
                             ∀v333.
                               v336 = M_success v333 ⇒
                               ∀v332 v331.
                                 add_constraint_side v511 p_1 (Infer_Tapp [v333] Tarray_num) v335 ∧
                                 (add_constraint v511 p_1 (Infer_Tapp [v333] Tarray_num) v335 = (v332,v331) ⇒
                                  v332 = M_success () ⇒
                                  add_constraint_side v511 p_2 (Infer_Tapp [] Tint_num) v331)) ∧
                        ((∀p_1 p_2. Asub ≠ v512 ∨ [p_1; p_2] ≠ v514) ⇒
                         (∀vars.
                            Alength = v512 ∧ [vars] = v514 ⇒
                            ∀v349 v348.
                              fresh_uvar v513 = (v349,v348) ⇒
                              ∀v346.
                                v349 = M_success v346 ⇒
                                add_constraint_side v511 vars (Infer_Tapp [v346] Tarray_num) v348) ∧
                         ((∀vars. Alength ≠ v512 ∨ [vars] ≠ v514) ⇒
                          (∀p_1 p_1' p_2.
                             Aupdate = v512 ∧ [p_1; p_1'; p_2] = v514 ⇒
                             ∀v368 v367.
                               add_constraint_side v511 p_1 (Infer_Tapp [p_2] Tarray_num) v513 ∧
                               (add_constraint v511 p_1 (Infer_Tapp [p_2] Tarray_num) v513 = (v368,v367) ⇒
                                v368 = M_success () ⇒
                                add_constraint_side v511 p_1' (Infer_Tapp [] Tint_num) v367)) ∧
                          ((∀p_1 p_1' p_2. Aupdate ≠ v512 ∨ [p_1; p_1'; p_2] ≠ v514) ⇒
                           ∀p_1 p_2.
                             ListAppend = v512 ∧ [p_1; p_2] = v514 ⇒
                             ∀v391 v390.
                               fresh_uvar v513 = (v391,v390) ⇒
                               ∀v388.
                                 v391 = M_success v388 ⇒
                                 ∀v387 v386.
                                   add_constraint_side v511 p_1 (Infer_Tapp [v388] Tlist_num) v390 ∧
                                   (add_constraint v511 p_1 (Infer_Tapp [v388] Tlist_num) v390 = (v387,v386) ⇒
                                    v387 = M_success () ⇒
                                    add_constraint_side v511 p_2 (Infer_Tapp [v388] Tlist_num) v386)))))))))))))))))))) -/
def constrain_op_side (v511 : loc_err_info) (v512 : op) (v514 : List infer_t) (v513 : infer_st) : Prop :=
  ∀ (v509 : Prop) (v508 : List infer_t × infer_t),
    op_simple_constraints v512 = (v509, v508) →
      ∀ (v507 : List infer_t) (v506 : infer_t),
        v508 = (v507, v506) →
          (v509 ∧ LENGTH v514 = LENGTH v507 → add_constraints_side v511 v514 v507 v513) ∧
            (¬v509 →
              (∀ (p_1 p_2 : infer_t), Equality = v512 ∧ [p_1, p_2] = v514 → add_constraint_side v511 p_1 p_2 v513) ∧
                ((∀ (p_1 p_2 : infer_t), ¬Equality = v512 ∨ ¬[p_1, p_2] = v514) →
                  (∀ (p_1 p_2 : infer_t),
                      PolyCompare = v512 ∧ [p_1, p_2] = v514 → add_constraint_side v511 p_1 p_2 v513) ∧
                    ((∀ (p_1 p_2 : infer_t), ¬PolyCompare = v512 ∨ ¬[p_1, p_2] = v514) →
                      (∀ (p_1 p_2 : infer_t),
                          PtrEq = v512 ∧ [p_1, p_2] = v514 → add_constraint_side v511 p_1 p_2 v513) ∧
                        ((∀ (p_1 p_2 : infer_t), ¬PtrEq = v512 ∨ ¬[p_1, p_2] = v514) →
                          (∀ (p_1 p_2 : infer_t),
                              Opapp = v512 ∧ [p_1, p_2] = v514 →
                                ∀ (v57 : exc infer_t (Option locs × mlstring)) (v56 : infer_st),
                                  fresh_uvar v513 = (v57, v56) →
                                    ∀ (v54 : infer_t),
                                      v57 = M_success v54 →
                                        add_constraint_side v511 p_1 (Infer_Tapp [p_2, v54] Tfn_num) v56) ∧
                            ((∀ (p_1 p_2 : infer_t), ¬Opapp = v512 ∨ ¬[p_1, p_2] = v514) →
                              (∀ (p_1 p_2 : infer_t),
                                  Opassign = v512 ∧ [p_1, p_2] = v514 →
                                    add_constraint_side v511 p_1 (Infer_Tapp [p_2] Tref_num) v513) ∧
                                (((∀ (p_1 p_2 : infer_t), ¬Opassign = v512 ∨ ¬[p_1, p_2] = v514) ∧
                                    ∀ (vars : infer_t), ¬Opref = v512 ∨ ¬[vars] = v514) →
                                  (∀ (vars : infer_t),
                                      Opderef = v512 ∧ [vars] = v514 →
                                        ∀ (v86 : exc infer_t (Option locs × mlstring)) (v85 : infer_st),
                                          fresh_uvar v513 = (v86, v85) →
                                            ∀ (v83 : infer_t),
                                              v86 = M_success v83 →
                                                add_constraint_side v511 vars (Infer_Tapp [v83] Tref_num) v85) ∧
                                    ((∀ (vars : infer_t), ¬Opderef = v512 ∨ ¬[vars] = v514) →
                                      (∀ (p_1 p_1' p_2 : infer_t),
                                          CopyVecVec = v512 ∧ [p_1, p_1', p_2] = v514 →
                                            ∀ (v113 : exc infer_t (Option locs × mlstring)) (v112 : infer_st),
                                              fresh_uvar v513 = (v113, v112) →
                                                ∀ (v110 : infer_t),
                                                  v113 = M_success v110 →
                                                    ∀ (v109 : exc Unit (Option locs × mlstring)) (v108 : infer_st),
                                                      add_constraint_side v511 p_1 (Infer_Tapp [v110] Tvector_num)
                                                          v112 ∧
                                                        (add_constraint v511 p_1 (Infer_Tapp [v110] Tvector_num) v112 =
                                                            (v109, v108) →
                                                          v109 = M_success PUnit.unit →
                                                            ∀ (v105 : exc Unit (Option locs × mlstring))
                                                              (v104 : infer_st),
                                                              add_constraint_side v511 p_1' (Infer_Tapp [] Tint_num)
                                                                  v108 ∧
                                                                (add_constraint v511 p_1' (Infer_Tapp [] Tint_num)
                                                                      v108 =
                                                                    (v105, v104) →
                                                                  v105 = M_success PUnit.unit →
                                                                    add_constraint_side v511 p_2
                                                                      (Infer_Tapp [] Tint_num) v104))) ∧
                                        ((∀ (p_1 p_1' p_2 : infer_t), ¬CopyVecVec = v512 ∨ ¬[p_1, p_1', p_2] = v514) →
                                          (∀ (p_1 p_1' p_1'' p_1''' p_2 : infer_t),
                                              CopyVecArr = v512 ∧ [p_1, p_1', p_1'', p_1''', p_2] = v514 →
                                                ∀ (v160 : exc infer_t (Option locs × mlstring)) (v159 : infer_st),
                                                  fresh_uvar v513 = (v160, v159) →
                                                    ∀ (v157 : infer_t),
                                                      v160 = M_success v157 →
                                                        ∀ (v156 : exc Unit (Option locs × mlstring)) (v155 : infer_st),
                                                          add_constraint_side v511 p_1 (Infer_Tapp [v157] Tvector_num)
                                                              v159 ∧
                                                            (add_constraint v511 p_1 (Infer_Tapp [v157] Tvector_num)
                                                                  v159 =
                                                                (v156, v155) →
                                                              v156 = M_success PUnit.unit →
                                                                ∀ (v152 : exc Unit (Option locs × mlstring))
                                                                  (v151 : infer_st),
                                                                  add_constraint_side v511 p_1' (Infer_Tapp [] Tint_num)
                                                                      v155 ∧
                                                                    (add_constraint v511 p_1' (Infer_Tapp [] Tint_num)
                                                                          v155 =
                                                                        (v152, v151) →
                                                                      v152 = M_success PUnit.unit →
                                                                        ∀ (v148 : exc Unit (Option locs × mlstring))
                                                                          (v147 : infer_st),
                                                                          add_constraint_side v511 p_1''
                                                                              (Infer_Tapp [] Tint_num) v151 ∧
                                                                            (add_constraint v511 p_1''
                                                                                  (Infer_Tapp [] Tint_num) v151 =
                                                                                (v148, v147) →
                                                                              v148 = M_success PUnit.unit →
                                                                                ∀
                                                                                  (v144 :
                                                                                    exc Unit (Option locs × mlstring))
                                                                                  (v143 : infer_st),
                                                                                  add_constraint_side v511 p_1'''
                                                                                      (Infer_Tapp [v157] Tarray_num)
                                                                                      v147 ∧
                                                                                    (add_constraint v511 p_1'''
                                                                                          (Infer_Tapp [v157] Tarray_num)
                                                                                          v147 =
                                                                                        (v144, v143) →
                                                                                      v144 = M_success PUnit.unit →
                                                                                        add_constraint_side v511 p_2
                                                                                          (Infer_Tapp [] Tint_num)
                                                                                          v143))))) ∧
                                            ((∀ (p_1 p_1' p_1'' p_1''' p_2 : infer_t),
                                                ¬CopyVecArr = v512 ∨ ¬[p_1, p_1', p_1'', p_1''', p_2] = v514) →
                                              (∀ (p_1 p_1' p_2 : infer_t),
                                                  CopyArrVec = v512 ∧ [p_1, p_1', p_2] = v514 →
                                                    ∀ (v195 : exc infer_t (Option locs × mlstring)) (v194 : infer_st),
                                                      fresh_uvar v513 = (v195, v194) →
                                                        ∀ (v192 : infer_t),
                                                          v195 = M_success v192 →
                                                            ∀ (v191 : exc Unit (Option locs × mlstring))
                                                              (v190 : infer_st),
                                                              add_constraint_side v511 p_1
                                                                  (Infer_Tapp [v192] Tarray_num) v194 ∧
                                                                (add_constraint v511 p_1 (Infer_Tapp [v192] Tarray_num)
                                                                      v194 =
                                                                    (v191, v190) →
                                                                  v191 = M_success PUnit.unit →
                                                                    ∀ (v187 : exc Unit (Option locs × mlstring))
                                                                      (v186 : infer_st),
                                                                      add_constraint_side v511 p_1'
                                                                          (Infer_Tapp [] Tint_num) v190 ∧
                                                                        (add_constraint v511 p_1'
                                                                              (Infer_Tapp [] Tint_num) v190 =
                                                                            (v187, v186) →
                                                                          v187 = M_success PUnit.unit →
                                                                            add_constraint_side v511 p_2
                                                                              (Infer_Tapp [] Tint_num) v186))) ∧
                                                ((∀ (p_1 p_1' p_2 : infer_t),
                                                    ¬CopyArrVec = v512 ∨ ¬[p_1, p_1', p_2] = v514) →
                                                  (∀ (p_1 p_1' p_1'' p_1''' p_2 : infer_t),
                                                      CopyArrArr = v512 ∧ [p_1, p_1', p_1'', p_1''', p_2] = v514 →
                                                        ∀ (v242 : exc infer_t (Option locs × mlstring))
                                                          (v241 : infer_st),
                                                          fresh_uvar v513 = (v242, v241) →
                                                            ∀ (v239 : infer_t),
                                                              v242 = M_success v239 →
                                                                ∀ (v238 : exc Unit (Option locs × mlstring))
                                                                  (v237 : infer_st),
                                                                  add_constraint_side v511 p_1
                                                                      (Infer_Tapp [v239] Tarray_num) v241 ∧
                                                                    (add_constraint v511 p_1
                                                                          (Infer_Tapp [v239] Tarray_num) v241 =
                                                                        (v238, v237) →
                                                                      v238 = M_success PUnit.unit →
                                                                        ∀ (v234 : exc Unit (Option locs × mlstring))
                                                                          (v233 : infer_st),
                                                                          add_constraint_side v511 p_1'
                                                                              (Infer_Tapp [] Tint_num) v237 ∧
                                                                            (add_constraint v511 p_1'
                                                                                  (Infer_Tapp [] Tint_num) v237 =
                                                                                (v234, v233) →
                                                                              v234 = M_success PUnit.unit →
                                                                                ∀
                                                                                  (v230 :
                                                                                    exc Unit (Option locs × mlstring))
                                                                                  (v229 : infer_st),
                                                                                  add_constraint_side v511 p_1''
                                                                                      (Infer_Tapp [] Tint_num) v233 ∧
                                                                                    (add_constraint v511 p_1''
                                                                                          (Infer_Tapp [] Tint_num)
                                                                                          v233 =
                                                                                        (v230, v229) →
                                                                                      v230 = M_success PUnit.unit →
                                                                                        ∀
                                                                                          (v226 :
                                                                                            exc Unit
                                                                                              (Option locs × mlstring))
                                                                                          (v225 : infer_st),
                                                                                          add_constraint_side v511
                                                                                              p_1'''
                                                                                              (Infer_Tapp [v239]
                                                                                                Tarray_num)
                                                                                              v229 ∧
                                                                                            (add_constraint v511 p_1'''
                                                                                                  (Infer_Tapp [v239]
                                                                                                    Tarray_num)
                                                                                                  v229 =
                                                                                                (v226, v225) →
                                                                                              v226 =
                                                                                                  M_success PUnit.unit →
                                                                                                add_constraint_side v511
                                                                                                  p_2
                                                                                                  (Infer_Tapp []
                                                                                                    Tint_num)
                                                                                                  v225))))) ∧
                                                    ((∀ (p_1 p_1' p_1'' p_1''' p_2 : infer_t),
                                                        ¬CopyArrArr = v512 ∨ ¬[p_1, p_1', p_1'', p_1''', p_2] = v514) →
                                                      (∀ (vars : infer_t),
                                                          VfromList = v512 ∧ [vars] = v514 →
                                                            ∀ (v261 : exc infer_t (Option locs × mlstring))
                                                              (v260 : infer_st),
                                                              fresh_uvar v513 = (v261, v260) →
                                                                ∀ (v258 : infer_t),
                                                                  v261 = M_success v258 →
                                                                    add_constraint_side v511 vars
                                                                      (Infer_Tapp [v258] Tlist_num) v260) ∧
                                                        ((∀ (vars : infer_t), ¬VfromList = v512 ∨ ¬[vars] = v514) →
                                                          (∀ (p_1 p_2 : infer_t),
                                                              Vsub = v512 ∧ [p_1, p_2] = v514 →
                                                                ∀ (v280 : exc infer_t (Option locs × mlstring))
                                                                  (v279 : infer_st),
                                                                  fresh_uvar v513 = (v280, v279) →
                                                                    ∀ (v277 : infer_t),
                                                                      v280 = M_success v277 →
                                                                        ∀ (v276 : exc Unit (Option locs × mlstring))
                                                                          (v275 : infer_st),
                                                                          add_constraint_side v511 p_1
                                                                              (Infer_Tapp [v277] Tvector_num) v279 ∧
                                                                            (add_constraint v511 p_1
                                                                                  (Infer_Tapp [v277] Tvector_num) v279 =
                                                                                (v276, v275) →
                                                                              v276 = M_success PUnit.unit →
                                                                                add_constraint_side v511 p_2
                                                                                  (Infer_Tapp [] Tint_num) v275)) ∧
                                                            ((∀ (p_1 p_2 : infer_t),
                                                                ¬Vsub = v512 ∨ ¬[p_1, p_2] = v514) →
                                                              (∀ (vars : infer_t),
                                                                  Vlength = v512 ∧ [vars] = v514 →
                                                                    ∀ (v293 : exc infer_t (Option locs × mlstring))
                                                                      (v292 : infer_st),
                                                                      fresh_uvar v513 = (v293, v292) →
                                                                        ∀ (v290 : infer_t),
                                                                          v293 = M_success v290 →
                                                                            add_constraint_side v511 vars
                                                                              (Infer_Tapp [v290] Tvector_num) v292) ∧
                                                                ((∀ (vars : infer_t),
                                                                    ¬Vlength = v512 ∨ ¬[vars] = v514) →
                                                                  (∀ (p_1 p_2 : infer_t),
                                                                      Aalloc = v512 ∧ [p_1, p_2] = v514 →
                                                                        add_constraint_side v511 p_1
                                                                          (Infer_Tapp [] Tint_num) v513) ∧
                                                                    ((∀ (p_1 p_2 : infer_t),
                                                                        ¬Aalloc = v512 ∨ ¬[p_1, p_2] = v514) →
                                                                      (∀ (vars : infer_t),
                                                                          AallocEmpty = v512 ∧ [vars] = v514 →
                                                                            ∀
                                                                              (v317 :
                                                                                exc infer_t (Option locs × mlstring))
                                                                              (v316 : infer_st),
                                                                              fresh_uvar v513 = (v317, v316) →
                                                                                ∀ (v314 : infer_t),
                                                                                  v317 = M_success v314 →
                                                                                    add_constraint_side v511 vars
                                                                                      (Infer_Tapp [] Ttup_num) v316) ∧
                                                                        ((∀ (vars : infer_t),
                                                                            ¬AallocEmpty = v512 ∨ ¬[vars] = v514) →
                                                                          (∀ (p_1 p_2 : infer_t),
                                                                              Asub = v512 ∧ [p_1, p_2] = v514 →
                                                                                ∀
                                                                                  (v336 :
                                                                                    exc infer_t
                                                                                      (Option locs × mlstring))
                                                                                  (v335 : infer_st),
                                                                                  fresh_uvar v513 = (v336, v335) →
                                                                                    ∀ (v333 : infer_t),
                                                                                      v336 = M_success v333 →
                                                                                        ∀
                                                                                          (v332 :
                                                                                            exc Unit
                                                                                              (Option locs × mlstring))
                                                                                          (v331 : infer_st),
                                                                                          add_constraint_side v511 p_1
                                                                                              (Infer_Tapp [v333]
                                                                                                Tarray_num)
                                                                                              v335 ∧
                                                                                            (add_constraint v511 p_1
                                                                                                  (Infer_Tapp [v333]
                                                                                                    Tarray_num)
                                                                                                  v335 =
                                                                                                (v332, v331) →
                                                                                              v332 =
                                                                                                  M_success PUnit.unit →
                                                                                                add_constraint_side v511
                                                                                                  p_2
                                                                                                  (Infer_Tapp []
                                                                                                    Tint_num)
                                                                                                  v331)) ∧
                                                                            ((∀ (p_1 p_2 : infer_t),
                                                                                ¬Asub = v512 ∨ ¬[p_1, p_2] = v514) →
                                                                              (∀ (vars : infer_t),
                                                                                  Alength = v512 ∧ [vars] = v514 →
                                                                                    ∀
                                                                                      (v349 :
                                                                                        exc infer_t
                                                                                          (Option locs × mlstring))
                                                                                      (v348 : infer_st),
                                                                                      fresh_uvar v513 = (v349, v348) →
                                                                                        ∀ (v346 : infer_t),
                                                                                          v349 = M_success v346 →
                                                                                            add_constraint_side v511
                                                                                              vars
                                                                                              (Infer_Tapp [v346]
                                                                                                Tarray_num)
                                                                                              v348) ∧
                                                                                ((∀ (vars : infer_t),
                                                                                    ¬Alength = v512 ∨ ¬[vars] = v514) →
                                                                                  (∀ (p_1 p_1' p_2 : infer_t),
                                                                                      Aupdate = v512 ∧
                                                                                          [p_1, p_1', p_2] = v514 →
                                                                                        ∀
                                                                                          (v368 :
                                                                                            exc Unit
                                                                                              (Option locs × mlstring))
                                                                                          (v367 : infer_st),
                                                                                          add_constraint_side v511 p_1
                                                                                              (Infer_Tapp [p_2]
                                                                                                Tarray_num)
                                                                                              v513 ∧
                                                                                            (add_constraint v511 p_1
                                                                                                  (Infer_Tapp [p_2]
                                                                                                    Tarray_num)
                                                                                                  v513 =
                                                                                                (v368, v367) →
                                                                                              v368 =
                                                                                                  M_success PUnit.unit →
                                                                                                add_constraint_side v511
                                                                                                  p_1'
                                                                                                  (Infer_Tapp []
                                                                                                    Tint_num)
                                                                                                  v367)) ∧
                                                                                    ((∀ (p_1 p_1' p_2 : infer_t),
                                                                                        ¬Aupdate = v512 ∨
                                                                                          ¬[p_1, p_1', p_2] = v514) →
                                                                                      ∀ (p_1 p_2 : infer_t),
                                                                                        ListAppend = v512 ∧
                                                                                            [p_1, p_2] = v514 →
                                                                                          ∀
                                                                                            (v391 :
                                                                                              exc infer_t
                                                                                                (Option locs ×
                                                                                                  mlstring))
                                                                                            (v390 : infer_st),
                                                                                            fresh_uvar v513 =
                                                                                                (v391, v390) →
                                                                                              ∀ (v388 : infer_t),
                                                                                                v391 = M_success v388 →
                                                                                                  ∀
                                                                                                    (v387 :
                                                                                                      exc Unit
                                                                                                        (Option locs ×
                                                                                                          mlstring))
                                                                                                    (v386 : infer_st),
                                                                                                    add_constraint_side
                                                                                                        v511 p_1
                                                                                                        (Infer_Tapp
                                                                                                          [v388]
                                                                                                          Tlist_num)
                                                                                                        v390 ∧
                                                                                                      (add_constraint
                                                                                                            v511 p_1
                                                                                                            (Infer_Tapp
                                                                                                              [v388]
                                                                                                              Tlist_num)
                                                                                                            v390 =
                                                                                                          (v387, v386) →
                                                                                                        v387 =
                                                                                                            M_success
                                                                                                              PUnit.unit →
                                                                                                          add_constraint_side
                                                                                                            v511 p_2
                                                                                                            (Infer_Tapp
                                                                                                              [v388]
                                                                                                              Tlist_num)
                                                                                                            v386))))))))))))))))))))

/- HOL4: (∀a0 a1 a2 a3.
     infer_e_side a0 a1 a2 a3 ⇔
     ∀x118_v13_ x117_v23_ x116_v22_ x115_v57_ x114_v56_ x113_v76_ x112_v75_ x111_v86_ x110_v85_ x109_v105_ x108_v104_
         x107_v103_ x106_v128_ x105_v127_ x104_v126_ x103_v142_ x102_v141_ x101_v153_ x100_v152_ x99_v151_ x98_v184_
         x97_v183_ x96_v199_ x95_v198_ x94_v201_ x93_v200_ x92_v207_ x91_v206_ x90_v217_ x89_v216_.
       (a2 = Raise x118_v13_ ⇒
        ∀x3_v12_ x2_v11_.
          (T ∧ infer_e_side a0 a1 x118_v13_ a3) ∧
          (infer_e a0 a1 x118_v13_ a3 = (x3_v12_,x2_v11_) ⇒
           ∀x1_v9_. x3_v12_ = M_success x1_v9_ ⇒ add_constraint_side a0 x1_v9_ (Infer_Tapp [] Texn_num) x2_v11_)) ∧
       (a2 = Handle x117_v23_ x116_v22_ ⇒
        x116_v22_ ≠ [] ⇒
        ∀x6_v21_ x5_v20_.
          (T ∧ infer_e_side a0 a1 x117_v23_ a3) ∧
          (infer_e a0 a1 x117_v23_ a3 = (x6_v21_,x5_v20_) ⇒
           ∀x4_v18_.
             x6_v21_ = M_success x4_v18_ ⇒ T ∧ infer_pes_side a0 a1 x116_v22_ (Infer_Tapp [] Texn_num) x4_v18_ x5_v20_)) ∧
       (a2 = Con x115_v57_ x114_v56_ ⇒
        ∀x19_v55_.
          (x115_v57_ = NONE ⇒ T ∧ infer_es_side a0 a1 x114_v56_ a3) ∧
          (x115_v57_ = SOME x19_v55_ ⇒
           ∀x18_v54_ x17_v53_.
             lookup_st_ex a0 «constructor» x19_v55_ a1.inf_c a3 = (x18_v54_,x17_v53_) ⇒
             ∀x16_v51_.
               x18_v54_ = M_success x16_v51_ ⇒
               ∀x15_v50_ x14_v49_.
                 (T ∧ infer_es_side a0 a1 x114_v56_ x17_v53_) ∧
                 (infer_es a0 a1 x114_v56_ x17_v53_ = (x15_v50_,x14_v49_) ⇒
                  ∀x13_v47_.
                    x15_v50_ = M_success x13_v47_ ⇒
                    ∀x12_v46_ x11_v45_.
                      n_fresh_uvar (LENGTH (FST x16_v51_)) x14_v49_ = (x12_v46_,x11_v45_) ⇒
                      ∀x10_v43_.
                        x12_v46_ = M_success x10_v43_ ⇒
                        ∀x9_v42_ x8_v41_.
                          (if LENGTH x13_v47_ = LENGTH (FST (SND x16_v51_)) then (M_success (),x11_v45_)
                           else
                             (M_failure
                                (a0.loc,
                                 concat
                                   [«Constructor »; id_to_string x19_v55_; « given »; toString (LENGTH x13_v47_);
                                    « arguments, but expected »; toString (LENGTH (FST (SND x16_v51_)))]),x11_v45_)) =
                          (x9_v42_,x8_v41_) ⇒
                          ∀x7_v39_.
                            x9_v42_ = M_success x7_v39_ ⇒
                            add_constraints_side a0 x13_v47_
                              (MAP (infer_type_subst (ZIP (FST x16_v51_,x10_v43_))) (FST (SND x16_v51_))) x8_v41_))) ∧
       (a2 = Fun x113_v76_ x112_v75_ ⇒
        ∀x22_v74_ x21_v73_.
          fresh_uvar a3 = (x22_v74_,x21_v73_) ⇒
          ∀x20_v71_.
            x22_v74_ = M_success x20_v71_ ⇒
            T ∧ infer_e_side a0 (a1 with inf_v := nsBind x113_v76_ (0,x20_v71_) a1.inf_v) x112_v75_ x21_v73_) ∧
       (a2 = App x111_v86_ x110_v85_ ⇒
        ∀x25_v84_ x24_v83_.
          (T ∧ infer_es_side a0 a1 x110_v85_ a3) ∧
          (infer_es a0 a1 x110_v85_ a3 = (x25_v84_,x24_v83_) ⇒
           ∀x23_v81_. x25_v84_ = M_success x23_v81_ ⇒ constrain_op_side a0 x111_v86_ x23_v81_ x24_v83_)) ∧
       (a2 = Log x109_v105_ x108_v104_ x107_v103_ ⇒
        ∀x34_v102_ x33_v101_.
          (T ∧ infer_e_side a0 a1 x108_v104_ a3) ∧
          (infer_e a0 a1 x108_v104_ a3 = (x34_v102_,x33_v101_) ⇒
           ∀x32_v99_.
             x34_v102_ = M_success x32_v99_ ⇒
             ∀x31_v98_ x30_v97_.
               (T ∧ infer_e_side a0 a1 x107_v103_ x33_v101_) ∧
               (infer_e a0 a1 x107_v103_ x33_v101_ = (x31_v98_,x30_v97_) ⇒
                ∀x29_v95_.
                  x31_v98_ = M_success x29_v95_ ⇒
                  ∀x28_v94_ x27_v93_.
                    add_constraint_side a0 x32_v99_ (Infer_Tapp [] Tbool_num) x30_v97_ ∧
                    (add_constraint a0 x32_v99_ (Infer_Tapp [] Tbool_num) x30_v97_ = (x28_v94_,x27_v93_) ⇒
                     ∀x26_v91_.
                       x28_v94_ = M_success x26_v91_ ⇒
                       add_constraint_side a0 x29_v95_ (Infer_Tapp [] Tbool_num) x27_v93_)))) ∧
       (a2 = If x106_v128_ x105_v127_ x104_v126_ ⇒
        ∀x46_v125_ x45_v124_.
          (T ∧ infer_e_side a0 a1 x106_v128_ a3) ∧
          (infer_e a0 a1 x106_v128_ a3 = (x46_v125_,x45_v124_) ⇒
           ∀x44_v122_.
             x46_v125_ = M_success x44_v122_ ⇒
             ∀x43_v121_ x42_v120_.
               add_constraint_side a0 x44_v122_ (Infer_Tapp [] Tbool_num) x45_v124_ ∧
               (add_constraint a0 x44_v122_ (Infer_Tapp [] Tbool_num) x45_v124_ = (x43_v121_,x42_v120_) ⇒
                ∀x41_v118_.
                  x43_v121_ = M_success x41_v118_ ⇒
                  ∀x40_v117_ x39_v116_.
                    (T ∧ infer_e_side a0 a1 x105_v127_ x42_v120_) ∧
                    (infer_e a0 a1 x105_v127_ x42_v120_ = (x40_v117_,x39_v116_) ⇒
                     ∀x38_v114_.
                       x40_v117_ = M_success x38_v114_ ⇒
                       ∀x37_v113_ x36_v112_.
                         (T ∧ infer_e_side a0 a1 x104_v126_ x39_v116_) ∧
                         (infer_e a0 a1 x104_v126_ x39_v116_ = (x37_v113_,x36_v112_) ⇒
                          ∀x35_v110_.
                            x37_v113_ = M_success x35_v110_ ⇒ add_constraint_side a0 x38_v114_ x35_v110_ x36_v112_))))) ∧
       (a2 = Mat x103_v142_ x102_v141_ ⇒
        x102_v141_ ≠ [] ⇒
        ∀x52_v140_ x51_v139_.
          (T ∧ infer_e_side a0 a1 x103_v142_ a3) ∧
          (infer_e a0 a1 x103_v142_ a3 = (x52_v140_,x51_v139_) ⇒
           ∀x50_v137_.
             x52_v140_ = M_success x50_v137_ ⇒
             ∀x49_v136_ x48_v135_.
               fresh_uvar x51_v139_ = (x49_v136_,x48_v135_) ⇒
               ∀x47_v133_.
                 x49_v136_ = M_success x47_v133_ ⇒ T ∧ infer_pes_side a0 a1 x102_v141_ x50_v137_ x47_v133_ x48_v135_)) ∧
       (a2 = Let x101_v153_ x100_v152_ x99_v151_ ⇒
        ∀x55_v150_ x54_v149_.
          (T ∧ infer_e_side a0 a1 x100_v152_ a3) ∧
          (infer_e a0 a1 x100_v152_ a3 = (x55_v150_,x54_v149_) ⇒
           ∀x53_v147_.
             x55_v150_ = M_success x53_v147_ ⇒
             T ∧ infer_e_side a0 (a1 with inf_v := nsOptBind x101_v153_ (0,x53_v147_) a1.inf_v) x99_v151_ x54_v149_)) ∧
       (a2 = Letrec x98_v184_ x97_v183_ ⇒
        ∀x75_v182_ x74_v181_.
          check_dups a0
            (λx56_v154_. concat [«Duplicate function name »; x56_v154_; « in mutually recursive function definition»])
            (MAP FST x98_v184_) a3 = (x75_v182_,x74_v181_) ⇒
          ∀x73_v179_.
            x75_v182_ = M_success x73_v179_ ⇒
            ∀x72_v178_ x71_v177_.
              n_fresh_uvar (LENGTH x98_v184_) x74_v181_ = (x72_v178_,x71_v177_) ⇒
              ∀x70_v175_.
                x72_v178_ = M_success x70_v175_ ⇒
                ∀x69_v173_.
                  M_success
                    (nsAppend
                       (alist_to_ns
                          (MAP2
                             (λx62_v160_.
                                case x62_v160_ of
                                  (x61_v159_,x59_v157_,x58_v156_) => (λx57_v155_. (x61_v159_,0,x57_v155_))) x98_v184_
                             x70_v175_)) a1.inf_v) = M_success x69_v173_ ⇒
                  ∀x68_v172_ x67_v171_.
                    (T ∧ infer_funs_side a0 (a1 with inf_v := x69_v173_) x98_v184_ x71_v177_) ∧
                    (infer_funs a0 (a1 with inf_v := x69_v173_) x98_v184_ x71_v177_ = (x68_v172_,x67_v171_) ⇒
                     ∀x66_v169_.
                       x68_v172_ = M_success x66_v169_ ⇒
                       ∀x65_v168_ x64_v167_.
                         add_constraints_side a0 x70_v175_ x66_v169_ x67_v171_ ∧
                         (add_constraints a0 x70_v175_ x66_v169_ x67_v171_ = (x65_v168_,x64_v167_) ⇒
                          ∀x63_v165_.
                            x65_v168_ = M_success x63_v165_ ⇒
                            T ∧ infer_e_side a0 (a1 with inf_v := x69_v173_) x97_v183_ x64_v167_))) ∧
       (a2 = Tannot x96_v199_ x95_v198_ ⇒
        ∀x82_v197_ x81_v196_.
          (T ∧ infer_e_side a0 a1 x96_v199_ a3) ∧
          (infer_e a0 a1 x96_v199_ a3 = (x82_v197_,x81_v196_) ⇒
           ∀x80_v194_.
             x82_v197_ = M_success x80_v194_ ⇒
             ∀x79_v193_ x78_v192_.
               type_name_check_subst a0
                 (λx76_v185_.
                    concat
                      [«Type variable »; x76_v185_; « found in type annotation. »;
                       «Type variables are not supported in type annotations.»]) a1.inf_t [] x95_v198_ x81_v196_ =
               (x79_v193_,x78_v192_) ⇒
               ∀x77_v190_.
                 x79_v193_ = M_success x77_v190_ ⇒
                 add_constraint_side a0 x80_v194_ (infer_type_subst [] x77_v190_) x78_v192_)) ∧
       (a2 = Lannot x94_v201_ x93_v200_ ⇒ T ∧ infer_e_side (a0 with loc := SOME x93_v200_) a1 x94_v201_ a3) ∧
       (a2 = Open x92_v207_ x91_v206_ ⇒
        ∀x85_v205_ x84_v204_.
          infer_open a0 x92_v207_ a1 a3 = (x85_v205_,x84_v204_) ⇒
          ∀x83_v202_.
            x85_v205_ = M_success x83_v202_ ⇒ T ∧ infer_e_side a0 (extend_dec_ienv x83_v202_ a1) x91_v206_ x84_v204_) ∧
       (a2 = Assert x90_v217_ x89_v216_ ⇒
        ∀x88_v215_ x87_v214_.
          (T ∧ infer_e_side a0 a1 x90_v217_ a3) ∧
          (infer_e a0 a1 x90_v217_ a3 = (x88_v215_,x87_v214_) ⇒
           ∀x86_v212_. x88_v215_ = M_success x86_v212_ ⇒ infer_shape_side a0 a1 x89_v216_ x86_v212_ x87_v214_))) ∧
  (∀a4 a5 a6 a7.
     infer_es_side a4 a5 a6 a7 ⇔
     ∀x5_v10_ x4_v9_.
       a6 = x5_v10_::x4_v9_ ⇒
       ∀x3_v8_ x2_v7_.
         (T ∧ infer_e_side a4 a5 x5_v10_ a7) ∧
         (infer_e a4 a5 x5_v10_ a7 = (x3_v8_,x2_v7_) ⇒
          ∀x1_v5_. x3_v8_ = M_success x1_v5_ ⇒ T ∧ infer_es_side a4 a5 x4_v9_ x2_v7_)) ∧
  (∀a8 a9 a10 a11 a12 a13.
     infer_pes_side a8 a9 a10 a11 a12 a13 ⇔
     ∀x32_v32_ x31_v31_.
       a10 = x32_v32_::x31_v31_ ⇒
       ∀x30_v30_ x29_v29_.
         x32_v32_ = (x30_v30_,x29_v29_) ⇒
         ∀x28_v28_ x27_v27_.
           infer_p_side a8 a9 x30_v30_ a13 ∧
           (infer_p a8 a9 x30_v30_ a13 = (x28_v28_,x27_v27_) ⇒
            ∀x26_v25_.
              x28_v28_ = M_success x26_v25_ ⇒
              ∀x25_v24_ x24_v23_.
                check_dups a8 (λx1_v1_. concat [«Duplicate variable »; x1_v1_; « in pattern»]) (MAP FST (SND x26_v25_))
                  x27_v27_ = (x25_v24_,x24_v23_) ⇒
                ∀x23_v21_.
                  x25_v24_ = M_success x23_v21_ ⇒
                  ∀x22_v20_ x21_v19_.
                    add_constraint_side a8 a11 (FST x26_v25_) x24_v23_ ∧
                    (add_constraint a8 a11 (FST x26_v25_) x24_v23_ = (x22_v20_,x21_v19_) ⇒
                     ∀x20_v17_.
                       x22_v20_ = M_success x20_v17_ ⇒
                       ∀x19_v16_ x18_v15_.
                         (T ∧
                          infer_e_side a8
                            (a9 with
                             inf_v :=
                               nsAppend
                                 (alist_to_ns
                                    (MAP (λx10_v4_. case x10_v4_ of (x9_v3_,x8_v2_) => (x9_v3_,0,x8_v2_)) (SND x26_v25_)))
                                 a9.inf_v) x29_v29_ x21_v19_) ∧
                         (infer_e a8
                            (a9 with
                             inf_v :=
                               nsAppend
                                 (alist_to_ns
                                    (MAP (λx13_v4_. case x13_v4_ of (x12_v3_,x11_v2_) => (x12_v3_,0,x11_v2_))
                                       (SND x26_v25_))) a9.inf_v) x29_v29_ x21_v19_ = (x19_v16_,x18_v15_) ⇒
                          ∀x17_v13_.
                            x19_v16_ = M_success x17_v13_ ⇒
                            ∀x16_v12_ x15_v11_.
                              add_constraint_side a8 a12 x17_v13_ x18_v15_ ∧
                              (add_constraint a8 a12 x17_v13_ x18_v15_ = (x16_v12_,x15_v11_) ⇒
                               ∀x14_v9_.
                                 x16_v12_ = M_success x14_v9_ ⇒ T ∧ infer_pes_side a8 a9 x31_v31_ a11 a12 x15_v11_))))) ∧
  ∀a14 a15 a16 a17.
    infer_funs_side a14 a15 a16 a17 ⇔
    ∀x12_v18_ x11_v17_.
      a16 = x12_v18_::x11_v17_ ⇒
      ∀x10_v16_ x9_v15_.
        x12_v18_ = (x10_v16_,x9_v15_) ⇒
        ∀x8_v14_ x7_v13_.
          x9_v15_ = (x8_v14_,x7_v13_) ⇒
          ∀x6_v12_ x5_v11_.
            fresh_uvar a17 = (x6_v12_,x5_v11_) ⇒
            ∀x4_v9_.
              x6_v12_ = M_success x4_v9_ ⇒
              ∀x3_v8_ x2_v7_.
                (T ∧ infer_e_side a14 (a15 with inf_v := nsBind x8_v14_ (0,x4_v9_) a15.inf_v) x7_v13_ x5_v11_) ∧
                (infer_e a14 (a15 with inf_v := nsBind x8_v14_ (0,x4_v9_) a15.inf_v) x7_v13_ x5_v11_ = (x3_v8_,x2_v7_) ⇒
                 ∀x1_v5_. x3_v8_ = M_success x1_v5_ ⇒ T ∧ infer_funs_side a14 a15 x11_v17_ x2_v7_) -/
mutual
def infer_e_side (a0 : loc_err_info) (a1 : inf_env) (a2 : exp) (a3 : infer_st) : Prop :=
  ∀ (x118_v13_ x117_v23_ : exp) (x116_v22_ : List (pat × exp)) (x115_v57_ : Option («namespace».id mlstring mlstring))
    (x114_v56_ : List exp) (x113_v76_ : mlstring) (x112_v75_ : exp) (x111_v86_ : op) (x110_v85_ : List exp)
    (x109_v105_ : lop) (x108_v104_ x107_v103_ x106_v128_ x105_v127_ x104_v126_ x103_v142_ : exp)
    (x102_v141_ : List (pat × exp)) (x101_v153_ : Option mlstring) (x100_v152_ x99_v151_ : exp)
    (x98_v184_ : List (mlstring × mlstring × exp)) (x97_v183_ x96_v199_ : exp) (x95_v198_ : ast_t) (x94_v201_ : exp)
    (x93_v200_ : locs) (x92_v207_ : List mlstring) (x91_v206_ x90_v217_ : exp) (x89_v216_ : shape_assert),
    (a2 = Raise x118_v13_ →
        ∀ (x3_v12_ : exc infer_t (Option locs × mlstring)) (x2_v11_ : infer_st),
          (True ∧ infer_e_side a0 a1 x118_v13_ a3) ∧
            (infer_e a0 a1 x118_v13_ a3 = (x3_v12_, x2_v11_) →
              ∀ (x1_v9_ : infer_t),
                x3_v12_ = M_success x1_v9_ → add_constraint_side a0 x1_v9_ (Infer_Tapp [] Texn_num) x2_v11_)) ∧
      (a2 = Handle x117_v23_ x116_v22_ →
          ¬x116_v22_ = [] →
            ∀ (x6_v21_ : exc infer_t (Option locs × mlstring)) (x5_v20_ : infer_st),
              (True ∧ infer_e_side a0 a1 x117_v23_ a3) ∧
                (infer_e a0 a1 x117_v23_ a3 = (x6_v21_, x5_v20_) →
                  ∀ (x4_v18_ : infer_t),
                    x6_v21_ = M_success x4_v18_ →
                      True ∧ infer_pes_side a0 a1 x116_v22_ (Infer_Tapp [] Texn_num) x4_v18_ x5_v20_)) ∧
        (a2 = Con x115_v57_ x114_v56_ →
            ∀ (x19_v55_ : «namespace».id mlstring mlstring),
              (x115_v57_ = none → True ∧ infer_es_side a0 a1 x114_v56_ a3) ∧
                (x115_v57_ = some x19_v55_ →
                  ∀ (x18_v54_ : exc (List mlstring × List t × Nat) (Option locs × mlstring)) (x17_v53_ : infer_st),
                    lookup_st_ex a0 (implode (lit "constructor")) x19_v55_ (inf_env.inf_c a1) a3 =
                        (x18_v54_, x17_v53_) →
                      ∀ (x16_v51_ : List mlstring × List t × Nat),
                        x18_v54_ = M_success x16_v51_ →
                          ∀ (x15_v50_ : exc (List infer_t) (Option locs × mlstring)) (x14_v49_ : infer_st),
                            (True ∧ infer_es_side a0 a1 x114_v56_ x17_v53_) ∧
                              (infer_es a0 a1 x114_v56_ x17_v53_ = (x15_v50_, x14_v49_) →
                                ∀ (x13_v47_ : List infer_t),
                                  x15_v50_ = M_success x13_v47_ →
                                    ∀ (x12_v46_ : exc (List infer_t) (Option locs × mlstring)) (x11_v45_ : infer_st),
                                      n_fresh_uvar (LENGTH (Prod.fst x16_v51_)) x14_v49_ = (x12_v46_, x11_v45_) →
                                        ∀ (x10_v43_ : List infer_t),
                                          x12_v46_ = M_success x10_v43_ →
                                            ∀ (x9_v42_ : exc Unit (Option locs × mlstring)) (x8_v41_ : infer_st),
                                              (if LENGTH x13_v47_ = LENGTH (Prod.fst (Prod.snd x16_v51_)) then
                                                    (M_success PUnit.unit, x11_v45_)
                                                  else
                                                    (M_failure
                                                        (loc_err_info.loc a0,
                                                          concat
                                                            [implode (lit "Constructor "), id_to_string x19_v55_,
                                                              implode (lit " given "), num_to_str (LENGTH x13_v47_),
                                                              implode (lit " arguments, but expected "),
                                                              num_to_str (LENGTH (Prod.fst (Prod.snd x16_v51_)))]),
                                                      x11_v45_)) =
                                                  (x9_v42_, x8_v41_) →
                                                ∀ (x7_v39_ : Unit),
                                                  x9_v42_ = M_success x7_v39_ →
                                                    add_constraints_side a0 x13_v47_
                                                      (MAP (infer_type_subst (ZIP (Prod.fst x16_v51_, x10_v43_)))
                                                        (Prod.fst (Prod.snd x16_v51_)))
                                                      x8_v41_))) ∧
          (a2 = Fun x113_v76_ x112_v75_ →
              ∀ (x22_v74_ : exc infer_t (Option locs × mlstring)) (x21_v73_ : infer_st),
                fresh_uvar a3 = (x22_v74_, x21_v73_) →
                  ∀ (x20_v71_ : infer_t),
                    x22_v74_ = M_success x20_v71_ →
                      True ∧
                        infer_e_side a0
                          (inf_env.inf_v_fupd (K («namespace».nsBind x113_v76_ (0, x20_v71_) (inf_env.inf_v a1))) a1)
                          x112_v75_ x21_v73_) ∧
            (a2 = App x111_v86_ x110_v85_ →
                ∀ (x25_v84_ : exc (List infer_t) (Option locs × mlstring)) (x24_v83_ : infer_st),
                  (True ∧ infer_es_side a0 a1 x110_v85_ a3) ∧
                    (infer_es a0 a1 x110_v85_ a3 = (x25_v84_, x24_v83_) →
                      ∀ (x23_v81_ : List infer_t),
                        x25_v84_ = M_success x23_v81_ → constrain_op_side a0 x111_v86_ x23_v81_ x24_v83_)) ∧
              (a2 = Log x109_v105_ x108_v104_ x107_v103_ →
                  ∀ (x34_v102_ : exc infer_t (Option locs × mlstring)) (x33_v101_ : infer_st),
                    (True ∧ infer_e_side a0 a1 x108_v104_ a3) ∧
                      (infer_e a0 a1 x108_v104_ a3 = (x34_v102_, x33_v101_) →
                        ∀ (x32_v99_ : infer_t),
                          x34_v102_ = M_success x32_v99_ →
                            ∀ (x31_v98_ : exc infer_t (Option locs × mlstring)) (x30_v97_ : infer_st),
                              (True ∧ infer_e_side a0 a1 x107_v103_ x33_v101_) ∧
                                (infer_e a0 a1 x107_v103_ x33_v101_ = (x31_v98_, x30_v97_) →
                                  ∀ (x29_v95_ : infer_t),
                                    x31_v98_ = M_success x29_v95_ →
                                      ∀ (x28_v94_ : exc Unit (Option locs × mlstring)) (x27_v93_ : infer_st),
                                        add_constraint_side a0 x32_v99_ (Infer_Tapp [] Tbool_num) x30_v97_ ∧
                                          (add_constraint a0 x32_v99_ (Infer_Tapp [] Tbool_num) x30_v97_ =
                                              (x28_v94_, x27_v93_) →
                                            ∀ (x26_v91_ : Unit),
                                              x28_v94_ = M_success x26_v91_ →
                                                add_constraint_side a0 x29_v95_ (Infer_Tapp [] Tbool_num) x27_v93_)))) ∧
                (a2 = If x106_v128_ x105_v127_ x104_v126_ →
                    ∀ (x46_v125_ : exc infer_t (Option locs × mlstring)) (x45_v124_ : infer_st),
                      (True ∧ infer_e_side a0 a1 x106_v128_ a3) ∧
                        (infer_e a0 a1 x106_v128_ a3 = (x46_v125_, x45_v124_) →
                          ∀ (x44_v122_ : infer_t),
                            x46_v125_ = M_success x44_v122_ →
                              ∀ (x43_v121_ : exc Unit (Option locs × mlstring)) (x42_v120_ : infer_st),
                                add_constraint_side a0 x44_v122_ (Infer_Tapp [] Tbool_num) x45_v124_ ∧
                                  (add_constraint a0 x44_v122_ (Infer_Tapp [] Tbool_num) x45_v124_ =
                                      (x43_v121_, x42_v120_) →
                                    ∀ (x41_v118_ : Unit),
                                      x43_v121_ = M_success x41_v118_ →
                                        ∀ (x40_v117_ : exc infer_t (Option locs × mlstring)) (x39_v116_ : infer_st),
                                          (True ∧ infer_e_side a0 a1 x105_v127_ x42_v120_) ∧
                                            (infer_e a0 a1 x105_v127_ x42_v120_ = (x40_v117_, x39_v116_) →
                                              ∀ (x38_v114_ : infer_t),
                                                x40_v117_ = M_success x38_v114_ →
                                                  ∀ (x37_v113_ : exc infer_t (Option locs × mlstring))
                                                    (x36_v112_ : infer_st),
                                                    (True ∧ infer_e_side a0 a1 x104_v126_ x39_v116_) ∧
                                                      (infer_e a0 a1 x104_v126_ x39_v116_ = (x37_v113_, x36_v112_) →
                                                        ∀ (x35_v110_ : infer_t),
                                                          x37_v113_ = M_success x35_v110_ →
                                                            add_constraint_side a0 x38_v114_ x35_v110_ x36_v112_))))) ∧
                  (a2 = Mat x103_v142_ x102_v141_ →
                      ¬x102_v141_ = [] →
                        ∀ (x52_v140_ : exc infer_t (Option locs × mlstring)) (x51_v139_ : infer_st),
                          (True ∧ infer_e_side a0 a1 x103_v142_ a3) ∧
                            (infer_e a0 a1 x103_v142_ a3 = (x52_v140_, x51_v139_) →
                              ∀ (x50_v137_ : infer_t),
                                x52_v140_ = M_success x50_v137_ →
                                  ∀ (x49_v136_ : exc infer_t (Option locs × mlstring)) (x48_v135_ : infer_st),
                                    fresh_uvar x51_v139_ = (x49_v136_, x48_v135_) →
                                      ∀ (x47_v133_ : infer_t),
                                        x49_v136_ = M_success x47_v133_ →
                                          True ∧ infer_pes_side a0 a1 x102_v141_ x50_v137_ x47_v133_ x48_v135_)) ∧
                    (a2 = Let x101_v153_ x100_v152_ x99_v151_ →
                        ∀ (x55_v150_ : exc infer_t (Option locs × mlstring)) (x54_v149_ : infer_st),
                          (True ∧ infer_e_side a0 a1 x100_v152_ a3) ∧
                            (infer_e a0 a1 x100_v152_ a3 = (x55_v150_, x54_v149_) →
                              ∀ (x53_v147_ : infer_t),
                                x55_v150_ = M_success x53_v147_ →
                                  True ∧
                                    infer_e_side a0
                                      (inf_env.inf_v_fupd
                                        (K («namespace».nsOptBind x101_v153_ (0, x53_v147_) (inf_env.inf_v a1))) a1)
                                      x99_v151_ x54_v149_)) ∧
                      (a2 = Letrec x98_v184_ x97_v183_ →
                          ∀ (x75_v182_ : exc Unit (Option locs × mlstring)) (x74_v181_ : infer_st),
                            check_dups a0
                                  (fun x56_v154_ =>
                                    concat
                                      [implode (lit "Duplicate function name "), x56_v154_,
                                        implode (lit " in mutually recursive function definition")])
                                  (MAP Prod.fst x98_v184_) a3 =
                                (x75_v182_, x74_v181_) →
                              ∀ (x73_v179_ : Unit),
                                x75_v182_ = M_success x73_v179_ →
                                  ∀ (x72_v178_ : exc (List infer_t) (Option locs × mlstring)) (x71_v177_ : infer_st),
                                    n_fresh_uvar (LENGTH x98_v184_) x74_v181_ = (x72_v178_, x71_v177_) →
                                      ∀ (x70_v175_ : List infer_t),
                                        x72_v178_ = M_success x70_v175_ →
                                          ∀ (x69_v173_ : «namespace».namespace mlstring mlstring (Nat × infer_t)),
                                            Eq (α :=
                                                exc («namespace».namespace mlstring mlstring (Nat × infer_t))
                                                  (Option locs × mlstring))
                                                (M_success
                                                  («namespace».nsAppend
                                                    («namespace».alist_to_ns
                                                      (MAP2
                                                        (fun x62_v160_ =>
                                                          match x62_v160_ with
                                                          | (x61_v159_, x60_v158_) =>
                                                            match x60_v158_ with
                                                            | (_, _) => fun x57_v155_ => (x61_v159_, 0, x57_v155_))
                                                        x98_v184_ x70_v175_))
                                                    (inf_env.inf_v a1)))
                                                (M_success x69_v173_) →
                                              ∀ (x68_v172_ : exc (List infer_t) (Option locs × mlstring))
                                                (x67_v171_ : infer_st),
                                                (True ∧
                                                    infer_funs_side a0 (inf_env.inf_v_fupd (K x69_v173_) a1) x98_v184_
                                                      x71_v177_) ∧
                                                  (infer_funs a0 (inf_env.inf_v_fupd (K x69_v173_) a1) x98_v184_
                                                        x71_v177_ =
                                                      (x68_v172_, x67_v171_) →
                                                    ∀ (x66_v169_ : List infer_t),
                                                      x68_v172_ = M_success x66_v169_ →
                                                        ∀ (x65_v168_ : exc Unit (Option locs × mlstring))
                                                          (x64_v167_ : infer_st),
                                                          add_constraints_side a0 x70_v175_ x66_v169_ x67_v171_ ∧
                                                            (add_constraints a0 x70_v175_ x66_v169_ x67_v171_ =
                                                                (x65_v168_, x64_v167_) →
                                                              ∀ (x63_v165_ : Unit),
                                                                x65_v168_ = M_success x63_v165_ →
                                                                  True ∧
                                                                    infer_e_side a0
                                                                      (inf_env.inf_v_fupd (K x69_v173_) a1) x97_v183_
                                                                      x64_v167_))) ∧
                        (a2 = Tannot x96_v199_ x95_v198_ →
                            ∀ (x82_v197_ : exc infer_t (Option locs × mlstring)) (x81_v196_ : infer_st),
                              (True ∧ infer_e_side a0 a1 x96_v199_ a3) ∧
                                (infer_e a0 a1 x96_v199_ a3 = (x82_v197_, x81_v196_) →
                                  ∀ (x80_v194_ : infer_t),
                                    x82_v197_ = M_success x80_v194_ →
                                      ∀ (x79_v193_ : exc t (Option locs × mlstring)) (x78_v192_ : infer_st),
                                        type_name_check_subst a0
                                              (fun x76_v185_ =>
                                                concat
                                                  [implode (lit "Type variable "), x76_v185_,
                                                    implode (lit " found in type annotation. "),
                                                    implode
                                                      (lit "Type variables are not supported in type annotations.")])
                                              (inf_env.inf_t a1) [] x95_v198_ x81_v196_ =
                                            (x79_v193_, x78_v192_) →
                                          ∀ (x77_v190_ : t),
                                            x79_v193_ = M_success x77_v190_ →
                                              add_constraint_side a0 x80_v194_ (infer_type_subst [] x77_v190_)
                                                x78_v192_)) ∧
                          (a2 = Lannot x94_v201_ x93_v200_ →
                              True ∧ infer_e_side (loc_err_info.loc_fupd (K (some x93_v200_)) a0) a1 x94_v201_ a3) ∧
                            (a2 = Open x92_v207_ x91_v206_ →
                                ∀ (x85_v205_ : exc inf_env (Option locs × mlstring)) (x84_v204_ : infer_st),
                                  infer_open a0 x92_v207_ a1 a3 = (x85_v205_, x84_v204_) →
                                    ∀ (x83_v202_ : inf_env),
                                      x85_v205_ = M_success x83_v202_ →
                                        True ∧ infer_e_side a0 (extend_dec_ienv x83_v202_ a1) x91_v206_ x84_v204_) ∧
                              (a2 = Assert x90_v217_ x89_v216_ →
                                ∀ (x88_v215_ : exc infer_t (Option locs × mlstring)) (x87_v214_ : infer_st),
                                  (True ∧ infer_e_side a0 a1 x90_v217_ a3) ∧
                                    (infer_e a0 a1 x90_v217_ a3 = (x88_v215_, x87_v214_) →
                                      ∀ (x86_v212_ : infer_t),
                                        x88_v215_ = M_success x86_v212_ →
                                          infer_shape_side a0 a1 x89_v216_ x86_v212_ x87_v214_))
def infer_es_side (a4 : loc_err_info) (a5 : inf_env) (a6 : List exp) (a7 : infer_st) : Prop :=
  ∀ (x5_v10_ : exp) (x4_v9_ : List exp),
    a6 = x5_v10_ :: x4_v9_ →
      ∀ (x3_v8_ : exc infer_t (Option locs × mlstring)) (x2_v7_ : infer_st),
        (True ∧ infer_e_side a4 a5 x5_v10_ a7) ∧
          (infer_e a4 a5 x5_v10_ a7 = (x3_v8_, x2_v7_) →
            ∀ (x1_v5_ : infer_t), x3_v8_ = M_success x1_v5_ → True ∧ infer_es_side a4 a5 x4_v9_ x2_v7_)
def infer_pes_side (a8 : loc_err_info) (a9 : inf_env) (a10 : List (pat × exp)) (a11 : infer_t) (a12 : infer_t) (a13 : infer_st) : Prop :=
  ∀ (x32_v32_ : pat × exp) (x31_v31_ : List (pat × exp)),
    a10 = x32_v32_ :: x31_v31_ →
      ∀ (x30_v30_ : pat) (x29_v29_ : exp),
        x32_v32_ = (x30_v30_, x29_v29_) →
          ∀ (x28_v28_ : exc (infer_t × List (mlstring × infer_t)) (Option locs × mlstring)) (x27_v27_ : infer_st),
            infer_p_side a8 a9 x30_v30_ a13 ∧
              (infer_p a8 a9 x30_v30_ a13 = (x28_v28_, x27_v27_) →
                ∀ (x26_v25_ : infer_t × List (mlstring × infer_t)),
                  x28_v28_ = M_success x26_v25_ →
                    ∀ (x25_v24_ : exc Unit (Option locs × mlstring)) (x24_v23_ : infer_st),
                      check_dups a8
                            (fun x1_v1_ =>
                              concat [implode (lit "Duplicate variable "), x1_v1_, implode (lit " in pattern")])
                            (MAP Prod.fst (Prod.snd x26_v25_)) x27_v27_ =
                          (x25_v24_, x24_v23_) →
                        ∀ (x23_v21_ : Unit),
                          x25_v24_ = M_success x23_v21_ →
                            ∀ (x22_v20_ : exc Unit (Option locs × mlstring)) (x21_v19_ : infer_st),
                              add_constraint_side a8 a11 (Prod.fst x26_v25_) x24_v23_ ∧
                                (add_constraint a8 a11 (Prod.fst x26_v25_) x24_v23_ = (x22_v20_, x21_v19_) →
                                  ∀ (x20_v17_ : Unit),
                                    x22_v20_ = M_success x20_v17_ →
                                      ∀ (x19_v16_ : exc infer_t (Option locs × mlstring)) (x18_v15_ : infer_st),
                                        (True ∧
                                            infer_e_side a8
                                              (inf_env.inf_v_fupd
                                                (K
                                                  («namespace».nsAppend
                                                    («namespace».alist_to_ns
                                                      (MAP
                                                        (fun x10_v4_ =>
                                                          match x10_v4_ with
                                                          | (x9_v3_, x8_v2_) => (x9_v3_, 0, x8_v2_))
                                                        (Prod.snd x26_v25_)))
                                                    (inf_env.inf_v a9)))
                                                a9)
                                              x29_v29_ x21_v19_) ∧
                                          (infer_e a8
                                                (inf_env.inf_v_fupd
                                                  (K
                                                    («namespace».nsAppend
                                                      («namespace».alist_to_ns
                                                        (MAP
                                                          (fun x13_v4_ =>
                                                            match x13_v4_ with
                                                            | (x12_v3_, x11_v2_) => (x12_v3_, 0, x11_v2_))
                                                          (Prod.snd x26_v25_)))
                                                      (inf_env.inf_v a9)))
                                                  a9)
                                                x29_v29_ x21_v19_ =
                                              (x19_v16_, x18_v15_) →
                                            ∀ (x17_v13_ : infer_t),
                                              x19_v16_ = M_success x17_v13_ →
                                                ∀ (x16_v12_ : exc Unit (Option locs × mlstring)) (x15_v11_ : infer_st),
                                                  add_constraint_side a8 a12 x17_v13_ x18_v15_ ∧
                                                    (add_constraint a8 a12 x17_v13_ x18_v15_ = (x16_v12_, x15_v11_) →
                                                      ∀ (x14_v9_ : Unit),
                                                        x16_v12_ = M_success x14_v9_ →
                                                          True ∧ infer_pes_side a8 a9 x31_v31_ a11 a12 x15_v11_))))
def infer_funs_side (a14 : loc_err_info) (a15 : inf_env) (a16 : List (mlstring × mlstring × exp)) (a17 : infer_st) : Prop :=
  ∀ (x12_v18_ : mlstring × mlstring × exp) (x11_v17_ : List (mlstring × mlstring × exp)),
    a16 = x12_v18_ :: x11_v17_ →
      ∀ (x10_v16_ : mlstring) (x9_v15_ : mlstring × exp),
        x12_v18_ = (x10_v16_, x9_v15_) →
          ∀ (x8_v14_ : mlstring) (x7_v13_ : exp),
            x9_v15_ = (x8_v14_, x7_v13_) →
              ∀ (x6_v12_ : exc infer_t (Option locs × mlstring)) (x5_v11_ : infer_st),
                fresh_uvar a17 = (x6_v12_, x5_v11_) →
                  ∀ (x4_v9_ : infer_t),
                    x6_v12_ = M_success x4_v9_ →
                      ∀ (x3_v8_ : exc infer_t (Option locs × mlstring)) (x2_v7_ : infer_st),
                        (True ∧
                            infer_e_side a14
                              (inf_env.inf_v_fupd (K («namespace».nsBind x8_v14_ (0, x4_v9_) (inf_env.inf_v a15))) a15)
                              x7_v13_ x5_v11_) ∧
                          (infer_e a14
                                (inf_env.inf_v_fupd (K («namespace».nsBind x8_v14_ (0, x4_v9_) (inf_env.inf_v a15)))
                                  a15)
                                x7_v13_ x5_v11_ =
                              (x3_v8_, x2_v7_) →
                            ∀ (x1_v5_ : infer_t),
                              x3_v8_ = M_success x1_v5_ → True ∧ infer_funs_side a14 a15 x11_v17_ x2_v7_)
end

/- HOL4: (∀n ds. gen_d_ind (Dmod n ds) ⇔ gen_ds_ind ds) ∧
  (∀lds ds. gen_d_ind (Dlocal lds ds) ⇔ gen_ds_ind lds ∧ gen_ds_ind ds) ∧ (∀v4 v3 v2. gen_d_ind (Dlet v2 v3 v4) ⇔ T) ∧
  (∀v6 v5. gen_d_ind (Dletrec v5 v6) ⇔ T) ∧ (∀v8 v7. gen_d_ind (Dtype v7 v8) ⇔ T) ∧
  (∀v9 v12 v11 v10. gen_d_ind (Dtabbrev v9 v10 v11 v12) ⇔ T) ∧ (∀v15 v14 v13. gen_d_ind (Dexn v13 v14 v15) ⇔ T) ∧
  (∀v20. gen_d_ind (Denv v20) ⇔ T) ∧ (∀v22 v21. gen_d_ind (Dopen v21 v22) ⇔ T) ∧ (gen_ds_ind [] ⇔ T) ∧
  ∀xs x. gen_ds_ind (x::xs) ⇔ gen_d_ind x ∧ gen_ds_ind xs -/
mutual
def gen_d_ind : dec → Prop
  | Dmod n ds => gen_ds_ind ds
  | Dlocal lds ds => gen_ds_ind lds ∧ gen_ds_ind ds
  | Dlet v2 v3 v4 => True
  | Dletrec v5 v6 => True
  | Dtype v7 v8 => True
  | Dtabbrev v9 v10 v11 v12 => True
  | Dexn v13 v14 v15 => True
  | Denv v20 => True
  | Dopen v21 v22 => True
def gen_ds_ind : List dec → Prop
  | [] => True
  | x :: xs => gen_d_ind x ∧ gen_ds_ind xs
end

/- HOL4: (∀a0 a1 a2.
     infer_d_side a0 a1 a2 ⇔
     ∀x57_v39_ x56_v38_ x55_v37_ x54_v86_ x53_v85_ x52_v135_ x51_v134_ x50_v141_ x49_v140_.
       (a1 = Dlet x57_v39_ x56_v38_ x55_v37_ ⇒
        ∀x19_v36_ x18_v35_.
          init_state a2 = (x19_v36_,x18_v35_) ⇒
          ∀x17_v33_.
            x19_v36_ = M_success x17_v33_ ⇒
            ∀x16_v32_ x15_v31_.
              get_next_uvar x18_v35_ = (x16_v32_,x15_v31_) ⇒
              ∀x14_v29_.
                x16_v32_ = M_success x14_v29_ ⇒
                ∀x13_v28_ x12_v27_.
                  infer_e_side (loc_err_info (SOME x57_v39_) a0.inf_t) a0 x55_v37_ x15_v31_ ∧
                  (infer_e (loc_err_info (SOME x57_v39_) a0.inf_t) a0 x55_v37_ x15_v31_ = (x13_v28_,x12_v27_) ⇒
                   ∀x11_v25_.
                     x13_v28_ = M_success x11_v25_ ⇒
                     ∀x10_v24_ x9_v23_.
                       infer_p_side (loc_err_info (SOME x57_v39_) a0.inf_t) a0 x56_v38_ x12_v27_ ∧
                       (infer_p (loc_err_info (SOME x57_v39_) a0.inf_t) a0 x56_v38_ x12_v27_ = (x10_v24_,x9_v23_) ⇒
                        ∀x8_v21_.
                          x10_v24_ = M_success x8_v21_ ⇒
                          ∀x7_v20_ x6_v19_.
                            check_dups (loc_err_info (SOME x57_v39_) a0.inf_t)
                              (λx1_v1_. concat [«Duplicate variable »; x1_v1_; « in the left-hand side of a definition»])
                              (MAP FST (SND x8_v21_)) x9_v23_ = (x7_v20_,x6_v19_) ⇒
                            ∀x5_v17_.
                              x7_v20_ = M_success x5_v17_ ⇒
                              ∀x4_v16_ x3_v15_.
                                add_constraint_side (loc_err_info (SOME x57_v39_) a0.inf_t) x11_v25_ (FST x8_v21_)
                                  x6_v19_ ∧
                                (add_constraint (loc_err_info (SOME x57_v39_) a0.inf_t) x11_v25_ (FST x8_v21_) x6_v19_ =
                                 (x4_v16_,x3_v15_) ⇒
                                 ∀x2_v13_. x4_v16_ = M_success x2_v13_ ⇒ t_wfs x3_v15_.subst)))) ∧
       (a1 = Dletrec x54_v86_ x53_v85_ ⇒
        ∀x45_v84_ x44_v83_.
          check_dups (loc_err_info (SOME x54_v86_) a0.inf_t)
            (λx20_v40_. concat [«Duplicate function name »; x20_v40_; « a mutually recursive function definition»])
            (MAP FST x53_v85_) a2 = (x45_v84_,x44_v83_) ⇒
          ∀x43_v81_.
            x45_v84_ = M_success x43_v81_ ⇒
            ∀x42_v80_ x41_v79_.
              init_state x44_v83_ = (x42_v80_,x41_v79_) ⇒
              ∀x40_v77_.
                x42_v80_ = M_success x40_v77_ ⇒
                ∀x39_v76_ x38_v75_.
                  get_next_uvar x41_v79_ = (x39_v76_,x38_v75_) ⇒
                  ∀x37_v73_.
                    x39_v76_ = M_success x37_v73_ ⇒
                    ∀x36_v72_ x35_v71_.
                      n_fresh_uvar (LENGTH x53_v85_) x38_v75_ = (x36_v72_,x35_v71_) ⇒
                      ∀x34_v69_.
                        x36_v72_ = M_success x34_v69_ ⇒
                        ∀x33_v67_.
                          M_success
                            (nsAppend
                               (alist_to_ns
                                  (MAP2
                                     (λx26_v46_.
                                        case x26_v46_ of
                                          (x25_v45_,x23_v43_,x22_v42_) => (λx21_v41_. (x25_v45_,0,x21_v41_))) x53_v85_
                                     x34_v69_)) a0.inf_v) = M_success x33_v67_ ⇒
                          ∀x32_v66_ x31_v65_.
                            infer_funs_side (loc_err_info (SOME x54_v86_) a0.inf_t) (a0 with inf_v := x33_v67_) x53_v85_
                              x35_v71_ ∧
                            (infer_funs (loc_err_info (SOME x54_v86_) a0.inf_t) (a0 with inf_v := x33_v67_) x53_v85_
                               x35_v71_ = (x32_v66_,x31_v65_) ⇒
                             ∀x30_v63_.
                               x32_v66_ = M_success x30_v63_ ⇒
                               ∀x29_v62_ x28_v61_.
                                 add_constraints_side (loc_err_info (SOME x54_v86_) a0.inf_t) x34_v69_ x30_v63_ x31_v65_ ∧
                                 (add_constraints (loc_err_info (SOME x54_v86_) a0.inf_t) x34_v69_ x30_v63_ x31_v65_ =
                                  (x29_v62_,x28_v61_) ⇒
                                  ∀x27_v59_. x29_v62_ = M_success x27_v59_ ⇒ t_wfs x28_v61_.subst))) ∧
       (a1 = Dmod x52_v135_ x51_v134_ ⇒ T ∧ infer_ds_side a0 x51_v134_ a2) ∧
       (a1 = Dlocal x50_v141_ x49_v140_ ⇒
        ∀x48_v139_ x47_v138_.
          (T ∧ infer_ds_side a0 x50_v141_ a2) ∧
          (infer_ds a0 x50_v141_ a2 = (x48_v139_,x47_v138_) ⇒
           ∀x46_v136_.
             x48_v139_ = M_success x46_v136_ ⇒ T ∧ infer_ds_side (extend_dec_ienv x46_v136_ a0) x49_v140_ x47_v138_))) ∧
  ∀a3 a4 a5.
    infer_ds_side a3 a4 a5 ⇔
    ∀x5_v10_ x4_v9_.
      a4 = x5_v10_::x4_v9_ ⇒
      ∀x3_v8_ x2_v7_.
        (T ∧ infer_d_side a3 x5_v10_ a5) ∧
        (infer_d a3 x5_v10_ a5 = (x3_v8_,x2_v7_) ⇒
         ∀x1_v5_. x3_v8_ = M_success x1_v5_ ⇒ T ∧ infer_ds_side (extend_dec_ienv x1_v5_ a3) x4_v9_ x2_v7_) -/
mutual
def infer_d_side (a0 : inf_env) (a1 : dec) (a2 : infer_st) : Prop :=
  ∀ (x57_v39_ : locs) (x56_v38_ : pat) (x55_v37_ : exp) (x54_v86_ : locs) (x53_v85_ : List (mlstring × mlstring × exp))
    (x52_v135_ : mlstring) (x51_v134_ x50_v141_ x49_v140_ : List dec),
    (a1 = Dlet x57_v39_ x56_v38_ x55_v37_ →
        ∀ (x19_v36_ : exc Unit (Option locs × mlstring)) (x18_v35_ : infer_st),
          init_state a2 = (x19_v36_, x18_v35_) →
            ∀ (x17_v33_ : Unit),
              x19_v36_ = M_success x17_v33_ →
                ∀ (x16_v32_ : exc Nat (Option locs × mlstring)) (x15_v31_ : infer_st),
                  get_next_uvar x18_v35_ = (x16_v32_, x15_v31_) →
                    ∀ (x14_v29_ : Nat),
                      x16_v32_ = M_success x14_v29_ →
                        ∀ (x13_v28_ : exc infer_t (Option locs × mlstring)) (x12_v27_ : infer_st),
                          infer_e_side { loc := some x57_v39_, err := inf_env.inf_t a0 } a0 x55_v37_ x15_v31_ ∧
                            (infer_e { loc := some x57_v39_, err := inf_env.inf_t a0 : loc_err_info } a0 x55_v37_
                                  x15_v31_ =
                                (x13_v28_, x12_v27_) →
                              ∀ (x11_v25_ : infer_t),
                                x13_v28_ = M_success x11_v25_ →
                                  ∀ (x10_v24_ : exc (infer_t × List (mlstring × infer_t)) (Option locs × mlstring))
                                    (x9_v23_ : infer_st),
                                    infer_p_side { loc := some x57_v39_, err := inf_env.inf_t a0 } a0 x56_v38_
                                        x12_v27_ ∧
                                      (infer_p { loc := some x57_v39_, err := inf_env.inf_t a0 : loc_err_info } a0
                                            x56_v38_ x12_v27_ =
                                          (x10_v24_, x9_v23_) →
                                        ∀ (x8_v21_ : infer_t × List (mlstring × infer_t)),
                                          x10_v24_ = M_success x8_v21_ →
                                            ∀ (x7_v20_ : exc Unit (Option locs × mlstring)) (x6_v19_ : infer_st),
                                              check_dups { loc := some x57_v39_, err := inf_env.inf_t a0 }
                                                    (fun x1_v1_ =>
                                                      concat
                                                        [implode (lit "Duplicate variable "), x1_v1_,
                                                          implode (lit " in the left-hand side of a definition")])
                                                    (MAP Prod.fst (Prod.snd x8_v21_)) x9_v23_ =
                                                  (x7_v20_, x6_v19_) →
                                                ∀ (x5_v17_ : Unit),
                                                  x7_v20_ = M_success x5_v17_ →
                                                    ∀ (x4_v16_ : exc Unit (Option locs × mlstring))
                                                      (x3_v15_ : infer_st),
                                                      add_constraint_side
                                                          { loc := some x57_v39_, err := inf_env.inf_t a0 } x11_v25_
                                                          (Prod.fst x8_v21_) x6_v19_ ∧
                                                        (add_constraint
                                                              { loc := some x57_v39_, err := inf_env.inf_t a0 :
                                                                loc_err_info }
                                                              x11_v25_ (Prod.fst x8_v21_) x6_v19_ =
                                                            (x4_v16_, x3_v15_) →
                                                          ∀ (x2_v13_ : Unit),
                                                            x4_v16_ = M_success x2_v13_ →
                                                              t_wfs (infer_st.subst x3_v15_))))) ∧
      (a1 = Dletrec x54_v86_ x53_v85_ →
          ∀ (x45_v84_ : exc Unit (Option locs × mlstring)) (x44_v83_ : infer_st),
            check_dups { loc := some x54_v86_, err := inf_env.inf_t a0 }
                  (fun x20_v40_ =>
                    concat
                      [implode (lit "Duplicate function name "), x20_v40_,
                        implode (lit " a mutually recursive function definition")])
                  (MAP Prod.fst x53_v85_) a2 =
                (x45_v84_, x44_v83_) →
              ∀ (x43_v81_ : Unit),
                x45_v84_ = M_success x43_v81_ →
                  ∀ (x42_v80_ : exc Unit (Option locs × mlstring)) (x41_v79_ : infer_st),
                    init_state x44_v83_ = (x42_v80_, x41_v79_) →
                      ∀ (x40_v77_ : Unit),
                        x42_v80_ = M_success x40_v77_ →
                          ∀ (x39_v76_ : exc Nat (Option locs × mlstring)) (x38_v75_ : infer_st),
                            get_next_uvar x41_v79_ = (x39_v76_, x38_v75_) →
                              ∀ (x37_v73_ : Nat),
                                x39_v76_ = M_success x37_v73_ →
                                  ∀ (x36_v72_ : exc (List infer_t) (Option locs × mlstring)) (x35_v71_ : infer_st),
                                    n_fresh_uvar (LENGTH x53_v85_) x38_v75_ = (x36_v72_, x35_v71_) →
                                      ∀ (x34_v69_ : List infer_t),
                                        x36_v72_ = M_success x34_v69_ →
                                          ∀ (x33_v67_ : «namespace».namespace mlstring mlstring (Nat × infer_t)),
                                            Eq (α :=
                                                exc («namespace».namespace mlstring mlstring (Nat × infer_t))
                                                  (Option locs × mlstring))
                                                (M_success
                                                  («namespace».nsAppend
                                                    («namespace».alist_to_ns
                                                      (MAP2
                                                        (fun x26_v46_ =>
                                                          match x26_v46_ with
                                                          | (x25_v45_, x24_v44_) =>
                                                            match x24_v44_ with
                                                            | (_, _) => fun x21_v41_ => (x25_v45_, 0, x21_v41_))
                                                        x53_v85_ x34_v69_))
                                                    (inf_env.inf_v a0)))
                                                (M_success x33_v67_) →
                                              ∀ (x32_v66_ : exc (List infer_t) (Option locs × mlstring))
                                                (x31_v65_ : infer_st),
                                                infer_funs_side { loc := some x54_v86_, err := inf_env.inf_t a0 }
                                                    (inf_env.inf_v_fupd (K x33_v67_) a0) x53_v85_ x35_v71_ ∧
                                                  (infer_funs
                                                        { loc := some x54_v86_, err := inf_env.inf_t a0 : loc_err_info }
                                                        (inf_env.inf_v_fupd (K x33_v67_) a0) x53_v85_ x35_v71_ =
                                                      (x32_v66_, x31_v65_) →
                                                    ∀ (x30_v63_ : List infer_t),
                                                      x32_v66_ = M_success x30_v63_ →
                                                        ∀ (x29_v62_ : exc Unit (Option locs × mlstring))
                                                          (x28_v61_ : infer_st),
                                                          add_constraints_side
                                                              { loc := some x54_v86_, err := inf_env.inf_t a0 } x34_v69_
                                                              x30_v63_ x31_v65_ ∧
                                                            (add_constraints
                                                                  { loc := some x54_v86_, err := inf_env.inf_t a0 :
                                                                    loc_err_info }
                                                                  x34_v69_ x30_v63_ x31_v65_ =
                                                                (x29_v62_, x28_v61_) →
                                                              ∀ (x27_v59_ : Unit),
                                                                x29_v62_ = M_success x27_v59_ →
                                                                  t_wfs (infer_st.subst x28_v61_)))) ∧
        (a1 = Dmod x52_v135_ x51_v134_ → True ∧ infer_ds_side a0 x51_v134_ a2) ∧
          (a1 = Dlocal x50_v141_ x49_v140_ →
            ∀ (x48_v139_ : exc inf_env (Option locs × mlstring)) (x47_v138_ : infer_st),
              (True ∧ infer_ds_side a0 x50_v141_ a2) ∧
                (infer_ds a0 x50_v141_ a2 = (x48_v139_, x47_v138_) →
                  ∀ (x46_v136_ : inf_env),
                    x48_v139_ = M_success x46_v136_ →
                      True ∧ infer_ds_side (extend_dec_ienv x46_v136_ a0) x49_v140_ x47_v138_))
def infer_ds_side (a3 : inf_env) (a4 : List dec) (a5 : infer_st) : Prop :=
  ∀ (x5_v10_ : dec) (x4_v9_ : List dec),
    a4 = x5_v10_ :: x4_v9_ →
      ∀ (x3_v8_ : exc inf_env (Option locs × mlstring)) (x2_v7_ : infer_st),
        (True ∧ infer_d_side a3 x5_v10_ a5) ∧
          (infer_d a3 x5_v10_ a5 = (x3_v8_, x2_v7_) →
            ∀ (x1_v5_ : inf_env),
              x3_v8_ = M_success x1_v5_ → True ∧ infer_ds_side (extend_dec_ienv x1_v5_ a3) x4_v9_ x2_v7_)
end

/- HOL4: ∀path b2 b1 R.
    nsSub_translate path R b1 b2 ⇔
    case b1 of
      Bind e1V e1M =>
        case b2 of
          Bind e2V e2M =>
            EVERY (λ(k,v1). case ALOOKUP e2V k of NONE => F | SOME v2 => R (mk_id (REVERSE path) k) v1 v2) (anub e1V []) ∧
            EVERY (λ(k,v1). case ALOOKUP e2M k of NONE => F | SOME v2 => nsSub_translate (k::path) R v1 v2)
              (anub e1M []) -/
def nsSub_translate {α β γ δ : Type} : List α → («namespace».id α β → γ → δ → Prop) → «namespace».namespace α β γ → «namespace».namespace α β δ → Prop
  | path, R, b1, b2 =>
    match hm : b1 with
    | .Bind e1V e1M =>
      match hm : b2 with
      | .Bind e2V e2M =>
        EVERY
            (fun x =>
              match hx : x with
              | (k, v1) =>
                match ALOOKUP e2V k with
                | none => False
                | some v2 => R («namespace».mk_id (REVERSE path) k) v1 v2)
            (anub e1V []) ∧
          EVERY
            (fun x =>
              match hx : x with
              | (k, v1) =>
                match ALOOKUP e2M k with
                | none => False
                | some v2 => nsSub_translate (k :: path) R v1 v2)
            (anub e1M [])
  termination_by _ _ x _ => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀v3 v4. infertype_prog_side v3 v4 ⇔ infer_ds_side v3 v4 (init_infer_state (infer_st 0 FEMPTY start_type_id)) -/
def infertype_prog_side (v3 : inf_env) (v4 : List dec) : Prop :=
  infer_ds_side v3 v4 (init_infer_state { next_uvar := 0, subst := FEMPTY, next_id := start_type_id })

end inferProg

namespace inferProg
open HOL
open ast (ast_t dec exp pat shape_assert)
open infer (generalise_list inf_env infer_st loc_err_info)
open infer_t (Infer_Tapp Infer_Tuvar infer_t ty_var_name)
open misc (anub)
open ml_translator (PRECONDITION)
open mlint (toString)
open mlstring (chr_to_str concat implode mlstring)
open namespaceProps (nsSub_compute)
open typeSystem (t type_name_subst)
open unify (t_walk t_walkstar t_wfs)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: (b ⇒ x = y) ⇒ x = if PRECONDITION b then y else x -/
theorem PRECONDITION_INTRO {α : Type} (b : Prop) (x : α) (y : α) :
    (b → x = y) → x = if PRECONDITION b then y else x := by
  intro h
  split
  · exact h ‹PRECONDITION b›
  · rfl

/- HOL4: ∀P. (∀s v. (∀v1 u. FLOOKUP s v = SOME v1 ∧ v1 = Infer_Tuvar u ⇒ P s u) ⇒ P s v) ⇒ ∀s v. t_wfs s ⇒ P s v -/
theorem t_vwalk_ind (P : fmap Nat infer_t → Nat → Prop) :
    (∀ (s : fmap Nat infer_t) (v : Nat),
        (∀ (v1 : infer_t) (u : Nat), FLOOKUP s v = some v1 ∧ v1 = Infer_Tuvar u → P s u) → P s v) →
      ∀ (s : fmap Nat infer_t) (v : Nat), t_wfs s → P s v := by
  intro step s v hw
  apply Classical.byContradiction
  intro h
  obtain ⟨x, hx, hmin⟩ := (unify.t_wfs_eqn s).mp hw (fun u => ¬ P s u) ⟨v, h⟩
  apply hx
  apply step
  rintro _ u ⟨he, rfl⟩
  apply Classical.byContradiction
  apply hmin u
  rw [unify.t_vR_eqn, he]
  rfl

/- HOL4: ∀s v. t_vwalk_side s v ⇔ t_wfs s -/
theorem t_vwalk_side_def (s : fmap Nat infer_t) (v : Nat) : t_vwalk_side s v = t_wfs s := by
  rfl

/- HOL4: ∀P. (∀s t. (∀ts tc0 a. t_walk s t = Infer_Tapp ts tc0 ∧ MEM a ts ⇒ P s a) ⇒ P s t) ⇒ ∀s t. t_wfs s ⇒ P s t -/
theorem t_walkstar_ind (P : fmap Nat infer_t → infer_t → Prop) :
    (∀ (s : fmap Nat infer_t) (t : infer_t),
        (∀ (ts : List infer_t) (tc0 : Nat) (a : infer_t),
            t_walk s t = Infer_Tapp ts tc0 ∧ MEM a ts → P s a) →
          P s t) →
      ∀ (s : fmap Nat infer_t) (t : infer_t), t_wfs s → P s t := by
  intro step s t hw
  exact unify.t_walkstar_ind s hw (P s) (step s) t

/- HOL4: t_walkstar s = (λx. t_walkstar s x) -/
theorem expand_lemma (s : fmap Nat infer_t) : t_walkstar s = fun x => t_walkstar s x := by
  rfl

/- HOL4: ∀s v. t_walkstar_side s v ⇔ t_wfs s -/
theorem t_walkstar_side_def (s : fmap Nat infer_t) (v : infer_t) : t_walkstar_side s v = t_wfs s := by
  rfl

/- HOL4: ∀P. (∀s t v. (∀ts tt a. t_walk s t = Infer_Tapp ts tt ∧ MEM a ts ⇒ P s a v) ⇒ P s t v) ⇒ ∀s t v. t_wfs s ⇒ P s t v -/
theorem t_oc_ind (P : fmap Nat infer_t → infer_t → Nat → Prop) :
    (∀ (s : fmap Nat infer_t) (t : infer_t) (v : Nat),
        (∀ (ts : List infer_t) (tt : Nat) (a : infer_t),
            t_walk s t = Infer_Tapp ts tt ∧ MEM a ts → P s a v) →
          P s t v) →
      ∀ (s : fmap Nat infer_t) (t : infer_t) (v : Nat), t_wfs s → P s t v := by
  intro step s t v hw
  exact t_walkstar_ind (fun m a => P m a v) (fun m a => step m a v) s t hw

/- HOL4: ∀xs P. EXISTS P xs ⇔ EXISTS I (MAP P xs) -/
theorem EXISTS_LEMMA {α : Type} (xs : List α) (P : α → Prop) : EXISTS P xs = EXISTS I (MAP P xs) := by
  induction xs <;> simp_all [EXISTS, I, MAP]

/- HOL4: ∀s t v. t_oc_side s t v ⇔ t_wfs s -/
theorem t_oc_side_def (s : fmap Nat infer_t) (t : infer_t) (v : Nat) : t_oc_side s t v = t_wfs s := by
  rfl

/- HOL4: ∀s t v. t_unify_side s t v ⇔ t_wfs s -/
theorem t_unify_side_def (s : fmap Nat infer_t) (t : infer_t) (v : infer_t) : t_unify_side s t v = t_wfs s := by
  rfl

/- HOL4: ∀s t v. ts_unify_side s t v ⇔ t_wfs s -/
theorem ts_unify_side_def (s : fmap Nat infer_t) (t : List infer_t) (v : List infer_t) :
    ts_unify_side s t v = t_wfs s := by
  rfl

/- HOL4: (λ(v2,v1). (v2,0,v1)) = (λv3. case v3 of (v2,v1) => (v2,0,v1)) -/
theorem pair_abs_hack :
    (fun (v2, v1) => (v2, 0, v1) : mlstring × infer_t → mlstring × Nat × infer_t) = fun v3 =>
      match v3 with
      | (v2, v1) => (v2, 0, v1) := by
  rfl

/- HOL4: ∀b. (if b then x1 else x2) x = if b then x1 x else x2 x -/
theorem if_apply {β α : Type} (x1 : β → α) (x2 : β → α) (x : β) (b : Prop) :
    (if b then x1 else x2) x = if b then x1 x else x2 x := by
  split <;> rfl

/- HOL4: ∀oo. option_CASE oo x1 x2 x = case oo of NONE => x1 x | SOME y => x2 y x -/
theorem option_case_apply {γ β α : Type} (x1 : γ → β) (x2 : α → γ → β) (x : γ) (oo : Option α) :
    (match oo with
        | none => x1
        | some x => x2 x)
        x =
      match oo with
      | none => x1 x
      | some y => x2 y x := by
  cases oo <;> rfl

/- HOL4: pair_CASE (x,y) f = f x y -/
theorem pr_CASE {γ β α : Type} (x : β) (y : γ) (f : β → γ → α) :
    (match (x, y) with
      | (x, x_1) => f x x_1) =
      f x y := by
  rfl

/- HOL4: ∀op. list_CASE op x1 x2 y = case op of [] => x1 y | z1::z2 => x2 z1 z2 y -/
theorem list_apply {γ β α : Type} (x1 : γ → β) (x2 : α → List α → γ → β) (y : γ) (op : List α) :
    (match op with
        | [] => x1
        | x :: x_1 => x2 x x_1)
        y =
      match op with
      | [] => x1 y
      | z1 :: z2 => x2 z1 z2 y := by
  cases op <;> rfl

/- HOL4: ty_var_name n = concat [«'»; if n < 28 then toString (CHR (n + ORD #"a")) else toString (&n)] -/
theorem ty_var_name_eq (n : Nat) :
    ty_var_name n =
      concat [implode (lit "'"), if n < 28 then chr_to_str (CHR (n + ORD (CHR 97))) else mlint.toString (int_of_num n)] := by
  unfold ty_var_name
  split <;> rfl

/- HOL4: ∀l x y z. t_wfs z.subst ⇒ add_constraint_side l x y z -/
theorem add_constraint_side_thm (l : loc_err_info) (x : infer_t) (y : infer_t) (z : infer_st) :
    t_wfs (infer_st.subst z) → add_constraint_side l x y z := by
  exact fun h => ⟨h, fun _ => h⟩

/- HOL4: ∀l x y z. t_wfs z.subst ⇒ add_constraints_side l x y z -/
theorem add_constraints_side_thm (l : loc_err_info) (x : List infer_t) (y : List infer_t) (z : infer_st) :
    t_wfs (infer_st.subst z) → add_constraints_side l x y z := by
  induction x generalizing y z with
  | nil =>
    intro _
    rw [add_constraints_side]
    intros
    contradiction
  | cons a as ih =>
    intro hw
    rw [add_constraints_side]
    rintro b bs h c cs rfl res st
    cases h
    refine ⟨add_constraint_side_thm _ _ _ _ hw, ?_⟩
    rintro he v rfl
    exact ⟨trivial, ih cs st (Aux.M16PartR.constraintWF he hw)⟩

/- HOL4: (let (a,b,c) = x in y a b c) z = (let (a,b,c) = x in y a b c z) -/
theorem LET3_APP {ε δ γ β α : Type} (y : β → γ → δ → ε → α) (x : β × γ × δ) (z : ε) :
    (let (a, (b, c)) := x;
        y a b c)
        z =
      let (a, (b, c)) := x;
      y a b c z := by
  rcases x with ⟨a, b, c⟩
  rfl

/- HOL4: MAP (type_name_subst tenvT) ts = MAP (λx. type_name_subst tenvT x) ts -/
theorem MAP_type_name_subst (tenvT : «namespace».namespace mlstring mlstring (List mlstring × t)) (ts : List ast_t) :
    MAP (type_name_subst tenvT) ts = MAP (fun x => type_name_subst tenvT x) ts := by
  rfl

/- HOL4: MAP (λ(x,y). foo x y) = MAP (λz. foo (FST z) (SND z)) -/
theorem lemma {γ β α : Type} (foo : α → β → γ) :
    (MAP fun (x, y) => foo x y) = MAP fun z => foo (Prod.fst z) (Prod.snd z) := by
  rfl

/- HOL4: (∀x::set s. P x) ⇔ EVERY P s -/
theorem EVERY_INTRO {α : Type} (s : List α) (P : α → Prop) :
    (RES_FORALL (LIST_TO_SET s) fun x => P x) = EVERY P s := by
  induction s with
  | nil => simp [RES_FORALL, LIST_TO_SET, EVERY]
  | cons a s ih =>
    rw [EVERY, ← ih]
    simp [RES_FORALL, LIST_TO_SET]

/- HOL4: ∀xs. EVERY P xs ⇔ EVERY I (MAP P xs) -/
theorem EVERY_EQ_EVERY {α : Type} (P : α → Prop) (xs : List α) : EVERY P xs = EVERY I (MAP P xs) := by
  induction xs <;> simp_all [EVERY, MAP, I]

/- HOL4: (∀l cenv p st. t_wfs st.subst ⇒ infer_p_side l cenv p st) ∧ ∀l cenv ps st. t_wfs st.subst ⇒ infer_ps_side l cenv ps st -/
set_option maxHeartbeats 3000000 in
theorem infer_p_side_thm :
    (∀ (l : loc_err_info) (cenv : inf_env) (p : pat) (st : infer_st),
        t_wfs (infer_st.subst st) → infer_p_side l cenv p st) ∧
      ∀ (l : loc_err_info) (cenv : inf_env) (ps : List pat) (st : infer_st),
        t_wfs (infer_st.subst st) → infer_ps_side l cenv ps st := by
  have aux (n : Nat) :
      (∀ (l : loc_err_info) (env : inf_env) (x : pat) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_p_side l env x st) ∧
      (∀ (l : loc_err_info) (env : inf_env) (x : List pat) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_ps_side l env x st) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      refine ⟨?_, ?_⟩
      all_goals first
      | (intro l env x st hs hw; rw [infer_p_side])
      | (intro l env x st hs hw; rw [infer_ps_side])
      all_goals repeat' first | (intros; with_reducible apply And.intro) | (intros; exact True.intro)
      all_goals intros
      all_goals subst_vars
      all_goals
        first
        | apply ih.1
        | apply ih.2
        | apply add_constraint_side_thm
        | apply add_constraints_side_thm
        | skip
      all_goals try (simp at hs; omega)
      all_goals
        repeat' first
        | assumption
        | (apply Aux.M16PartR.pWF; assumption)
        | (apply Aux.M16PartR.psWF; assumption)
        | (apply Aux.M16PartR.manyWF; assumption)
        | (apply Aux.M16PartR.lookupWF; assumption)
        | (apply Aux.M16PartR.annotWF; assumption)
        | (rename_i he; split at he <;> cases he)
  exact ⟨fun l env x st => (aux (sizeOf x + 1)).1 l env x st (Nat.lt_succ_self _),
    fun l env x st => (aux (sizeOf x + 1)).2 l env x st (Nat.lt_succ_self _)⟩

/- HOL4: (∀l ienv sa t st. t_wfs st.subst ⇒ infer_shape_side l ienv sa t st) ∧
  ∀l ienv sas ts st. t_wfs st.subst ⇒ infer_shapes_side l ienv sas ts st -/
set_option maxHeartbeats 3000000 in
theorem infer_shape_side_thm :
    (∀ (l : loc_err_info) (ienv : inf_env) (sa : shape_assert) (t : infer_t) (st : infer_st),
        t_wfs (infer_st.subst st) → infer_shape_side l ienv sa t st) ∧
      ∀ (l : loc_err_info) (ienv : inf_env) (sas : List shape_assert) (ts : List infer_t) (st : infer_st),
        t_wfs (infer_st.subst st) → infer_shapes_side l ienv sas ts st := by
  have aux (n : Nat) :
      (∀ (l : loc_err_info) (env : inf_env) (x : shape_assert) (t : infer_t) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_shape_side l env x t st) ∧
      (∀ (l : loc_err_info) (env : inf_env) (x : List shape_assert) (ts : List infer_t) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_shapes_side l env x ts st) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      refine ⟨?_, ?_⟩
      all_goals first
      | (intro l env x t st hs hw; rw [infer_shape_side])
      | (intro l env x ts st hs hw; rw [infer_shapes_side])
      all_goals repeat' first | (intros; with_reducible apply And.intro) | (intros; exact True.intro)
      all_goals intros
      all_goals subst_vars
      all_goals
        first
        | apply ih.1
        | apply ih.2
        | apply infer_p_side_thm.1
        | apply add_constraint_side_thm
        | apply add_constraints_side_thm
        | skip
      all_goals try (simp at hs; omega)
      all_goals
        repeat' first
        | assumption
        | (apply Aux.M16PartR.pWF; assumption)
        | (apply Aux.M16PartR.manyWF; assumption)
        | (apply Aux.M16PartR.freshWF; assumption)
        | (apply Aux.M16PartR.constraintWF; assumption)
        | (apply Aux.M16PartR.shapeWF; assumption)
  exact ⟨fun l env x t st => (aux (sizeOf x + 1)).1 l env x t st (Nat.lt_succ_self _),
    fun l env x ts st => (aux (sizeOf x + 1)).2 l env x ts st (Nat.lt_succ_self _)⟩

/- HOL4: (∀l menv e st. t_wfs st.subst ⇒ infer_e_side l menv e st) ∧
  (∀l menv es st. t_wfs st.subst ⇒ infer_es_side l menv es st) ∧
  (∀l menv pes t1 t2 st. t_wfs st.subst ⇒ infer_pes_side l menv pes t1 t2 st) ∧
  ∀l menv funs st. t_wfs st.subst ⇒ infer_funs_side l menv funs st -/
set_option maxHeartbeats 10000000 in
theorem infer_e_side_thm :
    (∀ (l : loc_err_info) (menv : inf_env) (e : exp) (st : infer_st),
        t_wfs (infer_st.subst st) → infer_e_side l menv e st) ∧
      (∀ (l : loc_err_info) (menv : inf_env) (es : List exp) (st : infer_st),
          t_wfs (infer_st.subst st) → infer_es_side l menv es st) ∧
        (∀ (l : loc_err_info) (menv : inf_env) (pes : List (pat × exp)) (t1 t2 : infer_t) (st : infer_st),
            t_wfs (infer_st.subst st) → infer_pes_side l menv pes t1 t2 st) ∧
          ∀ (l : loc_err_info) (menv : inf_env) (funs : List (mlstring × mlstring × exp)) (st : infer_st),
            t_wfs (infer_st.subst st) → infer_funs_side l menv funs st := by
  have operator {l op ts} {st : infer_st} (hw : t_wfs st.subst) :
      constrain_op_side l op ts st := by
    unfold constrain_op_side
    repeat' first | (intros; with_reducible apply And.intro) | (intros; exact True.intro)
    all_goals intros
    all_goals subst_vars
    all_goals first | apply add_constraint_side_thm | apply add_constraints_side_thm
    all_goals
      repeat' first
      | assumption
      | (apply Aux.M16PartR.constraintWF; assumption)
      | (apply Aux.M16PartR.freshWF; assumption)
  have aux (n : Nat) :
      (∀ (l : loc_err_info) (env : inf_env) (x : exp) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_e_side l env x st) ∧
      (∀ (l : loc_err_info) (env : inf_env) (x : List exp) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_es_side l env x st) ∧
      (∀ (l : loc_err_info) (env : inf_env) (x : List (pat × exp)) (t u : infer_t) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_pes_side l env x t u st) ∧
      (∀ (l : loc_err_info) (env : inf_env) (x : List (mlstring × mlstring × exp)) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_funs_side l env x st) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals first
      | (intro l env x st hs hw; rw [infer_e_side])
      | (intro l env x st hs hw; rw [infer_es_side])
      | (intro l env x t u st hs hw; rw [infer_pes_side])
      | (intro l env x st hs hw; rw [infer_funs_side])
      all_goals repeat' first | (intros; with_reducible apply And.intro) | (intros; exact True.intro)
      all_goals intros
      all_goals subst_vars
      all_goals
        first
        | apply ih.1
        | apply ih.2.1
        | apply ih.2.2.1
        | apply ih.2.2.2
        | apply infer_p_side_thm.1
        | apply infer_shape_side_thm.1
        | apply operator
        | apply add_constraint_side_thm
        | apply add_constraints_side_thm
        | skip
      all_goals try (simp at hs; omega)
      all_goals
        repeat' first
        | assumption
        | (apply Aux.M16PartR.eWF; assumption)
        | (apply Aux.M16PartR.esWF; assumption)
        | (apply Aux.M16PartR.funsWF; assumption)
        | (apply Aux.M16PartR.pWF; assumption)
        | (apply Aux.M16PartR.constraintWF; assumption)
        | (apply Aux.M16PartR.constraintsWF; assumption)
        | (apply Aux.M16PartR.freshWF; assumption)
        | (apply Aux.M16PartR.manyWF; assumption)
        | (apply Aux.M16PartR.dupsWF; assumption)
        | (apply Aux.M16PartR.lookupWF; assumption)
        | (apply Aux.M16PartR.openWF; assumption)
        | (apply Aux.M16PartR.annotWF; assumption)
        | (rename_i he; split at he <;> cases he)
  exact ⟨fun l env x st => (aux (sizeOf x + 1)).1 l env x st (Nat.lt_succ_self _),
    fun l env x st => (aux (sizeOf x + 1)).2.1 l env x st (Nat.lt_succ_self _),
    fun l env x t u st => (aux (sizeOf x + 1)).2.2.1 l env x t u st (Nat.lt_succ_self _),
    fun l env x st => (aux (sizeOf x + 1)).2.2.2 l env x st (Nat.lt_succ_self _)⟩

/- HOL4: ∀min start s x. LENGTH x = LENGTH (SND (SND (generalise_list min start s (MAP f (MAP SND x))))) -/
theorem generalise_list_length {β α : Type} (f : β → infer_t) (min : Nat) (start : Nat) (s : fmap Nat Nat) (x : List (α × β)) :
    LENGTH x = LENGTH (Prod.snd (Prod.snd (generalise_list min start s (MAP f (MAP Prod.snd x))))) := by
  obtain ⟨n, m, ts, h⟩ := show ∃ n m ts, generalise_list min start s (MAP f (MAP Prod.snd x)) = (n, m, ts) from
    ⟨_, _, _, rfl⟩
  rw [h]
  simpa [LENGTH, MAP] using (inferProps.generalise_list_length _ _ _ _ _ _ _ h).symm

/- HOL4: (∀d ienv s. t_wfs s.subst ⇒ infer_d_side ienv d s) ∧ ∀ds ienv s. t_wfs s.subst ⇒ infer_ds_side ienv ds s -/
set_option maxHeartbeats 3000000 in
theorem infer_d_side_thm :
    (∀ (d : dec) (ienv : inf_env) (s : infer_st), t_wfs (infer_st.subst s) → infer_d_side ienv d s) ∧
      ∀ (ds : List dec) (ienv : inf_env) (s : infer_st), t_wfs (infer_st.subst s) → infer_ds_side ienv ds s := by
  have aux (n : Nat) :
      (∀ (x : dec) (env : inf_env) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_d_side env x st) ∧
      (∀ (x : List dec) (env : inf_env) (st : infer_st),
        sizeOf x < n → t_wfs st.subst → infer_ds_side env x st) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      refine ⟨?_, ?_⟩
      all_goals first
      | (intro x env st hs hw; rw [infer_d_side])
      | (intro x env st hs hw; rw [infer_ds_side])
      all_goals repeat' first | (intros; with_reducible apply And.intro) | (intros; exact True.intro)
      all_goals intros
      all_goals subst_vars
      all_goals
        first
        | apply ih.1
        | apply ih.2
        | apply infer_p_side_thm.1
        | apply infer_e_side_thm.1
        | apply infer_e_side_thm.2.2.2
        | apply add_constraint_side_thm
        | apply add_constraints_side_thm
        | skip
      all_goals try (simp at hs; omega)
      all_goals
        repeat' first
        | assumption
        | (apply Aux.M16PartR.initWF; assumption)
        | (apply Aux.M16PartR.nextWF; assumption)
        | (apply Aux.M16PartR.manyWF; assumption)
        | (apply Aux.M16PartR.dupsWF; assumption)
        | (apply Aux.M16PartR.eWF; assumption)
        | (apply Aux.M16PartR.pWF; assumption)
        | (apply Aux.M16PartR.funsWF; assumption)
        | (apply Aux.M16PartR.constraintWF; assumption)
        | (apply Aux.M16PartR.constraintsWF; assumption)
        | (apply Aux.M16PartR.dWF; assumption)
        | (apply Aux.M16PartR.dsWF; assumption)
  exact ⟨fun x env st => (aux (sizeOf x + 1)).1 x env st (Nat.lt_succ_self _),
    fun x env st => (aux (sizeOf x + 1)).2 x env st (Nat.lt_succ_self _)⟩

/- HOL4: ∀e1M ls k v1. MEM (k,v1) (anub e1M ls) ⇒ MEM (k,v1) e1M -/
theorem MEM_anub {β α : Type} (e1M : List (α × β)) (ls : List α) (k : α) (v1 : β) :
    MEM (k, v1) (anub e1M ls) → MEM (k, v1) e1M := by
  induction e1M generalizing ls with
  | nil => simp [anub, MEM]
  | cons a xs ih =>
    rcases a with ⟨i, w⟩
    rw [anub]
    split
    · exact fun h => List.mem_cons_of_mem _ (ih _ h)
    · simp only [MEM, List.mem_cons]
      exact Or.imp_right (ih _)

/- HOL4: ∀ls acc k v. MEM (k,v) (anub ls acc) ⇔ ALOOKUP ls k = SOME v ∧ ¬MEM k acc -/
theorem ALOOKUP_MEM_anub {β α : Type} (ls : List (α × β)) (acc : List α) (k : α) (v : β) :
    MEM (k, v) (anub ls acc) = (ALOOKUP ls k = some v ∧ ¬MEM k acc) := by
  induction ls generalizing acc with
  | nil => simp [anub, ALOOKUP, MEM]
  | cons a xs ih =>
    rcases a with ⟨i, w⟩
    by_cases hi : i = k
    · subst i
      by_cases h : MEM k acc <;> simp [anub, ALOOKUP, h, ih, eq_comm]
    · by_cases h : MEM i acc <;>
        simp [anub, ALOOKUP, h, ih, hi, Ne.symm hi, show MEM k (i :: acc) ↔ MEM k acc by
          simp [MEM, Ne.symm hi]]

/- HOL4: ∀ls k. MEM k (MAP FST ls) ⇒ ∃v. ALOOKUP ls k = SOME v -/
theorem MEM_ALOOKUP {β α : Type} [Nonempty β] (ls : List (α × β)) (k : α) :
    MEM k (MAP Prod.fst ls) → ∃ v, ALOOKUP ls k = some v := by
  induction ls with
  | nil => simp [MEM, MAP]
  | cons a xs ih =>
    rcases a with ⟨i, w⟩
    rw [ALOOKUP]
    split
    · exact fun _ => ⟨_, rfl⟩
    · rename_i h
      simp only [MAP, List.map_cons, MEM, List.mem_cons, Ne.symm h, false_or]
      exact ih

/- HOL4: ∀ls R e1 e2. nsSub_compute ls R e1 e2 ⇔ nsSub_translate ls R e1 e2 -/
theorem nsSub_thm {δ γ β α : Type} (ls : List α) (R : «namespace».id α β → γ → δ → Prop) (e1 : «namespace».namespace α β γ) (e2 : «namespace».namespace α β δ) :
    nsSub_compute ls R e1 e2 = nsSub_translate ls R e1 e2 := by
  have convert {X Y Z : Type} (a : List (X × Y)) (b : List (X × Z))
      (S : X → Y → Z → Prop) (Q : X × Y → Prop)
      (step : ∀ k v, MEM (k,v) a → (Q (k,v) ↔ ∃ w, ALOOKUP b k = some w ∧ S k v w)) :
      namespaceProps.alistSub S a b = EVERY Q (anub a []) := by
    rw [namespaceProps.alistSub, ← EVERY_INTRO]
    apply propext
    rw [namespaceProps.alist_rel_restr_thm]
    constructor
    · rintro h ⟨k,v⟩ hm
      have ha := MEM_anub a [] k v hm
      apply (step k v ha).mpr
      obtain ⟨u,w,hu,hw,hs⟩ := h k (List.mem_map.mpr ⟨(k,v),ha,rfl⟩)
      have hv := ((ALOOKUP_MEM_anub a [] k v).mp hm).1
      rw [hv] at hu
      cases hu
      exact ⟨w,hw,hs⟩
    · intro h k hk
      obtain ⟨⟨i,u⟩,_,_⟩ := List.mem_map.mp hk
      letI : Nonempty Y := ⟨u⟩
      obtain ⟨v,hv⟩ := MEM_ALOOKUP a k hk
      have hm := (ALOOKUP_MEM_anub a [] k v).mpr ⟨hv, by simp [MEM]⟩
      obtain ⟨w,hw,hs⟩ := (step k v (MEM_anub a [] k v hm)).mp (h _ hm)
      exact ⟨v,w,hv,hw,hs⟩
  generalize hn : sizeOf e1 = n
  induction n using Nat.strongRecOn generalizing ls e1 e2 with
  | ind n ih =>
    cases e1 with
    | Bind a b =>
      cases e2 with
      | Bind c d =>
        rw [nsSub_compute, nsSub_translate]
        congr 1
        · apply convert
          intro k v _
          cases h : ALOOKUP c k <;> simp [h]
        · apply convert
          intro k v hm
          have hlt := List.sizeOf_lt_of_mem hm
          have hv : sizeOf v < n := by simp at hlt hn; omega
          cases h : ALOOKUP d k <;> simp [h, dif_pos hm, ih _ hv _ v _ rfl]

/- HOL4: infertype_prog_side x y -/
theorem infertype_prog_side_thm (x : inf_env) (y : List dec) : infertype_prog_side x y := by
  exact infer_d_side_thm.2 y x _ (inferProps.t_wfs_init_infer_state _)

end inferProg
