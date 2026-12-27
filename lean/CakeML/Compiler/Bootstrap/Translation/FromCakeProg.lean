import CakeML.Basis.MapProg
import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace from_cakeProg
open HOL
open mlmap (all lookup map)

/- HOL4: ∀m1 m2. mlmap_disjoint m1 m2 ⇔ all (λk v. IS_NONE (lookup m2 k)) m1 -/
def mlmap_disjoint {α β γ : Type} (m1 : map α β) (m2 : map α γ) : Prop :=
  all (fun k v => IS_NONE (lookup m2 k)) m1

end from_cakeProg

namespace from_cakeProg
open HOL
open ast (App Assert Con Dlet Dletrec Dlocal Dmod Fun Handle If Lannot Let Letrec Log Mat NoLocs Open Pas Pcon Pref Ptannot Pvar Raise Tannot ast_t dec exp locs lop op pat pat_bindings shape_assert)
open misc (app_list)
open mlstring (mlstring)
open source_dce (Names dce_decs free_vars insert_mod is_used long_names lookup_mod strip_mod union_names)
open source_lift_consts (KeepValue Lift LiftFunctions LiftValues allow_lift bind_all choose_name choose_names delete_all emit_dec is_Fun is_trivial lift_exp lift_funs lift_mode lift_tree lower_exp maps_disjoint tree_exp tree_fvs)

/- HOL4: source_dce_free_vars_ind ⇔
  ∀P0 P1 P2 P3.
    (∀v38 v39 v40.
       (∀x31_v1_ x30_v3_ x29_v2_ x28_v6_ x27_v5_ x26_v12_ x25_v11_ x24_v14_ x23_v13_ x22_v17_ x21_v16_ x20_v15_ x19_v20_
            x18_v19_ x17_v18_ x16_v22_ x15_v21_ x14_v26_ x13_v25_ x12_v24_ x11_v29_ x10_v28_ x9_v31_ x8_v30_ x7_v33_
            x6_v32_ x5_v35_ x4_v34_ x3_v37_ x2_v36_.
          (v40 = Raise x31_v1_ ⇒ P0 v38 v39 x31_v1_) ∧
          (v40 = Handle x30_v3_ x29_v2_ ⇒ P0 v38 v39 x30_v3_ ∧ P2 v38 (free_vars v38 v39 x30_v3_) x29_v2_) ∧
          (v40 = Con x28_v6_ x27_v5_ ⇒ P1 v38 v39 x27_v5_) ∧
          (v40 = Fun x26_v12_ x25_v11_ ⇒ P0 (x26_v12_::v38) v39 x25_v11_) ∧
          (v40 = App x24_v14_ x23_v13_ ⇒ P1 v38 v39 x23_v13_) ∧
          (v40 = Log x22_v17_ x21_v16_ x20_v15_ ⇒ P0 v38 (free_vars v38 v39 x21_v16_) x20_v15_ ∧ P0 v38 v39 x21_v16_) ∧
          (v40 = If x19_v20_ x18_v19_ x17_v18_ ⇒
           (P0 v38 (free_vars v38 (free_vars v38 v39 x19_v20_) x18_v19_) x17_v18_ ∧
            P0 v38 (free_vars v38 v39 x19_v20_) x18_v19_) ∧ P0 v38 v39 x19_v20_) ∧
          (v40 = Mat x16_v22_ x15_v21_ ⇒ P0 v38 v39 x16_v22_ ∧ P2 v38 (free_vars v38 v39 x16_v22_) x15_v21_) ∧
          (v40 = Let x14_v26_ x13_v25_ x12_v24_ ⇒
           ∀x1_v23_.
             (x14_v26_ = NONE ⇒ P0 v38 (free_vars v38 v39 x13_v25_) x12_v24_ ∧ P0 v38 v39 x13_v25_) ∧
             (x14_v26_ = SOME x1_v23_ ⇒ P0 (x1_v23_::v38) (free_vars v38 v39 x13_v25_) x12_v24_ ∧ P0 v38 v39 x13_v25_)) ∧
          (v40 = Letrec x11_v29_ x10_v28_ ⇒
           P0 (MAP FST x11_v29_ ++ v38) v39 x10_v28_ ∧
           P3 (MAP FST x11_v29_ ++ v38) (free_vars (MAP FST x11_v29_ ++ v38) v39 x10_v28_) x11_v29_) ∧
          (v40 = Tannot x9_v31_ x8_v30_ ⇒ P0 v38 v39 x9_v31_) ∧ (v40 = Lannot x7_v33_ x6_v32_ ⇒ P0 v38 v39 x7_v33_) ∧
          (v40 = Open x5_v35_ x4_v34_ ⇒ P0 v38 v39 x4_v34_) ∧ (v40 = Assert x3_v37_ x2_v36_ ⇒ P0 v38 v39 x3_v37_)) ⇒
       P0 v38 v39 v40) ∧
    (∀v3 v4 v5.
       (∀x2_v2_ x1_v1_. v5 = x2_v2_::x1_v1_ ⇒ P0 v3 v4 x2_v2_ ∧ P1 v3 (free_vars v3 v4 x2_v2_) x1_v1_) ⇒ P1 v3 v4 v5) ∧
    (∀v5 v6 v7.
       (∀x4_v4_ x3_v3_.
          v7 = x4_v4_::x3_v3_ ⇒
          ∀x2_v2_ x1_v1_.
            x4_v4_ = (x2_v2_,x1_v1_) ⇒
            P0 (pat_bindings x2_v2_ ++ v5) v6 x1_v1_ ∧ P2 v5 (free_vars (pat_bindings x2_v2_ ++ v5) v6 x1_v1_) x3_v3_) ⇒
       P2 v5 v6 v7) ∧
    (∀v7 v8 v9.
       (∀x6_v6_ x5_v5_.
          v9 = x6_v6_::x5_v5_ ⇒
          ∀x4_v4_ x3_v3_.
            x6_v6_ = (x4_v4_,x3_v3_) ⇒
            ∀x2_v2_ x1_v1_.
              x3_v3_ = (x2_v2_,x1_v1_) ⇒ P0 (x2_v2_::v7) v8 x1_v1_ ∧ P3 v7 (free_vars (x2_v2_::v7) v8 x1_v1_) x5_v5_) ⇒
       P3 v7 v8 v9) ⇒
    (∀v38 v39 v40. P0 v38 v39 v40) ∧ (∀v3 v4 v5. P1 v3 v4 v5) ∧ (∀v5 v6 v7. P2 v5 v6 v7) ∧ ∀v7 v8 v9. P3 v7 v8 v9 -/
def source_dce_free_vars_ind : Prop :=
  ∀ (P0 : List mlstring → fmap mlstring Unit × long_names → exp → Prop)
    (P1 : List mlstring → fmap mlstring Unit × long_names → List exp → Prop)
    (P2 : List mlstring → fmap mlstring Unit × long_names → List (pat × exp) → Prop)
    (P3 : List mlstring → fmap mlstring Unit × long_names → List (mlstring × mlstring × exp) → Prop),
    ((∀ (v38 : List mlstring) (v39 : fmap mlstring Unit × long_names) (v40 : exp),
          (∀ (x31_v1_ x30_v3_ : exp) (x29_v2_ : List (pat × exp)) (x28_v6_ : Option («namespace».id mlstring mlstring))
              (x27_v5_ : List exp) (x26_v12_ : mlstring) (x25_v11_ : exp) (x24_v14_ : op) (x23_v13_ : List exp)
              (x22_v17_ : lop) (x21_v16_ x20_v15_ x19_v20_ x18_v19_ x17_v18_ x16_v22_ : exp)
              (x15_v21_ : List (pat × exp)) (x14_v26_ : Option mlstring) (x13_v25_ x12_v24_ : exp)
              (x11_v29_ : List (mlstring × mlstring × exp)) (x10_v28_ x9_v31_ : exp) (x8_v30_ : ast_t) (x7_v33_ : exp)
              (x6_v32_ : locs) (x5_v35_ : List mlstring) (x4_v34_ x3_v37_ : exp) (x2_v36_ : shape_assert),
              (v40 = Raise x31_v1_ → P0 v38 v39 x31_v1_) ∧
                (v40 = Handle x30_v3_ x29_v2_ → P0 v38 v39 x30_v3_ ∧ P2 v38 (free_vars v38 v39 x30_v3_) x29_v2_) ∧
                  (v40 = Con x28_v6_ x27_v5_ → P1 v38 v39 x27_v5_) ∧
                    (v40 = Fun x26_v12_ x25_v11_ → P0 (x26_v12_ :: v38) v39 x25_v11_) ∧
                      (v40 = App x24_v14_ x23_v13_ → P1 v38 v39 x23_v13_) ∧
                        (v40 = Log x22_v17_ x21_v16_ x20_v15_ →
                            P0 v38 (free_vars v38 v39 x21_v16_) x20_v15_ ∧ P0 v38 v39 x21_v16_) ∧
                          (v40 = If x19_v20_ x18_v19_ x17_v18_ →
                              (P0 v38 (free_vars v38 (free_vars v38 v39 x19_v20_) x18_v19_) x17_v18_ ∧
                                  P0 v38 (free_vars v38 v39 x19_v20_) x18_v19_) ∧
                                P0 v38 v39 x19_v20_) ∧
                            (v40 = Mat x16_v22_ x15_v21_ →
                                P0 v38 v39 x16_v22_ ∧ P2 v38 (free_vars v38 v39 x16_v22_) x15_v21_) ∧
                              (v40 = Let x14_v26_ x13_v25_ x12_v24_ →
                                  ∀ (x1_v23_ : mlstring),
                                    (x14_v26_ = none →
                                        P0 v38 (free_vars v38 v39 x13_v25_) x12_v24_ ∧ P0 v38 v39 x13_v25_) ∧
                                      (x14_v26_ = some x1_v23_ →
                                        P0 (x1_v23_ :: v38) (free_vars v38 v39 x13_v25_) x12_v24_ ∧
                                          P0 v38 v39 x13_v25_)) ∧
                                (v40 = Letrec x11_v29_ x10_v28_ →
                                    P0 (APPEND (MAP Prod.fst x11_v29_) v38) v39 x10_v28_ ∧
                                      P3 (APPEND (MAP Prod.fst x11_v29_) v38)
                                        (free_vars (APPEND (MAP Prod.fst x11_v29_) v38) v39 x10_v28_) x11_v29_) ∧
                                  (v40 = Tannot x9_v31_ x8_v30_ → P0 v38 v39 x9_v31_) ∧
                                    (v40 = Lannot x7_v33_ x6_v32_ → P0 v38 v39 x7_v33_) ∧
                                      (v40 = Open x5_v35_ x4_v34_ → P0 v38 v39 x4_v34_) ∧
                                        (v40 = Assert x3_v37_ x2_v36_ → P0 v38 v39 x3_v37_)) →
            P0 v38 v39 v40) ∧
        (∀ (v3 : List mlstring) (v4 : fmap mlstring Unit × long_names) (v5 : List exp),
            (∀ (x2_v2_ : exp) (x1_v1_ : List exp),
                v5 = x2_v2_ :: x1_v1_ → P0 v3 v4 x2_v2_ ∧ P1 v3 (free_vars v3 v4 x2_v2_) x1_v1_) →
              P1 v3 v4 v5) ∧
          (∀ (v5 : List mlstring) (v6 : fmap mlstring Unit × long_names) (v7 : List (pat × exp)),
              (∀ (x4_v4_ : pat × exp) (x3_v3_ : List (pat × exp)),
                  v7 = x4_v4_ :: x3_v3_ →
                    ∀ (x2_v2_ : pat) (x1_v1_ : exp),
                      x4_v4_ = (x2_v2_, x1_v1_) →
                        P0 (APPEND (pat_bindings x2_v2_) v5) v6 x1_v1_ ∧
                          P2 v5 (free_vars (APPEND (pat_bindings x2_v2_) v5) v6 x1_v1_) x3_v3_) →
                P2 v5 v6 v7) ∧
            ∀ (v7 : List mlstring) (v8 : fmap mlstring Unit × long_names) (v9 : List (mlstring × mlstring × exp)),
              (∀ (x6_v6_ : mlstring × mlstring × exp) (x5_v5_ : List (mlstring × mlstring × exp)),
                  v9 = x6_v6_ :: x5_v5_ →
                    ∀ (x4_v4_ : mlstring) (x3_v3_ : mlstring × exp),
                      x6_v6_ = (x4_v4_, x3_v3_) →
                        ∀ (x2_v2_ : mlstring) (x1_v1_ : exp),
                          x3_v3_ = (x2_v2_, x1_v1_) →
                            P0 (x2_v2_ :: v7) v8 x1_v1_ ∧ P3 v7 (free_vars (x2_v2_ :: v7) v8 x1_v1_) x5_v5_) →
                P3 v7 v8 v9) →
      (∀ (v38 : List mlstring) (v39 : fmap mlstring Unit × long_names) (v40 : exp), P0 v38 v39 v40) ∧
        (∀ (v3 : List mlstring) (v4 : fmap mlstring Unit × long_names) (v5 : List exp), P1 v3 v4 v5) ∧
          (∀ (v5 : List mlstring) (v6 : fmap mlstring Unit × long_names) (v7 : List (pat × exp)), P2 v5 v6 v7) ∧
            ∀ (v7 : List mlstring) (v8 : fmap mlstring Unit × long_names) (v9 : List (mlstring × mlstring × exp)),
              P3 v7 v8 v9

/- HOL4: source_dce_union_names_ind ⇔
  ∀P0 P1.
    (∀v1 v2. P1 (SND v1) (SND v2) ⇒ P0 v1 v2) ∧
    (∀v6 v7.
       (∀x5_v5_.
          v6 = Names x5_v5_ ⇒
          ∀x4_v4_ x3_v3_.
            x5_v5_ = x4_v4_::x3_v3_ ⇒
            ∀x2_v2_ x1_v1_.
              x4_v4_ = (x2_v2_,x1_v1_) ⇒
              P0 x1_v1_ (lookup_mod v7 x2_v2_) ∧
              P1 (Names x3_v3_) (insert_mod v7 x2_v2_ (union_names x1_v1_ (lookup_mod v7 x2_v2_)))) ⇒
       P1 v6 v7) ⇒
    (∀v1 v2. P0 v1 v2) ∧ ∀v6 v7. P1 v6 v7 -/
def source_dce_union_names_ind : Prop :=
  ∀ (P0 : fmap mlstring Unit × long_names → fmap mlstring Unit × long_names → Prop)
    (P1 : long_names → long_names → Prop),
    ((∀ (v1 v2 : fmap mlstring Unit × long_names), P1 (Prod.snd v1) (Prod.snd v2) → P0 v1 v2) ∧
        ∀ (v6 v7 : long_names),
          (∀ (x5_v5_ : List (mlstring × fmap mlstring Unit × long_names)),
              v6 = Names x5_v5_ →
                ∀ (x4_v4_ : mlstring × fmap mlstring Unit × long_names)
                  (x3_v3_ : List (mlstring × fmap mlstring Unit × long_names)),
                  x5_v5_ = x4_v4_ :: x3_v3_ →
                    ∀ (x2_v2_ : mlstring) (x1_v1_ : fmap mlstring Unit × long_names),
                      x4_v4_ = (x2_v2_, x1_v1_) →
                        P0 x1_v1_ (lookup_mod v7 x2_v2_) ∧
                          P1 (Names x3_v3_) (insert_mod v7 x2_v2_ (union_names x1_v1_ (lookup_mod v7 x2_v2_)))) →
            P1 v6 v7) →
      (∀ (v1 v2 : fmap mlstring Unit × long_names), P0 v1 v2) ∧ ∀ (v6 v7 : long_names), P1 v6 v7

/- HOL4: source_dce_prune_pat_ind ⇔
  ∀P0 P1.
    (∀v10 v11.
       (∀x7_v4_ x6_v3_ x5_v5_ x4_v7_ x3_v6_ x2_v9_ x1_v8_.
          (v11 = Pcon x7_v4_ x6_v3_ ⇒ P1 v10 x6_v3_) ∧ (v11 = Pref x5_v5_ ⇒ P0 v10 x5_v5_) ∧
          (v11 = Pas x4_v7_ x3_v6_ ⇒ (is_used v10 x3_v6_ ⇒ P0 v10 x4_v7_) ∧ (¬is_used v10 x3_v6_ ⇒ P0 v10 x4_v7_)) ∧
          (v11 = Ptannot x2_v9_ x1_v8_ ⇒ P0 v10 x2_v9_)) ⇒
       P0 v10 v11) ∧ (∀v3 v4. (∀x2_v2_ x1_v1_. v4 = x2_v2_::x1_v1_ ⇒ P0 v3 x2_v2_ ∧ P1 v3 x1_v1_) ⇒ P1 v3 v4) ⇒
    (∀v10 v11. P0 v10 v11) ∧ ∀v3 v4. P1 v3 v4 -/
def source_dce_prune_pat_ind : Prop :=
  ∀ (P0 : fmap mlstring Unit × long_names → pat → Prop) (P1 : fmap mlstring Unit × long_names → List pat → Prop),
    ((∀ (v10 : fmap mlstring Unit × long_names) (v11 : pat),
          (∀ (x7_v4_ : Option («namespace».id mlstring mlstring)) (x6_v3_ : List pat) (x5_v5_ x4_v7_ : pat)
              (x3_v6_ : mlstring) (x2_v9_ : pat) (x1_v8_ : ast_t),
              (v11 = Pcon x7_v4_ x6_v3_ → P1 v10 x6_v3_) ∧
                (v11 = Pref x5_v5_ → P0 v10 x5_v5_) ∧
                  (v11 = Pas x4_v7_ x3_v6_ →
                      (is_used v10 x3_v6_ → P0 v10 x4_v7_) ∧ (¬is_used v10 x3_v6_ → P0 v10 x4_v7_)) ∧
                    (v11 = Ptannot x2_v9_ x1_v8_ → P0 v10 x2_v9_)) →
            P0 v10 v11) ∧
        ∀ (v3 : fmap mlstring Unit × long_names) (v4 : List pat),
          (∀ (x2_v2_ : pat) (x1_v1_ : List pat), v4 = x2_v2_ :: x1_v1_ → P0 v3 x2_v2_ ∧ P1 v3 x1_v1_) → P1 v3 v4) →
      (∀ (v10 : fmap mlstring Unit × long_names) (v11 : pat), P0 v10 v11) ∧
        ∀ (v3 : fmap mlstring Unit × long_names) (v4 : List pat), P1 v3 v4

/- HOL4: source_dce_dce_decs_ind ⇔
  ∀P0 P1.
    (∀v10 v9.
       (∀x4_v8_ x3_v7_.
          v9 = x4_v8_::x3_v7_ ⇒ P0 v10 x3_v7_ ∧ ∀x2_v5_ x1_v4_. dce_decs v10 x3_v7_ = (x2_v5_,x1_v4_) ⇒ P1 x1_v4_ x4_v8_) ⇒
       P0 v10 v9) ∧
    (∀v33 v34.
       (∀x6_v20_ x5_v19_ x4_v29_ x3_v28_.
          (v34 = Dmod x6_v20_ x5_v19_ ⇒ P0 (strip_mod x6_v20_ v33) x5_v19_) ∧
          (v34 = Dlocal x4_v29_ x3_v28_ ⇒
           P0 v33 x3_v28_ ∧ ∀x2_v26_ x1_v25_. dce_decs v33 x3_v28_ = (x2_v26_,x1_v25_) ⇒ P0 x1_v25_ x4_v29_)) ⇒
       P1 v33 v34) ⇒
    (∀v10 v9. P0 v10 v9) ∧ ∀v33 v34. P1 v33 v34 -/
def source_dce_dce_decs_ind : Prop :=
  ∀ (P0 : fmap mlstring Unit × long_names → List dec → Prop) (P1 : fmap mlstring Unit × long_names → dec → Prop),
    ((∀ (v10 : fmap mlstring Unit × long_names) (v9 : List dec),
          (∀ (x4_v8_ : dec) (x3_v7_ : List dec),
              v9 = x4_v8_ :: x3_v7_ →
                P0 v10 x3_v7_ ∧
                  ∀ (x2_v5_ : app_list dec) (x1_v4_ : fmap mlstring Unit × long_names),
                    dce_decs v10 x3_v7_ = (x2_v5_, x1_v4_) → P1 x1_v4_ x4_v8_) →
            P0 v10 v9) ∧
        ∀ (v33 : fmap mlstring Unit × long_names) (v34 : dec),
          (∀ (x6_v20_ : mlstring) (x5_v19_ x4_v29_ x3_v28_ : List dec),
              (v34 = Dmod x6_v20_ x5_v19_ → P0 (strip_mod x6_v20_ v33) x5_v19_) ∧
                (v34 = Dlocal x4_v29_ x3_v28_ →
                  P0 v33 x3_v28_ ∧
                    ∀ (x2_v26_ : app_list dec) (x1_v25_ : fmap mlstring Unit × long_names),
                      dce_decs v33 x3_v28_ = (x2_v26_, x1_v25_) → P0 x1_v25_ x4_v29_)) →
            P1 v33 v34) →
      (∀ (v10 : fmap mlstring Unit × long_names) (v9 : List dec), P0 v10 v9) ∧
        ∀ (v33 : fmap mlstring Unit × long_names) (v34 : dec), P1 v33 v34

/- HOL4: source_lift_consts_lift_exp_ind ⇔
  ∀P0 P1 P2 P3 P4.
    (∀v11 v12 v8 v9 v10.
       (∀x4_v7_ x3_v6_ x2_v5_ x1_v4_.
          v10 = Lift x4_v7_ x3_v6_ x2_v5_ x1_v4_ ⇒
          (((x2_v5_ ∧ (v11 = LiftValues ∨ v11 = LiftFunctions ∧ is_Fun x4_v7_)) ∧ maps_disjoint x3_v6_ v12) ∧
           ¬is_trivial x4_v7_ ⇒
           P1 LiftFunctions v12 v8 v9 (Lift x4_v7_ x3_v6_ x2_v5_ x1_v4_)) ∧
          (¬(((x2_v5_ ∧ (v11 = LiftValues ∨ v11 = LiftFunctions ∧ is_Fun x4_v7_)) ∧ maps_disjoint x3_v6_ v12) ∧
            ¬is_trivial x4_v7_) ⇒
           P1 v11 v12 v8 v9 (Lift x4_v7_ x3_v6_ x2_v5_ x1_v4_))) ⇒
       P0 v11 v12 v8 v9 v10) ∧
    (∀v163 v164 v165 v166 v167.
       (∀x99_v162_ x98_v161_ x97_v160_ x96_v159_.
          v167 = Lift x99_v162_ x98_v161_ x97_v160_ x96_v159_ ⇒
          ∀x95_v8_ x94_v18_ x93_v17_ x92_v24_ x91_v23_ x90_v36_ x89_v35_ x88_v42_ x87_v41_ x86_v57_ x85_v56_ x84_v55_
              x83_v77_ x82_v76_ x81_v75_ x80_v87_ x79_v86_ x78_v119_ x77_v118_ x76_v117_ x75_v146_ x74_v145_ x73_v158_
              x72_v157_.
            (x99_v162_ = Raise x95_v8_ ⇒
             ∀x2_v7_ x1_v6_. x96_v159_ = x2_v7_::x1_v6_ ⇒ x1_v6_ = [] ⇒ P0 v163 v164 v165 v166 x2_v7_) ∧
            (x99_v162_ = Handle x94_v18_ x93_v17_ ⇒
             ∀x6_v16_ x5_v15_.
               x96_v159_ = x6_v16_::x5_v15_ ⇒
               P0 v163 v164 v165 v166 x6_v16_ ∧
               ∀x4_v13_ x3_v12_.
                 lift_exp v163 v164 v165 v166 x6_v16_ = (x4_v13_,x3_v12_) ⇒
                 P3 v163 v164 v165 x3_v12_ (MAP FST x93_v17_) x5_v15_) ∧
            (x99_v162_ = Con x92_v24_ x91_v23_ ⇒ P2 v163 v164 v165 v166 x96_v159_) ∧
            (x99_v162_ = Fun x90_v36_ x89_v35_ ⇒
             ∀x8_v34_ x7_v33_.
               x96_v159_ = x8_v34_::x7_v33_ ⇒
               x7_v33_ = [] ⇒
               (is_Fun (tree_exp x8_v34_) ⇒ P1 LiftValues v164⟨x90_v36_ ↦ ()⟩ (v165 \\ x90_v36_) v166 x8_v34_) ∧
               (¬is_Fun (tree_exp x8_v34_) ⇒ P0 LiftValues v164⟨x90_v36_ ↦ ()⟩ (v165 \\ x90_v36_) v166 x8_v34_)) ∧
            (x99_v162_ = App x88_v42_ x87_v41_ ⇒
             P2 (if allow_lift x88_v42_ x87_v41_ then v163 else KeepValue) v164 v165 v166 x96_v159_) ∧
            (x99_v162_ = Log x86_v57_ x85_v56_ x84_v55_ ⇒
             ∀x14_v54_ x13_v53_.
               x96_v159_ = x14_v54_::x13_v53_ ⇒
               ∀x12_v52_ x11_v51_.
                 x13_v53_ = x12_v52_::x11_v51_ ⇒
                 x11_v51_ = [] ⇒
                 P0 v163 v164 v165 v166 x14_v54_ ∧
                 ∀x10_v47_ x9_v46_.
                   lift_exp v163 v164 v165 v166 x14_v54_ = (x10_v47_,x9_v46_) ⇒ P0 v163 v164 v165 x9_v46_ x12_v52_) ∧
            (x99_v162_ = If x83_v77_ x82_v76_ x81_v75_ ⇒
             ∀x24_v74_ x23_v73_.
               x96_v159_ = x24_v74_::x23_v73_ ⇒
               ∀x22_v72_ x21_v71_.
                 x23_v73_ = x22_v72_::x21_v71_ ⇒
                 ∀x20_v70_ x19_v69_.
                   x21_v71_ = x20_v70_::x19_v69_ ⇒
                   x19_v69_ = [] ⇒
                   P0 v163 v164 v165 v166 x24_v74_ ∧
                   ∀x18_v65_ x17_v64_.
                     lift_exp v163 v164 v165 v166 x24_v74_ = (x18_v65_,x17_v64_) ⇒
                     P0 v163 v164 v165 x17_v64_ x22_v72_ ∧
                     ∀x16_v62_ x15_v61_.
                       lift_exp v163 v164 v165 x17_v64_ x22_v72_ = (x16_v62_,x15_v61_) ⇒
                       P0 v163 v164 v165 x15_v61_ x20_v70_) ∧
            (x99_v162_ = Mat x80_v87_ x79_v86_ ⇒
             ∀x28_v85_ x27_v84_.
               x96_v159_ = x28_v85_::x27_v84_ ⇒
               P0 v163 v164 v165 v166 x28_v85_ ∧
               ∀x26_v82_ x25_v81_.
                 lift_exp v163 v164 v165 v166 x28_v85_ = (x26_v82_,x25_v81_) ⇒
                 P3 v163 v164 v165 x25_v81_ (MAP FST x79_v86_) x27_v84_) ∧
            (x99_v162_ = Let x78_v119_ x77_v118_ x76_v117_ ⇒
             ∀x41_v116_ x40_v115_.
               x96_v159_ = x41_v116_::x40_v115_ ⇒
               ∀x39_v114_ x38_v113_.
                 x40_v115_ = x39_v114_::x38_v113_ ⇒
                 x38_v113_ = [] ⇒
                 ∀x37_v109_.
                   (x78_v119_ = NONE ⇒
                    P0 v163 v164 v165 v166 x41_v116_ ∧
                    ∀x30_v92_ x29_v91_.
                      lift_exp v163 v164 v165 v166 x41_v116_ = (x30_v92_,x29_v91_) ⇒
                      P0 v163 v164 v165 x29_v91_ x39_v114_) ∧
                   (x78_v119_ = SOME x37_v109_ ⇒
                    ((v163 ≠ KeepValue ∧ is_Fun (tree_exp x41_v116_)) ∧ maps_disjoint (tree_fvs x41_v116_) v164 ⇒
                     P1 v163 v164 v165 v166 x41_v116_ ∧
                     ∀x34_v99_ x33_v98_.
                       lower_exp v163 v164 v165 v166 x41_v116_ = (x34_v99_,x33_v98_) ⇒
                       ∀x32_v96_ x31_v95_.
                         choose_name v164 x37_v109_ x33_v98_ = (x32_v96_,x31_v95_) ⇒
                         P0 v163 (v164 \\ x37_v109_) v165⟨x37_v109_ ↦ x32_v96_⟩
                           (emit_dec (Dlet NoLocs (Pvar x32_v96_) x34_v99_) x31_v95_) x39_v114_) ∧
                    (¬((v163 ≠ KeepValue ∧ is_Fun (tree_exp x41_v116_)) ∧ maps_disjoint (tree_fvs x41_v116_) v164) ⇒
                     P0 v163 v164 v165 v166 x41_v116_ ∧
                     ∀x36_v105_ x35_v104_.
                       lift_exp v163 v164 v165 v166 x41_v116_ = (x36_v105_,x35_v104_) ⇒
                       P0 v163 v164⟨x37_v109_ ↦ ()⟩ (v165 \\ x37_v109_) x35_v104_ x39_v114_))) ∧
            (x99_v162_ = Letrec x75_v146_ x74_v145_ ⇒
             ∀x69_v144_ x68_v143_.
               x96_v159_ = x69_v144_::x68_v143_ ⇒
               (v163 ≠ KeepValue ∧ maps_disjoint x98_v161_ v164 ⇒
                ∀x45_v127_ x44_v126_.
                  choose_names v164 (MAP FST x75_v146_) v166 = (x45_v127_,x44_v126_) ⇒
                  P4 (bind_all (MAP FST x75_v146_) (delete_all (MAP FST x75_v146_) v164))
                    (v165 |++ ZIP (MAP FST x75_v146_,x45_v127_)) x44_v126_ (ZIP (x45_v127_,MAP (FST ∘ SND) x75_v146_))
                    x68_v143_ ∧
                  ∀x43_v122_ x42_v121_.
                    lift_funs (bind_all (MAP FST x75_v146_) (delete_all (MAP FST x75_v146_) v164))
                      (v165 |++ ZIP (MAP FST x75_v146_,x45_v127_)) x44_v126_ (ZIP (x45_v127_,MAP (FST ∘ SND) x75_v146_))
                      x68_v143_ = (x43_v122_,x42_v121_) ⇒
                    P0 v163 (delete_all (MAP FST x75_v146_) v164) (v165 |++ ZIP (MAP FST x75_v146_,x45_v127_))
                      (emit_dec (Dletrec NoLocs x43_v122_) x42_v121_) x69_v144_) ∧
               (¬(v163 ≠ KeepValue ∧ maps_disjoint x98_v161_ v164) ⇒
                P4 (bind_all (MAP FST x75_v146_) v164) (delete_all (MAP FST x75_v146_) v165) v166
                  (MAP (λx55_v139_. case x55_v139_ of (x54_v138_,x52_v136_,x51_v135_) => (x54_v138_,x52_v136_))
                     x75_v146_) x68_v143_ ∧
                ∀x67_v133_ x66_v132_.
                  lift_funs (bind_all (MAP FST x75_v146_) v164) (delete_all (MAP FST x75_v146_) v165) v166
                    (MAP (λx65_v139_. case x65_v139_ of (x64_v138_,x62_v136_,x61_v135_) => (x64_v138_,x62_v136_))
                       x75_v146_) x68_v143_ = (x67_v133_,x66_v132_) ⇒
                  P0 v163 (bind_all (MAP FST x75_v146_) v164) (delete_all (MAP FST x75_v146_) v165) x66_v132_ x69_v144_)) ∧
            (x99_v162_ = Assert x73_v158_ x72_v157_ ⇒
             ∀x71_v156_ x70_v155_. x96_v159_ = x71_v156_::x70_v155_ ⇒ x70_v155_ = [] ⇒ P0 v163 v164 v165 v166 x71_v156_)) ⇒
       P1 v163 v164 v165 v166 v167) ∧
    (∀v13 v9 v10 v11 v12.
       (∀x4_v8_ x3_v7_.
          v12 = x4_v8_::x3_v7_ ⇒
          P0 v13 v9 v10 v11 x4_v8_ ∧
          ∀x2_v5_ x1_v4_. lift_exp v13 v9 v10 v11 x4_v8_ = (x2_v5_,x1_v4_) ⇒ P2 v13 v9 v10 x1_v4_ x3_v7_) ⇒
       P2 v13 v9 v10 v11 v12) ∧
    (∀v12 v13 v14 v15 v16 v17.
       (∀x6_v11_ x5_v10_.
          v16 = x6_v11_::x5_v10_ ⇒
          ∀x4_v9_ x3_v8_.
            v17 = x4_v9_::x3_v8_ ⇒
            P0 v12 (bind_all (pat_bindings x6_v11_) v13) (delete_all (pat_bindings x6_v11_) v14) v15 x4_v9_ ∧
            ∀x2_v5_ x1_v4_.
              lift_exp v12 (bind_all (pat_bindings x6_v11_) v13) (delete_all (pat_bindings x6_v11_) v14) v15 x4_v9_ =
              (x2_v5_,x1_v4_) ⇒
              P3 v12 v13 v14 x1_v4_ x5_v10_ x3_v8_) ⇒
       P3 v12 v13 v14 v15 v16 v17) ∧
    (∀v15 v16 v17 v18 v19.
       (∀x8_v14_ x7_v13_.
          v18 = x8_v14_::x7_v13_ ⇒
          ∀x6_v12_ x5_v11_.
            v19 = x6_v12_::x5_v11_ ⇒
            ∀x4_v10_ x3_v9_.
              x8_v14_ = (x4_v10_,x3_v9_) ⇒
              ((is_Fun (tree_exp x6_v12_) ⇒ P1 LiftValues v15⟨x3_v9_ ↦ ()⟩ (v16 \\ x3_v9_) v17 x6_v12_) ∧
               (¬is_Fun (tree_exp x6_v12_) ⇒ P0 LiftValues v15⟨x3_v9_ ↦ ()⟩ (v16 \\ x3_v9_) v17 x6_v12_)) ∧
              ∀x2_v5_ x1_v4_.
                (if is_Fun (tree_exp x6_v12_) then lower_exp LiftValues v15⟨x3_v9_ ↦ ()⟩ (v16 \\ x3_v9_) v17 x6_v12_
                 else lift_exp LiftValues v15⟨x3_v9_ ↦ ()⟩ (v16 \\ x3_v9_) v17 x6_v12_) = (x2_v5_,x1_v4_) ⇒
                P4 v15 v16 x1_v4_ x7_v13_ x5_v11_) ⇒
       P4 v15 v16 v17 v18 v19) ⇒
    (∀v11 v12 v8 v9 v10. P0 v11 v12 v8 v9 v10) ∧ (∀v163 v164 v165 v166 v167. P1 v163 v164 v165 v166 v167) ∧
    (∀v13 v9 v10 v11 v12. P2 v13 v9 v10 v11 v12) ∧ (∀v12 v13 v14 v15 v16 v17. P3 v12 v13 v14 v15 v16 v17) ∧
    ∀v15 v16 v17 v18 v19. P4 v15 v16 v17 v18 v19 -/
def source_lift_consts_lift_exp_ind : Prop :=
  ∀
    (P0 P1 :
      lift_mode → fmap mlstring Unit → fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → lift_tree → Prop)
    (P2 :
      lift_mode →
        fmap mlstring Unit → fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → List lift_tree → Prop)
    (P3 :
      lift_mode →
        fmap mlstring Unit →
          fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → List pat → List lift_tree → Prop)
    (P4 :
      fmap mlstring Unit →
        fmap mlstring mlstring →
          Nat × List dec × fmap mlstring Unit → List (mlstring × mlstring) → List lift_tree → Prop),
    ((∀ (v11 : lift_mode) (v12 : fmap mlstring Unit) (v8 : fmap mlstring mlstring)
          (v9 : Nat × List dec × fmap mlstring Unit) (v10 : lift_tree),
          (∀ (x4_v7_ : exp) (x3_v6_ : fmap mlstring Unit) (x2_v5_ : Prop) (x1_v4_ : List lift_tree),
              v10 = Lift x4_v7_ x3_v6_ x2_v5_ x1_v4_ →
                (((x2_v5_ ∧ (v11 = LiftValues ∨ v11 = LiftFunctions ∧ is_Fun x4_v7_)) ∧ maps_disjoint x3_v6_ v12) ∧
                      ¬is_trivial x4_v7_ →
                    P1 LiftFunctions v12 v8 v9 (Lift x4_v7_ x3_v6_ x2_v5_ x1_v4_)) ∧
                  (¬(((x2_v5_ ∧ (v11 = LiftValues ∨ v11 = LiftFunctions ∧ is_Fun x4_v7_)) ∧ maps_disjoint x3_v6_ v12) ∧
                        ¬is_trivial x4_v7_) →
                    P1 v11 v12 v8 v9 (Lift x4_v7_ x3_v6_ x2_v5_ x1_v4_))) →
            P0 v11 v12 v8 v9 v10) ∧
        (∀ (v163 : lift_mode) (v164 : fmap mlstring Unit) (v165 : fmap mlstring mlstring)
            (v166 : Nat × List dec × fmap mlstring Unit) (v167 : lift_tree),
            (∀ (x99_v162_ : exp) (x98_v161_ : fmap mlstring Unit) (x97_v160_ : Prop) (x96_v159_ : List lift_tree),
                v167 = Lift x99_v162_ x98_v161_ x97_v160_ x96_v159_ →
                  ∀ (x95_v8_ x94_v18_ : exp) (x93_v17_ : List (pat × exp))
                    (x92_v24_ : Option («namespace».id mlstring mlstring)) (x91_v23_ : List exp) (x90_v36_ : mlstring)
                    (x89_v35_ : exp) (x88_v42_ : op) (x87_v41_ : List exp) (x86_v57_ : lop)
                    (x85_v56_ x84_v55_ x83_v77_ x82_v76_ x81_v75_ x80_v87_ : exp) (x79_v86_ : List (pat × exp))
                    (x78_v119_ : Option mlstring) (x77_v118_ x76_v117_ : exp)
                    (x75_v146_ : List (mlstring × mlstring × exp)) (x74_v145_ x73_v158_ : exp)
                    (x72_v157_ : shape_assert),
                    (x99_v162_ = Raise x95_v8_ →
                        ∀ (x2_v7_ : lift_tree) (x1_v6_ : List lift_tree),
                          x96_v159_ = x2_v7_ :: x1_v6_ → x1_v6_ = [] → P0 v163 v164 v165 v166 x2_v7_) ∧
                      (x99_v162_ = Handle x94_v18_ x93_v17_ →
                          ∀ (x6_v16_ : lift_tree) (x5_v15_ : List lift_tree),
                            x96_v159_ = x6_v16_ :: x5_v15_ →
                              P0 v163 v164 v165 v166 x6_v16_ ∧
                                ∀ (x4_v13_ : exp) (x3_v12_ : Nat × List dec × fmap mlstring Unit),
                                  lift_exp v163 v164 v165 v166 x6_v16_ = (x4_v13_, x3_v12_) →
                                    P3 v163 v164 v165 x3_v12_ (MAP Prod.fst x93_v17_) x5_v15_) ∧
                        (x99_v162_ = Con x92_v24_ x91_v23_ → P2 v163 v164 v165 v166 x96_v159_) ∧
                          (x99_v162_ = Fun x90_v36_ x89_v35_ →
                              ∀ (x8_v34_ : lift_tree) (x7_v33_ : List lift_tree),
                                x96_v159_ = x8_v34_ :: x7_v33_ →
                                  x7_v33_ = [] →
                                    (is_Fun (tree_exp x8_v34_) →
                                        P1 LiftValues (FUPDATE v164 (x90_v36_, PUnit.unit)) (fdomsub v165 x90_v36_) v166
                                          x8_v34_) ∧
                                      (¬is_Fun (tree_exp x8_v34_) →
                                        P0 LiftValues (FUPDATE v164 (x90_v36_, PUnit.unit)) (fdomsub v165 x90_v36_) v166
                                          x8_v34_)) ∧
                            (x99_v162_ = App x88_v42_ x87_v41_ →
                                P2 (if allow_lift x88_v42_ x87_v41_ then v163 else KeepValue) v164 v165 v166
                                  x96_v159_) ∧
                              (x99_v162_ = Log x86_v57_ x85_v56_ x84_v55_ →
                                  ∀ (x14_v54_ : lift_tree) (x13_v53_ : List lift_tree),
                                    x96_v159_ = x14_v54_ :: x13_v53_ →
                                      ∀ (x12_v52_ : lift_tree) (x11_v51_ : List lift_tree),
                                        x13_v53_ = x12_v52_ :: x11_v51_ →
                                          x11_v51_ = [] →
                                            P0 v163 v164 v165 v166 x14_v54_ ∧
                                              ∀ (x10_v47_ : exp) (x9_v46_ : Nat × List dec × fmap mlstring Unit),
                                                lift_exp v163 v164 v165 v166 x14_v54_ = (x10_v47_, x9_v46_) →
                                                  P0 v163 v164 v165 x9_v46_ x12_v52_) ∧
                                (x99_v162_ = If x83_v77_ x82_v76_ x81_v75_ →
                                    ∀ (x24_v74_ : lift_tree) (x23_v73_ : List lift_tree),
                                      x96_v159_ = x24_v74_ :: x23_v73_ →
                                        ∀ (x22_v72_ : lift_tree) (x21_v71_ : List lift_tree),
                                          x23_v73_ = x22_v72_ :: x21_v71_ →
                                            ∀ (x20_v70_ : lift_tree) (x19_v69_ : List lift_tree),
                                              x21_v71_ = x20_v70_ :: x19_v69_ →
                                                x19_v69_ = [] →
                                                  P0 v163 v164 v165 v166 x24_v74_ ∧
                                                    ∀ (x18_v65_ : exp) (x17_v64_ : Nat × List dec × fmap mlstring Unit),
                                                      lift_exp v163 v164 v165 v166 x24_v74_ = (x18_v65_, x17_v64_) →
                                                        P0 v163 v164 v165 x17_v64_ x22_v72_ ∧
                                                          ∀ (x16_v62_ : exp)
                                                            (x15_v61_ : Nat × List dec × fmap mlstring Unit),
                                                            lift_exp v163 v164 v165 x17_v64_ x22_v72_ =
                                                                (x16_v62_, x15_v61_) →
                                                              P0 v163 v164 v165 x15_v61_ x20_v70_) ∧
                                  (x99_v162_ = Mat x80_v87_ x79_v86_ →
                                      ∀ (x28_v85_ : lift_tree) (x27_v84_ : List lift_tree),
                                        x96_v159_ = x28_v85_ :: x27_v84_ →
                                          P0 v163 v164 v165 v166 x28_v85_ ∧
                                            ∀ (x26_v82_ : exp) (x25_v81_ : Nat × List dec × fmap mlstring Unit),
                                              lift_exp v163 v164 v165 v166 x28_v85_ = (x26_v82_, x25_v81_) →
                                                P3 v163 v164 v165 x25_v81_ (MAP Prod.fst x79_v86_) x27_v84_) ∧
                                    (x99_v162_ = Let x78_v119_ x77_v118_ x76_v117_ →
                                        ∀ (x41_v116_ : lift_tree) (x40_v115_ : List lift_tree),
                                          x96_v159_ = x41_v116_ :: x40_v115_ →
                                            ∀ (x39_v114_ : lift_tree) (x38_v113_ : List lift_tree),
                                              x40_v115_ = x39_v114_ :: x38_v113_ →
                                                x38_v113_ = [] →
                                                  ∀ (x37_v109_ : mlstring),
                                                    (x78_v119_ = none →
                                                        P0 v163 v164 v165 v166 x41_v116_ ∧
                                                          ∀ (x30_v92_ : exp)
                                                            (x29_v91_ : Nat × List dec × fmap mlstring Unit),
                                                            lift_exp v163 v164 v165 v166 x41_v116_ =
                                                                (x30_v92_, x29_v91_) →
                                                              P0 v163 v164 v165 x29_v91_ x39_v114_) ∧
                                                      (x78_v119_ = some x37_v109_ →
                                                        ((¬v163 = KeepValue ∧ is_Fun (tree_exp x41_v116_)) ∧
                                                              maps_disjoint (tree_fvs x41_v116_) v164 →
                                                            P1 v163 v164 v165 v166 x41_v116_ ∧
                                                              ∀ (x34_v99_ : exp)
                                                                (x33_v98_ : Nat × List dec × fmap mlstring Unit),
                                                                lower_exp v163 v164 v165 v166 x41_v116_ =
                                                                    (x34_v99_, x33_v98_) →
                                                                  ∀ (x32_v96_ : mlstring)
                                                                    (x31_v95_ : Nat × List dec × fmap mlstring Unit),
                                                                    choose_name v164 x37_v109_ x33_v98_ =
                                                                        (x32_v96_, x31_v95_) →
                                                                      P0 v163 (fdomsub v164 x37_v109_)
                                                                        (FUPDATE v165 (x37_v109_, x32_v96_))
                                                                        (emit_dec (Dlet NoLocs (Pvar x32_v96_) x34_v99_)
                                                                          x31_v95_)
                                                                        x39_v114_) ∧
                                                          (¬((¬v163 = KeepValue ∧ is_Fun (tree_exp x41_v116_)) ∧
                                                                maps_disjoint (tree_fvs x41_v116_) v164) →
                                                            P0 v163 v164 v165 v166 x41_v116_ ∧
                                                              ∀ (x36_v105_ : exp)
                                                                (x35_v104_ : Nat × List dec × fmap mlstring Unit),
                                                                lift_exp v163 v164 v165 v166 x41_v116_ =
                                                                    (x36_v105_, x35_v104_) →
                                                                  P0 v163 (FUPDATE v164 (x37_v109_, PUnit.unit))
                                                                    (fdomsub v165 x37_v109_) x35_v104_ x39_v114_))) ∧
                                      (x99_v162_ = Letrec x75_v146_ x74_v145_ →
                                          ∀ (x69_v144_ : lift_tree) (x68_v143_ : List lift_tree),
                                            x96_v159_ = x69_v144_ :: x68_v143_ →
                                              (¬v163 = KeepValue ∧ maps_disjoint x98_v161_ v164 →
                                                  ∀ (x45_v127_ : List mlstring)
                                                    (x44_v126_ : Nat × List dec × fmap mlstring Unit),
                                                    choose_names v164 (MAP Prod.fst x75_v146_) v166 =
                                                        (x45_v127_, x44_v126_) →
                                                      P4
                                                          (bind_all (MAP Prod.fst x75_v146_)
                                                            (delete_all (MAP Prod.fst x75_v146_) v164))
                                                          (FUPDATE_LIST v165 (ZIP (MAP Prod.fst x75_v146_, x45_v127_)))
                                                          x44_v126_
                                                          (ZIP (x45_v127_, MAP (Prod.fst ∘ Prod.snd) x75_v146_))
                                                          x68_v143_ ∧
                                                        ∀ (x43_v122_ : List (mlstring × mlstring × exp))
                                                          (x42_v121_ : Nat × List dec × fmap mlstring Unit),
                                                          lift_funs
                                                                (bind_all (MAP Prod.fst x75_v146_)
                                                                  (delete_all (MAP Prod.fst x75_v146_) v164))
                                                                (FUPDATE_LIST v165
                                                                  (ZIP (MAP Prod.fst x75_v146_, x45_v127_)))
                                                                x44_v126_
                                                                (ZIP (x45_v127_, MAP (Prod.fst ∘ Prod.snd) x75_v146_))
                                                                x68_v143_ =
                                                              (x43_v122_, x42_v121_) →
                                                            P0 v163 (delete_all (MAP Prod.fst x75_v146_) v164)
                                                              (FUPDATE_LIST v165
                                                                (ZIP (MAP Prod.fst x75_v146_, x45_v127_)))
                                                              (emit_dec (Dletrec NoLocs x43_v122_) x42_v121_)
                                                              x69_v144_) ∧
                                                (¬(¬v163 = KeepValue ∧ maps_disjoint x98_v161_ v164) →
                                                  P4 (bind_all (MAP Prod.fst x75_v146_) v164)
                                                      (delete_all (MAP Prod.fst x75_v146_) v165) v166
                                                      (MAP
                                                        (fun x55_v139_ =>
                                                          match x55_v139_ with
                                                          | (x54_v138_, x53_v137_) =>
                                                            match x53_v137_ with
                                                            | (x52_v136_, _) => (x54_v138_, x52_v136_))
                                                        x75_v146_)
                                                      x68_v143_ ∧
                                                    ∀ (x67_v133_ : List (mlstring × mlstring × exp))
                                                      (x66_v132_ : Nat × List dec × fmap mlstring Unit),
                                                      lift_funs (bind_all (MAP Prod.fst x75_v146_) v164)
                                                            (delete_all (MAP Prod.fst x75_v146_) v165) v166
                                                            (MAP
                                                              (fun x65_v139_ =>
                                                                match x65_v139_ with
                                                                | (x64_v138_, x63_v137_) =>
                                                                  match x63_v137_ with
                                                                  | (x62_v136_, _) => (x64_v138_, x62_v136_))
                                                              x75_v146_)
                                                            x68_v143_ =
                                                          (x67_v133_, x66_v132_) →
                                                        P0 v163 (bind_all (MAP Prod.fst x75_v146_) v164)
                                                          (delete_all (MAP Prod.fst x75_v146_) v165) x66_v132_
                                                          x69_v144_)) ∧
                                        (x99_v162_ = Assert x73_v158_ x72_v157_ →
                                          ∀ (x71_v156_ : lift_tree) (x70_v155_ : List lift_tree),
                                            x96_v159_ = x71_v156_ :: x70_v155_ →
                                              x70_v155_ = [] → P0 v163 v164 v165 v166 x71_v156_)) →
              P1 v163 v164 v165 v166 v167) ∧
          (∀ (v13 : lift_mode) (v9 : fmap mlstring Unit) (v10 : fmap mlstring mlstring)
              (v11 : Nat × List dec × fmap mlstring Unit) (v12 : List lift_tree),
              (∀ (x4_v8_ : lift_tree) (x3_v7_ : List lift_tree),
                  v12 = x4_v8_ :: x3_v7_ →
                    P0 v13 v9 v10 v11 x4_v8_ ∧
                      ∀ (x2_v5_ : exp) (x1_v4_ : Nat × List dec × fmap mlstring Unit),
                        lift_exp v13 v9 v10 v11 x4_v8_ = (x2_v5_, x1_v4_) → P2 v13 v9 v10 x1_v4_ x3_v7_) →
                P2 v13 v9 v10 v11 v12) ∧
            (∀ (v12 : lift_mode) (v13 : fmap mlstring Unit) (v14 : fmap mlstring mlstring)
                (v15 : Nat × List dec × fmap mlstring Unit) (v16 : List pat) (v17 : List lift_tree),
                (∀ (x6_v11_ : pat) (x5_v10_ : List pat),
                    v16 = x6_v11_ :: x5_v10_ →
                      ∀ (x4_v9_ : lift_tree) (x3_v8_ : List lift_tree),
                        v17 = x4_v9_ :: x3_v8_ →
                          P0 v12 (bind_all (pat_bindings x6_v11_) v13) (delete_all (pat_bindings x6_v11_) v14) v15
                              x4_v9_ ∧
                            ∀ (x2_v5_ : exp) (x1_v4_ : Nat × List dec × fmap mlstring Unit),
                              lift_exp v12 (bind_all (pat_bindings x6_v11_) v13) (delete_all (pat_bindings x6_v11_) v14)
                                    v15 x4_v9_ =
                                  (x2_v5_, x1_v4_) →
                                P3 v12 v13 v14 x1_v4_ x5_v10_ x3_v8_) →
                  P3 v12 v13 v14 v15 v16 v17) ∧
              ∀ (v15 : fmap mlstring Unit) (v16 : fmap mlstring mlstring) (v17 : Nat × List dec × fmap mlstring Unit)
                (v18 : List (mlstring × mlstring)) (v19 : List lift_tree),
                (∀ (x8_v14_ : mlstring × mlstring) (x7_v13_ : List (mlstring × mlstring)),
                    v18 = x8_v14_ :: x7_v13_ →
                      ∀ (x6_v12_ : lift_tree) (x5_v11_ : List lift_tree),
                        v19 = x6_v12_ :: x5_v11_ →
                          ∀ (x4_v10_ x3_v9_ : mlstring),
                            x8_v14_ = (x4_v10_, x3_v9_) →
                              ((is_Fun (tree_exp x6_v12_) →
                                    P1 LiftValues (FUPDATE v15 (x3_v9_, PUnit.unit)) (fdomsub v16 x3_v9_) v17 x6_v12_) ∧
                                  (¬is_Fun (tree_exp x6_v12_) →
                                    P0 LiftValues (FUPDATE v15 (x3_v9_, PUnit.unit)) (fdomsub v16 x3_v9_) v17
                                      x6_v12_)) ∧
                                ∀ (x2_v5_ : exp) (x1_v4_ : Nat × List dec × fmap mlstring Unit),
                                  (if is_Fun (tree_exp x6_v12_) then
                                        lower_exp LiftValues (FUPDATE v15 (x3_v9_, PUnit.unit)) (fdomsub v16 x3_v9_) v17
                                          x6_v12_
                                      else
                                        lift_exp LiftValues (FUPDATE v15 (x3_v9_, PUnit.unit)) (fdomsub v16 x3_v9_) v17
                                          x6_v12_) =
                                      (x2_v5_, x1_v4_) →
                                    P4 v15 v16 x1_v4_ x7_v13_ x5_v11_) →
                  P4 v15 v16 v17 v18 v19) →
      (∀ (v11 : lift_mode) (v12 : fmap mlstring Unit) (v8 : fmap mlstring mlstring)
          (v9 : Nat × List dec × fmap mlstring Unit) (v10 : lift_tree), P0 v11 v12 v8 v9 v10) ∧
        (∀ (v163 : lift_mode) (v164 : fmap mlstring Unit) (v165 : fmap mlstring mlstring)
            (v166 : Nat × List dec × fmap mlstring Unit) (v167 : lift_tree), P1 v163 v164 v165 v166 v167) ∧
          (∀ (v13 : lift_mode) (v9 : fmap mlstring Unit) (v10 : fmap mlstring mlstring)
              (v11 : Nat × List dec × fmap mlstring Unit) (v12 : List lift_tree), P2 v13 v9 v10 v11 v12) ∧
            (∀ (v12 : lift_mode) (v13 : fmap mlstring Unit) (v14 : fmap mlstring mlstring)
                (v15 : Nat × List dec × fmap mlstring Unit) (v16 : List pat) (v17 : List lift_tree),
                P3 v12 v13 v14 v15 v16 v17) ∧
              ∀ (v15 : fmap mlstring Unit) (v16 : fmap mlstring mlstring) (v17 : Nat × List dec × fmap mlstring Unit)
                (v18 : List (mlstring × mlstring)) (v19 : List lift_tree), P4 v15 v16 v17 v18 v19

end from_cakeProg

namespace from_cakeProg
open HOL
open MapProg (FMAP_TYPE MAP_TYPE)
open ast (App Assert Con Dlet Dletrec Fun Handle Ident If Lannot Let Letrec Lit Log Mat NoLocs Open Pvar Raise Tannot ast_t dec exp locs lop op pat pat_bindings shape_assert)
open ml_translator (Arrow BOOL UNIT_TYPE)
open mlmap (map map_ok)
open mlstring (mlstring)
open semanticPrimitives (v)
open source_dce (Names insert_mod long_names lookup_mod union_longs union_names)
open source_lift_consts (KeepValue Lift LiftFunctions LiftValues allow_lift bind_all choose_name choose_names delete_all emit_dec emit_value is_Fun is_trivial lift_exp lift_exps lift_funs lift_mode lift_pes lift_tree lower_exp maps_disjoint rename_var tree_exp tree_fvs)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: x ∈ FDOM f ⇔ IS_SOME (FLOOKUP f x) -/
theorem IN_FDOM_FLOOKUP {β α : Type} (x : α) (f : fmap α β) : IN x (FDOM f) = IS_SOME (FLOOKUP f x) := by
  unfold IN FDOM FLOOKUP
  cases f.look x <;> simp [IS_SOME]

/- HOL4: source_dce_free_vars_ind -/
theorem source_dce_free_vars_ind_thm : source_dce_free_vars_ind := by
  rintro P0 P1 P2 P3 ⟨step0, step1, step2, step3⟩
  have bounded (n : Nat) :
      (∀ b s x, sizeOf x < n → P0 b s x) ∧
      (∀ b s l, sizeOf l < n → P1 b s l) ∧
      (∀ b s l, sizeOf l < n → P2 b s l) ∧
      (∀ b s l, sizeOf l < n → P3 b s l) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro b s x hsize
        apply step0
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1 | apply ih2 | apply ih3)
        all_goals subst_vars <;> simp at hsize <;> omega
      · intro b s l hsize
        apply step1
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1 | apply ih2 | apply ih3)
        all_goals subst_vars <;> simp at hsize <;> omega
      · intro b s l hsize
        apply step2
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1 | apply ih2 | apply ih3)
        all_goals subst_vars <;> simp at hsize <;> omega
      · intro b s l hsize
        apply step3
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1 | apply ih2 | apply ih3)
        all_goals subst_vars <;> simp at hsize <;> omega
  exact ⟨fun b s x => (bounded _).1 b s x (Nat.lt_succ_self _),
    fun b s l => (bounded _).2.1 b s l (Nat.lt_succ_self _),
    fun b s l => (bounded _).2.2.1 b s l (Nat.lt_succ_self _),
    fun b s l => (bounded _).2.2.2 b s l (Nat.lt_succ_self _)⟩

/- HOL4: union_names x y = (FST x ⊌ FST y,union_longs (SND x) (SND y)) ∧ union_longs (Names []) l = l ∧
  union_longs (Names ((mn,s)::xs)) l = union_longs (Names xs) (insert_mod l mn (union_names s (lookup_mod l mn))) -/
theorem union_names_eq (x : fmap mlstring Unit × long_names) (y : fmap mlstring Unit × long_names) (l : long_names) (mn : mlstring) (s : fmap mlstring Unit × long_names) (xs : List (mlstring × fmap mlstring Unit × long_names)) :
    union_names x y = (FUNION (Prod.fst x) (Prod.fst y), union_longs (Prod.snd x) (Prod.snd y)) ∧
      union_longs (Names []) l = l ∧
        union_longs (Names ((mn, s) :: xs)) l = union_longs (Names xs) (insert_mod l mn (union_names s (lookup_mod l mn))) := by
  obtain ⟨_, _⟩ := x
  obtain ⟨_, _⟩ := y
  exact ⟨by rw [union_names], by rw [union_longs], by rw [union_longs]⟩

/- HOL4: source_dce_union_names_ind -/
theorem source_dce_union_names_ind_thm : source_dce_union_names_ind := by
  rintro P Q ⟨hp, hq⟩
  have aux (x y : long_names) : Q x y := by
    induction x using (_root_.measure (sizeOf : long_names → Nat)).wf.induction generalizing y with
    | h x ih =>
      apply hq
      intro l hl a tail ht name s hs
      subst_vars
      cases s
      refine ⟨hp _ _ (ih _ ?_ _), ih _ ?_ _⟩ <;> simp_wf <;> omega
  exact ⟨fun x y => hp _ _ (aux _ _), aux⟩

/- HOL4: source_dce_prune_pat_ind -/
theorem source_dce_prune_pat_ind_thm : source_dce_prune_pat_ind := by
  rintro P0 P1 ⟨step0, step1⟩
  have bounded (n : Nat) :
      (∀ s x, sizeOf x < n → P0 s x) ∧
      (∀ s l, sizeOf l < n → P1 s l) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨?_, ?_⟩
      · intro s x hsize
        apply step0
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1)
        all_goals subst_vars <;> simp at hsize <;> omega
      · intro s l hsize
        apply step1
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1)
        all_goals subst_vars <;> simp at hsize <;> omega
  exact ⟨fun s x => (bounded _).1 s x (Nat.lt_succ_self _),
    fun s l => (bounded _).2 s l (Nat.lt_succ_self _)⟩

/- HOL4: source_dce_dce_decs_ind -/
theorem source_dce_dce_decs_ind_thm : source_dce_dce_decs_ind := by
  rintro P0 P1 ⟨step0, step1⟩
  have bounded (n : Nat) :
      (∀ s l, sizeOf l < n → P0 s l) ∧
      (∀ s x, sizeOf x < n → P1 s x) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨?_, ?_⟩
      · intro s l hsize
        apply step0
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1)
        all_goals subst_vars <;> simp at hsize <;> omega
      · intro s x hsize
        apply step1
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1)
        all_goals subst_vars <;> simp at hsize <;> omega
  exact ⟨fun s l => (bounded _).1 s l (Nat.lt_succ_self _),
    fun s x => (bounded _).2 s x (Nat.lt_succ_self _)⟩

/- HOL4: mlmap$map_ok m1 ∧ mlmap$map_ok m2 ⇒ (mlmap_disjoint m1 m2 ⇔ maps_disjoint (mlmap$to_fmap m1) (mlmap$to_fmap m2)) -/
theorem mlmap_disjoint_thm {α : Type} (m1 : map mlstring Unit) (m2 : map mlstring α) :
    map_ok m1 ∧ map_ok m2 → mlmap_disjoint m1 m2 = maps_disjoint (mlmap.to_fmap m1) (mlmap.to_fmap m2) := by
  rintro ⟨h₁, h₂⟩
  unfold mlmap_disjoint maps_disjoint
  rw [mlmap.all_thm _ _ h₁, mlmap.fmap_FLOOKUP_EQ]
  apply propext
  constructor
  · intro h
    funext k
    have hk := h k ()
    rw [mlmap.lookup_thm _ _ h₁, mlmap.lookup_thm _ _ h₂] at hk
    unfold FLOOKUP at hk
    simp only [source_lift_consts.str_empty, FLOOKUP, FEMPTY, DRESTRICT, FDOM]
    split
    · next hsome =>
        cases e₁ : (mlmap.to_fmap m1).look k with
        | none => rfl
        | some u =>
          have hn := hk e₁
          cases e₂ : (mlmap.to_fmap m2).look k <;> simp [e₂, IS_NONE] at hn hsome
    · rfl
  · intro h k u hk
    rw [mlmap.lookup_thm _ _ h₁] at hk
    rw [mlmap.lookup_thm _ _ h₂]
    have eq := congrFun h k
    unfold FLOOKUP at hk ⊢
    simp only [source_lift_consts.str_empty, FLOOKUP, FEMPTY, DRESTRICT, FDOM, hk] at eq
    cases e : (mlmap.to_fmap m2).look k <;> simp_all [IS_NONE]

/- HOL4: (MAP_TYPE a UNIT_TYPE --> MAP_TYPE a b --> BOOL) mlmap_disjoint v ⇒ (FMAP_TYPE cmp a UNIT_TYPE --> FMAP_TYPE cmp a b --> BOOL) maps_disjoint v -/
theorem IMP_maps_disjoint_v {α : Type} (a : mlstring → v → Prop) (b : α → v → Prop) (v : semanticPrimitives.v) (cmp : mlstring → mlstring → ordering) :
    Arrow (MAP_TYPE a UNIT_TYPE) (Arrow (MAP_TYPE a b) BOOL) mlmap_disjoint v →
      Arrow (FMAP_TYPE cmp a UNIT_TYPE) (Arrow (FMAP_TYPE cmp a b) BOOL) maps_disjoint v := by
  rintro h f x ⟨m, hm, rfl, hx, _⟩ rs po
  obtain ⟨e, a', more, po', u, app, ev, hu⟩ := h m x hx rs po
  refine ⟨e, a', more, po', u, app, ev, ?_⟩
  rintro g y ⟨n, hn, rfl, hy, _⟩ rs' po''
  rw [← mlmap_disjoint_thm m n ⟨hm, hn⟩]
  exact hu n y hy rs' po''

/- HOL4: lift_exp mode bound ren st v =
  (case v of
     Lift e fvs value children =>
       if value ∧ (mode = LiftValues ∨ mode = LiftFunctions ∧ is_Fun e) ∧ maps_disjoint fvs bound ∧ ¬is_trivial e then
         (let (e',st') = lower_exp LiftFunctions bound ren st (Lift e fvs value children) in emit_value e' st')
       else lower_exp mode bound ren st (Lift e fvs value children)) ∧
  (∀value st ren mode fvs es cn children bound.
     lower_exp mode bound ren st (Lift (Con cn es) fvs value children) = (let (es,st') = lift_exps mode bound ren st children in (Con cn es,st'))) ∧
  (∀x value st ren mode fvs e bound body.
     lower_exp mode bound ren st (Lift (Fun x e) fvs value [body]) =
     (let
        bound' = bound⟨x ↦ ()⟩;
        ren' = ren \\ x;
        (e,st') = if is_Fun (tree_exp body) then lower_exp LiftValues bound' ren' st body else lift_exp LiftValues bound' ren' st body
      in
        (Fun x e,st'))) ∧
  (∀value st ren mode fvs funs e children bound body.
     lower_exp mode bound ren st (Lift (Letrec funs e) fvs value (body::children)) =
     (let
        names = MAP FST funs
      in
        if mode ≠ KeepValue ∧ maps_disjoint fvs bound then
          (let
             (names1,st') = choose_names bound names st;
             ren' = ren |++ ZIP (names,names1);
             bound' = delete_all names bound;
             (funs1,st'') = lift_funs (bind_all names bound') ren' st' (ZIP (names1,MAP (FST ∘ SND) funs)) children;
             st'³' = emit_dec (Dletrec NoLocs funs1) st''
           in
             lift_exp mode bound' ren' st'³' body)
        else
          (let
             bound' = bind_all names bound;
             ren' = delete_all names ren;
             (funs1,st') = lift_funs bound' ren' st (MAP (λ(f,x,e). (f,x)) funs) children;
             (e,st'') = lift_exp mode bound' ren' st' body
           in
             (Letrec funs1 e,st'')))) ∧
  (∀value v st ren mode fvs children bound. lower_exp mode bound ren st (Lift (Var v) fvs value children) = (Var (rename_var ren v),st)) ∧
  (∀value st ren op mode fvs es children bound.
     lower_exp mode bound ren st (Lift (App op es) fvs value children) =
     (let mode' = if allow_lift op es then mode else KeepValue; (es',st') = lift_exps mode' bound ren st children in (App op es',st'))) ∧
  (∀value st ren mode lop fvs e2 e1 bound b a.
     lower_exp mode bound ren st (Lift (Log lop e1 e2) fvs value [a; b]) =
     (let (e1',st') = lift_exp mode bound ren st a; (e2,st'') = lift_exp mode bound ren st' b in (Log lop e1' e2,st''))) ∧
  (∀value st ren mode fvs e3 e2 e1 c bound b a.
     lower_exp mode bound ren st (Lift (If e1 e2 e3) fvs value [a; b; c]) =
     (let
        (e1',st') = lift_exp mode bound ren st a;
        (e2',st'') = lift_exp mode bound ren st' b;
        (e3,st'³') = lift_exp mode bound ren st'' c
      in
        (If e1' e2' e3,st'³'))) ∧
  (∀x value st ren mode fvs e2 e1 bound b a.
     lower_exp mode bound ren st (Lift (Let (SOME x) e1 e2) fvs value [a; b]) =
     (let
        rhs = tree_exp a;
        rhs_fvs = tree_fvs a
      in
        if mode ≠ KeepValue ∧ is_Fun rhs ∧ maps_disjoint rhs_fvs bound then
          (let
             (e1',st') = lower_exp mode bound ren st a;
             (y,st'') = choose_name bound x st';
             st'³' = emit_dec (Dlet NoLocs (Pvar y) e1') st''
           in
             lift_exp mode (bound \\ x) ren⟨x ↦ y⟩ st'³' b)
        else (let (e1',st') = lift_exp mode bound ren st a; (e2,st'') = lift_exp mode bound⟨x ↦ ()⟩ (ren \\ x) st' b in (Let (SOME x) e1' e2,st'')))) ∧
  (∀value st ren mode fvs e2 e1 bound b a.
     lower_exp mode bound ren st (Lift (Let NONE e1 e2) fvs value [a; b]) =
     (let (e1',st') = lift_exp mode bound ren st a; (e2,st'') = lift_exp mode bound ren st' b in (Let NONE e1' e2,st''))) ∧
  (∀value st ren mode fvs e bound a. lower_exp mode bound ren st (Lift (Raise e) fvs value [a]) = (let (e,st') = lift_exp mode bound ren st a in (Raise e,st'))) ∧
  (∀value st sa ren mode fvs e bound a. lower_exp mode bound ren st (Lift (Assert e sa) fvs value [a]) = lift_exp mode bound ren st a) ∧
  (∀value st ren pes mode fvs e bs bound a.
     lower_exp mode bound ren st (Lift (Mat e pes) fvs value (a::bs)) =
     (let (e',st') = lift_exp mode bound ren st a; (pes',st'') = lift_pes mode bound ren st' (MAP FST pes) bs in (Mat e' pes',st''))) ∧
  (∀value st ren pes mode fvs e bs bound a.
     lower_exp mode bound ren st (Lift (Handle e pes) fvs value (a::bs)) =
     (let (e',st') = lift_exp mode bound ren st a; (pes',st'') = lift_pes mode bound ren st' (MAP FST pes) bs in (Handle e' pes',st''))) ∧
  (∀value v29 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Raise v29) fvs value []) = (Raise v29,st)) ∧
  (∀value v98 v97 v93 v29 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Raise v29) fvs value (v93::v97::v98)) = (Raise v29,st)) ∧
  (∀value v31 v30 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Handle v30 v31) fvs value []) = (Handle v30 v31,st)) ∧
  (∀value v32 st ren mode fvs children bound. lower_exp mode bound ren st (Lift (Lit v32) fvs value children) = (Lit v32,st)) ∧
  (∀value v37 v36 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Fun v36 v37) fvs value []) = (Fun v36 v37,st)) ∧
  (∀value v37 v36 v110 v109 v105 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Fun v36 v37) fvs value (v105::v109::v110)) = (Fun v36 v37,st)) ∧
  (∀value v42 v41 v40 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Log v40 v41 v42) fvs value []) = (Log v40 v41 v42,st)) ∧
  (∀value v42 v41 v40 v113 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Log v40 v41 v42) fvs value [v113]) = (Log v40 v41 v42,st)) ∧
  (∀value v42 v41 v40 v122 v121 v117 v113 st ren mode fvs bound.
     lower_exp mode bound ren st (Lift (Log v40 v41 v42) fvs value (v113::v117::v121::v122)) = (Log v40 v41 v42,st)) ∧
  (∀value v45 v44 v43 st ren mode fvs bound. lower_exp mode bound ren st (Lift (If v43 v44 v45) fvs value []) = (If v43 v44 v45,st)) ∧
  (∀value v45 v44 v43 v125 st ren mode fvs bound. lower_exp mode bound ren st (Lift (If v43 v44 v45) fvs value [v125]) = (If v43 v44 v45,st)) ∧
  (∀value v45 v44 v43 v129 v125 st ren mode fvs bound. lower_exp mode bound ren st (Lift (If v43 v44 v45) fvs value [v125; v129]) = (If v43 v44 v45,st)) ∧
  (∀value v45 v44 v43 v138 v137 v133 v129 v125 st ren mode fvs bound.
     lower_exp mode bound ren st (Lift (If v43 v44 v45) fvs value (v125::v129::v133::v137::v138)) = (If v43 v44 v45,st)) ∧
  (∀value v47 v46 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Mat v46 v47) fvs value []) = (Mat v46 v47,st)) ∧
  (∀value v50 v49 v48 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Let v48 v49 v50) fvs value []) = (Let v48 v49 v50,st)) ∧
  (∀value v50 v49 v48 v145 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Let v48 v49 v50) fvs value [v145]) = (Let v48 v49 v50,st)) ∧
  (∀value v50 v49 v156 v155 v149 v145 st ren mode fvs bound.
     lower_exp mode bound ren st (Lift (Let NONE v49 v50) fvs value (v145::v149::v155::v156)) = (Let NONE v49 v50,st)) ∧
  (∀value v50 v49 v160 v159 v153 v149 v145 st ren mode fvs bound.
     lower_exp mode bound ren st (Lift (Let (SOME v153) v49 v50) fvs value (v145::v149::v159::v160)) = (Let (SOME v153) v49 v50,st)) ∧
  (∀value v52 v51 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Letrec v51 v52) fvs value []) = (Letrec v51 v52,st)) ∧
  (∀value v54 v53 st ren mode fvs children bound. lower_exp mode bound ren st (Lift (Tannot v53 v54) fvs value children) = (Tannot v53 v54,st)) ∧
  (∀value v56 v55 st ren mode fvs children bound. lower_exp mode bound ren st (Lift (Lannot v55 v56) fvs value children) = (Lannot v55 v56,st)) ∧
  (∀value v58 v57 st ren mode fvs children bound. lower_exp mode bound ren st (Lift (Open v57 v58) fvs value children) = (Open v57 v58,st)) ∧
  (∀value v60 v59 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Assert v59 v60) fvs value []) = (Assert v59 v60,st)) ∧
  (∀value v60 v59 v172 v171 v167 st ren mode fvs bound. lower_exp mode bound ren st (Lift (Assert v59 v60) fvs value (v167::v171::v172)) = (Assert v59 v60,st)) ∧
  (∀st ren mode bound. lift_exps mode bound ren st [] = ([],st)) ∧
  (∀st ren mode bs bound a.
     lift_exps mode bound ren st (a::bs) = (let (e,st') = lift_exp mode bound ren st a; (es,st'') = lift_exps mode bound ren st' bs in (e::es,st''))) ∧
  (∀st ren mode children bound. lift_pes mode bound ren st [] children = ([],st)) ∧ (∀st ren ps p mode bound. lift_pes mode bound ren st (p::ps) [] = ([],st)) ∧
  (∀st ren ps p mode bs bound a.
     lift_pes mode bound ren st (p::ps) (a::bs) =
     (let
        names = pat_bindings p;
        (e,st') = lift_exp mode (bind_all names bound) (delete_all names ren) st a;
        (pes,st'') = lift_pes mode bound ren st' ps bs
      in
        ((p,e)::pes,st''))) ∧ (∀st ren children bound. lift_funs bound ren st [] children = ([],st)) ∧
  (∀st ren fs f bound. lift_funs bound ren st (f::fs) [] = ([],st)) ∧
  ∀x st ren fs f bs bound a.
    lift_funs bound ren st ((f,x)::fs) (a::bs) =
    (let
       bound1 = bound⟨x ↦ ()⟩;
       ren1 = ren \\ x;
       (e,st') = if is_Fun (tree_exp a) then lower_exp LiftValues bound1 ren1 st a else lift_exp LiftValues bound1 ren1 st a;
       (funs,st'') = lift_funs bound ren st' fs bs
     in
       ((f,x,e)::funs,st'')) -/
theorem lift_exp_eq (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring) (st : Nat × List dec × fmap mlstring Unit) (v : lift_tree) :
    (lift_exp mode bound ren st v =
        match v with
        | .Lift e fvs value children =>
          if value ∧ (mode = LiftValues ∨ mode = LiftFunctions ∧ is_Fun e) ∧ maps_disjoint fvs bound ∧ ¬is_trivial e then
            let (e', st') := lower_exp LiftFunctions bound ren st (Lift e fvs value children);
            emit_value e' st'
          else lower_exp mode bound ren st (Lift e fvs value children)) ∧
      (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring) (mode : lift_mode)
          (fvs : fmap mlstring Unit) (es : List exp) (cn : Option («namespace».id mlstring mlstring))
          (children : List lift_tree) (bound : fmap mlstring Unit),
          lower_exp mode bound ren st (Lift (Con cn es) fvs value children) =
            let (es, st') := lift_exps mode bound ren st children;
            (Con cn es, st')) ∧
        (∀ (x : mlstring) (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
            (mode : lift_mode) (fvs : fmap mlstring Unit) (e : exp) (bound : fmap mlstring Unit) (body : lift_tree),
            lower_exp mode bound ren st (Lift (Fun x e) fvs value [body]) =
              let bound' := FUPDATE bound (x, ());
              let ren' := fdomsub ren x;
              let (e, st') :=
                if is_Fun (tree_exp body) then lower_exp LiftValues bound' ren' st body
                else lift_exp LiftValues bound' ren' st body;
              (Fun x e, st')) ∧
          (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring) (mode : lift_mode)
              (fvs : fmap mlstring Unit) (funs : List (mlstring × mlstring × exp)) (e : exp) (children : List lift_tree)
              (bound : fmap mlstring Unit) (body : lift_tree),
              lower_exp mode bound ren st (Lift (Letrec funs e) fvs value (body :: children)) =
                let names := MAP Prod.fst funs;
                if ¬mode = KeepValue ∧ maps_disjoint fvs bound then
                  let (names1, st') := choose_names bound names st;
                  let ren' := FUPDATE_LIST ren (ZIP (names, names1));
                  let bound' := delete_all names bound;
                  let (funs1, st'') :=
                    lift_funs (bind_all names bound') ren' st' (ZIP (names1, MAP (Prod.fst ∘ Prod.snd) funs)) children;
                  let st''' := emit_dec (Dletrec NoLocs funs1) st'';
                  lift_exp mode bound' ren' st''' body
                else
                  let bound' := bind_all names bound;
                  let ren' := delete_all names ren;
                  let (funs1, st') := lift_funs bound' ren' st (MAP (fun (f, (x, _)) => (f, x)) funs) children;
                  let (e, st'') := lift_exp mode bound' ren' st' body;
                  (Letrec funs1 e, st'')) ∧
            (∀ (value : Prop) (v : «namespace».id mlstring mlstring) (st : Nat × List dec × fmap mlstring Unit)
                (ren : fmap mlstring mlstring) (mode : lift_mode) (fvs : fmap mlstring Unit) (children : List lift_tree)
                (bound : fmap mlstring Unit),
                lower_exp mode bound ren st (Lift (Ident v) fvs value children) = (Ident (rename_var ren v), st)) ∧
              (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring) (op : op)
                  (mode : lift_mode) (fvs : fmap mlstring Unit) (es : List exp) (children : List lift_tree)
                  (bound : fmap mlstring Unit),
                  lower_exp mode bound ren st (Lift (App op es) fvs value children) =
                    let mode' := if allow_lift op es then mode else KeepValue;
                    let (es', st') := lift_exps mode' bound ren st children;
                    (App op es', st')) ∧
                (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                    (mode : lift_mode) (lop : lop) (fvs : fmap mlstring Unit) (e2 e1 : exp) (bound : fmap mlstring Unit)
                    (b a : lift_tree),
                    lower_exp mode bound ren st (Lift (Log lop e1 e2) fvs value [a, b]) =
                      let (e1', st') := lift_exp mode bound ren st a;
                      let (e2, st'') := lift_exp mode bound ren st' b;
                      (Log lop e1' e2, st'')) ∧
                  (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                      (mode : lift_mode) (fvs : fmap mlstring Unit) (e3 e2 e1 : exp) (c : lift_tree)
                      (bound : fmap mlstring Unit) (b a : lift_tree),
                      lower_exp mode bound ren st (Lift (If e1 e2 e3) fvs value [a, b, c]) =
                        let (e1', st') := lift_exp mode bound ren st a;
                        let (e2', st'') := lift_exp mode bound ren st' b;
                        let (e3, st''') := lift_exp mode bound ren st'' c;
                        (If e1' e2' e3, st''')) ∧
                    (∀ (x : mlstring) (value : Prop) (st : Nat × List dec × fmap mlstring Unit)
                        (ren : fmap mlstring mlstring) (mode : lift_mode) (fvs : fmap mlstring Unit) (e2 e1 : exp)
                        (bound : fmap mlstring Unit) (b a : lift_tree),
                        lower_exp mode bound ren st (Lift (Let (some x) e1 e2) fvs value [a, b]) =
                          let rhs := tree_exp a;
                          let rhs_fvs := tree_fvs a;
                          if ¬mode = KeepValue ∧ is_Fun rhs ∧ maps_disjoint rhs_fvs bound then
                            let (e1', st') := lower_exp mode bound ren st a;
                            let (y, st'') := choose_name bound x st';
                            let st''' := emit_dec (Dlet NoLocs (Pvar y) e1') st'';
                            lift_exp mode (fdomsub bound x) (FUPDATE ren (x, y)) st''' b
                          else
                            let (e1', st') := lift_exp mode bound ren st a;
                            let (e2, st'') := lift_exp mode (FUPDATE bound (x, ())) (fdomsub ren x) st' b;
                            (Let (some x) e1' e2, st'')) ∧
                      (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                          (mode : lift_mode) (fvs : fmap mlstring Unit) (e2 e1 : exp) (bound : fmap mlstring Unit)
                          (b a : lift_tree),
                          lower_exp mode bound ren st (Lift (Let none e1 e2) fvs value [a, b]) =
                            let (e1', st') := lift_exp mode bound ren st a;
                            let (e2, st'') := lift_exp mode bound ren st' b;
                            (Let none e1' e2, st'')) ∧
                        (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                            (mode : lift_mode) (fvs : fmap mlstring Unit) (e : exp) (bound : fmap mlstring Unit)
                            (a : lift_tree),
                            lower_exp mode bound ren st (Lift (Raise e) fvs value [a]) =
                              let (e, st') := lift_exp mode bound ren st a;
                              (Raise e, st')) ∧
                          (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (sa : shape_assert)
                              (ren : fmap mlstring mlstring) (mode : lift_mode) (fvs : fmap mlstring Unit) (e : exp)
                              (bound : fmap mlstring Unit) (a : lift_tree),
                              lower_exp mode bound ren st (Lift (Assert e sa) fvs value [a]) =
                                lift_exp mode bound ren st a) ∧
                            (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                                (pes : List (pat × exp)) (mode : lift_mode) (fvs : fmap mlstring Unit) (e : exp)
                                (bs : List lift_tree) (bound : fmap mlstring Unit) (a : lift_tree),
                                lower_exp mode bound ren st (Lift (Mat e pes) fvs value (a :: bs)) =
                                  let (e', st') := lift_exp mode bound ren st a;
                                  let (pes', st'') := lift_pes mode bound ren st' (MAP Prod.fst pes) bs;
                                  (Mat e' pes', st'')) ∧
                              (∀ (value : Prop) (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                                  (pes : List (pat × exp)) (mode : lift_mode) (fvs : fmap mlstring Unit) (e : exp)
                                  (bs : List lift_tree) (bound : fmap mlstring Unit) (a : lift_tree),
                                  lower_exp mode bound ren st (Lift (Handle e pes) fvs value (a :: bs)) =
                                    let (e', st') := lift_exp mode bound ren st a;
                                    let (pes', st'') := lift_pes mode bound ren st' (MAP Prod.fst pes) bs;
                                    (Handle e' pes', st'')) ∧
                                (∀ (value : Prop) (v29 : exp) (st : Nat × List dec × fmap mlstring Unit)
                                    (ren : fmap mlstring mlstring) (mode : lift_mode) (fvs bound : fmap mlstring Unit),
                                    lower_exp mode bound ren st (Lift (Raise v29) fvs value []) = (Raise v29, st)) ∧
                                  (∀ (value : Prop) (v98 : List lift_tree) (v97 v93 : lift_tree) (v29 : exp)
                                      (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                                      (mode : lift_mode) (fvs bound : fmap mlstring Unit),
                                      lower_exp mode bound ren st (Lift (Raise v29) fvs value (v93 :: v97 :: v98)) =
                                        (Raise v29, st)) ∧
                                    (∀ (value : Prop) (v31 : List (pat × exp)) (v30 : exp)
                                        (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                                        (mode : lift_mode) (fvs bound : fmap mlstring Unit),
                                        lower_exp mode bound ren st (Lift (Handle v30 v31) fvs value []) =
                                          (Handle v30 v31, st)) ∧
                                      (∀ (value : Prop) (v32 : ast.lit) (st : Nat × List dec × fmap mlstring Unit)
                                          (ren : fmap mlstring mlstring) (mode : lift_mode) (fvs : fmap mlstring Unit)
                                          (children : List lift_tree) (bound : fmap mlstring Unit),
                                          lower_exp mode bound ren st (Lift (Lit v32) fvs value children) =
                                            (Lit v32, st)) ∧
                                        (∀ (value : Prop) (v37 : exp) (v36 : mlstring)
                                            (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                                            (mode : lift_mode) (fvs bound : fmap mlstring Unit),
                                            lower_exp mode bound ren st (Lift (Fun v36 v37) fvs value []) =
                                              (Fun v36 v37, st)) ∧
                                          (∀ (value : Prop) (v37 : exp) (v36 : mlstring) (v110 : List lift_tree)
                                              (v109 v105 : lift_tree) (st : Nat × List dec × fmap mlstring Unit)
                                              (ren : fmap mlstring mlstring) (mode : lift_mode)
                                              (fvs bound : fmap mlstring Unit),
                                              lower_exp mode bound ren st
                                                  (Lift (Fun v36 v37) fvs value (v105 :: v109 :: v110)) =
                                                (Fun v36 v37, st)) ∧
                                            (∀ (value : Prop) (v42 v41 : exp) (v40 : lop)
                                                (st : Nat × List dec × fmap mlstring Unit) (ren : fmap mlstring mlstring)
                                                (mode : lift_mode) (fvs bound : fmap mlstring Unit),
                                                lower_exp mode bound ren st (Lift (Log v40 v41 v42) fvs value []) =
                                                  (Log v40 v41 v42, st)) ∧
                                              (∀ (value : Prop) (v42 v41 : exp) (v40 : lop) (v113 : lift_tree)
                                                  (st : Nat × List dec × fmap mlstring Unit)
                                                  (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                  (fvs bound : fmap mlstring Unit),
                                                  lower_exp mode bound ren st (Lift (Log v40 v41 v42) fvs value [v113]) =
                                                    (Log v40 v41 v42, st)) ∧
                                                (∀ (value : Prop) (v42 v41 : exp) (v40 : lop) (v122 : List lift_tree)
                                                    (v121 v117 v113 : lift_tree)
                                                    (st : Nat × List dec × fmap mlstring Unit)
                                                    (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                    (fvs bound : fmap mlstring Unit),
                                                    lower_exp mode bound ren st
                                                        (Lift (Log v40 v41 v42) fvs value
                                                          (v113 :: v117 :: v121 :: v122)) =
                                                      (Log v40 v41 v42, st)) ∧
                                                  (∀ (value : Prop) (v45 v44 v43 : exp)
                                                      (st : Nat × List dec × fmap mlstring Unit)
                                                      (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                      (fvs bound : fmap mlstring Unit),
                                                      lower_exp mode bound ren st (Lift (If v43 v44 v45) fvs value []) =
                                                        (If v43 v44 v45, st)) ∧
                                                    (∀ (value : Prop) (v45 v44 v43 : exp) (v125 : lift_tree)
                                                        (st : Nat × List dec × fmap mlstring Unit)
                                                        (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                        (fvs bound : fmap mlstring Unit),
                                                        lower_exp mode bound ren st
                                                            (Lift (If v43 v44 v45) fvs value [v125]) =
                                                          (If v43 v44 v45, st)) ∧
                                                      (∀ (value : Prop) (v45 v44 v43 : exp) (v129 v125 : lift_tree)
                                                          (st : Nat × List dec × fmap mlstring Unit)
                                                          (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                          (fvs bound : fmap mlstring Unit),
                                                          lower_exp mode bound ren st
                                                              (Lift (If v43 v44 v45) fvs value [v125, v129]) =
                                                            (If v43 v44 v45, st)) ∧
                                                        (∀ (value : Prop) (v45 v44 v43 : exp) (v138 : List lift_tree)
                                                            (v137 v133 v129 v125 : lift_tree)
                                                            (st : Nat × List dec × fmap mlstring Unit)
                                                            (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                            (fvs bound : fmap mlstring Unit),
                                                            lower_exp mode bound ren st
                                                                (Lift (If v43 v44 v45) fvs value
                                                                  (v125 :: v129 :: v133 :: v137 :: v138)) =
                                                              (If v43 v44 v45, st)) ∧
                                                          (∀ (value : Prop) (v47 : List (pat × exp)) (v46 : exp)
                                                              (st : Nat × List dec × fmap mlstring Unit)
                                                              (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                              (fvs bound : fmap mlstring Unit),
                                                              lower_exp mode bound ren st
                                                                  (Lift (Mat v46 v47) fvs value []) =
                                                                (Mat v46 v47, st)) ∧
                                                            (∀ (value : Prop) (v50 v49 : exp) (v48 : Option mlstring)
                                                                (st : Nat × List dec × fmap mlstring Unit)
                                                                (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                                (fvs bound : fmap mlstring Unit),
                                                                lower_exp mode bound ren st
                                                                    (Lift (Let v48 v49 v50) fvs value []) =
                                                                  (Let v48 v49 v50, st)) ∧
                                                              (∀ (value : Prop) (v50 v49 : exp) (v48 : Option mlstring)
                                                                  (v145 : lift_tree)
                                                                  (st : Nat × List dec × fmap mlstring Unit)
                                                                  (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                                  (fvs bound : fmap mlstring Unit),
                                                                  lower_exp mode bound ren st
                                                                      (Lift (Let v48 v49 v50) fvs value [v145]) =
                                                                    (Let v48 v49 v50, st)) ∧
                                                                (∀ (value : Prop) (v50 v49 : exp) (v156 : List lift_tree)
                                                                    (v155 v149 v145 : lift_tree)
                                                                    (st : Nat × List dec × fmap mlstring Unit)
                                                                    (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                                    (fvs bound : fmap mlstring Unit),
                                                                    lower_exp mode bound ren st
                                                                        (Lift (Let none v49 v50) fvs value
                                                                          (v145 :: v149 :: v155 :: v156)) =
                                                                      (Let none v49 v50, st)) ∧
                                                                  (∀ (value : Prop) (v50 v49 : exp)
                                                                      (v160 : List lift_tree) (v159 : lift_tree)
                                                                      (v153 : mlstring) (v149 v145 : lift_tree)
                                                                      (st : Nat × List dec × fmap mlstring Unit)
                                                                      (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                                      (fvs bound : fmap mlstring Unit),
                                                                      lower_exp mode bound ren st
                                                                          (Lift (Let (some v153) v49 v50) fvs value
                                                                            (v145 :: v149 :: v159 :: v160)) =
                                                                        (Let (some v153) v49 v50, st)) ∧
                                                                    (∀ (value : Prop) (v52 : exp)
                                                                        (v51 : List (mlstring × mlstring × exp))
                                                                        (st : Nat × List dec × fmap mlstring Unit)
                                                                        (ren : fmap mlstring mlstring) (mode : lift_mode)
                                                                        (fvs bound : fmap mlstring Unit),
                                                                        lower_exp mode bound ren st
                                                                            (Lift (Letrec v51 v52) fvs value []) =
                                                                          (Letrec v51 v52, st)) ∧
                                                                      (∀ (value : Prop) (v54 : ast_t) (v53 : exp)
                                                                          (st : Nat × List dec × fmap mlstring Unit)
                                                                          (ren : fmap mlstring mlstring)
                                                                          (mode : lift_mode) (fvs : fmap mlstring Unit)
                                                                          (children : List lift_tree)
                                                                          (bound : fmap mlstring Unit),
                                                                          lower_exp mode bound ren st
                                                                              (Lift (Tannot v53 v54) fvs value children) =
                                                                            (Tannot v53 v54, st)) ∧
                                                                        (∀ (value : Prop) (v56 : locs) (v55 : exp)
                                                                            (st : Nat × List dec × fmap mlstring Unit)
                                                                            (ren : fmap mlstring mlstring)
                                                                            (mode : lift_mode) (fvs : fmap mlstring Unit)
                                                                            (children : List lift_tree)
                                                                            (bound : fmap mlstring Unit),
                                                                            lower_exp mode bound ren st
                                                                                (Lift (Lannot v55 v56) fvs value
                                                                                  children) =
                                                                              (Lannot v55 v56, st)) ∧
                                                                          (∀ (value : Prop) (v58 : exp)
                                                                              (v57 : List mlstring)
                                                                              (st : Nat × List dec × fmap mlstring Unit)
                                                                              (ren : fmap mlstring mlstring)
                                                                              (mode : lift_mode)
                                                                              (fvs : fmap mlstring Unit)
                                                                              (children : List lift_tree)
                                                                              (bound : fmap mlstring Unit),
                                                                              lower_exp mode bound ren st
                                                                                  (Lift (Open v57 v58) fvs value
                                                                                    children) =
                                                                                (Open v57 v58, st)) ∧
                                                                            (∀ (value : Prop) (v60 : shape_assert)
                                                                                (v59 : exp)
                                                                                (st : Nat × List dec × fmap mlstring Unit)
                                                                                (ren : fmap mlstring mlstring)
                                                                                (mode : lift_mode)
                                                                                (fvs bound : fmap mlstring Unit),
                                                                                lower_exp mode bound ren st
                                                                                    (Lift (Assert v59 v60) fvs value []) =
                                                                                  (Assert v59 v60, st)) ∧
                                                                              (∀ (value : Prop) (v60 : shape_assert)
                                                                                  (v59 : exp) (v172 : List lift_tree)
                                                                                  (v171 v167 : lift_tree)
                                                                                  (st :
                                                                                    Nat × List dec × fmap mlstring Unit)
                                                                                  (ren : fmap mlstring mlstring)
                                                                                  (mode : lift_mode)
                                                                                  (fvs bound : fmap mlstring Unit),
                                                                                  lower_exp mode bound ren st
                                                                                      (Lift (Assert v59 v60) fvs value
                                                                                        (v167 :: v171 :: v172)) =
                                                                                    (Assert v59 v60, st)) ∧
                                                                                (∀
                                                                                    (st :
                                                                                      Nat × List dec × fmap mlstring Unit)
                                                                                    (ren : fmap mlstring mlstring)
                                                                                    (mode : lift_mode)
                                                                                    (bound : fmap mlstring Unit),
                                                                                    lift_exps mode bound ren st [] =
                                                                                      ([], st)) ∧
                                                                                  (∀
                                                                                      (st :
                                                                                        Nat ×
                                                                                          List dec × fmap mlstring Unit)
                                                                                      (ren : fmap mlstring mlstring)
                                                                                      (mode : lift_mode)
                                                                                      (bs : List lift_tree)
                                                                                      (bound : fmap mlstring Unit)
                                                                                      (a : lift_tree),
                                                                                      lift_exps mode bound ren st
                                                                                          (a :: bs) =
                                                                                        let (e, st') :=
                                                                                          lift_exp mode bound ren st a;
                                                                                        let (es, st'') :=
                                                                                          lift_exps mode bound ren st' bs;
                                                                                        (e :: es, st'')) ∧
                                                                                    (∀
                                                                                        (st :
                                                                                          Nat ×
                                                                                            List dec × fmap mlstring Unit)
                                                                                        (ren : fmap mlstring mlstring)
                                                                                        (mode : lift_mode)
                                                                                        (children : List lift_tree)
                                                                                        (bound : fmap mlstring Unit),
                                                                                        lift_pes mode bound ren st []
                                                                                            children =
                                                                                          ([], st)) ∧
                                                                                      (∀
                                                                                          (st :
                                                                                            Nat ×
                                                                                              List dec ×
                                                                                                fmap mlstring Unit)
                                                                                          (ren : fmap mlstring mlstring)
                                                                                          (ps : List pat) (p : pat)
                                                                                          (mode : lift_mode)
                                                                                          (bound : fmap mlstring Unit),
                                                                                          lift_pes mode bound ren st
                                                                                              (p :: ps) [] =
                                                                                            ([], st)) ∧
                                                                                        (∀
                                                                                            (st :
                                                                                              Nat ×
                                                                                                List dec ×
                                                                                                  fmap mlstring Unit)
                                                                                            (ren : fmap mlstring mlstring)
                                                                                            (ps : List pat) (p : pat)
                                                                                            (mode : lift_mode)
                                                                                            (bs : List lift_tree)
                                                                                            (bound : fmap mlstring Unit)
                                                                                            (a : lift_tree),
                                                                                            lift_pes mode bound ren st
                                                                                                (p :: ps) (a :: bs) =
                                                                                              let names := pat_bindings p;
                                                                                              let (e, st') :=
                                                                                                lift_exp mode
                                                                                                  (bind_all names bound)
                                                                                                  (delete_all names ren)
                                                                                                  st a;
                                                                                              let (pes, st'') :=
                                                                                                lift_pes mode bound ren
                                                                                                  st' ps bs;
                                                                                              ((p, e) :: pes, st'')) ∧
                                                                                          (∀
                                                                                              (st :
                                                                                                Nat ×
                                                                                                  List dec ×
                                                                                                    fmap mlstring Unit)
                                                                                              (ren :
                                                                                                fmap mlstring mlstring)
                                                                                              (children : List lift_tree)
                                                                                              (bound :
                                                                                                fmap mlstring Unit),
                                                                                              lift_funs bound ren st []
                                                                                                  children =
                                                                                                ([], st)) ∧
                                                                                            (∀
                                                                                                (st :
                                                                                                  Nat ×
                                                                                                    List dec ×
                                                                                                      fmap mlstring Unit)
                                                                                                (ren :
                                                                                                  fmap mlstring mlstring)
                                                                                                (fs :
                                                                                                  List
                                                                                                    (mlstring × mlstring))
                                                                                                (f : mlstring × mlstring)
                                                                                                (bound :
                                                                                                  fmap mlstring Unit),
                                                                                                lift_funs bound ren st
                                                                                                    (f :: fs) [] =
                                                                                                  ([], st)) ∧
                                                                                              ∀ (x : mlstring)
                                                                                                (st :
                                                                                                  Nat ×
                                                                                                    List dec ×
                                                                                                      fmap mlstring Unit)
                                                                                                (ren :
                                                                                                  fmap mlstring mlstring)
                                                                                                (fs :
                                                                                                  List
                                                                                                    (mlstring × mlstring))
                                                                                                (f : mlstring)
                                                                                                (bs : List lift_tree)
                                                                                                (bound :
                                                                                                  fmap mlstring Unit)
                                                                                                (a : lift_tree),
                                                                                                lift_funs bound ren st
                                                                                                    ((f, x) :: fs)
                                                                                                    (a :: bs) =
                                                                                                  let bound1 :=
                                                                                                    FUPDATE bound
                                                                                                      (x, ());
                                                                                                  let ren1 :=
                                                                                                    fdomsub ren x;
                                                                                                  let (e, st') :=
                                                                                                    if
                                                                                                        is_Fun
                                                                                                          (tree_exp
                                                                                                            a) then
                                                                                                      lower_exp LiftValues
                                                                                                        bound1 ren1 st a
                                                                                                    else
                                                                                                      lift_exp LiftValues
                                                                                                        bound1 ren1 st a;
                                                                                                  let (funs, st'') :=
                                                                                                    lift_funs bound ren
                                                                                                      st' fs bs;
                                                                                                  ((f, x, e) :: funs,
                                                                                                    st'') := by
  set_option maxHeartbeats 2000000 in
  constructor
  · cases v
    rw [lift_exp]
  · repeat' (apply And.intro)
    all_goals intros
    all_goals first | rw [lower_exp] | rw [lift_exps] | rw [lift_pes] | rw [lift_funs]
    all_goals try solve | simp
    have proj : (fun (z : mlstring × mlstring × exp) =>
        match z with | (f, x, _) => (f, x)) = fun z => (z.1, z.2.1) := by
      funext ⟨_, _, _⟩
      rfl
    rw [proj]
    rfl

/- HOL4: (λx. case x of (a,b,c) => (a,b)) = (λ(f,x,e). (f,x)) -/
theorem case_triple_eq {γ β α : Type} :
    (fun (x : α × β × γ) =>
        match x with
        | (a, v1) =>
          match v1 with
          | (b, _) => (a, b)) =
      fun (f, (x, _)) => (f, x) := by
  rfl

/- HOL4: source_lift_consts_lift_exp_ind -/
theorem source_lift_consts_lift_exp_ind_thm : source_lift_consts_lift_exp_ind := by
  set_option maxHeartbeats 1600000 in
  rintro P0 P1 P2 P3 P4 ⟨step0, step1, step2, step3, step4⟩
  have bounded (n : Nat) :
      (∀ m b r s x, sizeOf x < n → P0 m b r s x) ∧
      (∀ m b r s x, sizeOf x < n → P1 m b r s x) ∧
      (∀ m b r s l, sizeOf l < n → P2 m b r s l) ∧
      (∀ m b r s p l, sizeOf l < n → P3 m b r s p l) ∧
      (∀ b r s p l, sizeOf l < n → P4 b r s p l) := by
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      obtain ⟨ih0, ih1, ih2, ih3, ih4⟩ := ih
      have lower : ∀ m b r s x, sizeOf x < n.succ → P1 m b r s x := by
        intro m b r s x hsize
        apply step1
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1 | apply ih2 | apply ih3 | apply ih4)
        all_goals subst_vars <;> simp at hsize <;> omega
      refine ⟨?_, lower, ?_, ?_, ?_⟩
      · intro m b r s x hsize
        apply step0
        intro e f v cs he
        subst x
        exact ⟨fun _ => lower _ _ _ _ _ hsize, fun _ => lower _ _ _ _ _ hsize⟩
      · intro m b r s l hsize
        apply step2
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1 | apply ih2 | apply ih3 | apply ih4)
        all_goals subst_vars <;> simp at hsize <;> omega
      · intro m b r s p l hsize
        apply step3
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1 | apply ih2 | apply ih3 | apply ih4)
        all_goals subst_vars <;> simp at hsize <;> omega
      · intro b r s p l hsize
        apply step4
        repeat' (first | apply And.intro | intro _ | apply ih0 | apply ih1 | apply ih2 | apply ih3 | apply ih4)
        all_goals subst_vars <;> simp at hsize <;> omega
  exact ⟨fun m b r s x => (bounded _).1 m b r s x (Nat.lt_succ_self _),
    fun m b r s x => (bounded _).2.1 m b r s x (Nat.lt_succ_self _),
    fun m b r s l => (bounded _).2.2.1 m b r s l (Nat.lt_succ_self _),
    fun m b r s p l => (bounded _).2.2.2.1 m b r s p l (Nat.lt_succ_self _),
    fun b r s p l => (bounded _).2.2.2.2 b r s p l (Nat.lt_succ_self _)⟩

end from_cakeProg
