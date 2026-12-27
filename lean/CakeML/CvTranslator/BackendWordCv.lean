import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.CvStd
import CakeML.Prelude.CvInference

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_word_cv
open HOL
open asm (Imm Reg Xor binop cmp reg_imm)
open ast (Asr Lsr Ror shift)
open backend_cv (apply_colour' apply_nummaps_key' pull_exp_list)
open data_to_word (config small_shift_length)
open int_bitwise (bits_bitwise)
open sptree (inter toAList union)
open stackLang (store_name)
open wordLang (Call If Load Loop Move MustTerminate Op Shift exp prog)
open word_alloc (add_call apply_nummap_key apply_nummaps_key get_heu list_next_var_rename list_next_var_rename_move loop_setup next_var_rename numset_list_insert option_lookup remove_dead ssa_cc_trans total_colour)
open word_inst (is_const pull_ops rm_const)
open word_simp (int_op int_unsigned)

/- HOL4: ∀p q. bits_and p q = bits_bitwise $/\ p q -/
def bits_and (p : List Prop × Prop) (q : List Prop × Prop) : List Prop × Prop := bits_bitwise And p q

/- HOL4: ∀p q. bits_or p q = bits_bitwise $\/ p q -/
def bits_or (p : List Prop × Prop) (q : List Prop × Prop) : List Prop × Prop := bits_bitwise Or p q

/- HOL4: ∀p q. bits_xor p q = bits_bitwise (λx y. x ⇎ y) p q -/
def bits_xor (p : List Prop × Prop) (q : List Prop × Prop) : List Prop × Prop :=
  bits_bitwise (fun x y => ¬x = y) p q

/- HOL4: (∀v. (∀v0. v = Load v0 ⇒ wordLang_max_var_exp_pre v0) ∧ (∀v0 v1. v = Op v0 v1 ⇒ backend_cv_max_var_exp_list_pre v1) ∧
       (∀v0 v1 v2. v = Shift v0 v1 v2 ⇒ wordLang_max_var_exp_pre v1 ∧ wordLang_max_var_exp_pre v2) ⇒
       wordLang_max_var_exp_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ wordLang_max_var_exp_pre v0 ∧ backend_cv_max_var_exp_list_pre v1) ⇒
      backend_cv_max_var_exp_list_pre v -/
mutual
inductive wordLang_max_var_exp_pre : exp → Prop where
  | rule1 : ∀ (v : exp),
        (∀ (v0 : exp), v = Load v0 → wordLang_max_var_exp_pre v0) →
          (∀ (v0 : binop) (v1 : List exp), v = Op v0 v1 → backend_cv_max_var_exp_list_pre v1) →
            (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → wordLang_max_var_exp_pre v1) →
              (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → wordLang_max_var_exp_pre v2) → wordLang_max_var_exp_pre v
inductive backend_cv_max_var_exp_list_pre : List exp → Prop where
  | rule2 : ∀ (v : List exp),
        (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → wordLang_max_var_exp_pre v0) →
          (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → backend_cv_max_var_exp_list_pre v1) →
            backend_cv_max_var_exp_list_pre v
end

/- HOL4: ∀m v.
    (∀v0. v = MustTerminate v0 ⇒ backend_cv_every_stack_var'_pre m v0) ∧
    (∀v0 v1 v2 v3.
       v = Call v0 v1 v2 v3 ⇒
       ∀v0'.
         v0 = SOME v0' ⇒
         ∀v0'' v1.
           v0' = (v0'',v1) ⇒
           ∀v0 v1'.
             v1 = (v0,v1') ⇒
             ∀v0 v1''.
               v1' = (v0,v1'') ⇒
               backend_cv_every_stack_var'_pre m v0 ∧
               ∀v0.
                 v3 = SOME v0 ⇒ ∀v0' v1. v0 = (v0',v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ backend_cv_every_stack_var'_pre m v0) ∧
    (∀v0 v1. v = Seq v0 v1 ⇒ backend_cv_every_stack_var'_pre m v0 ∧ backend_cv_every_stack_var'_pre m v1) ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒ backend_cv_every_stack_var'_pre m v3 ∧ backend_cv_every_stack_var'_pre m v4) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ backend_cv_every_stack_var'_pre m v1) ⇒
    backend_cv_every_stack_var'_pre m v -/
inductive backend_cv_every_stack_var'_pre : Nat → prog → Prop where
  | rule1 : ∀ (m : Nat) (v : prog),
        (∀ (v0 : prog), v = MustTerminate v0 → backend_cv_every_stack_var'_pre m v0) →
          (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
              (v3 : Option (Nat × prog × Nat × Nat)),
              v = Call v0 v1 v2 v3 →
                ∀ (v0' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × prog × Nat × Nat),
                      v0' = (v0'', v1) →
                        ∀ (v0 : spt Unit × spt Unit) (v1' : prog × Nat × Nat),
                          v1 = (v0, v1') →
                            ∀ (v0 : prog) (v1'' : Nat × Nat), v1' = (v0, v1'') → backend_cv_every_stack_var'_pre m v0) →
            (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
                (v3 : Option (Nat × prog × Nat × Nat)),
                v = Call v0 v1 v2 v3 →
                  ∀ (v0' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                    v0 = some v0' →
                      ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × prog × Nat × Nat),
                        v0' = (v0'', v1) →
                          ∀ (v0 : spt Unit × spt Unit) (v1' : prog × Nat × Nat),
                            v1 = (v0, v1') →
                              ∀ (v0 : prog) (v1'' : Nat × Nat),
                                v1' = (v0, v1'') →
                                  ∀ (v0 : Nat × prog × Nat × Nat),
                                    v3 = some v0 →
                                      ∀ (v0' : Nat) (v1 : prog × Nat × Nat),
                                        v0 = (v0', v1) →
                                          ∀ (v0 : prog) (v1' : Nat × Nat),
                                            v1 = (v0, v1') → backend_cv_every_stack_var'_pre m v0) →
              (∀ (v0 v1 : prog), v = wordLang.Seq v0 v1 → backend_cv_every_stack_var'_pre m v0) →
                (∀ (v0 v1 : prog), v = wordLang.Seq v0 v1 → backend_cv_every_stack_var'_pre m v1) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                      v = If v0 v1 v2 v3 v4 → backend_cv_every_stack_var'_pre m v3) →
                    (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                        v = If v0 v1 v2 v3 v4 → backend_cv_every_stack_var'_pre m v4) →
                      (∀ (v0 : spt Unit) (v1 : prog) (v2 : spt Unit),
                          v = Loop v0 v1 v2 → backend_cv_every_stack_var'_pre m v1) →
                        backend_cv_every_stack_var'_pre m v

/- HOL4: (∀colour v.
     (∀v0. v = Load v0 ⇒ backend_cv_apply_colour_exp'_pre colour v0) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ backend_cv_apply_colour_exp'_list_pre colour v1) ∧
     (∀v0 v1 v2.
        v = Shift v0 v1 v2 ⇒ backend_cv_apply_colour_exp'_pre colour v1 ∧ backend_cv_apply_colour_exp'_pre colour v2) ⇒
     backend_cv_apply_colour_exp'_pre colour v) ∧
  ∀f v.
    (∀v0 v1. v = v0::v1 ⇒ backend_cv_apply_colour_exp'_pre f v0 ∧ backend_cv_apply_colour_exp'_list_pre f v1) ⇒
    backend_cv_apply_colour_exp'_list_pre f v -/
mutual
inductive backend_cv_apply_colour_exp'_pre : spt Nat → exp → Prop where
  | rule1 : ∀ (colour : spt Nat) (v : exp),
        (∀ (v0 : exp), v = Load v0 → backend_cv_apply_colour_exp'_pre colour v0) →
          (∀ (v0 : binop) (v1 : List exp), v = Op v0 v1 → backend_cv_apply_colour_exp'_list_pre colour v1) →
            (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → backend_cv_apply_colour_exp'_pre colour v1) →
              (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → backend_cv_apply_colour_exp'_pre colour v2) →
                backend_cv_apply_colour_exp'_pre colour v
inductive backend_cv_apply_colour_exp'_list_pre : spt Nat → List exp → Prop where
  | rule2 : ∀ (f : spt Nat) (v : List exp),
        (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → backend_cv_apply_colour_exp'_pre f v0) →
          (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → backend_cv_apply_colour_exp'_list_pre f v1) →
            backend_cv_apply_colour_exp'_list_pre f v
end

/- HOL4: ∀colour v.
    (∀v0. v = MustTerminate v0 ⇒ backend_cv_apply_colour'_pre colour v0) ∧
    (∀v0 v1 v2 v3.
       v = Call v0 v1 v2 v3 ⇒
       (∀v0'.
          v0 = SOME v0' ⇒
          ∀v0'' v1.
            v0' = (v0'',v1) ⇒
            ∀v0 v1'.
              v1 = (v0,v1') ⇒
              ∀v0 v1''. v1' = (v0,v1'') ⇒ ∀v0' v1'. v1'' = (v0',v1') ⇒ backend_cv_apply_colour'_pre colour v0) ∧
       ∀v. v =
           (case v0 of
              NONE => NONE
            | SOME (v5,v7,v9,v11,v12) =>
              SOME (MAP (total_colour colour) v5,apply_nummaps_key' colour v7,apply_colour' colour v9,v11,v12)) ⇒
           ∀v. v = MAP (total_colour colour) v2 ⇒
               ∀v0.
                 v3 = SOME v0 ⇒
                 ∀v0' v1.
                   v0 = (v0',v1) ⇒
                   ∀v0 v1'. v1 = (v0,v1') ⇒ ∀v0' v1''. v1' = (v0',v1'') ⇒ backend_cv_apply_colour'_pre colour v0) ∧
    (∀v0 v1. v = Seq v0 v1 ⇒ backend_cv_apply_colour'_pre colour v0 ∧ backend_cv_apply_colour'_pre colour v1) ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒ backend_cv_apply_colour'_pre colour v3 ∧ backend_cv_apply_colour'_pre colour v4) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ backend_cv_apply_colour'_pre colour v1) ⇒
    backend_cv_apply_colour'_pre colour v -/
inductive backend_cv_apply_colour'_pre : spt Nat → prog → Prop where
  | rule1 : ∀ (colour : spt Nat) (v : prog),
        (∀ (v0 : prog), v = MustTerminate v0 → backend_cv_apply_colour'_pre colour v0) →
          (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
              (v3 : Option (Nat × prog × Nat × Nat)),
              v = Call v0 v1 v2 v3 →
                ∀ (v0' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × prog × Nat × Nat),
                      v0' = (v0'', v1) →
                        ∀ (v0 : spt Unit × spt Unit) (v1' : prog × Nat × Nat),
                          v1 = (v0, v1') →
                            ∀ (v0 : prog) (v1'' : Nat × Nat),
                              v1' = (v0, v1'') →
                                ∀ (v0' v1' : Nat), v1'' = (v0', v1') → backend_cv_apply_colour'_pre colour v0) →
            (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
                (v3 : Option (Nat × prog × Nat × Nat)),
                v = Call v0 v1 v2 v3 →
                  ∀ (v : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)),
                    (v =
                        match v0 with
                        | none => none
                        | some v4 =>
                          match v4 with
                          | (v5, v6) =>
                            match v6 with
                            | (v7, v8) =>
                              match v8 with
                              | (v9, v10) =>
                                match v10 with
                                | (v11, v12) =>
                                  some
                                    (MAP (total_colour colour) v5, apply_nummaps_key' colour v7, apply_colour' colour v9,
                                      v11, v12)) →
                      ∀ (v : List Nat),
                        v = MAP (total_colour colour) v2 →
                          ∀ (v0 : Nat × prog × Nat × Nat),
                            v3 = some v0 →
                              ∀ (v0' : Nat) (v1 : prog × Nat × Nat),
                                v0 = (v0', v1) →
                                  ∀ (v0 : prog) (v1' : Nat × Nat),
                                    v1 = (v0, v1') →
                                      ∀ (v0' v1'' : Nat), v1' = (v0', v1'') → backend_cv_apply_colour'_pre colour v0) →
              (∀ (v0 v1 : prog), v = wordLang.Seq v0 v1 → backend_cv_apply_colour'_pre colour v0) →
                (∀ (v0 v1 : prog), v = wordLang.Seq v0 v1 → backend_cv_apply_colour'_pre colour v1) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                      v = If v0 v1 v2 v3 v4 → backend_cv_apply_colour'_pre colour v3) →
                    (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                        v = If v0 v1 v2 v3 v4 → backend_cv_apply_colour'_pre colour v4) →
                      (∀ (v0 : spt Unit) (v1 : prog) (v2 : spt Unit),
                          v = Loop v0 v1 v2 → backend_cv_apply_colour'_pre colour v1) →
                        backend_cv_apply_colour'_pre colour v

/- HOL4: (∀v. (∀v0. v = Load v0 ⇒ word_alloc_get_reads_exp_pre v0) ∧
       (∀v0 v1. v = Op v0 v1 ⇒ backend_cv_get_reads_exp_list_pre v1) ∧
       (∀v0 v1 v2. v = Shift v0 v1 v2 ⇒ word_alloc_get_reads_exp_pre v1 ∧ word_alloc_get_reads_exp_pre v2) ⇒
       word_alloc_get_reads_exp_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ word_alloc_get_reads_exp_pre v0 ∧ backend_cv_get_reads_exp_list_pre v1) ⇒
      backend_cv_get_reads_exp_list_pre v -/
mutual
inductive word_alloc_get_reads_exp_pre : exp → Prop where
  | rule1 : ∀ (v : exp),
        (∀ (v0 : exp), v = Load v0 → word_alloc_get_reads_exp_pre v0) →
          (∀ (v0 : binop) (v1 : List exp), v = Op v0 v1 → backend_cv_get_reads_exp_list_pre v1) →
            (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_alloc_get_reads_exp_pre v1) →
              (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_alloc_get_reads_exp_pre v2) →
                word_alloc_get_reads_exp_pre v
inductive backend_cv_get_reads_exp_list_pre : List exp → Prop where
  | rule2 : ∀ (v : List exp),
        (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → word_alloc_get_reads_exp_pre v0) →
          (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → backend_cv_get_reads_exp_list_pre v1) →
            backend_cv_get_reads_exp_list_pre v
end

/- HOL4: ∀bits v live nlive lt.
    (∀v0. v = MustTerminate v0 ⇒ word_alloc_remove_dead_pre bits v0 live nlive lt) ∧
    (∀v0 v1 v2 v3.
       v = Call v0 v1 v2 v3 ⇒
       ∀v0'.
         v0 = SOME v0' ⇒
         ∀v0'' v1.
           v0' = (v0'',v1) ⇒
           ∀v0 v1'.
             v1 = (v0,v1') ⇒
             ∀v0' v1.
               v1' = (v0',v1) ⇒
               ∀v0'' v1'.
                 v1 = (v0'',v1') ⇒
                 ∀v. v = numset_list_insert v2 LN ⇒
                     ∀v'.
                       v' = union (FST v0) (SND v0) ⇒
                       ∀v''.
                         v'' = union v' v ⇒
                         word_alloc_remove_dead_pre bits v0' live nlive lt ∧
                         ∀v. v = remove_dead bits v0' live nlive lt ⇒
                             ∀v0 v1.
                               v = (v0,v1) ⇒
                               ∀v0.
                                 v3 = SOME v0 ⇒
                                 ∀v0' v1.
                                   v0 = (v0',v1) ⇒
                                   ∀v0 v1'.
                                     v1 = (v0,v1') ⇒
                                     ∀v0' v1''. v1' = (v0',v1'') ⇒ word_alloc_remove_dead_pre bits v0 live nlive lt) ∧
    (∀v0 v1.
       v = Seq v0 v1 ⇒
       word_alloc_remove_dead_pre bits v1 live nlive lt ∧
       ∀v. v = remove_dead bits v1 live nlive lt ⇒
           ∀v0' v1. v = (v0',v1) ⇒ ∀v0'' v1'. v1 = (v0'',v1') ⇒ word_alloc_remove_dead_pre bits v0 v0'' v1' lt) ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒
       word_alloc_remove_dead_pre bits v3 live nlive lt ∧
       ∀v. v = remove_dead bits v3 live nlive lt ⇒
           ∀v0' v1'. v = (v0',v1') ⇒ ∀v0'' v1''. v1' = (v0'',v1'') ⇒ word_alloc_remove_dead_pre bits v4 live nlive lt) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ ∀v. v = (v0,v2)::lt ⇒ word_alloc_remove_dead_pre bits v1 v0 [] v) ⇒
    word_alloc_remove_dead_pre bits v live nlive lt -/
inductive word_alloc_remove_dead_pre : Nat → prog → spt Unit → List store_name → List (spt Unit × spt Unit) → Prop where
  | rule1 : ∀ (bits : Nat) (v : prog) (live : spt Unit) (nlive : List store_name) (lt : List (spt Unit × spt Unit)),
        (∀ (v0 : prog), v = MustTerminate v0 → word_alloc_remove_dead_pre bits v0 live nlive lt) →
          (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
              (v3 : Option (Nat × prog × Nat × Nat)),
              v = Call v0 v1 v2 v3 →
                ∀ (v0' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × prog × Nat × Nat),
                      v0' = (v0'', v1) →
                        ∀ (v0 : spt Unit × spt Unit) (v1' : prog × Nat × Nat),
                          v1 = (v0, v1') →
                            ∀ (v0' : prog) (v1 : Nat × Nat),
                              v1' = (v0', v1) →
                                ∀ (v0'' v1' : Nat),
                                  v1 = (v0'', v1') →
                                    ∀ (v : spt Unit),
                                      v = numset_list_insert v2 LN →
                                        ∀ (v' : spt Unit),
                                          v' = union (Prod.fst v0) (Prod.snd v0) →
                                            ∀ (v'' : spt Unit),
                                              v'' = union v' v → word_alloc_remove_dead_pre bits v0' live nlive lt) →
            (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
                (v3 : Option (Nat × prog × Nat × Nat)),
                v = Call v0 v1 v2 v3 →
                  ∀ (v0' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                    v0 = some v0' →
                      ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × prog × Nat × Nat),
                        v0' = (v0'', v1) →
                          ∀ (v0 : spt Unit × spt Unit) (v1' : prog × Nat × Nat),
                            v1 = (v0, v1') →
                              ∀ (v0' : prog) (v1 : Nat × Nat),
                                v1' = (v0', v1) →
                                  ∀ (v0'' v1' : Nat),
                                    v1 = (v0'', v1') →
                                      ∀ (v : spt Unit),
                                        v = numset_list_insert v2 LN →
                                          ∀ (v' : spt Unit),
                                            v' = union (Prod.fst v0) (Prod.snd v0) →
                                              ∀ (v'' : spt Unit),
                                                v'' = union v' v →
                                                  ∀ (v : prog × spt Unit × List store_name),
                                                    v = remove_dead bits v0' live nlive lt →
                                                      ∀ (v0 : prog) (v1 : spt Unit × List store_name),
                                                        v = (v0, v1) →
                                                          ∀ (v0 : Nat × prog × Nat × Nat),
                                                            v3 = some v0 →
                                                              ∀ (v0' : Nat) (v1 : prog × Nat × Nat),
                                                                v0 = (v0', v1) →
                                                                  ∀ (v0 : prog) (v1' : Nat × Nat),
                                                                    v1 = (v0, v1') →
                                                                      ∀ (v0' v1'' : Nat),
                                                                        v1' = (v0', v1'') →
                                                                          word_alloc_remove_dead_pre bits v0 live nlive
                                                                            lt) →
              (∀ (v0 v1 : prog), v = wordLang.Seq v0 v1 → word_alloc_remove_dead_pre bits v1 live nlive lt) →
                (∀ (v0 v1 : prog),
                    v = wordLang.Seq v0 v1 →
                      ∀ (v : prog × spt Unit × List store_name),
                        v = remove_dead bits v1 live nlive lt →
                          ∀ (v0' : prog) (v1 : spt Unit × List store_name),
                            v = (v0', v1) →
                              ∀ (v0'' : spt Unit) (v1' : List store_name),
                                v1 = (v0'', v1') → word_alloc_remove_dead_pre bits v0 v0'' v1' lt) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                      v = If v0 v1 v2 v3 v4 → word_alloc_remove_dead_pre bits v3 live nlive lt) →
                    (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                        v = If v0 v1 v2 v3 v4 →
                          ∀ (v : prog × spt Unit × List store_name),
                            v = remove_dead bits v3 live nlive lt →
                              ∀ (v0' : prog) (v1' : spt Unit × List store_name),
                                v = (v0', v1') →
                                  ∀ (v0'' : spt Unit) (v1'' : List store_name),
                                    v1' = (v0'', v1'') → word_alloc_remove_dead_pre bits v4 live nlive lt) →
                      (∀ (v0 : spt Unit) (v1 : prog) (v2 : spt Unit),
                          v = Loop v0 v1 v2 →
                            ∀ (v : List (spt Unit × spt Unit)),
                              v = (v0, v2) :: lt → word_alloc_remove_dead_pre bits v1 v0 [] v) →
                        word_alloc_remove_dead_pre bits v live nlive lt

/- HOL4: ∀op ls.
    (∀v. v = PARTITION is_const ls ⇒ ∀v0 v1. v = (v0,v1) ⇒ ∀v0' v1. v0 = v0'::v1 ⇒ int_op op (MAP rm_const v0) ≠ NONE) ⇒
    word_inst_optimize_consts_pre op ls -/
inductive word_inst_optimize_consts_pre : binop → List exp → Prop where
  | rule1 : ∀ (op : binop) (ls : List exp),
        (∀ (v : List exp × List exp),
            v = PARTITION is_const ls →
              ∀ (v0 v1 : List exp),
                v = (v0, v1) → ∀ (v0' : exp) (v1 : List exp), v0 = v0' :: v1 → ¬int_op op (MAP rm_const v0) = none) →
          word_inst_optimize_consts_pre op ls

/- HOL4: (∀v. (∀v0. v = Load v0 ⇒ word_inst_pull_exp_pre v0) ∧
       (∀v0 v1.
          v = Op v0 v1 ⇒
          (v0 = Add ⇒
           ∀v0 v1'.
             v1 = v0::v1' ⇒
             (v1' = [] ⇒ word_inst_pull_exp_pre v0) ∧
             ∀v0' v1''.
               v1' = v0'::v1'' ⇒
               backend_cv_pull_exp_list_pre (v0::v0'::v1'') ∧
               ∀v. v = pull_exp_list (v0::v0'::v1'') ⇒
                   ∀v'. v' = pull_ops Add v [] ⇒ word_inst_optimize_consts_pre Add v') ∧
          (v0 = Sub ⇒ backend_cv_pull_exp_list_pre v1) ∧
          (v0 = And ⇒
           ∀v0 v1'.
             v1 = v0::v1' ⇒
             (v1' = [] ⇒ word_inst_pull_exp_pre v0) ∧
             ∀v0' v1''.
               v1' = v0'::v1'' ⇒
               backend_cv_pull_exp_list_pre (v0::v0'::v1'') ∧
               ∀v. v = pull_exp_list (v0::v0'::v1'') ⇒
                   ∀v'. v' = pull_ops And v [] ⇒ word_inst_optimize_consts_pre And v') ∧
          (v0 = Or ⇒
           ∀v0 v1'.
             v1 = v0::v1' ⇒
             (v1' = [] ⇒ word_inst_pull_exp_pre v0) ∧
             ∀v0' v1''.
               v1' = v0'::v1'' ⇒
               backend_cv_pull_exp_list_pre (v0::v0'::v1'') ∧
               ∀v. v = pull_exp_list (v0::v0'::v1'') ⇒ ∀v'. v' = pull_ops Or v [] ⇒ word_inst_optimize_consts_pre Or v') ∧
          (v0 = Xor ⇒
           ∀v0 v1'.
             v1 = v0::v1' ⇒
             (v1' = [] ⇒ word_inst_pull_exp_pre v0) ∧
             ∀v0' v1''.
               v1' = v0'::v1'' ⇒
               backend_cv_pull_exp_list_pre (v0::v0'::v1'') ∧
               ∀v. v = pull_exp_list (v0::v0'::v1'') ⇒
                   ∀v'. v' = pull_ops Xor v [] ⇒ word_inst_optimize_consts_pre Xor v')) ∧
       (∀v0 v1 v2. v = Shift v0 v1 v2 ⇒ word_inst_pull_exp_pre v1 ∧ word_inst_pull_exp_pre v2) ⇒
       word_inst_pull_exp_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ word_inst_pull_exp_pre v0 ∧ backend_cv_pull_exp_list_pre v1) ⇒
      backend_cv_pull_exp_list_pre v -/
mutual
inductive word_inst_pull_exp_pre : exp → Prop where
  | rule1 : ∀ (v : exp),
        (∀ (v0 : exp), v = Load v0 → word_inst_pull_exp_pre v0) →
          (∀ (v0 : binop) (v1 : List exp),
              v = Op v0 v1 →
                v0 = asm.Add → ∀ (v0 : exp) (v1' : List exp), v1 = v0 :: v1' → v1' = [] → word_inst_pull_exp_pre v0) →
            (∀ (v0 : binop) (v1 : List exp),
                v = Op v0 v1 →
                  v0 = asm.Add →
                    ∀ (v0 : exp) (v1' : List exp),
                      v1 = v0 :: v1' →
                        ∀ (v0' : exp) (v1'' : List exp),
                          v1' = v0' :: v1'' → backend_cv_pull_exp_list_pre (v0 :: v0' :: v1'')) →
              (∀ (v0 : binop) (v1 : List exp),
                  v = Op v0 v1 →
                    v0 = asm.Add →
                      ∀ (v0 : exp) (v1' : List exp),
                        v1 = v0 :: v1' →
                          ∀ (v0' : exp) (v1'' : List exp),
                            v1' = v0' :: v1'' →
                              ∀ (v : List exp),
                                v = pull_exp_list (v0 :: v0' :: v1'') →
                                  ∀ (v' : List exp),
                                    v' = pull_ops asm.Add v [] → word_inst_optimize_consts_pre asm.Add v') →
                (∀ (v0 : binop) (v1 : List exp), v = Op v0 v1 → v0 = asm.Sub → backend_cv_pull_exp_list_pre v1) →
                  (∀ (v0 : binop) (v1 : List exp),
                      v = Op v0 v1 →
                        v0 = asm.And →
                          ∀ (v0 : exp) (v1' : List exp), v1 = v0 :: v1' → v1' = [] → word_inst_pull_exp_pre v0) →
                    (∀ (v0 : binop) (v1 : List exp),
                        v = Op v0 v1 →
                          v0 = asm.And →
                            ∀ (v0 : exp) (v1' : List exp),
                              v1 = v0 :: v1' →
                                ∀ (v0' : exp) (v1'' : List exp),
                                  v1' = v0' :: v1'' → backend_cv_pull_exp_list_pre (v0 :: v0' :: v1'')) →
                      (∀ (v0 : binop) (v1 : List exp),
                          v = Op v0 v1 →
                            v0 = asm.And →
                              ∀ (v0 : exp) (v1' : List exp),
                                v1 = v0 :: v1' →
                                  ∀ (v0' : exp) (v1'' : List exp),
                                    v1' = v0' :: v1'' →
                                      ∀ (v : List exp),
                                        v = pull_exp_list (v0 :: v0' :: v1'') →
                                          ∀ (v' : List exp),
                                            v' = pull_ops asm.And v [] → word_inst_optimize_consts_pre asm.And v') →
                        (∀ (v0 : binop) (v1 : List exp),
                            v = Op v0 v1 →
                              v0 = asm.Or →
                                ∀ (v0 : exp) (v1' : List exp), v1 = v0 :: v1' → v1' = [] → word_inst_pull_exp_pre v0) →
                          (∀ (v0 : binop) (v1 : List exp),
                              v = Op v0 v1 →
                                v0 = asm.Or →
                                  ∀ (v0 : exp) (v1' : List exp),
                                    v1 = v0 :: v1' →
                                      ∀ (v0' : exp) (v1'' : List exp),
                                        v1' = v0' :: v1'' → backend_cv_pull_exp_list_pre (v0 :: v0' :: v1'')) →
                            (∀ (v0 : binop) (v1 : List exp),
                                v = Op v0 v1 →
                                  v0 = asm.Or →
                                    ∀ (v0 : exp) (v1' : List exp),
                                      v1 = v0 :: v1' →
                                        ∀ (v0' : exp) (v1'' : List exp),
                                          v1' = v0' :: v1'' →
                                            ∀ (v : List exp),
                                              v = pull_exp_list (v0 :: v0' :: v1'') →
                                                ∀ (v' : List exp),
                                                  v' = pull_ops asm.Or v [] → word_inst_optimize_consts_pre asm.Or v') →
                              (∀ (v0 : binop) (v1 : List exp),
                                  v = Op v0 v1 →
                                    v0 = Xor →
                                      ∀ (v0 : exp) (v1' : List exp),
                                        v1 = v0 :: v1' → v1' = [] → word_inst_pull_exp_pre v0) →
                                (∀ (v0 : binop) (v1 : List exp),
                                    v = Op v0 v1 →
                                      v0 = Xor →
                                        ∀ (v0 : exp) (v1' : List exp),
                                          v1 = v0 :: v1' →
                                            ∀ (v0' : exp) (v1'' : List exp),
                                              v1' = v0' :: v1'' → backend_cv_pull_exp_list_pre (v0 :: v0' :: v1'')) →
                                  (∀ (v0 : binop) (v1 : List exp),
                                      v = Op v0 v1 →
                                        v0 = Xor →
                                          ∀ (v0 : exp) (v1' : List exp),
                                            v1 = v0 :: v1' →
                                              ∀ (v0' : exp) (v1'' : List exp),
                                                v1' = v0' :: v1'' →
                                                  ∀ (v : List exp),
                                                    v = pull_exp_list (v0 :: v0' :: v1'') →
                                                      ∀ (v' : List exp),
                                                        v' = pull_ops Xor v [] → word_inst_optimize_consts_pre Xor v') →
                                    (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_inst_pull_exp_pre v1) →
                                      (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_inst_pull_exp_pre v2) →
                                        word_inst_pull_exp_pre v
inductive backend_cv_pull_exp_list_pre : List exp → Prop where
  | rule2 : ∀ (v : List exp),
        (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → word_inst_pull_exp_pre v0) →
          (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → backend_cv_pull_exp_list_pre v1) → backend_cv_pull_exp_list_pre v
end

/- HOL4: (∀v. (∀v0. v = Load v0 ⇒ word_inst_flatten_exp_pre v0) ∧
       (∀v0 v1.
          v = Op v0 v1 ⇒
          (v0 = Add ⇒
           ∀v0 v1'.
             v1 = v0::v1' ⇒
             (v1' = [] ⇒ word_inst_flatten_exp_pre v0) ∧
             ∀v0' v1''. v1' = v0'::v1'' ⇒ word_inst_flatten_exp_pre (Op Add (v0'::v1'')) ∧ word_inst_flatten_exp_pre v0) ∧
          (v0 = Sub ⇒ backend_cv_flatten_exp_list_pre v1) ∧
          (v0 = And ⇒
           ∀v0 v1'.
             v1 = v0::v1' ⇒
             (v1' = [] ⇒ word_inst_flatten_exp_pre v0) ∧
             ∀v0' v1''. v1' = v0'::v1'' ⇒ word_inst_flatten_exp_pre (Op And (v0'::v1'')) ∧ word_inst_flatten_exp_pre v0) ∧
          (v0 = Or ⇒
           ∀v0 v1'.
             v1 = v0::v1' ⇒
             (v1' = [] ⇒ word_inst_flatten_exp_pre v0) ∧
             ∀v0' v1''. v1' = v0'::v1'' ⇒ word_inst_flatten_exp_pre (Op Or (v0'::v1'')) ∧ word_inst_flatten_exp_pre v0) ∧
          (v0 = Xor ⇒
           ∀v0 v1'.
             v1 = v0::v1' ⇒
             (v1' = [] ⇒ word_inst_flatten_exp_pre v0) ∧
             ∀v0' v1''. v1' = v0'::v1'' ⇒ word_inst_flatten_exp_pre (Op Xor (v0'::v1'')) ∧ word_inst_flatten_exp_pre v0)) ∧
       (∀v0 v1 v2. v = Shift v0 v1 v2 ⇒ word_inst_flatten_exp_pre v1 ∧ word_inst_flatten_exp_pre v2) ⇒
       word_inst_flatten_exp_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ word_inst_flatten_exp_pre v0 ∧ backend_cv_flatten_exp_list_pre v1) ⇒
      backend_cv_flatten_exp_list_pre v -/
mutual
inductive word_inst_flatten_exp_pre : exp → Prop where
  | rule1 : ∀ (v : exp),
        (∀ (v0 : exp), v = Load v0 → word_inst_flatten_exp_pre v0) →
          (∀ (v0 : binop) (v1 : List exp),
              v = Op v0 v1 →
                v0 = asm.Add → ∀ (v0 : exp) (v1' : List exp), v1 = v0 :: v1' → v1' = [] → word_inst_flatten_exp_pre v0) →
            (∀ (v0 : binop) (v1 : List exp),
                v = Op v0 v1 →
                  v0 = asm.Add →
                    ∀ (v0 : exp) (v1' : List exp),
                      v1 = v0 :: v1' →
                        ∀ (v0' : exp) (v1'' : List exp),
                          v1' = v0' :: v1'' → word_inst_flatten_exp_pre (Op asm.Add (v0' :: v1''))) →
              (∀ (v0 : binop) (v1 : List exp),
                  v = Op v0 v1 →
                    v0 = asm.Add →
                      ∀ (v0 : exp) (v1' : List exp),
                        v1 = v0 :: v1' →
                          ∀ (v0' : exp) (v1'' : List exp), v1' = v0' :: v1'' → word_inst_flatten_exp_pre v0) →
                (∀ (v0 : binop) (v1 : List exp), v = Op v0 v1 → v0 = asm.Sub → backend_cv_flatten_exp_list_pre v1) →
                  (∀ (v0 : binop) (v1 : List exp),
                      v = Op v0 v1 →
                        v0 = asm.And →
                          ∀ (v0 : exp) (v1' : List exp), v1 = v0 :: v1' → v1' = [] → word_inst_flatten_exp_pre v0) →
                    (∀ (v0 : binop) (v1 : List exp),
                        v = Op v0 v1 →
                          v0 = asm.And →
                            ∀ (v0 : exp) (v1' : List exp),
                              v1 = v0 :: v1' →
                                ∀ (v0' : exp) (v1'' : List exp),
                                  v1' = v0' :: v1'' → word_inst_flatten_exp_pre (Op asm.And (v0' :: v1''))) →
                      (∀ (v0 : binop) (v1 : List exp),
                          v = Op v0 v1 →
                            v0 = asm.And →
                              ∀ (v0 : exp) (v1' : List exp),
                                v1 = v0 :: v1' →
                                  ∀ (v0' : exp) (v1'' : List exp), v1' = v0' :: v1'' → word_inst_flatten_exp_pre v0) →
                        (∀ (v0 : binop) (v1 : List exp),
                            v = Op v0 v1 →
                              v0 = asm.Or →
                                ∀ (v0 : exp) (v1' : List exp), v1 = v0 :: v1' → v1' = [] → word_inst_flatten_exp_pre v0) →
                          (∀ (v0 : binop) (v1 : List exp),
                              v = Op v0 v1 →
                                v0 = asm.Or →
                                  ∀ (v0 : exp) (v1' : List exp),
                                    v1 = v0 :: v1' →
                                      ∀ (v0' : exp) (v1'' : List exp),
                                        v1' = v0' :: v1'' → word_inst_flatten_exp_pre (Op asm.Or (v0' :: v1''))) →
                            (∀ (v0 : binop) (v1 : List exp),
                                v = Op v0 v1 →
                                  v0 = asm.Or →
                                    ∀ (v0 : exp) (v1' : List exp),
                                      v1 = v0 :: v1' →
                                        ∀ (v0' : exp) (v1'' : List exp), v1' = v0' :: v1'' → word_inst_flatten_exp_pre v0) →
                              (∀ (v0 : binop) (v1 : List exp),
                                  v = Op v0 v1 →
                                    v0 = Xor →
                                      ∀ (v0 : exp) (v1' : List exp),
                                        v1 = v0 :: v1' → v1' = [] → word_inst_flatten_exp_pre v0) →
                                (∀ (v0 : binop) (v1 : List exp),
                                    v = Op v0 v1 →
                                      v0 = Xor →
                                        ∀ (v0 : exp) (v1' : List exp),
                                          v1 = v0 :: v1' →
                                            ∀ (v0' : exp) (v1'' : List exp),
                                              v1' = v0' :: v1'' → word_inst_flatten_exp_pre (Op Xor (v0' :: v1''))) →
                                  (∀ (v0 : binop) (v1 : List exp),
                                      v = Op v0 v1 →
                                        v0 = Xor →
                                          ∀ (v0 : exp) (v1' : List exp),
                                            v1 = v0 :: v1' →
                                              ∀ (v0' : exp) (v1'' : List exp),
                                                v1' = v0' :: v1'' → word_inst_flatten_exp_pre v0) →
                                    (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_inst_flatten_exp_pre v1) →
                                      (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_inst_flatten_exp_pre v2) →
                                        word_inst_flatten_exp_pre v
inductive backend_cv_flatten_exp_list_pre : List exp → Prop where
  | rule2 : ∀ (v : List exp),
        (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → word_inst_flatten_exp_pre v0) →
          (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → backend_cv_flatten_exp_list_pre v1) →
            backend_cv_flatten_exp_list_pre v
end

/- HOL4: ∀bits v ssa na lt.
    (∀v0. v = MustTerminate v0 ⇒ word_alloc_ssa_cc_trans_pre bits v0 ssa na lt) ∧
    (∀v0 v1 v2 v3.
       v = Call v0 v1 v2 v3 ⇒
       ∀v0'.
         v0 = SOME v0' ⇒
         ∀v0'' v1'.
           v0' = (v0'',v1') ⇒
           ∀v0' v1''.
             v1' = (v0',v1'') ⇒
             ∀v0'³' v1'³'.
               v1'' = (v0'³',v1'³') ⇒
               ∀v0'⁴' v1''.
                 v1'³' = (v0'⁴',v1'') ⇒
                 ∀v. v = union (FST v0') (SND v0') ⇒
                     ∀v'.
                       v' = MAP FST (toAList v) ⇒
                       ∀v''.
                         v'' = list_next_var_rename_move ssa (na + 2) v' ⇒
                         ∀v0'⁵' v1'³'.
                           v'' = (v0'⁵',v1'³') ⇒
                           ∀v0'⁶' v1'⁴'.
                             v1'³' = (v0'⁶',v1'⁴') ⇒
                             ∀v''.
                               v'' = apply_nummaps_key (option_lookup v0'⁶') v0' ⇒
                               ∀v'³'.
                                 v'³' = MAP (option_lookup ssa) v2 ⇒
                                 ∀v'⁴'.
                                   v'⁴' = genlist 0 (λv22. 2 * (v22 + 1)) (LENGTH v'³') ⇒
                                   ∀v'⁵'.
                                     v'⁵' = Move1 (ZIP (v'⁴',v'³')) ⇒
                                     ∀v'⁶'.
                                       v'⁶' = inter v0'⁶' v ⇒
                                       ∀v'⁷'.
                                         v'⁷' = list_next_var_rename_move v'⁶' (v1'⁴' + 2) v' ⇒
                                         ∀v0' v1'³'.
                                           v'⁷' = (v0',v1'³') ⇒
                                           ∀v0'⁶' v1'⁴'.
                                             v1'³' = (v0'⁶',v1'⁴') ⇒
                                             ∀v. v = list_next_var_rename v0'' v0'⁶' v1'⁴' ⇒
                                                 ∀v0'⁷' v1'³'.
                                                   v = (v0'⁷',v1'³') ⇒
                                                   ∀v0'⁸' v1'⁴'.
                                                     v1'³' = (v0'⁸',v1'⁴') ⇒
                                                     word_alloc_ssa_cc_trans_pre bits v0'³' v0'⁸' v1'⁴' lt ∧
                                                     ∀v. v = ssa_cc_trans bits v0'³' v0'⁸' v1'⁴' lt ⇒
                                                         ∀v0'³' v1'³'.
                                                           v = (v0'³',v1'³') ⇒
                                                           ∀v0'⁸' v1'⁴'.
                                                             v1'³' = (v0'⁸',v1'⁴') ⇒
                                                             ∀v. v = genlist 0 (λv40. 2 * (v40 + 1)) (LENGTH v0'') ⇒
                                                                 ∀v'.
                                                                   v' = Seq v0' (Seq (Move1 (ZIP (v0'⁷',v))) v0'³') ⇒
                                                                   ∀v0.
                                                                     v3 = SOME v0 ⇒
                                                                     ∀v0'' v1'³'.
                                                                       v0 = (v0'',v1'³') ⇒
                                                                       ∀v0'³' v1'⁵'.
                                                                         v1'³' = (v0'³',v1'⁵') ⇒
                                                                         ∀v0'⁷' v1'⁶'.
                                                                           v1'⁵' = (v0'⁷',v1'⁶') ⇒
                                                                           ∀v'⁶'.
                                                                             v'⁶' = next_var_rename v0'' v0'⁶' v1'⁴' ⇒
                                                                             ∀v0 v1'³'.
                                                                               v'⁶' = (v0,v1'³') ⇒
                                                                               ∀v0'⁶' v1'⁴'.
                                                                                 v1'³' = (v0'⁶',v1'⁴') ⇒
                                                                                 word_alloc_ssa_cc_trans_pre bits v0'³'
                                                                                   v0'⁶' v1'⁴' lt) ∧
    (∀v0 v1.
       v = Seq v0 v1 ⇒
       word_alloc_ssa_cc_trans_pre bits v0 ssa na lt ∧
       ∀v. v = ssa_cc_trans bits v0 ssa na lt ⇒
           ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ word_alloc_ssa_cc_trans_pre bits v1 v0 v1'' lt) ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒
       ∀v. v = option_lookup ssa v1 ⇒
           ∀v. v = (case v2 of Reg v6 => Reg (option_lookup ssa v6) | Imm v6 => Imm v6) ⇒
               word_alloc_ssa_cc_trans_pre bits v3 ssa na lt ∧
               ∀v. v = ssa_cc_trans bits v3 ssa na lt ⇒
                   ∀v0 v1. v = (v0,v1) ⇒ ∀v0' v1'. v1 = (v0',v1') ⇒ word_alloc_ssa_cc_trans_pre bits v4 ssa v1' lt) ∧
    (∀v0 v1 v2.
       v = Loop v0 v1 v2 ⇒
       ∀v. v = loop_setup v0 v2 ssa na ⇒
           ∀v0' v1'.
             v = (v0',v1') ⇒
             ∀v0' v1''.
               v1' = (v0',v1'') ⇒
               ∀v. v = apply_nummap_key (option_lookup v0') v0 ⇒
                   ∀v. v = apply_nummap_key (option_lookup v0') v2 ⇒
                       ∀v. v = inter v0' v0 ⇒ word_alloc_ssa_cc_trans_pre bits v1 v v1'' ((v0',v0,v2)::lt)) ⇒
    word_alloc_ssa_cc_trans_pre bits v ssa na lt -/
inductive word_alloc_ssa_cc_trans_pre : Nat → prog → spt Nat → Nat → List (spt Nat × spt Unit × spt Unit) → Prop where
  | rule1 : ∀ (bits : Nat) (v : prog) (ssa : spt Nat) (na : Nat) (lt : List (spt Nat × spt Unit × spt Unit)),
        (∀ (v0 : prog), v = MustTerminate v0 → word_alloc_ssa_cc_trans_pre bits v0 ssa na lt) →
          (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
              (v3 : Option (Nat × prog × Nat × Nat)),
              v = Call v0 v1 v2 v3 →
                ∀ (v0' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0'' : List Nat) (v1' : (spt Unit × spt Unit) × prog × Nat × Nat),
                      v0' = (v0'', v1') →
                        ∀ (v0' : spt Unit × spt Unit) (v1'' : prog × Nat × Nat),
                          v1' = (v0', v1'') →
                            ∀ (v0''' : prog) (v1''' : Nat × Nat),
                              v1'' = (v0''', v1''') →
                                ∀ (v0'''' v1'' : Nat),
                                  v1''' = (v0'''', v1'') →
                                    ∀ (v : spt Unit),
                                      v = union (Prod.fst v0') (Prod.snd v0') →
                                        ∀ (v' : List Nat),
                                          v' = MAP Prod.fst (toAList v) →
                                            ∀ (v'' : prog × spt Nat × Nat),
                                              v'' = list_next_var_rename_move ssa (na + (2 : Nat)) v' →
                                                ∀ (v0''''' : prog) (v1''' : spt Nat × Nat),
                                                  v'' = (v0''''', v1''') →
                                                    ∀ (v0'''''' : spt Nat) (v1'''' : Nat),
                                                      v1''' = (v0'''''', v1'''') →
                                                        ∀ (v'' : spt Unit × spt Unit),
                                                          v'' = apply_nummaps_key (option_lookup v0'''''') v0' →
                                                            ∀ (v''' : List Nat),
                                                              v''' = MAP (option_lookup ssa) v2 →
                                                                ∀ (v'''' : List Nat),
                                                                  v'''' =
                                                                      genlist 0 (fun v22 => (2 : Nat) * (v22 + (1 : Nat)))
                                                                        (LENGTH v''') →
                                                                    ∀ (v''''' : prog),
                                                                      v''''' = Move 1 (ZIP (v'''', v''')) →
                                                                        ∀ (v'''''' : spt Nat),
                                                                          v'''''' = inter v0'''''' v →
                                                                            ∀ (v''''''' : prog × spt Nat × Nat),
                                                                              v''''''' =
                                                                                  list_next_var_rename_move v''''''
                                                                                    (v1'''' + (2 : Nat)) v' →
                                                                                ∀ (v0' : prog) (v1''' : spt Nat × Nat),
                                                                                  v''''''' = (v0', v1''') →
                                                                                    ∀ (v0'''''' : spt Nat) (v1'''' : Nat),
                                                                                      v1''' = (v0'''''', v1'''') →
                                                                                        ∀ (v : List Nat × spt Nat × Nat),
                                                                                          v =
                                                                                              list_next_var_rename v0''
                                                                                                v0'''''' v1'''' →
                                                                                            ∀ (v0''''''' : List Nat)
                                                                                              (v1''' : spt Nat × Nat),
                                                                                              v = (v0''''''', v1''') →
                                                                                                ∀ (v0'''''''' : spt Nat)
                                                                                                  (v1'''' : Nat),
                                                                                                  v1''' =
                                                                                                      (v0'''''''', v1'''') →
                                                                                                    word_alloc_ssa_cc_trans_pre
                                                                                                      bits v0''' v0''''''''
                                                                                                      v1'''' lt) →
            (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
                (v3 : Option (Nat × prog × Nat × Nat)),
                v = Call v0 v1 v2 v3 →
                  ∀ (v0' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                    v0 = some v0' →
                      ∀ (v0'' : List Nat) (v1' : (spt Unit × spt Unit) × prog × Nat × Nat),
                        v0' = (v0'', v1') →
                          ∀ (v0' : spt Unit × spt Unit) (v1'' : prog × Nat × Nat),
                            v1' = (v0', v1'') →
                              ∀ (v0''' : prog) (v1''' : Nat × Nat),
                                v1'' = (v0''', v1''') →
                                  ∀ (v0'''' v1'' : Nat),
                                    v1''' = (v0'''', v1'') →
                                      ∀ (v : spt Unit),
                                        v = union (Prod.fst v0') (Prod.snd v0') →
                                          ∀ (v' : List Nat),
                                            v' = MAP Prod.fst (toAList v) →
                                              ∀ (v'' : prog × spt Nat × Nat),
                                                v'' = list_next_var_rename_move ssa (na + (2 : Nat)) v' →
                                                  ∀ (v0''''' : prog) (v1''' : spt Nat × Nat),
                                                    v'' = (v0''''', v1''') →
                                                      ∀ (v0'''''' : spt Nat) (v1'''' : Nat),
                                                        v1''' = (v0'''''', v1'''') →
                                                          ∀ (v'' : spt Unit × spt Unit),
                                                            v'' = apply_nummaps_key (option_lookup v0'''''') v0' →
                                                              ∀ (v''' : List Nat),
                                                                v''' = MAP (option_lookup ssa) v2 →
                                                                  ∀ (v'''' : List Nat),
                                                                    v'''' =
                                                                        genlist 0 (fun v22 => (2 : Nat) * (v22 + (1 : Nat)))
                                                                          (LENGTH v''') →
                                                                      ∀ (v''''' : prog),
                                                                        v''''' = Move 1 (ZIP (v'''', v''')) →
                                                                          ∀ (v'''''' : spt Nat),
                                                                            v'''''' = inter v0'''''' v →
                                                                              ∀ (v''''''' : prog × spt Nat × Nat),
                                                                                v''''''' =
                                                                                    list_next_var_rename_move v''''''
                                                                                      (v1'''' + (2 : Nat)) v' →
                                                                                  ∀ (v0' : prog) (v1''' : spt Nat × Nat),
                                                                                    v''''''' = (v0', v1''') →
                                                                                      ∀ (v0'''''' : spt Nat) (v1'''' : Nat),
                                                                                        v1''' = (v0'''''', v1'''') →
                                                                                          ∀ (v : List Nat × spt Nat × Nat),
                                                                                            v =
                                                                                                list_next_var_rename v0''
                                                                                                  v0'''''' v1'''' →
                                                                                              ∀ (v0''''''' : List Nat)
                                                                                                (v1''' : spt Nat × Nat),
                                                                                                v = (v0''''''', v1''') →
                                                                                                  ∀ (v0'''''''' : spt Nat)
                                                                                                    (v1'''' : Nat),
                                                                                                    v1''' =
                                                                                                        (v0'''''''',
                                                                                                          v1'''') →
                                                                                                      ∀
                                                                                                        (v :
                                                                                                          prog ×
                                                                                                            spt Nat × Nat),
                                                                                                        v =
                                                                                                            ssa_cc_trans
                                                                                                              bits v0'''
                                                                                                              v0''''''''
                                                                                                              v1'''' lt →
                                                                                                          ∀ (v0''' : prog)
                                                                                                            (v1''' :
                                                                                                              spt Nat ×
                                                                                                                Nat),
                                                                                                            v =
                                                                                                                (v0''',
                                                                                                                  v1''') →
                                                                                                              ∀
                                                                                                                (v0'''''''' :
                                                                                                                  spt Nat)
                                                                                                                (v1'''' :
                                                                                                                  Nat),
                                                                                                                v1''' =
                                                                                                                    (v0'''''''',
                                                                                                                      v1'''') →
                                                                                                                  ∀
                                                                                                                    (v :
                                                                                                                      List
                                                                                                                        Nat),
                                                                                                                    v =
                                                                                                                        genlist
                                                                                                                          0
                                                                                                                          (fun
                                                                                                                              v40 =>
                                                                                                                            (2 :
                                                                                                                                Nat) *
                                                                                                                              (v40 +
                                                                                                                                (1 :
                                                                                                                                  Nat)))
                                                                                                                          (LENGTH
                                                                                                                            v0'') →
                                                                                                                      ∀
                                                                                                                        (v' :
                                                                                                                          prog),
                                                                                                                        v' =
                                                                                                                            wordLang.Seq
                                                                                                                              v0'
                                                                                                                              (wordLang.Seq
                                                                                                                                (Move
                                                                                                                                  1
                                                                                                                                  (ZIP
                                                                                                                                    (v0''''''',
                                                                                                                                      v)))
                                                                                                                                v0''') →
                                                                                                                          ∀
                                                                                                                            (v0 :
                                                                                                                              Nat ×
                                                                                                                                prog ×
                                                                                                                                  Nat ×
                                                                                                                                    Nat),
                                                                                                                            v3 =
                                                                                                                                some
                                                                                                                                  v0 →
                                                                                                                              ∀
                                                                                                                                (v0'' :
                                                                                                                                  Nat)
                                                                                                                                (v1''' :
                                                                                                                                  prog ×
                                                                                                                                    Nat ×
                                                                                                                                      Nat),
                                                                                                                                v0 =
                                                                                                                                    (v0'',
                                                                                                                                      v1''') →
                                                                                                                                  ∀
                                                                                                                                    (v0''' :
                                                                                                                                      prog)
                                                                                                                                    (v1''''' :
                                                                                                                                      Nat ×
                                                                                                                                        Nat),
                                                                                                                                    v1''' =
                                                                                                                                        (v0''',
                                                                                                                                          v1''''') →
                                                                                                                                      ∀
                                                                                                                                        (v0'''''''
                                                                                                                                          v1'''''' :
                                                                                                                                          Nat),
                                                                                                                                        v1''''' =
                                                                                                                                            (v0''''''',
                                                                                                                                              v1'''''') →
                                                                                                                                          ∀
                                                                                                                                            (v'''''' :
                                                                                                                                              Nat ×
                                                                                                                                                spt
                                                                                                                                                    Nat ×
                                                                                                                                                  Nat),
                                                                                                                                            v'''''' =
                                                                                                                                                next_var_rename
                                                                                                                                                  v0''
                                                                                                                                                  v0''''''
                                                                                                                                                  v1'''' →
                                                                                                                                              ∀
                                                                                                                                                (v0 :
                                                                                                                                                  Nat)
                                                                                                                                                (v1''' :
                                                                                                                                                  spt
                                                                                                                                                      Nat ×
                                                                                                                                                    Nat),
                                                                                                                                                v'''''' =
                                                                                                                                                    (v0,
                                                                                                                                                      v1''') →
                                                                                                                                                  ∀
                                                                                                                                                    (v0'''''' :
                                                                                                                                                      spt
                                                                                                                                                        Nat)
                                                                                                                                                    (v1'''' :
                                                                                                                                                      Nat),
                                                                                                                                                    v1''' =
                                                                                                                                                        (v0'''''',
                                                                                                                                                          v1'''') →
                                                                                                                                                      word_alloc_ssa_cc_trans_pre
                                                                                                                                                        bits
                                                                                                                                                        v0'''
                                                                                                                                                        v0''''''
                                                                                                                                                        v1''''
                                                                                                                                                        lt) →
              (∀ (v0 v1 : prog), v = wordLang.Seq v0 v1 → word_alloc_ssa_cc_trans_pre bits v0 ssa na lt) →
                (∀ (v0 v1 : prog),
                    v = wordLang.Seq v0 v1 →
                      ∀ (v : prog × spt Nat × Nat),
                        v = ssa_cc_trans bits v0 ssa na lt →
                          ∀ (v0 : prog) (v1' : spt Nat × Nat),
                            v = (v0, v1') →
                              ∀ (v0 : spt Nat) (v1'' : Nat),
                                v1' = (v0, v1'') → word_alloc_ssa_cc_trans_pre bits v1 v0 v1'' lt) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                      v = If v0 v1 v2 v3 v4 →
                        ∀ (v : Nat),
                          v = option_lookup ssa v1 →
                            ∀ (v : reg_imm),
                              (v =
                                  match v2 with
                                  | .Reg v6 => Reg (option_lookup ssa v6)
                                  | .Imm v6 => Imm v6) →
                                word_alloc_ssa_cc_trans_pre bits v3 ssa na lt) →
                    (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                        v = If v0 v1 v2 v3 v4 →
                          ∀ (v : Nat),
                            v = option_lookup ssa v1 →
                              ∀ (v : reg_imm),
                                (v =
                                    match v2 with
                                    | .Reg v6 => Reg (option_lookup ssa v6)
                                    | .Imm v6 => Imm v6) →
                                  ∀ (v : prog × spt Nat × Nat),
                                    v = ssa_cc_trans bits v3 ssa na lt →
                                      ∀ (v0 : prog) (v1 : spt Nat × Nat),
                                        v = (v0, v1) →
                                          ∀ (v0' : spt Nat) (v1' : Nat),
                                            v1 = (v0', v1') → word_alloc_ssa_cc_trans_pre bits v4 ssa v1' lt) →
                      (∀ (v0 : spt Unit) (v1 : prog) (v2 : spt Unit),
                          v = Loop v0 v1 v2 →
                            ∀ (v : prog × spt Nat × Nat),
                              v = loop_setup v0 v2 ssa na →
                                ∀ (v0' : prog) (v1' : spt Nat × Nat),
                                  v = (v0', v1') →
                                    ∀ (v0' : spt Nat) (v1'' : Nat),
                                      v1' = (v0', v1'') →
                                        ∀ (v : spt Unit),
                                          v = apply_nummap_key (option_lookup v0') v0 →
                                            ∀ (v : spt Unit),
                                              v = apply_nummap_key (option_lookup v0') v2 →
                                                ∀ (v : spt Nat),
                                                  v = inter v0' v0 →
                                                    word_alloc_ssa_cc_trans_pre bits v1 v v1'' ((v0', v0, v2) :: lt)) →
                        word_alloc_ssa_cc_trans_pre bits v ssa na lt

/- HOL4: ∀bits i. &(2 ** bits) ≠ 0 ⇒ word_simp_int_unsigned_pre bits i -/
inductive word_simp_int_unsigned_pre : Nat → Int → Prop where
  | rule1 : ∀ (bits : Nat) (i : Int), ¬int_of_num ((2 : Nat) ^ bits) = int_of_num 0 → word_simp_int_unsigned_pre bits i

/- HOL4: ∀bits sh i j.
    (∀v. v = Num (int_unsigned bits j) ⇒
         v ≠ 0 ⇒
         ¬(bits ≤ v) ⇒
         ∀v'.
           v' = &(2 ** v) ⇒
           (sh = Lsr ⇒ v' ≠ 0) ∧ (sh = Asr ⇒ v' ≠ 0) ∧ (sh = Ror ⇒ ∀v. v = int_unsigned bits i ⇒ v' ≠ 0)) ⇒
    word_simp_int_sh_pre bits sh i j -/
inductive word_simp_int_sh_pre : Nat → shift → Int → Int → Prop where
  | rule1 : ∀ (bits : Nat) (sh : shift) (i j : Int),
        (∀ (v : Nat),
            v = Num (int_unsigned bits j) →
              ¬v = 0 →
                ¬bits ≤ v →
                  ∀ (v' : Int),
                    v' = int_of_num ((2 : Nat) ^ v) →
                      (sh = Lsr → ¬v' = int_of_num 0) ∧
                        (sh = Asr → ¬v' = int_of_num 0) ∧
                          (sh = Ror → ∀ (v : Int), v = int_unsigned bits i → ¬v' = int_of_num 0)) →
          word_simp_int_sh_pre bits sh i j

/- HOL4: ∀conf w. &(2 ** small_shift_length conf) ≠ 0 ⇒ data_to_word_get_lowerbits_pre conf w -/
inductive data_to_word_get_lowerbits_pre : config → Int → Prop where
  | rule1 : ∀ (conf : config) (w : Int),
        ¬int_of_num ((2 : Nat) ^ small_shift_length conf) = int_of_num 0 → data_to_word_get_lowerbits_pre conf w

/- HOL4: ∀fc v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         (∀v0'. v0 = MustTerminate v0' ⇒ word_alloc_get_heu_pre fc v0' v1) ∧
         (∀v0' v1' v2 v3.
            v0 = Call v0' v1' v2 v3 ⇒
            ∀v0''.
              v0' = SOME v0'' ⇒
              ∀v0' v1''.
                v0'' = (v0',v1'') ⇒
                ∀v0 v1'³'.
                  v1'' = (v0,v1'³') ⇒
                  ∀v0 v1'⁴'.
                    v1'³' = (v0,v1'⁴') ⇒
                    ∀v0' v1'³'.
                      v1'⁴' = (v0',v1'³') ⇒
                      ∀v0' v1''.
                        v1 = (v0',v1'') ⇒
                        ∀v. v = (case v1' of NONE => v1'' | SOME v18 => if v18 = fc then add_call v0' v1'' else v1'') ⇒
                            word_alloc_get_heu_pre fc v0 (v0',v) ∧
                            ∀v'.
                              v' = get_heu fc v0 (v0',v) ⇒
                              ∀v0 v1.
                                v' = (v0,v1) ⇒
                                ∀v0.
                                  v3 = SOME v0 ⇒
                                  ∀v0'' v1.
                                    v0 = (v0'',v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ word_alloc_get_heu_pre fc v0 (v0',v)) ∧
         (∀v0' v1'.
            v0 = Seq v0' v1' ⇒ word_alloc_get_heu_pre fc v0' v1 ∧ word_alloc_get_heu_pre fc v1' (get_heu fc v0' v1)) ∧
         (∀v0' v1' v2 v3 v4.
            v0 = If v0' v1' v2 v3 v4 ⇒
            word_alloc_get_heu_pre fc v3 v1 ∧
            ∀v. v = get_heu fc v3 v1 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ word_alloc_get_heu_pre fc v4 v1) ∧
         ∀v0' v1' v2. v0 = Loop v0' v1' v2 ⇒ word_alloc_get_heu_pre fc v1' v1) ⇒
    word_alloc_get_heu_pre fc v0 v -/
inductive word_alloc_get_heu_pre : Nat → prog → spt (Nat × Nat × Nat × Nat × Nat) × spt Unit → Prop where
  | rule1 : ∀ (fc : Nat) (v0 : prog) (v : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
        (∀ (v' : prog × spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
            v' = (v0, v) →
              ∀ (v0 : prog) (v1 : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                v' = (v0, v1) → ∀ (v0' : prog), v0 = MustTerminate v0' → word_alloc_get_heu_pre fc v0' v1) →
          (∀ (v' : prog × spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
              v' = (v0, v) →
                ∀ (v0 : prog) (v1 : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                  v' = (v0, v1) →
                    ∀ (v0' : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1' : Option Nat)
                      (v2 : List Nat) (v3 : Option (Nat × prog × Nat × Nat)),
                      v0 = Call v0' v1' v2 v3 →
                        ∀ (v0'' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                          v0' = some v0'' →
                            ∀ (v0' : List Nat) (v1'' : (spt Unit × spt Unit) × prog × Nat × Nat),
                              v0'' = (v0', v1'') →
                                ∀ (v0 : spt Unit × spt Unit) (v1''' : prog × Nat × Nat),
                                  v1'' = (v0, v1''') →
                                    ∀ (v0 : prog) (v1'''' : Nat × Nat),
                                      v1''' = (v0, v1'''') →
                                        ∀ (v0' v1''' : Nat),
                                          v1'''' = (v0', v1''') →
                                            ∀ (v0' : spt (Nat × Nat × Nat × Nat × Nat)) (v1'' : spt Unit),
                                              v1 = (v0', v1'') →
                                                ∀ (v : spt Unit),
                                                  (v =
                                                      match v1' with
                                                      | none => v1''
                                                      | some v18 => if v18 = fc then add_call v0' v1'' else v1'') →
                                                    word_alloc_get_heu_pre fc v0 (v0', v)) →
            (∀ (v' : prog × spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                v' = (v0, v) →
                  ∀ (v0 : prog) (v1 : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                    v' = (v0, v1) →
                      ∀ (v0' : Option (List Nat × (spt Unit × spt Unit) × prog × Nat × Nat)) (v1' : Option Nat)
                        (v2 : List Nat) (v3 : Option (Nat × prog × Nat × Nat)),
                        v0 = Call v0' v1' v2 v3 →
                          ∀ (v0'' : List Nat × (spt Unit × spt Unit) × prog × Nat × Nat),
                            v0' = some v0'' →
                              ∀ (v0' : List Nat) (v1'' : (spt Unit × spt Unit) × prog × Nat × Nat),
                                v0'' = (v0', v1'') →
                                  ∀ (v0 : spt Unit × spt Unit) (v1''' : prog × Nat × Nat),
                                    v1'' = (v0, v1''') →
                                      ∀ (v0 : prog) (v1'''' : Nat × Nat),
                                        v1''' = (v0, v1'''') →
                                          ∀ (v0' v1''' : Nat),
                                            v1'''' = (v0', v1''') →
                                              ∀ (v0' : spt (Nat × Nat × Nat × Nat × Nat)) (v1'' : spt Unit),
                                                v1 = (v0', v1'') →
                                                  ∀ (v : spt Unit),
                                                    (v =
                                                        match v1' with
                                                        | none => v1''
                                                        | some v18 => if v18 = fc then add_call v0' v1'' else v1'') →
                                                      ∀ (v' : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                                                        v' = get_heu fc v0 (v0', v) →
                                                          ∀ (v0 : spt (Nat × Nat × Nat × Nat × Nat)) (v1 : spt Unit),
                                                            v' = (v0, v1) →
                                                              ∀ (v0 : Nat × prog × Nat × Nat),
                                                                v3 = some v0 →
                                                                  ∀ (v0'' : Nat) (v1 : prog × Nat × Nat),
                                                                    v0 = (v0'', v1) →
                                                                      ∀ (v0 : prog) (v1' : Nat × Nat),
                                                                        v1 = (v0, v1') →
                                                                          word_alloc_get_heu_pre fc v0 (v0', v)) →
              (∀ (v' : prog × spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                  v' = (v0, v) →
                    ∀ (v0 : prog) (v1 : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                      v' = (v0, v1) → ∀ (v0' v1' : prog), v0 = wordLang.Seq v0' v1' → word_alloc_get_heu_pre fc v0' v1) →
                (∀ (v' : prog × spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                    v' = (v0, v) →
                      ∀ (v0 : prog) (v1 : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                        v' = (v0, v1) →
                          ∀ (v0' v1' : prog),
                            v0 = wordLang.Seq v0' v1' → word_alloc_get_heu_pre fc v1' (get_heu fc v0' v1)) →
                  (∀ (v' : prog × spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                      v' = (v0, v) →
                        ∀ (v0 : prog) (v1 : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                          v' = (v0, v1) →
                            ∀ (v0' : cmp) (v1' : Nat) (v2 : reg_imm) (v3 v4 : prog),
                              v0 = If v0' v1' v2 v3 v4 → word_alloc_get_heu_pre fc v3 v1) →
                    (∀ (v' : prog × spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                        v' = (v0, v) →
                          ∀ (v0 : prog) (v1 : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                            v' = (v0, v1) →
                              ∀ (v0' : cmp) (v1' : Nat) (v2 : reg_imm) (v3 v4 : prog),
                                v0 = If v0' v1' v2 v3 v4 →
                                  ∀ (v : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                                    v = get_heu fc v3 v1 →
                                      ∀ (v0 : spt (Nat × Nat × Nat × Nat × Nat)) (v1' : spt Unit),
                                        v = (v0, v1') → word_alloc_get_heu_pre fc v4 v1) →
                      (∀ (v' : prog × spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                          v' = (v0, v) →
                            ∀ (v0 : prog) (v1 : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit),
                              v' = (v0, v1) →
                                ∀ (v0' : spt Unit) (v1' : prog) (v2 : spt Unit),
                                  v0 = Loop v0' v1' v2 → word_alloc_get_heu_pre fc v1' v1) →
                        word_alloc_get_heu_pre fc v0 v

/- HOL4: ∀bits ws ws_len.
    (¬(ws_len < bits − 1) ∧ ¬(bits ≤ 1) ⇒
     ∀v. v = TAKE (bits − 1) ws ⇒
         ∀v. v = DROP (bits − 1) ws ⇒ word_to_stack_const_words_to_bitmap_pre bits v (ws_len − (bits − 1))) ⇒
    word_to_stack_const_words_to_bitmap_pre bits ws ws_len -/
inductive word_to_stack_const_words_to_bitmap_pre : Nat → List (Prop × Int) → Nat → Prop where
  | rule1 : ∀ (bits : Nat) (ws : List (Prop × Int)) (ws_len : Nat),
        (¬ws_len < bits - (1 : Nat) ∧ ¬bits ≤ 1 →
            ∀ (v : List (Prop × Int)),
              v = TAKE (bits - (1 : Nat)) ws →
                ∀ (v : List (Prop × Int)),
                  v = DROP (bits - (1 : Nat)) ws →
                    word_to_stack_const_words_to_bitmap_pre bits v (ws_len - (bits - (1 : Nat)))) →
          word_to_stack_const_words_to_bitmap_pre bits ws ws_len

/- HOL4: ∀n. (n ≠ 0 ⇒ multiword_n2mw_pre' (n DIV 18446744073709551616)) ⇒ multiword_n2mw_pre' n -/
inductive multiword_n2mw_pre' : Nat → Prop where
  | rule1 : ∀ (n : Nat), (¬n = 0 → multiword_n2mw_pre' (n / (18446744073709551616 : Nat))) → multiword_n2mw_pre' n

/- HOL4: ∀n. (n ≠ 0 ⇒ multiword_n2mw_pre (n DIV 4294967296)) ⇒ multiword_n2mw_pre n -/
inductive multiword_n2mw_pre : Nat → Prop where
  | rule1 : ∀ (n : Nat), (¬n = 0 → multiword_n2mw_pre (n / (4294967296 : Nat))) → multiword_n2mw_pre n

/- HOL4: ∀v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀v0' v1'.
           v0 = (v0',v1') ⇒
           (v0' = [] ⇒ ∀v0 v1''. v1 = (v0,v1'') ⇒ ∀v0' v1'³'. v0 = v0'::v1'³' ⇒ bits_xor_pre ([],v1') (v1'³',v1'')) ∧
           ∀v0'' v1''.
             v0' = v0''::v1'' ⇒
             ∀v0 v1'³'.
               v1 = (v0,v1'³') ⇒
               (v0 = [] ⇒ bits_xor_pre (v1'',v1') ([],v1'³')) ∧
               ∀v0' v1'⁴'. v0 = v0'::v1'⁴' ⇒ bits_xor_pre (v1'',v1') (v1'⁴',v1'³')) ⇒
    bits_xor_pre v0 v -/
inductive bits_xor_pre : List Prop × Prop → List Prop × Prop → Prop where
  | rule1 : ∀ (v0 v : List Prop × Prop),
        (∀ (v' : (List Prop × Prop) × List Prop × Prop),
            v' = (v0, v) →
              ∀ (v0 v1 : List Prop × Prop),
                v' = (v0, v1) →
                  ∀ (v0' : List Prop) (v1' : Prop),
                    v0 = (v0', v1') →
                      v0' = [] →
                        ∀ (v0 : List Prop) (v1'' : Prop),
                          v1 = (v0, v1'') →
                            ∀ (v0' : Prop) (v1''' : List Prop), v0 = v0' :: v1''' → bits_xor_pre ([], v1') (v1''', v1'')) →
          (∀ (v' : (List Prop × Prop) × List Prop × Prop),
              v' = (v0, v) →
                ∀ (v0 v1 : List Prop × Prop),
                  v' = (v0, v1) →
                    ∀ (v0' : List Prop) (v1' : Prop),
                      v0 = (v0', v1') →
                        ∀ (v0'' : Prop) (v1'' : List Prop),
                          v0' = v0'' :: v1'' →
                            ∀ (v0 : List Prop) (v1''' : Prop),
                              v1 = (v0, v1''') → v0 = [] → bits_xor_pre (v1'', v1') ([], v1''')) →
            (∀ (v' : (List Prop × Prop) × List Prop × Prop),
                v' = (v0, v) →
                  ∀ (v0 v1 : List Prop × Prop),
                    v' = (v0, v1) →
                      ∀ (v0' : List Prop) (v1' : Prop),
                        v0 = (v0', v1') →
                          ∀ (v0'' : Prop) (v1'' : List Prop),
                            v0' = v0'' :: v1'' →
                              ∀ (v0 : List Prop) (v1''' : Prop),
                                v1 = (v0, v1''') →
                                  ∀ (v0' : Prop) (v1'''' : List Prop),
                                    v0 = v0' :: v1'''' → bits_xor_pre (v1'', v1') (v1'''', v1''')) →
              bits_xor_pre v0 v

/- HOL4: ∀v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀v0' v1'.
           v0 = (v0',v1') ⇒
           (v0' = [] ⇒ ∀v0 v1''. v1 = (v0,v1'') ⇒ ∀v0' v1'³'. v0 = v0'::v1'³' ⇒ bits_or_pre ([],v1') (v1'³',v1'')) ∧
           ∀v0'' v1''.
             v0' = v0''::v1'' ⇒
             ∀v0 v1'³'.
               v1 = (v0,v1'³') ⇒
               (v0 = [] ⇒ bits_or_pre (v1'',v1') ([],v1'³')) ∧
               ∀v0' v1'⁴'. v0 = v0'::v1'⁴' ⇒ bits_or_pre (v1'',v1') (v1'⁴',v1'³')) ⇒
    bits_or_pre v0 v -/
inductive bits_or_pre : List Prop × Prop → List Prop × Prop → Prop where
  | rule1 : ∀ (v0 v : List Prop × Prop),
        (∀ (v' : (List Prop × Prop) × List Prop × Prop),
            v' = (v0, v) →
              ∀ (v0 v1 : List Prop × Prop),
                v' = (v0, v1) →
                  ∀ (v0' : List Prop) (v1' : Prop),
                    v0 = (v0', v1') →
                      v0' = [] →
                        ∀ (v0 : List Prop) (v1'' : Prop),
                          v1 = (v0, v1'') →
                            ∀ (v0' : Prop) (v1''' : List Prop), v0 = v0' :: v1''' → bits_or_pre ([], v1') (v1''', v1'')) →
          (∀ (v' : (List Prop × Prop) × List Prop × Prop),
              v' = (v0, v) →
                ∀ (v0 v1 : List Prop × Prop),
                  v' = (v0, v1) →
                    ∀ (v0' : List Prop) (v1' : Prop),
                      v0 = (v0', v1') →
                        ∀ (v0'' : Prop) (v1'' : List Prop),
                          v0' = v0'' :: v1'' →
                            ∀ (v0 : List Prop) (v1''' : Prop),
                              v1 = (v0, v1''') → v0 = [] → bits_or_pre (v1'', v1') ([], v1''')) →
            (∀ (v' : (List Prop × Prop) × List Prop × Prop),
                v' = (v0, v) →
                  ∀ (v0 v1 : List Prop × Prop),
                    v' = (v0, v1) →
                      ∀ (v0' : List Prop) (v1' : Prop),
                        v0 = (v0', v1') →
                          ∀ (v0'' : Prop) (v1'' : List Prop),
                            v0' = v0'' :: v1'' →
                              ∀ (v0 : List Prop) (v1''' : Prop),
                                v1 = (v0, v1''') →
                                  ∀ (v0' : Prop) (v1'''' : List Prop),
                                    v0 = v0' :: v1'''' → bits_or_pre (v1'', v1') (v1'''', v1''')) →
              bits_or_pre v0 v

/- HOL4: ∀v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀v0' v1'.
           v0 = (v0',v1') ⇒
           (v0' = [] ⇒ ∀v0 v1''. v1 = (v0,v1'') ⇒ ∀v0' v1'³'. v0 = v0'::v1'³' ⇒ bits_and_pre ([],v1') (v1'³',v1'')) ∧
           ∀v0'' v1''.
             v0' = v0''::v1'' ⇒
             ∀v0 v1'³'.
               v1 = (v0,v1'³') ⇒
               (v0 = [] ⇒ bits_and_pre (v1'',v1') ([],v1'³')) ∧
               ∀v0' v1'⁴'. v0 = v0'::v1'⁴' ⇒ bits_and_pre (v1'',v1') (v1'⁴',v1'³')) ⇒
    bits_and_pre v0 v -/
inductive bits_and_pre : List Prop × Prop → List Prop × Prop → Prop where
  | rule1 : ∀ (v0 v : List Prop × Prop),
        (∀ (v' : (List Prop × Prop) × List Prop × Prop),
            v' = (v0, v) →
              ∀ (v0 v1 : List Prop × Prop),
                v' = (v0, v1) →
                  ∀ (v0' : List Prop) (v1' : Prop),
                    v0 = (v0', v1') →
                      v0' = [] →
                        ∀ (v0 : List Prop) (v1'' : Prop),
                          v1 = (v0, v1'') →
                            ∀ (v0' : Prop) (v1''' : List Prop), v0 = v0' :: v1''' → bits_and_pre ([], v1') (v1''', v1'')) →
          (∀ (v' : (List Prop × Prop) × List Prop × Prop),
              v' = (v0, v) →
                ∀ (v0 v1 : List Prop × Prop),
                  v' = (v0, v1) →
                    ∀ (v0' : List Prop) (v1' : Prop),
                      v0 = (v0', v1') →
                        ∀ (v0'' : Prop) (v1'' : List Prop),
                          v0' = v0'' :: v1'' →
                            ∀ (v0 : List Prop) (v1''' : Prop),
                              v1 = (v0, v1''') → v0 = [] → bits_and_pre (v1'', v1') ([], v1''')) →
            (∀ (v' : (List Prop × Prop) × List Prop × Prop),
                v' = (v0, v) →
                  ∀ (v0 v1 : List Prop × Prop),
                    v' = (v0, v1) →
                      ∀ (v0' : List Prop) (v1' : Prop),
                        v0 = (v0', v1') →
                          ∀ (v0'' : Prop) (v1'' : List Prop),
                            v0' = v0'' :: v1'' →
                              ∀ (v0 : List Prop) (v1''' : Prop),
                                v1 = (v0, v1''') →
                                  ∀ (v0' : Prop) (v1'''' : List Prop),
                                    v0 = v0' :: v1'''' → bits_and_pre (v1'', v1') (v1'''', v1''')) →
              bits_and_pre v0 v

end backend_word_cv

namespace backend_word_cv
open HOL
open asm (binop cmp reg_imm)
open ast (shift)
open backend_cv (adjust_vars)
open data_to_word (adjust_sets config)
open labLang (Lab LabAsm Label LocValue asm_with_lab lab line)
open misc (app_list)
open sptree (delete filter_v inter lookup)
open stack_to_lab (compile_jump flatten)
open wordLang (Load MustTerminate Op Shift Skip exp)
open word_simp (all_names const_fp_exp const_fp_if_args const_fp_loop get_var_imm_cs int_cmp is_gc_const)

/- HOL4: ∀t p n m conts breaks.
    (∀v0 v1 v2.
       p = Call v0 v1 v2 ⇒
       ∀v0'.
         v0 = SOME v0' ⇒
         ∀v0'' v1'.
           v0' = (v0'',v1') ⇒
           ∀v0' v1''.
             v1' = (v0',v1'') ⇒
             ∀v0'³' v1'³'.
               v1'' = (v0'³',v1'³') ⇒
               stack_to_lab_flatten_pre F v0'' n m conts breaks ∧
               ∀v. v = flatten F v0'' n m conts breaks ⇒
                   ∀v0 v1''.
                     v = (v0,v1'') ⇒
                     ∀v0'⁴' v1'⁴'.
                       v1'' = (v0'⁴',v1'⁴') ⇒
                       ∀v. v =
                           Append
                             (List
                                [LabAsm (LocValue v0' (Lab v0'³' v1'³')) 0 [] 0; compile_jump v1; Label v0'³' v1'³' 0])
                             v0 ⇒
                           ∀v0.
                             v2 = SOME v0 ⇒
                             ∀v0' v1.
                               v0 = (v0',v1) ⇒
                               ∀v0'' v1'. v1 = (v0'',v1') ⇒ stack_to_lab_flatten_pre F v0' n v1'⁴' conts breaks) ∧
    (∀v0 v1.
       p = Seq v0 v1 ⇒
       stack_to_lab_flatten_pre F v0 n m conts breaks ∧
       ∀v. v = flatten F v0 n m conts breaks ⇒
           ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ stack_to_lab_flatten_pre F v1 n v1'' conts breaks) ∧
    (∀v0 v1 v2 v3 v4.
       p = If v0 v1 v2 v3 v4 ⇒
       stack_to_lab_flatten_pre F v3 n m conts breaks ∧
       ∀v. v = flatten F v3 n m conts breaks ⇒
           ∀v0 v1. v = (v0,v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ stack_to_lab_flatten_pre F v4 n v1' conts breaks) ∧
    (∀v0. p = Loop v0 ⇒ ∀v. v = m ⇒ ∀v'. v' = m + 1 ⇒ stack_to_lab_flatten_pre F v0 n (m + 2) (v::conts) (v'::breaks)) ⇒
    stack_to_lab_flatten_pre t p n m conts breaks -/
inductive stack_to_lab_flatten_pre : Prop → stackLang.prog → Nat → Nat → List Nat → List Nat → Prop where
  | rule1 : ∀ (t : Prop) (p : stackLang.prog) (n m : Nat) (conts breaks : List Nat),
        (∀ (v0 : Option (stackLang.prog × Nat × Nat × Nat)) (v1 : Nat ⊕ Nat) (v2 : Option (stackLang.prog × Nat × Nat)),
            p = stackLang.Call v0 v1 v2 →
              ∀ (v0' : stackLang.prog × Nat × Nat × Nat),
                v0 = some v0' →
                  ∀ (v0'' : stackLang.prog) (v1' : Nat × Nat × Nat),
                    v0' = (v0'', v1') →
                      ∀ (v0' : Nat) (v1'' : Nat × Nat),
                        v1' = (v0', v1'') →
                          ∀ (v0''' v1''' : Nat),
                            v1'' = (v0''', v1''') → stack_to_lab_flatten_pre False v0'' n m conts breaks) →
          (∀ (v0 : Option (stackLang.prog × Nat × Nat × Nat)) (v1 : Nat ⊕ Nat) (v2 : Option (stackLang.prog × Nat × Nat)),
              p = stackLang.Call v0 v1 v2 →
                ∀ (v0' : stackLang.prog × Nat × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0'' : stackLang.prog) (v1' : Nat × Nat × Nat),
                      v0' = (v0'', v1') →
                        ∀ (v0' : Nat) (v1'' : Nat × Nat),
                          v1' = (v0', v1'') →
                            ∀ (v0''' v1''' : Nat),
                              v1'' = (v0''', v1''') →
                                ∀ (v : app_list line × Prop × Nat),
                                  v = flatten False v0'' n m conts breaks →
                                    ∀ (v0 : app_list line) (v1'' : Prop × Nat),
                                      v = (v0, v1'') →
                                        ∀ (v0'''' : Prop) (v1'''' : Nat),
                                          v1'' = (v0'''', v1'''') →
                                            ∀ (v : app_list line),
                                              v =
                                                  app_list.Append
                                                    (app_list.List
                                                      [LabAsm (LocValue v0' (Lab v0''' v1''')) (int_of_num 0) [] 0,
                                                        compile_jump v1, Label v0''' v1''' 0])
                                                    v0 →
                                                ∀ (v0 : stackLang.prog × Nat × Nat),
                                                  v2 = some v0 →
                                                    ∀ (v0' : stackLang.prog) (v1 : Nat × Nat),
                                                      v0 = (v0', v1) →
                                                        ∀ (v0'' v1' : Nat),
                                                          v1 = (v0'', v1') →
                                                            stack_to_lab_flatten_pre False v0' n v1'''' conts breaks) →
            (∀ (v0 v1 : stackLang.prog), p = stackLang.Seq v0 v1 → stack_to_lab_flatten_pre False v0 n m conts breaks) →
              (∀ (v0 v1 : stackLang.prog),
                  p = stackLang.Seq v0 v1 →
                    ∀ (v : app_list line × Prop × Nat),
                      v = flatten False v0 n m conts breaks →
                        ∀ (v0 : app_list line) (v1' : Prop × Nat),
                          v = (v0, v1') →
                            ∀ (v0 : Prop) (v1'' : Nat),
                              v1' = (v0, v1'') → stack_to_lab_flatten_pre False v1 n v1'' conts breaks) →
                (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : stackLang.prog),
                    p = stackLang.If v0 v1 v2 v3 v4 → stack_to_lab_flatten_pre False v3 n m conts breaks) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : stackLang.prog),
                      p = stackLang.If v0 v1 v2 v3 v4 →
                        ∀ (v : app_list line × Prop × Nat),
                          v = flatten False v3 n m conts breaks →
                            ∀ (v0 : app_list line) (v1 : Prop × Nat),
                              v = (v0, v1) →
                                ∀ (v0 : Prop) (v1' : Nat),
                                  v1 = (v0, v1') → stack_to_lab_flatten_pre False v4 n v1' conts breaks) →
                    (∀ (v0 : stackLang.prog),
                        p = stackLang.Loop v0 →
                          ∀ (v : Nat),
                            v = m →
                              ∀ (v' : Nat),
                                v' = m + (1 : Nat) →
                                  stack_to_lab_flatten_pre False v0 n (m + (2 : Nat)) (v :: conts) (v' :: breaks)) →
                      stack_to_lab_flatten_pre t p n m conts breaks

/- HOL4: ∀n m p.
    (∀v0 v1 v2.
       p = Call v0 v1 v2 ⇒
       ∀v0'.
         v0 = SOME v0' ⇒
         ∀v0'' v1.
           v0' = (v0'',v1) ⇒
           ∀v0' v1'.
             v1 = (v0',v1') ⇒
             ∀v0' v1.
               v1' = (v0',v1) ⇒
               stack_alloc_comp_pre n m v0'' ∧
               ∀v. v = comp n m v0'' ⇒
                   ∀v0 v1.
                     v = (v0,v1) ⇒
                     ∀v0.
                       v2 = SOME v0 ⇒
                       ∀v0' v1'. v0 = (v0',v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ stack_alloc_comp_pre n v1 v0') ∧
    (∀v0 v1.
       p = Seq v0 v1 ⇒
       stack_alloc_comp_pre n m v0 ∧ ∀v. v = comp n m v0 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ stack_alloc_comp_pre n v1' v1) ∧
    (∀v0 v1 v2 v3 v4.
       p = If v0 v1 v2 v3 v4 ⇒
       stack_alloc_comp_pre n m v3 ∧ ∀v. v = comp n m v3 ⇒ ∀v0 v1. v = (v0,v1) ⇒ stack_alloc_comp_pre n v1 v4) ∧
    (∀v0. p = Loop v0 ⇒ stack_alloc_comp_pre n m v0) ⇒
    stack_alloc_comp_pre n m p -/
inductive stack_alloc_comp_pre : Nat → Nat → stackLang.prog → Prop where
  | rule1 : ∀ (n m : Nat) (p : stackLang.prog),
        (∀ (v0 : Option (stackLang.prog × Nat × Nat × Nat)) (v1 : Nat ⊕ Nat) (v2 : Option (stackLang.prog × Nat × Nat)),
            p = stackLang.Call v0 v1 v2 →
              ∀ (v0' : stackLang.prog × Nat × Nat × Nat),
                v0 = some v0' →
                  ∀ (v0'' : stackLang.prog) (v1 : Nat × Nat × Nat),
                    v0' = (v0'', v1) →
                      ∀ (v0' : Nat) (v1' : Nat × Nat),
                        v1 = (v0', v1') → ∀ (v0' v1 : Nat), v1' = (v0', v1) → stack_alloc_comp_pre n m v0'') →
          (∀ (v0 : Option (stackLang.prog × Nat × Nat × Nat)) (v1 : Nat ⊕ Nat) (v2 : Option (stackLang.prog × Nat × Nat)),
              p = stackLang.Call v0 v1 v2 →
                ∀ (v0' : stackLang.prog × Nat × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0'' : stackLang.prog) (v1 : Nat × Nat × Nat),
                      v0' = (v0'', v1) →
                        ∀ (v0' : Nat) (v1' : Nat × Nat),
                          v1 = (v0', v1') →
                            ∀ (v0' v1 : Nat),
                              v1' = (v0', v1) →
                                ∀ (v : stackLang.prog × Nat),
                                  v = stack_alloc.comp n m v0'' →
                                    ∀ (v0 : stackLang.prog) (v1 : Nat),
                                      v = (v0, v1) →
                                        ∀ (v0 : stackLang.prog × Nat × Nat),
                                          v2 = some v0 →
                                            ∀ (v0' : stackLang.prog) (v1' : Nat × Nat),
                                              v0 = (v0', v1') →
                                                ∀ (v0 v1'' : Nat), v1' = (v0, v1'') → stack_alloc_comp_pre n v1 v0') →
            (∀ (v0 v1 : stackLang.prog), p = stackLang.Seq v0 v1 → stack_alloc_comp_pre n m v0) →
              (∀ (v0 v1 : stackLang.prog),
                  p = stackLang.Seq v0 v1 →
                    ∀ (v : stackLang.prog × Nat),
                      v = stack_alloc.comp n m v0 →
                        ∀ (v0 : stackLang.prog) (v1' : Nat), v = (v0, v1') → stack_alloc_comp_pre n v1' v1) →
                (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : stackLang.prog),
                    p = stackLang.If v0 v1 v2 v3 v4 → stack_alloc_comp_pre n m v3) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : stackLang.prog),
                      p = stackLang.If v0 v1 v2 v3 v4 →
                        ∀ (v : stackLang.prog × Nat),
                          v = stack_alloc.comp n m v3 →
                            ∀ (v0 : stackLang.prog) (v1 : Nat), v = (v0, v1) → stack_alloc_comp_pre n v1 v4) →
                    (∀ (v0 : stackLang.prog), p = stackLang.Loop v0 → stack_alloc_comp_pre n m v0) →
                      stack_alloc_comp_pre n m p

/- HOL4: (∀t v.
     (∀v0. v = Load v0 ⇒ word_alloc_ssa_cc_trans_exp_pre t v0) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ backend_cv_ssa_cc_trans_exp_list_pre t v1) ∧
     (∀v0 v1 v2. v = Shift v0 v1 v2 ⇒ word_alloc_ssa_cc_trans_exp_pre t v1 ∧ word_alloc_ssa_cc_trans_exp_pre t v2) ⇒
     word_alloc_ssa_cc_trans_exp_pre t v) ∧
  ∀t v.
    (∀v0 v1. v = v0::v1 ⇒ word_alloc_ssa_cc_trans_exp_pre t v0 ∧ backend_cv_ssa_cc_trans_exp_list_pre t v1) ⇒
    backend_cv_ssa_cc_trans_exp_list_pre t v -/
mutual
inductive word_alloc_ssa_cc_trans_exp_pre : spt Nat → exp → Prop where
  | rule1 : ∀ (t : spt Nat) (v : exp),
        (∀ (v0 : exp), v = Load v0 → word_alloc_ssa_cc_trans_exp_pre t v0) →
          (∀ (v0 : binop) (v1 : List exp), v = Op v0 v1 → backend_cv_ssa_cc_trans_exp_list_pre t v1) →
            (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_alloc_ssa_cc_trans_exp_pre t v1) →
              (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_alloc_ssa_cc_trans_exp_pre t v2) →
                word_alloc_ssa_cc_trans_exp_pre t v
inductive backend_cv_ssa_cc_trans_exp_list_pre : spt Nat → List exp → Prop where
  | rule2 : ∀ (t : spt Nat) (v : List exp),
        (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → word_alloc_ssa_cc_trans_exp_pre t v0) →
          (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → backend_cv_ssa_cc_trans_exp_list_pre t v1) →
            backend_cv_ssa_cc_trans_exp_list_pre t v
end

/- HOL4: (∀bits v cs.
     (∀v0 v1. v = Op v0 v1 ⇒ backend_cv_const_fp_exp_list_pre bits v1 cs) ∧
     (∀v0 v1 v2.
        v = Shift v0 v1 v2 ⇒
        word_simp_const_fp_exp_pre bits v1 cs ∧ ∀v. v = const_fp_exp bits v1 cs ⇒ word_simp_const_fp_exp_pre bits v2 cs) ⇒
     word_simp_const_fp_exp_pre bits v cs) ∧
  ∀bits v cs.
    (∀v0 v1. v = v0::v1 ⇒ word_simp_const_fp_exp_pre bits v0 cs ∧ backend_cv_const_fp_exp_list_pre bits v1 cs) ⇒
    backend_cv_const_fp_exp_list_pre bits v cs -/
mutual
inductive word_simp_const_fp_exp_pre : Nat → exp → spt Int → Prop where
  | rule1 : ∀ (bits : Nat) (v : exp) (cs : spt Int),
        (∀ (v0 : binop) (v1 : List exp), v = Op v0 v1 → backend_cv_const_fp_exp_list_pre bits v1 cs) →
          (∀ (v0 : shift) (v1 v2 : exp), v = Shift v0 v1 v2 → word_simp_const_fp_exp_pre bits v1 cs) →
            (∀ (v0 : shift) (v1 v2 : exp),
                v = Shift v0 v1 v2 → ∀ (v : exp), v = const_fp_exp bits v1 cs → word_simp_const_fp_exp_pre bits v2 cs) →
              word_simp_const_fp_exp_pre bits v cs
inductive backend_cv_const_fp_exp_list_pre : Nat → List exp → spt Int → Prop where
  | rule2 : ∀ (bits : Nat) (v : List exp) (cs : spt Int),
        (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → word_simp_const_fp_exp_pre bits v0 cs) →
          (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → backend_cv_const_fp_exp_list_pre bits v1 cs) →
            backend_cv_const_fp_exp_list_pre bits v cs
end

/- HOL4: ∀bits v cs.
    (∀v0. v = MustTerminate v0 ⇒ word_simp_const_fp_loop_pre bits v0 cs) ∧
    (∀v0 v1 v2 v3.
       v = Call v0 v1 v2 v3 ⇒
       ∀v0'.
         v0 = SOME v0' ⇒
         ∀v0 v1.
           v0' = (v0,v1) ⇒
           ∀v0' v1'.
             v1 = (v0',v1') ⇒
             ∀v0'' v1.
               v1' = (v0'',v1) ⇒
               ∀v0'³' v1'.
                 v1 = (v0'³',v1') ⇒
                 v3 = NONE ⇒
                 ∀v. v = FOLDR delete (filter_v is_gc_const (inter cs (all_names v0'))) v0 ⇒
                     word_simp_const_fp_loop_pre bits v0'' v) ∧
    (∀v0 v1.
       v = Seq v0 v1 ⇒
       word_simp_const_fp_loop_pre bits v0 cs ∧
       ∀v. v = const_fp_loop bits v0 cs ⇒ ∀v0 v1'. v = (v0,v1') ⇒ word_simp_const_fp_loop_pre bits v1 v1') ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒
       ∀v. v = (lookup v1 cs,get_var_imm_cs v2 cs) ⇒
           ∀v0' v1'.
             v = (v0',v1') ⇒
             (v0' = NONE ⇒
              ∀v. v = const_fp_if_args v0 v1 v2 cs ⇒
                  ∀v0 v1.
                    v = (v0,v1) ⇒
                    word_simp_const_fp_loop_pre bits v3 cs ∧
                    ∀v. v = const_fp_loop bits v3 cs ⇒ ∀v0 v1. v = (v0,v1) ⇒ word_simp_const_fp_loop_pre bits v4 cs) ∧
             ∀v0''.
               v0' = SOME v0'' ⇒
               (v1' = NONE ⇒
                ∀v. v = const_fp_if_args v0 v1 v2 cs ⇒
                    ∀v0 v1.
                      v = (v0,v1) ⇒
                      word_simp_const_fp_loop_pre bits v3 cs ∧
                      ∀v. v = const_fp_loop bits v3 cs ⇒ ∀v0 v1. v = (v0,v1) ⇒ word_simp_const_fp_loop_pre bits v4 cs) ∧
               ∀v0'³'.
                 v1' = SOME v0'³' ⇒
                 (int_cmp bits v0 v0'' v0'³' ⇒ word_simp_const_fp_loop_pre bits v3 cs) ∧
                 (¬int_cmp bits v0 v0'' v0'³' ⇒ word_simp_const_fp_loop_pre bits v4 cs)) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ word_simp_const_fp_loop_pre bits v1 LN) ⇒
    word_simp_const_fp_loop_pre bits v cs -/
inductive word_simp_const_fp_loop_pre : Nat → wordLang.prog → spt Int → Prop where
  | rule1 : ∀ (bits : Nat) (v : wordLang.prog) (cs : spt Int),
        (∀ (v0 : wordLang.prog), v = MustTerminate v0 → word_simp_const_fp_loop_pre bits v0 cs) →
          (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
              (v3 : Option (Nat × wordLang.prog × Nat × Nat)),
              v = wordLang.Call v0 v1 v2 v3 →
                ∀ (v0' : List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0 : List Nat) (v1 : (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                      v0' = (v0, v1) →
                        ∀ (v0' : spt Unit × spt Unit) (v1' : wordLang.prog × Nat × Nat),
                          v1 = (v0', v1') →
                            ∀ (v0'' : wordLang.prog) (v1 : Nat × Nat),
                              v1' = (v0'', v1) →
                                ∀ (v0''' v1' : Nat),
                                  v1 = (v0''', v1') →
                                    v3 = none →
                                      ∀ (v : spt Int),
                                        v = FOLDR delete (filter_v is_gc_const (inter cs (all_names v0'))) v0 →
                                          word_simp_const_fp_loop_pre bits v0'' v) →
            (∀ (v0 v1 : wordLang.prog), v = wordLang.Seq v0 v1 → word_simp_const_fp_loop_pre bits v0 cs) →
              (∀ (v0 v1 : wordLang.prog),
                  v = wordLang.Seq v0 v1 →
                    ∀ (v : wordLang.prog × spt Int),
                      v = const_fp_loop bits v0 cs →
                        ∀ (v0 : wordLang.prog) (v1' : spt Int), v = (v0, v1') → word_simp_const_fp_loop_pre bits v1 v1') →
                (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                    v = wordLang.If v0 v1 v2 v3 v4 →
                      ∀ (v : Option Int × Option Int),
                        v = (lookup v1 cs, get_var_imm_cs v2 cs) →
                          ∀ (v0' v1' : Option Int),
                            v = (v0', v1') →
                              v0' = none →
                                ∀ (v : Nat × reg_imm),
                                  v = const_fp_if_args v0 v1 v2 cs →
                                    ∀ (v0 : Nat) (v1 : reg_imm), v = (v0, v1) → word_simp_const_fp_loop_pre bits v3 cs) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                      v = wordLang.If v0 v1 v2 v3 v4 →
                        ∀ (v : Option Int × Option Int),
                          v = (lookup v1 cs, get_var_imm_cs v2 cs) →
                            ∀ (v0' v1' : Option Int),
                              v = (v0', v1') →
                                v0' = none →
                                  ∀ (v : Nat × reg_imm),
                                    v = const_fp_if_args v0 v1 v2 cs →
                                      ∀ (v0 : Nat) (v1 : reg_imm),
                                        v = (v0, v1) →
                                          ∀ (v : wordLang.prog × spt Int),
                                            v = const_fp_loop bits v3 cs →
                                              ∀ (v0 : wordLang.prog) (v1 : spt Int),
                                                v = (v0, v1) → word_simp_const_fp_loop_pre bits v4 cs) →
                    (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                        v = wordLang.If v0 v1 v2 v3 v4 →
                          ∀ (v : Option Int × Option Int),
                            v = (lookup v1 cs, get_var_imm_cs v2 cs) →
                              ∀ (v0' v1' : Option Int),
                                v = (v0', v1') →
                                  ∀ (v0'' : Int),
                                    v0' = some v0'' →
                                      v1' = none →
                                        ∀ (v : Nat × reg_imm),
                                          v = const_fp_if_args v0 v1 v2 cs →
                                            ∀ (v0 : Nat) (v1 : reg_imm),
                                              v = (v0, v1) → word_simp_const_fp_loop_pre bits v3 cs) →
                      (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                          v = wordLang.If v0 v1 v2 v3 v4 →
                            ∀ (v : Option Int × Option Int),
                              v = (lookup v1 cs, get_var_imm_cs v2 cs) →
                                ∀ (v0' v1' : Option Int),
                                  v = (v0', v1') →
                                    ∀ (v0'' : Int),
                                      v0' = some v0'' →
                                        v1' = none →
                                          ∀ (v : Nat × reg_imm),
                                            v = const_fp_if_args v0 v1 v2 cs →
                                              ∀ (v0 : Nat) (v1 : reg_imm),
                                                v = (v0, v1) →
                                                  ∀ (v : wordLang.prog × spt Int),
                                                    v = const_fp_loop bits v3 cs →
                                                      ∀ (v0 : wordLang.prog) (v1 : spt Int),
                                                        v = (v0, v1) → word_simp_const_fp_loop_pre bits v4 cs) →
                        (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                            v = wordLang.If v0 v1 v2 v3 v4 →
                              ∀ (v : Option Int × Option Int),
                                v = (lookup v1 cs, get_var_imm_cs v2 cs) →
                                  ∀ (v0' v1' : Option Int),
                                    v = (v0', v1') →
                                      ∀ (v0'' : Int),
                                        v0' = some v0'' →
                                          ∀ (v0''' : Int),
                                            v1' = some v0''' →
                                              int_cmp bits v0 v0'' v0''' → word_simp_const_fp_loop_pre bits v3 cs) →
                          (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                              v = wordLang.If v0 v1 v2 v3 v4 →
                                ∀ (v : Option Int × Option Int),
                                  v = (lookup v1 cs, get_var_imm_cs v2 cs) →
                                    ∀ (v0' v1' : Option Int),
                                      v = (v0', v1') →
                                        ∀ (v0'' : Int),
                                          v0' = some v0'' →
                                            ∀ (v0''' : Int),
                                              v1' = some v0''' →
                                                ¬int_cmp bits v0 v0'' v0''' → word_simp_const_fp_loop_pre bits v4 cs) →
                            (∀ (v0 : spt Unit) (v1 : wordLang.prog) (v2 : spt Unit),
                                v = wordLang.Loop v0 v1 v2 → word_simp_const_fp_loop_pre bits v1 LN) →
                              word_simp_const_fp_loop_pre bits v cs

/- HOL4: ∀c secn l p.
    (∀v0 v1 v2 v3.
       p = Call v0 v1 v2 v3 ⇒
       ∀v0'.
         v0 = SOME v0' ⇒
         ∀v0'' v1.
           v0' = (v0'',v1) ⇒
           ∀v. v = SOME (adjust_vars v0'',adjust_sets v1,Skip,secn,l) ⇒
               ∀v0. v3 = SOME v0 ⇒ ∀v0' v1. v0 = (v0',v1) ⇒ data_to_word_comp_pre c secn (l + 2) v1) ∧
    (∀v0 v1.
       p = Seq v0 v1 ⇒
       data_to_word_comp_pre c secn l v0 ∧
       ∀v. v = comp c secn l v0 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ data_to_word_comp_pre c secn v1' v1) ∧
    (∀v0 v1 v2.
       p = If v0 v1 v2 ⇒
       data_to_word_comp_pre c secn l v1 ∧
       ∀v. v = comp c secn l v1 ⇒ ∀v0 v1. v = (v0,v1) ⇒ data_to_word_comp_pre c secn v1 v2) ⇒
    data_to_word_comp_pre c secn l p -/
inductive data_to_word_comp_pre : config → Nat → Nat → dataLang.prog → Prop where
  | rule1 : ∀ (c : config) (secn l : Nat) (p : dataLang.prog),
        (∀ (v0 : Option (List Nat × spt Unit)) (v1 : Option Nat) (v2 : List Nat) (v3 : Option (Nat × dataLang.prog)),
            p = dataLang.Call v0 v1 v2 v3 →
              ∀ (v0' : List Nat × spt Unit),
                v0 = some v0' →
                  ∀ (v0'' : List Nat) (v1 : spt Unit),
                    v0' = (v0'', v1) →
                      ∀ (v : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)),
                        v = some (adjust_vars v0'', adjust_sets v1, Skip, secn, l) →
                          ∀ (v0 : Nat × dataLang.prog),
                            v3 = some v0 →
                              ∀ (v0' : Nat) (v1 : dataLang.prog),
                                v0 = (v0', v1) → data_to_word_comp_pre c secn (l + (2 : Nat)) v1) →
          (∀ (v0 v1 : dataLang.prog), p = dataLang.Seq v0 v1 → data_to_word_comp_pre c secn l v0) →
            (∀ (v0 v1 : dataLang.prog),
                p = dataLang.Seq v0 v1 →
                  ∀ (v : wordLang.prog × Nat),
                    v = data_to_word.comp c secn l v0 →
                      ∀ (v0 : wordLang.prog) (v1' : Nat), v = (v0, v1') → data_to_word_comp_pre c secn v1' v1) →
              (∀ (v0 : Nat) (v1 v2 : dataLang.prog), p = dataLang.If v0 v1 v2 → data_to_word_comp_pre c secn l v1) →
                (∀ (v0 : Nat) (v1 v2 : dataLang.prog),
                    p = dataLang.If v0 v1 v2 →
                      ∀ (v : wordLang.prog × Nat),
                        v = data_to_word.comp c secn l v1 →
                          ∀ (v0 : wordLang.prog) (v1 : Nat), v = (v0, v1) → data_to_word_comp_pre c secn v1 v2) →
                  data_to_word_comp_pre c secn l p

end backend_word_cv

namespace Aux.M16PartS

open wordLang (exp)

theorem bySize {α : Type} [SizeOf α] {motive : α → Prop} (x : α)
    (step : ∀ a, (∀ b, sizeOf b < sizeOf a → motive b) → motive a) : motive x :=
  (measure (fun a : α => sizeOf a)).wf.induction x step

theorem expAll {P : exp → Prop} {Q : List exp → Prop}
    (step : ∀ e, (∀ t, sizeOf t < sizeOf e → P t) →
      (∀ ts, sizeOf ts < sizeOf e → Q ts) → P e)
    (listStep : ∀ es, (∀ t, sizeOf t < sizeOf es → P t) →
      (∀ ts, sizeOf ts < sizeOf es → Q ts) → Q es) :
    (∀ e, P e) ∧ (∀ es, Q es) := by
  have both (n : Nat) :
      (∀ e, sizeOf e = n → P e) ∧ (∀ es, sizeOf es = n → Q es) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      constructor <;> rintro x rfl
      · exact step x (fun t h => (ih _ h).1 t rfl) (fun ts h => (ih _ h).2 ts rfl)
      · exact listStep x (fun t h => (ih _ h).1 t rfl) (fun ts h => (ih _ h).2 ts rfl)
  exact ⟨fun e => (both _).1 e rfl, fun es => (both _).2 es rfl⟩

end Aux.M16PartS

namespace backend_word_cv
open HOL
open asm (binop)
open ast (shift)
open backend_common (closure_tag partial_app_tag word_shift)
open backend_cv (adjust_vars)
open data_to_word (Add_location AnyArith_location AppendLenLoop_location AppendMainLoop_location Append_location Bignum_location ByteCopyAdd_location ByteCopyAlign_location ByteCopyLoop_location ByteCopyNew_location ByteCopySub_location ByteCopy_location Compare1_location Compare_location Div_location Equal1_location Equal_location FromList1_location FromList_location InstallData_location Install_location LongDiv1_location LongDiv_location MemCopy_location Mod_location Mul_location RefArray_location RefByte_location Replicate_location ScanEq_location ScanNeq_location SmallnumDivMod_location StringCmpLoop_location Sub_location WordCopyAdd_location WordCopyLoop_location WordCopySub_location WordCopy_location XorLoop_location adjust_var config list_Seq)
open stackLang (store_name)
open wordLang (Const Skip exp)

/- HOL4: ∀t p n m cs bs. stack_to_lab_flatten_pre t p n m cs bs -/
theorem stack_to_lab_flatten_pre_thm (t : Prop) (p : stackLang.prog) (n : Nat) (m : Nat) (cs : List Nat) (bs : List Nat) :
    stack_to_lab_flatten_pre t p n m cs bs := by
  induction p using Aux.M16PartS.bySize generalizing t n m cs bs with
  | step x ih =>
    constructor <;> intros <;> subst_vars
    all_goals
      apply ih
      simp <;> omega

/- HOL4: ∀n m p. stack_alloc_comp_pre n m p -/
theorem stack_alloc_comp_pre_thm (n : Nat) (m : Nat) (p : stackLang.prog) : stack_alloc_comp_pre n m p := by
  induction p using Aux.M16PartS.bySize generalizing n m with
  | step x ih =>
    constructor <;> intros <;> subst_vars
    all_goals
      apply ih
      simp <;> omega

/- HOL4: ∀n cv_xs. cv_size (cv_DROP (Num n) cv_xs) ≤ cv_size cv_xs -/
theorem cv_DROP_lemma (n : Nat) (cv_xs : cv) : cv_size (cv_DROP (cv.Num n) cv_xs) ≤ cv_size cv_xs := by
  induction cv_xs generalizing n with
  | Num k =>
    rw [cv_DROP]
    simp [cv_ispair, cv_if, c2b, cv_size]
  | Pair x y _ ih =>
    rw [cv_DROP]
    simp [cv_ispair, cv_if, c2b, cv_fst, cv_snd, cv_sub, c2n, cv_size]
    split
    · have := ih (n - 1)
      omega
    · exact Nat.le_refl _

/- HOL4: cv_rep p1a c1a cv$Num m ∧ cv_rep p1b c1b cv$Num n ∧ cv_rep p2 c2 f t ∧ cv_rep p3 c3 f e ⇒
  cv_rep (p1a ∧ p1b ∧ (m < n ⇒ p2) ∧ (¬(m < n) ⇒ p3)) (cv_if (cv_sub c1b c1a) c2 c3) f (if m < n then t else e) -/
theorem cv_rep_if_lt {α : Type} (p1a : Prop) (c1a : cv) (m : Nat) (p1b : Prop) (c1b : cv) (n : Nat) (p2 : Prop) (c2 : cv) (f : α → cv) (t : α) (p3 : Prop) (c3 : cv) (e : α) :
    cv_rep p1a c1a cv.Num m ∧ cv_rep p1b c1b cv.Num n ∧ cv_rep p2 c2 f t ∧ cv_rep p3 c3 f e →
      cv_rep (p1a ∧ p1b ∧ (m < n → p2) ∧ (¬m < n → p3)) (cv_if (cv_sub c1b c1a) c2 c3) f (if m < n then t else e) := by
  rintro ⟨ha, hb, ht, he⟩ ⟨pa, pb, pt, pe⟩
  rw [← ha pa, ← hb pb]
  have h : c2b (cv_sub (cv.Num n) (cv.Num m)) ↔ m < n := by
    simp [c2b, cv_sub, c2n]
    omega
  unfold cv_if
  by_cases hmn : m < n
  · rw [if_pos hmn, if_pos (h.mpr hmn)]
    exact ht (pt hmn)
  · rw [if_neg hmn, if_neg (mt h.mp hmn)]
    exact he (pe hmn)

/- HOL4: (∀v. wordLang_max_var_exp_pre v) ∧ ∀v. backend_cv_max_var_exp_list_pre v -/
theorem wordLang_max_var_exp_pre_thm :
    (∀ (v : exp), wordLang_max_var_exp_pre v) ∧ ∀ (v : List exp), backend_cv_max_var_exp_list_pre v := by
  apply Aux.M16PartS.expAll <;> intro x ih il <;> intros <;> constructor
  all_goals
    intros
    subst_vars
    first | apply ih | apply il
    simp <;> omega

/- HOL4: ∀v m. backend_cv_every_stack_var'_pre m v -/
theorem backend_cv_every_stack_var'_pre_thm (v : wordLang.prog) (m : Nat) :
    backend_cv_every_stack_var'_pre m v := by
  induction v using Aux.M16PartS.bySize generalizing m with
  | step x ih =>
    constructor <;> intros <;> subst_vars
    all_goals
      apply ih
      simp <;> omega

/- HOL4: (∀v colour. backend_cv_apply_colour_exp'_pre colour v) ∧ ∀v colour. backend_cv_apply_colour_exp'_list_pre colour v -/
theorem backend_cv_apply_colour_exp'_pre_thm :
    (∀ (v : exp) (colour : spt Nat), backend_cv_apply_colour_exp'_pre colour v) ∧
      ∀ (v : List exp) (colour : spt Nat), backend_cv_apply_colour_exp'_list_pre colour v := by
  apply Aux.M16PartS.expAll <;> intro x ih il <;> intros <;> constructor
  all_goals
    intros
    subst_vars
    first | apply ih | apply il
    simp <;> omega

/- HOL4: ∀v colour. backend_cv_apply_colour'_pre colour v -/
theorem apply_colour'_pre (v : wordLang.prog) (colour : spt Nat) : backend_cv_apply_colour'_pre colour v := by
  induction v using Aux.M16PartS.bySize generalizing colour with
  | step x ih =>
    constructor <;> intros <;> subst_vars
    all_goals
      apply ih
      simp <;> omega

/- HOL4: (∀v. word_alloc_get_reads_exp_pre v) ∧ ∀v. backend_cv_get_reads_exp_list_pre v -/
theorem word_alloc_get_reads_exp_pre_thm :
    (∀ (v : exp), word_alloc_get_reads_exp_pre v) ∧ ∀ (v : List exp), backend_cv_get_reads_exp_list_pre v := by
  apply Aux.M16PartS.expAll <;> intro x ih il <;> intros <;> constructor
  all_goals
    intros
    subst_vars
    first | apply ih | apply il
    simp <;> omega

/- HOL4: ∀bits v live nlive lt. word_alloc_remove_dead_pre bits v live nlive lt -/
theorem word_alloc_remove_dead_pre_thm (bits : Nat) (v : wordLang.prog) (live : spt Unit) (nlive : List store_name) (lt : List (spt Unit × spt Unit)) :
    word_alloc_remove_dead_pre bits v live nlive lt := by
  induction v using Aux.M16PartS.bySize generalizing live nlive lt with
  | step x ih =>
    constructor <;> intros <;> subst_vars
    all_goals
      apply ih
      simp <;> omega

/- HOL4: ∀op ls. op ≠ Sub ⇒ word_inst_optimize_consts_pre op ls -/
theorem optimize_consts_pre (op : binop) (ls : List exp) :
    ¬op = asm.Sub → word_inst_optimize_consts_pre op ls := by
  intro h
  constructor
  intros
  cases op <;> simp_all [word_simp.int_op]

/- HOL4: (∀v. word_inst_pull_exp_pre v) ∧ ∀v. backend_cv_pull_exp_list_pre v -/
theorem word_inst_pull_exp_pre_thm :
    (∀ (v : exp), word_inst_pull_exp_pre v) ∧ ∀ (v : List exp), backend_cv_pull_exp_list_pre v := by
  apply Aux.M16PartS.expAll <;> intro x ih il <;> intros <;> constructor
  all_goals
    intros
    subst_vars
    first
    | exact optimize_consts_pre _ _ (by intro h; cases h)
    | (first | apply ih | apply il) <;> simp <;> omega

/- HOL4: (∀v. word_inst_flatten_exp_pre v) ∧ ∀v. backend_cv_flatten_exp_list_pre v -/
theorem word_inst_flatten_exp_pre_thm :
    (∀ (v : exp), word_inst_flatten_exp_pre v) ∧ ∀ (v : List exp), backend_cv_flatten_exp_list_pre v := by
  apply Aux.M16PartS.expAll <;> intro x ih il <;> intros <;> constructor
  all_goals
    intros
    subst_vars
    first | apply ih | apply il
    simp <;> omega

/- HOL4: (∀v t. word_alloc_ssa_cc_trans_exp_pre t v) ∧ ∀v t. backend_cv_ssa_cc_trans_exp_list_pre t v -/
theorem word_alloc_ssa_cc_trans_exp_pre_thm :
    (∀ (v : exp) (t : spt Nat), word_alloc_ssa_cc_trans_exp_pre t v) ∧
      ∀ (v : List exp) (t : spt Nat), backend_cv_ssa_cc_trans_exp_list_pre t v := by
  apply Aux.M16PartS.expAll <;> intro x ih il <;> intros <;> constructor
  all_goals
    intros
    subst_vars
    first | apply ih | apply il
    simp <;> omega

/- HOL4: ∀bits v ssa na lt. word_alloc_ssa_cc_trans_pre bits v ssa na lt -/
theorem word_alloc_ssa_cc_trans_pre_thm (bits : Nat) (v : wordLang.prog) (ssa : spt Nat) (na : Nat) (lt : List (spt Nat × spt Unit × spt Unit)) :
    word_alloc_ssa_cc_trans_pre bits v ssa na lt := by
  induction v using Aux.M16PartS.bySize generalizing ssa na lt with
  | step x ih =>
    constructor <;> intros <;> subst_vars
    all_goals
      apply ih
      simp <;> omega

/- HOL4: ∀bits i. word_simp_int_unsigned_pre bits i -/
theorem word_simp_int_unsigned_pre_thm (bits : Nat) (i : Int) : word_simp_int_unsigned_pre bits i := by
  constructor
  exact fun h => (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) (Int.ofNat_inj.mp h)

/- HOL4: ∀bits sh i j. word_simp_int_sh_pre bits sh i j -/
theorem word_simp_int_sh_pre_thm (bits : Nat) (sh : shift) (i : Int) (j : Int) :
    word_simp_int_sh_pre bits sh i j := by
  constructor
  intro v _ _ _ x hx
  subst x
  have h : int_of_num (2 ^ v) ≠ int_of_num 0 := by
    exact fun h => (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) (Int.ofNat_inj.mp h)
  exact ⟨fun _ => h, fun _ => h, fun _ _ _ => h⟩

/- HOL4: (∀bits t v. word_simp_const_fp_exp_pre bits t v) ∧ ∀bits t v. backend_cv_const_fp_exp_list_pre bits t v -/
theorem word_simp_const_fp_exp_pre_thm :
    (∀ (bits : Nat) (t : exp) (v : spt Int), word_simp_const_fp_exp_pre bits t v) ∧
      ∀ (bits : Nat) (t : List exp) (v : spt Int), backend_cv_const_fp_exp_list_pre bits t v := by
  suffices h : (∀ t bits v, word_simp_const_fp_exp_pre bits t v) ∧
      (∀ ts bits v, backend_cv_const_fp_exp_list_pre bits ts v) from
    ⟨fun b t v => h.1 t b v, fun b ts v => h.2 ts b v⟩
  apply Aux.M16PartS.expAll <;> intro x ih il <;> intros <;> constructor
  all_goals
    intros
    subst_vars
    first | apply ih | apply il
    simp <;> omega

/- HOL4: ∀bits v cs. word_simp_const_fp_loop_pre bits v cs -/
theorem word_simp_const_fp_loop_pre_thm (bits : Nat) (v : wordLang.prog) (cs : spt Int) :
    word_simp_const_fp_loop_pre bits v cs := by
  induction v using Aux.M16PartS.bySize generalizing cs with
  | step x ih =>
    constructor <;> intros <;> subst_vars
    all_goals
      apply ih
      simp <;> omega

/- HOL4: ∀c w. data_to_word_get_lowerbits_pre c w -/
theorem data_to_word_get_lowerbits_pre_thm (c : config) (w : Int) : data_to_word_get_lowerbits_pre c w := by
  constructor
  exact fun h => (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) (Int.ofNat_inj.mp h)

/- HOL4: ∀i. Num (ABS i) = Num i -/
theorem num_abs (i : Int) : Num (ABS i) = Num i := by
  have h (z : Int) : Num z = z.natAbs := by
    have hs : ∃ n : Nat, if 0 ≤ z then z = (n : Int) else z = -(n : Int) :=
      ⟨z.natAbs, by split <;> omega⟩
    have he := Classical.epsilon_spec hs
    change if 0 ≤ z then z = (Num z : Int) else z = -(Num z : Int) at he
    split at he <;> omega
  rw [h, h i]
  unfold ABS
  split <;> omega

/- HOL4: Unit = FALSE_CONST ∧ partial_app_tag = 31 ∧ closure_tag = 30 ∧
  (Add_location = 13 ∧ AnyArith_location = 12 ∧ Append_location = 33 ∧ AppendLenLoop_location = 35 ∧
   AppendMainLoop_location = 34 ∧ Bignum_location = 45 ∧ ByteCopy_location = 25 ∧ ByteCopyAdd_location = 26 ∧
   ByteCopyAlign_location = 30 ∧ ByteCopyLoop_location = 32 ∧ ByteCopyNew_location = 28 ∧ ByteCopySub_location = 27 ∧
   Compare1_location = 18 ∧ Compare_location = 19 ∧ Div_location = 16 ∧ Equal1_location = 20 ∧ Equal_location = 21 ∧
   FromList1_location = 8 ∧ FromList_location = 7 ∧ Install_location = 29 ∧ InstallData_location = 31 ∧
   LongDiv1_location = 22 ∧ LongDiv_location = 23 ∧ MemCopy_location = 24 ∧ Mod_location = 17 ∧ Mul_location = 15 ∧
   RefArray_location = 10 ∧ RefByte_location = 9 ∧ Replicate_location = 11 ∧ ScanEq_location = 39 ∧
   ScanNeq_location = 40 ∧ SmallnumDivMod_location = 37 ∧ StringCmpLoop_location = 38 ∧ Sub_location = 14 ∧
   WordCopy_location = 41 ∧ WordCopyAdd_location = 43 ∧ WordCopyLoop_location = 42 ∧ WordCopySub_location = 44 ∧
   XorLoop_location = 36) ∧ MAP adjust_var = adjust_vars ∧ (∀b f g x. (if b then f else g) x = if b then f x else g x) ∧
  (∀m n. n < m ⇔ m > n) ∧ (∀bits. shift bits = if bits = 32 then 2 else 3) ∧ list_Seq [] = Skip ∧
  (∀x. list_Seq [x] = x) ∧ ∀y xs x. list_Seq (x::y::xs) = Seq x (list_Seq (y::xs)) -/
theorem inline {α β : Type} :
    data_to_word.Unit = Const (int_of_num 0) ∧
      partial_app_tag = 31 ∧
        closure_tag = 30 ∧
          (Add_location = 13 ∧
              AnyArith_location = 12 ∧
                Append_location = 33 ∧
                  AppendLenLoop_location = 35 ∧
                    AppendMainLoop_location = 34 ∧
                      Bignum_location = 45 ∧
                        ByteCopy_location = 25 ∧
                          ByteCopyAdd_location = 26 ∧
                            ByteCopyAlign_location = 30 ∧
                              ByteCopyLoop_location = 32 ∧
                                ByteCopyNew_location = 28 ∧
                                  ByteCopySub_location = 27 ∧
                                    Compare1_location = 18 ∧
                                      Compare_location = 19 ∧
                                        Div_location = 16 ∧
                                          Equal1_location = 20 ∧
                                            Equal_location = 21 ∧
                                              FromList1_location = 8 ∧
                                                FromList_location = 7 ∧
                                                  Install_location = 29 ∧
                                                    InstallData_location = 31 ∧
                                                      LongDiv1_location = 22 ∧
                                                        LongDiv_location = 23 ∧
                                                          MemCopy_location = 24 ∧
                                                            Mod_location = 17 ∧
                                                              Mul_location = 15 ∧
                                                                RefArray_location = 10 ∧
                                                                  RefByte_location = 9 ∧
                                                                    Replicate_location = 11 ∧
                                                                      ScanEq_location = 39 ∧
                                                                        ScanNeq_location = 40 ∧
                                                                          SmallnumDivMod_location = 37 ∧
                                                                            StringCmpLoop_location = 38 ∧
                                                                              Sub_location = 14 ∧
                                                                                WordCopy_location = 41 ∧
                                                                                  WordCopyAdd_location = 43 ∧
                                                                                    WordCopyLoop_location = 42 ∧
                                                                                      WordCopySub_location = 44 ∧
                                                                                        XorLoop_location = 36) ∧
            MAP adjust_var = adjust_vars ∧
              (∀ (b : Prop) (f g : α → β) (x : α), (if b then f else g) x = if b then f x else g x) ∧
                (∀ (m n : Nat), (n < m) = (m > n)) ∧
                  (∀ (bits : Nat), word_shift bits = if bits = 32 then 2 else 3) ∧
                    list_Seq [] = Skip ∧
                      (∀ (x : wordLang.prog), list_Seq [x] = x) ∧
                        ∀ (y : wordLang.prog) (xs : List wordLang.prog) (x : wordLang.prog),
                          list_Seq (x :: y :: xs) = wordLang.Seq x (list_Seq (y :: xs)) := by
  repeat' first | apply And.intro | rfl
  · funext xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [adjust_vars, ← ih, MAP]
  · intro b f g x
    split <;> rfl
  all_goals intros <;> simp [word_shift, list_Seq]

/- HOL4: ∀c secn l p. data_to_word_comp_pre c secn l p -/
theorem data_to_word_comp_pre_thm (c : config) (secn : Nat) (l : Nat) (p : dataLang.prog) :
    data_to_word_comp_pre c secn l p := by
  induction p using Aux.M16PartS.bySize generalizing l with
  | step x ih =>
    constructor <;> intros <;> subst_vars
    all_goals
      apply ih
      simp <;> omega

/- HOL4: ∀fc v0 v. word_alloc_get_heu_pre fc v0 v -/
theorem word_alloc_get_heu_pre_thm (fc : Nat) (v0 : wordLang.prog) (v : spt (Nat × Nat × Nat × Nat × Nat) × spt Unit) :
    word_alloc_get_heu_pre fc v0 v := by
  induction v0 using Aux.M16PartS.bySize generalizing v with
  | step x ih =>
    constructor <;> rintro _ rfl a b he <;> simp only [Prod.mk.injEq] at he
    all_goals
      rcases he with ⟨rfl, rfl⟩
      intros
      subst_vars
      apply ih
      simp <;> omega

/- HOL4: ∀bits ws ws_len. word_to_stack_const_words_to_bitmap_pre bits ws ws_len -/
theorem word_to_stack_const_words_to_bitmap_pre_thm (bits : Nat) (ws : List (Prop × Int)) (ws_len : Nat) :
    word_to_stack_const_words_to_bitmap_pre bits ws ws_len := by
  induction ws_len using Nat.strongRecOn generalizing ws with
  | ind k ih =>
    constructor
    intro h _ _ ys _
    apply ih _ _ ys
    omega

/- HOL4: ∀n. multiword_n2mw_pre' n -/
theorem multiword_n2mw_pre'_thm (n : Nat) : multiword_n2mw_pre' n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    constructor
    intro hk
    exact ih _ (Nat.div_lt_self (by omega) (by decide))

/- HOL4: ∀n. multiword_n2mw_pre n -/
theorem multiword_n2mw_pre_thm (n : Nat) : multiword_n2mw_pre n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    constructor
    intro hk
    exact ih _ (Nat.div_lt_self (by omega) (by decide))

/- HOL4: ∀v0 v. bits_xor_pre v0 v -/
theorem bits_xor_pre_thm (v0 : List Prop × Prop) (v : List Prop × Prop) : bits_xor_pre v0 v := by
  induction h : v0.1.length + v.1.length using Nat.strongRecOn generalizing v0 v with
  | ind k ih =>
    constructor <;> rintro _ rfl a b he <;> simp only [Prod.mk.injEq] at he
    all_goals
      rcases he with ⟨rfl, rfl⟩
      intros
      subst_vars
      apply ih _ _ _ _ rfl
      simp only [List.length_cons, List.length_nil]
      omega

/- HOL4: ∀v0 v. bits_or_pre v0 v -/
theorem bits_or_pre_thm (v0 : List Prop × Prop) (v : List Prop × Prop) : bits_or_pre v0 v := by
  induction h : v0.1.length + v.1.length using Nat.strongRecOn generalizing v0 v with
  | ind k ih =>
    constructor <;> rintro _ rfl a b he <;> simp only [Prod.mk.injEq] at he
    all_goals
      rcases he with ⟨rfl, rfl⟩
      intros
      subst_vars
      apply ih _ _ _ _ rfl
      simp only [List.length_cons, List.length_nil]
      omega

/- HOL4: ∀v0 v. bits_and_pre v0 v -/
theorem bits_and_pre_thm (v0 : List Prop × Prop) (v : List Prop × Prop) : bits_and_pre v0 v := by
  induction h : v0.1.length + v.1.length using Nat.strongRecOn generalizing v0 v with
  | ind k ih =>
    constructor <;> rintro _ rfl a b he <;> simp only [Prod.mk.injEq] at he
    all_goals
      rcases he with ⟨rfl, rfl⟩
      intros
      subst_vars
      apply ih _ _ _ _ rfl
      simp only [List.length_cons, List.length_nil]
      omega

end backend_word_cv
