import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Bootstrap.Translation.ExplorerProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Encoders.MonadicEnc.MonadicEnc64
import CakeML.Aux.M16PartZ.Cache

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace from_labProg
open HOL
open AstProg (LIT_TYPE LIT_v OP_TYPE OP_v)
open asm (Addr Arch32 Arch64 Arith Binop Call Const Imm Inst Jump JumpCmp Loc Mem Shift addr arch_width arith asm asm_config binop cmp inst memop reg_imm)
open ast (op shift)
open backend_common (metadata tra)
open clos_known (Clos ClosNoInline Impossible Other Tuple val_approx)
open data_to_word (Generational None Simple gc_kind)
open explorerProg (BACKEND_COMMON_TRA_TYPE BACKEND_COMMON_TRA_v BVI_EXP_TYPE BVI_EXP_v BVL_EXP_TYPE BVL_EXP_v CLOSLANG_EXP_TYPE CLOSLANG_EXP_v)
open ffi (ExtCall MappedRead MappedWrite SharedMem ffiname shmem_op)
open hol_baseProg (SPTREE_SPT_TYPE SPTREE_SPT_v)
open labLang (Asm LabAsm Section asm_or_shmem asm_with_lab line sec)
open lab_to_target (lab_inst remove_labels_loop shmem_info_num)
open ml_monadBase (M_success exc)
open ml_translator (BOOL BOOL_v INT INT_v LIST_TYPE LIST_v NUM NUM_v PAIR_TYPE PAIR_v STRING_TYPE STRING_v UNIT_TYPE UNIT_v WORD WORD_v)
open mlstring (implode mlstring)
open monadic_enc64 (enc_line_hash_64 enc_line_hash_64_ls enc_secs_64 enc_state_64 state_exn_64)
open presLang (tap_config)
open semanticPrimitives (Conv TypeStamp stamp v)
open source_to_flat (Glob InfoLit InfoPrim Local NoInfo environment environment_store glob_info next_indices var_name)
open std_prelude (OPTION_TYPE OPTION_v)

/- HOL4: ∀v3 v4. monadic_enc_hash_reg_imm_side v3 v4 ⇔ ∀v2. v4 = Imm v2 ⇒ v3 ≠ 0 -/
def monadic_enc_hash_reg_imm_side (v3 : Nat) (v4 : reg_imm) : Prop := ∀ (v2 : Int), v4 = Imm v2 → ¬v3 = 0

/- HOL4: ∀v41 v42.
    monadic_enc_hash_arith_side v41 v42 ⇔
    ∀v4 v3 v2 v1 v8 v7 v6 v5.
      (v42 = Binop v4 v3 v2 v1 ⇒ monadic_enc_hash_reg_imm_side v41 v1) ∧
      (v42 = Shift v8 v7 v6 v5 ⇒ monadic_enc_hash_reg_imm_side v41 v5) -/
def monadic_enc_hash_arith_side (v41 : Nat) (v42 : arith) : Prop :=
  ∀ (v4 : binop) (v3 v2 : Nat) (v1 : reg_imm) (v8 : shift) (v7 v6 : Nat) (v5 : reg_imm),
    (v42 = Binop v4 v3 v2 v1 → monadic_enc_hash_reg_imm_side v41 v1) ∧
      (v42 = Shift v8 v7 v6 v5 → monadic_enc_hash_reg_imm_side v41 v5)

/- HOL4: ∀v10 v11.
    monadic_enc_hash_inst_side v10 v11 ⇔
    ∀v2 v1 v3 v8 v7 v6.
      (v11 = Const v2 v1 ⇒ v10 ≠ 0) ∧ (v11 = Arith v3 ⇒ monadic_enc_hash_arith_side v10 v3) ∧
      (v11 = Mem v8 v7 v6 ⇒ ∀v5 v4. v6 = Addr v5 v4 ⇒ v10 ≠ 0) -/
def monadic_enc_hash_inst_side (v10 : Nat) (v11 : inst) : Prop :=
  ∀ (v2 : Nat) (v1 : Int) (v3 : arith) (v8 : memop) (v7 : Nat) (v6 : addr),
    (v11 = Const v2 v1 → ¬v10 = 0) ∧
      (v11 = Arith v3 → monadic_enc_hash_arith_side v10 v3) ∧
        (v11 = Mem v8 v7 v6 → ∀ (v5 : Nat) (v4 : Int), v6 = Addr v5 v4 → ¬v10 = 0)

/- HOL4: ∀v11 v12.
    monadic_enc_hash_asm_side v11 v12 ⇔
    ∀v1 v2 v6 v5 v4 v3 v7 v10 v9.
      (v12 = Inst v1 ⇒ monadic_enc_hash_inst_side v11 v1) ∧ (v12 = Jump v2 ⇒ v11 ≠ 0) ∧
      (v12 = JumpCmp v6 v5 v4 v3 ⇒ monadic_enc_hash_reg_imm_side v11 v4 ∧ v11 ≠ 0) ∧ (v12 = Call v7 ⇒ v11 ≠ 0) ∧
      (v12 = Loc v10 v9 ⇒ v11 ≠ 0) -/
def monadic_enc_hash_asm_side (v11 : Nat) (v12 : asm) : Prop :=
  ∀ (v1 : inst) (v2 : Int) (v6 : cmp) (v5 : Nat) (v4 : reg_imm) (v3 v7 : Int) (v10 : Nat) (v9 : Int),
    (v12 = Inst v1 → monadic_enc_hash_inst_side v11 v1) ∧
      (v12 = Jump v2 → ¬v11 = 0) ∧
        (v12 = JumpCmp v6 v5 v4 v3 → monadic_enc_hash_reg_imm_side v11 v4 ∧ ¬v11 = 0) ∧
          (v12 = Call v7 → ¬v11 = 0) ∧ (v12 = Loc v10 v9 → ¬v11 = 0)

/- HOL4: ∀st1 v7 v8 v6. monadic_enc64_lookup_ins_table_64_side st1 v7 v8 v6 ⇔ monadic_enc_hash_asm_side v8 v6 ∧ v8 ≠ 0 -/
def monadic_enc64_lookup_ins_table_64_side (st1 : enc_state_64) (v7 : asm → List (word (Fin 8))) (v8 : Nat) (v6 : asm) : Prop :=
  monadic_enc_hash_asm_side v8 v6 ∧ ¬v8 = 0

/- HOL4: ∀st1 v13 v16 v14 v15.
    monadic_enc64_enc_line_hash_64_side st1 v13 v16 v14 v15 ⇔
    ∀v7 v6 v5 v12 v11 v10 v9.
      (v15 = Asm v7 v6 v5 ⇒
       monadic_enc64_lookup_ins_table_64_side st1 v13 v14
         (case v7 of Asmi a => a | ShareMem m r ad => Inst (Mem m r ad))) ∧
      (v15 = LabAsm v12 v11 v10 v9 ⇒ monadic_enc64_lookup_ins_table_64_side st1 v13 v14 (lab_inst 0 v12)) -/
def monadic_enc64_enc_line_hash_64_side (st1 : enc_state_64) (v13 : asm → List (word (Fin 8))) (v16 : Nat) (v14 : Nat) (v15 : line) : Prop :=
  ∀ (v7 : asm_or_shmem) (v6 : List (word (Fin 8))) (v5 : Nat) (v12 : asm_with_lab) (v11 : Int)
    (v10 : List (word (Fin 8))) (v9 : Nat),
    (v15 = Asm v7 v6 v5 →
        monadic_enc64_lookup_ins_table_64_side st1 v13 v14
          (match v7 with
          | .Asmi a => a
          | .ShareMem m r ad => Inst (Mem m r ad))) ∧
      (v15 = LabAsm v12 v11 v10 v9 → monadic_enc64_lookup_ins_table_64_side st1 v13 v14 (lab_inst (int_of_num 0) v12))

/- HOL4: ∀a0 a1 a2 a3 a4.
    monadic_enc64_enc_line_hash_64_ls_side a0 a1 a2 a3 a4 ⇔
    ∀x4_v4_ x3_v3_.
      a4 = x4_v4_::x3_v3_ ⇒
      monadic_enc64_enc_line_hash_64_side a0 a1 a2 a3 x4_v4_ ∧
      ∀x2_z_.
        FST (enc_line_hash_64 a1 a2 a3 x4_v4_ a0) = M_success x2_z_ ⇒
        monadic_enc64_enc_line_hash_64_ls_side (SND (enc_line_hash_64 a1 a2 a3 x4_v4_ a0)) a1 a2 a3 x3_v3_ -/
def monadic_enc64_enc_line_hash_64_ls_side (a0 : enc_state_64) (a1 : asm → List (word (Fin 8))) (a2 : Nat) (a3 : Nat) (a4 : List line) : Prop :=
  ∀ (x4_v4_ : line) (x3_v3_ : List line),
    a4 = x4_v4_ :: x3_v3_ →
      monadic_enc64_enc_line_hash_64_side a0 a1 a2 a3 x4_v4_ ∧
        ∀ (x2_z_ : line),
          Prod.fst (enc_line_hash_64 a1 a2 a3 x4_v4_ a0) = M_success x2_z_ →
            monadic_enc64_enc_line_hash_64_ls_side (Prod.snd (enc_line_hash_64 a1 a2 a3 x4_v4_ a0)) a1 a2 a3 x3_v3_

/- HOL4: ∀a0 a1 a2 a3 a4.
    monadic_enc64_enc_sec_hash_64_ls_side a0 a1 a2 a3 a4 ⇔
    ∀x7_v7_ x6_v6_.
      a4 = x7_v7_::x6_v6_ ⇒
      ∀x5_v5_ x4_v4_ x3_v3_.
        x7_v7_ = Section x5_v5_ x4_v4_ x3_v3_ ⇒
        monadic_enc64_enc_line_hash_64_ls_side a0 a1 a2 a3 x4_v4_ ∧
        ∀x2_z_.
          FST (enc_line_hash_64_ls a1 a2 a3 x4_v4_ a0) = M_success x2_z_ ⇒
          monadic_enc64_enc_sec_hash_64_ls_side (SND (enc_line_hash_64_ls a1 a2 a3 x4_v4_ a0)) a1 a2 a3 x6_v6_ -/
def monadic_enc64_enc_sec_hash_64_ls_side (a0 : enc_state_64) (a1 : asm → List (word (Fin 8))) (a2 : Nat) (a3 : Nat) (a4 : List sec) : Prop :=
  ∀ (x7_v7_ : sec) (x6_v6_ : List sec),
    a4 = x7_v7_ :: x6_v6_ →
      ∀ (x5_v5_ : Nat) (x4_v4_ : List line) (x3_v3_ : metadata),
        x7_v7_ = Section x5_v5_ x4_v4_ x3_v3_ →
          monadic_enc64_enc_line_hash_64_ls_side a0 a1 a2 a3 x4_v4_ ∧
            ∀ (x2_z_ : List line),
              Prod.fst (enc_line_hash_64_ls a1 a2 a3 x4_v4_ a0) = M_success x2_z_ →
                monadic_enc64_enc_sec_hash_64_ls_side (Prod.snd (enc_line_hash_64_ls a1 a2 a3 x4_v4_ a0)) a1 a2 a3
                  x6_v6_

/- HOL4: monadic_enc64_enc_secs_64_side a b c ⇔ T -/
def monadic_enc64_enc_secs_64_side (a : asm → List (word (Fin 8))) (b : Nat) (c : List sec) : Prop := True

/- HOL4: ∀init_clock c pos labs ffis hash_size sec_list.
    remove_labels_hash init_clock c pos labs ffis hash_size sec_list =
    remove_labels_loop init_clock c pos labs ffis (enc_secs_64 c.encode hash_size sec_list) -/
def remove_labels_hash (init_clock : Nat) (c : asm_config) (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (hash_size : Nat) (sec_list : List sec) : Option (List sec × spt (spt Nat)) :=
  remove_labels_loop init_clock c pos labs ffis (enc_secs_64 (asm_config.encode c) hash_size sec_list)

/- HOL4: ∀x_10_x1_1_ x_9_x1_2_ x_8_x1_3_ x_7_x1_4_ x_6_x1_5_ x_5_x1_6_ x_4_x1_7_ x_3_x1_8_ x_2_x1_9_ x_1_x1_10_ v.
    BVL_TO_BVI_CONFIG_TYPE
      (config x_10_x1_1_ x_9_x1_2_ x_8_x1_3_ x_7_x1_4_ x_6_x1_5_ x_5_x1_6_ x_4_x1_7_ x_3_x1_8_ x_2_x1_9_ x_1_x1_10_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10.
      v =
      Conv (SOME (TypeStamp «Recordtypeconfig_5» 125 0)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8; v1_9; v1_10] ∧
      NUM x_10_x1_1_ v1_1 ∧ NUM x_9_x1_2_ v1_2 ∧ BOOL x_8_x1_3_ v1_3 ∧ NUM x_7_x1_4_ v1_4 ∧ NUM x_6_x1_5_ v1_5 ∧
      NUM x_5_x1_6_ v1_6 ∧ BOOL x_4_x1_7_ v1_7 ∧ BOOL x_3_x1_8_ v1_8 ∧
      SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE) x_2_x1_9_ v1_9 ∧
      SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE) x_1_x1_10_ v1_10 -/
def BVL_TO_BVI_CONFIG_TYPE : bvl_to_bvi.config → semanticPrimitives.v → Prop
  | { inline_size_limit := x_10_x1_1_, exp_cut := x_9_x1_2_, split_main_at_seq := x_8_x1_3_, next_name1 := x_7_x1_4_, next_name2 := x_6_x1_5_, next_name3 := x_5_x1_6_, do_tailrec := x_4_x1_7_, do_tmc := x_3_x1_8_, inlines := x_2_x1_9_, bvi_inlines := x_1_x1_10_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig_5")) 125 0))
          [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8, v1_9, v1_10] ∧
        NUM x_10_x1_1_ v1_1 ∧ NUM x_9_x1_2_ v1_2 ∧ BOOL x_8_x1_3_ v1_3 ∧ NUM x_7_x1_4_ v1_4 ∧ NUM x_6_x1_5_ v1_5 ∧ NUM x_5_x1_6_ v1_6 ∧ BOOL x_4_x1_7_ v1_7 ∧ BOOL x_3_x1_8_ v1_8 ∧ SPTREE_SPT_TYPE (PAIR_TYPE NUM BVL_EXP_TYPE) x_2_x1_9_ v1_9 ∧ SPTREE_SPT_TYPE (PAIR_TYPE NUM BVI_EXP_TYPE) x_1_x1_10_ v1_10

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     CLOS_KNOWN_VAL_APPROX_TYPE (ClosNoInline x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v6_1 v6_2. v = Conv (SOME (TypeStamp «Closnoinline» 122 0)) [v6_1; v6_2] ∧ NUM x_2_x1_1_ v6_1 ∧ NUM x_1_x1_2_ v6_2) ∧
  (∀x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_ v.
     CLOS_KNOWN_VAL_APPROX_TYPE (Clos x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_) v ⇔
     ∃v5_1 v5_2 v5_3 v5_4.
       v = Conv (SOME (TypeStamp «Clos» 122 1)) [v5_1; v5_2; v5_3; v5_4] ∧ NUM x_6_x2_1_ v5_1 ∧ NUM x_5_x2_2_ v5_2 ∧
       CLOSLANG_EXP_TYPE x_4_x2_3_ v5_3 ∧ NUM x_3_x2_4_ v5_4) ∧
  (∀x_8_x3_1_ x_7_x3_2_ v.
     CLOS_KNOWN_VAL_APPROX_TYPE (Tuple x_8_x3_1_ x_7_x3_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Tuple» 122 2)) [v4_1; v4_2] ∧ NUM x_8_x3_1_ v4_1 ∧
       LIST_TYPE CLOS_KNOWN_VAL_APPROX_TYPE x_7_x3_2_ v4_2) ∧
  (∀x_9_x4_1_ v.
     CLOS_KNOWN_VAL_APPROX_TYPE (Int x_9_x4_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Int» 122 3)) [v3_1] ∧ INT x_9_x4_1_ v3_1) ∧
  (∀v. CLOS_KNOWN_VAL_APPROX_TYPE Other v ⇔ v = Conv (SOME (TypeStamp «Other» 122 4)) []) ∧
  ∀v. CLOS_KNOWN_VAL_APPROX_TYPE Impossible v ⇔ v = Conv (SOME (TypeStamp «Impossible» 122 5)) [] -/
def CLOS_KNOWN_VAL_APPROX_TYPE : val_approx → semanticPrimitives.v → Prop
  | ClosNoInline x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v6_1 v6_2,
      v = Conv (some (TypeStamp (implode (lit "Closnoinline")) 122 0)) [v6_1, v6_2] ∧
        NUM x_2_x1_1_ v6_1 ∧ NUM x_1_x1_2_ v6_2
  | Clos x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_, v =>
    ∃ v5_1 v5_2 v5_3 v5_4,
      v = Conv (some (TypeStamp (implode (lit "Clos")) 122 1)) [v5_1, v5_2, v5_3, v5_4] ∧
        NUM x_6_x2_1_ v5_1 ∧ NUM x_5_x2_2_ v5_2 ∧ CLOSLANG_EXP_TYPE x_4_x2_3_ v5_3 ∧ NUM x_3_x2_4_ v5_4
  | Tuple x_8_x3_1_ x_7_x3_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Tuple")) 122 2)) [v4_1, v4_2] ∧
        NUM x_8_x3_1_ v4_1 ∧ LIST_TYPE CLOS_KNOWN_VAL_APPROX_TYPE x_7_x3_2_ v4_2
  | val_approx.Int x_9_x4_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Int")) 122 3)) [v3_1] ∧ INT x_9_x4_1_ v3_1
  | Other, v => v = Conv (some (TypeStamp (implode (lit "Other")) 122 4)) []
  | Impossible, v => v = Conv (some (TypeStamp (implode (lit "Impossible")) 122 5)) []

/- HOL4: ∀x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_ v.
    CLOS_KNOWN_CONFIG_TYPE (config x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Recordtypeconfig_3» 123 0)) [v1_1; v1_2; v1_3; v1_4] ∧ NUM x_4_x1_1_ v1_1 ∧
      NUM x_3_x1_2_ v1_2 ∧ NUM x_2_x1_3_ v1_3 ∧ SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE x_1_x1_4_ v1_4 -/
def CLOS_KNOWN_CONFIG_TYPE : clos_known.config → semanticPrimitives.v → Prop
  | {
  inline_max_body_size := x_4_x1_1_, inline_factor := x_3_x1_2_, initial_inline_factor := x_2_x1_3_,
  val_approx_spt := x_1_x1_4_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig_3")) 123 0)) [v1_1, v1_2, v1_3, v1_4] ∧
        NUM x_4_x1_1_ v1_1 ∧
          NUM x_3_x1_2_ v1_2 ∧ NUM x_2_x1_3_ v1_3 ∧ SPTREE_SPT_TYPE CLOS_KNOWN_VAL_APPROX_TYPE x_1_x1_4_ v1_4

/- HOL4: ∀x_7_x1_1_ x_6_x1_2_ x_5_x1_3_ x_4_x1_4_ x_3_x1_5_ x_2_x1_6_ x_1_x1_7_ v.
    CLOS_TO_BVL_CONFIG_TYPE (config x_7_x1_1_ x_6_x1_2_ x_5_x1_3_ x_4_x1_4_ x_3_x1_5_ x_2_x1_6_ x_1_x1_7_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7.
      v = Conv (SOME (TypeStamp «Recordtypeconfig_4» 124 0)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7] ∧
      NUM x_7_x1_1_ v1_1 ∧ NUM x_6_x1_2_ v1_2 ∧ BOOL x_5_x1_3_ v1_3 ∧
      OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE x_4_x1_4_ v1_4 ∧ BOOL x_3_x1_5_ v1_5 ∧
      PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE))) x_2_x1_6_ v1_6 ∧
      NUM x_1_x1_7_ v1_7 -/
def CLOS_TO_BVL_CONFIG_TYPE : clos_to_bvl.config → semanticPrimitives.v → Prop
  | {
  next_loc := x_7_x1_1_, start := x_6_x1_2_, do_mti := x_5_x1_3_, known_conf := x_4_x1_4_, do_call := x_3_x1_5_,
  call_state := x_2_x1_6_, max_app := x_1_x1_7_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig_4")) 124 0)) [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7] ∧
        NUM x_7_x1_1_ v1_1 ∧
          NUM x_6_x1_2_ v1_2 ∧
            BOOL x_5_x1_3_ v1_3 ∧
              OPTION_TYPE CLOS_KNOWN_CONFIG_TYPE x_4_x1_4_ v1_4 ∧
                BOOL x_3_x1_5_ v1_5 ∧
                  PAIR_TYPE (SPTREE_SPT_TYPE UNIT_TYPE) (LIST_TYPE (PAIR_TYPE NUM (PAIR_TYPE NUM CLOSLANG_EXP_TYPE)))
                      x_2_x1_6_ v1_6 ∧
                    NUM x_1_x1_7_ v1_7

/- HOL4: (∀v. ASM_ARCH_WIDTH_TYPE Arch32 v ⇔ v = Conv (SOME (TypeStamp «Arch32» 102 0)) []) ∧
  ∀v. ASM_ARCH_WIDTH_TYPE Arch64 v ⇔ v = Conv (SOME (TypeStamp «Arch64» 102 1)) [] -/
def ASM_ARCH_WIDTH_TYPE : arch_width → semanticPrimitives.v → Prop
  | Arch32, v => v = Conv (some (TypeStamp (implode (lit "Arch32")) 102 0)) []
  | Arch64, v => v = Conv (some (TypeStamp (implode (lit "Arch64")) 102 1)) []

/- HOL4: (∀v. DATA_TO_WORD_GC_KIND_TYPE None v ⇔ v = Conv (SOME (TypeStamp «None_1» 126 0)) []) ∧
  (∀v. DATA_TO_WORD_GC_KIND_TYPE Simple v ⇔ v = Conv (SOME (TypeStamp «Simple» 126 1)) []) ∧
  ∀x_1_x3_1_ v.
    DATA_TO_WORD_GC_KIND_TYPE (Generational x_1_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Generational» 126 2)) [v1_1] ∧ LIST_TYPE NUM x_1_x3_1_ v1_1 -/
def DATA_TO_WORD_GC_KIND_TYPE : gc_kind → semanticPrimitives.v → Prop
  | None, v => v = Conv (some (TypeStamp (implode (lit "None_1")) 126 0)) []
  | Simple, v => v = Conv (some (TypeStamp (implode (lit "Simple")) 126 1)) []
  | Generational x_1_x3_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Generational")) 126 2)) [v1_1] ∧ LIST_TYPE NUM x_1_x3_1_ v1_1

/- HOL4: ∀x_14_x1_1_ x_13_x1_2_ x_12_x1_3_ x_11_x1_4_ x_10_x1_5_ x_9_x1_6_ x_8_x1_7_ x_7_x1_8_ x_6_x1_9_ x_5_x1_10_ x_4_x1_11_
      x_3_x1_12_ x_2_x1_13_ x_1_x1_14_ v.
    DATA_TO_WORD_CONFIG_TYPE
      (config x_14_x1_1_ x_13_x1_2_ x_12_x1_3_ x_11_x1_4_ x_10_x1_5_ x_9_x1_6_ x_8_x1_7_ x_7_x1_8_ x_6_x1_9_ x_5_x1_10_
         x_4_x1_11_ x_3_x1_12_ x_2_x1_13_ x_1_x1_14_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11 v1_12 v1_13 v1_14.
      v =
      Conv (SOME (TypeStamp «Recordtypeconfig_6» 127 0))
        [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8; v1_9; v1_10; v1_11; v1_12; v1_13; v1_14] ∧
      NUM x_14_x1_1_ v1_1 ∧ NUM x_13_x1_2_ v1_2 ∧ NUM x_12_x1_3_ v1_3 ∧ NUM x_11_x1_4_ v1_4 ∧
      ASM_ARCH_WIDTH_TYPE x_10_x1_5_ v1_5 ∧ BOOL x_9_x1_6_ v1_6 ∧ BOOL x_8_x1_7_ v1_7 ∧ BOOL x_7_x1_8_ v1_8 ∧
      BOOL x_6_x1_9_ v1_9 ∧ BOOL x_5_x1_10_ v1_10 ∧ BOOL x_4_x1_11_ v1_11 ∧ BOOL x_3_x1_12_ v1_12 ∧
      BOOL x_2_x1_13_ v1_13 ∧ DATA_TO_WORD_GC_KIND_TYPE x_1_x1_14_ v1_14 -/
def DATA_TO_WORD_CONFIG_TYPE : data_to_word.config → semanticPrimitives.v → Prop
  | {
  tag_bits := x_14_x1_1_, len_bits := x_13_x1_2_, pad_bits := x_12_x1_3_, len_size := x_11_x1_4_,
  arch_width := x_10_x1_5_, has_div := x_9_x1_6_, has_longdiv := x_8_x1_7_, has_imul := x_7_x1_8_,
  has_idiv := x_6_x1_9_, has_fp_ops := x_5_x1_10_, has_fp_tern := x_4_x1_11_, be := x_3_x1_12_,
  call_empty_ffi := x_2_x1_13_, gc_kind := x_1_x1_14_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11 v1_12 v1_13 v1_14,
      v =
          Conv (some (TypeStamp (implode (lit "Recordtypeconfig_6")) 127 0))
            [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8, v1_9, v1_10, v1_11, v1_12, v1_13, v1_14] ∧
        NUM x_14_x1_1_ v1_1 ∧
          NUM x_13_x1_2_ v1_2 ∧
            NUM x_12_x1_3_ v1_3 ∧
              NUM x_11_x1_4_ v1_4 ∧
                ASM_ARCH_WIDTH_TYPE x_10_x1_5_ v1_5 ∧
                  BOOL x_9_x1_6_ v1_6 ∧
                    BOOL x_8_x1_7_ v1_7 ∧
                      BOOL x_7_x1_8_ v1_8 ∧
                        BOOL x_6_x1_9_ v1_9 ∧
                          BOOL x_5_x1_10_ v1_10 ∧
                            BOOL x_4_x1_11_ v1_11 ∧
                              BOOL x_3_x1_12_ v1_12 ∧ BOOL x_2_x1_13_ v1_13 ∧ DATA_TO_WORD_GC_KIND_TYPE x_1_x1_14_ v1_14

/- HOL4: (∀v. FFI_SHMEM_OP_TYPE MappedRead v ⇔ v = Conv (SOME (TypeStamp «Mappedread» 110 0)) []) ∧
  ∀v. FFI_SHMEM_OP_TYPE MappedWrite v ⇔ v = Conv (SOME (TypeStamp «Mappedwrite» 110 1)) [] -/
def FFI_SHMEM_OP_TYPE : shmem_op → semanticPrimitives.v → Prop
  | MappedRead, v => v = Conv (some (TypeStamp (implode (lit "Mappedread")) 110 0)) []
  | MappedWrite, v => v = Conv (some (TypeStamp (implode (lit "Mappedwrite")) 110 1)) []

/- HOL4: (∀x_1_x1_1_ v.
     FFI_FFINAME_TYPE (ExtCall x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Extcall» 111 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    FFI_FFINAME_TYPE (SharedMem x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Sharedmem» 111 1)) [v1_1] ∧ FFI_SHMEM_OP_TYPE x_2_x2_1_ v1_1 -/
def FFI_FFINAME_TYPE : ffiname → semanticPrimitives.v → Prop
  | ExtCall x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Extcall")) 111 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1
  | SharedMem x_2_x2_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Sharedmem")) 111 1)) [v1_1] ∧ FFI_SHMEM_OP_TYPE x_2_x2_1_ v1_1

/- HOL4: ∀x_6_x1_1_ x_5_x1_2_ x_4_x1_3_ x_3_x1_4_ x_2_x1_5_ x_1_x1_6_ v.
    LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE (shmem_info_num x_6_x1_1_ x_5_x1_2_ x_4_x1_3_ x_3_x1_4_ x_2_x1_5_ x_1_x1_6_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6.
      v = Conv (SOME (TypeStamp «Recordtypeshmem_info_num» 112 0)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6] ∧
      NUM x_6_x1_1_ v1_1 ∧ WORD8 x_5_x1_2_ v1_2 ∧ NUM x_4_x1_3_ v1_3 ∧ INT x_3_x1_4_ v1_4 ∧ NUM x_2_x1_5_ v1_5 ∧
      NUM x_1_x1_6_ v1_6 -/
def LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE : shmem_info_num → semanticPrimitives.v → Prop
  | {
  entry_pc := x_6_x1_1_, nbytes := x_5_x1_2_, addr_reg := x_4_x1_3_, addr_off := x_3_x1_4_, reg := x_2_x1_5_,
  exit_pc := x_1_x1_6_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeshmem_info_num")) 112 0)) [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6] ∧
        NUM x_6_x1_1_ v1_1 ∧
          WORD x_5_x1_2_ v1_2 ∧ NUM x_4_x1_3_ v1_3 ∧ INT x_3_x1_4_ v1_4 ∧ NUM x_2_x1_5_ v1_5 ∧ NUM x_1_x1_6_ v1_6

/- HOL4: ∀x_7_x1_1_ x_6_x1_2_ x_5_x1_3_ x_4_x1_4_ x_3_x1_5_ x_2_x1_6_ x_1_x1_7_ v.
    LAB_TO_TARGET_CONFIG_TYPE (config x_7_x1_1_ x_6_x1_2_ x_5_x1_3_ x_4_x1_4_ x_3_x1_5_ x_2_x1_6_ x_1_x1_7_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7.
      v = Conv (SOME (TypeStamp «Recordtypeconfig» 113 0)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7] ∧
      SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) x_7_x1_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) x_6_x1_2_ v1_2 ∧ NUM x_5_x1_3_ v1_3 ∧ NUM x_4_x1_4_ v1_4 ∧
      OPTION_TYPE (LIST_TYPE FFI_FFINAME_TYPE) x_3_x1_5_ v1_5 ∧
      LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE x_2_x1_6_ v1_6 ∧ NUM x_1_x1_7_ v1_7 -/
def LAB_TO_TARGET_CONFIG_TYPE : lab_to_target.config → semanticPrimitives.v → Prop
  | {
  labels := x_7_x1_1_, sec_pos_len := x_6_x1_2_, pos := x_5_x1_3_, init_clock := x_4_x1_4_, ffi_names := x_3_x1_5_,
  shmem_extra := x_2_x1_6_, hash_size := x_1_x1_7_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig")) 113 0)) [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7] ∧
        SPTREE_SPT_TYPE (SPTREE_SPT_TYPE NUM) x_7_x1_1_ v1_1 ∧
          LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) x_6_x1_2_ v1_2 ∧
            NUM x_5_x1_3_ v1_3 ∧
              NUM x_4_x1_4_ v1_4 ∧
                OPTION_TYPE (LIST_TYPE FFI_FFINAME_TYPE) x_3_x1_5_ v1_5 ∧
                  LIST_TYPE LAB_TO_TARGET_SHMEM_INFO_NUM_TYPE x_2_x1_6_ v1_6 ∧ NUM x_1_x1_7_ v1_7

/- HOL4: ∀x_1_x1_1_ v.
    PRESLANG_TAP_CONFIG_TYPE (tap_config x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Recordtypetap_config» 131 0)) [v1_1] ∧ BOOL x_1_x1_1_ v1_1 -/
def PRESLANG_TAP_CONFIG_TYPE : tap_config → semanticPrimitives.v → Prop
  | { explore_flag := x_1_x1_1_ }, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Recordtypetap_config")) 131 0)) [v1_1] ∧ BOOL x_1_x1_1_ v1_1

/- HOL4: ∀x_1_x1_1_ v.
    FLAT_PATTERN_CONFIG_TYPE (config x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Recordtypeconfig_1» 119 0)) [v1_1] ∧ NUM x_1_x1_1_ v1_1 -/
def FLAT_PATTERN_CONFIG_TYPE : flat_pattern.config → semanticPrimitives.v → Prop
  | { pat_heuristic := x_1_x1_1_ }, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig_1")) 119 0)) [v1_1] ∧ NUM x_1_x1_1_ v1_1

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ w n m v.
    NAMESPACE_NAMESPACE_TYPE m n w (Bind x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Bind_1» 115 0)) [v1_1; v1_2] ∧ LIST_TYPE (PAIR_TYPE n w) x_2_x1_1_ v1_1 ∧
      LIST_TYPE (PAIR_TYPE m (NAMESPACE_NAMESPACE_TYPE m n w)) x_1_x1_2_ v1_2 -/
def NAMESPACE_NAMESPACE_TYPE {mT nT wT : Type} : (mT → semanticPrimitives.v → Prop) → (nT → semanticPrimitives.v → Prop) → (wT → semanticPrimitives.v → Prop) → «namespace».namespace mT nT wT → semanticPrimitives.v → Prop
  | m, n, w, «namespace».Bind x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Bind_1")) 115 0)) [v1_1, v1_2] ∧
        LIST_TYPE (PAIR_TYPE n w) x_2_x1_1_ v1_1 ∧ LIST_TYPE (PAIR_TYPE m (NAMESPACE_NAMESPACE_TYPE m n w)) x_1_x1_2_ v1_2
  termination_by _ _ _ x _ => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀v. SOURCE_TO_FLAT_GLOB_INFO_TYPE NoInfo v ⇔ v = Conv (SOME (TypeStamp «Noinfo» 116 0)) []) ∧
  (∀x_1_x2_1_ v.
     SOURCE_TO_FLAT_GLOB_INFO_TYPE (InfoLit x_1_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Infolit» 116 1)) [v2_1] ∧ LIT_TYPE x_1_x2_1_ v2_1) ∧
  ∀x_3_x3_1_ x_2_x3_2_ v.
    SOURCE_TO_FLAT_GLOB_INFO_TYPE (InfoPrim x_3_x3_1_ x_2_x3_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Infoprim» 116 2)) [v1_1; v1_2] ∧ NUM x_3_x3_1_ v1_1 ∧ OP_TYPE x_2_x3_2_ v1_2 -/
def SOURCE_TO_FLAT_GLOB_INFO_TYPE : glob_info → semanticPrimitives.v → Prop
  | NoInfo, v => v = Conv (some (TypeStamp (implode (lit "Noinfo")) 116 0)) []
  | InfoLit x_1_x2_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Infolit")) 116 1)) [v2_1] ∧ LIT_TYPE x_1_x2_1_ v2_1
  | InfoPrim x_3_x3_1_ x_2_x3_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Infoprim")) 116 2)) [v1_1, v1_2] ∧
        NUM x_3_x3_1_ v1_1 ∧ OP_TYPE x_2_x3_2_ v1_2

/- HOL4: (∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
     SOURCE_TO_FLAT_VAR_NAME_TYPE (Glob x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Glob» 117 0)) [v2_1; v2_2; v2_3] ∧ BACKEND_COMMON_TRA_TYPE x_3_x1_1_ v2_1 ∧
       NUM x_2_x1_2_ v2_2 ∧ SOURCE_TO_FLAT_GLOB_INFO_TYPE x_1_x1_3_ v2_3) ∧
  ∀x_5_x2_1_ x_4_x2_2_ v.
    SOURCE_TO_FLAT_VAR_NAME_TYPE (Local x_5_x2_1_ x_4_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Local» 117 1)) [v1_1; v1_2] ∧ BACKEND_COMMON_TRA_TYPE x_5_x2_1_ v1_1 ∧
      STRING_TYPE x_4_x2_2_ v1_2 -/
def SOURCE_TO_FLAT_VAR_NAME_TYPE : var_name → semanticPrimitives.v → Prop
  | Glob x_3_x1_1_ x_2_x1_2_ x_1_x1_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "Glob")) 117 0)) [v2_1, v2_2, v2_3] ∧
        BACKEND_COMMON_TRA_TYPE x_3_x1_1_ v2_1 ∧ NUM x_2_x1_2_ v2_2 ∧ SOURCE_TO_FLAT_GLOB_INFO_TYPE x_1_x1_3_ v2_3
  | Local x_5_x2_1_ x_4_x2_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Local")) 117 1)) [v1_1, v1_2] ∧
        BACKEND_COMMON_TRA_TYPE x_5_x2_1_ v1_1 ∧ STRING_TYPE x_4_x2_2_ v1_2

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    SOURCE_TO_FLAT_ENVIRONMENT_TYPE (environment x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Recordtypeenvironment» 118 0)) [v1_1; v1_2] ∧
      NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
        (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM))))) x_2_x1_1_ v1_1 ∧
      NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE x_1_x1_2_ v1_2 -/
def SOURCE_TO_FLAT_ENVIRONMENT_TYPE : environment → semanticPrimitives.v → Prop
  | { c := x_2_x1_1_, v := x_1_x1_2_ }, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeenvironment")) 118 0)) [v1_1, v1_2] ∧
        NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE
            (PAIR_TYPE NUM (OPTION_TYPE (PAIR_TYPE NUM (LIST_TYPE (PAIR_TYPE NUM NUM))))) x_2_x1_1_ v1_1 ∧
          NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE SOURCE_TO_FLAT_VAR_NAME_TYPE x_1_x1_2_ v1_2

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE (environment_store x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Recordtypeenvironment_store» 120 0)) [v1_1; v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧
      SPTREE_SPT_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE) x_1_x1_2_ v1_2 -/
def SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE : environment_store → semanticPrimitives.v → Prop
  | { next := x_2_x1_1_, env_gens := x_1_x1_2_ }, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeenvironment_store")) 120 0)) [v1_1, v1_2] ∧
        NUM x_2_x1_1_ v1_1 ∧ SPTREE_SPT_TYPE (SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE) x_1_x1_2_ v1_2

/- HOL4: ∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
    SOURCE_TO_FLAT_NEXT_INDICES_TYPE (next_indices x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Recordtypenext_indices» 114 0)) [v1_1; v1_2; v1_3] ∧ NUM x_3_x1_1_ v1_1 ∧
      NUM x_2_x1_2_ v1_2 ∧ NUM x_1_x1_3_ v1_3 -/
def SOURCE_TO_FLAT_NEXT_INDICES_TYPE : next_indices → semanticPrimitives.v → Prop
  | { vidx := x_3_x1_1_, tidx := x_2_x1_2_, eidx := x_1_x1_3_ }, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Recordtypenext_indices")) 114 0)) [v1_1, v1_2, v1_3] ∧
        NUM x_3_x1_1_ v1_1 ∧ NUM x_2_x1_2_ v1_2 ∧ NUM x_1_x1_3_ v1_3

/- HOL4: ∀x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_ v.
    SOURCE_TO_FLAT_CONFIG_TYPE (config x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Recordtypeconfig_2» 121 0)) [v1_1; v1_2; v1_3; v1_4] ∧
      SOURCE_TO_FLAT_NEXT_INDICES_TYPE x_4_x1_1_ v1_1 ∧ SOURCE_TO_FLAT_ENVIRONMENT_TYPE x_3_x1_2_ v1_2 ∧
      FLAT_PATTERN_CONFIG_TYPE x_2_x1_3_ v1_3 ∧ SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE x_1_x1_4_ v1_4 -/
def SOURCE_TO_FLAT_CONFIG_TYPE : source_to_flat.config → semanticPrimitives.v → Prop
  | { next := x_4_x1_1_, mod_env := x_3_x1_2_, pattern_cfg := x_2_x1_3_, envs := x_1_x1_4_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig_2")) 121 0)) [v1_1, v1_2, v1_3, v1_4] ∧
        SOURCE_TO_FLAT_NEXT_INDICES_TYPE x_4_x1_1_ v1_1 ∧
          SOURCE_TO_FLAT_ENVIRONMENT_TYPE x_3_x1_2_ v1_2 ∧
            FLAT_PATTERN_CONFIG_TYPE x_2_x1_3_ v1_3 ∧ SOURCE_TO_FLAT_ENVIRONMENT_STORE_TYPE x_1_x1_4_ v1_4

/- HOL4: ∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
    STACK_TO_LAB_CONFIG_TYPE (config x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Recordtypeconfig_9» 130 0)) [v1_1; v1_2; v1_3] ∧ SPTREE_SPT_TYPE NUM x_3_x1_1_ v1_1 ∧
      BOOL x_2_x1_2_ v1_2 ∧ BOOL x_1_x1_3_ v1_3 -/
def STACK_TO_LAB_CONFIG_TYPE : stack_to_lab.config → semanticPrimitives.v → Prop
  | { reg_names := x_3_x1_1_, jump := x_2_x1_2_, perf_calls := x_1_x1_3_ }, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig_9")) 130 0)) [v1_1, v1_2, v1_3] ∧
        SPTREE_SPT_TYPE NUM x_3_x1_1_ v1_1 ∧ BOOL x_2_x1_2_ v1_2 ∧ BOOL x_1_x1_3_ v1_3

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    WORD_TO_STACK_CONFIG_TYPE (config x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Recordtypeconfig_8» 129 0)) [v1_1; v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧
      SPTREE_SPT_TYPE NUM x_1_x1_2_ v1_2 -/
def WORD_TO_STACK_CONFIG_TYPE : word_to_stack.config → semanticPrimitives.v → Prop
  | { bitmaps_length := x_2_x1_1_, stack_frame_size := x_1_x1_2_ }, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig_8")) 129 0)) [v1_1, v1_2] ∧
        NUM x_2_x1_1_ v1_1 ∧ SPTREE_SPT_TYPE NUM x_1_x1_2_ v1_2

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    WORD_TO_WORD_CONFIG_TYPE (config x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Recordtypeconfig_7» 128 0)) [v1_1; v1_2] ∧ NUM x_2_x1_1_ v1_1 ∧
      LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)) x_1_x1_2_ v1_2 -/
def WORD_TO_WORD_CONFIG_TYPE : word_to_word.config → semanticPrimitives.v → Prop
  | { reg_alg := x_2_x1_1_, col_oracle := x_1_x1_2_ }, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeconfig_7")) 128 0)) [v1_1, v1_2] ∧
        NUM x_2_x1_1_ v1_1 ∧ LIST_TYPE (OPTION_TYPE (SPTREE_SPT_TYPE NUM)) x_1_x1_2_ v1_2

/- HOL4: ∀x_11_x1_1_ x_10_x1_2_ x_9_x1_3_ x_8_x1_4_ x_7_x1_5_ x_6_x1_6_ x_5_x1_7_ x_4_x1_8_ x_3_x1_9_ x_2_x1_10_ x_1_x1_11_ v.
    BACKEND_CONFIG_TYPE
      (config x_11_x1_1_ x_10_x1_2_ x_9_x1_3_ x_8_x1_4_ x_7_x1_5_ x_6_x1_6_ x_5_x1_7_ x_4_x1_8_ x_3_x1_9_ x_2_x1_10_
         x_1_x1_11_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11.
      v =
      Conv (SOME (TypeStamp «Recordtypeconfig_10» 132 0))
        [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7; v1_8; v1_9; v1_10; v1_11] ∧
      SOURCE_TO_FLAT_CONFIG_TYPE x_11_x1_1_ v1_1 ∧ CLOS_TO_BVL_CONFIG_TYPE x_10_x1_2_ v1_2 ∧
      BVL_TO_BVI_CONFIG_TYPE x_9_x1_3_ v1_3 ∧ DATA_TO_WORD_CONFIG_TYPE x_8_x1_4_ v1_4 ∧
      WORD_TO_WORD_CONFIG_TYPE x_7_x1_5_ v1_5 ∧ WORD_TO_STACK_CONFIG_TYPE x_6_x1_6_ v1_6 ∧
      STACK_TO_LAB_CONFIG_TYPE x_5_x1_7_ v1_7 ∧ LAB_TO_TARGET_CONFIG_TYPE x_4_x1_8_ v1_8 ∧
      LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) x_3_x1_9_ v1_9 ∧ PRESLANG_TAP_CONFIG_TYPE x_2_x1_10_ v1_10 ∧
      LIST_TYPE STRING_TYPE x_1_x1_11_ v1_11 -/
def BACKEND_CONFIG_TYPE : backend.config → semanticPrimitives.v → Prop
  | {
  source_conf := x_11_x1_1_, clos_conf := x_10_x1_2_, bvl_conf := x_9_x1_3_, data_conf := x_8_x1_4_,
  word_to_word_conf := x_7_x1_5_, word_conf := x_6_x1_6_, stack_conf := x_5_x1_7_, lab_conf := x_4_x1_8_,
  symbols := x_3_x1_9_, tap_conf := x_2_x1_10_, exported := x_1_x1_11_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8 v1_9 v1_10 v1_11,
      v =
          Conv (some (TypeStamp (implode (lit "Recordtypeconfig_10")) 132 0))
            [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7, v1_8, v1_9, v1_10, v1_11] ∧
        SOURCE_TO_FLAT_CONFIG_TYPE x_11_x1_1_ v1_1 ∧
          CLOS_TO_BVL_CONFIG_TYPE x_10_x1_2_ v1_2 ∧
            BVL_TO_BVI_CONFIG_TYPE x_9_x1_3_ v1_3 ∧
              DATA_TO_WORD_CONFIG_TYPE x_8_x1_4_ v1_4 ∧
                WORD_TO_WORD_CONFIG_TYPE x_7_x1_5_ v1_5 ∧
                  WORD_TO_STACK_CONFIG_TYPE x_6_x1_6_ v1_6 ∧
                    STACK_TO_LAB_CONFIG_TYPE x_5_x1_7_ v1_7 ∧
                      LAB_TO_TARGET_CONFIG_TYPE x_4_x1_8_ v1_8 ∧
                        LIST_TYPE (PAIR_TYPE STRING_TYPE (PAIR_TYPE NUM NUM)) x_3_x1_9_ v1_9 ∧
                          PRESLANG_TAP_CONFIG_TYPE x_2_x1_10_ v1_10 ∧ LIST_TYPE STRING_TYPE x_1_x1_11_ v1_11

/- HOL4: ∀n n0 b n1 n2 n3 b0 b1 s s0.
    BVL_TO_BVI_CONFIG_v (config n n0 b n1 n2 n3 b0 b1 s s0) =
    Conv (SOME (TypeStamp «Recordtypeconfig_5» 125 0))
      [NUM_v n; NUM_v n0; BOOL_v b; NUM_v n1; NUM_v n2; NUM_v n3; BOOL_v b0; BOOL_v b1;
       SPTREE_SPT_v (PAIR_v NUM_v BVL_EXP_v) s; SPTREE_SPT_v (PAIR_v NUM_v BVI_EXP_v) s0] -/
def BVL_TO_BVI_CONFIG_v : bvl_to_bvi.config → v
  | { inline_size_limit := n, exp_cut := n0, split_main_at_seq := b, next_name1 := n1, next_name2 := n2, next_name3 := n3, do_tailrec := b0, do_tmc := b1, inlines := s, bvi_inlines := s0 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_5")) 125 0))
      [NUM_v n, NUM_v n0, BOOL_v b, NUM_v n1, NUM_v n2, NUM_v n3, BOOL_v b0, BOOL_v b1,
        SPTREE_SPT_v (PAIR_v NUM_v BVL_EXP_v) s, SPTREE_SPT_v (PAIR_v NUM_v BVI_EXP_v) s0]

/- HOL4: (∀n0 n. CLOS_KNOWN_VAL_APPROX_v (ClosNoInline n n0) = Conv (SOME (TypeStamp «Closnoinline» 122 0)) [NUM_v n; NUM_v n0]) ∧
  (∀n1 n0 n e.
     CLOS_KNOWN_VAL_APPROX_v (Clos n n0 e n1) =
     Conv (SOME (TypeStamp «Clos» 122 1)) [NUM_v n; NUM_v n0; CLOSLANG_EXP_v e; NUM_v n1]) ∧
  (∀n l.
     CLOS_KNOWN_VAL_APPROX_v (Tuple n l) =
     Conv (SOME (TypeStamp «Tuple» 122 2)) [NUM_v n; CLOS_KNOWN_VAL_APPROX_v_aux_1 l]) ∧
  (∀i. CLOS_KNOWN_VAL_APPROX_v (Int i) = Conv (SOME (TypeStamp «Int» 122 3)) [INT_v i]) ∧
  CLOS_KNOWN_VAL_APPROX_v Other = Conv (SOME (TypeStamp «Other» 122 4)) [] ∧
  CLOS_KNOWN_VAL_APPROX_v Impossible = Conv (SOME (TypeStamp «Impossible» 122 5)) [] ∧
  CLOS_KNOWN_VAL_APPROX_v_aux_1 [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀t h.
    CLOS_KNOWN_VAL_APPROX_v_aux_1 (h::t) =
    Conv (SOME (TypeStamp «::» 1 1)) [CLOS_KNOWN_VAL_APPROX_v h; CLOS_KNOWN_VAL_APPROX_v_aux_1 t] -/
mutual
def CLOS_KNOWN_VAL_APPROX_v : val_approx → v
  | ClosNoInline n n0 => Conv (some (TypeStamp (implode (lit "Closnoinline")) 122 0)) [NUM_v n, NUM_v n0]
  | Clos n n0 e n1 =>
    Conv (some (TypeStamp (implode (lit "Clos")) 122 1)) [NUM_v n, NUM_v n0, CLOSLANG_EXP_v e, NUM_v n1]
  | Tuple n l =>
    Conv (some (TypeStamp (implode (lit "Tuple")) 122 2)) [NUM_v n, CLOS_KNOWN_VAL_APPROX_v_aux_1 l]
  | val_approx.Int i => Conv (some (TypeStamp (implode (lit "Int")) 122 3)) [INT_v i]
  | Other => Conv (some (TypeStamp (implode (lit "Other")) 122 4)) []
  | Impossible => Conv (some (TypeStamp (implode (lit "Impossible")) 122 5)) []
def CLOS_KNOWN_VAL_APPROX_v_aux_1 : List val_approx → v
  | [] => Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []
  | h :: t =>
    Conv (some (TypeStamp (implode (lit "::")) 1 1)) [CLOS_KNOWN_VAL_APPROX_v h, CLOS_KNOWN_VAL_APPROX_v_aux_1 t]
end

/- HOL4: ∀n n0 n1 s.
    CLOS_KNOWN_CONFIG_v (config n n0 n1 s) =
    Conv (SOME (TypeStamp «Recordtypeconfig_3» 123 0))
      [NUM_v n; NUM_v n0; NUM_v n1; SPTREE_SPT_v CLOS_KNOWN_VAL_APPROX_v s] -/
def CLOS_KNOWN_CONFIG_v : clos_known.config → v
  | { inline_max_body_size := n, inline_factor := n0, initial_inline_factor := n1, val_approx_spt := s } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_3")) 123 0))
      [NUM_v n, NUM_v n0, NUM_v n1, SPTREE_SPT_v CLOS_KNOWN_VAL_APPROX_v s]

/- HOL4: ∀n n0 b $o b0 p n1.
    CLOS_TO_BVL_CONFIG_v (config n n0 b $o b0 p n1) =
    Conv (SOME (TypeStamp «Recordtypeconfig_4» 124 0))
      [NUM_v n; NUM_v n0; BOOL_v b; OPTION_v CLOS_KNOWN_CONFIG_v $o; BOOL_v b0;
       PAIR_v (SPTREE_SPT_v UNIT_v) (LIST_v (PAIR_v NUM_v (PAIR_v NUM_v CLOSLANG_EXP_v))) p; NUM_v n1] -/
def CLOS_TO_BVL_CONFIG_v : clos_to_bvl.config → v
  | { next_loc := n, start := n0, do_mti := b, known_conf := o, do_call := b0, call_state := p, max_app := n1 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_4")) 124 0))
      [NUM_v n, NUM_v n0, BOOL_v b, OPTION_v CLOS_KNOWN_CONFIG_v o, BOOL_v b0,
        PAIR_v (SPTREE_SPT_v UNIT_v) (LIST_v (PAIR_v NUM_v (PAIR_v NUM_v CLOSLANG_EXP_v))) p, NUM_v n1]

/- HOL4: ASM_ARCH_WIDTH_v Arch32 = Conv (SOME (TypeStamp «Arch32» 102 0)) [] ∧
  ASM_ARCH_WIDTH_v Arch64 = Conv (SOME (TypeStamp «Arch64» 102 1)) [] -/
def ASM_ARCH_WIDTH_v : arch_width → v
  | Arch32 => Conv (some (TypeStamp (implode (lit "Arch32")) 102 0)) []
  | Arch64 => Conv (some (TypeStamp (implode (lit "Arch64")) 102 1)) []

/- HOL4: DATA_TO_WORD_GC_KIND_v None = Conv (SOME (TypeStamp «None_1» 126 0)) [] ∧
  DATA_TO_WORD_GC_KIND_v Simple = Conv (SOME (TypeStamp «Simple» 126 1)) [] ∧
  ∀l. DATA_TO_WORD_GC_KIND_v (Generational l) = Conv (SOME (TypeStamp «Generational» 126 2)) [LIST_v NUM_v l] -/
def DATA_TO_WORD_GC_KIND_v : gc_kind → v
  | None => Conv (some (TypeStamp (implode (lit "None_1")) 126 0)) []
  | Simple => Conv (some (TypeStamp (implode (lit "Simple")) 126 1)) []
  | Generational l => Conv (some (TypeStamp (implode (lit "Generational")) 126 2)) [LIST_v NUM_v l]

/- HOL4: ∀n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g.
    DATA_TO_WORD_CONFIG_v (config n n0 n1 n2 a b b0 b1 b2 b3 b4 b5 b6 g) =
    Conv (SOME (TypeStamp «Recordtypeconfig_6» 127 0))
      [NUM_v n; NUM_v n0; NUM_v n1; NUM_v n2; ASM_ARCH_WIDTH_v a; BOOL_v b; BOOL_v b0; BOOL_v b1; BOOL_v b2; BOOL_v b3;
       BOOL_v b4; BOOL_v b5; BOOL_v b6; DATA_TO_WORD_GC_KIND_v g] -/
def DATA_TO_WORD_CONFIG_v : data_to_word.config → v
  | {
  tag_bits := n, len_bits := n0, pad_bits := n1, len_size := n2, arch_width := a, has_div := b, has_longdiv := b0,
  has_imul := b1, has_idiv := b2, has_fp_ops := b3, has_fp_tern := b4, be := b5, call_empty_ffi := b6, gc_kind := g } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_6")) 127 0))
      [NUM_v n, NUM_v n0, NUM_v n1, NUM_v n2, ASM_ARCH_WIDTH_v a, BOOL_v b, BOOL_v b0, BOOL_v b1, BOOL_v b2, BOOL_v b3,
        BOOL_v b4, BOOL_v b5, BOOL_v b6, DATA_TO_WORD_GC_KIND_v g]

/- HOL4: FFI_SHMEM_OP_v MappedRead = Conv (SOME (TypeStamp «Mappedread» 110 0)) [] ∧
  FFI_SHMEM_OP_v MappedWrite = Conv (SOME (TypeStamp «Mappedwrite» 110 1)) [] -/
def FFI_SHMEM_OP_v : shmem_op → v
  | MappedRead => Conv (some (TypeStamp (implode (lit "Mappedread")) 110 0)) []
  | MappedWrite => Conv (some (TypeStamp (implode (lit "Mappedwrite")) 110 1)) []

/- HOL4: (∀m. FFI_FFINAME_v (ExtCall m) = Conv (SOME (TypeStamp «Extcall» 111 0)) [STRING_v m]) ∧
  ∀s. FFI_FFINAME_v (SharedMem s) = Conv (SOME (TypeStamp «Sharedmem» 111 1)) [FFI_SHMEM_OP_v s] -/
def FFI_FFINAME_v : ffiname → v
  | ExtCall m => Conv (some (TypeStamp (implode (lit "Extcall")) 111 0)) [STRING_v m]
  | SharedMem s => Conv (some (TypeStamp (implode (lit "Sharedmem")) 111 1)) [FFI_SHMEM_OP_v s]

/- HOL4: ∀n c n0 i n1 n2.
    LAB_TO_TARGET_SHMEM_INFO_NUM_v (shmem_info_num n c n0 i n1 n2) =
    Conv (SOME (TypeStamp «Recordtypeshmem_info_num» 112 0)) [NUM_v n; WORD_v c; NUM_v n0; INT_v i; NUM_v n1; NUM_v n2] -/
def LAB_TO_TARGET_SHMEM_INFO_NUM_v : shmem_info_num → v
  | { entry_pc := n, nbytes := c, addr_reg := n0, addr_off := i, reg := n1, exit_pc := n2 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeshmem_info_num")) 112 0))
      [NUM_v n, WORD_v c, NUM_v n0, INT_v i, NUM_v n1, NUM_v n2]

/- HOL4: ∀s l n n0 $o l0 n1.
    LAB_TO_TARGET_CONFIG_v (config s l n n0 $o l0 n1) =
    Conv (SOME (TypeStamp «Recordtypeconfig» 113 0))
      [SPTREE_SPT_v (SPTREE_SPT_v NUM_v) s; LIST_v (PAIR_v STRING_v (PAIR_v NUM_v NUM_v)) l; NUM_v n; NUM_v n0;
       OPTION_v (LIST_v FFI_FFINAME_v) $o; LIST_v LAB_TO_TARGET_SHMEM_INFO_NUM_v l0; NUM_v n1] -/
def LAB_TO_TARGET_CONFIG_v : lab_to_target.config → v
  | { labels := s, sec_pos_len := l, pos := n, init_clock := n0, ffi_names := o, shmem_extra := l0, hash_size := n1 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig")) 113 0))
      [SPTREE_SPT_v (SPTREE_SPT_v NUM_v) s, LIST_v (PAIR_v STRING_v (PAIR_v NUM_v NUM_v)) l, NUM_v n, NUM_v n0,
        OPTION_v (LIST_v FFI_FFINAME_v) o, LIST_v LAB_TO_TARGET_SHMEM_INFO_NUM_v l0, NUM_v n1]

/- HOL4: ∀b. PRESLANG_TAP_CONFIG_v (tap_config b) = Conv (SOME (TypeStamp «Recordtypetap_config» 131 0)) [BOOL_v b] -/
def PRESLANG_TAP_CONFIG_v : tap_config → v
  | { explore_flag := b } =>
    Conv (some (TypeStamp (implode (lit "Recordtypetap_config")) 131 0)) [BOOL_v b]

/- HOL4: ∀n. FLAT_PATTERN_CONFIG_v (config n) = Conv (SOME (TypeStamp «Recordtypeconfig_1» 119 0)) [NUM_v n] -/
def FLAT_PATTERN_CONFIG_v : flat_pattern.config → v
  | { pat_heuristic := n } => Conv (some (TypeStamp (implode (lit "Recordtypeconfig_1")) 119 0)) [NUM_v n]

/- HOL4: (∀t_'w_v t_'n_v t_'m_v l0 l.
     NAMESPACE_NAMESPACE_v t_'m_v t_'n_v t_'w_v (Bind l0 l) =
     Conv (SOME (TypeStamp «Bind_1» 115 0))
       [LIST_v (PAIR_v t_'n_v t_'w_v) l0; NAMESPACE_NAMESPACE_v_aux_1 t_'m_v t_'n_v t_'w_v l]) ∧
  (∀t_'w_v t_'n_v t_'m_v. NAMESPACE_NAMESPACE_v_aux_1 t_'m_v t_'n_v t_'w_v [] = Conv (SOME (TypeStamp «[]» 1 0)) []) ∧
  (∀t_'w_v t_'n_v t_'m_v t h.
     NAMESPACE_NAMESPACE_v_aux_1 t_'m_v t_'n_v t_'w_v (h::t) =
     Conv (SOME (TypeStamp «::» 1 1))
       [NAMESPACE_NAMESPACE_v_aux_2 t_'m_v t_'n_v t_'w_v h; NAMESPACE_NAMESPACE_v_aux_1 t_'m_v t_'n_v t_'w_v t]) ∧
  ∀t_'w_v t_'n_v t_'m_v p_2 p_1.
    NAMESPACE_NAMESPACE_v_aux_2 t_'m_v t_'n_v t_'w_v (p_1,p_2) =
    Conv NONE [t_'m_v p_1; NAMESPACE_NAMESPACE_v t_'m_v t_'n_v t_'w_v p_2] -/
mutual
def NAMESPACE_NAMESPACE_v {m n w : Type} : (m → v) → (n → v) → (w → v) → «namespace».namespace m n w → v
  | t_'m_v, t_'n_v, t_'w_v, «namespace».Bind l0 l =>
    Conv (some (TypeStamp (implode (lit "Bind_1")) 115 0))
      [LIST_v (PAIR_v t_'n_v t_'w_v) l0, NAMESPACE_NAMESPACE_v_aux_1 t_'m_v t_'n_v t_'w_v l]
def NAMESPACE_NAMESPACE_v_aux_1 {m n w : Type} : (m → v) → (n → v) → (w → v) → List (m × «namespace».namespace m n w) → v
  | t_'m_v, t_'n_v, t_'w_v, [] => Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []
  | t_'m_v, t_'n_v, t_'w_v, h :: t =>
    Conv (some (TypeStamp (implode (lit "::")) 1 1))
      [NAMESPACE_NAMESPACE_v_aux_2 t_'m_v t_'n_v t_'w_v h, NAMESPACE_NAMESPACE_v_aux_1 t_'m_v t_'n_v t_'w_v t]
def NAMESPACE_NAMESPACE_v_aux_2 {m n w : Type} : (m → v) → (n → v) → (w → v) → m × «namespace».namespace m n w → v
  | t_'m_v, t_'n_v, t_'w_v, (p_1, p_2) =>
    Conv none [t_'m_v p_1, NAMESPACE_NAMESPACE_v t_'m_v t_'n_v t_'w_v p_2]
end

/- HOL4: SOURCE_TO_FLAT_GLOB_INFO_v NoInfo = Conv (SOME (TypeStamp «Noinfo» 116 0)) [] ∧
  (∀l. SOURCE_TO_FLAT_GLOB_INFO_v (InfoLit l) = Conv (SOME (TypeStamp «Infolit» 116 1)) [LIT_v l]) ∧
  ∀n $o. SOURCE_TO_FLAT_GLOB_INFO_v (InfoPrim n $o) = Conv (SOME (TypeStamp «Infoprim» 116 2)) [NUM_v n; OP_v $o] -/
def SOURCE_TO_FLAT_GLOB_INFO_v : glob_info → v
  | NoInfo => Conv (some (TypeStamp (implode (lit "Noinfo")) 116 0)) []
  | InfoLit l => Conv (some (TypeStamp (implode (lit "Infolit")) 116 1)) [LIT_v l]
  | InfoPrim n o => Conv (some (TypeStamp (implode (lit "Infoprim")) 116 2)) [NUM_v n, OP_v o]

/- HOL4: (∀t n g.
     SOURCE_TO_FLAT_VAR_NAME_v (Glob t n g) =
     Conv (SOME (TypeStamp «Glob» 117 0)) [BACKEND_COMMON_TRA_v t; NUM_v n; SOURCE_TO_FLAT_GLOB_INFO_v g]) ∧
  ∀t m.
    SOURCE_TO_FLAT_VAR_NAME_v (Local t m) = Conv (SOME (TypeStamp «Local» 117 1)) [BACKEND_COMMON_TRA_v t; STRING_v m] -/
def SOURCE_TO_FLAT_VAR_NAME_v : var_name → v
  | Glob t n g =>
    Conv (some (TypeStamp (implode (lit "Glob")) 117 0)) [BACKEND_COMMON_TRA_v t, NUM_v n, SOURCE_TO_FLAT_GLOB_INFO_v g]
  | Local t m => Conv (some (TypeStamp (implode (lit "Local")) 117 1)) [BACKEND_COMMON_TRA_v t, STRING_v m]

/- HOL4: ∀n n0.
    SOURCE_TO_FLAT_ENVIRONMENT_v (environment n n0) =
    Conv (SOME (TypeStamp «Recordtypeenvironment» 118 0))
      [NAMESPACE_NAMESPACE_v STRING_v STRING_v (PAIR_v NUM_v (OPTION_v (PAIR_v NUM_v (LIST_v (PAIR_v NUM_v NUM_v))))) n;
       NAMESPACE_NAMESPACE_v STRING_v STRING_v SOURCE_TO_FLAT_VAR_NAME_v n0] -/
def SOURCE_TO_FLAT_ENVIRONMENT_v : environment → v
  | { c := n, v := n0 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeenvironment")) 118 0))
      [NAMESPACE_NAMESPACE_v STRING_v STRING_v (PAIR_v NUM_v (OPTION_v (PAIR_v NUM_v (LIST_v (PAIR_v NUM_v NUM_v))))) n,
        NAMESPACE_NAMESPACE_v STRING_v STRING_v SOURCE_TO_FLAT_VAR_NAME_v n0]

/- HOL4: ∀n s.
    SOURCE_TO_FLAT_ENVIRONMENT_STORE_v (environment_store n s) =
    Conv (SOME (TypeStamp «Recordtypeenvironment_store» 120 0))
      [NUM_v n; SPTREE_SPT_v (SPTREE_SPT_v SOURCE_TO_FLAT_ENVIRONMENT_v) s] -/
def SOURCE_TO_FLAT_ENVIRONMENT_STORE_v : environment_store → v
  | { next := n, env_gens := s } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeenvironment_store")) 120 0))
      [NUM_v n, SPTREE_SPT_v (SPTREE_SPT_v SOURCE_TO_FLAT_ENVIRONMENT_v) s]

/- HOL4: ∀n n0 n1.
    SOURCE_TO_FLAT_NEXT_INDICES_v (next_indices n n0 n1) =
    Conv (SOME (TypeStamp «Recordtypenext_indices» 114 0)) [NUM_v n; NUM_v n0; NUM_v n1] -/
def SOURCE_TO_FLAT_NEXT_INDICES_v : next_indices → v
  | { vidx := n, tidx := n0, eidx := n1 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypenext_indices")) 114 0)) [NUM_v n, NUM_v n0, NUM_v n1]

/- HOL4: ∀n e c e0.
    SOURCE_TO_FLAT_CONFIG_v (config n e c e0) =
    Conv (SOME (TypeStamp «Recordtypeconfig_2» 121 0))
      [SOURCE_TO_FLAT_NEXT_INDICES_v n; SOURCE_TO_FLAT_ENVIRONMENT_v e; FLAT_PATTERN_CONFIG_v c;
       SOURCE_TO_FLAT_ENVIRONMENT_STORE_v e0] -/
def SOURCE_TO_FLAT_CONFIG_v : source_to_flat.config → v
  | { next := n, mod_env := e, pattern_cfg := c, envs := e0 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_2")) 121 0))
      [SOURCE_TO_FLAT_NEXT_INDICES_v n, SOURCE_TO_FLAT_ENVIRONMENT_v e, FLAT_PATTERN_CONFIG_v c,
        SOURCE_TO_FLAT_ENVIRONMENT_STORE_v e0]

/- HOL4: ∀s b b0.
    STACK_TO_LAB_CONFIG_v (config s b b0) =
    Conv (SOME (TypeStamp «Recordtypeconfig_9» 130 0)) [SPTREE_SPT_v NUM_v s; BOOL_v b; BOOL_v b0] -/
def STACK_TO_LAB_CONFIG_v : stack_to_lab.config → v
  | { reg_names := s, jump := b, perf_calls := b0 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_9")) 130 0)) [SPTREE_SPT_v NUM_v s, BOOL_v b, BOOL_v b0]

/- HOL4: ∀n s.
    WORD_TO_STACK_CONFIG_v (config n s) =
    Conv (SOME (TypeStamp «Recordtypeconfig_8» 129 0)) [NUM_v n; SPTREE_SPT_v NUM_v s] -/
def WORD_TO_STACK_CONFIG_v : word_to_stack.config → v
  | { bitmaps_length := n, stack_frame_size := s } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_8")) 129 0)) [NUM_v n, SPTREE_SPT_v NUM_v s]

/- HOL4: ∀n l.
    WORD_TO_WORD_CONFIG_v (config n l) =
    Conv (SOME (TypeStamp «Recordtypeconfig_7» 128 0)) [NUM_v n; LIST_v (OPTION_v (SPTREE_SPT_v NUM_v)) l] -/
def WORD_TO_WORD_CONFIG_v : word_to_word.config → v
  | { reg_alg := n, col_oracle := l } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_7")) 128 0)) [NUM_v n, LIST_v (OPTION_v (SPTREE_SPT_v NUM_v)) l]

/- HOL4: ∀c c0 c1 c2 c3 c4 c5 c6 l t l0.
    BACKEND_CONFIG_v (config c c0 c1 c2 c3 c4 c5 c6 l t l0) =
    Conv (SOME (TypeStamp «Recordtypeconfig_10» 132 0))
      [SOURCE_TO_FLAT_CONFIG_v c; CLOS_TO_BVL_CONFIG_v c0; BVL_TO_BVI_CONFIG_v c1; DATA_TO_WORD_CONFIG_v c2;
       WORD_TO_WORD_CONFIG_v c3; WORD_TO_STACK_CONFIG_v c4; STACK_TO_LAB_CONFIG_v c5; LAB_TO_TARGET_CONFIG_v c6;
       LIST_v (PAIR_v STRING_v (PAIR_v NUM_v NUM_v)) l; PRESLANG_TAP_CONFIG_v t; LIST_v STRING_v l0] -/
def BACKEND_CONFIG_v : backend.config → v
  | {
  source_conf := c, clos_conf := c0, bvl_conf := c1, data_conf := c2, word_to_word_conf := c3, word_conf := c4,
  stack_conf := c5, lab_conf := c6, symbols := l, tap_conf := t, exported := l0 } =>
    Conv (some (TypeStamp (implode (lit "Recordtypeconfig_10")) 132 0))
      [SOURCE_TO_FLAT_CONFIG_v c, CLOS_TO_BVL_CONFIG_v c0, BVL_TO_BVI_CONFIG_v c1, DATA_TO_WORD_CONFIG_v c2,
        WORD_TO_WORD_CONFIG_v c3, WORD_TO_STACK_CONFIG_v c4, STACK_TO_LAB_CONFIG_v c5, LAB_TO_TARGET_CONFIG_v c6,
        LIST_v (PAIR_v STRING_v (PAIR_v NUM_v NUM_v)) l, PRESLANG_TAP_CONFIG_v t, LIST_v STRING_v l0]

end from_labProg

namespace from_labProg
open HOL
open asm (asm asm_config)
open ffi (ffiname)
open labLang (line sec)
open lab_to_target (config remove_labels)
open monadic_enc64 (enc_state_64)

/- HOL4: b ≠ [] ∧ x ⇔ if b = [] then F else x -/
theorem NOT_NIL_AND_LEMMA {α : Type} (b : List α) (x : Prop) : (¬b = [] ∧ x) = if b = [] then False else x := by
  by_cases h : b = [] <;> simp [h]

/- HOL4: ∀a b c d e. d ≠ 0 ⇒ monadic_enc64_enc_line_hash_64_ls_side a b c d e ⇔ T -/
theorem monadic_enc64_enc_line_hash_64_ls_side_def (a : enc_state_64) (b : asm → List (word (Fin 8))) (c : Nat) (d : Nat) (e : List line) :
    (¬d = 0 → monadic_enc64_enc_line_hash_64_ls_side a b c d e) = True := by
  apply eq_true
  intro hd
  induction e generalizing a with
  | nil =>
    rw [monadic_enc64_enc_line_hash_64_ls_side]
    intro _ _ h
    cases h
  | cons l ls ih =>
    rw [monadic_enc64_enc_line_hash_64_ls_side]
    rintro _ _ h
    cases h
    constructor
    · simp [monadic_enc64_enc_line_hash_64_side, monadic_enc64_lookup_ins_table_64_side,
        monadic_enc_hash_asm_side, monadic_enc_hash_inst_side, monadic_enc_hash_arith_side,
        monadic_enc_hash_reg_imm_side, hd]
    · exact fun _ _ => ih _

/- HOL4: ∀a b c d e. d ≠ 0 ⇒ monadic_enc64_enc_sec_hash_64_ls_side a b c d e ⇔ T -/
theorem monadic_enc64_enc_sec_hash_64_ls_side_def (a : enc_state_64) (b : asm → List (word (Fin 8))) (c : Nat) (d : Nat) (e : List sec) :
    (¬d = 0 → monadic_enc64_enc_sec_hash_64_ls_side a b c d e) = True := by
  apply eq_true
  intro hd
  induction e generalizing a with
  | nil =>
    rw [monadic_enc64_enc_sec_hash_64_ls_side]
    intro _ _ h
    cases h
  | cons s ss ih =>
    rw [monadic_enc64_enc_sec_hash_64_ls_side]
    rintro _ _ h
    cases h
    intro n ls m _
    exact ⟨of_eq_true (monadic_enc64_enc_line_hash_64_ls_side_def a b c d ls) hd,
      fun _ _ => ih _⟩

/- HOL4: monadic_enc64_enc_secs_64_side a b c ⇔ T -/
theorem monadic_enc64_enc_secs_64_side_def (a : asm → List (word (Fin 8))) (b : Nat) (c : List sec) :
    monadic_enc64_enc_secs_64_side a b c = True := by
  rfl

/- HOL4: ∀w. -w = 0w − w -/
theorem word_2compl_eq {α : Type} (w : word α) : word_2comp w = word_sub (n2w 0) w := by
  change -w = 0#(dimindex α) - w
  simp

/- HOL4: remove_labels_hash c.init_clock ac c.pos c.labels ffis c.hash_size sec_list = remove_labels c.init_clock ac c.pos c.labels ffis sec_list -/
theorem remove_labels_hash_correct (c : config) (ac : asm_config) (ffis : List ffiname) (sec_list : List sec) :
    remove_labels_hash (config.init_clock c) ac (config.pos c) (config.labels c) ffis (config.hash_size c) sec_list =
      remove_labels (config.init_clock c) ac (config.pos c) (config.labels c) ffis sec_list := by
  unfold remove_labels_hash remove_labels
  apply congrArg
  let n := if c.hash_size = 0 then 1 else c.hash_size
  have hn : 0 < n := by unfold n; split <;> omega
  obtain ⟨t, ht, _⟩ := Aux.M16PartZ.cachedSections (enc := ac.encode)
    (ac.encode (.Inst .Skip)).length sec_list hn _ (Aux.M16PartZ.emptyCache n)
  unfold n at ht
  simp only [monadic_enc64.enc_secs_64, monadic_enc64.enc_secs_64_aux,
    monadic_enc64.run_ienc_state_64, monadic_enc64.enc_sec_hash_64_ls_full,
    ml_monadBase.run, K, LENGTH, ht]
  rfl

end from_labProg
