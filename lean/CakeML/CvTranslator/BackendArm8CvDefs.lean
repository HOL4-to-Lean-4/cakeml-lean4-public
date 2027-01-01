import CakeML.Prelude.M22Library
import CakeML.CvTranslator.BackendCv
import CakeML.CvTranslator.BackendWordCv
import CakeML.Compiler.Backend.CvCompute.BackendArm8
import CakeML.L3MachineCode.Arm8.Model.Arm8
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.CvTranslator.ToDataCv
import CakeML.Compiler.Backend.Arm8.ExportArm8
import CakeML.Compiler.Backend.Arm8.Arm8Config
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordAlloc
import CakeML.Compiler.Backend.WordCopy
import CakeML.Compiler.Backend.WordCse
import CakeML.Compiler.Backend.WordInst
import CakeML.Compiler.Backend.WordSimp
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.WordUnreach

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_arm8_cv
open HOL
open arm8 (LoadStore MemOp)
open arm8_target (arm8_enc)
open asm (ARMv8 Arith Binop Imm Inst Reg Xor arch_width arch_width_bits arch_wordsize architecture arith asm binop cmp inst int_offset_ok reg_imm)
open ast (shift)
open backend_arm8 (comp_arm8 compile_prog_arm8 enc_lines_again_arm8 enc_secs_again_arm8 get_forced_arm8 inst_select_arm8 inst_select_exp_arm8 word_alloc_inlogic_arm8)
open backend_common (metadata)
open export_arm8 (export_func)
open ffi (ffiname)
open labLang (Asm LabAsm Label Section asm_or_shmem asm_with_lab line sec)
open lab_to_target (compute_labels_alt get_jump_offset lab_inst)
open misc (app_list)
open mlstring (mlstring)
open stackLang (Skip store_name)
open wordLang (Call Const If Load Lookup Loop MustTerminate Op Shift Var exp max_var)
open word_alloc (full_ssa_cc_trans remove_dead_prog)
open word_copy (copy_prop)
open word_cse (word_common_subexp_elim)
open word_inst (is_Lookup_CurrHeap three_to_two_reg_prog)
open word_simp (compile_exp int_unsigned)
open word_to_stack (PopHandler call_dest copy_ret perf_call_prefix perf_call_suffix wLive wReg1)
open word_unreach (remove_unreach)

/- HOL4: ∀i. (∀v0.
         i = LoadLiteral@32 v0 ⇒
         ∀v0' v1.
           v0 = (v0',v1) ⇒
           ∀v0 v1'.
             v1 = (v0,v1') ⇒
             ∀v0' v1''.
               v1' = (v0',v1'') ⇒
               ∀v0'' v1'.
                 v1'' = (v0'',v1') ⇒
                 ∀v. v = (20 >< 2) v0'' ⇒
                     ∀v'.
                       v' =
                       (case v0 of
                          MemOp_LOAD => if v0' then SOME 2w else SOME 0w
                        | MemOp_STORE => NONE
                        | MemOp_PREFETCH => if v0' then NONE else SOME 3w) ⇒
                       IS_SOME v' ∧
                       v0'' = (let v11 = v @@ 0w in (if word_msb v11 then -1w ≪ dimindex (:21) else 0w) + w2w v11) ⇒
                       v' ≠ NONE) ⇒
      e_load_store_pre i -/
inductive e_load_store_pre : LoadStore → Prop where
  | rule1 : ∀ (i : LoadStore),
        (∀ (v0 : word (Fin 32) × MemOp × Prop × word (Fin 64) × word (Fin 5)),
            i = LoadStore.«LoadLiteral@32» v0 →
              ∀ (v0' : word (Fin 32)) (v1 : MemOp × Prop × word (Fin 64) × word (Fin 5)),
                v0 = (v0', v1) →
                  ∀ (v0 : MemOp) (v1' : Prop × word (Fin 64) × word (Fin 5)),
                    v1 = (v0, v1') →
                      ∀ (v0' : Prop) (v1'' : word (Fin 64) × word (Fin 5)),
                        v1' = (v0', v1'') →
                          ∀ (v0'' : word (Fin 64)) (v1' : word (Fin 5)),
                            v1'' = (v0'', v1') →
                              ∀ (v : word (Fin 19)),
                                v = word_extract 20 2 v0'' →
                                  ∀ (v' : Option (word (Fin 2))),
                                    (v' =
                                        match v0 with
                                        | .MemOp_LOAD => if v0' then some (n2w 2) else some (n2w 0)
                                        | .MemOp_STORE => none
                                        | .MemOp_PREFETCH => if v0' then none else some (n2w 3)) →
                                      (IS_SOME v' ∧
                                          v0'' =
                                            let v11 := (word_concat v (n2w 0 : word (Fin 2)) : word (Fin 21));
                                            word_add
                                              (if word_msb v11 then word_lsl (word_2comp (n2w 1)) (dimindex (Fin 21))
                                              else n2w 0)
                                              (w2w v11)) →
                                        ¬v' = none) →
          e_load_store_pre i

/- HOL4: ∀w. CountTrailing_T w = if w = 0w then 0 else if word_bit 0 w then 0 else 1 + CountTrailing_T (w ⋙ 1) -/
def CountTrailing_T {α : Type} : word α → Nat
  | w => if w = n2w 0 then 0 else if word_bit 0 w then 0 else (1 : Nat) + CountTrailing_T (word_lsr w 1)
  termination_by x => w2n x
  decreasing_by exact w2n_lsr_lt _ (by assumption)

/- HOL4: ∀w. CountTrailing_F w = if ¬word_bit 0 w then 0 else 1 + CountTrailing_F (w ⋙ 1) -/
theorem Aux.ne_zero_of_word_bit {α : Type} (w : word α) (h : word_bit 0 w) : ¬w = n2w 0 := by
  intro h0
  subst h0
  simp [word_bit, fcp_index, n2w] at h
def CountTrailing_F {α : Type} : word α → Nat
  | w => if ¬word_bit 0 w then 0 else (1 : Nat) + CountTrailing_F (word_lsr w 1)
  termination_by x => w2n x
  decreasing_by exact w2n_lsr_lt _ (Aux.ne_zero_of_word_bit _ (Classical.not_not.mp (by assumption)))

/- HOL4: ∀v. (v = And ∨ v = Or ∨ v = Xor) ∧ v ≠ Add ∧ v ≠ Sub ⇒ bop_enc_pre v -/
inductive bop_enc_pre : binop → Prop where
  | rule1 : ∀ (v : binop), (v = asm.And ∨ v = asm.Or ∨ v = Xor) ∧ ¬v = asm.Add ∧ ¬v = asm.Sub → bop_enc_pre v

/- HOL4: ∀v. (∀v0.
         v = Inst v0 ⇒
         ∀v0'.
           v0 = Arith v0' ⇒
           ∀v0'' v1 v2 v3.
             v0' = Binop v0'' v1 v2 v3 ⇒
             (∀v0'.
                v3 = Reg v0' ⇒
                (v0'' = And ⇒ bop_enc_pre And) ∧ (v0'' = Or ⇒ bop_enc_pre Or) ∧ (v0'' = Xor ⇒ bop_enc_pre Xor)) ∧
             ∀v0'. v3 = Imm v0' ⇒ (v0'' = And ⇒ bop_enc_pre And) ∧ (v0'' = Or ⇒ bop_enc_pre Or)) ⇒
      arm8_ast_pre v -/
inductive arm8_ast_pre : asm → Prop where
  | rule1 : ∀ (v : asm),
        (∀ (v0 : inst),
            v = Inst v0 →
              ∀ (v0' : arith),
                v0 = Arith v0' →
                  ∀ (v0'' : binop) (v1 v2 : Nat) (v3 : reg_imm),
                    v0' = Binop v0'' v1 v2 v3 →
                      (∀ (v0' : Nat),
                          v3 = Reg v0' →
                            (v0'' = asm.And → bop_enc_pre asm.And) ∧
                              (v0'' = asm.Or → bop_enc_pre asm.Or) ∧ (v0'' = Xor → bop_enc_pre Xor)) ∧
                        ∀ (v0' : Int),
                          v3 = Imm v0' → (v0'' = asm.And → bop_enc_pre asm.And) ∧ (v0'' = asm.Or → bop_enc_pre asm.Or)) →
          arm8_ast_pre v

/- HOL4: ∀perf k v bitmaps.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0 v1''.
           v1' = (v0,v1'') ⇒
           ∀v0' v1'³'.
             v1'' = (v0',v1'³') ⇒
             ∀v. v = compile_prog_arm8 perf v0' v0 k bitmaps ⇒
                 ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ compile_word_to_stack_arm8_pre perf k v1 v1'') ⇒
    compile_word_to_stack_arm8_pre perf k v bitmaps -/
inductive compile_word_to_stack_arm8_pre : Prop → Nat → List (Nat × Nat × wordLang.prog × metadata) → app_list Nat × Nat → Prop where
  | rule1 : ∀ (perf : Prop) (k : Nat) (v : List (Nat × Nat × wordLang.prog × metadata)) (bitmaps : app_list Nat × Nat),
        (∀ (v0 : Nat × Nat × wordLang.prog × metadata) (v1 : List (Nat × Nat × wordLang.prog × metadata)),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : Nat × wordLang.prog × metadata),
                v0 = (v0', v1') →
                  ∀ (v0 : Nat) (v1'' : wordLang.prog × metadata),
                    v1' = (v0, v1'') →
                      ∀ (v0' : wordLang.prog) (v1''' : metadata),
                        v1'' = (v0', v1''') →
                          ∀ (v : stackLang.prog × Nat × app_list Nat × Nat),
                            v = compile_prog_arm8 perf v0' v0 k bitmaps →
                              ∀ (v0 : stackLang.prog) (v1' : Nat × app_list Nat × Nat),
                                v = (v0, v1') →
                                  ∀ (v0 : Nat) (v1'' : app_list Nat × Nat),
                                    v1' = (v0, v1'') → compile_word_to_stack_arm8_pre perf k v1 v1'') →
          compile_word_to_stack_arm8_pre perf k v bitmaps

/- HOL4: ∀clock pos init_labs ffis sec_list.
    (∀v. v = compute_labels_alt pos sec_list init_labs ⇒
         ∀v'.
           v' = enc_secs_again_arm8 pos v ffis sec_list ⇒
           ∀v0 v1. v' = (v0,v1) ⇒ ¬v1 ⇒ clock ≠ 0 ⇒ remove_labels_loop_arm8_pre (clock − 1) pos init_labs ffis v0) ⇒
    remove_labels_loop_arm8_pre clock pos init_labs ffis sec_list -/
inductive remove_labels_loop_arm8_pre : Nat → Nat → spt (spt Nat) → List ffiname → List sec → Prop where
  | rule1 : ∀ (clock pos : Nat) (init_labs : spt (spt Nat)) (ffis : List ffiname) (sec_list : List sec),
        (∀ (v : spt (spt Nat)),
            v = compute_labels_alt pos sec_list init_labs →
              ∀ (v' : List sec × Prop),
                v' = enc_secs_again_arm8 pos v ffis sec_list →
                  ∀ (v0 : List sec) (v1 : Prop),
                    v' = (v0, v1) →
                      ¬v1 → ¬clock = 0 → remove_labels_loop_arm8_pre (clock - (1 : Nat)) pos init_labs ffis v0) →
          remove_labels_loop_arm8_pre clock pos init_labs ffis sec_list

/- HOL4: ∀bits tar temp v.
    (∀v0.
       v = Load v0 ⇒
       (∀v0'. v0 = Const v0' ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
       (∀v0'. v0 = Var v0' ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
       (∀v0'. v0 = Lookup v0' ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
       (∀v0'. v0 = Load v0' ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
       (∀v0' v1.
          v0 = Op v0' v1 ⇒
          (v0' = Add ⇒
           (v1 = [] ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
           ∀v0' v1'.
             v1 = v0'::v1' ⇒
             (v1' = [] ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
             ∀v0'' v1''.
               v1' = v0''::v1'' ⇒
               (∀v0'³'.
                  v0'' = Const v0'³' ⇒
                  (v1'' = [] ⇒
                   (int_offset_ok (-4351,4350) v0'³' ⇒ inst_select_exp_arm8_pre bits temp temp v0') ∧
                   (¬int_offset_ok (-4351,4350) v0'³' ⇒ inst_select_exp_arm8_pre bits temp temp v0)) ∧
                  ∀v0' v1'. v1'' = v0'::v1' ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
               (∀v0'. v0'' = Var v0' ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
               (∀v0'. v0'' = Lookup v0' ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
               (∀v0'. v0'' = Load v0' ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
               (∀v0' v1. v0'' = Op v0' v1 ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
               ∀v0' v1 v2. v0'' = Shift v0' v1 v2 ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
          (v0' = Sub ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
          (v0' = And ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
          (v0' = Or ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
          (v0' = Xor ⇒ inst_select_exp_arm8_pre bits temp temp v0)) ∧
       ∀v0' v1 v2. v0 = Shift v0' v1 v2 ⇒ inst_select_exp_arm8_pre bits temp temp v0) ∧
    (∀v0 v1.
       v = Op v0 v1 ⇒
       ∀v0' v1'.
         v1 = v0'::v1' ⇒
         ∀v0'' v1''.
           v1' = v0''::v1'' ⇒
           v1'' = [] ⇒
           (is_Lookup_CurrHeap v0'' ⇒ inst_select_exp_arm8_pre bits temp temp v0') ∧
           (¬is_Lookup_CurrHeap v0'' ⇒
            (is_Lookup_CurrHeap v0' ∧ v0 ≠ Sub ⇒ inst_select_exp_arm8_pre bits temp temp v0'') ∧
            (¬is_Lookup_CurrHeap v0' ∨ v0 = Sub ⇒
             inst_select_exp_arm8_pre bits temp temp v0' ∧
             ∀v. v = inst_select_exp_arm8 bits temp temp v0' ⇒
                 (∀v0. v0'' = Var v0 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v0'') ∧
                 (∀v0. v0'' = Lookup v0 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v0'') ∧
                 (∀v0. v0'' = Load v0 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v0'') ∧
                 (∀v0 v1. v0'' = Op v0 v1 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v0'') ∧
                 ∀v0 v1 v2. v0'' = Shift v0 v1 v2 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v0''))) ∧
    (∀v0 v1 v2.
       v = Shift v0 v1 v2 ⇒
       (∀v0. v2 = Const v0 ⇒ ∀v. v = Num (int_unsigned bits v0) ⇒ v < bits ⇒ inst_select_exp_arm8_pre bits temp temp v1) ∧
       (∀v0.
          v2 = Var v0 ⇒
          inst_select_exp_arm8_pre bits temp temp v1 ∧
          ∀v. v = inst_select_exp_arm8 bits temp temp v1 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v2) ∧
       (∀v0.
          v2 = Lookup v0 ⇒
          inst_select_exp_arm8_pre bits temp temp v1 ∧
          ∀v. v = inst_select_exp_arm8 bits temp temp v1 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v2) ∧
       (∀v0.
          v2 = Load v0 ⇒
          inst_select_exp_arm8_pre bits temp temp v1 ∧
          ∀v. v = inst_select_exp_arm8 bits temp temp v1 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v2) ∧
       (∀v0 v1'.
          v2 = Op v0 v1' ⇒
          inst_select_exp_arm8_pre bits temp temp v1 ∧
          ∀v. v = inst_select_exp_arm8 bits temp temp v1 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v2) ∧
       ∀v0 v1' v2'.
         v2 = Shift v0 v1' v2' ⇒
         inst_select_exp_arm8_pre bits temp temp v1 ∧
         ∀v. v = inst_select_exp_arm8 bits temp temp v1 ⇒ inst_select_exp_arm8_pre bits (temp + 1) (temp + 1) v2) ⇒
    inst_select_exp_arm8_pre bits tar temp v -/
inductive inst_select_exp_arm8_pre : Nat → Nat → Nat → exp → Prop where
  | rule1 : ∀ (bits tar temp : Nat) (v : exp),
        (∀ (v0 : exp), v = Load v0 → ∀ (v0' : Int), v0 = Const v0' → inst_select_exp_arm8_pre bits temp temp v0) →
          (∀ (v0 : exp), v = Load v0 → ∀ (v0' : Nat), v0 = Var v0' → inst_select_exp_arm8_pre bits temp temp v0) →
            (∀ (v0 : exp),
                v = Load v0 → ∀ (v0' : store_name), v0 = Lookup v0' → inst_select_exp_arm8_pre bits temp temp v0) →
              (∀ (v0 : exp), v = Load v0 → ∀ (v0' : exp), v0 = Load v0' → inst_select_exp_arm8_pre bits temp temp v0) →
                (∀ (v0 : exp),
                    v = Load v0 →
                      ∀ (v0' : binop) (v1 : List exp),
                        v0 = Op v0' v1 → v0' = asm.Add → v1 = [] → inst_select_exp_arm8_pre bits temp temp v0) →
                  (∀ (v0 : exp),
                      v = Load v0 →
                        ∀ (v0' : binop) (v1 : List exp),
                          v0 = Op v0' v1 →
                            v0' = asm.Add →
                              ∀ (v0' : exp) (v1' : List exp),
                                v1 = v0' :: v1' → v1' = [] → inst_select_exp_arm8_pre bits temp temp v0) →
                    (∀ (v0 : exp),
                        v = Load v0 →
                          ∀ (v0' : binop) (v1 : List exp),
                            v0 = Op v0' v1 →
                              v0' = asm.Add →
                                ∀ (v0' : exp) (v1' : List exp),
                                  v1 = v0' :: v1' →
                                    ∀ (v0'' : exp) (v1'' : List exp),
                                      v1' = v0'' :: v1'' →
                                        ∀ (v0''' : Int),
                                          v0'' = Const v0''' →
                                            v1'' = [] →
                                              int_offset_ok (-int_of_num 4351, int_of_num 4350) v0''' →
                                                inst_select_exp_arm8_pre bits temp temp v0') →
                      (∀ (v0 : exp),
                          v = Load v0 →
                            ∀ (v0' : binop) (v1 : List exp),
                              v0 = Op v0' v1 →
                                v0' = asm.Add →
                                  ∀ (v0' : exp) (v1' : List exp),
                                    v1 = v0' :: v1' →
                                      ∀ (v0'' : exp) (v1'' : List exp),
                                        v1' = v0'' :: v1'' →
                                          ∀ (v0''' : Int),
                                            v0'' = Const v0''' →
                                              v1'' = [] →
                                                ¬int_offset_ok (-int_of_num 4351, int_of_num 4350) v0''' →
                                                  inst_select_exp_arm8_pre bits temp temp v0) →
                        (∀ (v0 : exp),
                            v = Load v0 →
                              ∀ (v0' : binop) (v1 : List exp),
                                v0 = Op v0' v1 →
                                  v0' = asm.Add →
                                    ∀ (v0' : exp) (v1' : List exp),
                                      v1 = v0' :: v1' →
                                        ∀ (v0'' : exp) (v1'' : List exp),
                                          v1' = v0'' :: v1'' →
                                            ∀ (v0''' : Int),
                                              v0'' = Const v0''' →
                                                ∀ (v0' : exp) (v1' : List exp),
                                                  v1'' = v0' :: v1' → inst_select_exp_arm8_pre bits temp temp v0) →
                          (∀ (v0 : exp),
                              v = Load v0 →
                                ∀ (v0' : binop) (v1 : List exp),
                                  v0 = Op v0' v1 →
                                    v0' = asm.Add →
                                      ∀ (v0' : exp) (v1' : List exp),
                                        v1 = v0' :: v1' →
                                          ∀ (v0'' : exp) (v1'' : List exp),
                                            v1' = v0'' :: v1'' →
                                              ∀ (v0' : Nat), v0'' = Var v0' → inst_select_exp_arm8_pre bits temp temp v0) →
                            (∀ (v0 : exp),
                                v = Load v0 →
                                  ∀ (v0' : binop) (v1 : List exp),
                                    v0 = Op v0' v1 →
                                      v0' = asm.Add →
                                        ∀ (v0' : exp) (v1' : List exp),
                                          v1 = v0' :: v1' →
                                            ∀ (v0'' : exp) (v1'' : List exp),
                                              v1' = v0'' :: v1'' →
                                                ∀ (v0' : store_name),
                                                  v0'' = Lookup v0' → inst_select_exp_arm8_pre bits temp temp v0) →
                              (∀ (v0 : exp),
                                  v = Load v0 →
                                    ∀ (v0' : binop) (v1 : List exp),
                                      v0 = Op v0' v1 →
                                        v0' = asm.Add →
                                          ∀ (v0' : exp) (v1' : List exp),
                                            v1 = v0' :: v1' →
                                              ∀ (v0'' : exp) (v1'' : List exp),
                                                v1' = v0'' :: v1'' →
                                                  ∀ (v0' : exp),
                                                    v0'' = Load v0' → inst_select_exp_arm8_pre bits temp temp v0) →
                                (∀ (v0 : exp),
                                    v = Load v0 →
                                      ∀ (v0' : binop) (v1 : List exp),
                                        v0 = Op v0' v1 →
                                          v0' = asm.Add →
                                            ∀ (v0' : exp) (v1' : List exp),
                                              v1 = v0' :: v1' →
                                                ∀ (v0'' : exp) (v1'' : List exp),
                                                  v1' = v0'' :: v1'' →
                                                    ∀ (v0' : binop) (v1 : List exp),
                                                      v0'' = Op v0' v1 → inst_select_exp_arm8_pre bits temp temp v0) →
                                  (∀ (v0 : exp),
                                      v = Load v0 →
                                        ∀ (v0' : binop) (v1 : List exp),
                                          v0 = Op v0' v1 →
                                            v0' = asm.Add →
                                              ∀ (v0' : exp) (v1' : List exp),
                                                v1 = v0' :: v1' →
                                                  ∀ (v0'' : exp) (v1'' : List exp),
                                                    v1' = v0'' :: v1'' →
                                                      ∀ (v0' : shift) (v1 v2 : exp),
                                                        v0'' = Shift v0' v1 v2 →
                                                          inst_select_exp_arm8_pre bits temp temp v0) →
                                    (∀ (v0 : exp),
                                        v = Load v0 →
                                          ∀ (v0' : binop) (v1 : List exp),
                                            v0 = Op v0' v1 → v0' = asm.Sub → inst_select_exp_arm8_pre bits temp temp v0) →
                                      (∀ (v0 : exp),
                                          v = Load v0 →
                                            ∀ (v0' : binop) (v1 : List exp),
                                              v0 = Op v0' v1 → v0' = asm.And → inst_select_exp_arm8_pre bits temp temp v0) →
                                        (∀ (v0 : exp),
                                            v = Load v0 →
                                              ∀ (v0' : binop) (v1 : List exp),
                                                v0 = Op v0' v1 →
                                                  v0' = asm.Or → inst_select_exp_arm8_pre bits temp temp v0) →
                                          (∀ (v0 : exp),
                                              v = Load v0 →
                                                ∀ (v0' : binop) (v1 : List exp),
                                                  v0 = Op v0' v1 → v0' = Xor → inst_select_exp_arm8_pre bits temp temp v0) →
                                            (∀ (v0 : exp),
                                                v = Load v0 →
                                                  ∀ (v0' : shift) (v1 v2 : exp),
                                                    v0 = Shift v0' v1 v2 → inst_select_exp_arm8_pre bits temp temp v0) →
                                              (∀ (v0 : binop) (v1 : List exp),
                                                  v = Op v0 v1 →
                                                    ∀ (v0' : exp) (v1' : List exp),
                                                      v1 = v0' :: v1' →
                                                        ∀ (v0'' : exp) (v1'' : List exp),
                                                          v1' = v0'' :: v1'' →
                                                            v1'' = [] →
                                                              is_Lookup_CurrHeap v0'' →
                                                                inst_select_exp_arm8_pre bits temp temp v0') →
                                                (∀ (v0 : binop) (v1 : List exp),
                                                    v = Op v0 v1 →
                                                      ∀ (v0' : exp) (v1' : List exp),
                                                        v1 = v0' :: v1' →
                                                          ∀ (v0'' : exp) (v1'' : List exp),
                                                            v1' = v0'' :: v1'' →
                                                              v1'' = [] →
                                                                ¬is_Lookup_CurrHeap v0'' →
                                                                  is_Lookup_CurrHeap v0' ∧ ¬v0 = asm.Sub →
                                                                    inst_select_exp_arm8_pre bits temp temp v0'') →
                                                  (∀ (v0 : binop) (v1 : List exp),
                                                      v = Op v0 v1 →
                                                        ∀ (v0' : exp) (v1' : List exp),
                                                          v1 = v0' :: v1' →
                                                            ∀ (v0'' : exp) (v1'' : List exp),
                                                              v1' = v0'' :: v1'' →
                                                                v1'' = [] →
                                                                  ¬is_Lookup_CurrHeap v0'' →
                                                                    ¬is_Lookup_CurrHeap v0' ∨ v0 = asm.Sub →
                                                                      inst_select_exp_arm8_pre bits temp temp v0') →
                                                    (∀ (v0 : binop) (v1 : List exp),
                                                        v = Op v0 v1 →
                                                          ∀ (v0' : exp) (v1' : List exp),
                                                            v1 = v0' :: v1' →
                                                              ∀ (v0'' : exp) (v1'' : List exp),
                                                                v1' = v0'' :: v1'' →
                                                                  v1'' = [] →
                                                                    ¬is_Lookup_CurrHeap v0'' →
                                                                      ¬is_Lookup_CurrHeap v0' ∨ v0 = asm.Sub →
                                                                        ∀ (v : wordLang.prog),
                                                                          v = inst_select_exp_arm8 bits temp temp v0' →
                                                                            ∀ (v0 : Nat),
                                                                              v0'' = Var v0 →
                                                                                inst_select_exp_arm8_pre bits
                                                                                  (temp + (1 : Nat)) (temp + (1 : Nat))
                                                                                  v0'') →
                                                      (∀ (v0 : binop) (v1 : List exp),
                                                          v = Op v0 v1 →
                                                            ∀ (v0' : exp) (v1' : List exp),
                                                              v1 = v0' :: v1' →
                                                                ∀ (v0'' : exp) (v1'' : List exp),
                                                                  v1' = v0'' :: v1'' →
                                                                    v1'' = [] →
                                                                      ¬is_Lookup_CurrHeap v0'' →
                                                                        ¬is_Lookup_CurrHeap v0' ∨ v0 = asm.Sub →
                                                                          ∀ (v : wordLang.prog),
                                                                            v = inst_select_exp_arm8 bits temp temp v0' →
                                                                              ∀ (v0 : store_name),
                                                                                v0'' = Lookup v0 →
                                                                                  inst_select_exp_arm8_pre bits
                                                                                    (temp + (1 : Nat)) (temp + (1 : Nat))
                                                                                    v0'') →
                                                        (∀ (v0 : binop) (v1 : List exp),
                                                            v = Op v0 v1 →
                                                              ∀ (v0' : exp) (v1' : List exp),
                                                                v1 = v0' :: v1' →
                                                                  ∀ (v0'' : exp) (v1'' : List exp),
                                                                    v1' = v0'' :: v1'' →
                                                                      v1'' = [] →
                                                                        ¬is_Lookup_CurrHeap v0'' →
                                                                          ¬is_Lookup_CurrHeap v0' ∨ v0 = asm.Sub →
                                                                            ∀ (v : wordLang.prog),
                                                                              v = inst_select_exp_arm8 bits temp temp v0' →
                                                                                ∀ (v0 : exp),
                                                                                  v0'' = Load v0 →
                                                                                    inst_select_exp_arm8_pre bits
                                                                                      (temp + (1 : Nat)) (temp + (1 : Nat))
                                                                                      v0'') →
                                                          (∀ (v0 : binop) (v1 : List exp),
                                                              v = Op v0 v1 →
                                                                ∀ (v0' : exp) (v1' : List exp),
                                                                  v1 = v0' :: v1' →
                                                                    ∀ (v0'' : exp) (v1'' : List exp),
                                                                      v1' = v0'' :: v1'' →
                                                                        v1'' = [] →
                                                                          ¬is_Lookup_CurrHeap v0'' →
                                                                            ¬is_Lookup_CurrHeap v0' ∨ v0 = asm.Sub →
                                                                              ∀ (v : wordLang.prog),
                                                                                v =
                                                                                    inst_select_exp_arm8 bits temp temp
                                                                                      v0' →
                                                                                  ∀ (v0 : binop) (v1 : List exp),
                                                                                    v0'' = Op v0 v1 →
                                                                                      inst_select_exp_arm8_pre bits
                                                                                        (temp + (1 : Nat))
                                                                                        (temp + (1 : Nat)) v0'') →
                                                            (∀ (v0 : binop) (v1 : List exp),
                                                                v = Op v0 v1 →
                                                                  ∀ (v0' : exp) (v1' : List exp),
                                                                    v1 = v0' :: v1' →
                                                                      ∀ (v0'' : exp) (v1'' : List exp),
                                                                        v1' = v0'' :: v1'' →
                                                                          v1'' = [] →
                                                                            ¬is_Lookup_CurrHeap v0'' →
                                                                              ¬is_Lookup_CurrHeap v0' ∨ v0 = asm.Sub →
                                                                                ∀ (v : wordLang.prog),
                                                                                  v =
                                                                                      inst_select_exp_arm8 bits temp temp
                                                                                        v0' →
                                                                                    ∀ (v0 : shift) (v1 v2 : exp),
                                                                                      v0'' = Shift v0 v1 v2 →
                                                                                        inst_select_exp_arm8_pre bits
                                                                                          (temp + (1 : Nat))
                                                                                          (temp + (1 : Nat)) v0'') →
                                                              (∀ (v0 : shift) (v1 v2 : exp),
                                                                  v = Shift v0 v1 v2 →
                                                                    ∀ (v0 : Int),
                                                                      v2 = Const v0 →
                                                                        ∀ (v : Nat),
                                                                          v = Num (int_unsigned bits v0) →
                                                                            v < bits →
                                                                              inst_select_exp_arm8_pre bits temp temp v1) →
                                                                (∀ (v0 : shift) (v1 v2 : exp),
                                                                    v = Shift v0 v1 v2 →
                                                                      ∀ (v0 : Nat),
                                                                        v2 = Var v0 →
                                                                          inst_select_exp_arm8_pre bits temp temp v1) →
                                                                  (∀ (v0 : shift) (v1 v2 : exp),
                                                                      v = Shift v0 v1 v2 →
                                                                        ∀ (v0 : Nat),
                                                                          v2 = Var v0 →
                                                                            ∀ (v : wordLang.prog),
                                                                              v = inst_select_exp_arm8 bits temp temp v1 →
                                                                                inst_select_exp_arm8_pre bits
                                                                                  (temp + (1 : Nat)) (temp + (1 : Nat))
                                                                                  v2) →
                                                                    (∀ (v0 : shift) (v1 v2 : exp),
                                                                        v = Shift v0 v1 v2 →
                                                                          ∀ (v0 : store_name),
                                                                            v2 = Lookup v0 →
                                                                              inst_select_exp_arm8_pre bits temp temp v1) →
                                                                      (∀ (v0 : shift) (v1 v2 : exp),
                                                                          v = Shift v0 v1 v2 →
                                                                            ∀ (v0 : store_name),
                                                                              v2 = Lookup v0 →
                                                                                ∀ (v : wordLang.prog),
                                                                                  v =
                                                                                      inst_select_exp_arm8 bits temp temp
                                                                                        v1 →
                                                                                    inst_select_exp_arm8_pre bits
                                                                                      (temp + (1 : Nat)) (temp + (1 : Nat))
                                                                                      v2) →
                                                                        (∀ (v0 : shift) (v1 v2 : exp),
                                                                            v = Shift v0 v1 v2 →
                                                                              ∀ (v0 : exp),
                                                                                v2 = Load v0 →
                                                                                  inst_select_exp_arm8_pre bits temp temp
                                                                                    v1) →
                                                                          (∀ (v0 : shift) (v1 v2 : exp),
                                                                              v = Shift v0 v1 v2 →
                                                                                ∀ (v0 : exp),
                                                                                  v2 = Load v0 →
                                                                                    ∀ (v : wordLang.prog),
                                                                                      v =
                                                                                          inst_select_exp_arm8 bits temp
                                                                                            temp v1 →
                                                                                        inst_select_exp_arm8_pre bits
                                                                                          (temp + (1 : Nat))
                                                                                          (temp + (1 : Nat)) v2) →
                                                                            (∀ (v0 : shift) (v1 v2 : exp),
                                                                                v = Shift v0 v1 v2 →
                                                                                  ∀ (v0 : binop) (v1' : List exp),
                                                                                    v2 = Op v0 v1' →
                                                                                      inst_select_exp_arm8_pre bits temp
                                                                                        temp v1) →
                                                                              (∀ (v0 : shift) (v1 v2 : exp),
                                                                                  v = Shift v0 v1 v2 →
                                                                                    ∀ (v0 : binop) (v1' : List exp),
                                                                                      v2 = Op v0 v1' →
                                                                                        ∀ (v : wordLang.prog),
                                                                                          v =
                                                                                              inst_select_exp_arm8 bits temp
                                                                                                temp v1 →
                                                                                            inst_select_exp_arm8_pre bits
                                                                                              (temp + (1 : Nat))
                                                                                              (temp + (1 : Nat)) v2) →
                                                                                (∀ (v0 : shift) (v1 v2 : exp),
                                                                                    v = Shift v0 v1 v2 →
                                                                                      ∀ (v0 : shift) (v1' v2' : exp),
                                                                                        v2 = Shift v0 v1' v2' →
                                                                                          inst_select_exp_arm8_pre bits temp
                                                                                            temp v1) →
                                                                                  (∀ (v0 : shift) (v1 v2 : exp),
                                                                                      v = Shift v0 v1 v2 →
                                                                                        ∀ (v0 : shift) (v1' v2' : exp),
                                                                                          v2 = Shift v0 v1' v2' →
                                                                                            ∀ (v : wordLang.prog),
                                                                                              v =
                                                                                                  inst_select_exp_arm8 bits
                                                                                                    temp temp v1 →
                                                                                                inst_select_exp_arm8_pre
                                                                                                  bits (temp + (1 : Nat))
                                                                                                  (temp + (1 : Nat)) v2) →
                                                                                    inst_select_exp_arm8_pre bits tar temp v

/- HOL4: (∀e. export_funcs_alt [] e = e) ∧ ∀x xs e. export_funcs_alt (x::xs) e = export_funcs_alt xs (export_func e x) -/
def export_funcs_alt {α β : Type} : List (mlstring × mlstring × α × β) → app_list mlstring → app_list mlstring
  | [], e => e
  | x :: xs, e => export_funcs_alt xs (export_func e x)

/- HOL4: ∀w. (w ≠ 0w ⇒ w2n w ≠ 0) ⇒ HighestSetBit_pre w -/
inductive HighestSetBit_pre : word (Fin 7) → Prop where
  | rule1 : ∀ (w : word (Fin 7)), (¬w = n2w 0 → ¬w2n w = 0) → HighestSetBit_pre w

/- HOL4: ∀perf v bs kf.
    (∀v0. v = MustTerminate v0 ⇒ comp_arm8_pre perf v0 bs kf) ∧
    (∀v0 v1 v2 v3.
       v = Call v0 v1 v2 v3 ⇒
       ∀v. v = call_dest v1 v2 kf ⇒
           ∀v0' v1.
             v = (v0',v1) ⇒
             ∀v0'.
               v0 = SOME v0' ⇒
               ∀v0'' v1.
                 v0' = (v0'',v1) ⇒
                 ∀v0' v1'.
                   v1 = (v0',v1') ⇒
                   ∀v0'³' v1.
                     v1' = (v0'³',v1) ⇒
                     ∀v0'⁴' v1'.
                       v1 = (v0'⁴',v1') ⇒
                       ∀v. v = wLive (arch_width_bits (arch_wordsize ARMv8)) v0' bs kf ⇒
                           ∀v0' v1.
                             v = (v0',v1) ⇒
                             comp_arm8_pre perf v0'³' v1 kf ∧
                             ∀v. v = comp_arm8 perf v0'³' v1 kf ⇒
                                 ∀v0' v1.
                                   v = (v0',v1) ⇒
                                   ∀v. v = (if perf then perf_call_prefix v0'⁴' v1' (FST kf) else Skip) ⇒
                                       ∀v. v = (if perf then perf_call_suffix else Skip) ⇒
                                           ∀v0'³'.
                                             v3 = SOME v0'³' ⇒
                                             ∀v0'⁴' v1'.
                                               v0'³' = (v0'⁴',v1') ⇒
                                               ∀v0'³' v1''.
                                                 v1' = (v0'³',v1'') ⇒
                                                 ∀v0'⁴' v1'.
                                                   v1'' = (v0'⁴',v1') ⇒
                                                   ∀v'.
                                                     v' = Seq v (copy_ret perf T kf v0'' (PopHandler perf kf v0')) ⇒
                                                     comp_arm8_pre perf v0'³' v1 kf) ∧
    (∀v0 v1.
       v = Seq v0 v1 ⇒
       comp_arm8_pre perf v0 bs kf ∧
       ∀v. v = comp_arm8 perf v0 bs kf ⇒ ∀v0 v1'. v = (v0,v1') ⇒ comp_arm8_pre perf v1 v1' kf) ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒
       ∀v. v = wReg1 v1 kf ⇒
           ∀v0' v1.
             v = (v0',v1) ⇒
             comp_arm8_pre perf v3 bs kf ∧
             ∀v. v = comp_arm8 perf v3 bs kf ⇒ ∀v0' v1. v = (v0',v1) ⇒ comp_arm8_pre perf v4 v1 kf) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ comp_arm8_pre perf v1 bs kf) ⇒
    comp_arm8_pre perf v bs kf -/
inductive comp_arm8_pre : Prop → wordLang.prog → app_list Nat × Nat → Nat × Nat × Nat → Prop where
  | rule1 : ∀ (perf : Prop) (v : wordLang.prog) (bs : app_list Nat × Nat) (kf : Nat × Nat × Nat),
        (∀ (v0 : wordLang.prog), v = MustTerminate v0 → comp_arm8_pre perf v0 bs kf) →
          (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
              (v3 : Option (Nat × wordLang.prog × Nat × Nat)),
              v = Call v0 v1 v2 v3 →
                ∀ (v : stackLang.prog × (Nat ⊕ Nat)),
                  v = call_dest v1 v2 kf →
                    ∀ (v0' : stackLang.prog) (v1 : Nat ⊕ Nat),
                      v = (v0', v1) →
                        ∀ (v0' : List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                          v0 = some v0' →
                            ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                              v0' = (v0'', v1) →
                                ∀ (v0' : spt Unit × spt Unit) (v1' : wordLang.prog × Nat × Nat),
                                  v1 = (v0', v1') →
                                    ∀ (v0''' : wordLang.prog) (v1 : Nat × Nat),
                                      v1' = (v0''', v1) →
                                        ∀ (v0'''' v1' : Nat),
                                          v1 = (v0'''', v1') →
                                            ∀ (v : stackLang.prog × app_list Nat × Nat),
                                              v = wLive (arch_width_bits (arch_wordsize ARMv8)) v0' bs kf →
                                                ∀ (v0' : stackLang.prog) (v1 : app_list Nat × Nat),
                                                  v = (v0', v1) → comp_arm8_pre perf v0''' v1 kf) →
            (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (v1 : Option Nat)
                (v2 : List Nat) (v3 : Option (Nat × wordLang.prog × Nat × Nat)),
                v = Call v0 v1 v2 v3 →
                  ∀ (v : stackLang.prog × (Nat ⊕ Nat)),
                    v = call_dest v1 v2 kf →
                      ∀ (v0' : stackLang.prog) (v1 : Nat ⊕ Nat),
                        v = (v0', v1) →
                          ∀ (v0' : List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                            v0 = some v0' →
                              ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                                v0' = (v0'', v1) →
                                  ∀ (v0' : spt Unit × spt Unit) (v1' : wordLang.prog × Nat × Nat),
                                    v1 = (v0', v1') →
                                      ∀ (v0''' : wordLang.prog) (v1 : Nat × Nat),
                                        v1' = (v0''', v1) →
                                          ∀ (v0'''' v1' : Nat),
                                            v1 = (v0'''', v1') →
                                              ∀ (v : stackLang.prog × app_list Nat × Nat),
                                                v = wLive (arch_width_bits (arch_wordsize ARMv8)) v0' bs kf →
                                                  ∀ (v0' : stackLang.prog) (v1 : app_list Nat × Nat),
                                                    v = (v0', v1) →
                                                      ∀ (v : stackLang.prog × app_list Nat × Nat),
                                                        v = comp_arm8 perf v0''' v1 kf →
                                                          ∀ (v0' : stackLang.prog) (v1 : app_list Nat × Nat),
                                                            v = (v0', v1) →
                                                              ∀ (v : stackLang.prog),
                                                                (v =
                                                                    if perf then perf_call_prefix v0'''' v1' (Prod.fst kf)
                                                                    else Skip) →
                                                                  ∀ (v : stackLang.prog),
                                                                    (v = if perf then perf_call_suffix else Skip) →
                                                                      ∀ (v0''' : Nat × wordLang.prog × Nat × Nat),
                                                                        v3 = some v0''' →
                                                                          ∀ (v0'''' : Nat)
                                                                            (v1' : wordLang.prog × Nat × Nat),
                                                                            v0''' = (v0'''', v1') →
                                                                              ∀ (v0''' : wordLang.prog) (v1'' : Nat × Nat),
                                                                                v1' = (v0''', v1'') →
                                                                                  ∀ (v0'''' v1' : Nat),
                                                                                    v1'' = (v0'''', v1') →
                                                                                      ∀ (v' : stackLang.prog),
                                                                                        v' =
                                                                                            stackLang.Seq v
                                                                                              (copy_ret (decide perf)
                                                                                                (decide True) kf v0''
                                                                                                (PopHandler (decide perf) kf
                                                                                                  v0')) →
                                                                                          comp_arm8_pre perf v0''' v1 kf) →
              (∀ (v0 v1 : wordLang.prog), v = wordLang.Seq v0 v1 → comp_arm8_pre perf v0 bs kf) →
                (∀ (v0 v1 : wordLang.prog),
                    v = wordLang.Seq v0 v1 →
                      ∀ (v : stackLang.prog × app_list Nat × Nat),
                        v = comp_arm8 perf v0 bs kf →
                          ∀ (v0 : stackLang.prog) (v1' : app_list Nat × Nat),
                            v = (v0, v1') → comp_arm8_pre perf v1 v1' kf) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                      v = If v0 v1 v2 v3 v4 →
                        ∀ (v : List (Nat × Nat) × Nat),
                          v = wReg1 v1 kf →
                            ∀ (v0' : List (Nat × Nat)) (v1 : Nat), v = (v0', v1) → comp_arm8_pre perf v3 bs kf) →
                    (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                        v = If v0 v1 v2 v3 v4 →
                          ∀ (v : List (Nat × Nat) × Nat),
                            v = wReg1 v1 kf →
                              ∀ (v0' : List (Nat × Nat)) (v1 : Nat),
                                v = (v0', v1) →
                                  ∀ (v : stackLang.prog × app_list Nat × Nat),
                                    v = comp_arm8 perf v3 bs kf →
                                      ∀ (v0' : stackLang.prog) (v1 : app_list Nat × Nat),
                                        v = (v0', v1) → comp_arm8_pre perf v4 v1 kf) →
                      (∀ (v0 : spt Unit) (v1 : wordLang.prog) (v2 : spt Unit),
                          v = Loop v0 v1 v2 → comp_arm8_pre perf v1 bs kf) →
                        comp_arm8_pre perf v bs kf

/- HOL4: ∀labs ffis pos v0 v.
    (∀v0' v1.
       v0 = v0'::v1 ⇒
       (∀v0'' v1' v2.
          v0' = Label v0'' v1' v2 ⇒
          ∀v0' v1''. v = (v0',v1'') ⇒ enc_lines_again_arm8_pre labs ffis (pos + v2) v1 (Label v0'' v1' v2::v0',v1'')) ∧
       (∀v0'' v1' v2.
          v0' = Asm v0'' v1' v2 ⇒
          ∀v0' v1''. v = (v0',v1'') ⇒ enc_lines_again_arm8_pre labs ffis (pos + v2) v1 (Asm v0'' v1' v2::v0',v1'')) ∧
       ∀v0'' v1' v2 v3.
         v0' = LabAsm v0'' v1' v2 v3 ⇒
         ∀v0' v1''.
           v = (v0',v1'') ⇒
           ∀v. v = get_jump_offset v0'' ffis labs pos ⇒
               (v1' = v ⇒ enc_lines_again_arm8_pre labs ffis (pos + v3) v1 (LabAsm v0'' v v2 v3::v0',v1'')) ∧
               (v1' ≠ v ⇒
                ∀v'.
                  v' = arm8_enc (lab_inst v v0'') ⇒
                  ∀v''.
                    v'' = MAX (LENGTH v') v3 ⇒
                    enc_lines_again_arm8_pre labs ffis (pos + v'') v1 (LabAsm v0'' v v' v''::v0',v1'' ∧ v'' = v3))) ⇒
    enc_lines_again_arm8_pre labs ffis pos v0 v -/
inductive enc_lines_again_arm8_pre : spt (spt Nat) → List ffiname → Nat → List line → List line × Prop → Prop where
  | rule1 : ∀ (labs : spt (spt Nat)) (ffis : List ffiname) (pos : Nat) (v0 : List line) (v : List line × Prop),
        (∀ (v0' : line) (v1 : List line),
            v0 = v0' :: v1 →
              ∀ (v0'' v1' v2 : Nat),
                v0' = Label v0'' v1' v2 →
                  ∀ (v0' : List line) (v1'' : Prop),
                    v = (v0', v1'') → enc_lines_again_arm8_pre labs ffis (pos + v2) v1 (Label v0'' v1' v2 :: v0', v1'')) →
          (∀ (v0' : line) (v1 : List line),
              v0 = v0' :: v1 →
                ∀ (v0'' : asm_or_shmem) (v1' : List (word (Fin 8))) (v2 : Nat),
                  v0' = Asm v0'' v1' v2 →
                    ∀ (v0' : List line) (v1'' : Prop),
                      v = (v0', v1'') → enc_lines_again_arm8_pre labs ffis (pos + v2) v1 (Asm v0'' v1' v2 :: v0', v1'')) →
            (∀ (v0' : line) (v1 : List line),
                v0 = v0' :: v1 →
                  ∀ (v0'' : asm_with_lab) (v1' : Int) (v2 : List (word (Fin 8))) (v3 : Nat),
                    v0' = LabAsm v0'' v1' v2 v3 →
                      ∀ (v0' : List line) (v1'' : Prop),
                        v = (v0', v1'') →
                          ∀ (v : Int),
                            v = get_jump_offset v0'' ffis labs pos →
                              v1' = v →
                                enc_lines_again_arm8_pre labs ffis (pos + v3) v1 (LabAsm v0'' v v2 v3 :: v0', v1'')) →
              (∀ (v0' : line) (v1 : List line),
                  v0 = v0' :: v1 →
                    ∀ (v0'' : asm_with_lab) (v1' : Int) (v2 : List (word (Fin 8))) (v3 : Nat),
                      v0' = LabAsm v0'' v1' v2 v3 →
                        ∀ (v0' : List line) (v1'' : Prop),
                          v = (v0', v1'') →
                            ∀ (v : Int),
                              v = get_jump_offset v0'' ffis labs pos →
                                ¬v1' = v →
                                  ∀ (v' : List (word (Fin 8))),
                                    v' = arm8_enc (lab_inst v v0'') →
                                      ∀ (v'' : Nat),
                                        v'' = MAX (LENGTH v') v3 →
                                          enc_lines_again_arm8_pre labs ffis (pos + v'') v1
                                            (LabAsm v0'' v v' v'' :: v0', v1'' ∧ v'' = v3)) →
                enc_lines_again_arm8_pre labs ffis pos v0 v

/- HOL4: ∀pos labs ffis v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1' v2.
         v0 = Section v0' v1' v2 ⇒
         ∀v. v = enc_lines_again_arm8 labs ffis pos v1' ([],T) ⇒
             ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ enc_secs_again_arm8_pre v0 labs ffis v1) ⇒
    enc_secs_again_arm8_pre pos labs ffis v -/
inductive enc_secs_again_arm8_pre : Nat → spt (spt Nat) → List ffiname → List sec → Prop where
  | rule1 : ∀ (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (v : List sec),
        (∀ (v0 : sec) (v1 : List sec),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : List line) (v2 : metadata),
                v0 = Section v0' v1' v2 →
                  ∀ (v : List line × Nat × Prop),
                    v = enc_lines_again_arm8 labs ffis pos v1' ([], True) →
                      ∀ (v0 : List line) (v1' : Nat × Prop),
                        v = (v0, v1') →
                          ∀ (v0 : Nat) (v1'' : Prop), v1' = (v0, v1'') → enc_secs_again_arm8_pre v0 labs ffis v1) →
          enc_secs_again_arm8_pre pos labs ffis v

/- HOL4: ∀v acc.
    (∀v0. v = MustTerminate v0 ⇒ get_forced_arm8_pre v0 acc) ∧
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
               ∀v0' v1'.
                 v1'' = (v0',v1') ⇒
                 (v3 = NONE ⇒ get_forced_arm8_pre v0 acc) ∧
                 ∀v0'.
                   v3 = SOME v0' ⇒
                   ∀v0'' v1.
                     v0' = (v0'',v1) ⇒
                     ∀v0' v1'.
                       v1 = (v0',v1') ⇒ get_forced_arm8_pre v0 acc ∧ get_forced_arm8_pre v0' (get_forced_arm8 v0 acc)) ∧
    (∀v0 v1. v = Seq v0 v1 ⇒ get_forced_arm8_pre v1 acc ∧ get_forced_arm8_pre v0 (get_forced_arm8 v1 acc)) ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒ get_forced_arm8_pre v4 acc ∧ get_forced_arm8_pre v3 (get_forced_arm8 v4 acc)) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ get_forced_arm8_pre v1 acc) ⇒
    get_forced_arm8_pre v acc -/
inductive get_forced_arm8_pre : wordLang.prog → List (Nat × Nat) → Prop where
  | rule1 : ∀ (v : wordLang.prog) (acc : List (Nat × Nat)),
        (∀ (v0 : wordLang.prog), v = MustTerminate v0 → get_forced_arm8_pre v0 acc) →
          (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
              (v3 : Option (Nat × wordLang.prog × Nat × Nat)),
              v = Call v0 v1 v2 v3 →
                ∀ (v0' : List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                      v0' = (v0'', v1) →
                        ∀ (v0 : spt Unit × spt Unit) (v1' : wordLang.prog × Nat × Nat),
                          v1 = (v0, v1') →
                            ∀ (v0 : wordLang.prog) (v1'' : Nat × Nat),
                              v1' = (v0, v1'') →
                                ∀ (v0' v1' : Nat), v1'' = (v0', v1') → v3 = none → get_forced_arm8_pre v0 acc) →
            (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (v1 : Option Nat)
                (v2 : List Nat) (v3 : Option (Nat × wordLang.prog × Nat × Nat)),
                v = Call v0 v1 v2 v3 →
                  ∀ (v0' : List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                    v0 = some v0' →
                      ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                        v0' = (v0'', v1) →
                          ∀ (v0 : spt Unit × spt Unit) (v1' : wordLang.prog × Nat × Nat),
                            v1 = (v0, v1') →
                              ∀ (v0 : wordLang.prog) (v1'' : Nat × Nat),
                                v1' = (v0, v1'') →
                                  ∀ (v0' v1' : Nat),
                                    v1'' = (v0', v1') →
                                      ∀ (v0' : Nat × wordLang.prog × Nat × Nat),
                                        v3 = some v0' →
                                          ∀ (v0'' : Nat) (v1 : wordLang.prog × Nat × Nat),
                                            v0' = (v0'', v1) →
                                              ∀ (v0' : wordLang.prog) (v1' : Nat × Nat),
                                                v1 = (v0', v1') → get_forced_arm8_pre v0 acc) →
              (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (v1 : Option Nat)
                  (v2 : List Nat) (v3 : Option (Nat × wordLang.prog × Nat × Nat)),
                  v = Call v0 v1 v2 v3 →
                    ∀ (v0' : List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                      v0 = some v0' →
                        ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                          v0' = (v0'', v1) →
                            ∀ (v0 : spt Unit × spt Unit) (v1' : wordLang.prog × Nat × Nat),
                              v1 = (v0, v1') →
                                ∀ (v0 : wordLang.prog) (v1'' : Nat × Nat),
                                  v1' = (v0, v1'') →
                                    ∀ (v0' v1' : Nat),
                                      v1'' = (v0', v1') →
                                        ∀ (v0' : Nat × wordLang.prog × Nat × Nat),
                                          v3 = some v0' →
                                            ∀ (v0'' : Nat) (v1 : wordLang.prog × Nat × Nat),
                                              v0' = (v0'', v1) →
                                                ∀ (v0' : wordLang.prog) (v1' : Nat × Nat),
                                                  v1 = (v0', v1') → get_forced_arm8_pre v0' (get_forced_arm8 v0 acc)) →
                (∀ (v0 v1 : wordLang.prog), v = wordLang.Seq v0 v1 → get_forced_arm8_pre v1 acc) →
                  (∀ (v0 v1 : wordLang.prog), v = wordLang.Seq v0 v1 → get_forced_arm8_pre v0 (get_forced_arm8 v1 acc)) →
                    (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                        v = If v0 v1 v2 v3 v4 → get_forced_arm8_pre v4 acc) →
                      (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                          v = If v0 v1 v2 v3 v4 → get_forced_arm8_pre v3 (get_forced_arm8 v4 acc)) →
                        (∀ (v0 : spt Unit) (v1 : wordLang.prog) (v2 : spt Unit),
                            v = Loop v0 v1 v2 → get_forced_arm8_pre v1 acc) →
                          get_forced_arm8_pre v acc

/- HOL4: ∀bits temp v.
    (∀v0. v = MustTerminate v0 ⇒ inst_select_arm8_pre bits temp v0) ∧
    (∀v0 v1 v2 v3.
       v = Call v0 v1 v2 v3 ⇒
       (∀v0'.
          v0 = SOME v0' ⇒
          ∀v0'' v1.
            v0' = (v0'',v1) ⇒
            ∀v0 v1'.
              v1 = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ ∀v0' v1'. v1'' = (v0',v1') ⇒ inst_select_arm8_pre bits temp v0) ∧
       ∀v. v = (case v0 of NONE => NONE | SOME (v5,v7,v9,v11,v12) => SOME (v5,v7,inst_select_arm8 bits temp v9,v11,v12)) ⇒
           ∀v0.
             v3 = SOME v0 ⇒
             ∀v0' v1.
               v0 = (v0',v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ ∀v0' v1''. v1' = (v0',v1'') ⇒ inst_select_arm8_pre bits temp v0) ∧
    (∀v0 v1. v = Seq v0 v1 ⇒ inst_select_arm8_pre bits temp v0 ∧ inst_select_arm8_pre bits temp v1) ∧
    (∀v0 v1 v2 v3 v4. v = If v0 v1 v2 v3 v4 ⇒ inst_select_arm8_pre bits temp v3 ∧ inst_select_arm8_pre bits temp v4) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ inst_select_arm8_pre bits temp v1) ⇒
    inst_select_arm8_pre bits temp v -/
inductive inst_select_arm8_pre : Nat → Nat → wordLang.prog → Prop where
  | rule1 : ∀ (bits temp : Nat) (v : wordLang.prog),
        (∀ (v0 : wordLang.prog), v = MustTerminate v0 → inst_select_arm8_pre bits temp v0) →
          (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (v1 : Option Nat) (v2 : List Nat)
              (v3 : Option (Nat × wordLang.prog × Nat × Nat)),
              v = Call v0 v1 v2 v3 →
                ∀ (v0' : List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                  v0 = some v0' →
                    ∀ (v0'' : List Nat) (v1 : (spt Unit × spt Unit) × wordLang.prog × Nat × Nat),
                      v0' = (v0'', v1) →
                        ∀ (v0 : spt Unit × spt Unit) (v1' : wordLang.prog × Nat × Nat),
                          v1 = (v0, v1') →
                            ∀ (v0 : wordLang.prog) (v1'' : Nat × Nat),
                              v1' = (v0, v1'') → ∀ (v0' v1' : Nat), v1'' = (v0', v1') → inst_select_arm8_pre bits temp v0) →
            (∀ (v0 : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (v1 : Option Nat)
                (v2 : List Nat) (v3 : Option (Nat × wordLang.prog × Nat × Nat)),
                v = Call v0 v1 v2 v3 →
                  ∀ (v : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)),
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
                                | (v11, v12) => some (v5, v7, inst_select_arm8 bits temp v9, v11, v12)) →
                      ∀ (v0 : Nat × wordLang.prog × Nat × Nat),
                        v3 = some v0 →
                          ∀ (v0' : Nat) (v1 : wordLang.prog × Nat × Nat),
                            v0 = (v0', v1) →
                              ∀ (v0 : wordLang.prog) (v1' : Nat × Nat),
                                v1 = (v0, v1') →
                                  ∀ (v0' v1'' : Nat), v1' = (v0', v1'') → inst_select_arm8_pre bits temp v0) →
              (∀ (v0 v1 : wordLang.prog), v = wordLang.Seq v0 v1 → inst_select_arm8_pre bits temp v0) →
                (∀ (v0 v1 : wordLang.prog), v = wordLang.Seq v0 v1 → inst_select_arm8_pre bits temp v1) →
                  (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                      v = If v0 v1 v2 v3 v4 → inst_select_arm8_pre bits temp v3) →
                    (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                        v = If v0 v1 v2 v3 v4 → inst_select_arm8_pre bits temp v4) →
                      (∀ (v0 : spt Unit) (v1 : wordLang.prog) (v2 : spt Unit),
                          v = Loop v0 v1 v2 → inst_select_arm8_pre bits temp v1) →
                        inst_select_arm8_pre bits temp v

/- HOL4: ∀v. (∀v0 v1.
         v = v0::v1 ⇒
         ∀v0' v1'.
           v0 = (v0',v1') ⇒
           ∀v0'' v1''.
             v0' = (v0'',v1'') ⇒
             ∀v0 v1'³'.
               v1'' = (v0,v1'³') ⇒
               ∀v0' v1'⁴'.
                 v1'³' = (v0',v1'⁴') ⇒
                 ∀v. v = compile_exp (arch_width_bits (arch_wordsize ARMv8)) v0' ⇒
                     ∀v'.
                       v' = max_var (arch_width_bits (arch_wordsize ARMv8)) v + 1 ⇒
                       ∀v''.
                         v'' = inst_select_arm8 (arch_width_bits (arch_wordsize ARMv8)) v' v ⇒
                         ∀v'.
                           v' = full_ssa_cc_trans (arch_width_bits (arch_wordsize ARMv8)) v0 v'' ⇒
                           ∀v''.
                             v'' = remove_dead_prog (arch_width_bits (arch_wordsize ARMv8)) v' ⇒
                             ∀v'.
                               v' = word_common_subexp_elim v'' ⇒
                               ∀v''.
                                 v'' = copy_prop v' ⇒
                                 ∀v'.
                                   v' = three_to_two_reg_prog F v'' ⇒
                                   ∀v''.
                                     v'' = remove_unreach v' ⇒
                                     ∀v'.
                                       v' = remove_dead_prog (arch_width_bits (arch_wordsize ARMv8)) v'' ⇒
                                       ∀v''.
                                         v'' = word_alloc_inlogic_arm8 v' v1' ⇒
                                         ∀v0. v'' = SOME v0 ⇒ each_inlogic_arm8_pre v1) ⇒
      each_inlogic_arm8_pre v -/
inductive each_inlogic_arm8_pre : {α β : Type} → List ((α × Nat × wordLang.prog × β) × Option (spt Nat)) → Prop where
  | rule1 : ∀ {α β : Type} (v : List ((α × Nat × wordLang.prog × β) × Option (spt Nat))),
        (∀ (v0 : (α × Nat × wordLang.prog × β) × Option (spt Nat))
            (v1 : List ((α × Nat × wordLang.prog × β) × Option (spt Nat))),
            v = v0 :: v1 →
              ∀ (v0' : α × Nat × wordLang.prog × β) (v1' : Option (spt Nat)),
                v0 = (v0', v1') →
                  ∀ (v0'' : α) (v1'' : Nat × wordLang.prog × β),
                    v0' = (v0'', v1'') →
                      ∀ (v0 : Nat) (v1''' : wordLang.prog × β),
                        v1'' = (v0, v1''') →
                          ∀ (v0' : wordLang.prog) (v1'''' : β),
                            v1''' = (v0', v1'''') →
                              ∀ (v : wordLang.prog),
                                v = compile_exp (arch_width_bits (arch_wordsize ARMv8)) v0' →
                                  ∀ (v' : Nat),
                                    v' = max_var (arch_width_bits (arch_wordsize ARMv8)) v + (1 : Nat) →
                                      ∀ (v'' : wordLang.prog),
                                        v'' = inst_select_arm8 (arch_width_bits (arch_wordsize ARMv8)) v' v →
                                          ∀ (v' : wordLang.prog),
                                            v' = full_ssa_cc_trans (arch_width_bits (arch_wordsize ARMv8)) v0 v'' →
                                              ∀ (v'' : wordLang.prog),
                                                v'' = remove_dead_prog (arch_width_bits (arch_wordsize ARMv8)) v' →
                                                  ∀ (v' : wordLang.prog),
                                                    v' = word_common_subexp_elim v'' →
                                                      ∀ (v'' : wordLang.prog),
                                                        v'' = copy_prop v' →
                                                          ∀ (v' : wordLang.prog),
                                                            v' = three_to_two_reg_prog False v'' →
                                                              ∀ (v'' : wordLang.prog),
                                                                v'' = remove_unreach v' →
                                                                  ∀ (v' : wordLang.prog),
                                                                    v' =
                                                                        remove_dead_prog
                                                                          (arch_width_bits (arch_wordsize ARMv8)) v'' →
                                                                      ∀ (v'' : Option wordLang.prog),
                                                                        v'' = word_alloc_inlogic_arm8 v' v1' →
                                                                          ∀ (v0 : wordLang.prog),
                                                                            v'' = some v0 → each_inlogic_arm8_pre v1) →
          each_inlogic_arm8_pre v

end backend_arm8_cv
