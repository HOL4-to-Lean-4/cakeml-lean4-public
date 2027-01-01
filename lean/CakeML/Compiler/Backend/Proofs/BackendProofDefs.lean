import CakeML.Prelude.M21Library
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Backend
import CakeML.Compiler.Backend.Proofs.SourceEvalSemProof
import CakeML.Compiler.Backend.Proofs.SourceEvalInitProof
import CakeML.Compiler.Backend.Proofs.SourceToSourceProof
import CakeML.Compiler.Backend.Proofs.SourceToFlatProof
import CakeML.Compiler.Backend.Proofs.FlatToClosProof
import CakeML.Compiler.Backend.Proofs.ClosToBvlProof
import CakeML.Compiler.Backend.Proofs.BvlToBviProof
import CakeML.Compiler.Backend.Proofs.BviInlineProof
import CakeML.Compiler.Backend.Proofs.BviToDataProof
import CakeML.Compiler.Backend.Proofs.DataToWordProofDefs
import CakeML.Compiler.Backend.Proofs.DataToWordSyntaxProofDefs
import CakeML.Compiler.Backend.Proofs.WordToStackProof
import CakeML.Compiler.Backend.Proofs.StackToLabProof
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.WordToStack
import CakeML.Compiler.Backend.Semantics.DataProps
import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.BviToData
import CakeML.Compiler.Backend.Bvl
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.Semantics.DataSem
import CakeML.Compiler.Backend.DataToWord
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.FlatToClos
import CakeML.Compiler.Backend.LabLang
import CakeML.Compiler.Backend.LabToTarget
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.SemanticPrimitives
import CakeML.Compiler.Backend.SourceEvalInit
import CakeML.Compiler.Backend.Proofs.SourceEvalOracleProof
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Backend.SourceToSource
import CakeML.Compiler.Backend.StackLang
import CakeML.Compiler.Backend.Semantics.StackProps
import CakeML.Compiler.Backend.StackAlloc
import CakeML.Compiler.Backend.StackNames
import CakeML.Compiler.Backend.StackRemove
import CakeML.Compiler.Backend.Proofs.StackRemoveProof
import CakeML.Compiler.Backend.StackToLab
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Backend.WordLang
import CakeML.Compiler.Backend.WordToWord

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backendProof
open HOL
open asm (ARMv7 ARMv8 MIPS RISC_V arch_bytes arch_width arch_width_bits arch_wordsize architecture asm_config binop cmp int_offset_ok x86_64)
open asmProps (target)
open ast (dec)
open backend (backend_progs compile_inc_progs compile_inc_progs_for_eval ensure_fp_conf_ok prim_src_config to_data)
open backendProps (pure_cc state_orac_states)
open backend_common (bvl_num_stubs bytes_to_mlstring metadata upper_n2w)
open bvi_to_data (compile_prog)
open bvl_to_bvi (InitGlobals_location)
open bvl_to_bviProof (full_cc)
open clos_known (option_val_approx_spt val_approx)
open clos_to_bvl (compile_inc max_app_limit)
open clos_to_bvlProof (compile_common_inc)
open dataSem (compute_limits data_lang_safe_for_space limits)
open data_to_word (None compile_part conf_ok gc_kind max_heap_limit)
open evalSem (EvalDecs compiler_closure eval_decs_state eval_state)
open ffi (ExtCall ffi_state ffiname)
open labLang (sec)
open lab_to_target (compile)
open misc (app_list append tlookup)
open mlstring (mlstring)
open semanticPrimitives (Conv data_v source_eval_state stamp state v)
open source_eval_oracleProof (compiler_instance mk_compiler_fun_from_ci v_fun_abs)
open source_to_source (inc_compile)
open sptree (fromAList mapi)
open stackLang (store_name)
open stackProps (fixed_names)
open stack_names (names_ok)
open stack_remove (max_stack_alloc store_offset)
open stack_removeProof (get_stack_heap_limit)
open stack_to_lab (prog_to_section)
open targetSem (machine_config)
open wordLang (max_var)
open word_to_stack (compile_word_to_stack)
open word_to_word (full_compile_single)

/- HOL4: ∀asm_conf c.
    backend_config_ok asm_conf c ⇔
    c.source_conf = prim_src_config ∧ 0 < c.clos_conf.max_app ∧ c.clos_conf.max_app ≤ max_app_limit ∧
    c.bvl_conf.next_name2 = bvl_num_stubs + 2 ∧ LENGTH asm_conf.avoid_regs + 13 ≤ asm_conf.reg_count ∧
    c.lab_conf.pos = 0 ∧ isEmpty c.lab_conf.labels ∧ conf_ok (isa_bits asm_conf) c.data_conf ∧
    (c.data_conf.has_longdiv ⇒ asm_conf.ISA = x86_64) ∧
    (c.data_conf.has_div ⇒ asm_conf.ISA = ARMv8 ∨ asm_conf.ISA = MIPS ∨ asm_conf.ISA = RISC_V) ∧
    (c.data_conf.has_imul ⇒ asm_conf.ISA ∈ {x86_64; ARMv7; ARMv8; MIPS; RISC_V}) ∧
    (c.data_conf.has_idiv ⇒ asm_conf.ISA ∈ {x86_64; ARMv8; MIPS; RISC_V}) ∧
    (c.data_conf.has_fp_tern ⇔ asm_conf.ISA = ARMv7 ∧ 2 < asm_conf.fp_reg_count) ∧
    (c.data_conf.has_fp_ops ⇔ 1 < asm_conf.fp_reg_count) ∧
    max_stack_alloc ≤ 2 * max_heap_limit (isa_bits asm_conf) c.data_conf − 1 ∧ (c.stack_conf.perf_calls ⇔ F) ∧
    addr_offset_ok asm_conf 0 ∧ hw_offset_ok asm_conf 0 ∧ (∀w. -8 ≤ w ∧ w ≤ 8 ⇒ byte_offset_ok asm_conf w) ∧
    asm_conf.valid_imm (INL Add) 8 ∧ asm_conf.valid_imm (INL Add) 4 ∧ asm_conf.valid_imm (INL Add) 1 ∧
    asm_conf.valid_imm (INL Sub) 1 ∧ OPTION_ALL (EVERY (λx. ∃s. x = ExtCall s)) c.lab_conf.ffi_names ∧
    find_name c.stack_conf.reg_names PERMUTES 𝕌(:num) ∧
    names_ok c.stack_conf.reg_names asm_conf.reg_count asm_conf.avoid_regs ∧
    fixed_names c.stack_conf.reg_names asm_conf ∧
    (∀s. addr_offset_ok asm_conf (store_offset (arch_wordsize asm_conf.ISA) s)) ∧
    (∀s. hw_offset_ok asm_conf (store_offset (arch_wordsize asm_conf.ISA) s)) ∧
    ∀n. n ≤ max_stack_alloc ⇒
        asm_conf.valid_imm (INL Sub) (&(n * arch_bytes (arch_wordsize asm_conf.ISA))) ∧
        asm_conf.valid_imm (INL Add) (&(n * arch_bytes (arch_wordsize asm_conf.ISA))) -/
def backend_config_ok (asm_conf : asm_config) (c : backend.config) : Prop :=
  backend.config.source_conf c = prim_src_config ∧
    0 < clos_to_bvl.config.max_app (backend.config.clos_conf c) ∧
      clos_to_bvl.config.max_app (backend.config.clos_conf c) ≤ max_app_limit ∧
        bvl_to_bvi.recordtype.config.seldef.next_name2 (backend.config.bvl_conf c) = bvl_num_stubs + 2 ∧
          LENGTH (asm_config.avoid_regs asm_conf) + 13 ≤ asm_config.reg_count asm_conf ∧
            lab_to_target.config.pos (backend.config.lab_conf c) = 0 ∧
              lab_to_target.config.labels (backend.config.lab_conf c) = LN ∧
                conf_ok (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) (backend.config.data_conf c) ∧
                  (data_to_word.recordtype.config.seldef.has_longdiv (backend.config.data_conf c) →
                      asm_config.ISA asm_conf = x86_64) ∧
                    (data_to_word.recordtype.config.seldef.has_div (backend.config.data_conf c) →
                        asm_config.ISA asm_conf = ARMv8 ∨
                          asm_config.ISA asm_conf = MIPS ∨ asm_config.ISA asm_conf = RISC_V) ∧
                      (data_to_word.recordtype.config.seldef.has_imul (backend.config.data_conf c) →
                          IN (asm_config.ISA asm_conf)
                            (INSERT x86_64 (INSERT ARMv7 (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY)))))) ∧
                        (data_to_word.recordtype.config.seldef.has_idiv (backend.config.data_conf c) →
                            IN (asm_config.ISA asm_conf)
                              (INSERT x86_64 (INSERT ARMv8 (INSERT MIPS (INSERT RISC_V EMPTY))))) ∧
                          data_to_word.recordtype.config.seldef.has_fp_tern (backend.config.data_conf c) =
                              (asm_config.ISA asm_conf = ARMv7 ∧ 2 < asm_config.fp_reg_count asm_conf) ∧
                            data_to_word.recordtype.config.seldef.has_fp_ops (backend.config.data_conf c) =
                                (1 < asm_config.fp_reg_count asm_conf) ∧
                              max_stack_alloc ≤
                                  2 *
                                      max_heap_limit (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf)))
                                        (backend.config.data_conf c) -
                                    1 ∧
                                stack_to_lab.recordtype.config.seldef.perf_calls (backend.config.stack_conf c) = False ∧
                                  int_offset_ok (asm_config.addr_offset asm_conf) (int_of_num 0) ∧
                                    int_offset_ok (asm_config.hw_offset asm_conf) (int_of_num 0) ∧
                                      (∀ (w : Int),
                                          -int_of_num 8 ≤ w ∧ w ≤ int_of_num 8 →
                                            int_offset_ok (asm_config.byte_offset asm_conf) w) ∧
                                        asm_config.valid_imm asm_conf (Sum.inl asm.Add) (int_of_num 8) ∧
                                          asm_config.valid_imm asm_conf (Sum.inl asm.Add) (int_of_num 4) ∧
                                            asm_config.valid_imm asm_conf (Sum.inl asm.Add) (int_of_num 1) ∧
                                              asm_config.valid_imm asm_conf (Sum.inl asm.Sub) (int_of_num 1) ∧
                                                OPTION_ALL (EVERY fun x => ∃ s, x = ExtCall s)
                                                    (lab_to_target.config.ffi_names (backend.config.lab_conf c)) ∧
                                                  BIJ
                                                      (tlookup
                                                        (stack_to_lab.recordtype.config.seldef.reg_names
                                                          (backend.config.stack_conf c)))
                                                      UNIV UNIV ∧
                                                    names_ok
                                                        (stack_to_lab.recordtype.config.seldef.reg_names
                                                          (backend.config.stack_conf c))
                                                        (asm_config.reg_count asm_conf)
                                                        (asm_config.avoid_regs asm_conf) ∧
                                                      fixed_names
                                                          (stack_to_lab.recordtype.config.seldef.reg_names
                                                            (backend.config.stack_conf c))
                                                          asm_conf ∧
                                                        (∀ (s : store_name),
                                                            int_offset_ok (asm_config.addr_offset asm_conf)
                                                              (store_offset (arch_wordsize (asm_config.ISA asm_conf))
                                                                s)) ∧
                                                          (∀ (s : store_name),
                                                              int_offset_ok (asm_config.hw_offset asm_conf)
                                                                (store_offset (arch_wordsize (asm_config.ISA asm_conf))
                                                                  s)) ∧
                                                            ∀ (n : Nat),
                                                              n ≤ max_stack_alloc →
                                                                asm_config.valid_imm asm_conf (Sum.inl asm.Sub)
                                                                    (int_of_num
                                                                      (n *
                                                                        arch_bytes
                                                                          (arch_wordsize (asm_config.ISA asm_conf)))) ∧
                                                                  asm_config.valid_imm asm_conf (Sum.inl asm.Add)
                                                                    (int_of_num
                                                                      (n *
                                                                        arch_bytes
                                                                          (arch_wordsize (asm_config.ISA asm_conf))))

/- HOL4: ∀asm_conf c mc.
    mc_init_ok asm_conf c mc ⇔
    isa_bits asm_conf = dimindex (:α) ∧
    EVERY
      (λr.
         MEM
           (find_name c.stack_conf.reg_names (r + mc.target.config.reg_count − (LENGTH mc.target.config.avoid_regs + 5)))
           mc.callee_saved_regs) [2; 3; 4] ∧ find_name c.stack_conf.reg_names 4 = mc.len2_reg ∧
    find_name c.stack_conf.reg_names 3 = mc.ptr2_reg ∧ find_name c.stack_conf.reg_names 2 = mc.len_reg ∧
    find_name c.stack_conf.reg_names 1 = mc.ptr_reg ∧
    find_name c.stack_conf.reg_names 0 = (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ∧
    (c.data_conf.be ⇔ mc.target.config.big_endian) ∧
    (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc.len_reg ∧
    (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc.ptr_reg ∧
    (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc.len2_reg ∧
    (case mc.target.config.link_reg of NONE => 0 | SOME n => n) ≠ mc.ptr2_reg ∧
    ¬MEM (case mc.target.config.link_reg of NONE => 0 | SOME n => n) mc.callee_saved_regs ∧ asm_conf = mc.target.config -/
def mc_init_ok {α β γ : Type} (asm_conf : asm_config) (c : backend.config) (mc : machine_config α β γ) : Prop :=
  arch_width_bits (arch_wordsize (asm_config.ISA asm_conf)) = dimindex α ∧
    EVERY
        (fun r =>
          IN
            (tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c))
              (r + asm_config.reg_count (target.config (machine_config.target mc)) -
                (LENGTH (asm_config.avoid_regs (target.config (machine_config.target mc))) + 5)))
            (LIST_TO_SET (machine_config.callee_saved_regs mc)))
        [2, 3, 4] ∧
      tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) 4 =
          machine_config.len2_reg mc ∧
        tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) 3 =
            machine_config.ptr2_reg mc ∧
          tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) 2 =
              machine_config.len_reg mc ∧
            tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) 1 =
                machine_config.ptr_reg mc ∧
              (tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) 0 =
                  match asm_config.link_reg (target.config (machine_config.target mc)) with
                  | none => 0
                  | some n => n) ∧
                data_to_word.recordtype.config.seldef.be (backend.config.data_conf c) =
                    asm_config.big_endian (target.config (machine_config.target mc)) ∧
                  ¬(match asm_config.link_reg (target.config (machine_config.target mc)) with
                        | none => 0
                        | some n => n) =
                        machine_config.len_reg mc ∧
                    ¬(match asm_config.link_reg (target.config (machine_config.target mc)) with
                          | none => 0
                          | some n => n) =
                          machine_config.ptr_reg mc ∧
                      ¬(match asm_config.link_reg (target.config (machine_config.target mc)) with
                            | none => 0
                            | some n => n) =
                            machine_config.len2_reg mc ∧
                        ¬(match asm_config.link_reg (target.config (machine_config.target mc)) with
                              | none => 0
                              | some n => n) =
                              machine_config.ptr2_reg mc ∧
                          ¬IN
                                (match asm_config.link_reg (target.config (machine_config.target mc)) with
                                | none => 0
                                | some n => n)
                                (LIST_TO_SET (machine_config.callee_saved_regs mc)) ∧
                            asm_conf = target.config (machine_config.target mc)

/- HOL4: ∀reg_names. heap_regs reg_names = (find_name reg_names 2,find_name reg_names 4) -/
def heap_regs (reg_names : spt Nat) : Nat × Nat := (tlookup reg_names 2, tlookup reg_names 4)

/- HOL4: ∀asm_conf c source. cake_configs (:α) asm_conf c source = state_orac_states (compile_inc_progs T asm_conf) c source -/
def cake_configs (α : Type) (asm_conf : asm_config) (c : backend.config) (source : Nat → (Nat × Nat) × List dec) : Nat → backend.config :=
  state_orac_states (compile_inc_progs True asm_conf) c source

/- HOL4: ∀asm_conf c source f g i.
    cake_orac (:α) asm_conf c source f g i =
    (let
       c = cake_configs (:α) asm_conf c source i;
       (_0,progs) = compile_inc_progs T asm_conf c (source i)
     in
       (f c,g progs)) -/
def cake_orac {β γ : Type} (α : Type) (asm_conf : asm_config) (c : backend.config) (source : Nat → (Nat × Nat) × List dec) (f : backend.config → γ) (g : backend_progs → β) (i : Nat) : γ × β :=
  let c := cake_configs α asm_conf c source i;
  let (_, progs) := compile_inc_progs True asm_conf c (source i);
  (f c, g progs)

/- HOL4: ∀c. config_tuple2 c =
      (c.bvl_conf.inlines,c.bvl_conf.next_name1,c.bvl_conf.next_name2,c.bvl_conf.next_name3,c.bvl_conf.bvi_inlines,
       c.word_conf.bitmaps_length,c.lab_conf) -/
def config_tuple2 (c : backend.config) : spt (Nat × bvl.exp) × Nat × Nat × Nat × spt (Nat × bvi.exp) × Nat × lab_to_target.config :=
  (bvl_to_bvi.recordtype.config.seldef.inlines (backend.config.bvl_conf c),
    bvl_to_bvi.recordtype.config.seldef.next_name1 (backend.config.bvl_conf c),
    bvl_to_bvi.recordtype.config.seldef.next_name2 (backend.config.bvl_conf c),
    bvl_to_bvi.recordtype.config.seldef.next_name3 (backend.config.bvl_conf c),
    bvl_to_bvi.recordtype.config.seldef.bvi_inlines (backend.config.bvl_conf c),
    word_to_stack.config.bitmaps_length (backend.config.word_conf c), backend.config.lab_conf c)

/- HOL4: ∀c. config_tuple1 c =
      (c.source_conf,c.clos_conf.next_loc,option_val_approx_spt c.clos_conf.known_conf,FST c.clos_conf.call_state,
       config_tuple2 c) -/
def config_tuple1 (c : backend.config) : source_to_flat.config ×
  Nat ×
    spt val_approx ×
      spt Unit × spt (Nat × bvl.exp) × Nat × Nat × Nat × spt (Nat × bvi.exp) × Nat × lab_to_target.config :=
  (backend.config.source_conf c, clos_to_bvl.config.next_loc (backend.config.clos_conf c),
    option_val_approx_spt (clos_to_bvl.config.known_conf (backend.config.clos_conf c)),
    Prod.fst (clos_to_bvl.config.call_state (backend.config.clos_conf c)), config_tuple2 c)

/- HOL4: ∀f_inc x. state_co_fun f_inc x = (let ((cfg1,cfg2),p) = x; (_0,p') = f_inc cfg1 p in (cfg2,p')) -/
def state_co_fun {α β γ δ ε : Type} (f_inc : γ → δ → ε × β) (x : (γ × α) × δ) : α × β :=
  let ((cfg1, cfg2), p) := x;
  let (_, p') := f_inc cfg1 p;
  (cfg2, p')

/- HOL4: ∀c word_prog.
    compute_stack_frame_sizes c word_prog =
    (let
       reg_count = c.reg_count − LENGTH c.avoid_regs − 5
     in
       mapi
         (λn (arg_count,prog,md).
            (let
               stack_arg_count = arg_count − reg_count;
               stack_var_count = MAX (max_var (isa_bits c) prog DIV 2 + 1 − reg_count) stack_arg_count
             in
               if stack_var_count = 0 then 0 else stack_var_count + 1)) (fromAList word_prog)) -/
def compute_stack_frame_sizes {α : Type} (c : asm_config) (word_prog : List (Nat × Nat × wordLang.prog × α)) : spt Nat :=
  let reg_count := asm_config.reg_count c - LENGTH (asm_config.avoid_regs c) - 5;
  mapi
    (fun n (arg_count, (prog, _)) =>
      let stack_arg_count := arg_count - reg_count;
      let stack_var_count :=
        MAX (max_var (arch_width_bits (arch_wordsize (asm_config.ISA c))) prog / 2 + 1 - reg_count) stack_arg_count;
      if stack_var_count = 0 then 0 else stack_var_count + 1)
    (fromAList word_prog)

/- HOL4: is_64_bits (:α) ⇔ dimindex (:α) = 64 -/
def is_64_bits (α : Type) : Prop := dimindex α = 64

/- HOL4: ∀ffi po asm_conf c prog stack_heap_limit.
    is_safe_for_space (:α) ffi po asm_conf c prog stack_heap_limit ⇔
    (let
       data_prog = SND (to_data c prog);
       word_prog = SND (to_word asm_conf c prog)
     in
       data_lang_safe_for_space ffi po (fromAList data_prog)
         (compute_limits c.data_conf.len_size (is_64_bits (:α)) c.data_conf.has_fp_ops c.data_conf.has_fp_tern
            stack_heap_limit) (compute_stack_frame_sizes asm_conf word_prog) InitGlobals_location ∧
       c.data_conf.gc_kind ≠ None) -/
def is_safe_for_space {β : Type} [Nonempty β] (α : Type) (ffi : ffi_state β) (po : Nat → Nat → Prop) (asm_conf : asm_config) (c : backend.config) (prog : List dec) (stack_heap_limit : Nat × Nat) : Prop :=
  let data_prog := Prod.snd (to_data c prog);
  let word_prog := Prod.snd (backend.to_word asm_conf c prog);
  data_lang_safe_for_space ffi po (fromAList data_prog)
      (compute_limits (data_to_word.recordtype.config.seldef.len_size (backend.config.data_conf c)) (is_64_bits α)
        (data_to_word.recordtype.config.seldef.has_fp_ops (backend.config.data_conf c))
        (data_to_word.recordtype.config.seldef.has_fp_tern (backend.config.data_conf c)) stack_heap_limit)
      (compute_stack_frame_sizes asm_conf word_prog) InitGlobals_location ∧
    ¬data_to_word.recordtype.config.seldef.gc_kind (backend.config.data_conf c) = None

/- HOL4: ∀asm_conf c mc ms.
    read_limits asm_conf c mc ms =
    get_stack_heap_limit (2 * max_heap_limit (dimindex (:α)) c.data_conf − 1)
      (mc.target.get_reg ms (find_name c.stack_conf.reg_names 2),
       mc.target.get_reg ms (find_name c.stack_conf.reg_names 3),
       mc.target.get_reg ms (find_name c.stack_conf.reg_names 4)) -/
def read_limits {α β γ : Type} (asm_conf : asm_config) (c : backend.config) (mc : machine_config α β γ) (ms : β) : Nat × Nat :=
  get_stack_heap_limit (2 * max_heap_limit (dimindex α) (backend.config.data_conf c) - 1)
    (target.get_reg (machine_config.target mc) ms
        (tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) 2),
      target.get_reg (machine_config.target mc) ms
        (tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) 3),
      target.get_reg (machine_config.target mc) ms
        (tlookup (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) 4))

/- HOL4: ∀ci.
    mk_src_eval_state ci (:'ffi) =
    <|decode_decs := v_fun_abs ci.decs_dom ci.decs_v; env_id_counter := (0,0,1);
      init_ok :=
        (λst cl.
           st = ci.config_v ci.init_state ∧
           compiler_closure (mk_compiler_fun_from_ci ci) (v_fun_abs ci.decs_dom ci.decs_v) (ci.config_v ci.init_state)
             cl (:'ffi)); initialised := F; closure := Conv NONE []; history := []|> -/
def mk_src_eval_state {α ffi : Type} : compiler_instance α → itself ffi → source_eval_state
  | ci, itself.the_value =>
    {
      decode_decs := v_fun_abs (compiler_instance.decs_dom ci) (compiler_instance.decs_v ci), env_id_counter := (0, 0, 1),
      init_ok := fun st cl =>
        st = compiler_instance.config_v ci (compiler_instance.init_state ci) ∧
          compiler_closure (mk_compiler_fun_from_ci ci)
            (v_fun_abs (compiler_instance.decs_dom ci) (compiler_instance.decs_v ci))
            (compiler_instance.config_v ci (compiler_instance.init_state ci)) cl (itself.the_value : itself ffi),
      initialised := False, closure := Conv none [], history := [] : source_eval_state }

/- HOL4: (∀s0. add_eval_state NONE s0 = s0) ∧
  ∀ci s0. add_eval_state (SOME ci) s0 = s0 with eval_state := SOME (mk_src_eval_state ci (:'ffi)) -/
def add_eval_state {α ffi : Type} : Option (compiler_instance α) → state ffi → state ffi
  | none, s0 => s0
  | some ci, s0 => { s0 with eval_state := some (mk_src_eval_state ci (itself.the_value : itself ffi)) }

/- HOL4: (opt_eval_config_wf (:α) asm_conf c' (SOME ci) ⇔
   ci.compiler_fun = compile_inc_progs_for_eval asm_conf ∧ INJ ci.config_v 𝕌(:backend$config) 𝕌(:semanticPrimitives$v) ∧
   ci.init_state = c' ∧ ∀cfg. data_v (ci.config_v cfg)) ∧ (opt_eval_config_wf (:α) asm_conf c' NONE ⇔ T) -/
def opt_eval_config_wf (α : Type) : asm_config → backend.config → Option (compiler_instance backend.config) → Prop
  | asm_conf, c', some ci =>
    compiler_instance.compiler_fun ci = compile_inc_progs_for_eval asm_conf ∧
      INJ (compiler_instance.config_v ci) UNIV UNIV ∧
        compiler_instance.init_state ci = c' ∧ ∀ (cfg : backend.config), data_v (compiler_instance.config_v ci cfg)
  | asm_conf, c', none => True

/- HOL4: ∀asm_conf c cfg.
    backend_from_data_tuple_cc (:α) asm_conf c cfg =
    OPTION_MAP (bytes_to_mlstring ## MAP (upper_n2w (arch_wordsize asm_conf.ISA)) ## I) ∘
    (λprogs.
       (λ(bm0,cfg) progs.
          (λ(progs,fs,bm).
             OPTION_MAP (λ(bytes,cfg). (bytes,append (FST bm),SND bm,cfg))
               (compile asm_conf cfg
                  (MAP prog_to_section
                     (MAP (prog_comp c.stack_conf.reg_names)
                        (MAP
                           (prog_comp (arch_wordsize asm_conf.ISA) c.stack_conf.jump asm_conf.addr_offset
                              (asm_conf.reg_count − (LENGTH asm_conf.avoid_regs + 3))) (MAP prog_comp progs))))))
            (compile_word_to_stack asm_conf F (asm_conf.reg_count − (LENGTH asm_conf.avoid_regs + 3) − 2) progs
               (Nil,bm0))) cfg
         (MAP
            (λp.
               full_compile_single (isa_bits asm_conf) asm_conf.two_reg_arith
                 (asm_conf.reg_count − (LENGTH asm_conf.avoid_regs + 5)) c.word_to_word_conf.reg_alg asm_conf (p,NONE))
            progs)) ∘ MAP (compile_part (ensure_fp_conf_ok asm_conf c.data_conf)) -/
def backend_from_data_tuple_cc (α : Type) (asm_conf : asm_config) (c : backend.config) (cfg : Nat × lab_to_target.config) : List (Nat × Nat × dataLang.prog × metadata) → Option (mlstring × List (word (Fin 64)) × Nat × lab_to_target.config) :=
  (OPTION_MAP (PAIR_MAP bytes_to_mlstring (PAIR_MAP (MAP (upper_n2w (arch_wordsize (asm_config.ISA asm_conf)))) I)) :
      Option (List (word (Fin 8)) × List Nat × Nat × lab_to_target.config) →
        Option (mlstring × List (word (Fin 64)) × Nat × lab_to_target.config)) ∘
    (fun progs =>
        (let (bm0, cfg) := cfg;
          fun progs =>
          let (progs, p) :=
            compile_word_to_stack asm_conf (decide False)
              (asm_config.reg_count asm_conf - (LENGTH (asm_config.avoid_regs asm_conf) + (3 : Nat)) - (2 : Nat)) progs
              (app_list.Nil, bm0);
          (fun (_, bm) =>
              OPTION_MAP (fun (bytes, cfg) => (bytes, append (Prod.fst bm), Prod.snd bm, cfg))
                (compile asm_conf cfg
                  (MAP prog_to_section
                    (MAP
                      (stack_names.prog_comp
                          (stack_to_lab.recordtype.config.seldef.reg_names (backend.config.stack_conf c)) :
                        Nat × stackLang.prog × metadata → Nat × stackLang.prog × metadata)
                      (MAP
                        (stack_remove.prog_comp (arch_wordsize (asm_config.ISA asm_conf))
                            (stack_to_lab.recordtype.config.seldef.jump (backend.config.stack_conf c))
                            (asm_config.addr_offset asm_conf)
                            (asm_config.reg_count asm_conf - (LENGTH (asm_config.avoid_regs asm_conf) + (3 : Nat))) :
                          Nat × stackLang.prog × metadata → Nat × stackLang.prog × metadata)
                        (MAP stack_alloc.prog_comp progs))))) :
              List Nat × app_list Nat × Nat → Option (List (word (Fin 8)) × List Nat × Nat × lab_to_target.config))
            p)
          (MAP
            (fun p =>
              full_compile_single (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf)))
                (asm_config.two_reg_arith asm_conf)
                (asm_config.reg_count asm_conf - (LENGTH (asm_config.avoid_regs asm_conf) + (5 : Nat)))
                (word_to_word.recordtype.config.seldef.reg_alg (backend.config.word_to_word_conf c)) asm_conf (p, none))
            progs)) ∘
      MAP fun x => compile_part (ensure_fp_conf_ok asm_conf (backend.config.data_conf c)) x

/- HOL4: ∀asm_conf c.
    backend_from_flat_tuple_cc (:α) asm_conf c =
    pure_cc inc_compile_decs
      (compile_common_inc c.clos_conf
         (pure_cc (compile_inc c.clos_conf.max_app)
            (full_cc c.bvl_conf (pure_cc compile_prog (backend_from_data_tuple_cc (:α) asm_conf c))))) -/
def backend_from_flat_tuple_cc (α : Type) (asm_conf : asm_config) (c : backend.config) : Nat ×
    spt val_approx ×
      spt Unit × spt (Nat × bvl.exp) × Nat × Nat × Nat × spt (Nat × bvi.exp) × Nat × lab_to_target.config →
  List flatLang.exp →
    Option
      (mlstring ×
        List (word (Fin 64)) ×
          Nat ×
            spt val_approx ×
              spt Unit × spt (Nat × bvl.exp) × Nat × Nat × Nat × spt (Nat × bvi.exp) × Nat × lab_to_target.config) :=
  pure_cc flat_to_clos.inc_compile_decs
    (compile_common_inc (backend.config.clos_conf c)
      (pure_cc (compile_inc (clos_to_bvl.config.max_app (backend.config.clos_conf c)))
        (full_cc (backend.config.bvl_conf c) (pure_cc compile_prog (backend_from_data_tuple_cc α asm_conf c)))))

/- HOL4: ∀ci. eval_ci ci = ci with decs_compile := inc_compile ∘ inc_compile_decs -/
def eval_ci {α : Type} (ci : compiler_instance α) : compiler_instance α :=
  { ci with decs_compile := inc_compile ∘ source_eval_init.inc_compile_decs }

/- HOL4: ∀ci. eval_C ci = (λ(a,b,q). mk_compiler_fun_from_ci ci (a,b,@ds. inc_compile (inc_compile_decs ds) = q)) -/
def eval_C {α : Type} (ci : compiler_instance α) : (Nat × Nat) × v × List dec → Option (v × mlstring × List (word (Fin 64))) :=
  fun (a, (b, q)) =>
    mk_compiler_fun_from_ci ci (a, b, SELECT fun ds => inc_compile (source_eval_init.inc_compile_decs ds) = q)

/- HOL4: ∀ci. eval_C_init ci = (λ(a,b,ds). eval_C ci (a,b,inc_compile ds)) -/
def eval_C_init {α : Type} (ci : compiler_instance α) : (Nat × Nat) × v × List dec → Option (v × mlstring × List (word (Fin 64))) :=
  fun (a, (b, ds)) => eval_C ci (a, b, inc_compile ds)

/- HOL4: ∀x. the_EvalDecs (EvalDecs x) = x -/
/-- HOL4 gives no value for the remaining arguments. -/
opaque the_EvalDecs_unspecified : eval_state → eval_decs_state
def the_EvalDecs : eval_state → eval_decs_state
  | EvalDecs x => x
  | x1 => the_EvalDecs_unspecified x1

end backendProof
