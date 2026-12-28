import CakeML.Compiler.Backend.Proofs.DataToWordGcProof
import CakeML.Compiler.Backend.Proofs.StackAllocProof
import CakeML.Compiler.Backend.Proofs.StackNamesProof
import CakeML.Compiler.Backend.Proofs.StackRemoveProof
import CakeML.Compiler.Backend.Proofs.WordToStackProof
import CakeML.Compiler.Backend.Semantics.LabProps
import CakeML.Compiler.Backend.StackToLab
import CakeML.Aux.M20PartK.Flatten
import CakeML.Aux.M20PartL.Init
import CakeML.Aux.M20PartL.Sem
import CakeML.Aux.M20PartL.Driver
import CakeML.Aux.M20PartM.Chain
import CakeML.Aux.M20PartM.Init
import CakeML.Aux.M20PartM.Preserve
import CakeML.Aux.M20PartM.Remove
import CakeML.Aux.M20PartM.Labels
import CakeML.Aux.M20PartM.Lines
import CakeML.Aux.M20PartM.Basic
import CakeML.Aux.M20PartN.Stubs
import CakeML.Aux.M20PartN.Raw
import CakeML.Aux.M20PartN.Programs
import CakeML.Aux.M20PartO.Helpers

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace stack_to_labProof
open HOL
open asm (addr arch_width binop cmp inst memop reg_imm)
open backend_common (metadata stack_num_stubs)
open bvl_to_bvi (InitGlobals_location)
open data_to_word (gc_kind)
open ffi (FFI_outcome Resource_limit_hit Success ffi_state ffiname final_event outcome)
open labLang (Section_num asm_or_shmem asm_with_lab line sec)
open labProps (sec_labels_ok)
open labSem (asm_fetch_aux is_Label loc_to_pc)
open misc (app_list append good_dimindex tlookup word_list word_list_exists)
open mlstring (mlstring)
open set_sep (STAR fun2set)
open sptree (domain fromAList lookup subspt)
open stackLang (Alloc BitmapLoad Call DataBufferWrite FFI Get If Inst Install JumpLower LocValue Loop OpCurrHeap Raise RawCall Return Set ShMemOp Skip StackAlloc StackFree StackGetSize StackLoad StackLoadAny StackSetSize StackStore StackStoreAny StoreConsts Tick prog store_name)
open stackProps (alloc_arg call_args reg_bound)
open stackSem (evaluate result)
open stack_alloc (next_lab)
open stack_removeProof (make_init_any make_init_opt)
open stack_to_lab (find_lab flatten is_gen_gc prog_to_section)
open targetSem (machine_result)
open wordSem (Loc Word buffer word_loc)

/- HOL4: ∀regs dest.
    dest_to_loc regs dest = case dest of INL p => p | INR r => case regs⟨r⟩ of Word v => ARB | Loc loc v3 => loc -/
def dest_to_loc {α β : Type} (regs : fmap α (word_loc β)) (dest : Nat ⊕ α) : Nat :=
  match dest with
  | .inl p => p
  | .inr r =>
    match FAPPLY regs r with
    | .Word _ => ARB
    | .Loc loc _ => loc

/- HOL4: ∀regs dest.
    dest_to_loc' regs dest = case dest of INL p => p | INR r => case regs r of Word v => ARB | Loc loc v3 => loc -/
def dest_to_loc' {α β : Type} (regs : α → word_loc β) (dest : Nat ⊕ α) : Nat :=
  match dest with
  | .inl p => p
  | .inr r =>
    match regs r with
    | .Word _ => ARB
    | .Loc loc _ => loc

/- HOL4: (∀n code. code_installed n [] code ⇔ T) ∧
  ∀n x xs code.
    code_installed n (x::xs) code ⇔
    if is_Label x then
      (case x of Label l1 l2 v2 => loc_to_pc l1 l2 code = SOME n | Asm v3 v4 v5 => ARB | LabAsm v9 v10 v11 v12 => ARB) ∧
      code_installed n xs code
    else asm_fetch_aux n code = SOME x ∧ code_installed (n + 1) xs code -/
def code_installed : Nat → List line → List sec → Prop
  | n, [], code => True
  | n, x :: xs, code =>
    if is_Label x then
      (match x with
        | .Label l1 l2 _ => loc_to_pc l1 l2 code = some n
        | _ => ARB) ∧
        code_installed n xs code
    else asm_fetch_aux n code = some x ∧ code_installed (n + 1) xs code

/- HOL4: (∀n code. code_installed' n [] code ⇔ T) ∧
  ∀n x xs code.
    code_installed' n (x::xs) code ⇔
    if is_Label x then code_installed' n xs code else asm_fetch_aux n code = SOME x ∧ code_installed' (n + 1) xs code -/
def code_installed' : Nat → List line → List sec → Prop
  | n, [], code => True
  | n, x :: xs, code =>
    if is_Label x then code_installed' n xs code else asm_fetch_aux n code = some x ∧ code_installed' (n + 1) xs code

/- HOL4: (∀n code. labs_correct n [] code ⇔ T) ∧
  ∀n x xs code.
    labs_correct n (x::xs) code ⇔
    if is_Label x then
      labs_correct n xs code ∧
      case x of Label l1 l2 v2 => loc_to_pc l1 l2 code = SOME n | Asm v14 v15 v16 => T | LabAsm v17 v18 v19 v20 => T
    else labs_correct (n + 1) xs code -/
def labs_correct : Nat → List line → List sec → Prop
  | n, [], code => True
  | n, x :: xs, code =>
    if is_Label x then
      labs_correct n xs code ∧
        match x with
        | .Label l1 l2 _ => loc_to_pc l1 l2 code = some n
        | _ => True
    else labs_correct (n + 1) xs code

/- HOL4: ∀code.
    labels_ok code ⇔
    ALL_DISTINCT (MAP (λs. case s of Section n v1 v2 => n) code) ∧
    EVERY
      (λs.
         case s of
           Section n lines v2 =>
             (let labs = extract_labels lines in EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0) labs ∧ ALL_DISTINCT labs)) code -/
def labels_ok (code : List sec) : Prop :=
  ALL_DISTINCT
      (MAP
        (fun s =>
          match s with
          | .Section n _ _ => n)
        code) ∧
    EVERY
      (fun s =>
        match s with
        | .Section n lines _ =>
          let labs := labProps.extract_labels lines;
          EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0) labs ∧ ALL_DISTINCT labs)
      code

/- HOL4: ∀s t.
    state_rel s t ⇔
    (∀n v. FLOOKUP s.regs n = SOME v ⇒ read_reg n t = v) ∧ (∀n v. FLOOKUP s.fp_regs n = SOME v ⇒ t.fp_regs n = v) ∧
    t.mem = s.memory ∧ t.mem_domain = s.mdomain ∧ t.shared_mem_domain = s.sh_mdomain ∧ (t.be ⇔ s.be) ∧ t.ffi = s.ffi ∧
    t.clock = s.clock ∧
    (∀n prog md.
       lookup n s.code = SOME (prog,md) ⇒
       call_args prog t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg ∧
       ∃pc.
         code_installed pc (append (FST (flatten T prog n (next_lab prog 2) [] []))) t.code ∧
         loc_to_pc n 0 t.code = SOME pc) ∧ domain s.code = set (MAP Section_num t.code) ∧ EVERY sec_labels_ok t.code ∧
    ¬t.failed ∧ t.link_reg ≠ t.len_reg ∧ t.link_reg ≠ t.ptr_reg ∧ t.link_reg ≠ t.len2_reg ∧ t.link_reg ≠ t.ptr2_reg ∧
    t.link_reg ∉ s.ffi_save_regs ∧ (∀k i n. k ∈ s.ffi_save_regs ⇒ t.io_regs n i k = NONE) ∧
    (∀k n. k ∈ s.ffi_save_regs ⇒ t.cc_regs n k = NONE) ∧ (∀x. x ∈ s.mdomain ⇒ w2n x MOD (dimindex (:α) DIV 8) = 0) ∧
    (∀x. x ∈ s.sh_mdomain ⇒ w2n x MOD (dimindex (:α) DIV 8) = 0) ∧ s.code_buffer = t.code_buffer ∧
    s.compile = (λc p. t.compile c (MAP prog_to_section p)) ∧
    t.compile_oracle = (λn. (let (c,p,_0) = s.compile_oracle n in (c,MAP prog_to_section p))) ∧
    (∀k. (let
            (c,ps,_1) = s.compile_oracle k
          in
            EVERY
              (λ(n,p,md).
                 call_args p t.ptr_reg t.len_reg t.ptr2_reg t.len2_reg t.link_reg ∧
                 EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p)) ps ∧
            ALL_DISTINCT (MAP FST ps))) ∧ ¬s.use_stack ∧ ¬s.use_store ∧ ¬s.use_alloc ∧ good_dimindex (:α) -/
def state_rel {α γ ffi : Type} (s : stackSem.state α γ ffi) (t : labSem.state α γ ffi) : Prop :=
  (∀ (n : Nat) (v : word_loc α), FLOOKUP (stackSem.state.regs s) n = some v → labSem.state.regs t n = v) ∧
    (∀ (n : Nat) (v : word (Fin 64)), FLOOKUP (stackSem.state.fp_regs s) n = some v → labSem.state.fp_regs t n = v) ∧
      labSem.state.mem t = stackSem.state.memory s ∧
        labSem.state.mem_domain t = stackSem.state.mdomain s ∧
          labSem.state.shared_mem_domain t = stackSem.state.sh_mdomain s ∧
            labSem.state.be t = (stackSem.state.be s = true) ∧
              labSem.state.ffi t = stackSem.state.ffi s ∧
                labSem.state.clock t = stackSem.state.clock s ∧
                  (∀ (n : Nat) (prog : prog) (md : metadata),
                      lookup n (stackSem.state.code s) = some (prog, md) →
                        call_args prog (labSem.state.ptr_reg t) (labSem.state.len_reg t) (labSem.state.ptr2_reg t)
                            (labSem.state.len2_reg t) (labSem.state.link_reg t) ∧
                          ∃ pc,
                            code_installed pc (append (Prod.fst (flatten True prog n (next_lab prog 2) [] [])))
                                (labSem.state.code t) ∧
                              loc_to_pc n 0 (labSem.state.code t) = some pc) ∧
                    domain (stackSem.state.code s) = LIST_TO_SET (MAP Section_num (labSem.state.code t)) ∧
                      EVERY sec_labels_ok (labSem.state.code t) ∧
                        ¬labSem.state.failed t ∧
                          ¬labSem.state.link_reg t = labSem.state.len_reg t ∧
                            ¬labSem.state.link_reg t = labSem.state.ptr_reg t ∧
                              ¬labSem.state.link_reg t = labSem.state.len2_reg t ∧
                                ¬labSem.state.link_reg t = labSem.state.ptr2_reg t ∧
                                  ¬IN (labSem.state.link_reg t) (stackSem.state.ffi_save_regs s) ∧
                                    (∀ (k : Nat) (i : ffiname) (n : Nat),
                                        IN k (stackSem.state.ffi_save_regs s) → labSem.state.io_regs t n i k = none) ∧
                                      (∀ (k n : Nat),
                                          IN k (stackSem.state.ffi_save_regs s) → labSem.state.cc_regs t n k = none) ∧
                                        (∀ (x : word α),
                                            IN x (stackSem.state.mdomain s) → w2n x % (dimindex α / 8) = 0) ∧
                                          (∀ (x : word α),
                                              IN x (stackSem.state.sh_mdomain s) → w2n x % (dimindex α / 8) = 0) ∧
                                            stackSem.state.code_buffer s = labSem.state.code_buffer t ∧
                                              (stackSem.state.compile s = fun c p =>
                                                  labSem.state.compile t c (MAP prog_to_section p)) ∧
                                                (labSem.state.compile_oracle t = fun n =>
                                                    let (c, (p, _)) := stackSem.state.compile_oracle s n;
                                                    (c, MAP prog_to_section p)) ∧
                                                  (∀ (k : Nat),
                                                      let (_, (ps, _)) := stackSem.state.compile_oracle s k;
                                                      EVERY
                                                          (fun (n, (p, _)) =>
                                                            call_args p (labSem.state.ptr_reg t)
                                                                (labSem.state.len_reg t) (labSem.state.ptr2_reg t)
                                                                (labSem.state.len2_reg t) (labSem.state.link_reg t) ∧
                                                              EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1)
                                                                  (stackProps.extract_labels p) ∧
                                                                ALL_DISTINCT (stackProps.extract_labels p))
                                                          ps ∧
                                                        ALL_DISTINCT (MAP Prod.fst ps)) ∧
                                                    ¬stackSem.state.use_stack s = true ∧
                                                      ¬stackSem.state.use_store s = true ∧
                                                        ¬stackSem.state.use_alloc s = true ∧ good_dimindex α

inductive result_view where
  | Vloc (_ : Nat) (_ : Nat)
  | Vcont (_ : Nat) (_ : Nat)
  | Vtimeout
  | Verr
  deriving Inhabited

/- HOL4: result_view (Result (Loc n1 n2)) v0 v1 v2 = Vloc n1 n2 ∧ result_view (Exception (Loc n1 n2)) v3 v4 v5 = Vloc n1 n2 ∧
  result_view TimeOut v6 v7 v8 = Vtimeout ∧ result_view (Continue n) l cs v9 = Vcont l (find_lab n cs) ∧
  result_view (Break n) l v10 bs = Vloc l (find_lab n bs) ∧ result_view (Result (Word v32)) v12 v13 v14 = Verr ∧
  result_view (Exception (Word v38)) v12 v13 v14 = Verr ∧ result_view (Halt v24) v12 v13 v14 = Verr ∧
  result_view (FinalFFI v25) v12 v13 v14 = Verr ∧ result_view Error v12 v13 v14 = Verr -/
def result_view_fun {α : Type} : result α → Nat → List Nat → List Nat → result_view
  | result.Result (Loc n1 n2), v0, v1, v2 => result_view.Vloc n1 n2
  | result.Exception (Loc n1 n2), v3, v4, v5 => result_view.Vloc n1 n2
  | result.TimeOut, v6, v7, v8 => result_view.Vtimeout
  | result.Continue n, l, cs, v9 => result_view.Vcont l (find_lab n cs)
  | result.Break n, l, v10, bs => result_view.Vloc l (find_lab n bs)
  | result.Result (Word v32), v12, v13, v14 => result_view.Verr
  | result.Exception (Word v38), v12, v13, v14 => result_view.Verr
  | result.Halt v24, v12, v13, v14 => result_view.Verr
  | result.FinalFFI v25, v12, v13, v14 => result_view.Verr
  | result.Error, v12, v13, v14 => result_view.Verr

/- HOL4: halt_word_view (Word 0w) = Halt Success ∧
  halt_word_view (Word v7) = (if v7 = 0w then Halt Success else Halt Resource_limit_hit) ∧
  halt_word_view (Loc v2 v3) = Error -/
def halt_word_view {α : Type} : word_loc α → machine_result
  | .Word w => if w = n2w 0 then machine_result.Halt Success else machine_result.Halt Resource_limit_hit
  | .Loc _ _ => machine_result.Error


/- HOL4: halt_view (SOME (Halt w)) = SOME (halt_word_view w) ∧
  halt_view (SOME (FinalFFI outcome)) = SOME (Halt (FFI_outcome outcome)) ∧ halt_view NONE = NONE ∧
  halt_view (SOME (Result v2)) = NONE ∧ halt_view (SOME (Exception v3)) = NONE ∧ halt_view (SOME (Break v4)) = NONE ∧
  halt_view (SOME (Continue v5)) = NONE ∧ halt_view (SOME TimeOut) = NONE ∧ halt_view (SOME Error) = NONE -/
def halt_view {α : Type} : Option (result α) → Option machine_result
  | some (result.Halt w) => some (halt_word_view w)
  | some (result.FinalFFI outcome) => some (machine_result.Halt (FFI_outcome outcome))
  | none => none
  | some (result.Result v2) => none
  | some (result.Exception v3) => none
  | some (result.Break v4) => none
  | some (result.Continue v5) => none
  | some result.TimeOut => none
  | some result.Error => none

/- HOL4: ∀code.
    halt_assum (:α # 'ffi # γ) code ⇔
    ∀s. subspt code s.code ∧ s.clock ≠ 0 ⇒
        ∃t. evaluate (Call NONE (INL 1) NONE,s) = (SOME (Halt (Word 0w)),t) ∧ t.ffi = s.ffi ∧ t.clock = s.clock − 1 -/
def halt_assum (α ffi γ : Type) [Nonempty α] [Nonempty γ] [Nonempty ffi] (code : spt (prog × metadata)) : Prop :=
  ∀ s : stackSem.state α γ ffi, subspt code (stackSem.state.code s) ∧ ¬(stackSem.state.clock s = 0) →
    ∃ t : stackSem.state α γ ffi, stackSem.evaluate (stackLang.Call none (.inl 1) none, s) = (some (stackSem.result.Halt (wordSem.Word (n2w 0))), t) ∧
      stackSem.state.ffi t = stackSem.state.ffi s ∧ stackSem.state.clock t = stackSem.state.clock s - 1


/- HOL4: ∀code coracle regs save_regs s.
    make_init code coracle regs save_regs s =
    <|regs := FEMPTY |++ MAP (λr. (r,read_reg r s)) regs; fp_regs := FEMPTY; memory := s.mem; mdomain := s.mem_domain;
      sh_mdomain := s.shared_mem_domain; use_stack := F; use_store := F; use_alloc := F;
      compile := (λc p. s.compile c (MAP prog_to_section p)); compile_oracle := coracle; code_buffer := s.code_buffer;
      clock := s.clock; code := code; ffi := s.ffi; ffi_save_regs := save_regs; be := s.be|> -/
def make_init {α γ ffi : Type} [Nonempty γ] [Nonempty ffi] (code : spt (prog × metadata)) (coracle : Nat → γ × List (Nat × prog × metadata) × List (word α)) (regs : List Nat) (save_regs : Nat → Prop) (s : labSem.state α γ ffi) : stackSem.state α γ ffi :=
  { (ARB : stackSem.state α γ ffi) with
    regs := FUPDATE_LIST FEMPTY (MAP (fun r => (r, labSem.state.regs s r)) regs),
    fp_regs := FEMPTY, memory := labSem.state.mem s, mdomain := labSem.state.mem_domain s,
    sh_mdomain := labSem.state.shared_mem_domain s,
    compile := fun c p => labSem.state.compile s c (MAP prog_to_section p), compile_oracle := coracle,
    code_buffer := labSem.state.code_buffer s,
    use_stack := decide (K False (stackSem.state.use_stack (ARB : stackSem.state α γ ffi) = true)),
    use_store := decide (K False (stackSem.state.use_store (ARB : stackSem.state α γ ffi) = true)),
    use_alloc := decide (K False (stackSem.state.use_alloc (ARB : stackSem.state α γ ffi) = true)),
    clock := labSem.state.clock s, code := code, ffi := labSem.state.ffi s, ffi_save_regs := save_regs,
    be := decide (K (labSem.state.be s) (stackSem.state.be (ARB : stackSem.state α γ ffi) = true)) }

/- HOL4: ∀aw stack_conf data_conf max_heap sp offset bitmaps code s4 save_regs data_sp coracle.
    full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4 save_regs data_sp coracle =
    (let
       ggc = is_gen_gc data_conf.gc_kind;
       jump = stack_conf.jump;
       code1 = compile aw data_conf (compile code);
       code2 = compile aw jump offset ggc max_heap sp InitGlobals_location code1;
       code3 = fromAList (compile stack_conf.reg_names code2);
       coracle1 = (I ## MAP prog_comp ## I) ∘ coracle;
       coracle2 = (I ## MAP (prog_comp aw jump offset sp) ## I) ∘ coracle1;
       coracle3 = (I ## compile stack_conf.reg_names ## I) ∘ coracle2;
       s3 = make_init code3 coracle3 (MAP (find_name stack_conf.reg_names) [2; 3; 4]) save_regs s4;
       s2 = make_init stack_conf.reg_names (fromAList code2) coracle2 s3;
       s1 = make_init_any aw ggc max_heap bitmaps data_sp coracle1 jump offset sp (fromAList code1) s2
     in
       (make_init data_conf (fromAList code) coracle s1,
        make_init_opt aw ggc max_heap bitmaps data_sp coracle1 jump offset sp (fromAList code1) s2)) -/
def full_make_init {α β γ : Type} [Nonempty β] [Nonempty γ] (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (bitmaps : List (word α)) (code : List (Nat × prog × metadata)) (s4 : labSem.state α β γ) (save_regs : Nat → Prop) (data_sp : Nat) (coracle : Nat → β × List (Nat × prog × metadata) × List (word α)) : stackSem.state α β γ × Option (stackSem.state α β γ) :=
  let ggc := is_gen_gc (data_to_word.recordtype.config.seldef.gc_kind data_conf);
  let jump := stack_to_lab.recordtype.config.seldef.jump stack_conf;
  let code1 := stack_alloc.compile aw data_conf (stack_rawcall.compile code);
  let code2 := stack_remove.compile aw jump offset ggc max_heap sp InitGlobals_location code1;
  let code3 := fromAList (stack_names.compile (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) code2);
  let coracle1 := PAIR_MAP I (PAIR_MAP (MAP stack_alloc.prog_comp) I) ∘ coracle;
  let coracle2 := PAIR_MAP I (PAIR_MAP (MAP (stack_remove.prog_comp aw jump offset sp)) I) ∘ coracle1;
  let coracle3 :=
    PAIR_MAP I (PAIR_MAP (stack_names.compile (stack_to_lab.recordtype.config.seldef.reg_names stack_conf)) I) ∘
      coracle2;
  let s3 :=
    make_init code3 coracle3 (MAP (tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf)) [2, 3, 4])
      save_regs s4;
  let s2 :=
    stack_namesProof.make_init (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) (fromAList code2) coracle2
      s3;
  let s1 := make_init_any aw ggc max_heap bitmaps data_sp coracle1 jump offset sp (fromAList code1) s2;
  (stack_allocProof.make_init data_conf (fromAList code) coracle s1,
    make_init_opt aw ggc max_heap bitmaps data_sp coracle1 jump offset sp (fromAList code1) s2)

/- HOL4: ∀rnames bitmaps data_sp t.
    memory_assumption rnames bitmaps data_sp t ⇔
    ∃ptr2 ptr3 ptr4 bitmap_ptr.
      read_reg (find_name rnames 2) t = Word ptr2 ∧ read_reg (find_name rnames 3) t = Word ptr3 ∧
      read_reg (find_name rnames 4) t = Word ptr4 ∧ t.mem ptr2 = Word bitmap_ptr ∧
      t.mem (ptr2 + bytes_in_word) = Word (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) ∧
      t.mem (ptr2 + 2w * bytes_in_word) =
      Word (bitmap_ptr + bytes_in_word * n2w data_sp + bytes_in_word * n2w (LENGTH bitmaps)) ∧
      t.mem (ptr2 + 3w * bytes_in_word) = Word t.code_buffer.position ∧
      t.mem (ptr2 + 4w * bytes_in_word) = Word (t.code_buffer.position + n2w t.code_buffer.space_left) ∧
      t.code_buffer.buffer = [] ∧ ptr2 ≤₊ ptr4 ∧ byte_aligned ptr2 ∧ byte_aligned ptr4 ∧ byte_aligned bitmap_ptr ∧
      1024w * bytes_in_word ≤₊ ptr4 − ptr2 ∧
      (word_list bitmap_ptr (MAP Word bitmaps) *
       word_list_exists (bitmap_ptr + bytes_in_word * n2w (LENGTH bitmaps)) data_sp *
       word_list_exists ptr2 (w2n (-1w * ptr2 + ptr4) DIV w2n bytes_in_word)) (fun2set (t.mem,t.mem_domain)) -/
def memory_assumption {α β γ : Type} (rnames : spt Nat) (bitmaps : List (word α)) (data_sp : Nat) (t : labSem.state α β γ) : Prop :=
  ∃ ptr2 ptr3 ptr4 bitmap_ptr,
    labSem.state.regs t (tlookup rnames 2) = Word ptr2 ∧
      labSem.state.regs t (tlookup rnames 3) = Word ptr3 ∧
        labSem.state.regs t (tlookup rnames 4) = Word ptr4 ∧
          labSem.state.mem t ptr2 = Word bitmap_ptr ∧
            labSem.state.mem t (word_add ptr2 bytes_in_word) =
                Word (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps)))) ∧
              labSem.state.mem t (word_add ptr2 (word_mul (n2w 2) bytes_in_word)) =
                  Word
                    (word_add (word_add bitmap_ptr (word_mul bytes_in_word (n2w data_sp)))
                      (word_mul bytes_in_word (n2w (LENGTH bitmaps)))) ∧
                labSem.state.mem t (word_add ptr2 (word_mul (n2w 3) bytes_in_word)) =
                    Word (buffer.position (labSem.state.code_buffer t)) ∧
                  labSem.state.mem t (word_add ptr2 (word_mul (n2w 4) bytes_in_word)) =
                      Word
                        (word_add (buffer.position (labSem.state.code_buffer t))
                          (n2w (buffer.space_left (labSem.state.code_buffer t)))) ∧
                    buffer.buffer (labSem.state.code_buffer t) = [] ∧
                      word_ls ptr2 ptr4 ∧
                        byte_aligned ptr2 ∧
                          byte_aligned ptr4 ∧
                            byte_aligned bitmap_ptr ∧
                              word_ls (word_mul (n2w 1024) bytes_in_word) (word_sub ptr4 ptr2) ∧
                                (STAR
                                      (STAR (word_list bitmap_ptr (MAP Word bitmaps))
                                        (word_list_exists
                                          (word_add bitmap_ptr (word_mul bytes_in_word (n2w (LENGTH bitmaps))))
                                          data_sp))
                                      (word_list_exists ptr2
                                        (w2n (word_add (word_mul (word_2comp (n2w 1)) ptr2) ptr4) /
                                          w2n (bytes_in_word : word α))) :
                                    HOL.set (HOL.set (word α × word_loc α)))
                                  (fun2set (labSem.state.mem t, labSem.state.mem_domain t))

/- HOL4: ∀sp code.
    good_code sp code ⇔
    ALL_DISTINCT (MAP FST code) ∧ EVERY (λ(k,prog,md). stack_num_stubs ≤ k ∧ alloc_arg prog) code ∧
    EVERY (λp. call_args p 1 2 3 4 0) (MAP (FST ∘ SND) code) ∧ EVERY (λp. reg_bound p sp) (MAP (FST ∘ SND) code) ∧
    EVERY (λ(n,p,md). EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p))
      code -/
def good_code {α : Type} (sp : Nat) (code : List (Nat × prog × α)) : Prop :=
  ALL_DISTINCT (MAP Prod.fst code) ∧
    EVERY (fun (k, (prog, _)) => stack_num_stubs ≤ k ∧ alloc_arg prog) code ∧
      EVERY (fun p => call_args p 1 2 3 4 0) (MAP (Prod.fst ∘ Prod.snd) code) ∧
        EVERY (fun p => reg_bound p sp) (MAP (Prod.fst ∘ Prod.snd) code) ∧
          EVERY
            (fun (n, (p, _)) =>
              EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) (stackProps.extract_labels p) ∧
                ALL_DISTINCT (stackProps.extract_labels p))
            code

/- HOL4: ∀b. contain b ⇔ Abbrev b -/
def contain (b : Prop) : Prop := Abbrev b

/- HOL4: (∀p2 p1. complex_get_code_labels (Seq p1 p2) = complex_get_code_labels p1 ∪ complex_get_code_labels p2) ∧
  (∀v2 v1 v0 p2 p1.
     complex_get_code_labels (If v0 v1 v2 p1 p2) = complex_get_code_labels p1 ∪ complex_get_code_labels p2) ∧
  (∀ret handler dest.
     complex_get_code_labels (Call ret dest handler) =
     (case dest of INL x => {(x,0)} | INR v3 => ∅) ∪
     case ret of
       NONE => ∅
     | SOME (r,v5,l1,l2) =>
       (l1,l2) INSERT
       complex_get_code_labels r ∪
       case handler of NONE => ∅ | SOME (r',l1',l2') => (l1',l2') INSERT complex_get_code_labels r') ∧
  (∀p. complex_get_code_labels (Loop p) = complex_get_code_labels p) ∧
  (∀l2 l1 i. complex_get_code_labels (LocValue i l1 l2) = {(l1,l2)}) ∧
  (∀l. complex_get_code_labels (RawCall l) = {(l,1)}) ∧ (∀n m l. complex_get_code_labels (JumpLower n m l) = {(l,0)}) ∧
  complex_get_code_labels Skip = ∅ ∧ (∀v7. complex_get_code_labels (Inst v7) = ∅) ∧
  (∀v9 v8. complex_get_code_labels (Get v8 v9) = ∅) ∧ (∀v11 v10. complex_get_code_labels (Set v10 v11) = ∅) ∧
  (∀v14 v13 v12. complex_get_code_labels (OpCurrHeap v12 v13 v14) = ∅) ∧
  (∀v29. complex_get_code_labels (Alloc v29) = ∅) ∧
  (∀v32 v31 v30. complex_get_code_labels (StoreConsts v30 v31 v32) = ∅) ∧
  (∀v33. complex_get_code_labels (Raise v33) = ∅) ∧ (∀v34. complex_get_code_labels (Return v34) = ∅) ∧
  (∀v35. complex_get_code_labels (Break v35) = ∅) ∧ (∀v36. complex_get_code_labels (Continue v36) = ∅) ∧
  (∀v42 v41 v40 v39 v38 v37. complex_get_code_labels (FFI v37 v38 v39 v40 v41 v42) = ∅) ∧
  complex_get_code_labels Tick = ∅ ∧
  (∀v51 v50 v49 v48 v47 v46. complex_get_code_labels (Install v46 v47 v48 v49 v50 v51) = ∅) ∧
  (∀v54 v53 v52. complex_get_code_labels (ShMemOp v52 v53 v54) = ∅) ∧
  (∀v56 v55. complex_get_code_labels (DataBufferWrite v55 v56) = ∅) ∧
  (∀v58. complex_get_code_labels (StackAlloc v58) = ∅) ∧ (∀v59. complex_get_code_labels (StackFree v59) = ∅) ∧
  (∀v61 v60. complex_get_code_labels (StackStore v60 v61) = ∅) ∧
  (∀v63 v62. complex_get_code_labels (StackStoreAny v62 v63) = ∅) ∧
  (∀v65 v64. complex_get_code_labels (StackLoad v64 v65) = ∅) ∧
  (∀v67 v66. complex_get_code_labels (StackLoadAny v66 v67) = ∅) ∧
  (∀v68. complex_get_code_labels (StackGetSize v68) = ∅) ∧ (∀v69. complex_get_code_labels (StackSetSize v69) = ∅) ∧
  (∀v71 v70. complex_get_code_labels (BitmapLoad v70 v71) = ∅) ∧ ∀v72. complex_get_code_labels (Halt v72) = ∅ -/
def complex_get_code_labels : prog → Nat × Nat → Prop
  | .Seq p1 p2 => UNION (complex_get_code_labels p1) (complex_get_code_labels p2)
  | .If _ _ _ p1 p2 => UNION (complex_get_code_labels p1) (complex_get_code_labels p2)
  | .Call ret dest handler =>
    UNION (match dest with | .inl x => INSERT (x, 0) EMPTY | .inr _ => EMPTY)
      (match ret with
      | none => EMPTY
      | some (r, _, l1, l2) =>
        INSERT (l1, l2)
          (UNION (complex_get_code_labels r)
            (match handler with
            | none => EMPTY
            | some (r', l1', l2') => INSERT (l1', l2') (complex_get_code_labels r'))))
  | .Loop p => complex_get_code_labels p
  | .LocValue _ l1 l2 => INSERT (l1, l2) EMPTY
  | .RawCall l => INSERT (l, 1) EMPTY
  | .JumpLower _ _ l => INSERT (l, 0) EMPTY
  | .Skip => EMPTY
  | .Inst _ => EMPTY
  | .Get _ _ => EMPTY
  | .Set _ _ => EMPTY
  | .OpCurrHeap _ _ _ => EMPTY
  | .Alloc _ => EMPTY
  | .StoreConsts _ _ _ => EMPTY
  | .Raise _ => EMPTY
  | .Return _ => EMPTY
  | .Break _ => EMPTY
  | .Continue _ => EMPTY
  | .FFI _ _ _ _ _ _ => EMPTY
  | .Tick => EMPTY
  | .Install _ _ _ _ _ _ => EMPTY
  | .ShMemOp _ _ _ => EMPTY
  | .DataBufferWrite _ _ => EMPTY
  | .StackAlloc _ => EMPTY
  | .StackFree _ => EMPTY
  | .StackStore _ _ => EMPTY
  | .StackStoreAny _ _ => EMPTY
  | .StackLoad _ _ => EMPTY
  | .StackLoadAny _ _ => EMPTY
  | .StackGetSize _ => EMPTY
  | .StackSetSize _ => EMPTY
  | .BitmapLoad _ _ => EMPTY
  | .Halt _ => EMPTY


end stack_to_labProof

namespace stack_to_labProof
open HOL
open asm (addr arch_bytes arch_width arch_width_bits arch_wordsize architecture asm_config binop cmp int_offset_ok memop)
open asmSem (word_shift)
open ast (shift)
open backendProps (restrict_nonzero)
open backend_common (metadata)
open bvl_to_bvi (InitGlobals_location)
open data_to_word (conf_ok max_heap_limit)
open data_to_word_gcProof (init_store_ok)
open ffi (FFI_outcome Fail Resource_limit_hit Success behaviour ffi_state ffiname final_event outcome)
open labLang (Asm Install Jump Lab LabAsm Label Section Section_lines Section_num ShareMem asm_or_shmem asm_with_lab lab line sec)
open labProps (line_get_code_labels line_get_labels line_ok_pre no_share_mem_inst sec_ends_with_label sec_get_code_labels sec_get_labels sec_label_ok sec_labels_ok sec_ok_pre)
open labSem (asm_fetch_aux asm_inst assert is_Label loc_to_pc read_fp_reg upd_fp_reg upd_mem upd_pc upd_reg)
open misc (app_list append good_dimindex tlookup)
open sptree (domain fromAList lookup subspt)
open stackLang (Call Handler gc_stub_location store_name)
open stackProps (call_args fixed_names no_shmemop reg_name stack_asm_name stack_asm_ok stack_asm_remove stack_get_handler_labels stack_good_code_labels stack_good_handler_labels)
open stackSem (bad_fun_return find_code get_fp_var get_var_imm loc_check mem_store result set_fp_var set_var)
open stack_alloc (next_lab word_gc_code)
open stack_names (names_ok)
open stack_rawcall (collect_info comp_top)
open stack_remove (downshift init_code init_stubs max_stack_alloc stack_alloc stack_err_lab stack_free store_list_code store_offset upshift)
open stack_to_lab (compile_jump compile_no_stubs find_lab flatten is_Seq negate prog_to_section)
open targetSem (machine_result)
open wordConvs (flat_exp_conventions post_alloc_conventions)
open wordLang (raise_stub_location store_consts_stub_location)
open wordSem (Loc Word buffer word_loc word_sh)
open word_to_stack (compile_word_to_stack)
open word_to_stackProof (init_state_ok)

/- HOL4: word_sh a b c = SOME z ⇒ c < dimindex (:α) ∧ z = word_shift a b c -/
theorem word_sh_word_shift {α : Type} (a : shift) (b : word α) (c : Nat) (z : word α) :
    word_sh a b c = some z → c < dimindex α ∧ z = word_shift a b c := by
  intro h
  unfold word_sh at h
  split at h
  · contradiction
  · have hdim : 0 < dimindex α := by unfold dimindex; split <;> omega
    refine ⟨by omega, ?_⟩
    cases a <;> exact (Option.some.inj h).symm

/- HOL4: assert T s = s -/
theorem assert_T {α β γ : Type} (s : labSem.state α β γ) : assert True s = s := by
  simp [labSem.assert]

/- HOL4: ∀pc code. asm_fetch_aux pc code = SOME (Label l1 l2 x) ⇒ F -/
theorem asm_fetch_aux_no_label (l1 : Nat) (l2 : Nat) (x : Nat) (pc : Nat) (code : List sec) :
    asm_fetch_aux pc code = some (Label l1 l2 x) → False := by
  induction code generalizing pc with
  | nil => simp [asm_fetch_aux]
  | cons s code ih =>
    obtain ⟨n, ls, md⟩ := s
    induction ls generalizing pc with
    | nil => rw [asm_fetch_aux]; exact ih pc
    | cons y ys hy =>
      rw [asm_fetch_aux]
      split
      · exact hy pc
      · split
        · intro he
          cases Option.some.inj he
          simp [is_Label] at *
        · exact hy _

/- HOL4: find_code dest regs code = SOME p ⇒
  (∃md. lookup (dest_to_loc regs dest) code = SOME (p,md)) ∧ ∀r. dest = INR r ⇒ r ∈ FDOM regs -/
theorem find_code_lookup {α β γ δ : Type} (dest : Nat ⊕ β) (regs : fmap β (word_loc γ)) (code : spt (α × δ)) (p : α) :
    find_code dest regs code = some p →
      (∃ md, lookup (dest_to_loc regs dest) code = some (p, md)) ∧ ∀ (r : β), dest = Sum.inr r → IN r (FDOM regs) := by
  have aux (i : Nat) (h : (lookup i code).map Prod.fst = some p) :
      ∃ md, lookup i code = some (p, md) := by
    obtain ⟨⟨a, b⟩, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨b, he⟩
  cases dest with
  | inl i => exact fun h => ⟨aux i h, by simp⟩
  | inr r =>
    intro h
    simp only [find_code, FLOOKUP] at h
    split at h
    · rename_i i he
      simp [dest_to_loc, FAPPLY, he, IN, FDOM, aux i h]
    · contradiction

/- HOL4: is_Label (compile_jump dest) ⇔ F -/
theorem not_is_Label_compile_jump (dest : Nat ⊕ Nat) : is_Label (compile_jump dest) = False := by
  cases dest <;> rfl

/- HOL4: word_cmp cmp (Word w1) (Word w2) ≠ NONE -/
theorem word_cmp_not_NONE {α : Type} (cmp : asm.cmp) (w1 : word α) (w2 : word α) :
    ¬wordSem.word_cmp cmp (Word w1) (Word w2) = none := by
  cases cmp <;> simp [wordSem.word_cmp]

/- HOL4: word_cmp (negate cmp) w1 w2 ⇔ ¬word_cmp cmp w1 w2 -/
theorem word_cmp_negate_alt {α : Type} (cmp : asm.cmp) (w1 : word α) (w2 : word α) :
    asm.word_cmp (negate cmp) w1 w2 = ¬asm.word_cmp cmp w1 w2 := by
  cases cmp <;> simp [asm.word_cmp, negate]

/- HOL4: word_cmp (negate cmp) w1 w2 = OPTION_MAP $¬ (word_cmp cmp w1 w2) -/
theorem word_cmp_negate {α : Type} (cmp : asm.cmp) (w1 : word_loc α) (w2 : word_loc α) :
    wordSem.word_cmp (negate cmp) w1 w2 = OPTION_MAP (fun x => ¬x) (wordSem.word_cmp cmp w1 w2) := by
  cases cmp <;> cases w1 <;> cases w2 <;>
    simp [negate, wordSem.word_cmp, OPTION_MAP]
  all_goals
    rename_i i n y
    by_cases hn : n = 0 <;> by_cases hy : y = n2w 1 <;> simp [hn, hy]

/- HOL4: ∀l1 pc l2 code.
    code_installed pc (l1 ++ l2) code ⇒
    code_installed pc l1 code ∧ code_installed (pc + LENGTH (FILTER ($¬ ∘ is_Label) l1)) l2 code -/
theorem code_installed_append_imp (l1 : List line) (pc : Nat) (l2 : List line) (code : List sec) :
    code_installed pc (APPEND l1 l2) code →
      code_installed pc l1 code ∧ code_installed (pc + LENGTH (FILTER ((fun x => ¬x) ∘ is_Label) l1)) l2 code := by
  induction l1 generalizing pc with
  | nil => simp [APPEND, code_installed, LENGTH, FILTER]
  | cons x xs ih =>
    by_cases h : is_Label x
    · simp only [APPEND, List.cons_append, code_installed, if_true, FILTER,
        Function.comp_apply, not_true_eq_false, h, if_false] at *
      exact fun ⟨a, b⟩ => ⟨⟨a, (ih pc b).1⟩, (ih pc b).2⟩
    · simp [APPEND, code_installed, FILTER, h, LENGTH]
      intro a b
      obtain ⟨u, v⟩ := ih (pc + 1) b
      exact ⟨⟨a, u⟩, by simpa [LENGTH, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using v⟩

/- HOL4: ∀top e n q cs bs pc. code_installed pc (append (FST (flatten top e n q cs bs))) c ∧ (l1,l2) ∈ get_labels e ⇒ ∃v. loc_to_pc l1 l2 c = SOME v -/
theorem code_installed_get_labels_IMP (c : List sec) (l1 : Nat) (l2 : Nat) (top : Prop) (e : stackLang.prog) (n : Nat) (q : Nat) (cs : List Nat) (bs : List Nat) (pc : Nat) :
    code_installed pc (append (Prod.fst (flatten top e n q cs bs))) c ∧ IN (l1, l2) (stackSem.get_labels e) →
      ∃ v, loc_to_pc l1 l2 c = some v := by
  rintro ⟨hc, hm⟩
  have hl := Aux.M20PartK.emitted l1 l2 top e n q cs bs hm
  obtain ⟨pre, post, he⟩ := List.append_of_mem hl
  rw [he] at hc
  have ht := (code_installed_append_imp pre pc _ c hc).2
  simp only [code_installed, is_Label, if_true] at ht
  exact ⟨_, ht.1⟩

/- HOL4: ∀pc code l code2. asm_fetch_aux pc code = SOME l ⇒ asm_fetch_aux pc (code ++ code2) = SOME l -/
theorem asm_fetch_aux_SOME_append (pc : Nat) (code : List sec) (l : line) (code2 : List sec) :
    asm_fetch_aux pc code = some l → asm_fetch_aux pc (APPEND code code2) = some l := by
  induction code generalizing pc with
  | nil => simp [asm_fetch_aux]
  | cons s code ih =>
    obtain ⟨n, ls, md⟩ := s
    induction ls generalizing pc with
    | nil => simpa only [APPEND, List.cons_append, asm_fetch_aux] using ih pc
    | cons x xs hx =>
      simp only [APPEND, List.cons_append, asm_fetch_aux]
      split
      · exact hx _
      · split
        · exact id
        · exact hx _

/- HOL4: ∀pc code l code2. asm_fetch_aux pc code = SOME l ∧ code ≼ code2 ⇒ asm_fetch_aux pc code2 = SOME l -/
theorem asm_fetch_aux_SOME_isPREFIX (pc : Nat) (code : List sec) (l : line) (code2 : List sec) :
    asm_fetch_aux pc code = some l ∧ isPREFIX code code2 → asm_fetch_aux pc code2 = some l := by
  rintro ⟨h, hp⟩
  obtain ⟨t, rfl⟩ := Aux.M20PartK.prefix_suffix hp
  exact asm_fetch_aux_SOME_append pc code l t h

/- HOL4: ∀n m code pc code2. loc_to_pc n m code = SOME pc ⇒ loc_to_pc n m (code ++ code2) = SOME pc -/
theorem loc_to_pc_APPEND (n : Nat) (m : Nat) (code : List sec) (pc : Nat) (code2 : List sec) :
    loc_to_pc n m code = some pc → loc_to_pc n m (APPEND code code2) = some pc := by
  induction code generalizing pc with
  | nil => simp [loc_to_pc]
  | cons s code ih =>
    obtain ⟨k, ls, md⟩ := s
    induction ls generalizing pc with
    | nil =>
      simp only [APPEND, List.cons_append, loc_to_pc]
      split
      · exact id
      · exact ih _
    | cons x xs hx =>
      simp only [APPEND, List.cons_append, loc_to_pc]
      split
      · exact id
      · split
        · exact id
        · split
          · exact hx _
          · cases h : loc_to_pc n m (Section k xs md :: code) with
            | none => simp
            | some v =>
              have he := hx v h
              simp only [APPEND, List.cons_append] at he
              rw [he]; exact id

/- HOL4: ∀ls pc code code2. code_installed pc ls code ⇒ code_installed pc ls (code ++ code2) -/
theorem code_installed_APPEND (ls : List line) (pc : Nat) (code : List sec) (code2 : List sec) :
    code_installed pc ls code → code_installed pc ls (APPEND code code2) := by
  induction ls generalizing pc with
  | nil => exact id
  | cons x xs ih =>
    cases x <;> simp only [code_installed, is_Label, if_true, if_false]
    · exact fun h => ⟨loc_to_pc_APPEND _ _ _ _ _ h.1, ih _ h.2⟩
    all_goals exact fun h => ⟨asm_fetch_aux_SOME_append _ _ _ _ h.1, ih _ h.2⟩

/- HOL4: ∀ls pc code code2. code_installed pc ls code ∧ code ≼ code2 ⇒ code_installed pc ls code2 -/
theorem code_installed_isPREFIX (ls : List line) (pc : Nat) (code : List sec) (code2 : List sec) :
    code_installed pc ls code ∧ isPREFIX code code2 → code_installed pc ls code2 := by
  rintro ⟨h, hp⟩
  obtain ⟨t, rfl⟩ := Aux.M20PartK.prefix_suffix hp
  exact code_installed_APPEND ls pc code t h

/- HOL4: ∀n m code pc code2. loc_to_pc n m code = SOME pc ∧ code ≼ code2 ⇒ loc_to_pc n m code2 = SOME pc -/
theorem loc_to_pc_isPREFIX (n : Nat) (m : Nat) (code : List sec) (pc : Nat) (code2 : List sec) :
    loc_to_pc n m code = some pc ∧ isPREFIX code code2 → loc_to_pc n m code2 = some pc := by
  rintro ⟨h, hp⟩
  obtain ⟨t, rfl⟩ := Aux.M20PartK.prefix_suffix hp
  exact loc_to_pc_APPEND n m code pc t h

/- HOL4: MAP (λs. case s of Section n v v3 => n) (MAP prog_to_section prog) = MAP FST prog -/
theorem MAP_prog_to_section_FST (prog : List (Nat × stackLang.prog × metadata)) :
    MAP
        (fun s =>
          match s with
          | .Section n _ _ => n)
        (MAP prog_to_section prog) =
      MAP Prod.fst prog := by
  simp [MAP, List.map_map, Function.comp_def, prog_to_section]

/- HOL4: MAP Section_num (MAP prog_to_section prog) = MAP FST prog -/
theorem MAP_prog_to_section_Section_num (prog : List (Nat × stackLang.prog × metadata)) :
    MAP Section_num (MAP prog_to_section prog) = MAP Prod.fst prog := by
  simp [MAP, List.map_map, Function.comp_def, prog_to_section, Section_num]

/- HOL4: ∀pc code l code2.
    asm_fetch_aux pc code2 = SOME l ⇒
    asm_fetch_aux (LENGTH (FLAT (MAP (FILTER ($¬ ∘ is_Label) ∘ Section_lines) code)) + pc) (code ++ code2) = SOME l -/
theorem asm_fetch_aux_SOME_append2 (pc : Nat) (code : List sec) (l : line) (code2 : List sec) :
    asm_fetch_aux pc code2 = some l →
      asm_fetch_aux (LENGTH (FLAT (MAP (FILTER ((fun x => ¬x) ∘ is_Label) ∘ Section_lines) code)) + pc)
          (APPEND code code2) =
        some l := by
  intro h
  induction code with
  | nil => simpa [MAP, FLAT, LENGTH, APPEND]
  | cons s code ih =>
    obtain ⟨n, ls, md⟩ := s
    simp only [MAP, List.map_cons, Function.comp_apply, Section_lines, FLAT, LENGTH,
      List.length_append, APPEND, List.cons_append]
    rw [Nat.add_assoc, Nat.add_comm (List.length (FILTER _ ls))]
    exact (Aux.M20PartK.fetch_skip n md ls _ _).trans ih

/- HOL4: ∀k ll code code2 pc.
    ¬MEM k (MAP Section_num code) ∧ EVERY sec_labels_ok code ∧ loc_to_pc k ll code2 = SOME pc ⇒
    loc_to_pc k ll (code ++ code2) = SOME (pc + LENGTH (FLAT (MAP (FILTER ($¬ ∘ is_Label) ∘ Section_lines) code))) -/
theorem loc_to_pc_append2 (k : Nat) (ll : Nat) (code : List sec) (code2 : List sec) (pc : Nat) :
    ¬MEM k (MAP Section_num code) ∧ EVERY sec_labels_ok code ∧ loc_to_pc k ll code2 = some pc →
      loc_to_pc k ll (APPEND code code2) =
        some (pc + LENGTH (FLAT (MAP (FILTER ((fun x => ¬x) ∘ is_Label) ∘ Section_lines) code))) := by
  rintro ⟨hn, hok, h⟩
  induction code with
  | nil => simpa [APPEND, LENGTH, MAP, FLAT]
  | cons s code ih =>
    obtain ⟨n, ls, md⟩ := s
    simp only [MEM, MAP, List.map_cons, Section_num, List.mem_cons, not_or] at hn
    rw [EVERY, sec_labels_ok] at hok
    have hmiss : (k,ll) ∉ labProps.extract_labels ls := by
      intro hm
      have he := Aux.M20PartK.every_mem.mp ((Aux.M20PartK.labels_every n ls).mp hok.1) _ hm
      exact hn.1 he.1
    have he := ih hn.2 hok.2
    simp only [APPEND, LENGTH, MAP] at he
    simp only [APPEND, List.cons_append, Aux.M20PartK.skip_section k ll n md ls _
      (Ne.symm hn.1) (.inr hmiss), he, Option.map_some, LENGTH,
      FLAT, MAP, List.map_cons, Function.comp_apply, Section_lines, List.length_append]
    rw [Nat.add_assoc, Nat.add_comm (List.length (FLAT _))]; rfl

/- HOL4: ∀lines pc c1 c2 k.
    ¬MEM k (MAP Section_num c1) ∧ EVERY sec_labels_ok c1 ∧ EVERY (sec_label_ok k) lines ∧ code_installed pc lines c2 ⇒
    code_installed (LENGTH (FLAT (MAP (FILTER ($¬ ∘ is_Label) ∘ Section_lines) c1)) + pc) lines (c1 ++ c2) -/
theorem code_installed_append2 (lines : List line) (pc : Nat) (c1 : List sec) (c2 : List sec) (k : Nat) :
    ¬MEM k (MAP Section_num c1) ∧
        EVERY sec_labels_ok c1 ∧ EVERY (sec_label_ok k) lines ∧ code_installed pc lines c2 →
      code_installed (LENGTH (FLAT (MAP (FILTER ((fun x => ¬x) ∘ is_Label) ∘ Section_lines) c1)) + pc) lines
        (APPEND c1 c2) := by
  rintro ⟨hn, hok, hl, hc⟩
  induction lines generalizing pc with
  | nil => trivial
  | cons x xs ih =>
    cases x <;> simp only [EVERY, sec_label_ok, code_installed, is_Label, if_true, if_false] at hl hc ⊢
    · obtain ⟨⟨rfl, _⟩, ht⟩ := hl
      refine ⟨?_, ih pc ht hc.2⟩
      rw [Nat.add_comm]
      exact loc_to_pc_append2 _ _ _ _ pc ⟨hn, hok, hc.1⟩
    all_goals
      rw [Nat.add_assoc]
      exact ⟨asm_fetch_aux_SOME_append2 pc c1 _ c2 hc.1, ih _ hl.2 hc.2⟩

/- HOL4: ∀ls n v. ALOOKUP ls n = SOME v ⇒ ∃ls1 ls2. ls = ls1 ++ [(n,v)] ++ ls2 ∧ ¬MEM n (MAP FST ls1) -/
theorem ALOOKUP_PARTITION {α β : Type} (ls : List (α × β)) (n : α) (v : β) :
    ALOOKUP ls n = some v → ∃ ls1 ls2, ls = APPEND (APPEND ls1 [(n, v)]) ls2 ∧ ¬MEM n (MAP Prod.fst ls1) := by
  induction ls with
  | nil => simp [ALOOKUP]
  | cons a ls ih =>
    obtain ⟨k, w⟩ := a
    rw [ALOOKUP]
    split
    · rintro he
      subst k
      cases Option.some.inj he
      exact ⟨[], ls, rfl, by simp [MEM, MAP]⟩
    · rename_i hk
      intro h
      obtain ⟨l, r, rfl, hn⟩ := ih h
      exact ⟨(k, w) :: l, r, rfl, by simp [MEM, MAP, Ne.symm hk, show n ∉ l.map Prod.fst from hn]⟩

/- HOL4: ∀lines pos.
    is_Label h ⇒
    (code_installed' pos lines (Section n (h::xs) md::other) ⇔ code_installed' pos lines (Section n xs md::other)) -/
theorem code_installed'_cons_label (h : line) (n : Nat) (xs : List line) (md : metadata) (other : List sec) (lines : List line) (pos : Nat) :
    is_Label h →
      code_installed' pos lines (Section n (h :: xs) md :: other) = code_installed' pos lines (Section n xs md :: other) := by
  intro hlabel
  induction lines generalizing pos with
  | nil => rfl
  | cons x xs ih =>
    rw [code_installed', code_installed', asm_fetch_aux, if_pos hlabel, ih, ih]

/- HOL4: ¬is_Label h ⇒
  (code_installed' 1 lines (Section n (h::xs) md::other) ⇔ code_installed' 0 lines (Section n xs md::other)) -/
theorem code_installed'_cons_non_label (h : line) (lines : List line) (n : Nat) (xs : List line) (md : metadata) (other : List sec) :
    ¬is_Label h →
      code_installed' 1 lines (Section n (h :: xs) md :: other) = code_installed' 0 lines (Section n xs md :: other) := by
  intro hlabel
  suffices ∀ p, code_installed' (p + 1) lines (Section n (h :: xs) md :: other) =
      code_installed' p lines (Section n xs md :: other) from this 0
  intro p
  induction lines generalizing p with
  | nil => rfl
  | cons x ys ih =>
    rw [code_installed', code_installed', asm_fetch_aux, if_neg hlabel,
      if_neg (Nat.succ_ne_zero p), Nat.add_sub_cancel, ih p, ih (p + 1)]

/- HOL4: ∀lines. code_installed' 0 lines (Section n (lines ++ rest) md::other) -/
theorem code_installed'_simp (n : Nat) (rest : List line) (md : metadata) (other : List sec) (lines : List line) :
    code_installed' 0 lines (Section n (APPEND lines rest) md :: other) := by
  induction lines with
  | nil => trivial
  | cons x xs ih =>
    rw [code_installed']
    change (if is_Label x then code_installed' 0 xs (Section n (x :: APPEND xs rest) md :: other)
      else asm_fetch_aux 0 (Section n (x :: APPEND xs rest) md :: other) = some x ∧
        code_installed' 1 xs (Section n (x :: APPEND xs rest) md :: other))
    split
    · rename_i h
      rw [code_installed'_cons_label _ _ _ _ _ _ _ h]
      exact ih
    · rename_i h
      rw [code_installed'_cons_non_label _ _ _ _ _ _ h, asm_fetch_aux, if_neg h, if_pos rfl]
      exact ⟨rfl, ih⟩

/- HOL4: ∀lines.
    n ≠ p ⇒
    loc_to_pc n 0 (Section p lines md::xs) =
    case loc_to_pc n 0 xs of NONE => NONE | SOME k => SOME (k + LENGTH (FILTER (λx. ¬is_Label x) lines)) -/
theorem loc_to_pc_skip_section (n : Nat) (p : Nat) (md : metadata) (xs : List sec) (lines : List line) :
    ¬n = p →
      loc_to_pc n 0 (Section p lines md :: xs) =
        match loc_to_pc n 0 xs with
        | none => none
        | some k => some (k + LENGTH (FILTER (fun x => ¬is_Label x) lines)) := by
  intro hn
  rw [Aux.M20PartK.skip_section n 0 p md lines xs (Ne.symm hn) (.inl rfl)]
  cases loc_to_pc n 0 xs <;> rfl

/- HOL4: ∀ys pc rest.
    asm_fetch_aux (pc + LENGTH (FILTER (λx. ¬is_Label x) ys)) (Section pos ys md::rest) = asm_fetch_aux pc rest -/
theorem asm_fetch_aux_add (pos : Nat) (md : metadata) (ys : List line) (pc : Nat) (rest : List sec) :
    asm_fetch_aux (pc + LENGTH (FILTER (fun x => ¬is_Label x) ys)) (Section pos ys md :: rest) = asm_fetch_aux pc rest := by
  exact Aux.M20PartK.fetch_skip pos md ys pc rest

/- HOL4: ∀pc xs code. code_installed pc xs code ⇔ code_installed' pc xs code ∧ labs_correct pc xs code -/
theorem code_installed_eq (pc : Nat) (xs : List line) (code : List sec) :
    code_installed pc xs code = (code_installed' pc xs code ∧ labs_correct pc xs code) := by
  induction xs generalizing pc with
  | nil => simp [code_installed, code_installed', labs_correct]
  | cons x xs ih =>
    cases x <;> simp [code_installed, code_installed', labs_correct, is_Label, ih,
      and_assoc, and_left_comm, and_comm]

/- HOL4: ∀xs ys pos pc.
    code_installed' pc xs rest ⇒
    code_installed' (pc + LENGTH (FILTER (λx. ¬is_Label x) ys)) xs (Section pos ys md::rest) -/
theorem code_installed_cons (rest : List sec) (md : metadata) (xs : List line) (ys : List line) (pos : Nat) (pc : Nat) :
    code_installed' pc xs rest →
      code_installed' (pc + LENGTH (FILTER (fun x => ¬is_Label x) ys)) xs (Section pos ys md :: rest) := by
  induction xs generalizing pc with
  | nil => exact id
  | cons x xs ih =>
    rw [code_installed', code_installed', asm_fetch_aux_add]
    split
    · exact ih _
    · rw [Nat.add_right_comm]
      exact fun h => ⟨h.1, ih _ h.2⟩

/- HOL4: ∀prog4 n prog3 md.
    ALOOKUP prog4 n = SOME (prog3,md) ⇒
    ∃pc.
      code_installed' pc (append (FST (flatten T prog3 n (next_lab prog3 2) [] []))) (MAP prog_to_section prog4) ∧
      loc_to_pc n 0 (MAP prog_to_section prog4) = SOME pc -/
theorem code_installed_prog_to_section_lemma (prog4 : List (Nat × stackLang.prog × metadata)) (n : Nat) (prog3 : stackLang.prog) (md : metadata) :
    ALOOKUP prog4 n = some (prog3, md) →
      ∃ pc,
        code_installed' pc (append (Prod.fst (flatten True prog3 n (next_lab prog3 2) [] [])))
            (MAP prog_to_section prog4) ∧
          loc_to_pc n 0 (MAP prog_to_section prog4) = some pc := by
  induction prog4 with
  | nil => simp [ALOOKUP]
  | cons x xs ih =>
    obtain ⟨k, p, m⟩ := x
    rw [ALOOKUP]
    split
    · intro he
      subst k
      cases Option.some.inj he
      refine ⟨0, ?_, ?_⟩
      · simp only [MAP, List.map_cons, prog_to_section, Aux.M20PartK.append_pair,
          Aux.M20PartK.append_list]
        exact code_installed'_simp _ _ _ _ _
      · exact Aux.M20PartK.entry _ _ _ _
    · rename_i hk
      intro h
      obtain ⟨pc, hc, he⟩ := ih h
      change ∃ pc', code_installed' pc' _ (prog_to_section (k,p,m) :: MAP prog_to_section xs) ∧
        loc_to_pc n 0 (prog_to_section (k,p,m) :: MAP prog_to_section xs) = some pc'
      simp only [prog_to_section, loc_to_pc_skip_section _ _ _ _ _ (Ne.symm hk), he]
      exact ⟨_, code_installed_cons _ _ _ _ _ _ hc, rfl⟩

/- HOL4: ∀extra l.
    ALL_DISTINCT (extract_labels (extra ++ l)) ∧ EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0) (extract_labels (extra ++ l)) ⇒
    labs_correct (LENGTH (FILTER (λx. ¬is_Label x) extra)) l (Section n (extra ++ l) m::code) -/
theorem labs_correct_hd (n : Nat) (m : metadata) (code : List sec) (extra : List line) (l : List line) :
    ALL_DISTINCT (labProps.extract_labels (APPEND extra l)) ∧
        EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0) (labProps.extract_labels (APPEND extra l)) →
      labs_correct (LENGTH (FILTER (fun x => ¬is_Label x) extra)) l (Section n (APPEND extra l) m :: code) := by
  induction l generalizing extra with
  | nil => intro; trivial
  | cons x xs ih =>
    intro h
    have ht := ih (extra ++ [x]) (by simpa [APPEND] using h)
    simp only [APPEND, List.append_assoc, List.singleton_append, Aux.M20PartK.filter_append,
      LENGTH, List.length_append, FILTER] at ht
    cases x with
    | Label a b z =>
      simp only [APPEND, Aux.M20PartK.extract_append, labProps.extract_labels] at h
      have hab := Aux.M20PartK.every_mem.mp h.2 (a,b) (List.mem_append_right _ (by simp))
      have hb : b ≠ 0 := hab.2
      simp only [labs_correct, is_Label, if_true]
      refine ⟨by simpa [is_Label, LENGTH] using ht, ?_⟩
      rw [APPEND, Aux.M20PartK.skip_lines _ _ _ _ _ _ _ (by simp [hb])
        (.inr (Aux.M20PartK.distinct_before h.1))]
      simp [loc_to_pc, hb, LENGTH, is_Label]
    | _ => simpa [labs_correct, is_Label, LENGTH, APPEND] using ht

/- HOL4: ∀code.
    labels_ok code ⇒
    EVERY sec_labels_ok code ∧ ALL_DISTINCT (MAP Section_num code) ∧
    EVERY (ALL_DISTINCT ∘ extract_labels ∘ Section_lines) code -/
theorem labels_ok_imp (code : List sec) :
    labels_ok code →
      EVERY sec_labels_ok code ∧
        ALL_DISTINCT (MAP Section_num code) ∧ EVERY (ALL_DISTINCT ∘ labProps.extract_labels ∘ Section_lines) code := by
  rintro ⟨hn, hl⟩
  rw [Aux.M20PartK.every_mem] at hl
  refine ⟨Aux.M20PartK.every_mem.mpr ?_, ?_, Aux.M20PartK.every_mem.mpr ?_⟩
  · rintro ⟨k, ls, md⟩ hm
    exact (Aux.M20PartK.labels_every _ _).mpr (hl _ hm).1
  · exact hn
  · rintro ⟨k, ls, md⟩ hm
    exact (hl _ hm).2

/- HOL4: ∀code.
    labels_ok code ⇒
    EVERY
      (λs. case s of Section n lines v2 => case loc_to_pc n 0 code of NONE => T | SOME pc => labs_correct pc lines code)
      code -/
theorem labels_ok_labs_correct (code : List sec) :
    labels_ok code →
      EVERY
        (fun s =>
          match s with
          | .Section n lines _ =>
            match loc_to_pc n 0 code with
            | none => True
            | some pc => labs_correct pc lines code)
        code := by
  intro h
  obtain ⟨hsec, hd, _⟩ := labels_ok_imp code h
  apply Aux.M20PartK.every_mem.mpr
  rintro ⟨n, ls, md⟩ hm
  have hls := Aux.M20PartK.every_mem.mp h.2 _ hm
  have hok := Aux.M20PartK.every_mem.mp hsec _ hm
  rw [sec_labels_ok] at hok
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
  have hpre : EVERY sec_labels_ok pre :=
    Aux.M20PartK.every_mem.mpr fun x hx =>
      Aux.M20PartK.every_mem.mp hsec x (List.mem_append_left _ hx)
  simp only [MAP, List.map_append, List.map_cons, Section_num] at hd
  have hn : ¬MEM n (MAP Section_num pre) := Aux.M20PartK.distinct_before hd
  let tail := Section n ls md :: post
  let offset := LENGTH (FLAT (MAP (FILTER ((fun x => ¬x) ∘ is_Label) ∘ Section_lines) pre))
  have lift (xs : List line) (pc : Nat) (ok : EVERY (sec_label_ok n) xs)
      (hc : labs_correct pc xs tail) : labs_correct (pc + offset) xs (pre ++ tail) := by
    induction xs generalizing pc with
    | nil => trivial
    | cons x xs ih =>
      cases x <;> simp only [EVERY, sec_label_ok, labs_correct, is_Label, if_true, if_false] at ok hc ⊢
      · refine ⟨ih pc ok.2 hc.1, ?_⟩
        rw [ok.1.1] at hc ⊢
        exact loc_to_pc_append2 _ _ pre tail pc ⟨hn, hpre, hc.2⟩
      all_goals rw [Nat.add_right_comm]; exact ih _ ok.2 hc
  have he : loc_to_pc n 0 (pre ++ tail) = some (0 + offset) :=
    loc_to_pc_append2 _ _ pre tail 0 ⟨hn, hpre, Aux.M20PartK.entry _ _ _ _⟩
  have hh : labs_correct 0 ls tail := labs_correct_hd n md post [] ls ⟨hls.2, hls.1⟩
  change (match loc_to_pc n 0 (pre ++ tail) with
    | none => True
    | some pc => labs_correct pc ls (pre ++ tail))
  rw [he]
  exact lift ls 0 hok hh

/- HOL4: ∀ls pc. labs_correct pc (ls ++ rest) code ⇒ labs_correct pc ls code -/
theorem labs_correct_append (rest : List line) (code : List sec) (ls : List line) (pc : Nat) :
    labs_correct pc (APPEND ls rest) code → labs_correct pc ls code := by
  induction ls generalizing pc with
  | nil => intro; trivial
  | cons x xs ih =>
    cases x <;> simp only [APPEND, List.cons_append, labs_correct, is_Label, if_true, if_false]
    · exact fun h => ⟨ih _ h.1, h.2⟩
    all_goals exact ih _

/- HOL4: ∀prog4 n prog3 md.
    labels_ok (MAP prog_to_section prog4) ∧ ALOOKUP prog4 n = SOME (prog3,md) ⇒
    ∃pc.
      code_installed pc (append (FST (flatten T prog3 n (next_lab prog3 2) [] []))) (MAP prog_to_section prog4) ∧
      loc_to_pc n 0 (MAP prog_to_section prog4) = SOME pc -/
theorem code_installed_prog_to_section (prog4 : List (Nat × stackLang.prog × metadata)) (n : Nat) (prog3 : stackLang.prog) (md : metadata) :
    labels_ok (MAP prog_to_section prog4) ∧ ALOOKUP prog4 n = some (prog3, md) →
      ∃ pc,
        code_installed pc (append (Prod.fst (flatten True prog3 n (next_lab prog3 2) [] [])))
            (MAP prog_to_section prog4) ∧
          loc_to_pc n 0 (MAP prog_to_section prog4) = some pc := by
  rintro ⟨hok, hlookup⟩
  obtain ⟨pc, hc, he⟩ := code_installed_prog_to_section_lemma prog4 n prog3 md hlookup
  refine ⟨pc, ?_, he⟩
  rw [code_installed_eq]
  refine ⟨hc, ?_⟩
  obtain ⟨pre, post, hd, _⟩ := ALOOKUP_PARTITION prog4 n (prog3, md) hlookup
  have hm : prog_to_section (n, prog3, md) ∈ MAP prog_to_section prog4 :=
    List.mem_map_of_mem (by simp [hd, APPEND])
  have hl := Aux.M20PartK.every_mem.mp (labels_ok_labs_correct _ hok) _ hm
  simp only [prog_to_section, Aux.M20PartK.append_pair, Aux.M20PartK.append_list, he] at hl
  exact labs_correct_append _ _ _ _ hl

/- HOL4: loc_check s.code (l1,l2) ∧ state_rel s t1 ⇒ ∃v. loc_to_pc l1 l2 t1.code = SOME v -/
theorem loc_check_IMP_loc_to_pc {α β γ : Type} (s : stackSem.state α β γ) (l1 : Nat) (l2 : Nat) (t1 : labSem.state α β γ) :
    loc_check (stackSem.state.code s) (l1, l2) ∧ state_rel s t1 → ∃ v, loc_to_pc l1 l2 (labSem.state.code t1) = some v := by
  rintro ⟨hc,hr⟩
  have hi := hr.2.2.2.2.2.2.2.2.1
  change (l2 = 0 ∧ domain s.code l1) ∨ _ at hc
  rcases hc with ⟨rfl,hd⟩ | ⟨n,e,he,hl⟩
  · obtain ⟨⟨p,md⟩,hp⟩ := (Aux.domain_iff _ _).mp hd
    obtain ⟨pc,_,hpc⟩ := (hi _ _ _ hp).2
    exact ⟨pc,hpc⟩
  · cases hx : lookup n s.code with
    | none => simp [hx] at he
    | some v =>
      rcases v with ⟨p,md⟩
      simp [hx] at he
      subst e
      obtain ⟨pc,hpc,_⟩ := (hi _ _ _ hx).2
      exact code_installed_get_labels_IMP _ _ _ _ _ _ _ _ _ _ ⟨hpc,hl⟩

/- HOL4: state_rel s t ⇒ state_rel (dec_clock s) (dec_clock t) -/
theorem state_rel_dec_clock {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) :
    state_rel s t → state_rel (stackSem.dec_clock s) (labSem.dec_clock t) := by
  rintro ⟨a,b,c,d,e,f,g,h,i⟩
  exact ⟨a,b,c,d,e,f,g,congrArg (· - 1) h,i⟩

/- HOL4: state_rel s t ⇒ state_rel s (upd_pc pc t) -/
theorem state_rel_with_pc {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (pc : Nat) :
    state_rel s t → state_rel s (upd_pc pc t) := by
  exact fun h => h

/- HOL4: state_rel s t ⇒ state_rel (s with clock := k) (t with clock := k) -/
theorem state_rel_with_clock {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (k : Nat) :
    state_rel s t → state_rel { s with clock := k } { t with clock := k } := by
  rintro ⟨a,b,c,d,e,f,g,h,i⟩
  exact ⟨a,b,c,d,e,f,g,rfl,i⟩

/- HOL4: state_rel s t ⇒ state_rel (set_var a b s) (upd_reg a b t) -/
theorem set_var_upd_reg {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (a : Nat) (b : word_loc α) :
    state_rel s t → state_rel (set_var a b s) (upd_reg a b t) := by
  intro h
  refine ⟨?_, h.2⟩
  intro n v hv
  by_cases he : n = a
  · subst n
    simpa [set_var, FLOOKUP, FUPDATE, upd_reg, UPDATE] using hv
  · simp only [set_var, FLOOKUP, FUPDATE, if_neg he] at hv
    simpa [upd_reg, UPDATE, Ne.symm he] using h.1 n v hv

/- HOL4: state_rel s t ⇒ state_rel (set_var a (Word b) s) (upd_reg a (Word b) t) -/
theorem set_var_Word_upd_reg {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (a : Nat) (b : word α) :
    state_rel s t → state_rel (set_var a (Word b) s) (upd_reg a (Word b) t) := by
  exact set_var_upd_reg s t a (Word b)

/- HOL4: state_rel s t ⇒ state_rel (set_fp_var a b s) (upd_fp_reg a b t) -/
theorem set_fp_var_upd_fp_reg {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (a : Nat) (b : word (Fin 64)) :
    state_rel s t → state_rel (set_fp_var a b s) (upd_fp_reg a b t) := by
  intro h
  refine ⟨h.1, ?_, h.2.2⟩
  intro n v hv
  by_cases he : n = a
  · subst n
    simpa [set_fp_var, FLOOKUP, FUPDATE, upd_fp_reg, UPDATE] using hv
  · simp only [set_fp_var, FLOOKUP, FUPDATE, if_neg he] at hv
    simpa [upd_fp_reg, UPDATE, Ne.symm he] using h.2.1 n v hv

/- HOL4: state_rel s t ∧ mem_store x y s = SOME s1 ⇒ state_rel s1 (upd_mem x y t) -/
theorem mem_store_upd_mem {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (x : word α) (y : word_loc α) (s1 : stackSem.state α β γ) :
    state_rel s t ∧ mem_store x y s = some s1 → state_rel s1 (upd_mem x y t) := by
  rintro ⟨⟨a,b,c,d⟩,h⟩
  unfold mem_store at h
  split at h
  · cases h
    exact ⟨a,b,congrArg (UPDATE x y) c,d⟩
  · contradiction

/- HOL4: state_rel s t ∧ FLOOKUP s.regs x = SOME y ⇒ y = read_reg x t -/
theorem state_rel_read_reg_FLOOKUP_regs {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (x : Nat) (y : word_loc α) :
    state_rel s t ∧ FLOOKUP (stackSem.state.regs s) x = some y → y = labSem.state.regs t x := by
  exact fun h => (h.1.1 x y h.2).symm

/- HOL4: state_rel s t ∧ get_fp_var n s = SOME x ⇒ x = read_fp_reg n t -/
theorem state_rel_read_fp_reg_FLOOKUP_fp_regs {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (n : Nat) (x : word (Fin 64)) :
    state_rel s t ∧ get_fp_var n s = some x → x = read_fp_reg n t := by
  exact fun h => (h.1.2.1 n x h.2).symm

/- HOL4: state_rel s t ∧ get_var_imm r s = SOME x ⇒ reg_imm r t = x -/
theorem state_rel_get_var_imm {α β γ : Type} (s : stackSem.state α β γ) (t : labSem.state α β γ) (r : asm.reg_imm) (x : word_loc α) :
    state_rel s t ∧ get_var_imm r s = some x → labSem.reg_imm r t = x := by
  rintro ⟨h,hr⟩
  cases r with
  | Reg n => exact h.1 n x hr
  | Imm w => exact Option.some.inj hr

/- HOL4: inst i s1 = SOME s2 ∧ state_rel s1 t1 ⇒ state_rel s2 (asm_inst i t1) -/
theorem inst_correct {α β γ : Type} (i : asm.inst) (s1 : stackSem.state α β γ) (s2 : stackSem.state α β γ) (t1 : labSem.state α β γ) :
    stackSem.inst i s1 = some s2 ∧ state_rel s1 t1 → state_rel s2 (asm_inst i t1) := by
  rintro ⟨he,h⟩
  apply Aux.M20PartL.simulate (R := state_rel) (s := s1) _ i he
  refine ⟨h,fun {_ _} => h.1 _ _,fun {_ _} => h.2.1 _ _,
    fun {_ _ _ _} => set_var_upd_reg _ _ _ _,fun {_ _} => set_fp_var_upd_fp_reg _ _ _ _ h,
    h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun _ => ⟨h.1,h.2.1,rfl,h.2.2.2⟩,?_⟩
  have hg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold good_dimindex at hg
  omega

/- HOL4: ∀t x y z cs bs. z ≤ SND (SND (flatten t x y z cs bs)) -/
theorem flatten_leq (t : Prop) (x : stackLang.prog) (y : Nat) (z : Nat) (cs : List Nat) (bs : List Nat) :
    z ≤ Prod.snd (Prod.snd (flatten t x y z cs bs)) := by
  fun_induction flatten t x y z cs bs <;> simp_all only <;> omega

/- HOL4: ¬bad_fun_return q ⇒ ∃n. q = SOME n -/
theorem NOT_bad_fun_return_IMP_SOME {α : Type} (q : Option (result α)) : ¬bad_fun_return q → ∃ n, q = some n := by
  cases q <;> simp [bad_fun_return]

/- HOL4: ∀t p y z cs bs. FST (SND (flatten t p y z cs bs)) ⇒ ∀s. IS_SOME (FST (evaluate (p,s))) -/
theorem no_ret_correct {α β γ : Type} (t : Prop) (p : stackLang.prog) (y : Nat) (z : Nat) (cs : List Nat) (bs : List Nat) :
    Prod.fst (Prod.snd (flatten t p y z cs bs)) →
      ∀ (s : stackSem.state α β γ), IS_SOME (Prod.fst (stackSem.evaluate (p, s))) := by
  exact Aux.M20PartL.noRet t p y z cs bs

/- HOL4: asm_fetch_aux pc code = SOME (compile_jump dest) ∧ loc_to_pc (dest_to_loc' regs dest) 0 code = SOME pc' ∧
  (∀r. dest = INR r ⇒ ∃p. read_reg r s = Loc p 0) ∧ s.pc = pc ∧ s.code = code ∧ s.regs = regs ∧ s.clock ≠ 0 ⇒
  evaluate s = evaluate (upd_pc pc' (dec_clock s)) -/
theorem compile_jump_correct {α γ ffi : Type} (pc : Nat) (code : List sec) (dest : Nat ⊕ Nat) (regs : Nat → word_loc α) (pc' : Nat) (s : labSem.state α γ ffi) :
    asm_fetch_aux pc code = some (compile_jump dest) ∧
        loc_to_pc (dest_to_loc' regs dest) 0 code = some pc' ∧
          (∀ (r : Nat), dest = Sum.inr r → ∃ p, labSem.state.regs s r = Loc p 0) ∧
            labSem.state.pc s = pc ∧ labSem.state.code s = code ∧ labSem.state.regs s = regs ∧ ¬labSem.state.clock s = 0 →
      labSem.evaluate s = labSem.evaluate (upd_pc pc' (labSem.dec_clock s)) := by
  rintro ⟨hf,hl,hr,rfl,rfl,rfl,hc⟩
  rw [labSem.evaluate, if_neg hc, labSem.asm_fetch, hf]
  cases dest with
  | inl p =>
    simp only [dest_to_loc'] at hl
    simp only [compile_jump, labSem.get_pc_value, hl]
  | inr r =>
    obtain ⟨p,hp⟩ := hr r rfl
    simp only [dest_to_loc', hp] at hl
    simp only [compile_jump, hp, hl]

/- HOL4: ∀p. 2 ≤ next_lab p 2 -/
theorem next_lab_non_zero (p : stackLang.prog) : 2 ≤ next_lab p 2 := by
  exact (Aux.M20PartL.bound p 2 (0,0)).1

/- HOL4: ∀t p n nl cs bs.
    EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p) ∧ ¬t ∧
    next_lab p 2 ≤ nl ⇒
    (let
       (cp,nr,nl') = flatten t p n nl cs bs
     in
       EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels (append cp)) ∧
       ALL_DISTINCT (extract_labels (append cp)) ∧
       (∀lab. MEM lab (extract_labels (append cp)) ⇒ MEM lab (extract_labels p) ∨ nl ≤ SND lab ∧ SND lab < nl') ∧
       nl ≤ nl') -/
theorem stack_to_lab_lab_pres (t : Prop) (p : stackLang.prog) (n : Nat) (nl : Nat) (cs : List Nat) (bs : List Nat) :
    EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) (stackProps.extract_labels p) ∧
        ALL_DISTINCT (stackProps.extract_labels p) ∧ ¬t ∧ next_lab p 2 ≤ nl →
      let (cp, (_, nl')) := flatten t p n nl cs bs;
      EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) (labProps.extract_labels (append cp)) ∧
        ALL_DISTINCT (labProps.extract_labels (append cp)) ∧
          (∀ (lab : Nat × Nat),
              MEM lab (labProps.extract_labels (append cp)) →
                MEM lab (stackProps.extract_labels p) ∨ nl ≤ Prod.snd lab ∧ Prod.snd lab < nl') ∧
            nl ≤ nl' := by
  rintro ⟨hv,hd,ht,hm⟩
  have hl := flatten_leq t p n nl cs bs
  have h := Aux.M20PartL.flattened t p n nl cs bs ⟨hv,hd⟩ hm
    (Nat.le_trans (next_lab_non_zero p) hm) hl
  refine ⟨Aux.M20PartL.every.mpr ?_,h.1,?_,hl⟩
  · rintro ⟨a,b⟩ hx
    obtain ⟨ha,hb,_,hc⟩ := h.2 _ hx
    refine ⟨ha,hb,?_⟩
    rcases hc with hs | hk | hh
    · exact (Aux.M20PartL.every.mp hv _ hs).2.2
    · have := (next_lab_non_zero p)
      change nl ≤ b at hk
      omega
    · exact (ht hh.1).elim
  · intro x hx
    obtain ⟨_,_,hlt,hx'⟩ := h.2 x hx
    exact hx'.elim Or.inl (fun ho => .inr ⟨ho.resolve_right (fun he => ht he.1),hlt⟩)

/- HOL4: ∀t p n nl cs bs.
    EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p) ∧ t ∧
    next_lab p 2 ≤ nl ⇒
    (let
       (cp,nr,nl') = flatten t p n nl cs bs
     in
       EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0) (extract_labels (append cp)) ∧ ALL_DISTINCT (extract_labels (append cp)) ∧
       (∀lab. MEM lab (extract_labels (append cp)) ⇒ MEM lab (extract_labels p) ∨ SND lab < nl') ∧ nl ≤ nl') -/
theorem stack_to_lab_lab_pres_T (t : Prop) (p : stackLang.prog) (n : Nat) (nl : Nat) (cs : List Nat) (bs : List Nat) :
    EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) (stackProps.extract_labels p) ∧
        ALL_DISTINCT (stackProps.extract_labels p) ∧ t ∧ next_lab p 2 ≤ nl →
      let (cp, (_, nl')) := flatten t p n nl cs bs;
      EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0) (labProps.extract_labels (append cp)) ∧
        ALL_DISTINCT (labProps.extract_labels (append cp)) ∧
          (∀ (lab : Nat × Nat),
              MEM lab (labProps.extract_labels (append cp)) →
                MEM lab (stackProps.extract_labels p) ∨ Prod.snd lab < nl') ∧
            nl ≤ nl' := by
  rintro ⟨hv,hd,_,hm⟩
  have hl := flatten_leq t p n nl cs bs
  have h := Aux.M20PartL.flattened t p n nl cs bs ⟨hv,hd⟩ hm
    (Nat.le_trans (next_lab_non_zero p) hm) hl
  refine ⟨Aux.M20PartL.every.mpr ?_,h.1,?_,hl⟩
  · intro x hx
    exact ⟨(h.2 x hx).1,(h.2 x hx).2.1⟩
  · exact fun x hx => Or.inr (h.2 x hx).2.2.1

/- HOL4: ¬is_Seq p_2 ⇒ flatten T p_2 p_1 m cs bs = flatten F p_2 p_1 m cs bs -/
theorem flatten_T_F (p_2 : stackLang.prog) (p_1 : Nat) (m : Nat) (cs : List Nat) (bs : List Nat) :
    ¬is_Seq p_2 → flatten True p_2 p_1 m cs bs = flatten False p_2 p_1 m cs bs := by
  cases p_2 <;> simp [is_Seq, flatten]
  rename_i ret dest han
  rcases ret with _ | ⟨p,r,l,k⟩ <;> rw [flatten,flatten]

/- HOL4: EVERY
    (λ(n,p,md). (let labs = extract_labels p in EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧ ALL_DISTINCT labs))
    prog ∧ ALL_DISTINCT (MAP FST prog) ⇒
  labels_ok (MAP prog_to_section prog) -/
theorem prog_to_section_labels_ok (prog : List (Nat × stackLang.prog × metadata)) :
    EVERY
          (fun (n, (p, _)) =>
            let labs := stackProps.extract_labels p;
            EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) labs ∧ ALL_DISTINCT labs)
          prog ∧
        ALL_DISTINCT (MAP Prod.fst prog) →
      labels_ok (MAP prog_to_section prog) := by
  rintro ⟨h,hd⟩
  unfold labels_ok
  constructor
  · have he : MAP (fun s => match s with | .Section n _ _ => n) (MAP prog_to_section prog) =
        MAP Prod.fst prog := by
      unfold MAP
      rw [List.map_map]
      exact List.map_congr_left (fun ⟨n,p,md⟩ _ => by simp [prog_to_section])
    rw [he]
    exact hd
  · apply Aux.M20PartL.every.mpr
    intro s hs
    obtain ⟨⟨n,p,md⟩,hp,rfl⟩ := List.mem_map.mp hs
    exact Aux.M20PartL.sectionGood p n md (Aux.M20PartL.every.mp h _ hp)
      (next_lab_non_zero p) (fun t => flatten_leq t p n _ [] [])
      (flatten_T_F p n _ [] [])

/- HOL4: ∀bs n. ¬MEM (find_lab n bs) bs ⇒ find_lab n bs = 0 -/
theorem NOT_MEM_find_lab_IMP (bs : List Nat) (n : Nat) :
    ¬MEM (find_lab n bs) bs → find_lab n bs = 0 := by
  induction bs generalizing n with
  | nil => simp [find_lab, oEL]
  | cons x xs ih =>
    cases n with
    | zero => simp [find_lab, oEL, MEM]
    | succ k =>
      change ¬ MEM (find_lab k xs) (x :: xs) → find_lab k xs = 0
      exact fun h => ih k (fun hm => h (List.mem_cons_of_mem _ hm))

/- HOL4: IS_SOME (loc_to_pc n k c1) ∧ c1 ≼ c2 ⇒ IS_SOME (loc_to_pc n k c2) -/
theorem is_some_loc_to_pc_prefix (n : Nat) (k : Nat) (c1 : List sec) (c2 : List sec) :
    IS_SOME (loc_to_pc n k c1) ∧ isPREFIX c1 c2 → IS_SOME (loc_to_pc n k c2) := by
  rintro ⟨hs,hp⟩
  cases hl : loc_to_pc n k c1 with
  | none => simp [hl,IS_SOME] at hs
  | some pc => simp [loc_to_pc_isPREFIX n k c1 pc c2 ⟨hl,hp⟩, IS_SOME]

/- HOL4: EVERY (λk. IS_SOME (loc_to_pc n k c1)) cs ∧ c1 ≼ c2 ⇒ EVERY (λk. IS_SOME (loc_to_pc n k c2)) cs -/
theorem every_is_some_loc_to_pc_prefix (n : Nat) (c1 : List sec) (cs : List Nat) (c2 : List sec) :
    EVERY (fun k => IS_SOME (loc_to_pc n k c1)) cs ∧ isPREFIX c1 c2 → EVERY (fun k => IS_SOME (loc_to_pc n k c2)) cs := by
  induction cs with
  | nil => exact fun _ => trivial
  | cons k ks ih =>
    rintro ⟨⟨h,hs⟩,hp⟩
    exact ⟨is_some_loc_to_pc_prefix n k c1 c2 ⟨h,hp⟩, ih ⟨hs,hp⟩⟩

/- HOL4: ∀prog s1 t r s2 n l cs bs t1.
    evaluate (prog,s1) = (r,s2) ∧ r ≠ SOME Error ∧ state_rel s1 t1 ∧
    call_args prog t1.ptr_reg t1.len_reg t1.ptr2_reg t1.len2_reg t1.link_reg ∧
    code_installed t1.pc (append (FST (flatten t prog n l cs bs))) t1.code ∧
    EVERY (λk. IS_SOME (loc_to_pc n k t1.code)) (cs ++ bs ++ [0]) ⇒
    ∃ck t2.
      case halt_view r of
        NONE =>
          (∀ck1. evaluate (t1 with clock := t1.clock + ck + ck1) = evaluate (t2 with clock := t2.clock + ck1)) ∧
          t2.len_reg = t1.len_reg ∧ t2.ptr_reg = t1.ptr_reg ∧ t2.len2_reg = t1.len2_reg ∧ t2.ptr2_reg = t1.ptr2_reg ∧
          t2.link_reg = t1.link_reg ∧ t1.code ≼ t2.code ∧
          (case OPTION_MAP (λw. result_view w n cs bs) r of
             NONE =>
               t2.pc = t1.pc + LENGTH (FILTER ($¬ ∘ is_Label) (append (FST (flatten t prog n l cs bs)))) ∧
               state_rel s2 t2
           | SOME (Vloc n1 n2) =>
             (∀n. IS_SOME (lookup n s2.code) ⇒ IS_SOME (loc_to_pc n 0 t2.code)) ∧
             ∀w. loc_to_pc n1 n2 t2.code = SOME w ⇒ w = t2.pc ∧ state_rel s2 t2
           | SOME (Vcont n1' n2') => state_rel s2 t2 ∧ code_installed t2.pc [LabAsm (Jump (Lab n1' n2')) 0 [] 0] t2.code
           | SOME Vtimeout => t2.ffi = s2.ffi ∧ t2.clock = 0
           | SOME Verr => F)
      | SOME res => evaluate (t1 with clock := t1.clock + ck) = (res,t2) ∧ t2.ffi = s2.ffi -/
theorem flatten_correct {α γ ffi : Type} (prog : stackLang.prog) (s1 : stackSem.state α γ ffi) (t : Prop) (r : Option (result α)) (s2 : stackSem.state α γ ffi) (n : Nat) (l : Nat) (cs : List Nat) (bs : List Nat) (t1 : labSem.state α γ ffi) :
    stackSem.evaluate (prog, s1) = (r, s2) ∧
        ¬r = some result.Error ∧
          state_rel s1 t1 ∧
            call_args prog (labSem.state.ptr_reg t1) (labSem.state.len_reg t1) (labSem.state.ptr2_reg t1)
                (labSem.state.len2_reg t1) (labSem.state.link_reg t1) ∧
              code_installed (labSem.state.pc t1) (append (Prod.fst (flatten t prog n l cs bs))) (labSem.state.code t1) ∧
                EVERY (fun k => IS_SOME (loc_to_pc n k (labSem.state.code t1))) (APPEND (APPEND cs bs) [0]) →
      ∃ ck t2,
        match halt_view r with
        | none =>
          ((∀ (ck1 : Nat),
              labSem.evaluate { t1 with clock := labSem.state.clock t1 + ck + ck1 } =
                labSem.evaluate { t2 with clock := labSem.state.clock t2 + ck1 }) ∧
            labSem.state.len_reg t2 = labSem.state.len_reg t1 ∧
              labSem.state.ptr_reg t2 = labSem.state.ptr_reg t1 ∧
                labSem.state.len2_reg t2 = labSem.state.len2_reg t1 ∧
                  labSem.state.ptr2_reg t2 = labSem.state.ptr2_reg t1 ∧
                    labSem.state.link_reg t2 = labSem.state.link_reg t1 ∧
                      isPREFIX (labSem.state.code t1) (labSem.state.code t2) ∧
                        match OPTION_MAP (fun w => result_view_fun w n cs bs) r with
                        | none =>
                          labSem.state.pc t2 =
                              labSem.state.pc t1 +
                                LENGTH
                                  (FILTER ((fun x => ¬x) ∘ is_Label) (append (Prod.fst (flatten t prog n l cs bs)))) ∧
                            state_rel s2 t2
                        | some v1 =>
                          match v1 with
                          | .Vloc n1 n2 =>
                            (∀ (n : Nat),
                                IS_SOME (lookup n (stackSem.state.code s2)) →
                                  IS_SOME (loc_to_pc n 0 (labSem.state.code t2))) ∧
                              ∀ (w : Nat),
                                loc_to_pc n1 n2 (labSem.state.code t2) = some w → w = labSem.state.pc t2 ∧ state_rel s2 t2
                          | .Vcont n1' n2' =>
                            state_rel s2 t2 ∧
                              code_installed (labSem.state.pc t2) [LabAsm (Jump (Lab n1' n2')) (int_of_num 0) [] 0]
                                (labSem.state.code t2)
                          | .Vtimeout => labSem.state.ffi t2 = stackSem.state.ffi s2 ∧ labSem.state.clock t2 = 0
                          | .Verr => False)
        | some res =>
          labSem.evaluate { t1 with clock := labSem.state.clock t1 + ck } = (res, t2) ∧
            labSem.state.ffi t2 = stackSem.state.ffi s2 := by
  rintro ⟨he,hn,h,ha,hi,ht⟩
  have L : Aux.M20PartL.Rules code_installed := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro pc x xs c
      cases x <;> simp [code_installed,is_Label]
    · intro pc c
      exact True.intro
    · exact fun {_ _ _ _} => code_installed_append_imp _ _ _ _
    · exact fun {_ _ _ _} h hp => code_installed_isPREFIX _ _ _ _ ⟨h,hp⟩
    · exact fun {_ _ _ _ _} h hp => loc_to_pc_isPREFIX _ _ _ _ _ ⟨h,hp⟩
  have E : Aux.M20PartL.Extend code_installed := by
    have good (ps : Aux.M20PartL.Blocks) (hg : Aux.M20PartL.Good ps) :
        labels_ok (MAP prog_to_section ps) := prog_to_section_labels_ok ps hg
    constructor
    · exact fun ps hg => (labels_ok_imp _ (good ps hg)).1
    · intro ps c m p md hg hc hm hx hs
      obtain ⟨pc,hc',hl⟩ := code_installed_prog_to_section ps m p md ⟨good ps hg,hx⟩
      have hi' := code_installed_append2 _ pc c _ m ⟨hm,hc,hs,hc'⟩
      have hl' := loc_to_pc_append2 m 0 c _ pc ⟨hm,hc,hl⟩
      rw [Nat.add_comm pc] at hl'
      exact ⟨_,hi',hl'⟩
  have main := Aux.M20PartL.driver L E
    (fun {_ _ _ _} hr hc => loc_check_IMP_loc_to_pc _ _ _ _ ⟨hc,hr⟩) word_cmp_negate prog s1
  obtain ⟨v,hv,hp⟩ := main (top := t) (n := n) (l := l) (cs := cs) (bs := bs) (t := t1)
    he hn h ha hi (Aux.M20PartL.toTags ht)
  have rest := hv.1
  obtain ⟨k,hk⟩ := hv.2
  have hrun (j : Nat) :
      labSem.evaluate {t1 with clock := t1.clock + k + j} =
        labSem.evaluate {v with clock := v.clock + j} := by
    rw [Nat.add_assoc]
    exact hk j
  obtain ⟨fa,fb,fc,fd,fe,ff⟩ := rest
  rcases r with _|r
  · exact ⟨k,v,hrun,fa,fb,fc,fd,fe,ff,hp⟩
  cases r
  all_goals first
    | exact ⟨k,v,hrun,fa,fb,fc,fd,fe,ff,hp⟩
    | exact Aux.M20PartL.finishPre hv hp
    | (rename_i x; cases x <;> first
        | exact ⟨k,v,hrun,fa,fb,fc,fd,fe,ff,hp⟩
        | exact Aux.M20PartL.finishPre hv hp)

/- HOL4: evaluate (Call NONE (INL start) NONE,s1) = (res,s2) ∧ state_rel s1 t1 ∧ loc_to_pc start 0 t1.code = SOME t1.pc ∧
  res ≠ SOME Error ∧
  (res ≠ SOME TimeOut ⇒
   (∃w. res = SOME (Halt (Word w))) ∨ (∃f. res = SOME (FinalFFI f)) ∨
   ∃n. res = SOME (Result (Loc n 0)) ∧
       ∀s. subspt s1.code s.code ∧ s.clock ≠ 0 ⇒
           ∃t. evaluate (Call NONE (INL n) NONE,s) = (SOME (Halt (Word 0w)),t) ∧ t.ffi = s.ffi ∧ t.clock = s.clock − 1) ⇒
  ∃ck r2 t2.
    evaluate (t1 with clock := t1.clock − 1 + ck) = (r2,t2) ∧
    (∀f. res = SOME (FinalFFI f) ⇒ r2 = Halt (FFI_outcome f)) ∧
    (∀w. res = SOME (Halt w) ⇒
         r2 = case w of Word 0w => Halt Success | Word v6 => Halt Resource_limit_hit | Loc v4 v5 => Error) ∧
    (∀n. res = SOME (Result (Loc n 0)) ⇒ r2 = Halt Success) ∧ t2.ffi = s2.ffi ∧ r2 ≠ Error ∧
    (res = SOME TimeOut ⇒ r2 = TimeOut) -/
theorem flatten_call_correct {α γ ffi : Type} (start : Nat) (s1 : stackSem.state α γ ffi) (res : Option (result α)) (s2 : stackSem.state α γ ffi) (t1 : labSem.state α γ ffi) :
    stackSem.evaluate (Call none (Sum.inl start) none, s1) = (res, s2) ∧
        state_rel s1 t1 ∧
          loc_to_pc start 0 (labSem.state.code t1) = some (labSem.state.pc t1) ∧
            ¬res = some result.Error ∧
              (¬res = some result.TimeOut →
                (∃ w, res = some (result.Halt (Word w))) ∨
                  (∃ f, res = some (result.FinalFFI f)) ∨
                    ∃ n,
                      res = some (result.Result (Loc n 0)) ∧
                        ∀ (s : stackSem.state α γ ffi),
                          subspt (stackSem.state.code s1) (stackSem.state.code s) ∧ ¬stackSem.state.clock s = 0 →
                            ∃ t,
                              stackSem.evaluate (Call none (Sum.inl n) none, s) = (some (result.Halt (Word (n2w 0))), t) ∧
                                stackSem.state.ffi t = stackSem.state.ffi s ∧
                                  stackSem.state.clock t = stackSem.state.clock s - 1) →
      ∃ ck r2 t2,
        labSem.evaluate { t1 with clock := labSem.state.clock t1 - 1 + ck } = (r2, t2) ∧
          (∀ (f : final_event), res = some (result.FinalFFI f) → r2 = machine_result.Halt (FFI_outcome f)) ∧
            (∀ (w : word_loc α),
                res = some (result.Halt w) →
                  r2 =
                    match w with
                    | .Word v3 =>
                      if v3 = n2w 0 then machine_result.Halt Success else machine_result.Halt Resource_limit_hit
                    | .Loc _ _ => machine_result.Error) ∧
              (∀ (n : Nat), res = some (result.Result (Loc n 0)) → r2 = machine_result.Halt Success) ∧
                labSem.state.ffi t2 = stackSem.state.ffi s2 ∧
                  ¬r2 = machine_result.Error ∧ (res = some result.TimeOut → r2 = machine_result.TimeOut) := by
  rintro ⟨he,hr,hpc,hne,hres⟩
  have hclock := hr.2.2.2.2.2.2.2.1
  rcases Aux.M20PartL.resolve start s1 s2 res he hne with ⟨hz,rfl,hf⟩ | ⟨p,md,hp,heval⟩
  · refine ⟨0,.TimeOut,_,Aux.M20PartL.timeout _ (by simp [hclock,hz]),?_,?_,?_,?_,by simp,?_⟩
    · simp
    · simp
    · simp
    · exact hr.2.2.2.2.2.2.1.trans hf.symm
    · simp
  obtain ⟨ha,pc,hi,hl⟩ := hr.2.2.2.2.2.2.2.2.1 start p md hp
  have hpc' := Option.some.inj (hl.symm.trans hpc)
  subst pc
  obtain ⟨k,t,hs⟩ := flatten_correct p (stackSem.dec_clock s1) True res s2 start (next_lab p 2)
    [] [] (labSem.dec_clock t1)
    ⟨heval,hne,state_rel_dec_clock _ _ hr,ha,hi,by
      change IS_SOME (loc_to_pc start 0 t1.code) ∧ True
      rw [hpc]
      exact ⟨trivial,trivial⟩⟩
  by_cases hto : res = some .TimeOut
  · subst res
    simp only [halt_view,OPTION_MAP,result_view_fun] at hs
    obtain ⟨hrun,_,_,_,_,_,_,hf,hz⟩ := hs
    have ht := hrun 0
    rw [Nat.add_zero, Nat.add_zero, Aux.M20PartL.timeout _ hz] at ht
    exact ⟨k,.TimeOut,_,ht,by simp,by simp,by simp,hf,by simp,by simp⟩
  rcases hres hto with ⟨w,rfl⟩ | ⟨f,rfl⟩ | ⟨n,rfl,hh⟩
  · simp only [halt_view] at hs
    exact ⟨k,_,t,hs.1,by simp,by simp [halt_word_view],by simp,hs.2,
      by simp only [halt_word_view]; split <;> simp,by simp⟩
  · simp only [halt_view] at hs
    exact ⟨k,_,t,hs.1,by simp,by simp,by simp,hs.2,by simp,by simp⟩
  · simp only [halt_view,OPTION_MAP,result_view_fun] at hs
    obtain ⟨hrun,_,_,_,_,_,_,hlook,hstate⟩ := hs
    obtain ⟨u,hu,hf,_⟩ := hh {s2 with clock := s2.clock + 1}
      ⟨(stackProps.evaluate_mono _ _ _ _ he).2, Nat.succ_ne_zero _⟩
    rcases Aux.M20PartL.resolve _ _ _ _ hu (by simp) with ⟨_,hbad,_⟩ | ⟨q,mq,hq,heq⟩
    · contradiction
    change lookup n s2.code = some (q,mq) at hq
    have hex := hlook n (by rw [hq]; exact True.intro)
    cases hl' : loc_to_pc n 0 t.code with
    | none => rw [hl'] at hex; exact False.elim hex
    | some pc' =>
      obtain ⟨rfl,hrel⟩ := hstate pc' hl'
      obtain ⟨ha',pc'',hi',hl''⟩ := hrel.2.2.2.2.2.2.2.2.1 n q mq hq
      have hpc'' := Option.some.inj (hl''.symm.trans hl')
      subst pc''
      have heq' : stackSem.evaluate (q,s2) = (some (.Halt (Word (n2w 0))),u) := heq
      obtain ⟨k',t',hs'⟩ := flatten_correct q s2 True _ u n (next_lab q 2) [] [] t
        ⟨heq',by simp,hrel,ha',hi',by
          change IS_SOME (loc_to_pc n 0 t.code) ∧ True
          rw [hl']
          exact ⟨trivial,trivial⟩⟩
      simp only [halt_view,halt_word_view,if_true] at hs'
      refine ⟨k+k',.Halt Success,t',?_,by simp,by simp,by simp,hs'.2.trans hf,by simp,by simp⟩
      rw [← Nat.add_assoc]
      exact (hrun k').trans hs'.1

/- HOL4: halt_assum (:α # 'ffi # γ) s1.code ∧ state_rel s1 s2 ∧ loc_to_pc start 0 s2.code = SOME s2.pc ∧
  semantics start s1 ≠ Fail ⇒
  semantics s2 = semantics start s1 -/
theorem flatten_semantics {α γ ffi : Type} [Nonempty α] [Nonempty γ] [Nonempty ffi] (s1 : stackSem.state α γ ffi) (s2 : labSem.state α γ ffi) (start : Nat) :
    halt_assum α ffi γ (stackSem.state.code s1) ∧
        state_rel s1 s2 ∧
          loc_to_pc start 0 (labSem.state.code s2) = some (labSem.state.pc s2) ∧ ¬stackSem.semantics start s1 = Fail →
      labSem.semantics s2 = stackSem.semantics start s1 := by
  rintro ⟨hh,hr,hpc,hs⟩
  apply Aux.M20PartL.semantics start s1 s2 hs
  intro k
  generalize he : Aux.M20PartL.src start s1 k = v
  obtain ⟨r,u⟩ := v
  intro hn
  change ¬Aux.M20PartL.bad r at hn
  have ha : r ≠ some result.Error := by
    rintro rfl
    exact hn (by simp [Aux.M20PartL.bad])
  have ok : r = some result.TimeOut ∨ r = some (.Result (Loc 1 0)) ∨
      (∃ w, r = some (.Halt (Word w))) ∨ ∃ f, r = some (.FinalFFI f) := by
    apply Classical.byContradiction
    intro h
    exact hn ⟨fun hz => h (.inl hz), fun hz => h (.inr (.inl hz)),
      fun w hw => h (.inr (.inr (.inl ⟨w,hw⟩))), fun f hf => h (.inr (.inr (.inr ⟨f,hf⟩)))⟩
  obtain ⟨ck,res,t,ht,hf,hw,hl,heq,hne,hto⟩ := flatten_call_correct start {s1 with clock := k} r u
      {s2 with clock := k} ⟨he,state_rel_with_clock _ _ k hr,hpc,ha,fun h =>
        (ok.resolve_left h).elim (fun hx => .inr (.inr ⟨1,hx,hh⟩))
          (fun ho => ho.elim Or.inl (fun hx => .inr (.inl hx)))⟩
  change Aux.M20PartL.tgt s2 (k-1+ck) = (res,t) at ht
  refine ⟨k-1+ck,Nat.le_add_right _ _,?_⟩
  rw [ht]
  refine ⟨hne,heq,?_⟩
  intro o
  rcases ok with rfl | rfl | ⟨w,rfl⟩ | ⟨f,rfl⟩
  · simp [hto rfl,Aux.M20PartL.out]
  · simp [hl 1 rfl,Aux.M20PartL.out,eq_comm]
  · have h := hw (Word w) rfl
    change res = (if w = 0 then machine_result.Halt Success else machine_result.Halt Resource_limit_hit) at h
    rw [h]
    simp [Aux.M20PartL.out]
    split <;> simp [eq_comm]
  · simp [hf f rfl,Aux.M20PartL.out,eq_comm]

/- HOL4: FST (full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4 save_regs data_sp coracle) =
  FST (full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4 save_regs data_sp coracle') with
  compile_oracle := coracle -/
theorem full_make_init_compile_oracle {α β γ : Type} [Nonempty β] [Nonempty γ] (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (bitmaps : List (word α)) (code : List (Nat × stackLang.prog × metadata)) (s4 : labSem.state α β γ) (save_regs : Nat → Prop) (data_sp : Nat) (coracle : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) (coracle' : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) :
    Prod.fst (full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4 save_regs data_sp coracle) =
      {
        Prod.fst
          (full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4 save_regs data_sp coracle') with
        compile_oracle := coracle } := by
  simp only [full_make_init]
  apply Aux.M20PartL.oracle
  rfl

/- HOL4: full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code (s4 with compile_oracle := co) save_regs
    data_sp coracle =
  full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4 save_regs data_sp coracle -/
theorem full_make_init_lab_oracle {α β γ : Type} [Nonempty β] [Nonempty γ] (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (bitmaps : List (word α)) (code : List (Nat × stackLang.prog × metadata)) (co : Nat → β × List sec) (s4 : labSem.state α β γ) (save_regs : Nat → Prop) (data_sp : Nat) (coracle : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) :
    full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code { s4 with compile_oracle := co } save_regs
        data_sp coracle =
      full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code s4 save_regs data_sp coracle := by
  rfl

/- HOL4: (FST (full_make_init aw a b c d e f g h i j k)).code_buffer.buffer = [] ∧
  (FST (full_make_init aw a b c d e f g h i j k)).data_buffer.buffer = [] -/
theorem full_make_init_buffer {α β γ : Type} [Nonempty β] [Nonempty γ] (aw : arch_width) (a : stack_to_lab.config) (b : data_to_word.config) (c : Nat) (d : Nat) (e : Int × Int) (f : List (word α)) (g : List (Nat × stackLang.prog × metadata)) (h : labSem.state α β γ) (i : Nat → Prop) (j : Nat) (k : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) :
    buffer.buffer (stackSem.state.code_buffer (Prod.fst (full_make_init aw a b c d e f g h i j k))) = [] ∧
      buffer.buffer (stackSem.state.data_buffer (Prod.fst (full_make_init aw a b c d e f g h i j k))) = [] := by
  simp only [full_make_init, stack_allocProof.make_init]
  exact (Aux.M20PartL.init_fields _ _ _ _ _ _ _ _ _ _ _).1

/- HOL4: (FST (full_make_init aw a b c d e f g h i j k)).ffi = h.ffi -/
theorem full_make_init_ffi {α β γ : Type} [Nonempty α] [Nonempty γ] (aw : arch_width) (a : stack_to_lab.config) (b : data_to_word.config) (c : Nat) (d : Nat) (e : Int × Int) (f : List (word β)) (g : List (Nat × stackLang.prog × metadata)) (h : labSem.state β γ α) (i : Nat → Prop) (j : Nat) (k : Nat → γ × List (Nat × stackLang.prog × metadata) × List (word β)) :
    stackSem.state.ffi (Prod.fst (full_make_init aw a b c d e f g h i j k)) = labSem.state.ffi h := by
  simp only [full_make_init, stack_allocProof.make_init, stack_removeProof.make_init_any_ffi]
  rfl

/- HOL4: (FST (full_make_init aw a b c d e f g h i j k)).compile =
  (λc.
     (λp. h.compile c (MAP prog_to_section (MAP (prog_comp a.reg_names) (MAP (prog_comp aw a.jump e d) p)))) ∘
     MAP prog_comp) -/
theorem full_make_init_compile {α β γ : Type} [Nonempty α] [Nonempty γ] (aw : arch_width) (a : stack_to_lab.config) (b : data_to_word.config) (c : Nat) (d : Nat) (e : Int × Int) (f : List (word β)) (g : List (Nat × stackLang.prog × metadata)) (h : labSem.state β α γ) (i : Nat → Prop) (j : Nat) (k : Nat → α × List (Nat × stackLang.prog × metadata) × List (word β)) :
    stackSem.state.compile (Prod.fst (full_make_init aw a b c d e f g h i j k)) = fun c =>
      (fun p =>
          labSem.state.compile h c
            (MAP prog_to_section
              (MAP (stack_names.prog_comp (stack_to_lab.recordtype.config.seldef.reg_names a))
                (MAP (stack_remove.prog_comp aw (stack_to_lab.recordtype.config.seldef.jump a) e d) p)))) ∘
        MAP stack_alloc.prog_comp := by
  simp only [full_make_init, stack_allocProof.make_init,
    (Aux.M20PartL.init_fields _ _ _ _ _ _ _ _ _ _ _).2]
  rfl

/- HOL4: halt_assum (:α # 'ffi # γ) (fromAList (stack_names_compile f (stack_remove_compile aw jump off gen max_heap k l code))) -/
theorem halt_assum_lemma {γ ffi α : Type} [Nonempty γ] [Nonempty ffi] [Nonempty α] (f : spt Nat) (aw : arch_width) (jump : Prop) (off : Int × Int) (gen : Prop) (max_heap : Nat) (k : Nat) (l : Nat) (code : List (Nat × stackLang.prog × metadata)) :
    halt_assum α ffi γ (fromAList (stack_names.compile f (stack_remove.compile aw jump off gen max_heap k l code))) := by
  exact fun s h => Aux.M20PartL.halt f aw jump off gen max_heap k l code s h.1 h.2

/- HOL4: ∀regs n v f s. FLOOKUP (FEMPTY |++ MAP (λr. (r,read_reg r s)) regs) n = SOME v ⇒ read_reg n s = v -/
theorem FLOOKUP_regs {δ γ β α : Type} (regs : List Nat) (n : Nat) (v : word_loc α) (f : β) (s : labSem.state α γ δ) :
    FLOOKUP (FUPDATE_LIST FEMPTY (MAP (fun r => (r, labSem.state.regs s r)) regs)) n = some v → labSem.state.regs s n = v := by
  suffices ∀ m : fmap Nat (word_loc α), (FLOOKUP m n = some v → s.regs n = v) →
      FLOOKUP (FUPDATE_LIST m (MAP (fun r => (r, s.regs r)) regs)) n = some v → s.regs n = v from
    this FEMPTY (by simp [FLOOKUP, FEMPTY])
  induction regs with
  | nil => exact fun m h => h
  | cons r rs ih =>
    intro m h
    apply ih (FUPDATE m (r,s.regs r))
    by_cases hr : n = r
    · simp [FLOOKUP,FUPDATE,hr]
    · simpa [FLOOKUP,FUPDATE,hr] using h

/- HOL4: state_rel (make_init code coracle regs save_regs s) s ⇔
  (∀n prog md.
     lookup n code = SOME (prog,md) ⇒
     call_args prog s.ptr_reg s.len_reg s.ptr2_reg s.len2_reg s.link_reg ∧
     ∃pc.
       code_installed pc (append (FST (flatten T prog n (next_lab prog 2) [] []))) s.code ∧
       loc_to_pc n 0 s.code = SOME pc) ∧ ¬s.failed ∧
  s.compile_oracle = (λn. (λ(c,p,_0). (c,MAP prog_to_section p)) (coracle n)) ∧
  (∀k. (λ(c,ps,_1).
          EVERY
            (λ(n,p,md).
               call_args p s.ptr_reg s.len_reg s.ptr2_reg s.len2_reg s.link_reg ∧
               EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) (extract_labels p) ∧ ALL_DISTINCT (extract_labels p)) ps ∧
          ALL_DISTINCT (MAP FST ps)) (coracle k)) ∧ s.link_reg ≠ s.len_reg ∧ s.link_reg ≠ s.ptr_reg ∧
  s.link_reg ≠ s.len2_reg ∧ s.link_reg ≠ s.ptr2_reg ∧ s.link_reg ∉ save_regs ∧
  domain code = set (MAP Section_num s.code) ∧ EVERY sec_labels_ok s.code ∧
  (∀k i n. k ∈ save_regs ⇒ s.io_regs n i k = NONE) ∧ (∀k n. k ∈ save_regs ⇒ s.cc_regs n k = NONE) ∧
  (∀x. x ∈ s.mem_domain ⇒ w2n x MOD (dimindex (:α) DIV 8) = 0) ∧
  (∀x. x ∈ s.shared_mem_domain ⇒ w2n x MOD (dimindex (:α) DIV 8) = 0) ∧ good_dimindex (:α) -/
theorem state_rel_make_init {α γ ffi : Type} [Nonempty γ] [Nonempty ffi] (code : spt (stackLang.prog × metadata)) (coracle : Nat → γ × List (Nat × stackLang.prog × metadata) × List (word α)) (regs : List Nat) (save_regs : Nat → Prop) (s : labSem.state α γ ffi) :
    state_rel (make_init code coracle regs save_regs s) s =
      ((∀ (n : Nat) (prog : stackLang.prog) (md : metadata),
          lookup n code = some (prog, md) →
            call_args prog (labSem.state.ptr_reg s) (labSem.state.len_reg s) (labSem.state.ptr2_reg s)
                (labSem.state.len2_reg s) (labSem.state.link_reg s) ∧
              ∃ pc,
                code_installed pc (append (Prod.fst (flatten True prog n (next_lab prog 2) [] [])))
                    (labSem.state.code s) ∧
                  loc_to_pc n 0 (labSem.state.code s) = some pc) ∧
        ¬labSem.state.failed s ∧
          (labSem.state.compile_oracle s = fun n =>
              let (c, (p, _)) := coracle n;
              (c, MAP prog_to_section p)) ∧
            (∀ (k : Nat),
                let (_, (ps, _)) := coracle k;
                EVERY
                    (fun (n, (p, _)) =>
                      call_args p (labSem.state.ptr_reg s) (labSem.state.len_reg s) (labSem.state.ptr2_reg s)
                          (labSem.state.len2_reg s) (labSem.state.link_reg s) ∧
                        EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) (stackProps.extract_labels p) ∧
                          ALL_DISTINCT (stackProps.extract_labels p))
                    ps ∧
                  ALL_DISTINCT (MAP Prod.fst ps)) ∧
              ¬labSem.state.link_reg s = labSem.state.len_reg s ∧
                ¬labSem.state.link_reg s = labSem.state.ptr_reg s ∧
                  ¬labSem.state.link_reg s = labSem.state.len2_reg s ∧
                    ¬labSem.state.link_reg s = labSem.state.ptr2_reg s ∧
                      ¬IN (labSem.state.link_reg s) save_regs ∧
                        domain code = LIST_TO_SET (MAP Section_num (labSem.state.code s)) ∧
                          EVERY sec_labels_ok (labSem.state.code s) ∧
                            (∀ (k : Nat) (i : ffiname) (n : Nat), IN k save_regs → labSem.state.io_regs s n i k = none) ∧
                              (∀ (k n : Nat), IN k save_regs → labSem.state.cc_regs s n k = none) ∧
                                (∀ (x : word α), IN x (labSem.state.mem_domain s) → w2n x % (dimindex α / 8) = 0) ∧
                                  (∀ (x : word α),
                                      IN x (labSem.state.shared_mem_domain s) → w2n x % (dimindex α / 8) = 0) ∧
                                    good_dimindex α) := by
  apply propext
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,a,b,c,d,e,f,g,h,i,j,k,l,m,_,_,o,p,_,_,_,q⟩
    exact ⟨a,d,o,p,e,f,g,h,i,b,c,j,k,l,m,q⟩
  · rintro ⟨a,d,o,p,e,f,g,h,i,b,c,j,k,l,m,q⟩
    refine ⟨fun n v => FLOOKUP_regs regs n v () s, ?_, rfl,rfl,rfl,?_,rfl,rfl,
      a,b,c,d,e,f,g,h,i,j,k,l,m,rfl,rfl,o,p,?_,?_,?_,q⟩
    · intro n v h
      cases h
    all_goals simp [make_init, K]

/- HOL4: MAP FST (stack_remove_compile aw jump off gen max_heap k InitGlobals_location (stack_alloc_compile aw c (compile code))) =
  0::1::2::gc_stub_location::MAP FST code -/
theorem MAP_FST_compile_compile (aw : arch_width) (jump : Prop) (off : Int × Int) (gen : Prop) (max_heap : Nat) (k : Nat) (c : data_to_word.config) (code : List (Nat × stackLang.prog × metadata)) :
    MAP Prod.fst
        (stack_remove.compile aw jump off gen max_heap k InitGlobals_location
          (stack_alloc.compile aw c (stack_rawcall.compile code))) =
      0 :: 1 :: 2 :: gc_stub_location :: MAP Prod.fst code := by
  simp only [stack_remove.compile, stack_alloc.compile, stack_rawcall.compile, MAP,
    stack_remove.init_stubs, stack_alloc.stubs, List.cons_append, List.nil_append,
    List.map_cons, List.map_map, List.cons.injEq, true_and]
  exact ⟨rfl, rfl⟩

/- HOL4: ∀p. 1 ≤ next_lab p 1 ∧ 2 ≤ next_lab p 2 -/
theorem next_lab_non_zero_2 (p : stackLang.prog) : 1 ≤ next_lab p 1 ∧ 2 ≤ next_lab p 2 := by
  exact ⟨(Aux.M20PartL.bound p 1 (0,0)).1,(Aux.M20PartL.bound p 2 (0,0)).1⟩

/- HOL4: MAP (λs. case s of Section n v v3 => n) (MAP prog_to_section prog) = MAP FST prog -/
theorem MAP_prog_to_section_FST_2 (prog : List (Nat × stackLang.prog × metadata)) :
    MAP
        (fun s =>
          match s with
          | .Section n _ _ => n)
        (MAP prog_to_section prog) =
      MAP Prod.fst prog := by
  simp only [MAP, List.map_map]
  rfl

/- HOL4: ∀aw a t ls. extract_labels (store_list_code aw a t ls) = [] -/
theorem extract_label_store_list_code (aw : arch_width) (a : Nat) (t : Nat) (ls : List (Int ⊕ Nat)) :
    stackProps.extract_labels (store_list_code aw a t ls) = [] := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [store_list_code, stackProps.extract_labels, ih] <;> rfl

/- HOL4: EVERY (λn. n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ gc_stub_location) (MAP FST prog) ∧
  EVERY
    (λ(n,p,md). (let labs = extract_labels p in EVERY (λ(l1,l2). l1 = n ∧ l2 ≠ 0 ∧ l2 ≠ 1) labs ∧ ALL_DISTINCT labs))
    prog ∧ ALL_DISTINCT (MAP FST prog) ⇒
  labels_ok (compile aw c c2 c3 sp offset prog) -/
theorem stack_to_lab_compile_lab_pres (prog : List (Nat × stackLang.prog × metadata)) (aw : arch_width) (c : stack_to_lab.config) (c2 : data_to_word.config) (c3 : Nat) (sp : Nat) (offset : Int × Int) :
    EVERY (fun n => ¬n = 0 ∧ ¬n = 1 ∧ ¬n = 2 ∧ ¬n = gc_stub_location) (MAP Prod.fst prog) ∧
        EVERY
            (fun (n, (p, _)) =>
              let labs := stackProps.extract_labels p;
              EVERY (fun (l1, l2) => l1 = n ∧ ¬l2 = 0 ∧ ¬l2 = 1) labs ∧ ALL_DISTINCT labs)
            prog ∧
          ALL_DISTINCT (MAP Prod.fst prog) →
      labels_ok (stack_to_lab.compile aw c c2 c3 sp offset prog) := by
  rintro ⟨fresh,valid,d⟩
  apply prog_to_section_labels_ok
  refine ⟨Aux.M20PartM.validCompiled _ _ _ _ _ _ _ _ _ valid, ?_⟩
  rw [stack_namesProof.MAP_FST_compile, MAP_FST_compile_compile]
  exact Aux.M20PartM.distinct _ d fresh

/- HOL4: full_make_init aw stack_conf data_conf max_heap sp offset
    (bitmaps:'a word list) code t save_regs data_sp coracle = (s,opt) ∧
   good_dimindex(:'a) ∧ arch_width_bits aw = dimindex (:'a) ∧
   t.code = stack_to_lab$compile aw stack_conf data_conf max_heap sp offset code ∧
   t.compile_oracle = (λn.
     let (c,p,b) = coracle n in
       (c,compile_no_stubs aw stack_conf.reg_names stack_conf.jump offset sp p)) ∧
   ¬t.failed ∧
   memory_assumption stack_conf.reg_names bitmaps data_sp t ∧
   max_stack_alloc ≤ max_heap ∧
   t.link_reg ∉ save_regs ∧ t.pc = 0 ∧
   (∀k i n. k ∈ save_regs ⇒ t.io_regs n i k = NONE) ∧
   (∀k n. k ∈ save_regs ⇒ t.cc_regs n k = NONE) ∧
   (∀x. x ∈ t.mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   (∀x. x ∈ t.shared_mem_domain ⇒ w2n x MOD (dimindex(:'a) DIV 8) = 0) ∧
   good_code sp code ∧
   (∀n. good_code sp (FST(SND(coracle n)))) ∧
   10 <= sp ∧
   EVERY (λr. (find_name stack_conf.reg_names (r+sp-2)) ∈ save_regs) [2;3;4] ∧
   find_name stack_conf.reg_names 4 = t.len2_reg ∧
   find_name stack_conf.reg_names 3 = t.ptr2_reg ∧
   find_name stack_conf.reg_names 2 = t.len_reg ∧
   find_name stack_conf.reg_names 1 = t.ptr_reg ∧
   find_name stack_conf.reg_names 0 = t.link_reg ∧
   BIJ (find_name stack_conf.reg_names) UNIV UNIV
   ⇒
   Abbrev (opt <> NONE /\ (semantics InitGlobals_location s ≠ Fail ⇒
   semantics t = semantics InitGlobals_location s)) -/
theorem full_make_init_semantics {α β γ : Type} [Nonempty β] [Nonempty γ] (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (bitmaps : List (word α)) (code : List (Nat × stackLang.prog × metadata)) (t : labSem.state α β γ) (save_regs : Nat → Prop) (data_sp : Nat) (coracle : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) (s : stackSem.state α β γ) (opt : Option (stackSem.state α β γ)) :
    full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code t save_regs data_sp coracle = (s, opt) ∧
        good_dimindex α ∧
          arch_width_bits aw = dimindex α ∧
            labSem.state.code t = stack_to_lab.compile aw stack_conf data_conf max_heap sp offset code ∧
              (labSem.state.compile_oracle t = fun n =>
                  let (c, (p, _)) := coracle n;
                  (c,
                    compile_no_stubs aw (stack_to_lab.recordtype.config.seldef.reg_names stack_conf)
                      (stack_to_lab.recordtype.config.seldef.jump stack_conf) offset sp p)) ∧
                ¬labSem.state.failed t ∧
                  memory_assumption (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) bitmaps data_sp t ∧
                    max_stack_alloc ≤ max_heap ∧
                      ¬IN (labSem.state.link_reg t) save_regs ∧
                        labSem.state.pc t = 0 ∧
                          (∀ (k : Nat) (i : ffiname) (n : Nat), IN k save_regs → labSem.state.io_regs t n i k = none) ∧
                            (∀ (k n : Nat), IN k save_regs → labSem.state.cc_regs t n k = none) ∧
                              (∀ (x : word α), IN x (labSem.state.mem_domain t) → w2n x % (dimindex α / 8) = 0) ∧
                                (∀ (x : word α), IN x (labSem.state.shared_mem_domain t) → w2n x % (dimindex α / 8) = 0) ∧
                                  good_code sp code ∧
                                    (∀ (n : Nat), good_code sp (Prod.fst (Prod.snd (coracle n)))) ∧
                                      10 ≤ sp ∧
                                        EVERY
                                            (fun r =>
                                              IN
                                                (tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf)
                                                  (r + sp - 2))
                                                save_regs)
                                            [2, 3, 4] ∧
                                          tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 4 =
                                              labSem.state.len2_reg t ∧
                                            tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 3 =
                                                labSem.state.ptr2_reg t ∧
                                              tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 2 =
                                                  labSem.state.len_reg t ∧
                                                tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 1 =
                                                    labSem.state.ptr_reg t ∧
                                                  tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 0 =
                                                      labSem.state.link_reg t ∧
                                                    BIJ
                                                      (tlookup
                                                        (stack_to_lab.recordtype.config.seldef.reg_names stack_conf))
                                                      UNIV UNIV →
      HOL.Abbrev (¬opt = none ∧
        (¬stackSem.semantics InitGlobals_location s = Fail →
          labSem.semantics t = stackSem.semantics InitGlobals_location s)) := by
  unfold HOL.Abbrev
  rintro ⟨init,gd,width,codeEq,oracleEq,failed,mem,heap,link,pc,io,cc,align,shAlign,
    good,oracleGood,hsp,save,r4,r3,r2,r1,r0,bij⟩
  letI : Nonempty α := Aux.M20PartM.widthNonempty gd
  let f := stack_to_lab.recordtype.config.seldef.reg_names stack_conf
  let j := stack_to_lab.recordtype.config.seldef.jump stack_conf
  let gen := stack_to_lab.is_gen_gc (data_to_word.recordtype.config.seldef.gc_kind data_conf)
  let ps := Aux.M20PartM.lastCode aw data_conf gen j offset max_heap sp f code
  let o := Aux.M20PartM.lastOracle aw j offset sp f coracle
  let s3 := make_init (fromAList ps) o (MAP (tlookup f) [2,3,4]) save_regs t
  have ready : Aux.M20PartM.ready sp code := good
  have readyO : ∀ n, Aux.M20PartM.ready sp (coracle n).2.1 := oracleGood
  have fresh := Aux.M20PartM.fresh sp code ready
  have dist : ALL_DISTINCT (MAP Prod.fst
      (Aux.M20PartM.secondCode aw data_conf gen j offset max_heap sp code)) := by
    unfold Aux.M20PartM.secondCode Aux.M20PartM.firstCode
    rw [MAP_FST_compile_compile]
    exact Aux.M20PartM.distinct _ ready.1 fresh
  have prop : stack_removeProof.propagate_these
      (stack_namesProof.make_init f
        (fromAList (Aux.M20PartM.secondCode aw data_conf gen j offset max_heap sp code))
        (Aux.M20PartM.secondOracle aw j offset sp coracle) s3) bitmaps data_sp := by
    obtain ⟨a,b,c,d,h2,h3,h4,ma,mb,mc,rest⟩ := mem
    have swap (x y z : word α) : word_add (word_add x y) z = word_add (word_add x z) y := by
      unfold word_add
      rw [BitVec.add_assoc, BitVec.add_comm y z, ← BitVec.add_assoc]
    rw [swap d] at mc
    exact ⟨gd,a,b,c,d,
      (Aux.M20PartM.regMap bij t.regs 2 (by simp)).trans (congrArg some h2),
      (Aux.M20PartM.regMap bij t.regs 3 (by simp)).trans (congrArg some h3),
      (Aux.M20PartM.regMap bij t.regs 4 (by simp)).trans (congrArg some h4),ma,mb,mc,rest⟩
  have ch := Aux.M20PartM.chain aw data_conf gen j offset max_heap sp f code coracle bitmaps data_sp
    s3 width ready readyO hsp heap bij save (by simp [s3,make_init,K])
      (by simp [s3,make_init,K]) (by simp [s3,make_init,K]) rfl rfl dist prop
  have eq1 := congrArg Prod.fst init
  have eq2 := congrArg Prod.snd init
  change _ = s at eq1
  change _ = opt at eq2
  rw [← eq1, ← eq2]
  refine ⟨ch.1,?_⟩
  intro hne
  have back := ch.2 hne
  refine Eq.trans ?_ back
  change t.code = MAP prog_to_section ps at codeEq
  have labs : labels_ok (MAP prog_to_section ps) :=
    stack_to_lab_compile_lab_pres code aw stack_conf data_conf max_heap sp offset
      ⟨fresh,ready.2.2.2.2,ready.1⟩
  apply flatten_semantics s3 t 0
  refine ⟨halt_assum_lemma f aw j offset gen max_heap sp InitGlobals_location
    (Aux.M20PartM.firstCode aw data_conf code),?_,?_,fun hf => hne (back.symm.trans hf)⟩
  · unfold s3
    rw [state_rel_make_init]
    refine ⟨?_,failed,oracleEq,?_,?_,?_,?_,?_,link,?_,?_,io,cc,align,shAlign,gd⟩
    · intro n p md hl
      rw [Aux.lookup_fromAList] at hl
      rw [codeEq,← r1,← r2,← r3,← r4,← r0]
      have args := Aux.M20PartM.allArgs aw data_conf gen j offset max_heap sp f _
        (Aux.M20PartM.rawReady _ _ ready)
      exact ⟨(Aux.M20PartM.everyMem ..).mp args _ (List.mem_map.mpr ⟨_,Aux.M20PartM.lookupMem hl,rfl⟩),
        code_installed_prog_to_section ps n p md ⟨labs,hl⟩⟩
    · intro n
      rw [← r1,← r2,← r3,← r4,← r0]
      exact Aux.M20PartM.stageFacts aw j offset sp f _ (readyO n)
    · rw [← r0,← r2]
      exact fun h => (by decide : (0:Nat) ≠ 2) (bij.1.2 _ _ trivial trivial h)
    · rw [← r0,← r1]
      exact fun h => (by decide : (0:Nat) ≠ 1) (bij.1.2 _ _ trivial trivial h)
    · rw [← r0,← r4]
      exact fun h => (by decide : (0:Nat) ≠ 4) (bij.1.2 _ _ trivial trivial h)
    · rw [← r0,← r3]
      exact fun h => (by decide : (0:Nat) ≠ 3) (bij.1.2 _ _ trivial trivial h)
    · rw [codeEq, MAP_prog_to_section_Section_num, Aux.M20PartM.domains]
    · rw [codeEq]
      exact (labels_ok_imp _ labs).1
  · rw [codeEq,pc]
    exact Aux.M20PartM.startPC aw gen j offset max_heap sp f _

/- HOL4: full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code t save_regs data_sp coracle = (s,opt) ∧
  good_dimindex (:α) ∧ arch_width_bits aw = dimindex (:α) ∧
  t.code = compile aw stack_conf data_conf max_heap sp offset code ∧
  t.compile_oracle =
  (λn. (let (c,p,b) = coracle n in (c,compile_no_stubs aw stack_conf.reg_names stack_conf.jump offset sp p))) ∧
  ¬t.failed ∧ memory_assumption stack_conf.reg_names bitmaps data_sp t ∧ max_stack_alloc ≤ max_heap ∧
  t.link_reg ∉ save_regs ∧ t.pc = 0 ∧ (∀k i n. k ∈ save_regs ⇒ t.io_regs n i k = NONE) ∧
  (∀k n. k ∈ save_regs ⇒ t.cc_regs n k = NONE) ∧ (∀x. x ∈ t.mem_domain ⇒ w2n x MOD (dimindex (:α) DIV 8) = 0) ∧
  (∀x. x ∈ t.shared_mem_domain ⇒ w2n x MOD (dimindex (:α) DIV 8) = 0) ∧ good_code sp code ∧
  (∀n. good_code sp (FST (SND (coracle n)))) ∧ 10 ≤ sp ∧
  EVERY (λr. find_name stack_conf.reg_names (r + sp − 2) ∈ save_regs) [2; 3; 4] ∧
  find_name stack_conf.reg_names 4 = t.len2_reg ∧ find_name stack_conf.reg_names 3 = t.ptr2_reg ∧
  find_name stack_conf.reg_names 2 = t.len_reg ∧ find_name stack_conf.reg_names 1 = t.ptr_reg ∧
  find_name stack_conf.reg_names 0 = t.link_reg ∧ find_name stack_conf.reg_names PERMUTES 𝕌(:num) ⇒
  opt ≠ NONE ∧ (semantics InitGlobals_location s ≠ Fail ⇒ semantics t = semantics InitGlobals_location s) -/
theorem full_make_init_semantics_2 {α β γ : Type} [Nonempty β] [Nonempty γ] (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (bitmaps : List (word α)) (code : List (Nat × stackLang.prog × metadata)) (t : labSem.state α β γ) (save_regs : Nat → Prop) (data_sp : Nat) (coracle : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) (s : stackSem.state α β γ) (opt : Option (stackSem.state α β γ)) :
    full_make_init aw stack_conf data_conf max_heap sp offset bitmaps code t save_regs data_sp coracle = (s, opt) ∧
        good_dimindex α ∧
          arch_width_bits aw = dimindex α ∧
            labSem.state.code t = stack_to_lab.compile aw stack_conf data_conf max_heap sp offset code ∧
              (labSem.state.compile_oracle t = fun n =>
                  let (c, (p, _)) := coracle n;
                  (c,
                    compile_no_stubs aw (stack_to_lab.recordtype.config.seldef.reg_names stack_conf)
                      (stack_to_lab.recordtype.config.seldef.jump stack_conf) offset sp p)) ∧
                ¬labSem.state.failed t ∧
                  memory_assumption (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) bitmaps data_sp t ∧
                    max_stack_alloc ≤ max_heap ∧
                      ¬IN (labSem.state.link_reg t) save_regs ∧
                        labSem.state.pc t = 0 ∧
                          (∀ (k : Nat) (i : ffiname) (n : Nat), IN k save_regs → labSem.state.io_regs t n i k = none) ∧
                            (∀ (k n : Nat), IN k save_regs → labSem.state.cc_regs t n k = none) ∧
                              (∀ (x : word α), IN x (labSem.state.mem_domain t) → w2n x % (dimindex α / 8) = 0) ∧
                                (∀ (x : word α), IN x (labSem.state.shared_mem_domain t) → w2n x % (dimindex α / 8) = 0) ∧
                                  good_code sp code ∧
                                    (∀ (n : Nat), good_code sp (Prod.fst (Prod.snd (coracle n)))) ∧
                                      10 ≤ sp ∧
                                        EVERY
                                            (fun r =>
                                              IN
                                                (tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf)
                                                  (r + sp - 2))
                                                save_regs)
                                            [2, 3, 4] ∧
                                          tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 4 =
                                              labSem.state.len2_reg t ∧
                                            tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 3 =
                                                labSem.state.ptr2_reg t ∧
                                              tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 2 =
                                                  labSem.state.len_reg t ∧
                                                tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 1 =
                                                    labSem.state.ptr_reg t ∧
                                                  tlookup (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) 0 =
                                                      labSem.state.link_reg t ∧
                                                    BIJ
                                                      (tlookup
                                                        (stack_to_lab.recordtype.config.seldef.reg_names stack_conf))
                                                      UNIV UNIV →
      ¬opt = none ∧
        (¬stackSem.semantics InitGlobals_location s = Fail →
          labSem.semantics t = stackSem.semantics InitGlobals_location s) := by
  exact full_make_init_semantics aw stack_conf data_conf max_heap sp offset bitmaps code t save_regs data_sp coracle s opt

/- HOL4: ∀prog. EVERY sec_ends_with_label (MAP prog_to_section prog) -/
theorem EVERY_sec_ends_with_label_MAP_prog_to_section (prog : List (Nat × stackLang.prog × metadata)) :
    EVERY sec_ends_with_label (MAP prog_to_section prog) := by
  rw [Aux.M20PartM.everyMem]
  intro s hs
  obtain ⟨⟨n,p,md⟩,_,rfl⟩ := List.mem_map.mp hs
  simp only [prog_to_section, sec_ends_with_label, Aux.M20PartM.app]
  apply Aux.M20PartM.lastLabel

/- HOL4: ∀t p n m cs bs ls a b c. byte_offset_ok c 0 ∧ stack_asm_ok c p ∧ flatten t p n m cs bs = (ls,a,b) ⇒ EVERY (line_ok_pre c) (append ls) -/
theorem flatten_line_ok_pre (t : Prop) (p : stackLang.prog) (n : Nat) (m : Nat) (cs : List Nat) (bs : List Nat) (ls : app_list line) (a : Prop) (b : Nat) (c : asm_config) :
    int_offset_ok (asm_config.byte_offset c) (int_of_num 0) ∧ stack_asm_ok c p ∧ flatten t p n m cs bs = (ls, a, b) →
      EVERY (line_ok_pre c) (append ls) := by
  rintro ⟨_,hp,he⟩
  have h := Aux.M20PartM.lineOK t p n m cs bs c hp
  rw [he] at h
  exact h

/- HOL4: byte_offset_ok c 0 ∧ EVERY (λ(n,p,md). stack_asm_ok c p) prog ⇒ all_enc_ok_pre c (MAP prog_to_section prog) -/
theorem compile_all_enc_ok_pre (c : asm_config) (prog : List (Nat × stackLang.prog × metadata)) :
    int_offset_ok (asm_config.byte_offset c) (int_of_num 0) ∧ EVERY (fun (_, (p, _)) => stack_asm_ok c p) prog →
      EVERY (sec_ok_pre c) (MAP prog_to_section prog) := by
  rintro ⟨hb,h⟩
  rw [Aux.M20PartM.everyMem]
  intro s hs
  obtain ⟨⟨n,p,md⟩,hm,rfl⟩ := List.mem_map.mp hs
  simp only [prog_to_section, sec_ok_pre, Aux.M20PartM.app, Aux.M20PartM.appList,
    Aux.M20PartM.everyApp, EVERY, line_ok_pre, and_true]
  exact Aux.M20PartM.lineOK _ _ _ _ _ _ _ ((Aux.M20PartM.everyMem _ _).mp h _ hm)

/- HOL4: EVERY (λ(n,p,md). stack_asm_name c p) prog ∧ EVERY (λ(n,p,md). stack_asm_remove c p) prog ∧
  names_ok c1.reg_names c.reg_count c.avoid_regs ∧ fixed_names c1.reg_names c ∧ addr_offset_ok c 0 ∧
  good_dimindex (:α) ∧ arch_width_bits aw = dimindex (:α) ∧ isa_bits c = dimindex (:α) ∧ byte_offset_ok c 0 ∧
  (∀n. n ≤ max_stack_alloc ⇒ c.valid_imm (INL Sub) (&(n * arch_bytes aw)) ∧ c.valid_imm (INL Add) (&(n * arch_bytes aw))) ∧
  c.valid_imm (INL Add) 1 ∧ c.valid_imm (INL Sub) 1 ∧ c.valid_imm (INL Add) 4 ∧ c.valid_imm (INL Add) 8 ∧
  (∀s. addr_offset_ok c (store_offset aw s)) ∧ reg_name 10 c ∧ reg_name (sp + 2) c ∧ reg_name (sp + 1) c ∧
  reg_name sp c ∧ conf_ok (arch_width_bits aw) c2 ∧ sp ≠ 0 ⇒
  all_enc_ok_pre c (compile aw c1 c2 c3 sp c.addr_offset prog) -/
theorem stack_to_lab_compile_all_enc_ok {α : Type} (c : asm_config) (prog : List (Nat × stackLang.prog × metadata)) (c1 : stack_to_lab.config) (aw : arch_width) (sp : Nat) (c2 : data_to_word.config) (c3 : Nat) :
    EVERY (fun (_, (p, _)) => stack_asm_name c p) prog ∧
        EVERY (fun (_, (p, _)) => stack_asm_remove c p) prog ∧
          names_ok (stack_to_lab.recordtype.config.seldef.reg_names c1) (asm_config.reg_count c)
              (asm_config.avoid_regs c) ∧
            fixed_names (stack_to_lab.recordtype.config.seldef.reg_names c1) c ∧
              int_offset_ok (asm_config.addr_offset c) (int_of_num 0) ∧
                good_dimindex α ∧
                  arch_width_bits aw = dimindex α ∧
                    arch_width_bits (arch_wordsize (asm_config.ISA c)) = dimindex α ∧
                      int_offset_ok (asm_config.byte_offset c) (int_of_num 0) ∧
                        (∀ (n : Nat),
                            n ≤ max_stack_alloc →
                              asm_config.valid_imm c (Sum.inl asm.Sub) (int_of_num (n * arch_bytes aw)) ∧
                                asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num (n * arch_bytes aw))) ∧
                          asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num 1) ∧
                            asm_config.valid_imm c (Sum.inl asm.Sub) (int_of_num 1) ∧
                              asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num 4) ∧
                                asm_config.valid_imm c (Sum.inl asm.Add) (int_of_num 8) ∧
                                  (∀ (s : store_name), int_offset_ok (asm_config.addr_offset c) (store_offset aw s)) ∧
                                    reg_name 10 c ∧
                                      reg_name (sp + 2) c ∧
                                        reg_name (sp + 1) c ∧ reg_name sp c ∧ conf_ok (arch_width_bits aw) c2 ∧ ¬sp = 0 →
      EVERY (sec_ok_pre c) (stack_to_lab.compile aw c1 c2 c3 sp (asm_config.addr_offset c) prog) := by
  rintro ⟨hn,hr,names,fixed,addr,gd,width,isa,byte,imm,add1,sub1,add4,add8,store,
    r10,r2,r1,r0,conf,sp0⟩
  have raw := stack_rawcallProof.stack_alloc_stack_asm_convs c prog
  have alloc := stack_allocProof.stack_alloc_stack_asm_convs (α := α) c (stack_rawcall.compile prog) aw c2
    ⟨raw.1.symm ▸ hn, raw.2.symm ▸ hr, conf,addr,r10,gd,width,isa,add8,add4,add1,sub1⟩
  apply compile_all_enc_ok_pre
  refine ⟨byte, stack_namesProof.stack_names_stack_asm_ok _ _ _ ⟨?_, names,fixed⟩⟩
  apply stack_removeProof.stack_remove_stack_asm_name (α := α)
  exact ⟨alloc.1,alloc.2,addr,gd,width,isa,imm,add4,add8,store,Nat.lt_trans (by decide : 7 < 10) r10,r2,r1,r0,sp0⟩

/- HOL4: max_heap = 2 * max_heap_limit (dimindex (:α)) c1 − 1 ∧
  (fmis,xxx) = full_make_init aw stack_conf c1 max_heap sp offset bitmaps code s save_regs data_sp coracle ⇒
  init_store_ok c1 (fmis.store \\ Handler) fmis.memory fmis.mdomain fmis.code_buffer fmis.data_buffer -/
theorem IMP_init_store_ok {α β γ : Type} [Nonempty β] [Nonempty γ] (max_heap : Nat) (c1 : data_to_word.config) (fmis : stackSem.state α β γ) (xxx : Option (stackSem.state α β γ)) (aw : arch_width) (stack_conf : stack_to_lab.config) (sp : Nat) (offset : Int × Int) (bitmaps : List (word α)) (code : List (Nat × stackLang.prog × metadata)) (s : labSem.state α β γ) (save_regs : Nat → Prop) (data_sp : Nat) (coracle : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) :
    max_heap = 2 * max_heap_limit (dimindex α) c1 - 1 ∧
        (fmis, xxx) = full_make_init aw stack_conf c1 max_heap sp offset bitmaps code s save_regs data_sp coracle →
      init_store_ok c1 (fdomsub (stackSem.state.store fmis) Handler) (stackSem.state.memory fmis)
        (stackSem.state.mdomain fmis) (stackSem.state.code_buffer fmis) (stackSem.state.data_buffer fmis) := by
  rintro ⟨hh,he⟩
  simp only [full_make_init, Prod.mk.injEq] at he
  rw [he.1]
  exact Aux.M20PartM.anyStore _ _ _ _ _ _ _ _ _ _ c1 hh

theorem IMP_init_state_ok {α β γ : Type} [Nonempty β] [Nonempty γ] (kkk : Nat) (bitmaps : List (word α)) (t : List (word α)) (ac : asm_config) (word_oracle : Nat → (Nat × β) × List (Nat × Nat × wordLang.prog × metadata)) (stack_oracle : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) (aw : arch_width) (scc : stack_to_lab.config) (dc : data_to_word.config) (max_heap : Nat) (stk : Nat) (stoff : Int × Int) (p6 : List (Nat × stackLang.prog × metadata)) (lab_st : labSem.state α β γ) (save_regs : Nat → Prop) (data_sp : Nat) (fmis : stackSem.state α β γ) (xxx : stackSem.state α β γ) :
    4 < kkk ∧
        bitmaps = n2w 4 :: t ∧
          good_dimindex α ∧
            arch_width_bits (arch_wordsize (asm_config.ISA ac)) = dimindex α ∧
              (∀ (n : Nat),
                  let ((bm0, _), progs) := word_oracle n;
                  EVERY
                      (post_alloc_conventions (arch_width_bits (arch_wordsize (asm_config.ISA ac))) kkk ∘
                        Prod.fst ∘ Prod.snd ∘ Prod.snd)
                      progs ∧
                    EVERY (flat_exp_conventions ∘ Prod.fst ∘ Prod.snd ∘ Prod.snd) progs ∧
                      EVERY ((fun y => ¬raise_stub_location = y) ∘ Prod.fst) progs ∧
                        EVERY ((fun y => ¬store_consts_stub_location = y) ∘ Prod.fst) progs ∧
                          (n = 0 → bm0 = LENGTH bitmaps)) ∧
                (stack_oracle = fun n =>
                    let ((bm0, cfg), progs) := word_oracle n;
                    let (progs, (_, bm)) := compile_word_to_stack ac (decide False) kkk progs (app_list.Nil, bm0);
                    (cfg, progs, MAP n2w (append (Prod.fst bm)))) ∧
                  full_make_init aw scc dc max_heap stk stoff bitmaps p6 lab_st save_regs data_sp stack_oracle =
                    (fmis, some xxx) →
      init_state_ok ac kkk fmis word_oracle := by
  rintro ⟨hk,hb,gd,hw,hwc,hso,he⟩
  simp only [full_make_init, Prod.mk.injEq] at he
  rw [← he.1]
  exact Aux.M20PartM.stateOK _ _ _ _ _ _ _ _ _ _ _ xxx dc p6 kkk t ac word_oracle
    stack_oracle he.2 hk hb gd hw hwc hso

/- HOL4: full_make_init aw stack_conf (dconf with <|has_fp_ops := b1; has_fp_tern := b2|>) mheap sp offset bitmaps code s
    save_regs dsp cor = full_make_init aw stack_conf dconf mheap sp offset bitmaps code s save_regs dsp cor -/
theorem full_make_init_has_fp_ops {α β γ : Type} [Nonempty β] [Nonempty γ] (aw : arch_width) (stack_conf : stack_to_lab.config) (b1 : Prop) (b2 : Prop) (dconf : data_to_word.config) (mheap : Nat) (sp : Nat) (offset : Int × Int) (bitmaps : List (word α)) (code : List (Nat × stackLang.prog × metadata)) (s : labSem.state α β γ) (save_regs : Nat → Prop) (dsp : Nat) (cor : Nat → β × List (Nat × stackLang.prog × metadata) × List (word α)) :
    full_make_init aw stack_conf
        (data_to_word.recordtype.config.seldef.has_fp_ops_fupd (K b1)
          (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (K b2) dconf))
        mheap sp offset bitmaps code s save_regs dsp cor =
      full_make_init aw stack_conf dconf mheap sp offset bitmaps code s save_regs dsp cor := by
  unfold full_make_init
  rw [stack_allocProof.compile_has_fp_ops]
  have h : @word_gcFunctions.word_gc_fun α
      (data_to_word.recordtype.config.seldef.has_fp_ops_fupd (K b1)
        (data_to_word.recordtype.config.seldef.has_fp_tern_fupd (K b2) dconf)) =
      word_gcFunctions.word_gc_fun dconf :=
    word_gcFunctions.word_gc_fun_has_fp_ops dconf b1 b2
  simp only [stack_allocProof.make_init, h]
  rfl

/- HOL4: ∀t p n m cs bs.
    (let
       pp = set (append (FST (flatten t p n m cs bs)))
     in
       BIGUNION (IMAGE line_get_labels pp) ⊆
       (n,0) INSERT (n,if t ∧ ∃p1 p2. p = Seq p1 p2 then 1 else 0) INSERT
       set (MAP (λl. (n,l)) (cs ++ bs)) ∪ IMAGE (λn2. (n,n2)) (BIGUNION (IMAGE line_get_code_labels pp)) ∪ complex_get_code_labels p) -/
theorem complex_flatten_labels (t : Prop) (p : stackLang.prog) (n : Nat) (m : Nat) (cs : List Nat) (bs : List Nat) :
    let pp := LIST_TO_SET (append (Prod.fst (flatten t p n m cs bs)));
    SUBSET (BIGUNION (IMAGE line_get_labels pp))
      (INSERT (n, 0)
        (INSERT (n, if t ∧ ∃ p1 p2, p = stackLang.Seq p1 p2 then 1 else 0)
          (UNION
            (UNION (LIST_TO_SET (MAP (fun l => (n, l)) (APPEND cs bs)))
              (IMAGE (fun n2 => (n, n2)) (BIGUNION (IMAGE line_get_code_labels pp))))
            (complex_get_code_labels p)))) := by
  dsimp only
  intro x hx
  rcases Aux.M20PartM.bound x n True t p m cs bs (.inl trivial) hx with h | ⟨h,k⟩ | h | h
  · exact .inl h
  · exact .inr (.inr (.inl (.inl (List.mem_map.mpr ⟨x.2,List.mem_append.mpr k,Prod.ext h.symm rfl⟩))))
  · exact .inr (.inr (.inl (.inr h)))
  · right; right; right
    suffices ∀ q, Aux.M20PartM.used True q x → complex_get_code_labels q x from this p h
    intro q
    induction q using Aux.M20PartM.progInd
    all_goals try cases ‹Nat ⊕ Nat›
    all_goals simp [Aux.M20PartM.used, complex_get_code_labels, UNION, INSERT, EMPTY] <;> grind only

/- HOL4: ∀t m n p cs bs l x y.
    flatten t m n p cs bs = (l,x,y) ∧ EVERY (sec_label_ok n) (append l) ⇒
    BIGUNION (IMAGE line_get_labels (set (append l))) ⊆ set (MAP (λl. (n,l)) (cs ++ bs)) ∪ sec_get_code_labels (Section n (append l) md) ∪ get_code_labels m -/
theorem flatten_labels (md : metadata) (t : Prop) (m : stackLang.prog) (n : Nat) (p : Nat) (cs : List Nat) (bs : List Nat) (l : app_list line) (x : Prop) (y : Nat) :
    flatten t m n p cs bs = (l, x, y) ∧ EVERY (sec_label_ok n) (append l) →
      SUBSET (BIGUNION (IMAGE line_get_labels (LIST_TO_SET (append l))))
        (UNION
          (UNION (LIST_TO_SET (MAP (fun l => (n, l)) (APPEND cs bs))) (sec_get_code_labels (Section n (append l) md)))
          (stackProps.get_code_labels m)) := by
  rintro ⟨he,ok⟩ z hz
  have h := Aux.M20PartM.bound z n False t m p cs bs
  rw [he] at h
  rcases h (.inr ok) hz with h | ⟨h,k⟩ | h | h
  · exact .inl (.inr (.inl h))
  · exact .inl (.inl (List.mem_map.mpr ⟨z.2,List.mem_append.mpr k,Prod.ext h.symm rfl⟩))
  · exact .inl (.inr (.inr h))
  · exact .inr (Aux.M20PartM.usedStrict _ _ h)

/- HOL4: ∀p. EVERY sec_labels_ok (MAP prog_to_section p) ⇒
      get_labels (MAP prog_to_section p) ⊆
      get_code_labels (MAP prog_to_section p) ∪ BIGUNION (IMAGE get_code_labels (set (MAP (FST ∘ SND) p))) -/
theorem get_labels_MAP_prog_to_section_SUBSET_code_labels_lemma (p : List (Nat × stackLang.prog × metadata)) :
    EVERY sec_labels_ok (MAP prog_to_section p) →
      SUBSET (labProps.get_labels (MAP prog_to_section p))
        (UNION (labProps.get_code_labels (MAP prog_to_section p))
          (BIGUNION (IMAGE stackProps.get_code_labels (LIST_TO_SET (MAP (Prod.fst ∘ Prod.snd) p))))) := by
  intro ok x hx
  obtain ⟨s,hs,hx⟩ := (Aux.M20PartM.occurrences _ _ _).mp hx
  have ho := (Aux.M20PartM.everyMem _ _).mp ok s hs
  obtain ⟨⟨n,q,md⟩,hm,rfl⟩ := List.mem_map.mp hs
  simp only [prog_to_section, sec_labels_ok, Aux.M20PartM.app, Aux.M20PartM.everyApp] at ho
  simp only [prog_to_section, sec_get_labels, Aux.M20PartM.app, Aux.M20PartM.appList] at hx
  have href := (Aux.M20PartM.refsApp _ _ _).mp hx
  simp only [Aux.M20PartM.refsCons, Aux.M20PartM.refsNil, line_get_labels, EMPTY, or_false] at href
  rcases flatten_labels md True q n (next_lab q 2) [] [] _ _ _ ⟨rfl,ho.1⟩ x href with (h|h) | h
  · cases h
  · left
    apply (Aux.M20PartM.occurrences _ _ _).mpr
    refine ⟨_, List.mem_map.mpr ⟨(n,q,md),hm,rfl⟩, ?_⟩
    simp only [prog_to_section, sec_get_code_labels, Aux.M20PartM.app]
    rcases h with h | h
    · exact .inl h
    · exact .inr ((Aux.M20PartM.defsApp _ _ _ _).mpr (.inl h))
  · exact .inr ⟨_,⟨q,rfl,List.mem_map.mpr ⟨(n,q,md),hm,rfl⟩⟩,h⟩

/- HOL4: ∀p. IMAGE (λn. (n,0)) (set (MAP FST p)) ⊆ get_code_labels (MAP prog_to_section p) -/
theorem prog_to_section_preserves_MAP_FST (p : List (Nat × stackLang.prog × metadata)) :
    SUBSET (IMAGE (fun n => (n, 0)) (LIST_TO_SET (MAP Prod.fst p))) (labProps.get_code_labels (MAP prog_to_section p)) := by
  rintro x ⟨k,rfl,hk⟩
  obtain ⟨⟨n,q,md⟩,hm,rfl⟩ := List.mem_map.mp hk
  apply (Aux.M20PartM.occurrences _ _ _).mpr
  refine ⟨_, List.mem_map.mpr ⟨(n,q,md),hm,rfl⟩, ?_⟩
  simp only [prog_to_section, sec_get_code_labels]
  exact .inl rfl

/- HOL4: prog_to_section (n,p,md) = pp ⇒ sec_get_labels pp ⊆ sec_get_code_labels pp ∪ complex_get_code_labels p -/
theorem prog_to_section_labels (n : Nat) (p : stackLang.prog) (md : metadata) (pp : sec) :
    prog_to_section (n, p, md) = pp →
      SUBSET (sec_get_labels pp) (UNION (sec_get_code_labels pp) (complex_get_code_labels p)) := by
  rintro rfl x hx
  simp only [prog_to_section, sec_get_labels, sec_get_code_labels, Aux.M20PartM.app, Aux.M20PartM.appList] at hx ⊢
  have hr := (Aux.M20PartM.refsApp _ _ _).mp hx
  simp only [Aux.M20PartM.refsCons, Aux.M20PartM.refsNil, line_get_labels, EMPTY, or_false] at hr
  rcases complex_flatten_labels True p n (next_lab p 2) [] [] x hr with h | h | (h|h) | h
  · exact .inl (.inl h)
  · left
    split at h
    · subst x
      simpa only [prog_to_section, sec_get_code_labels, Aux.M20PartM.app, Aux.M20PartM.appList] using Aux.M20PartM.entryOne n p md
    · exact .inl h
  · cases h
  · exact .inl (.inr ((Aux.M20PartM.defsApp _ _ _ _).mpr (.inl h)))
  · exact .inr h

/- HOL4: ∀t m n p cs bs l x y.
    flatten t m n p cs bs = (l,x,y) ⇒ stack_get_handler_labels n m ⊆ sec_get_code_labels (Section n (append l) md) -/
theorem flatten_preserves_handler_labels (md : metadata) (t : Prop) (m : stackLang.prog) (n : Nat) (p : Nat) (cs : List Nat) (bs : List Nat) (l : app_list line) (x : Prop) (y : Nat) :
    flatten t m n p cs bs = (l, x, y) →
      SUBSET (stack_get_handler_labels n m) (sec_get_code_labels (Section n (append l) md)) := by
  intro he z hz
  have h := Aux.M20PartM.handlers z n t m p cs bs hz
  rw [he] at h
  exact .inr h

/- HOL4: ∀p. BIGUNION (set (MAP (λ(n,pp,md). stack_get_handler_labels n pp) p)) ⊆ get_code_labels (MAP prog_to_section p) -/
theorem MAP_prog_to_section_preserves_handler_labels (p : List (Nat × stackLang.prog × metadata)) :
    SUBSET (BIGUNION (LIST_TO_SET (MAP (fun (n, (pp, _)) => stack_get_handler_labels n pp) p)))
      (labProps.get_code_labels (MAP prog_to_section p)) := by
  rintro x ⟨s,hs,hx⟩
  obtain ⟨⟨n,q,md⟩,hm,rfl⟩ := List.mem_map.mp hs
  apply (Aux.M20PartM.occurrences _ _ _).mpr
  refine ⟨_, List.mem_map.mpr ⟨(n,q,md),hm,rfl⟩, ?_⟩
  simp only [prog_to_section, sec_get_code_labels, Aux.M20PartM.app]
  exact .inr ((Aux.M20PartM.defsApp _ _ _ _).mpr (.inl (Aux.M20PartM.handlers _ _ _ _ _ _ _ hx)))

/- HOL4: IMAGE (λn. (n,1)) (set (MAP FST p)) ⊆ get_code_labels (MAP prog_to_section p) -/
theorem one_prog_section (p : List (Nat × stackLang.prog × metadata)) :
    SUBSET (IMAGE (fun n => (n, 1)) (LIST_TO_SET (MAP Prod.fst p))) (labProps.get_code_labels (MAP prog_to_section p)) := by
  rintro x ⟨k,rfl,hk⟩
  obtain ⟨⟨n,q,md⟩,hm,rfl⟩ := List.mem_map.mp hk
  apply (Aux.M20PartM.occurrences _ _ _).mpr
  refine ⟨_, List.mem_map.mpr ⟨(n,q,md),hm,rfl⟩, ?_⟩
  exact Aux.M20PartM.entryOne _ _ _

/- HOL4: ∀p. EVERY sec_labels_ok (MAP prog_to_section p) ∧ stack_good_code_labels p elabs ⇒
      get_labels (MAP prog_to_section p) ⊆
      get_code_labels (MAP prog_to_section p) ∪ IMAGE (λn. (n,0)) elabs ∪ IMAGE (λn. (n,1)) elabs -/
theorem get_labels_MAP_prog_to_section_SUBSET_code_labels (elabs : Nat → Prop) (p : List (Nat × stackLang.prog × metadata)) :
    EVERY sec_labels_ok (MAP prog_to_section p) ∧ stack_good_code_labels p elabs →
      SUBSET (labProps.get_labels (MAP prog_to_section p))
        (UNION (UNION (labProps.get_code_labels (MAP prog_to_section p)) (IMAGE (fun n => (n, 0)) elabs))
          (IMAGE (fun n => (n, 1)) elabs)) := by
  rintro ⟨ok,good⟩ x hx
  rcases get_labels_MAP_prog_to_section_SUBSET_code_labels_lemma p ok x hx with h | h
  · exact .inl (.inl h)
  rcases good x h with h|h|h|h|h
  · exact .inl (.inl (MAP_prog_to_section_preserves_handler_labels p _ h))
  · exact .inl (.inl (prog_to_section_preserves_MAP_FST p _ h))
  · exact .inl (.inr h)
  · exact .inl (.inl (one_prog_section p _ h))
  · exact .inr h

/- HOL4: ∀f p. complex_get_code_labels (comp f p) = complex_get_code_labels p -/
theorem get_code_labels_comp (f : spt Nat) (p : stackLang.prog) :
    complex_get_code_labels (stack_names.comp f p) = complex_get_code_labels p := by
  induction p using Aux.M20PartM.progInd
  case cShMemOp op r ad => cases ad <;> simp [stack_names.comp, complex_get_code_labels]
  all_goals
    first | cases ‹Nat ⊕ Nat› | skip
    all_goals simp_all only [stack_names.comp, stack_names.dest_find_name, complex_get_code_labels]

/- HOL4: LIST_REL (λcp p. complex_get_code_labels cp = complex_get_code_labels p) (MAP (FST ∘ SND) (compile f prog))
    (MAP (FST ∘ SND) prog) -/
theorem stack_names_get_code_labels {α β : Type} (f : spt Nat) (prog : List (α × stackLang.prog × β)) :
    LIST_REL (fun cp p => complex_get_code_labels cp = complex_get_code_labels p)
      (MAP (Prod.fst ∘ Prod.snd) (stack_names.compile f prog)) (MAP (Prod.fst ∘ Prod.snd) prog) := by
  induction prog with
  | nil => trivial
  | cons h t ih => exact ⟨get_code_labels_comp f h.2.1, ih⟩

/- HOL4: ∀aw a b c p. get_code_labels (comp aw a b c p) ⊆ (stack_err_lab,0) INSERT get_code_labels p -/
theorem get_code_labels_comp_2 (aw : arch_width) (a : Prop) (b : Int × Int) (c : Nat) (p : stackLang.prog) :
    SUBSET (stackProps.get_code_labels (stack_remove.comp aw a b c p))
      (INSERT (stack_err_lab, 0) (stackProps.get_code_labels p)) := by
  intro x hx
  exact (Aux.M20PartM.removeLabels 0 x aw a c b p).1 hx

/- HOL4: EVERY (λp. get_code_labels p ⊆ set [(1,0); (start,0)]) (MAP (FST ∘ SND) (init_stubs aw ggc mh k start)) -/
theorem init_stubs_labels (start : Nat) (aw : arch_width) (ggc : Prop) (mh : Nat) (k : Nat) :
    EVERY (fun p => SUBSET (stackProps.get_code_labels p) (LIST_TO_SET [(1, 0), (start, 0)]))
      (MAP (Prod.fst ∘ Prod.snd) (init_stubs aw ggc mh k start)) := by
  exact Aux.M20PartM.initLabels aw k start mh ggc

/- HOL4: ∀f p. get_code_labels (comp f p) = get_code_labels p -/
theorem stack_names_get_code_labels_comp (f : spt Nat) (p : stackLang.prog) :
    stackProps.get_code_labels (stack_names.comp f p) = stackProps.get_code_labels p := by
  induction p using Aux.M20PartM.progInd
  case cShMemOp op r ad => cases ad <;> simp [stack_names.comp, stackProps.get_code_labels]
  all_goals
    first | cases ‹Nat ⊕ Nat› | skip
    all_goals simp_all only [stack_names.comp, stack_names.dest_find_name, stackProps.get_code_labels]

/- HOL4: ∀f p n. stack_get_handler_labels n (comp f p) = stack_get_handler_labels n p -/
theorem stack_names_stack_get_handler_labels_comp (f : spt Nat) (p : stackLang.prog) (n : Nat) :
    stack_get_handler_labels n (stack_names.comp f p) = stack_get_handler_labels n p := by
  induction p using Aux.M20PartM.progInd
  case cShMemOp op r ad => cases ad <;> simp [stack_names.comp, stack_get_handler_labels]
  all_goals
    first | cases ‹Nat ⊕ Nat› | skip
    all_goals simp_all only [stack_names.comp, stack_names.dest_find_name, stack_get_handler_labels]

/- HOL4: UNCURRY f = (λ(p1,p2). f p1 p2) -/
theorem UNCURRY_PAIR_ETA {γ β α : Type} (f : α → β → γ) :
    (fun (x, x_1) => f x x_1) = fun (p1, p2) => f p1 p2 := by
  rfl

/- HOL4: ∀prog f. stack_good_code_labels prog elabs ⇒ stack_good_code_labels (compile f prog) elabs -/
theorem stack_names_stack_good_code_labels {α : Type} (elabs : Nat → Prop) (prog : List (Nat × stackLang.prog × α)) (f : spt Nat) :
    stack_good_code_labels prog elabs → stack_good_code_labels (stack_names.compile f prog) elabs := by
  intro h
  have hh : MAP (fun x => stack_get_handler_labels x.1 x.2.1) (stack_names.compile f prog) =
      MAP (fun x => stack_get_handler_labels x.1 x.2.1) prog := by
    simp [MAP, stack_names.compile, Function.comp_def, stack_names.prog_comp, stack_names_stack_get_handler_labels_comp]
  intro x hx
  obtain ⟨_,⟨q,rfl,hq⟩,hq'⟩ := hx
  obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hq
  obtain ⟨q',hmem,rfl⟩ := List.mem_map.mp hm
  change stackProps.get_code_labels (stack_names.comp f q'.2.1) x at hq'
  rw [stack_names_get_code_labels_comp] at hq'
  rcases h x ⟨_,⟨q'.2.1,rfl,List.mem_map.mpr ⟨q',hmem,rfl⟩⟩, hq'⟩ with ha | hb
  · left
    change BIGUNION (LIST_TO_SET (MAP (fun x => stack_get_handler_labels x.1 x.2.1)
      (stack_names.compile f prog))) x
    rw [hh]
    exact ha
  · right
    simp only [stack_names.compile, List.map_map, Function.comp_def, stack_names.prog_comp]
    exact hb

/- HOL4: ∀aw a b c p. get_code_labels (comp aw a b c p) ⊆ (stack_err_lab,0) INSERT get_code_labels p -/
theorem stack_remove_get_code_labels_comp (aw : arch_width) (a : Prop) (b : Int × Int) (c : Nat) (p : stackLang.prog) :
    SUBSET (stackProps.get_code_labels (stack_remove.comp aw a b c p))
      (INSERT (stack_err_lab, 0) (stackProps.get_code_labels p)) := by
  exact get_code_labels_comp_2 aw a b c p

/- HOL4: ∀aw a b c p m. stack_get_handler_labels m (comp aw a b c p) = stack_get_handler_labels m p -/
theorem stack_remove_stack_get_handler_labels_comp (aw : arch_width) (a : Prop) (b : Int × Int) (c : Nat) (p : stackLang.prog) (m : Nat) :
    stack_get_handler_labels m (stack_remove.comp aw a b c p) = stack_get_handler_labels m p := by
  funext x
  exact propext (Aux.M20PartM.removeLabels m x aw a c b p).2

/- HOL4: x ∈ get_code_labels (init_code aw ggc mh sp) ⇒ x = (1,0) -/
theorem stack_remove_init_code_labels (x : Nat × Nat) (aw : arch_width) (ggc : Prop) (mh : Nat) (sp : Nat) :
    IN x (stackProps.get_code_labels (init_code aw ggc mh sp)) → x = (1, 0) := by
  exact Aux.M20PartN.init_labels x aw ggc mh sp

/- HOL4: ∀prog.
    MEM loc (MAP FST prog) ∧ stack_good_code_labels prog elabs ⇒
    stack_good_code_labels (compile aw jump off ggc mh sp loc prog) elabs -/
theorem stack_remove_stack_good_code_labels (loc : Nat) (elabs : Nat → Prop) (aw : arch_width) (jump : Prop) (off : Int × Int) (ggc : Prop) (mh : Nat) (sp : Nat) (prog : List (Nat × stackLang.prog × metadata)) :
    MEM loc (MAP Prod.fst prog) ∧ stack_good_code_labels prog elabs →
      stack_good_code_labels (stack_remove.compile aw jump off ggc mh sp loc prog) elabs := by
  intro h
  apply Aux.M20PartN.map_code prog (init_stubs aw ggc mh sp loc) elabs
    (fun _ => stack_remove.comp aw jump off sp) _ _ _ h.2
  · exact fun n q => stack_remove_stack_get_handler_labels_comp aw jump off sp q n
  · intro n q x hx
    rcases stack_remove_get_code_labels_comp aw jump off sp q x hx with rfl | r
    · right
      exact .inr ⟨.inl rfl, .inl (by simp [init_stubs, stack_err_lab])⟩
    · exact .inl r
  · intro e he x hx
    have hl := h.1
    simp only [init_stubs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [stackProps.get_code_labels, UNION, INSERT, EMPTY, or_false] at hx
      rcases hx with hi | rfl
      · rw [stack_remove_init_code_labels x aw ggc mh sp hi]
        exact .inr ⟨.inl rfl, .inl (by simp [init_stubs])⟩
      · right
        rw [List.map_append, Aux.M20PartN.keys]
        exact ⟨.inl rfl, .inl (List.mem_append_right _ hl)⟩
    all_goals simp [stack_remove.halt_inst, stackLang.const_inst, stackProps.get_code_labels,
      UNION, EMPTY] at hx

/- HOL4: ∀prog.
    stack_err_lab ∈ elabs ∧ stack_good_code_labels prog elabs ⇒
    stack_good_code_labels (MAP (prog_comp aw jump offset sp) prog) elabs -/
theorem stack_remove_stack_good_code_labels_incr {α : Type} (elabs : Nat → Prop) (aw : arch_width) (jump : Prop) (offset : Int × Int) (sp : Nat) (prog : List (Nat × stackLang.prog × α)) :
    IN stack_err_lab elabs ∧ stack_good_code_labels prog elabs →
      stack_good_code_labels (MAP (stack_remove.prog_comp aw jump offset sp) prog) elabs := by
  intro h
  apply Aux.M20PartN.map_code prog [] elabs (fun _ => stack_remove.comp aw jump offset sp)
    _ _ (by simp) h.2
  · exact fun n q => stack_remove_stack_get_handler_labels_comp aw jump offset sp q n
  · intro n q x hx
    rcases stack_remove_get_code_labels_comp aw jump offset sp q x hx with rfl | r
    · exact .inr (.inr ⟨.inl rfl, .inr h.1⟩)
    · exact .inl r

/- HOL4: ∀n m p pp mm. get_code_labels (FST (comp n m p)) ⊆ (gc_stub_location,0) INSERT get_code_labels p -/
theorem stack_alloc_get_code_labels_comp {β α : Type} (n : Nat) (m : Nat) (p : stackLang.prog) (pp : α) (mm : β) :
    SUBSET (stackProps.get_code_labels (Prod.fst (stack_alloc.comp n m p)))
      (INSERT (gc_stub_location, 0) (stackProps.get_code_labels p)) := by
  fun_induction stack_alloc.comp n m p
  case case4 m dest h =>
    cases h <;> simp only [SUBSET, stackProps.get_code_labels, UNION, INSERT, EMPTY] <;> grind
  all_goals simp only [SUBSET, stackProps.get_code_labels, UNION, INSERT, EMPTY] at * <;> grind

/- HOL4: ∀n m p pp mm. stack_get_handler_labels i (FST (comp n m p)) = stack_get_handler_labels i p -/
theorem stack_alloc_stack_get_handler_labels_comp {β α : Type} (i : Nat) (n : Nat) (m : Nat) (p : stackLang.prog) (pp : α) (mm : β) :
    stack_get_handler_labels i (Prod.fst (stack_alloc.comp n m p)) = stack_get_handler_labels i p := by
  fun_induction stack_alloc.comp n m p <;> simp_all only [stack_get_handler_labels]
  all_goals funext x <;> simp [UNION, EMPTY]

/- HOL4: get_code_labels (word_gc_code aw c) = ∅ -/
theorem stack_alloc_init_code_labels (aw : arch_width) (c : data_to_word.config) :
    stackProps.get_code_labels (word_gc_code aw c) = EMPTY := by
  exact (Aux.M20PartN.plain_spec _ (Aux.M20PartN.gc_plain aw c)).1

/- HOL4: ∀prog c. stack_good_code_labels prog elabs ⇒ stack_good_code_labels (compile aw c prog) elabs -/
theorem stack_alloc_stack_good_code_labels (elabs : Nat → Prop) (aw : arch_width) (prog : List (Nat × stackLang.prog × metadata)) (c : data_to_word.config) :
    stack_good_code_labels prog elabs → stack_good_code_labels (stack_alloc.compile aw c prog) elabs := by
  intro h
  apply Aux.M20PartN.map_code prog (stack_alloc.stubs aw c) elabs
    (fun n q => (stack_alloc.comp n (next_lab q 2) q).1) _ _ _ h
  · exact fun n q => stack_alloc_stack_get_handler_labels_comp n n _ q () ()
  · intro n q x hx
    rcases stack_alloc_get_code_labels_comp n (next_lab q 2) q () () x hx with rfl | r
    · exact .inr (.inr ⟨.inl rfl, .inl (by simp [stack_alloc.stubs])⟩)
    · exact .inl r
  · intro e he x hx
    simp [stack_alloc.stubs] at he
    subst e
    simp [stackProps.get_code_labels, stack_alloc_init_code_labels, UNION, EMPTY] at hx

/- HOL4: ∀prog.
    gc_stub_location ∈ elabs ∧ stack_good_code_labels prog elabs ⇒ stack_good_code_labels (MAP prog_comp prog) elabs -/
theorem stack_alloc_stack_good_code_labels_incr {α : Type} (elabs : Nat → Prop) (prog : List (Nat × stackLang.prog × α)) :
    IN gc_stub_location elabs ∧ stack_good_code_labels prog elabs →
      stack_good_code_labels (MAP stack_alloc.prog_comp prog) elabs := by
  intro h
  apply Aux.M20PartN.map_code prog [] elabs
    (fun n q => (stack_alloc.comp n (next_lab q 2) q).1) _ _ (by simp) h.2
  · exact fun n q => stack_alloc_stack_get_handler_labels_comp n n _ q () ()
  · intro n q x hx
    rcases stack_alloc_get_code_labels_comp n (next_lab q 2) q () () x hx with rfl | r
    · exact .inr (.inr ⟨.inl rfl, .inr h.1⟩)
    · exact .inl r

/- HOL4: ∀i q p_1 p_2.
    ((p_1,p_2) ∈ get_code_labels (comp i q) ⇒
     ∃k. (p_1,k) ∈ get_code_labels q ∧ (p_2 ≠ k ⇒ p_2 = 1 ∧ k = 0 ∧ p_1 ∈ domain i)) ∧
    ((p_1,p_2) ∈ get_code_labels (comp_top i q) ⇒
     ∃k. (p_1,k) ∈ get_code_labels q ∧ (p_2 ≠ k ⇒ p_2 = 1 ∧ k = 0 ∧ p_1 ∈ domain i)) -/
theorem IN_get_code_labels_comp_top_lemma (i : spt Nat) (q : stackLang.prog) (p_1 : Nat) (p_2 : Nat) :
    (IN (p_1, p_2) (stackProps.get_code_labels (stack_rawcall.comp i q)) →
        ∃ k, IN (p_1, k) (stackProps.get_code_labels q) ∧ (¬p_2 = k → p_2 = 1 ∧ k = 0 ∧ IN p_1 (domain i))) ∧
      (IN (p_1, p_2) (stackProps.get_code_labels (comp_top i q)) →
        ∃ k, IN (p_1, k) (stackProps.get_code_labels q) ∧ (¬p_2 = k → p_2 = 1 ∧ k = 0 ∧ IN p_1 (domain i))) := by
  exact ⟨fun h => Aux.M20PartN.unshift i p_1 p_2 q (Aux.M20PartN.comp_refs i p_1 p_2 q h),
    fun h => Aux.M20PartN.unshift i p_1 p_2 q (Aux.M20PartN.top_refs i p_1 p_2 q h)⟩

/- HOL4: ∀prog f p_1. p_1 ∈ domain (collect_info prog f) ⇒ MEM p_1 (MAP FST prog) ∨ p_1 ∈ domain f -/
theorem IN_domain_collect_info {α : Type} (prog : List (Nat × stackLang.prog × α)) (f : spt Nat) (p_1 : Nat) :
    IN p_1 (domain (collect_info prog f)) → MEM p_1 (MAP Prod.fst prog) ∨ IN p_1 (domain f) := by
  induction prog generalizing f with
  | nil => exact fun h => Or.inr h
  | cons a xs ih =>
    rcases a with ⟨n,b,md⟩
    rw [collect_info]
    intro h
    rcases ih _ h with hm | hd
    · exact Or.inl (List.mem_cons_of_mem _ hm)
    cases e : stack_rawcall.seq_stack_alloc b with
    | none => rw [e] at hd; exact Or.inr hd
    | some k =>
      rw [e] at hd
      by_cases he : p_1 = n
      · exact Or.inl (List.mem_cons.mpr (.inl he))
      · right
        obtain ⟨v,hv⟩ := (Aux.domain_iff _ _).mp hd
        rw [Aux.lookup_insert, if_neg he] at hv
        exact (Aux.domain_iff _ _).mpr ⟨v,hv⟩

/- HOL4: (p_1,p_2) ∈ get_code_labels (comp_top (collect_info prog LN) q) ⇒
  ∃k. (p_1,k) ∈ get_code_labels q ∧ (p_2 ≠ k ⇒ p_2 = 1 ∧ k = 0 ∧ MEM p_1 (MAP FST prog)) -/
theorem IN_get_code_labels_comp_top {α : Type} (p_1 : Nat) (p_2 : Nat) (prog : List (Nat × stackLang.prog × α)) (q : stackLang.prog) :
    IN (p_1, p_2) (stackProps.get_code_labels (comp_top (collect_info prog LN) q)) →
      ∃ k,
        IN (p_1, k) (stackProps.get_code_labels q) ∧
          (¬p_2 = k → p_2 = 1 ∧ k = 0 ∧ MEM p_1 (MAP Prod.fst prog)) := by
  intro h
  obtain ⟨k,hk,hne⟩ := (IN_get_code_labels_comp_top_lemma _ q p_1 p_2).2 h
  refine ⟨k, hk, fun ne => ?_⟩
  obtain ⟨h1,h0,hd⟩ := hne ne
  exact ⟨h1, h0, (IN_domain_collect_info prog LN p_1 hd).resolve_right (by
    simp [IN, domain, EMPTY])⟩

/- HOL4: stack_good_code_labels prog elabs ⇒ stack_good_code_labels (compile prog) elabs -/
theorem stack_rawcall_stack_good_code_labels {α : Type} (prog : List (Nat × stackLang.prog × α)) (elabs : Nat → Prop) :
    stack_good_code_labels prog elabs → stack_good_code_labels (stack_rawcall.compile prog) elabs := by
  intro h
  apply Aux.M20PartN.map_code prog [] elabs (fun _ => comp_top (collect_info prog LN))
    (fun n q => Aux.M20PartN.top_handlers _ n q) _ (by simp) h
  rintro n q ⟨a,b⟩ hx
  obtain ⟨k,hk,hn⟩ := IN_get_code_labels_comp_top a b prog q hx
  by_cases eq : b = k
  · subst b
    exact .inl hk
  · obtain ⟨h1,_,hm⟩ := hn eq
    right
    right
    rw [List.nil_append, Aux.M20PartN.keys]
    exact ⟨.inr h1, .inl hm⟩

/- HOL4: compile aw stack_conf data_conf max_heap sp offset prog = prog' ∧ MEM InitGlobals_location (MAP FST prog) ∧
  stack_good_code_labels prog elabs ∧ EVERY sec_labels_ok prog' ⇒
  get_labels prog' ⊆ get_code_labels prog' ∪ IMAGE (λn. (n,0)) elabs ∪ IMAGE (λn. (n,1)) elabs -/
theorem stack_to_lab_stack_good_code_labels (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (prog : List (Nat × stackLang.prog × metadata)) (prog' : List sec) (elabs : Nat → Prop) :
    stack_to_lab.compile aw stack_conf data_conf max_heap sp offset prog = prog' ∧
        MEM InitGlobals_location (MAP Prod.fst prog) ∧
          stack_good_code_labels prog elabs ∧ EVERY sec_labels_ok prog' →
      SUBSET (labProps.get_labels prog')
        (UNION (UNION (labProps.get_code_labels prog') (IMAGE (fun n => (n, 0)) elabs)) (IMAGE (fun n => (n, 1)) elabs)) := by
  rintro ⟨rfl, hm, hp, hs⟩
  unfold stack_to_lab.compile at hs ⊢
  dsimp only at hs ⊢
  apply get_labels_MAP_prog_to_section_SUBSET_code_labels
  refine ⟨hs, stack_names_stack_good_code_labels _ _ _ ?_⟩
  apply stack_remove_stack_good_code_labels
  refine ⟨?_, stack_alloc_stack_good_code_labels _ _ _ _ (stack_rawcall_stack_good_code_labels _ _ hp)⟩
  rw [stack_alloc.compile, MAP, List.map_append]
  apply List.mem_append_right
  change InitGlobals_location ∈
    (((prog.map (Aux.M20PartN.body (fun _ => comp_top (collect_info prog LN)))).map
      (Aux.M20PartN.body (fun n q => (stack_alloc.comp n (next_lab q 2) q).1))).map Prod.fst)
  rwa [Aux.M20PartN.keys, Aux.M20PartN.keys]

/- HOL4: stack_err_lab ∈ elabs ∧ gc_stub_location ∈ elabs ∧ compile_no_stubs aw f jump offset sp prog = prog' ∧
  stack_good_code_labels prog elabs ∧ EVERY sec_labels_ok prog' ⇒
  get_labels prog' ⊆ get_code_labels prog' ∪ IMAGE (λn. (n,0)) elabs ∪ IMAGE (λn. (n,1)) elabs -/
theorem stack_to_lab_stack_good_code_labels_incr (elabs : Nat → Prop) (aw : arch_width) (f : spt Nat) (jump : Prop) (offset : Int × Int) (sp : Nat) (prog : List (Nat × stackLang.prog × metadata)) (prog' : List sec) :
    IN stack_err_lab elabs ∧
        IN gc_stub_location elabs ∧
          compile_no_stubs aw f jump offset sp prog = prog' ∧
            stack_good_code_labels prog elabs ∧ EVERY sec_labels_ok prog' →
      SUBSET (labProps.get_labels prog')
        (UNION (UNION (labProps.get_code_labels prog') (IMAGE (fun n => (n, 0)) elabs)) (IMAGE (fun n => (n, 1)) elabs)) := by
  rintro ⟨herr, hgc, rfl, hp, hs⟩
  apply get_labels_MAP_prog_to_section_SUBSET_code_labels
  exact ⟨hs, stack_names_stack_good_code_labels _ _ f
    (stack_remove_stack_good_code_labels_incr _ aw jump offset sp _
      ⟨herr, stack_alloc_stack_good_code_labels_incr _ _ ⟨hgc, hp⟩⟩)⟩

/- HOL4: ∀p. EVERY sec_labels_ok (MAP prog_to_section p) ∧ stack_good_handler_labels p ⇒
      restrict_nonzero (get_labels (MAP prog_to_section p)) ⊆ get_code_labels (MAP prog_to_section p) -/
theorem nonzero_get_labels_MAP_prog_to_section_SUBSET_code_labels (p : List (Nat × stackLang.prog × metadata)) :
    EVERY sec_labels_ok (MAP prog_to_section p) ∧ stack_good_handler_labels p →
      SUBSET (restrict_nonzero (labProps.get_labels (MAP prog_to_section p)))
        (labProps.get_code_labels (MAP prog_to_section p)) := by
  rintro ⟨hs,hp⟩ x hx
  rcases get_labels_MAP_prog_to_section_SUBSET_code_labels_lemma p hs x hx.1 with h | h
  · exact h
  rcases hp x ⟨h, hx.2⟩ with hh | he
  · exact MAP_prog_to_section_preserves_handler_labels p x hh
  · exact one_prog_section p x he

/- HOL4: ∀prog f. stack_good_handler_labels prog ⇒ stack_good_handler_labels (compile f prog) -/
theorem stack_names_stack_good_handler_labels {α : Type} (prog : List (Nat × stackLang.prog × α)) (f : spt Nat) :
    stack_good_handler_labels prog → stack_good_handler_labels (stack_names.compile f prog) := by
  apply Aux.M20PartN.map_handler prog (fun _ => stack_names.comp f)
  · exact fun n q => stack_names_stack_get_handler_labels_comp f q n
  · intro n q x hx _
    rw [stack_names_get_code_labels_comp] at hx
    exact .inl hx

/- HOL4: restrict_nonzero (A ∪ B) = restrict_nonzero A ∪ restrict_nonzero B -/
theorem restrict_nonzero_union (A : Nat × Nat → Prop) (B : Nat × Nat → Prop) :
    restrict_nonzero (UNION A B) = UNION (restrict_nonzero A) (restrict_nonzero B) := by
  funext x
  apply propext
  exact or_and_right

/- HOL4: x ∈ restrict_nonzero s ⇔ x ∈ s ∧ SND x ≠ 0 -/
theorem restrict_nonzero_IN (x : Nat × Nat) (s : Nat × Nat → Prop) :
    IN x (restrict_nonzero s) = (IN x s ∧ ¬Prod.snd x = 0) := by
  rfl

/- HOL4: stack_good_handler_labels xs ∧ stack_good_handler_labels ys ⇒ stack_good_handler_labels (xs ++ ys) -/
theorem stack_good_handler_labels_append {α : Type} (xs : List (Nat × stackLang.prog × α)) (ys : List (Nat × stackLang.prog × α)) :
    stack_good_handler_labels xs ∧ stack_good_handler_labels ys → stack_good_handler_labels (APPEND xs ys) := by
  rintro ⟨hx,hy⟩
  apply (Aux.M20PartN.handler_iff _).mpr
  intro e he x hr hn
  rcases List.mem_append.mp he with h | h
  · exact Aux.M20PartN.handled_mono (fun _ hm => List.mem_append_left _ hm) x
      ((Aux.M20PartN.handler_iff xs).mp hx e h x hr hn)
  · exact Aux.M20PartN.handled_mono (fun _ hm => List.mem_append_right _ hm) x
      ((Aux.M20PartN.handler_iff ys).mp hy e h x hr hn)

/- HOL4: ∀prog. stack_good_handler_labels prog ⇒ stack_good_handler_labels (MAP (prog_comp aw jump offset sp) prog) -/
theorem stack_remove_stack_good_handler_labels_incr {α : Type} (aw : arch_width) (jump : Prop) (offset : Int × Int) (sp : Nat) (prog : List (Nat × stackLang.prog × α)) :
    stack_good_handler_labels prog → stack_good_handler_labels (MAP (stack_remove.prog_comp aw jump offset sp) prog) := by
  apply Aux.M20PartN.map_handler prog (fun _ => stack_remove.comp aw jump offset sp)
  · exact fun n q => stack_remove_stack_get_handler_labels_comp aw jump offset sp q n
  · intro n q x hx hn
    rcases stack_remove_get_code_labels_comp aw jump offset sp q x hx with rfl | r
    · exact (hn rfl).elim
    · exact .inl r

/- HOL4: ∀prog. stack_good_handler_labels prog ⇒ stack_good_handler_labels (compile aw jump off ggc mh sp loc prog) -/
theorem stack_remove_stack_good_handler_labels (aw : arch_width) (jump : Prop) (off : Int × Int) (ggc : Prop) (mh : Nat) (sp : Nat) (loc : Nat) (prog : List (Nat × stackLang.prog × metadata)) :
    stack_good_handler_labels prog → stack_good_handler_labels (stack_remove.compile aw jump off ggc mh sp loc prog) := by
  intro h
  apply stack_good_handler_labels_append
  refine ⟨?_, stack_remove_stack_good_handler_labels_incr aw jump off sp prog h⟩
  apply (Aux.M20PartN.handler_iff _).mpr
  intro e he x hx hn
  simp only [init_stubs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · simp only [stackProps.get_code_labels, UNION, INSERT, EMPTY, or_false] at hx
    rcases hx with hi | rfl
    · rw [stack_remove_init_code_labels x aw ggc mh sp hi] at hn
      exact (hn rfl).elim
    · exact (hn rfl).elim
  all_goals simp [stack_remove.halt_inst, stackLang.const_inst, stackProps.get_code_labels,
    UNION, EMPTY] at hx

/- HOL4: ∀prog. stack_good_handler_labels prog ⇒ stack_good_handler_labels (MAP prog_comp prog) -/
theorem stack_alloc_stack_good_handler_labels_incr {α : Type} (prog : List (Nat × stackLang.prog × α)) :
    stack_good_handler_labels prog → stack_good_handler_labels (MAP stack_alloc.prog_comp prog) := by
  apply Aux.M20PartN.map_handler prog (fun n q => (stack_alloc.comp n (next_lab q 2) q).1)
  · exact fun n q => stack_alloc_stack_get_handler_labels_comp n n _ q () ()
  · intro n q x hx hn
    rcases stack_alloc_get_code_labels_comp n (next_lab q 2) q () () x hx with rfl | r
    · exact (hn rfl).elim
    · exact .inl r

/- HOL4: ∀prog c. stack_good_handler_labels prog ⇒ stack_good_handler_labels (compile aw c prog) -/
theorem stack_alloc_stack_good_handler_labels (aw : arch_width) (prog : List (Nat × stackLang.prog × metadata)) (c : data_to_word.config) :
    stack_good_handler_labels prog → stack_good_handler_labels (stack_alloc.compile aw c prog) := by
  intro h
  apply stack_good_handler_labels_append
  refine ⟨?_, stack_alloc_stack_good_handler_labels_incr prog h⟩
  apply (Aux.M20PartN.handler_iff _).mpr
  intro e he x hx _
  simp [stack_alloc.stubs] at he
  subst e
  simp [stackProps.get_code_labels, stack_alloc_init_code_labels, UNION, EMPTY] at hx

/- HOL4: stack_good_handler_labels prog ⇒ stack_good_handler_labels (compile prog) -/
theorem stack_rawcall_stack_good_handler_labels {α : Type} (prog : List (Nat × stackLang.prog × α)) :
    stack_good_handler_labels prog → stack_good_handler_labels (stack_rawcall.compile prog) := by
  apply Aux.M20PartN.map_handler prog (fun _ => comp_top (collect_info prog LN))
    (fun n q => Aux.M20PartN.top_handlers _ n q)
  rintro n q ⟨a,b⟩ hx _
  obtain ⟨k,hk,hn⟩ := IN_get_code_labels_comp_top a b prog q hx
  by_cases eq : b = k
  · subst b
    exact .inl hk
  · obtain ⟨h1,_,hm⟩ := hn eq
    exact .inr (.inr ⟨h1, hm⟩)

/- HOL4: compile aw stack_conf data_conf max_heap sp offset prog = prog' ∧ stack_good_handler_labels prog ∧
  EVERY sec_labels_ok prog' ⇒
  restrict_nonzero (get_labels prog') ⊆ get_code_labels prog' -/
theorem stack_to_lab_stack_good_handler_labels (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (prog : List (Nat × stackLang.prog × metadata)) (prog' : List sec) :
    stack_to_lab.compile aw stack_conf data_conf max_heap sp offset prog = prog' ∧
        stack_good_handler_labels prog ∧ EVERY sec_labels_ok prog' →
      SUBSET (restrict_nonzero (labProps.get_labels prog')) (labProps.get_code_labels prog') := by
  rintro ⟨rfl, hp, hs⟩
  unfold stack_to_lab.compile at hs ⊢
  dsimp only at hs ⊢
  apply nonzero_get_labels_MAP_prog_to_section_SUBSET_code_labels
  exact ⟨hs, stack_names_stack_good_handler_labels _ _
    (stack_remove_stack_good_handler_labels _ _ _ _ _ _ _ _
      (stack_alloc_stack_good_handler_labels _ _ _ (stack_rawcall_stack_good_handler_labels _ hp)))⟩

/- HOL4: compile_no_stubs aw f jump offset sp prog = prog' ∧ stack_good_handler_labels prog ∧ EVERY sec_labels_ok prog' ⇒
  restrict_nonzero (get_labels prog') ⊆ get_code_labels prog' -/
theorem stack_to_lab_stack_good_handler_labels_incr (aw : arch_width) (f : spt Nat) (jump : Prop) (offset : Int × Int) (sp : Nat) (prog : List (Nat × stackLang.prog × metadata)) (prog' : List sec) :
    compile_no_stubs aw f jump offset sp prog = prog' ∧ stack_good_handler_labels prog ∧ EVERY sec_labels_ok prog' →
      SUBSET (restrict_nonzero (labProps.get_labels prog')) (labProps.get_code_labels prog') := by
  rintro ⟨rfl, hp, hs⟩
  apply nonzero_get_labels_MAP_prog_to_section_SUBSET_code_labels
  exact ⟨hs, stack_names_stack_good_handler_labels _ f
    (stack_remove_stack_good_handler_labels_incr aw jump offset sp _
      (stack_alloc_stack_good_handler_labels_incr prog hp))⟩

/- HOL4: ∀i p. no_shmemop p ⇒ no_shmemop (comp i p) -/
theorem stack_rawcall_comp_no_shmemop (i : spt Nat) (p : stackLang.prog) :
    no_shmemop p → no_shmemop (stack_rawcall.comp i p) := by
  fun_induction stack_rawcall.comp i p <;> try exact id
  all_goals simp only [no_shmemop, stack_rawcall.comp_seq]
  all_goals (repeat' split) <;> (try simp only [no_shmemop]) <;> grind

/- HOL4: ∀p. no_shmemop p ⇒ no_shmemop (comp_top i p) -/
theorem stack_rawcall_comp_top_no_shmemop (i : spt Nat) (p : stackLang.prog) :
    no_shmemop p → no_shmemop (comp_top i p) := by
  cases p <;> try exact stack_rawcall_comp_no_shmemop i _
  simp only [comp_top, no_shmemop]
  exact fun h => ⟨stack_rawcall_comp_no_shmemop i _ h.1, stack_rawcall_comp_no_shmemop i _ h.2⟩

/- HOL4: ∀prog. EVERY (λ(a,p,md). no_shmemop p) prog ⇒ EVERY (λ(a,p,md). no_shmemop p) (compile prog) -/
theorem stack_rawcall_compile_no_shmemop {α : Type} (prog : List (Nat × stackLang.prog × α)) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog → EVERY (fun (_, (p, _)) => no_shmemop p) (stack_rawcall.compile prog) := by
  unfold stack_rawcall.compile
  generalize collect_info prog LN = i
  induction prog with
  | nil => exact id
  | cons a xs ih =>
    rcases a with ⟨n,p,md⟩
    exact fun h => ⟨stack_rawcall_comp_top_no_shmemop i p h.1, ih h.2⟩

/- HOL4: ∀n m p. no_shmemop p ⇒ no_shmemop (FST (comp n m p)) -/
theorem stack_alloc_comp_no_shmemop (n : Nat) (m : Nat) (p : stackLang.prog) :
    no_shmemop p → no_shmemop (Prod.fst (stack_alloc.comp n m p)) := by
  fun_induction stack_alloc.comp n m p <;>
    simp only [no_shmemop] <;> grind

/- HOL4: ∀prog. EVERY (λ(a,p,md). no_shmemop p) prog ⇒ EVERY (λ(a,p,md). no_shmemop p) (MAP prog_comp prog) -/
theorem stack_alloc_prog_comp_no_shmemop {α : Type} (prog : List (Nat × stackLang.prog × α)) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog →
      EVERY (fun (_, (p, _)) => no_shmemop p) (MAP stack_alloc.prog_comp prog) := by
  induction prog with
  | nil => exact id
  | cons a xs ih =>
    rcases a with ⟨n,p,md⟩
    exact fun h => ⟨stack_alloc_comp_no_shmemop n (next_lab p 2) p h.1, ih h.2⟩

/- HOL4: EVERY (λ(a,p,md). no_shmemop p) prog ⇒ EVERY (λ(a,p,md). no_shmemop p) (compile aw data prog) -/
theorem stack_alloc_compile_no_shmemop (prog : List (Nat × stackLang.prog × metadata)) (aw : arch_width) (data : data_to_word.config) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog →
      EVERY (fun (_, (p, _)) => no_shmemop p) (stack_alloc.compile aw data prog) := by
  intro h
  exact ⟨⟨(Aux.M20PartN.plain_spec _ (Aux.M20PartN.gc_plain aw data)).2, trivial⟩,
    stack_alloc_prog_comp_no_shmemop prog h⟩

/- HOL4: ∀aw k n. no_shmemop (upshift aw k n) -/
theorem upshift_no_shmemop (aw : arch_width) (k : Nat) (n : Nat) : no_shmemop (upshift aw k n) := by
  fun_induction upshift aw k n <;> simp [no_shmemop, *]

/- HOL4: ∀aw k n. no_shmemop (downshift aw k n) -/
theorem downshift_no_shmemop (aw : arch_width) (k : Nat) (n : Nat) : no_shmemop (downshift aw k n) := by
  fun_induction downshift aw k n <;> simp [no_shmemop, *]

/- HOL4: ∀aw k n. no_shmemop (stack_free aw k n) -/
theorem stack_free_no_shmemop (aw : arch_width) (k : Nat) (n : Nat) : no_shmemop (stack_free aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_free]
    split
    · trivial
    by_cases h : n ≤ max_stack_alloc
    · simp [h, no_shmemop, stack_remove.single_stack_free]
    · have recOk := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      simp [h, no_shmemop, stack_remove.single_stack_free, recOk]

/- HOL4: ∀aw jump k n. no_shmemop (stack_alloc aw jump k n) -/
theorem stack_alloc_no_shmemop (aw : arch_width) (jump : Prop) (k : Nat) (n : Nat) :
    no_shmemop (stack_alloc aw jump k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_alloc]
    split
    · trivial
    by_cases h : n ≤ max_stack_alloc
    · by_cases hj : jump <;> simp [h, no_shmemop, stack_remove.single_stack_alloc, stack_remove.halt_inst, stackLang.const_inst, hj]
    · have recOk := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      by_cases hj : jump <;> simp [h, no_shmemop, stack_remove.single_stack_alloc, stack_remove.halt_inst, stackLang.const_inst, hj] at recOk ⊢ <;> exact recOk

/- HOL4: ∀aw jump off k p. no_shmemop p ⇒ no_shmemop (comp aw jump off k p) -/
theorem stack_remove_comp_no_shmemop (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (p : stackLang.prog) :
    no_shmemop p → no_shmemop (stack_remove.comp aw jump off k p) := by
  induction p using Aux.M20PartO.progInduction
  case get i s => cases s <;> intro <;> trivial
  case set s i => cases s <;> intro <;> trivial
  case sa => intro; exact stack_alloc_no_shmemop _ _ _ _
  case sf => intro; exact stack_free_no_shmemop _ _ _
  case ss =>
    intro
    rw [stack_remove.comp]
    split
    · trivial
    · exact ⟨(Aux.M20PartO.shifts _ _ _).1, trivial, (Aux.M20PartO.shifts _ _ _).2⟩
  case sl =>
    intro
    rw [stack_remove.comp]
    split
    · trivial
    · exact ⟨trivial, (Aux.M20PartO.shifts _ _ _).1, trivial⟩
  all_goals
    simp only [stack_remove.comp, no_shmemop] at *
    first | grind | intro; repeat' constructor

/- HOL4: ∀p. no_shmemop p ⇒ no_shmemop (FST (SND (prog_comp aw jump off k (n,p,md)))) -/
theorem stack_remove_prog_comp_no_shmemop {α β : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (n : β) (md : α) (p : stackLang.prog) :
    no_shmemop p → no_shmemop (Prod.fst (Prod.snd (stack_remove.prog_comp aw jump off k (n, p, md)))) := by
  exact stack_remove_comp_no_shmemop aw jump off k p

/- HOL4: EVERY (λ(a,p,md). no_shmemop p) prog ⇒ EVERY (λ(a,p,md). no_shmemop p) (compile aw jump offset gckind mh sp loc prog) -/
theorem stack_remove_compile_no_shmemop (prog : List (Nat × stackLang.prog × metadata)) (aw : arch_width) (jump : Prop) (offset : Int × Int) (gckind : Prop) (mh : Nat) (sp : Nat) (loc : Nat) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog →
      EVERY (fun (_, (p, _)) => no_shmemop p) (stack_remove.compile aw jump offset gckind mh sp loc prog) := by
  intro h
  refine ⟨⟨(Aux.M20PartO.initSafe aw gckind mh sp).2, ?_⟩, ?_, ?_, ?_⟩
  · repeat' constructor
  · repeat' constructor
  · repeat' constructor
  · induction prog with
    | nil => trivial
    | cons x xs ih =>
      rcases x with ⟨n, p, md⟩
      exact ⟨stack_remove_prog_comp_no_shmemop aw jump offset sp n md p h.1, ih h.2⟩

/- HOL4: ∀f p. no_shmemop p ⇒ no_shmemop (comp f p) -/
theorem stack_names_comp_no_shmemop (f : spt Nat) (p : stackLang.prog) :
    no_shmemop p → no_shmemop (stack_names.comp f p) := by
  induction p using Aux.M20PartO.progInduction <;>
    simp only [stack_names.comp, no_shmemop] at * <;> grind

/- HOL4: ∀prog. EVERY (λ(a,p,md). no_shmemop p) prog ⇒ EVERY (λ(a,p,md). no_shmemop p) (MAP (prog_comp f) prog) -/
theorem stack_names_prog_comp_no_shmemop {α β : Type} (f : spt Nat) (prog : List (α × stackLang.prog × β)) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog →
      EVERY (fun (_, (p, _)) => no_shmemop p) (MAP (stack_names.prog_comp f) prog) := by
  induction prog with
  | nil => simp [MAP, EVERY]
  | cons x xs ih =>
    simp only [MAP, List.map_cons, EVERY, stack_names.prog_comp] at *
    exact fun h => ⟨stack_names_comp_no_shmemop f _ h.1, ih h.2⟩

/- HOL4: EVERY (λ(a,p,md). no_shmemop p) prog ⇒ EVERY (λ(a,p,md). no_shmemop p) (compile names prog) -/
theorem stack_names_compile_no_shmemop {α β : Type} (prog : List (α × stackLang.prog × β)) (names : spt Nat) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog →
      EVERY (fun (_, (p, _)) => no_shmemop p) (stack_names.compile names prog) := by
  exact stack_names_prog_comp_no_shmemop names prog

/- HOL4: ∀t p n m cs bs.
    no_shmemop p ⇒
    EVERY (λln. ∀op re a inst len. ln ≠ Asm (ShareMem op re a) inst len) (append (FST (flatten t p n m cs bs))) -/
theorem flatten_no_share_mem_inst (t : Prop) (p : stackLang.prog) (n : Nat) (m : Nat) (cs : List Nat) (bs : List Nat) :
    no_shmemop p →
      EVERY
        (fun ln =>
          ∀ (op : memop) (re : Nat) (a : addr) (inst : List (word (Fin 8))) (len : Nat),
            ¬ln = Asm (ShareMem op re a) inst len)
        (append (Prod.fst (flatten t p n m cs bs))) := by
  induction p using Aux.M20PartO.progInduction generalizing t m cs bs <;>
    simp only [flatten, no_shmemop] at *
  all_goals
    intro h
    repeat' split
    all_goals
      simp [Aux.M20PartO.everyAppend, Aux.M20PartO.everyLeaf, EVERY,
        Aux.M20PartO.jumpShare] <;> grind

/- HOL4: ∀xs.
    EVERY (λln. ∀op re a inst len. ln ≠ Asm (ShareMem op re a) inst len) xs ∧ no_share_mem_inst ls ⇒
    no_share_mem_inst (Section k xs md::ls) -/
theorem asm_fetch_aux_no_share_mem_inst_CONS (ls : List sec) (k : Nat) (md : metadata) (xs : List line) :
    EVERY
          (fun ln =>
            ∀ (op : memop) (re : Nat) (a : addr) (inst : List (word (Fin 8))) (len : Nat),
              ¬ln = Asm (ShareMem op re a) inst len)
          xs ∧
        no_share_mem_inst ls →
      no_share_mem_inst (Section k xs md :: ls) := by
  rintro ⟨hx, ht⟩ pos op r a bytes len he
  have tail : ∀ i ln, asm_fetch_aux i ls = some ln →
      ∀ op r a bytes len, ln ≠ Asm (ShareMem op r a) bytes len := by
    rintro i ln h op r a bytes len rfl
    exact ht i op r a bytes len h
  exact Aux.M20PartO.fetchCons _ ls k md xs hx tail pos _ he op r a bytes len rfl

/- HOL4: ∀prog. EVERY (λ(a,p,md). no_shmemop p) prog ⇒ no_share_mem_inst (MAP prog_to_section prog) -/
theorem prog_to_section_no_share_mem_inst (prog : List (Nat × stackLang.prog × metadata)) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog → no_share_mem_inst (MAP prog_to_section prog) := by
  induction prog with
  | nil => simp [MAP, labProps.no_share_mem_inst, asm_fetch_aux]
  | cons x xs ih =>
    rcases x with ⟨n, p, md⟩
    intro h
    simp only [MAP, List.map_cons, prog_to_section]
    apply asm_fetch_aux_no_share_mem_inst_CONS
    refine ⟨?_, ih h.2⟩
    rw [Aux.M20PartO.everyAppend]
    exact ⟨flatten_no_share_mem_inst True p n _ [] [] h.1, by simp [Aux.M20PartO.everyLeaf, EVERY]⟩

/- HOL4: ∀prog prog'.
    EVERY (λ(a,p,md). no_shmemop p) prog ∧ compile aw stack_conf data_conf max_heap sp offset prog = prog' ⇒
    no_share_mem_inst prog' -/
theorem compile_no_share_mem_inst (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (prog : List (Nat × stackLang.prog × metadata)) (prog' : List sec) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog ∧
        stack_to_lab.compile aw stack_conf data_conf max_heap sp offset prog = prog' →
      no_share_mem_inst prog' := by
  rintro ⟨h, rfl⟩
  apply prog_to_section_no_share_mem_inst
  apply stack_names_compile_no_shmemop
  apply stack_remove_compile_no_shmemop
  exact Aux.M20PartO.allocCompileSafe _ _ _ (Aux.M20PartO.rawCompileSafe prog h)

/- HOL4: EVERY (λ(a,p,md). no_shmemop p) prog ⇒ EVERY (λ(a,p,md). no_shmemop p) (MAP (prog_comp aw jump offset sp) prog) -/
theorem stack_remove_prog_comp_no_shmemop_MAP {α β : Type} (prog : List (α × stackLang.prog × β)) (aw : arch_width) (jump : Prop) (offset : Int × Int) (sp : Nat) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog →
      EVERY (fun (_, (p, _)) => no_shmemop p) (MAP (stack_remove.prog_comp aw jump offset sp) prog) := by
  induction prog with
  | nil => intro; trivial
  | cons x xs ih =>
    rcases x with ⟨n, p, md⟩
    intro h
    exact ⟨stack_remove_prog_comp_no_shmemop aw jump offset sp n md p h.1, ih h.2⟩

/- HOL4: EVERY (λ(a,p,md). no_shmemop p) prog ∧ compile_no_stubs aw f jump offset sp prog = prog' ⇒ no_share_mem_inst prog' -/
theorem compile_no_stubs_no_share_mem_inst (prog : List (Nat × stackLang.prog × metadata)) (aw : arch_width) (f : spt Nat) (jump : Prop) (offset : Int × Int) (sp : Nat) (prog' : List sec) :
    EVERY (fun (_, (p, _)) => no_shmemop p) prog ∧ compile_no_stubs aw f jump offset sp prog = prog' →
      no_share_mem_inst prog' := by
  rintro ⟨h, rfl⟩
  apply prog_to_section_no_share_mem_inst
  apply stack_names_compile_no_shmemop
  apply stack_remove_prog_comp_no_shmemop_MAP
  exact Aux.M20PartO.allocMapSafe prog h

/- HOL4: ∀i p. no_install p ⇒ no_install (comp i p) -/
theorem stack_rawcall_comp_no_install (i : spt Nat) (p : stackLang.prog) :
    stackProps.no_install p → stackProps.no_install (stack_rawcall.comp i p) := by
  induction p using Aux.M20PartO.progInduction <;>
    simp only [stack_rawcall.comp, stackProps.no_install] at *
  case seq =>
    unfold stack_rawcall.comp_seq
    split
    · split
      · simp only [stackProps.no_install]; grind
      · split
        · intro; trivial
        · split <;> intro <;> repeat' constructor
    · simp only [stackProps.no_install]; grind
  all_goals grind

/- HOL4: ∀p. no_install p ⇒ no_install (comp_top i p) -/
theorem stack_rawcall_comp_top_no_install (i : spt Nat) (p : stackLang.prog) :
    stackProps.no_install p → stackProps.no_install (comp_top i p) := by
  cases p <;> simp only [comp_top] <;> try exact stack_rawcall_comp_no_install i _
  all_goals exact fun h => ⟨stack_rawcall_comp_no_install i _ h.1, stack_rawcall_comp_no_install i _ h.2⟩

/- HOL4: ∀prog. EVERY (λ(a,p,md). no_install p) prog ⇒ EVERY (λ(a,p,md). no_install p) (compile prog) -/
theorem stack_rawcall_compile_no_install {α : Type} (prog : List (Nat × stackLang.prog × α)) :
    EVERY (fun (_, (p, _)) => stackProps.no_install p) prog →
      EVERY (fun (_, (p, _)) => stackProps.no_install p) (stack_rawcall.compile prog) := by
  unfold stack_rawcall.compile
  generalize collect_info prog _ = i
  induction prog with
  | nil => simp [EVERY]
  | cons x xs ih =>
    rcases x with ⟨n, p, md⟩
    simp only [List.map_cons, EVERY] at *
    exact fun h => ⟨stack_rawcall_comp_top_no_install i p h.1, ih h.2⟩

/- HOL4: ∀n m p. no_install p ⇒ no_install (FST (comp n m p)) -/
theorem stack_alloc_comp_no_install (n : Nat) (m : Nat) (p : stackLang.prog) :
    stackProps.no_install p → stackProps.no_install (Prod.fst (stack_alloc.comp n m p)) := by
  induction p using Aux.M20PartO.progInduction generalizing m
  case store a b c => cases c <;> simp [stack_alloc.comp, stackProps.no_install]
  all_goals simp only [stack_alloc.comp, stackProps.no_install] at * <;> grind

/- HOL4: ∀prog. EVERY (λ(a,p,md). no_install p) prog ⇒ EVERY (λ(a,p,md). no_install p) (MAP prog_comp prog) -/
theorem stack_alloc_prog_comp_no_install {α : Type} (prog : List (Nat × stackLang.prog × α)) :
    EVERY (fun (_, (p, _)) => stackProps.no_install p) prog →
      EVERY (fun (_, (p, _)) => stackProps.no_install p) (MAP stack_alloc.prog_comp prog) := by
  induction prog with
  | nil => simp [MAP, EVERY]
  | cons x xs ih =>
    rcases x with ⟨n, p, md⟩
    simp only [MAP, List.map_cons, EVERY, stack_alloc.prog_comp] at *
    exact fun h => ⟨stack_alloc_comp_no_install n _ p h.1, ih h.2⟩

/- HOL4: EVERY (λ(a,p,md). no_install p) prog ⇒ EVERY (λ(a,p,md). no_install p) (compile aw data prog) -/
theorem stack_alloc_compile_no_install (prog : List (Nat × stackLang.prog × metadata)) (aw : arch_width) (data : data_to_word.config) :
    EVERY (fun (_, (p, _)) => stackProps.no_install p) prog →
      EVERY (fun (_, (p, _)) => stackProps.no_install p) (stack_alloc.compile aw data prog) := by
  intro h
  exact ⟨⟨(Aux.M20PartO.gcSafe aw data).1, trivial⟩, stack_alloc_prog_comp_no_install prog h⟩

/- HOL4: ∀aw k n. no_install (upshift aw k n) -/
theorem upshift_no_install (aw : arch_width) (k : Nat) (n : Nat) : stackProps.no_install (upshift aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [upshift]
    by_cases h : n ≤ max_stack_alloc
    · simp [h, stackProps.no_install]
    · have recOk := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      simp [h, stackProps.no_install, recOk]

/- HOL4: ∀aw k n. no_install (downshift aw k n) -/
theorem downshift_no_install (aw : arch_width) (k : Nat) (n : Nat) :
    stackProps.no_install (downshift aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [downshift]
    by_cases h : n ≤ max_stack_alloc
    · simp [h, stackProps.no_install]
    · have recOk := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      simp [h, stackProps.no_install, recOk]

/- HOL4: ∀aw k n. no_install (stack_free aw k n) -/
theorem stack_free_no_install (aw : arch_width) (k : Nat) (n : Nat) :
    stackProps.no_install (stack_free aw k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_free]
    split
    · trivial
    by_cases h : n ≤ max_stack_alloc
    · simp [h, stackProps.no_install, stack_remove.single_stack_free]
    · have recOk := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      simp [h, stackProps.no_install, stack_remove.single_stack_free, recOk]

/- HOL4: ∀aw jump k n. no_install (stack_alloc aw jump k n) -/
theorem stack_alloc_no_install (aw : arch_width) (jump : Prop) (k : Nat) (n : Nat) :
    stackProps.no_install (stack_alloc aw jump k n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stack_alloc]
    split
    · trivial
    by_cases h : n ≤ max_stack_alloc
    · by_cases hj : jump <;> simp [h, stackProps.no_install, stack_remove.single_stack_alloc, stack_remove.halt_inst, stackLang.const_inst, hj]
    · have recOk := ih (n - max_stack_alloc) (by unfold max_stack_alloc at *; omega)
      by_cases hj : jump <;> simp [h, stackProps.no_install, stack_remove.single_stack_alloc, stack_remove.halt_inst, stackLang.const_inst, hj] at recOk ⊢ <;> exact recOk

/- HOL4: ∀aw jump off k p. no_install p ⇒ no_install (comp aw jump off k p) -/
theorem stack_remove_comp_no_install (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (p : stackLang.prog) :
    stackProps.no_install p → stackProps.no_install (stack_remove.comp aw jump off k p) := by
  induction p using Aux.M20PartO.progInduction
  case get i s => cases s <;> intro <;> trivial
  case set s i => cases s <;> intro <;> trivial
  case sa => intro; exact stack_alloc_no_install _ _ _ _
  case sf => intro; exact stack_free_no_install _ _ _
  case ss =>
    intro
    rw [stack_remove.comp]
    split
    · trivial
    · exact ⟨upshift_no_install _ _ _, trivial, downshift_no_install _ _ _⟩
  case sl =>
    intro
    rw [stack_remove.comp]
    split
    · trivial
    · exact ⟨trivial, upshift_no_install _ _ _, trivial⟩
  all_goals
    simp only [stack_remove.comp, stackProps.no_install] at *
    first | grind | intro; repeat' constructor

/- HOL4: ∀p. no_install p ⇒ no_install (FST (SND (prog_comp aw jump off k (n,p,md)))) -/
theorem stack_remove_prog_comp_no_install {α β : Type} (aw : arch_width) (jump : Prop) (off : Int × Int) (k : Nat) (n : β) (md : α) (p : stackLang.prog) :
    stackProps.no_install p →
      stackProps.no_install (Prod.fst (Prod.snd (stack_remove.prog_comp aw jump off k (n, p, md)))) := by
  exact stack_remove_comp_no_install aw jump off k p

/- HOL4: EVERY (λ(a,p,md). no_install p) prog ⇒ EVERY (λ(a,p,md). no_install p) (compile aw jump offset gckind mh sp loc prog) -/
theorem stack_remove_compile_no_install (prog : List (Nat × stackLang.prog × metadata)) (aw : arch_width) (jump : Prop) (offset : Int × Int) (gckind : Prop) (mh : Nat) (sp : Nat) (loc : Nat) :
    EVERY (fun (_, (p, _)) => stackProps.no_install p) prog →
      EVERY (fun (_, (p, _)) => stackProps.no_install p) (stack_remove.compile aw jump offset gckind mh sp loc prog) := by
  intro h
  refine ⟨⟨(Aux.M20PartO.initSafe aw gckind mh sp).1, ?_⟩, ?_, ?_, ?_⟩
  · repeat' constructor
  · repeat' constructor
  · repeat' constructor
  · induction prog with
    | nil => trivial
    | cons x xs ih =>
      rcases x with ⟨n, p, md⟩
      exact ⟨stack_remove_prog_comp_no_install aw jump offset sp n md p h.1, ih h.2⟩

/- HOL4: ∀f p. no_install p ⇒ no_install (comp f p) -/
theorem stack_names_comp_no_install (f : spt Nat) (p : stackLang.prog) :
    stackProps.no_install p → stackProps.no_install (stack_names.comp f p) := by
  induction p using Aux.M20PartO.progInduction <;>
    simp only [stack_names.comp, stackProps.no_install] at * <;> grind

/- HOL4: ∀prog. EVERY (λ(a,p,md). no_install p) prog ⇒ EVERY (λ(a,p,md). no_install p) (MAP (prog_comp f) prog) -/
theorem stack_names_prog_comp_no_install {α β : Type} (f : spt Nat) (prog : List (α × stackLang.prog × β)) :
    EVERY (fun (_, (p, _)) => stackProps.no_install p) prog →
      EVERY (fun (_, (p, _)) => stackProps.no_install p) (MAP (stack_names.prog_comp f) prog) := by
  induction prog with
  | nil => simp [MAP, EVERY]
  | cons x xs ih =>
    simp only [MAP, List.map_cons, EVERY, stack_names.prog_comp] at *
    exact fun h => ⟨stack_names_comp_no_install f _ h.1, ih h.2⟩

/- HOL4: EVERY (λ(a,p,md). no_install p) prog ⇒ EVERY (λ(a,p,md). no_install p) (compile names prog) -/
theorem stack_names_compile_no_install {α β : Type} (prog : List (α × stackLang.prog × β)) (names : spt Nat) :
    EVERY (fun (_, (p, _)) => stackProps.no_install p) prog →
      EVERY (fun (_, (p, _)) => stackProps.no_install p) (stack_names.compile names prog) := by
  exact stack_names_prog_comp_no_install names prog

/- HOL4: ∀t p n m cs bs.
    no_install p ⇒ EVERY (λln. ∀w bytes l. ln ≠ LabAsm Install w bytes l) (append (FST (flatten t p n m cs bs))) -/
theorem flatten_no_install (t : Prop) (p : stackLang.prog) (n : Nat) (m : Nat) (cs : List Nat) (bs : List Nat) :
    stackProps.no_install p →
      EVERY (fun ln => ∀ (w : Int) (bytes : List (word (Fin 8))) (l : Nat), ¬ln = LabAsm Install w bytes l)
        (append (Prod.fst (flatten t p n m cs bs))) := by
  induction p using Aux.M20PartO.progInduction generalizing t m cs bs <;>
    simp only [flatten, stackProps.no_install] at *
  all_goals
    intro h
    repeat' split
    all_goals
      simp [Aux.M20PartO.everyAppend, Aux.M20PartO.everyLeaf, EVERY,
        Aux.M20PartO.jumpInstall] <;> grind

/- HOL4: ∀xs. EVERY (λln. ∀w bytes l. ln ≠ LabAsm Install w bytes l) xs ∧ no_install ls ⇒ no_install (Section k xs md::ls) -/
theorem asm_fetch_aux_no_install_CONS (ls : List sec) (k : Nat) (md : metadata) (xs : List line) :
    EVERY (fun ln => ∀ (w : Int) (bytes : List (word (Fin 8))) (l : Nat), ¬ln = LabAsm Install w bytes l) xs ∧
        labProps.no_install ls →
      labProps.no_install (Section k xs md :: ls) := by
  rintro ⟨hx, ht⟩ pos w bytes len he
  have tail : ∀ i ln, asm_fetch_aux i ls = some ln →
      ∀ w bytes len, ln ≠ LabAsm Install w bytes len := by
    rintro i ln h w bytes len rfl
    exact ht i w bytes len h
  exact Aux.M20PartO.fetchCons _ ls k md xs hx tail pos _ he w bytes len rfl

/- HOL4: ∀prog. EVERY (λ(a,p,md). no_install p) prog ⇒ no_install (MAP prog_to_section prog) -/
theorem prog_to_section_no_install (prog : List (Nat × stackLang.prog × metadata)) :
    EVERY (fun (_, (p, _)) => stackProps.no_install p) prog → labProps.no_install (MAP prog_to_section prog) := by
  induction prog with
  | nil => simp [MAP, labProps.no_install, asm_fetch_aux]
  | cons x xs ih =>
    rcases x with ⟨n, p, md⟩
    intro h
    simp only [MAP, List.map_cons, prog_to_section]
    apply asm_fetch_aux_no_install_CONS
    refine ⟨?_, ih h.2⟩
    rw [Aux.M20PartO.everyAppend]
    exact ⟨flatten_no_install True p n _ [] [] h.1, by simp [Aux.M20PartO.everyLeaf, EVERY]⟩

/- HOL4: ∀prog prog'.
    EVERY (λ(a,p,md). no_install p) prog ∧ compile aw stack_conf data_conf max_heap sp offset prog = prog' ⇒
    no_install prog' -/
theorem stack_to_lab_compile_no_install (aw : arch_width) (stack_conf : stack_to_lab.config) (data_conf : data_to_word.config) (max_heap : Nat) (sp : Nat) (offset : Int × Int) (prog : List (Nat × stackLang.prog × metadata)) (prog' : List sec) :
    EVERY (fun (_, (p, _)) => stackProps.no_install p) prog ∧
        stack_to_lab.compile aw stack_conf data_conf max_heap sp offset prog = prog' →
      labProps.no_install prog' := by
  rintro ⟨h, rfl⟩
  apply prog_to_section_no_install
  apply stack_names_compile_no_install
  apply stack_remove_compile_no_install
  exact stack_alloc_compile_no_install _ _ _ (stack_rawcall_compile_no_install prog h)

end stack_to_labProof
