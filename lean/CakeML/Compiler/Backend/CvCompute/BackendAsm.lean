import CakeML.Compiler.Backend.BackendPasses
import CakeML.Compiler.Backend.Serialiser.BackendEncDec

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_asm
open HOL
open asm (ARMv7 Inst Skip arch_width arch_width_bits arch_wordsize architecture asm asm_config inst)
open ast (dec)
open backend (ffinames_to_string_list to_word_0)
open backend_common (metadata)
open backend_enc_dec (encode_backend_config)
open backend_passes (Lab Stack Word any_prog any_prog_pp pp_with_title to_data_all word_internal_all)
open bvl_to_bvi (InitGlobals_location)
open data_to_word (compile_part gc_kind max_heap_limit stubs_md)
open ffi (ffiname)
open labLang (Asm LabAsm Label Section asm_or_shmem asm_with_lab line sec)
open lab_filter (filter_skip)
open lab_to_target (compile_shmem find_ffi_names get_jump_offset get_shmem_info get_symbols lab_inst prog_to_bytes remove_labels shmem_info_num)
open misc (app_list append list_subset the)
open ml_prog (prog_syntax_ok)
open mlstring (concat implode mlstring)
open reg_alloc (clash_tree)
open stack_to_lab (is_gen_gc prog_to_section)
open wordLang (FFI max_var)
open word_alloc (full_ssa_cc_trans get_clash_tree get_forced oracle_colour_ok remove_dead_prog)
open word_copy (copy_prop)
open word_cse (word_common_subexp_elim)
open word_inst (inst_select three_to_two_reg_prog)
open word_remove (remove_must_terminate)
open word_simp (compile_exp)
open word_to_word (next_n_oracle)
open word_unreach (remove_unreach)

/- HOL4: (∀c skip_len n1 n2 n3. enc_line c skip_len (Label n1 n2 n3) = Label n1 n2 skip_len) ∧
  (∀c skip_len a v0 v1.
     enc_line c skip_len (Asm a v0 v1) = (let bs = c.encode (compile_shmem a) in Asm a bs (LENGTH bs))) ∧
  ∀c skip_len l v2 v3 v4.
    enc_line c skip_len (LabAsm l v2 v3 v4) = (let bs = c.encode (lab_inst 0 l) in LabAsm l 0 bs (LENGTH bs)) -/
def enc_line : asm_config → Nat → line → line
  | c, skip_len, Label n1 n2 n3 => Label n1 n2 skip_len
  | c, skip_len, Asm a v0 v1 =>
    let bs := asm_config.encode c (compile_shmem a);
    Asm a bs (LENGTH bs)
  | c, skip_len, LabAsm l v2 v3 v4 =>
    let bs := asm_config.encode c (lab_inst (int_of_num 0) l);
    LabAsm l (int_of_num 0) bs (LENGTH bs)

/- HOL4: ∀c skip_len k xs md. enc_sec c skip_len (Section k xs md) = Section k (MAP (enc_line c skip_len) xs) md -/
def enc_sec : asm_config → Nat → sec → sec
  | c, skip_len, Section k xs md => Section k (MAP (enc_line c skip_len) xs) md

/- HOL4: ∀c xs. enc_sec_list c xs = (let skip_len = LENGTH (c.encode (Inst Skip)) in MAP (enc_sec c skip_len) xs) -/
def enc_sec_list (c : asm_config) (xs : List sec) : List sec :=
  let skip_len := LENGTH (asm_config.encode c (Inst Skip));
  MAP (enc_sec c skip_len) xs

/- HOL4: (∀pos ok labs ffis c acc. enc_lines_again labs ffis pos c [] (acc,ok) = (REVERSE acc,pos,ok)) ∧
  (∀xs pos ok labs l k2 k1 ffis c acc.
     enc_lines_again labs ffis pos c (Label k1 k2 l::xs) (acc,ok) =
     enc_lines_again labs ffis (pos + l) c xs (Label k1 k2 l::acc,ok)) ∧
  (∀xs x2 x1 pos ok labs l ffis c acc.
     enc_lines_again labs ffis pos c (Asm x1 x2 l::xs) (acc,ok) =
     enc_lines_again labs ffis (pos + l) c xs (Asm x1 x2 l::acc,ok)) ∧
  ∀xs w pos ok labs l ffis c bytes acc a.
    enc_lines_again labs ffis pos c (LabAsm a w bytes l::xs) (acc,ok) =
    (let
       w1 = get_jump_offset a ffis labs pos
     in
       if w = w1 then enc_lines_again labs ffis (pos + l) c xs (LabAsm a w bytes l::acc,ok)
       else
         (let
            bs = c.encode (lab_inst w1 a);
            l1 = MAX (LENGTH bs) l
          in
            enc_lines_again labs ffis (pos + l1) c xs (LabAsm a w1 bs l1::acc,ok ∧ l1 = l))) -/
def enc_lines_again : spt (spt Nat) → List ffiname → Nat → asm_config → List line → List line × Prop → List line × Nat × Prop
  | labs, ffis, pos, c, [], (acc, ok) => (REVERSE acc, pos, ok)
  | labs, ffis, pos, c, Label k1 k2 l :: xs, (acc, ok) =>
    enc_lines_again labs ffis (pos + l) c xs (Label k1 k2 l :: acc, ok)
  | labs, ffis, pos, c, Asm x1 x2 l :: xs, (acc, ok) =>
    enc_lines_again labs ffis (pos + l) c xs (Asm x1 x2 l :: acc, ok)
  | labs, ffis, pos, c, LabAsm a w bytes l :: xs, (acc, ok) =>
    let w1 := get_jump_offset a ffis labs pos;
    if w = w1 then enc_lines_again labs ffis (pos + l) c xs (LabAsm a w bytes l :: acc, ok)
    else
      let bs := asm_config.encode c (lab_inst w1 a);
      let l1 := MAX (LENGTH bs) l;
      enc_lines_again labs ffis (pos + l1) c xs (LabAsm a w1 bs l1 :: acc, ok ∧ l1 = l)

/- HOL4: (∀pos labs ffis c. enc_secs_again pos labs ffis c [] = ([],T)) ∧
  ∀s rest pos md lines labs ffis c.
    enc_secs_again pos labs ffis c (Section s lines md::rest) =
    (let
       (lines1,pos1,ok) = enc_lines_again labs ffis pos c lines ([],T);
       (rest1,ok1) = enc_secs_again pos1 labs ffis c rest
     in
       (Section s lines1 md::rest1,ok ∧ ok1)) -/
def enc_secs_again : Nat → spt (spt Nat) → List ffiname → asm_config → List sec → List sec × Prop
  | pos, labs, ffis, c, [] => ([], True)
  | pos, labs, ffis, c, Section s lines md :: rest =>
    let (lines1, (pos1, ok)) := enc_lines_again labs ffis pos c lines ([], True);
    let (rest1, ok1) := enc_secs_again pos1 labs ffis c rest;
    (Section s lines1 md :: rest1, ok ∧ ok1)

/- HOL4: ∀asm_conf c sec_list.
    compile_lab asm_conf c sec_list =
    (let
       current_ffis = find_ffi_names sec_list;
       (ffis,ffis_ok) = case c.ffi_names of NONE => (current_ffis,T) | SOME ffis => (ffis,list_subset current_ffis ffis)
     in
       if ffis_ok then
         case remove_labels c.init_clock asm_conf c.pos c.labels ffis sec_list of
           NONE => NONE
         | SOME (sec_list,l1) =>
           (let
              bytes = prog_to_bytes sec_list;
              (new_ffis,shmem_infos) = get_shmem_info sec_list c.pos [] []
            in
              SOME
                (bytes,
                 c with
                 <|labels := l1; pos := LENGTH bytes + c.pos; sec_pos_len := get_symbols c.pos sec_list;
                   ffi_names := SOME (ffis ++ new_ffis); shmem_extra := shmem_infos|>))
       else NONE) -/
def compile_lab (asm_conf : asm_config) (c : lab_to_target.config) (sec_list : List sec) : Option (List (word (Fin 8)) × lab_to_target.config) :=
  let current_ffis := find_ffi_names sec_list;
  let (ffis, ffis_ok) :=
    match lab_to_target.config.ffi_names c with
    | none => (current_ffis, True)
    | some ffis => (ffis, list_subset current_ffis ffis);
  if ffis_ok then
    match
      remove_labels (lab_to_target.config.init_clock c) asm_conf (lab_to_target.config.pos c)
        (lab_to_target.config.labels c) ffis sec_list with
    | none => none
    | some v =>
      match v with
      | (sec_list, l1) =>
        let bytes := prog_to_bytes sec_list;
        let (new_ffis, shmem_infos) := get_shmem_info sec_list (lab_to_target.config.pos c) [] [];
        some
          (bytes,
            lab_to_target.config.labels_fupd (K l1)
              (lab_to_target.config.pos_fupd (K (LENGTH bytes + lab_to_target.config.pos c))
                (lab_to_target.config.sec_pos_len_fupd (K (get_symbols (lab_to_target.config.pos c) sec_list))
                  (lab_to_target.config.ffi_names_fupd (K (some (APPEND ffis new_ffis)))
                    (lab_to_target.config.shmem_extra_fupd (K shmem_infos) c)))))
  else none

/- HOL4: ∀asm_conf c sec_list. lab_to_target asm_conf c sec_list = compile_lab asm_conf c (filter_skip sec_list) -/
def lab_to_target (asm_conf : asm_config) (c : lab_to_target.config) (sec_list : List sec) : Option (List (word (Fin 8)) × lab_to_target.config) :=
  compile_lab asm_conf c (filter_skip sec_list)

/- HOL4: attach_bitmaps c data (SOME (code_bytes,c')) =
  (let
     ffi_names = ffinames_to_string_list (the [] c'.ffi_names);
     syms = c'.sec_pos_len
   in
     SOME
       (code_bytes,LENGTH code_bytes,data,LENGTH data,ffi_names,LENGTH c'.shmem_extra,syms,
        encode_backend_config (c with <|lab_conf := c'; symbols := syms|>))) ∧ attach_bitmaps c bm NONE = NONE -/
def attach_bitmaps : backend.config → List Nat → Option (List (word (Fin 8)) × lab_to_target.config) → Option (List (word (Fin 8)) × Nat × List Nat × Nat × List mlstring × Nat × List (mlstring × Nat × Nat) × List char)
  | c, data, some (code_bytes, c') =>
    let ffi_names := ffinames_to_string_list (the [] (lab_to_target.config.ffi_names c'));
    let syms := lab_to_target.config.sec_pos_len c';
    some
      (code_bytes, LENGTH code_bytes, data, LENGTH data, ffi_names, LENGTH (lab_to_target.config.shmem_extra c'), syms,
        encode_backend_config (backend.config.lab_conf_fupd (K c') (backend.config.symbols_fupd (K syms) c)))
  | c, bm, none => none

/- HOL4: ∀asm_conf c p bm. from_lab asm_conf c p bm = attach_bitmaps c bm (lab_to_target asm_conf c.lab_conf p) -/
def from_lab (asm_conf : asm_config) (c : backend.config) (p : List sec) (bm : List Nat) : Option (List (word (Fin 8)) × Nat × List Nat × Nat × List mlstring × Nat × List (mlstring × Nat × Nat) × List char) :=
  attach_bitmaps c bm (lab_to_target asm_conf (backend.config.lab_conf c) p)

/- HOL4: ∀asm_conf c p bm.
    from_stack asm_conf c p bm =
    (let
       p =
         compile (arch_wordsize asm_conf.ISA) c.stack_conf c.data_conf
           (2 * max_heap_limit (isa_bits asm_conf) c.data_conf − 1)
           (asm_conf.reg_count − (LENGTH asm_conf.avoid_regs + 3)) asm_conf.addr_offset p
     in
       from_lab asm_conf c p bm) -/
def from_stack (asm_conf : asm_config) (c : backend.config) (p : List (Nat × stackLang.prog × metadata)) (bm : List Nat) : Option (List (word (Fin 8)) × Nat × List Nat × Nat × List mlstring × Nat × List (mlstring × Nat × Nat) × List char) :=
  let p :=
    stack_to_lab.compile (arch_wordsize (asm_config.ISA asm_conf)) (backend.config.stack_conf c)
      (backend.config.data_conf c)
      (2 * max_heap_limit (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) (backend.config.data_conf c) - 1)
      (asm_config.reg_count asm_conf - (LENGTH (asm_config.avoid_regs asm_conf) + 3)) (asm_config.addr_offset asm_conf)
      p;
  from_lab asm_conf c p bm

/- HOL4: ∀asm_conf c p.
    from_word asm_conf c p =
    (let
       (bm,c',fs,p) = compile asm_conf c.stack_conf.perf_calls p;
       c = c with word_conf := c'
     in
       from_stack asm_conf c p bm) -/
def from_word (asm_conf : asm_config) (c : backend.config) (p : List (Nat × Nat × wordLang.prog × metadata)) : Option (List (word (Fin 8)) × Nat × List Nat × Nat × List mlstring × Nat × List (mlstring × Nat × Nat) × List char) :=
  let (bm, (c', (_, p))) :=
    word_to_stack.compile asm_conf
      (decide (stack_to_lab.recordtype.config.seldef.perf_calls (backend.config.stack_conf c))) p;
  let c := backend.config.word_conf_fupd (K c') c;
  from_stack asm_conf c p bm

/- HOL4: ∀c prog col_opt.
    word_alloc_inlogic c prog col_opt =
    (let
       tree = get_clash_tree (isa_bits c) prog [];
       forced = get_forced c prog []
     in
       oracle_colour_ok (c.reg_count − (5 + LENGTH c.avoid_regs)) col_opt tree prog forced) -/
def word_alloc_inlogic (c : asm_config) (prog : wordLang.prog) (col_opt : Option (spt Nat)) : Option wordLang.prog :=
  let tree := get_clash_tree (arch_width_bits (arch_wordsize (asm_config.ISA c))) prog [];
  let forced := get_forced c prog [];
  oracle_colour_ok (asm_config.reg_count c - (5 + LENGTH (asm_config.avoid_regs c))) col_opt tree prog forced

/- HOL4: (∀asm_conf. each_inlogic asm_conf [] = SOME []) ∧
  ∀rest prog name_num md col_opt asm_conf arg_count.
    each_inlogic asm_conf (((name_num,arg_count,prog,md),col_opt)::rest) =
    (let
       prog' = compile_exp (isa_bits asm_conf) prog;
       maxv = max_var (isa_bits asm_conf) prog' + 1;
       inst_prog = inst_select (isa_bits asm_conf) asm_conf maxv prog';
       ssa_prog = full_ssa_cc_trans (isa_bits asm_conf) arg_count inst_prog;
       rm_ssa_prog = remove_dead_prog (isa_bits asm_conf) ssa_prog;
       cse_prog = word_common_subexp_elim rm_ssa_prog;
       cp_prog = copy_prop cse_prog;
       two_prog = three_to_two_reg_prog asm_conf.two_reg_arith cp_prog;
       unreach_prog = remove_unreach two_prog;
       rm_prog = remove_dead_prog (isa_bits asm_conf) unreach_prog
     in
       case word_alloc_inlogic asm_conf rm_prog col_opt of
         NONE => NONE
       | SOME reg_prog =>
         case each_inlogic asm_conf rest of
           NONE => NONE
         | SOME progs => SOME ((name_num,arg_count,remove_must_terminate reg_prog,md)::progs)) -/
def each_inlogic {α β : Type} : asm_config → List ((α × Nat × wordLang.prog × β) × Option (spt Nat)) → Option (List (α × Nat × wordLang.prog × β))
  | asm_conf, [] => some []
  | asm_conf, ((name_num, arg_count, prog, md), col_opt) :: rest =>
    let prog' := compile_exp (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) prog;
    let maxv := max_var (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) prog' + 1;
    let inst_prog := inst_select (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) asm_conf maxv prog';
    let ssa_prog := full_ssa_cc_trans (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) arg_count inst_prog;
    let rm_ssa_prog := remove_dead_prog (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) ssa_prog;
    let cse_prog := word_common_subexp_elim rm_ssa_prog;
    let cp_prog := copy_prop cse_prog;
    let two_prog := three_to_two_reg_prog (asm_config.two_reg_arith asm_conf) cp_prog;
    let unreach_prog := remove_unreach two_prog;
    let rm_prog := remove_dead_prog (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) unreach_prog;
    match word_alloc_inlogic asm_conf rm_prog col_opt with
    | none => none
    | some reg_prog =>
      match each_inlogic asm_conf rest with
      | none => none
      | some progs => some ((name_num, arg_count, remove_must_terminate reg_prog, md) :: progs)

/- HOL4: ∀asm_conf word_conf progs.
    word_to_word_inlogic asm_conf word_conf progs =
    (let
       (n_oracles,col) = next_n_oracle (LENGTH progs) word_conf.col_oracle;
       progs = ZIP (progs,n_oracles)
     in
       case each_inlogic asm_conf progs of NONE => NONE | SOME res => SOME (col,res)) -/
def word_to_word_inlogic {α β : Type} (asm_conf : asm_config) (word_conf : word_to_word.config) (progs : List (α × Nat × wordLang.prog × β)) : Option (List (Option (spt Nat)) × List (α × Nat × wordLang.prog × β)) :=
  let (n_oracles, col) := next_n_oracle (LENGTH progs) (word_to_word.recordtype.config.seldef.col_oracle word_conf);
  let progs := ZIP (progs, n_oracles);
  match each_inlogic asm_conf progs with
  | none => none
  | some res => some (col, res)

/- HOL4: ∀asm_conf c p.
    from_word_0 asm_conf (c,p) =
    case word_to_word_inlogic asm_conf c.word_to_word_conf p of
      NONE => NONE
    | SOME (col,prog) =>
      (let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in from_word asm_conf c prog) -/
def from_word_0 : asm_config → backend.config × List (Nat × Nat × wordLang.prog × metadata) → Option (List (word (Fin 8)) × Nat × List Nat × Nat × List mlstring × Nat × List (mlstring × Nat × Nat) × List char)
  | asm_conf, (c, p) =>
    match word_to_word_inlogic asm_conf (backend.config.word_to_word_conf c) p with
    | none => none
    | some v =>
      match v with
      | (col, prog) =>
        let c :=
          backend.config.word_to_word_conf_fupd (fun c => word_to_word.recordtype.config.seldef.col_oracle_fupd (K col) c)
            c;
        from_word asm_conf c prog

/- HOL4: ∀asm_conf c p.
    compile_cake asm_conf c p = if prog_syntax_ok p then from_word_0 asm_conf (to_word_0 asm_conf c p) else NONE -/
def compile_cake (asm_conf : asm_config) (c : backend.config) (p : List dec) : Option (List (word (Fin 8)) × Nat × List Nat × Nat × List mlstring × Nat × List (mlstring × Nat × Nat) × List char) :=
  if prog_syntax_ok p then from_word_0 asm_conf (to_word_0 asm_conf c p) else none

/- HOL4: ∀asm_conf c p.
    to_word_all asm_conf c p =
    (let
       (ps,c,p) = to_data_all c p;
       data_conf = c.data_conf;
       word_conf = c.word_to_word_conf;
       data_conf =
         data_conf with
         <|has_fp_ops := (1 < asm_conf.fp_reg_count);
           has_fp_tern := (asm_conf.ISA = ARMv7 ∧ 2 < asm_conf.fp_reg_count)|>;
       p = stubs_md data_conf ++ MAP (compile_part data_conf) p;
       ps = ps ++ [(«after data_to_word»,Word p)];
       (p,ps) = word_internal_all asm_conf ps p;
       reg_count = asm_conf.reg_count − (5 + LENGTH asm_conf.avoid_regs);
       alg = word_conf.reg_alg;
       (n_oracles,col) = next_n_oracle (LENGTH p) word_conf.col_oracle;
       p =
         MAP
           (λ((name_num,arg_count,prog,md),col_opt).
              (name_num,arg_count,
               remove_must_terminate
                 (case word_alloc_inlogic asm_conf prog col_opt of
                    NONE => FFI «reg alloc fail» 0 0 0 0 (LN,LN)
                  | SOME x => x),md)) (ZIP (p,n_oracles));
       ps = ps ++ [(«after word_alloc (and remove_must_terminate)»,Word p)];
       c = c with word_to_word_conf updated_by (λc. c with col_oracle := col)
     in
       (ps,c,p)) -/
def to_word_all (asm_conf : asm_config) (c : backend.config) (p : List dec) : List (mlstring × any_prog) × backend.config × List (Nat × Nat × wordLang.prog × metadata) :=
  let (ps, (c, p)) := to_data_all c p;
  let data_conf := backend.config.data_conf c;
  let word_conf := backend.config.word_to_word_conf c;
  let data_conf :=
    data_to_word.recordtype.config.seldef.has_fp_ops_fupd (K (1 < asm_config.fp_reg_count asm_conf))
      (data_to_word.recordtype.config.seldef.has_fp_tern_fupd
        (K (asm_config.ISA asm_conf = ARMv7 ∧ 2 < asm_config.fp_reg_count asm_conf)) data_conf);
  let p := APPEND (stubs_md data_conf) (MAP (fun x => compile_part data_conf x) p);
  let ps := APPEND ps [(implode (lit "after data_to_word"), Word p)];
  let (p, ps) := word_internal_all asm_conf ps p;
  let reg_count := asm_config.reg_count asm_conf - (5 + LENGTH (asm_config.avoid_regs asm_conf));
  let alg := word_to_word.recordtype.config.seldef.reg_alg word_conf;
  let (n_oracles, col) := next_n_oracle (LENGTH p) (word_to_word.recordtype.config.seldef.col_oracle word_conf);
  let p :=
    MAP
      (fun ((name_num, (arg_count, (prog, md))), col_opt) =>
        (name_num, arg_count,
          remove_must_terminate
            (match word_alloc_inlogic asm_conf prog col_opt with
            | none => FFI (implode (lit "reg alloc fail")) 0 0 0 0 (LN, LN)
            | some x => x),
          md))
      (ZIP (p, n_oracles));
  let ps := APPEND ps [(implode (lit "after word_alloc (and remove_must_terminate)"), Word p)];
  let c :=
    backend.config.word_to_word_conf_fupd (fun c => word_to_word.recordtype.config.seldef.col_oracle_fupd (K col) c) c;
  (ps, c, p)

/- HOL4: ∀asm_conf c p.
    to_stack_all asm_conf c p =
    (let
       (ps,c,p) = to_word_all asm_conf c p;
       (bm,c',fs,p) = compile asm_conf c.stack_conf.perf_calls p;
       ps = ps ++ [(«after word_to_stack»,Stack p)];
       c = c with word_conf := c'
     in
       (ps,bm,c,p)) -/
def to_stack_all (asm_conf : asm_config) (c : backend.config) (p : List dec) : List (mlstring × any_prog) × List Nat × backend.config × List (Nat × stackLang.prog × metadata) :=
  let (ps, (c, p)) := to_word_all asm_conf c p;
  let (bm, (c', (_, p))) :=
    word_to_stack.compile asm_conf
      (decide (stack_to_lab.recordtype.config.seldef.perf_calls (backend.config.stack_conf c))) p;
  let ps := APPEND ps [(implode (lit "after word_to_stack"), Stack p)];
  let c := backend.config.word_conf_fupd (K c') c;
  (ps, bm, c, p)

/- HOL4: ∀asm_conf c p.
    to_lab_all asm_conf c p =
    (let
       (ps,bm,c,p) = to_stack_all asm_conf c p;
       stack_conf = c.stack_conf;
       data_conf = c.data_conf;
       max_heap = 2 * max_heap_limit (isa_bits asm_conf) c.data_conf − 1;
       sp = asm_conf.reg_count − (LENGTH asm_conf.avoid_regs + 3);
       offset = asm_conf.addr_offset;
       prog = compile p;
       ps = ps ++ [(«after stack_rawcall»,Stack prog)];
       prog = compile (arch_wordsize asm_conf.ISA) data_conf prog;
       ps = ps ++ [(«after stack_alloc»,Stack prog)];
       prog =
         compile (arch_wordsize asm_conf.ISA) stack_conf.jump offset (is_gen_gc data_conf.gc_kind) max_heap sp
           InitGlobals_location prog;
       ps = ps ++ [(«after stack_remove»,Stack prog)];
       prog = compile stack_conf.reg_names prog;
       ps = ps ++ [(«after stack_names»,Stack prog)];
       p = MAP prog_to_section prog;
       ps = ps ++ [(«after stack_to_lab»,Lab p)]
     in
       (ps,bm,c,p)) -/
def to_lab_all (asm_conf : asm_config) (c : backend.config) (p : List dec) : List (mlstring × any_prog) × List Nat × backend.config × List sec :=
  let (ps, (bm, (c, p))) := to_stack_all asm_conf c p;
  let stack_conf := backend.config.stack_conf c;
  let data_conf := backend.config.data_conf c;
  let max_heap :=
    2 * max_heap_limit (arch_width_bits (arch_wordsize (asm_config.ISA asm_conf))) (backend.config.data_conf c) - 1;
  let sp := asm_config.reg_count asm_conf - (LENGTH (asm_config.avoid_regs asm_conf) + 3);
  let offset := asm_config.addr_offset asm_conf;
  let prog := stack_rawcall.compile p;
  let ps := APPEND ps [(implode (lit "after stack_rawcall"), Stack prog)];
  let prog := stack_alloc.compile (arch_wordsize (asm_config.ISA asm_conf)) data_conf prog;
  let ps := APPEND ps [(implode (lit "after stack_alloc"), Stack prog)];
  let prog :=
    stack_remove.compile (arch_wordsize (asm_config.ISA asm_conf))
      (stack_to_lab.recordtype.config.seldef.jump stack_conf) offset
      (is_gen_gc (data_to_word.recordtype.config.seldef.gc_kind data_conf)) max_heap sp InitGlobals_location prog;
  let ps := APPEND ps [(implode (lit "after stack_remove"), Stack prog)];
  let prog := stack_names.compile (stack_to_lab.recordtype.config.seldef.reg_names stack_conf) prog;
  let ps := APPEND ps [(implode (lit "after stack_names"), Stack prog)];
  let p := MAP prog_to_section prog;
  let ps := APPEND ps [(implode (lit "after stack_to_lab"), Lab p)];
  (ps, bm, c, p)

/- HOL4: ∀asm_conf c p.
    compile_cake_explore asm_conf c p =
    (let
       (ps,bm,c,p) = to_lab_all asm_conf c p;
       p = filter_skip p;
       ps = ps ++ [(«after filter_skip»,Lab p)]
     in
       concat (append (FOLDR (pp_with_title any_prog_pp) Nil ps))) -/
def compile_cake_explore (asm_conf : asm_config) (c : backend.config) (p : List dec) : mlstring :=
  let (ps, (_, (_, p))) := to_lab_all asm_conf c p;
  let p := filter_skip p;
  let ps := APPEND ps [(implode (lit "after filter_skip"), Lab p)];
  concat (append (FOLDR (pp_with_title any_prog_pp) app_list.Nil ps))

end backend_asm

namespace backend_asm
open HOL
open asm (Inst Skip asm asm_config inst)
open ast (dec)
open backend (ffinames_to_string_list from_lab from_stack from_word_0)
open backend_common (metadata)
open backend_enc_dec (encode_backend_config)
open ffi (ffiname)
open labLang (line sec)
open lab_to_target (compute_labels_alt enc_line enc_lines_again enc_sec enc_sec_list enc_secs_again pad_code remove_labels remove_labels_loop sec_ok_light shmem_info_num upd_lab_len zero_labs_acc_exist)
open misc (the)
open ml_prog (prog_syntax_ok)
open mlstring (mlstring)

/- HOL4: enc_line c.encode skip_len l = enc_line c skip_len l -/
theorem enc_line_eq (c : asm_config) (skip_len : Nat) (l : line) :
    lab_to_target.enc_line (asm_config.encode c) skip_len l = enc_line c skip_len l := by
  cases l <;> rfl

/- HOL4: enc_sec c.encode skip_len l = enc_sec c skip_len l -/
theorem enc_sec_eq (c : asm_config) (skip_len : Nat) (l : sec) :
    lab_to_target.enc_sec (asm_config.encode c) skip_len l = enc_sec c skip_len l := by
  cases l
  simp only [lab_to_target.enc_sec, enc_sec, funext (enc_line_eq c skip_len)]

/- HOL4: enc_sec_list c.encode l = enc_sec_list c l -/
theorem enc_sec_list_eq (c : asm_config) (l : List sec) :
    lab_to_target.enc_sec_list (asm_config.encode c) l = enc_sec_list c l := by
  simp only [lab_to_target.enc_sec_list, enc_sec_list, fun n => funext (enc_sec_eq c n)]
  <;> rfl

/- HOL4: ∀xs pos acc ok. enc_lines_again labs ffis pos c.encode xs (acc,ok) = enc_lines_again labs ffis pos c xs (acc,ok) -/
theorem enc_lines_again_eq (labs : spt (spt Nat)) (ffis : List ffiname) (c : asm_config) (xs : List line) (pos : Nat) (acc : List line) (ok : Prop) :
    lab_to_target.enc_lines_again labs ffis pos (asm_config.encode c) xs (acc, ok) =
      enc_lines_again labs ffis pos c xs (acc, ok) := by
  induction xs generalizing pos acc ok with
  | nil => rfl
  | cons l xs ih =>
    cases l <;> simp only [lab_to_target.enc_lines_again, enc_lines_again, ih, LENGTH]

/- HOL4: ∀xs pos labs ffis. enc_secs_again pos labs ffis c.encode xs = enc_secs_again pos labs ffis c xs -/
theorem enc_secs_again_eq (c : asm_config) (xs : List sec) (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) :
    lab_to_target.enc_secs_again pos labs ffis (asm_config.encode c) xs = enc_secs_again pos labs ffis c xs := by
  induction xs generalizing pos with
  | nil => rfl
  | cons s xs ih =>
    cases s
    simp only [lab_to_target.enc_secs_again, enc_secs_again, enc_lines_again_eq, ih]

/- HOL4: ∀init_clock c pos labs ffis sec_list.
    remove_labels init_clock c pos labs ffis sec_list =
    remove_labels_loop init_clock c pos labs ffis (enc_sec_list c sec_list) -/
theorem remove_labels_def (init_clock : Nat) (c : asm_config) (pos : Nat) (labs : spt (spt Nat)) (ffis : List ffiname) (sec_list : List sec) :
    remove_labels init_clock c pos labs ffis sec_list =
      remove_labels_loop init_clock c pos labs ffis (enc_sec_list c sec_list) := by
  rw [remove_labels, enc_sec_list_eq]

/- HOL4: ∀sec_list pos init_labs ffis clock c.
    remove_labels_loop clock c pos init_labs ffis sec_list =
    (let
       labs = compute_labels_alt pos sec_list init_labs;
       (sec_list',done) = enc_secs_again pos labs ffis c sec_list
     in
       if done then
         (let
            sec_list = upd_lab_len pos sec_list';
            labs = compute_labels_alt pos sec_list init_labs;
            (sec_list,done) = enc_secs_again pos labs ffis c sec_list;
            sec_list = pad_code (c.encode (Inst Skip)) sec_list
          in
            if done ∧ all_enc_ok_light c sec_list ∧ zero_labs_acc_exist labs sec_list then SOME (sec_list,labs)
            else NONE)
       else if clock = 0 then NONE
       else remove_labels_loop (clock − 1) c pos init_labs ffis sec_list') -/
theorem remove_labels_loop_def (sec_list : List sec) (pos : Nat) (init_labs : spt (spt Nat)) (ffis : List ffiname) (clock : Nat) (c : asm_config) :
    remove_labels_loop clock c pos init_labs ffis sec_list =
      let labs := compute_labels_alt pos sec_list init_labs;
      let (sec_list', done) := enc_secs_again pos labs ffis c sec_list;
      if done then
        let sec_list := upd_lab_len pos sec_list';
        let labs := compute_labels_alt pos sec_list init_labs;
        let (sec_list, done) := enc_secs_again pos labs ffis c sec_list;
        let sec_list := pad_code (asm_config.encode c (Inst Skip)) sec_list;
        if done ∧ EVERY (sec_ok_light c) sec_list ∧ zero_labs_acc_exist labs sec_list then some (sec_list, labs) else none
      else if clock = 0 then none else remove_labels_loop (clock - 1) c pos init_labs ffis sec_list' := by
  cases clock <;> rw [remove_labels_loop] <;> simp only [enc_secs_again_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] <;> rfl

/- HOL4: from_lab asm_conf c p bm = SOME (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    from_lab asm_conf c p bm = SOME (bytes,bm1,c1) ∧ ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧ syms = c1.symbols ∧
    LENGTH bytes = bytes_len ∧ LENGTH bm1 = bm1_len ∧ LENGTH c1.lab_conf.shmem_extra = shmem_len ∧ conf_str = encode_backend_config c1 -/
theorem from_lab_thm (asm_conf : asm_config) (c : backend.config) (p : List sec) (bm : List Nat) (bytes : List (word (Fin 8))) (bytes_len : Nat) (bm1 : List Nat) (bm1_len : Nat) (ffi_names : List mlstring) (shmem_len : Nat) (syms : List (mlstring × Nat × Nat)) (conf_str : List char) :
    from_lab asm_conf c p bm = some (bytes, bytes_len, bm1, bm1_len, ffi_names, shmem_len, syms, conf_str) →
      ∃ c1,
        backend.from_lab asm_conf c p bm = some (bytes, bm1, c1) ∧
          ffi_names = ffinames_to_string_list (the [] (lab_to_target.config.ffi_names (backend.config.lab_conf c1))) ∧
            syms = backend.config.symbols c1 ∧
              LENGTH bytes = bytes_len ∧
                LENGTH bm1 = bm1_len ∧
                  LENGTH (lab_to_target.config.shmem_extra (backend.config.lab_conf c1)) = shmem_len ∧
                    conf_str = encode_backend_config c1 := by
  have he : lab_to_target asm_conf c.lab_conf p = lab_to_target.compile asm_conf c.lab_conf p := by
    unfold lab_to_target lab_to_target.compile compile_lab lab_to_target.compile_lab
    cases c.lab_conf.ffi_names <;> simp only <;> split <;> try rfl
    all_goals split <;> simp_all <;> rfl
  rw [from_lab, he, backend.from_lab]
  cases lab_to_target.compile asm_conf c.lab_conf p with
  | none => simp [attach_bitmaps]
  | some q =>
    rcases q with ⟨bs, conf⟩
    simp only [attach_bitmaps, Option.some.injEq, Prod.mk.injEq]
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- HOL4: from_stack asm_conf c p bm = SOME (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    from_stack asm_conf c p bm = SOME (bytes,bm1,c1) ∧ ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧ syms = c1.symbols ∧
    LENGTH bytes = bytes_len ∧ LENGTH bm1 = bm1_len ∧ LENGTH c1.lab_conf.shmem_extra = shmem_len ∧ conf_str = encode_backend_config c1 -/
theorem from_stack_thm (asm_conf : asm_config) (c : backend.config) (p : List (Nat × stackLang.prog × metadata)) (bm : List Nat) (bytes : List (word (Fin 8))) (bytes_len : Nat) (bm1 : List Nat) (bm1_len : Nat) (ffi_names : List mlstring) (shmem_len : Nat) (syms : List (mlstring × Nat × Nat)) (conf_str : List char) :
    from_stack asm_conf c p bm = some (bytes, bytes_len, bm1, bm1_len, ffi_names, shmem_len, syms, conf_str) →
      ∃ c1,
        backend.from_stack asm_conf c p bm = some (bytes, bm1, c1) ∧
          ffi_names = ffinames_to_string_list (the [] (lab_to_target.config.ffi_names (backend.config.lab_conf c1))) ∧
            syms = backend.config.symbols c1 ∧
              LENGTH bytes = bytes_len ∧
                LENGTH bm1 = bm1_len ∧
                  LENGTH (lab_to_target.config.shmem_extra (backend.config.lab_conf c1)) = shmem_len ∧
                    conf_str = encode_backend_config c1 := by
  unfold from_stack backend.from_stack
  exact from_lab_thm _ _ _ _ _ _ _ _ _ _ _ _

/- HOL4: word_to_word_inlogic asm_conf c.word_to_word_conf p = SOME (col,prog) ⇒ compile c.word_to_word_conf asm_conf p = (col,prog) -/
theorem word_to_word_inlogic_thm {α : Type} (asm_conf : asm_config) (c : backend.config) (p : List (Nat × Nat × wordLang.prog × α)) (col : List (Option (spt Nat))) (prog : List (Nat × Nat × wordLang.prog × α)) :
    word_to_word_inlogic asm_conf (backend.config.word_to_word_conf c) p = some (col, prog) →
      word_to_word.compile (backend.config.word_to_word_conf c) asm_conf p = (col, prog) := by
  have each (alg : Nat) (xs : List ((Nat × Nat × wordLang.prog × α) × Option (spt Nat)))
      (ys : List (Nat × Nat × wordLang.prog × α)) (h : each_inlogic asm_conf xs = some ys) :
      xs.map (word_to_word.full_compile_single (asm.isa_bits asm_conf) asm_conf.two_reg_arith
        (asm_conf.reg_count - (5 + asm_conf.avoid_regs.length)) alg asm_conf) = ys := by
    induction xs generalizing ys with
    | nil => simpa [each_inlogic] using h
    | cons x xs ih =>
      rcases x with ⟨⟨n,a,q,m⟩,o⟩
      simp only [each_inlogic] at h
      split at h <;> try contradiction
      rename_i reg hreg
      split at h <;> try contradiction
      rename_i tail ht
      cases h
      rw [List.map_cons, ih _ ht]
      simp only [word_alloc_inlogic, LENGTH] at hreg
      simp only [word_to_word.full_compile_single, word_to_word.compile_single,
        word_alloc.word_alloc, asm.isa_bits, hreg]
  intro h
  simp only [word_to_word_inlogic] at h
  split at h <;> try contradiction
  rename_i ys he
  cases h
  rw [Aux.M16PartB.zip_eq] at he
  exact Prod.ext rfl (each c.word_to_word_conf.reg_alg _ _ he)

/- HOL4: from_word_0 asm_conf (c,p) = SOME (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    from_word_0 asm_conf c p = SOME (bytes,bm1,c1) ∧ ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧ syms = c1.symbols ∧
    LENGTH bytes = bytes_len ∧ LENGTH bm1 = bm1_len ∧ LENGTH c1.lab_conf.shmem_extra = shmem_len ∧ conf_str = encode_backend_config c1 -/
theorem from_word_0_thm (asm_conf : asm_config) (c : backend.config) (p : List (Nat × Nat × wordLang.prog × metadata)) (bytes : List (word (Fin 8))) (bytes_len : Nat) (bm1 : List Nat) (bm1_len : Nat) (ffi_names : List mlstring) (shmem_len : Nat) (syms : List (mlstring × Nat × Nat)) (conf_str : List char) :
    from_word_0 asm_conf (c, p) = some (bytes, bytes_len, bm1, bm1_len, ffi_names, shmem_len, syms, conf_str) →
      ∃ c1,
        backend.from_word_0 asm_conf c p = some (bytes, bm1, c1) ∧
          ffi_names = ffinames_to_string_list (the [] (lab_to_target.config.ffi_names (backend.config.lab_conf c1))) ∧
            syms = backend.config.symbols c1 ∧
              LENGTH bytes = bytes_len ∧
                LENGTH bm1 = bm1_len ∧
                  LENGTH (lab_to_target.config.shmem_extra (backend.config.lab_conf c1)) = shmem_len ∧
                    conf_str = encode_backend_config c1 := by
  intro h
  simp only [from_word_0] at h
  split at h <;> try contradiction
  rename_i v hv
  rcases v with ⟨col, prog⟩
  rw [backend.from_word_0, word_to_word_inlogic_thm _ _ _ _ _ hv]
  simp only [from_word, backend.from_word] at *
  exact from_stack_thm _ _ _ _ _ _ _ _ _ _ _ _ h

/- HOL4: ∀asm_conf.
    compile_cake asm_conf c p = SOME (bytes,bytes_len,bm,bm_len,ffi_names,shmem_len,syms,conf_str) ⇒
    ∃c1.
      compile asm_conf c p = SOME (bytes,bm,c1) ∧ ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
      syms = c1.symbols ∧ LENGTH bytes = bytes_len ∧ LENGTH bm = bm_len ∧ LENGTH c1.lab_conf.shmem_extra = shmem_len ∧
      prog_syntax_ok p ∧ conf_str = encode_backend_config c1 -/
theorem compile_cake_thm (c : backend.config) (p : List dec) (bytes : List (word (Fin 8))) (bytes_len : Nat) (bm : List Nat) (bm_len : Nat) (ffi_names : List mlstring) (shmem_len : Nat) (syms : List (mlstring × Nat × Nat)) (conf_str : List char) (asm_conf : asm_config) :
    compile_cake asm_conf c p = some (bytes, bytes_len, bm, bm_len, ffi_names, shmem_len, syms, conf_str) →
      ∃ c1,
        backend.compile asm_conf c p = some (bytes, bm, c1) ∧
          ffi_names = ffinames_to_string_list (the [] (lab_to_target.config.ffi_names (backend.config.lab_conf c1))) ∧
            syms = backend.config.symbols c1 ∧
              LENGTH bytes = bytes_len ∧
                LENGTH bm = bm_len ∧
                  LENGTH (lab_to_target.config.shmem_extra (backend.config.lab_conf c1)) = shmem_len ∧
                    prog_syntax_ok p ∧ conf_str = encode_backend_config c1 := by
  intro h
  unfold compile_cake at h
  split at h <;> try contradiction
  rename_i hp
  have he : backend.compile asm_conf c p =
      backend.from_word_0 asm_conf (backend.to_word_0 asm_conf c p).1
        (backend.to_word_0 asm_conf c p).2 := by rfl
  rw [he]
  generalize hq : backend.to_word_0 asm_conf c p = q at *
  cases q with
  | mk c' p' =>
    have h := from_word_0_thm _ _ _ _ _ _ _ _ _ _ _ h
    obtain ⟨c1, h1,h2,h3,h4,h5,h6,h7⟩ := h
    exact ⟨c1,h1,h2,h3,h4,h5,h6,hp,h7⟩

/- HOL4: P x ⇒ ∃oracle. P oracle -/
theorem exists_oracle {α : Type} (P : α → Prop) (x : α) : P x → ∃ oracle, P oracle := by
  exact fun h => ⟨x,h⟩

end backend_asm
