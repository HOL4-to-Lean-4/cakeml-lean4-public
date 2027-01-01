import CakeML.Compiler.Backend.BackendPasses
import CakeML.Translator.MlTranslator
/-! The first passes of `backend_passes`, with their `let`s as HOL4 writes them. `BackendPasses.lean` leaves some of these
`let`s out or joins them. The translated code follows HOL4's form, so the proofs about this code need it. Lean checks that both
forms are equal by computation. -/
noncomputable section
namespace data_to_word
open HOL
/-- `stubs_md` with HOL4's `ALOOKUP` in place of Lean's `find?` -/
def stubs_md1 (c : config) : List (Nat × Nat × wordLang.prog × backend_common.metadata) :=
  (stubs c).map (fun (n,a,p) =>
    (n,a,p, .Metadata (match ALOOKUP (stub_names ()) n with | none => mlstring.mlit "" | some x => x) [.Stub]))
theorem find_eq {β : Type} (n : Nat) (d : β) (p : Nat × β → Bool) (hp : ∀ x, p x = true ↔ x.1 = n) (l : List (Nat × β)) :
    (match l.find? p with | some x => x.2 | none => d) = (match ALOOKUP l n with | none => d | some x => x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.1 = n
    · simp [List.find?, ALOOKUP, h, (hp a).mpr h]
    · have : p a = false := by simpa using mt (hp a).mp h
      simp only [List.find?, ALOOKUP, this]; simpa [h] using ih
theorem stubs_md_eq : stubs_md = stubs_md1 := by
  funext c; unfold stubs_md stubs_md1; congr 1; funext ⟨n, a, p⟩
  have h := find_eq n (mlstring.mlit "") (fun x => decide (x.1 = n)) (fun x => decide_eq_true_iff) (stub_names ())
  refine congrArg (fun t => (n, a, p, backend_common.Metadata t [.Stub])) ?_
  revert h; generalize List.find? _ _ = u; generalize ALOOKUP _ _ = w; intro h
  cases u <;> cases w <;> exact h
end data_to_word
namespace backend_passes
open Classical HOL
open asm (asm_config arch_wordsize isa_bits)
open backend (config attach_bitmaps)
open backend_common (metadata metadata_size Metadata add_metadata empty_metadata bvl_num_stubs)
open mlstring (mlstring mlit)
open misc (app_list)
def to_flat_all1 (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × config × List flatLang.exp :=
  let ps : List (mlstring × any_prog) := []
  let ps := ps ++ [(mlit "original source code", Source p)]
  let p := source_eval_init.compile_decs p
  let ps := ps ++ [(mlit "after source_eval_init", Source p)]
  let p := source_dce.compile_decs p
  let ps := ps ++ [(mlit "after source_dce", Source p)]
  let p := source_let.compile_decs p
  let ps := ps ++ [(mlit "after source_let", Source p)]
  let p := source_lift_consts.compile_decs p
  let ps := ps ++ [(mlit "after source_lift_consts", Source p)]
  let (c',p) := source_to_flat.compile_prog c.source_conf p
  let ps := ps ++ [(mlit "after source_to_flat", Flat p)]
  let p := flat_ticks.remove_ticks_decs p
  let ps := ps ++ [(mlit "after flat_ticks", Flat p)]
  let p := p.map (flat_pattern.compile_dec c'.pattern_cfg)
  let ps := ps ++ [(mlit "after flat_pattern", Flat p)]
  let c := { c with source_conf := c' }
  (ps, c, p)

def to_lab_all1 (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × List Nat × config × labLang.prog :=
  let (ps,bm,c,p) := to_stack_all asm_conf c p
  let stack_conf := c.stack_conf
  let data_conf := c.data_conf
  let max_heap := 2 * data_to_word.max_heap_limit (isa_bits asm_conf) c.data_conf - 1
  let sp := asm_conf.reg_count - (asm_conf.avoid_regs.length + 3)
  let offset := asm_conf.addr_offset
  let prog := stack_rawcall.compile p
  let ps := ps ++ [(mlit "after stack_rawcall", Stack prog)]
  let prog := stack_alloc.compile (arch_wordsize asm_conf.ISA) data_conf prog
  let ps := ps ++ [(mlit "after stack_alloc", Stack prog)]
  let prog := stack_remove.compile (arch_wordsize asm_conf.ISA) stack_conf.jump offset
    (stack_to_lab.is_gen_gc data_conf.gc_kind) max_heap sp bvl_to_bvi.InitGlobals_location prog
  let ps := ps ++ [(mlit "after stack_remove", Stack prog)]
  let prog := stack_names.compile stack_conf.reg_names prog
  let ps := ps ++ [(mlit "after stack_names", Stack prog)]
  let p := prog.map stack_to_lab.prog_to_section
  let ps := ps ++ [(mlit "after stack_to_lab", Lab p)]
  (ps,bm,c,p)

def to_word_all1 (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × config × List (Nat × Nat × wordLang.prog × metadata) :=
  let (ps,c,p) := to_data_all c p
  let word_conf := c.word_to_word_conf
  let data_conf := c.data_conf
  let data_conf := { data_conf with
    has_fp_ops := 1 < asm_conf.fp_reg_count
    has_fp_tern := asm_conf.ISA = .ARMv7 ∧ 2 < asm_conf.fp_reg_count }
  let p := data_to_word.stubs_md1 data_conf ++ p.map (data_to_word.compile_part data_conf)
  let ps := ps ++ [(mlit "after data_to_word", Word p)]
  let (p,ps) := word_internal_all asm_conf ps p
  let reg_count := asm_conf.reg_count - (5 + asm_conf.avoid_regs.length)
  let alg := word_conf.reg_alg
  let (n_oracles,col) := word_to_word.next_n_oracle p.length word_conf.col_oracle
  let p := (ZIP (p,n_oracles)).map fun ((name,argc,prog,md),col_opt) =>
    (name,argc,word_remove.remove_must_terminate
      (word_alloc.word_alloc (isa_bits asm_conf) name asm_conf alg reg_count prog col_opt),md)
  let ps := ps ++ [(mlit "after word_alloc (and remove_must_terminate)", Word p)]
  let c := { c with word_to_word_conf.col_oracle := col }
  (ps,c,p)

def to_bvi_all1 (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × config × List (Nat × Nat × bvi.exp × metadata) :=
  let (ps,c,p) := to_bvl_all c p
  let start := c.clos_conf.start
  let c0 := c.bvl_conf
  let limit := c0.inline_size_limit
  let split_seq := c0.split_main_at_seq
  let cut_size := c0.exp_cut
  let (inlines,prog1) := bvl_inline.tick_compile_prog limit .LN p
  let prog := prog1.map fun (name,arity,e,md) =>
    (name,arity,HD (bvl_inline.remove_ticks [e]),md)
  let ps := ps ++ [(mlit "after bvl_inline and remove_ticks", Bvl prog)]
  let prog := prog.map fun (name,arity,e,md) => (name,arity,bvl_inline.let_op_sing e,md)
  let ps := ps ++ [(mlit "after let_op_sing", Bvl prog)]
  let prog := prog.map fun (name,arity,e,md) =>
    (name,arity,bvl_handle.compile_any split_seq cut_size arity e,md)
  let ps := ps ++ [(mlit "after bvl_handle", Bvl prog)]
  let (loc,code,n1) := bvl_to_bvi.compile_prog start 0 prog
  let (n2,code2) := bvi_tailrec.compile_prog c0.do_tailrec (bvl_num_stubs + 2) code
  let (n3,code3) := bvi_tmc.compile_prog c0.do_tmc (bvl_num_stubs + 3) code2
  let (bvi_inlines,code') := bvi_inline.compile_prog code3
  let q := (loc,code',inlines,bvi_inlines,n1,n2,n3)
  let (s,p,l,bl,n1,n2,n3) := q
  let ps := ps ++ [(mlit "after bvl_to_bvi", Bvi code)]
  let ps := ps ++ [(mlit "after bvi_tailrec", Bvi code2)]
  let ps := ps ++ [(mlit "after bvi_tmc", Bvi code3)]
  let ps := ps ++ [(mlit "after bvi_inline", Bvi code')]
  let c := { c with clos_conf := { c.clos_conf with start := s } }
  let c := { c with bvl_conf := { c.bvl_conf with
    inlines := l, bvi_inlines := bl, next_name1 := n1, next_name2 := n2, next_name3 := n3 } }
  (ps,c,p)

def to_bvl_all1 (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × config × List (Nat × Nat × bvl.exp × metadata) :=
  let (ps,c,es0) := to_clos_all c p
  let c0 := c.clos_conf
  let es := clos_mti.compile c0.do_mti c0.max_app es0
  let ps := ps ++ [(mlit "after clos_mti", Clos es [])]
  let loc := c0.next_loc + max 1 es.length
  let loc := if loc % 2 = 0 then loc else loc + 1
  let (n,es) := clos_number.renumber_code_locs_list loc es
  let ps := ps ++ [(mlit "after clos_number", Clos es [])]
  let (kc,es) := clos_known.compile c0.known_conf es
  let ps := ps ++ [(mlit "after clos_known", Clos es [])]
  let (es,g,aux) := clos_call.compile c0.do_call es
  let ps := ps ++ [(mlit "after clos_call", Clos es (add_metadata empty_metadata aux))]
  let prog := clos_to_bvl.chain_exps c0.next_loc es ++ add_metadata empty_metadata aux
  let prog := clos_annotate.compile prog
  let ps := ps ++ [(mlit "after clos_annotate", Clos [] prog)]
  let c1 := { c0 with start := c0.next_loc, next_loc := n, known_conf := kc, call_state := (g,aux) }
  let init_stubs := (sptree.toAList (clos_to_bvl.init_code c1.max_app)).map fun (loc,args,x) =>
    (loc,args,x,Metadata (mlit "bvl_stub") [.Stub])
  let init_globs :=
    [(clos_to_bvl.num_stubs c1.max_app - 2, 2, clos_to_bvl.force_thunk_code, Metadata (mlit "bvl_force") [.Stub]),
     (clos_to_bvl.num_stubs c1.max_app - 1, 0, clos_to_bvl.init_globals c1.max_app (clos_to_bvl.num_stubs c1.max_app + c1.start),
       Metadata (mlit "bvl_init") [.Stub])]
  let comp_progs := clos_to_bvl.compile_prog c1.max_app prog
  let prog' := init_stubs ++ init_globs ++ comp_progs
  let ps := ps ++ [(mlit "after clos_to_bvl", Bvl prog')]
  let c2 := { c1 with start := clos_to_bvl.num_stubs c1.max_app - 1 }
  let p := clos_to_bvl.code_sort prog'
  let c := { c with clos_conf := c2 }
  (ps, c, p)

theorem to_flat_all_eq : to_flat_all = to_flat_all1 := rfl
theorem to_lab_all_eq : to_lab_all = to_lab_all1 := rfl
theorem to_word_all_eq : to_word_all = to_word_all1 := by
  unfold to_word_all to_word_all1; rw [← data_to_word.stubs_md_eq]
theorem to_bvi_all_eq : to_bvi_all = to_bvi_all1 := rfl
theorem to_bvl_all_eq : to_bvl_all = to_bvl_all1 := rfl
theorem remove_ticks_ne (e : bvl.exp) : ml_translator.PRECONDITION (bvl_inline.remove_ticks [e] ≠ []) := by
  unfold ml_translator.PRECONDITION; simp [bvl_inline.remove_ticks, bvl_inline.remove_ticks_list]
instance : Nonempty any_prog := ⟨.Source []⟩
end backend_passes
