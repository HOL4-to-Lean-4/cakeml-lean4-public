import CakeML.Compiler.Backend.Backend

noncomputable section

namespace Aux.M16PartB

theorem zip_eq {α β : Type} (xs : List α) (ys : List β) :
    HOL.ZIP (xs, ys) = xs.zip ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [HOL.ZIP]
  | cons x xs ih => cases ys <;> simp [HOL.ZIP, ih]

end Aux.M16PartB

namespace backend_passes

open Classical HOL
open asm (asm_config arch_wordsize isa_bits)
open backend (config attach_bitmaps)
open backend_common (metadata metadata_size Metadata add_metadata empty_metadata bvl_num_stubs)
open mlstring (mlstring mlit)
open misc (app_list)

/- HOL4: Datatype:
  any_prog = Source (ast$dec list)
           | Flat (flatLang$exp list)
           | Clos (closLang$exp list) ((num # num # closLang$exp # metadata) list)
           | Bvl ((num # num # bvl$exp # metadata) list)
           | Bvi ((num # num # bvi$exp # metadata) list)
           | Data ((num # num # dataLang$prog # metadata) list)
           | Word ((num # num # wordLang$prog # metadata) list)
           | Stack ((num # stackLang$prog # metadata) list)
           | Lab (sec list)
End -/
inductive any_prog where
  | Source : List ast.dec → any_prog
  | Flat : List flatLang.exp → any_prog
  | Clos : List closLang.exp → List (Nat × Nat × closLang.exp × metadata) → any_prog
  | Bvl : List (Nat × Nat × bvl.exp × metadata) → any_prog
  | Bvi : List (Nat × Nat × bvi.exp × metadata) → any_prog
  | Data : List (Nat × Nat × dataLang.prog × metadata) → any_prog
  | Word : List (Nat × Nat × wordLang.prog × metadata) → any_prog
  | Stack : List (Nat × stackLang.prog × metadata) → any_prog
  | Lab : List labLang.sec → any_prog
  deriving Nonempty

export any_prog (Source Flat Clos Bvl Bvi Data Word Stack Lab)

/- HOL4: (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Source a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Flat a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f0 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Clos a0 a1) f f0 f1 f2 f3 f4 f5 f6 f7 = f1 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Bvl a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f2 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Bvi a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f3 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Data a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f4 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Word a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f5 a0) ∧
  (∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Stack a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f6 a0) ∧
  ∀a0 f f0 f1 f2 f3 f4 f5 f6 f7. any_prog_CASE (Lab a0) f f0 f1 f2 f3 f4 f5 f6 f7 = f7 a0 -/
def any_prog_CASE {α : Type} (p : any_prog)
    (f : List ast.dec → α)
    (f0 : List flatLang.exp → α)
    (f1 : List closLang.exp → List (Nat × Nat × closLang.exp × metadata) → α)
    (f2 : List (Nat × Nat × bvl.exp × metadata) → α)
    (f3 : List (Nat × Nat × bvi.exp × metadata) → α)
    (f4 : List (Nat × Nat × dataLang.prog × metadata) → α)
    (f5 : List (Nat × Nat × wordLang.prog × metadata) → α)
    (f6 : List (Nat × stackLang.prog × metadata) → α)
    (f7 : List labLang.sec → α) : α :=
  match p with
  | Source x => f x
  | Flat x => f0 x
  | Clos x y => f1 x y
  | Bvl x => f2 x
  | Bvi x => f3 x
  | Data x => f4 x
  | Word x => f5 x
  | Stack x => f6 x
  | Lab x => f7 x

/- HOL4: (∀a0. any_prog_size (Source a0) = 1 + list_size dec_size a0) ∧
  (∀a0. any_prog_size (Flat a0) = 1 + list_size exp_size a0) ∧
  (∀a0 a1.
     any_prog_size (Clos a0 a1) =
     1 +
     (list_size exp_size a0 + list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size exp_size metadata_size))) a1)) ∧
  (∀a0.
     any_prog_size (Bvl a0) =
     1 + list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size exp_size metadata_size))) a0) ∧
  (∀a0.
     any_prog_size (Bvi a0) =
     1 + list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size exp_size metadata_size))) a0) ∧
  (∀a0.
     any_prog_size (Data a0) =
     1 + list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size prog_size metadata_size))) a0) ∧
  (∀a0.
     any_prog_size (Word a0) =
     1 + list_size (pair_size (λx. x) (pair_size (λx. x) (pair_size prog_size metadata_size))) a0) ∧
  (∀a0. any_prog_size (Stack a0) = 1 + list_size (pair_size (λx. x) (pair_size prog_size metadata_size)) a0) ∧
  ∀a0. any_prog_size (Lab a0) = 1 + list_size sec_size a0 -/
def any_prog_size (p : any_prog) : Nat :=
  let parts {α : Type} (size : α → Nat) :=
    list_size (pair_size id (pair_size id (pair_size size metadata_size)))
  match p with
  | Source ds => 1 + list_size ast.dec_size ds
  | Flat es => 1 + list_size flatLang.exp_size es
  | Clos es fs => 1 + (list_size closLang.exp_size es + parts closLang.exp_size fs)
  | Bvl fs => 1 + parts bvl.exp_size fs
  | Bvi fs => 1 + parts bvi.exp_size fs
  | Data fs => 1 + parts dataLang.prog_size fs
  | Word fs => 1 + parts wordLang.prog_size fs
  | Stack fs => 1 + list_size (pair_size id (pair_size stackLang.prog_size metadata_size)) fs
  | Lab ss => 1 + list_size labLang.sec_size ss

/- HOL4: (∀a. any_prog_ABS (any_prog_REP a) = a) ∧ ∀r. (λx. T) r ⇔ any_prog_REP (any_prog_ABS r) = r -/
opaque any_prog_bij : HOL.Aux.DatatypeBijection
    (List ast.dec ⊕ List flatLang.exp ⊕ closLang.clos_prog ⊕
     List (Nat × Nat × bvl.exp × metadata) ⊕ List (Nat × Nat × bvi.exp × metadata) ⊕
     List (Nat × Nat × dataLang.prog × metadata) ⊕ List (Nat × Nat × wordLang.prog × metadata) ⊕
     List (Nat × stackLang.prog × metadata) ⊕ List labLang.sec) any_prog := {
  abs := fun
    | .inl p => Source p
    | .inr (.inl p) => Flat p
    | .inr (.inr (.inl (ds,fs))) => Clos ds fs
    | .inr (.inr (.inr (.inl p))) => Bvl p
    | .inr (.inr (.inr (.inr (.inl p)))) => Bvi p
    | .inr (.inr (.inr (.inr (.inr (.inl p))))) => Data p
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => Word p
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) => Stack p
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p))))))) => Lab p
  rep := fun
    | Source p => .inl p
    | Flat p => .inr (.inl p)
    | Clos ds fs => .inr (.inr (.inl (ds,fs)))
    | Bvl p => .inr (.inr (.inr (.inl p)))
    | Bvi p => .inr (.inr (.inr (.inr (.inl p))))
    | Data p => .inr (.inr (.inr (.inr (.inr (.inl p)))))
    | Word p => .inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))
    | Stack p => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
    | Lab p => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))
  abs_rep := by intro p; cases p <;> rfl
  rep_abs := by
    intro r
    rcases r with s | (f | (c | (l | (i | (d | (w | (t | b))))))) <;> rfl
}

/- HOL4: ∀a. any_prog_ABS (any_prog_REP a) = a -/
def any_prog_ABS := any_prog_bij.abs

/- HOL4: ∀r. (λx. T) r ⇔ any_prog_REP (any_prog_ABS r) = r -/
def any_prog_REP := any_prog_bij.rep

/- HOL4: any_prog_CONS = any_prog_ABS -/
abbrev any_prog_CONS := any_prog_ABS

/- HOL4: Definition to_flat_all_def:
  to_flat_all (c:config) p =
    let ps = [] in
    let ps = ps ++ [(«original source code»,Source p)] in
    let p = source_eval_init$compile_decs p in
    let ps = ps ++ [(«after source_eval_init»,Source p)] in
    let p = source_dce$compile_decs p in
    let ps = ps ++ [(«after source_dce»,Source p)] in
    let p = source_let$compile_decs p in
    let ps = ps ++ [(«after source_let»,Source p)] in
    let p = source_lift_consts$compile_decs p in
    let ps = ps ++ [(«after source_lift_consts»,Source p)] in
    let (c',p) = source_to_flat$compile_prog c.source_conf p in
    let ps = ps ++ [(«after source_to_flat»,Flat p)] in
    let p = flat_ticks$remove_ticks_decs p in
    let ps = ps ++ [(«after flat_ticks»,Flat p)] in
    let p = MAP (flat_pattern$compile_dec c'.pattern_cfg) p in
    let ps = ps ++ [(«after flat_pattern»,Flat p)] in
    let c = c with source_conf := c' in
      ((ps: (mlstring # any_prog) list),c,p)
End -/
def to_flat_all (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × config × List flatLang.exp :=
  let ps := [(mlit "original source code", Source p)]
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
  (ps, { c with source_conf := c' }, p)

/- HOL4: Definition to_clos_all_def:
  to_clos_all (c:config) p =
    let (ps,c,p) = to_flat_all c p in
    let p = flat_to_clos$compile_prog p in
    let ps = ps ++ [(«after flat_to_clos»,Clos p [])] in
      ((ps: (mlstring # any_prog) list),c,p)
End -/
def to_clos_all (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × config × List closLang.exp :=
  let (ps,c,p) := to_flat_all c p
  let p := flat_to_clos.compile_prog p
  let ps := ps ++ [(mlit "after flat_to_clos", Clos p [])]
  (ps,c,p)

/- HOL4: Definition to_bvl_all_def:
  to_bvl_all (c:config) p =
    let (ps,c,es0) = to_clos_all c p in
    let c0 = c.clos_conf in
    let es = clos_mti$compile c0.do_mti c0.max_app es0 in
    let ps = ps ++ [(«after clos_mti»,Clos es [])] in
    let loc = c0.next_loc + MAX 1 (LENGTH es) in
    let loc = if loc MOD 2 = 0 then loc else loc + 1 in
    let (n,es) = clos_number$renumber_code_locs_list loc es in
    let ps = ps ++ [(«after clos_number»,Clos es [])] in
    let (kc,es) = clos_known$compile c0.known_conf es in
    let ps = ps ++ [(«after clos_known»,Clos es [])] in
    let (es,g,aux) = clos_call$compile c0.do_call es in
    let ps = ps ++ [(«after clos_call»,Clos es (add_metadata empty_metadata aux))] in
    let prog = chain_exps c0.next_loc es ++ add_metadata empty_metadata aux in
    let prog = clos_annotate$compile prog in
    let ps = ps ++ [(«after clos_annotate»,Clos [] prog)] in
    let c1 = c0 with
         <|start := c0.next_loc; next_loc := n; known_conf := kc;
           call_state := (g,aux)|> in
    let init_stubs = MAP (λ(loc,args,x). (loc, args, x,
                            Metadata (implode "bvl_stub") [Stub]))
                        (toAList (init_code c1.max_app)) in
    let init_globs =
            [(num_stubs c1.max_app − 2, 2, force_thunk_code,
              Metadata (implode "bvl_force") [Stub]);
             (num_stubs c1.max_app − 1, 0,
              init_globals c1.max_app (num_stubs c1.max_app + c1.start),
              Metadata (implode "bvl_init") [Stub])] in
    let comp_progs = clos_to_bvl$compile_prog c1.max_app prog in
    let prog' = init_stubs ++ init_globs ++ comp_progs in
    let ps = ps ++ [(«after clos_to_bvl»,Bvl prog')] in
    let c2 = c1 with start := num_stubs c1.max_app − 1 in
    let p = code_sort prog' in
    let c = c with clos_conf := c2 in
      ((ps: (mlstring # any_prog) list),c,p)
End -/
def to_bvl_all (c : config) (p : List ast.dec) :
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
  let num_stubs := clos_to_bvl.num_stubs c1.max_app
  let init_globs :=
    [(num_stubs - 2, 2, clos_to_bvl.force_thunk_code, Metadata (mlit "bvl_force") [.Stub]),
     (num_stubs - 1, 0, clos_to_bvl.init_globals c1.max_app (num_stubs + c1.start),
       Metadata (mlit "bvl_init") [.Stub])]
  let comp_progs := clos_to_bvl.compile_prog c1.max_app prog
  let prog' := init_stubs ++ init_globs ++ comp_progs
  let ps := ps ++ [(mlit "after clos_to_bvl", Bvl prog')]
  let c2 := { c1 with start := num_stubs - 1 }
  (ps, { c with clos_conf := c2 }, clos_to_bvl.code_sort prog')

/- HOL4: Definition to_bvi_all_def:
  to_bvi_all (c:config) p =
    let (ps,c,p) = to_bvl_all c p in
    let start = c.clos_conf.start in
    let c0 = c.bvl_conf in
    let limit = c0.inline_size_limit in
    let split_seq = c0.split_main_at_seq in
    let cut_size = c0.exp_cut in
    let (inlines,prog1) = bvl_inline$tick_compile_prog limit LN p in
    let prog = MAP (λ(name,arity,exp,md). (name,arity, HD (remove_ticks [exp]),md)) prog1 in
    let ps = ps ++ [(«after bvl_inline and remove_ticks»,Bvl prog)] in
    let prog = MAP (λ(name,arity,exp,md). (name,arity, let_op_sing exp,md)) prog in
    let ps = ps ++ [(«after let_op_sing»,Bvl prog)] in
    let prog = MAP (λ(name,arity,exp,md). (name,arity,
                       bvl_handle$compile_any split_seq cut_size arity exp,md)) prog in
    let ps = ps ++ [(«after bvl_handle»,Bvl prog)] in
    let (loc,code,n1) = bvl_to_bvi$compile_prog start 0 prog in
    let (n2,code2) = bvi_tailrec$compile_prog c0.do_tailrec (bvl_num_stubs + 2) code in
    let (n3,code3) = bvi_tmc$compile_prog c0.do_tmc (bvl_num_stubs + 3) code2 in
    let (bvi_inlines,code') = bvi_inline$compile_prog code3 in
    let (s,p,l,bl,n1,n2,n3) =
      (loc,code',inlines,bvi_inlines,n1,n2,n3) in
    let ps = ps ++ [(«after bvl_to_bvi»,Bvi code)] in
    let ps = ps ++ [(«after bvi_tailrec»,Bvi code2)] in
    let ps = ps ++ [(«after bvi_tmc»,Bvi code3)] in
    let ps = ps ++ [(«after bvi_inline»,Bvi code')] in
    let c = c with clos_conf updated_by (λc. c with start := s) in
    let c = c with bvl_conf updated_by
      (λc. c with <| inlines := l; bvi_inlines := bl;
                    next_name1 := n1; next_name2 := n2; next_name3 := n3 |>) in
     ((ps: (mlstring # any_prog) list),c,p)
End -/
def to_bvi_all (c : config) (p : List ast.dec) :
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
  let ps := ps ++ [(mlit "after bvl_to_bvi", Bvi code)]
  let ps := ps ++ [(mlit "after bvi_tailrec", Bvi code2)]
  let ps := ps ++ [(mlit "after bvi_tmc", Bvi code3)]
  let ps := ps ++ [(mlit "after bvi_inline", Bvi code')]
  let c := { c with clos_conf.start := loc, bvl_conf := { c0 with
    inlines := inlines, bvi_inlines := bvi_inlines,
    next_name1 := n1, next_name2 := n2, next_name3 := n3 } }
  (ps,c,code')

/- HOL4: Definition to_data_all_def:
  to_data_all (c:config) p =
    let (ps,c,p) = to_bvi_all c p in
    let p = MAP (λ(a,n,e,md). (a,n,FST (compile n (COUNT_LIST n) T [] [e]),md)) p in
    let ps = ps ++ [(«after bvi_to_data»,Data p)] in
    let p = MAP (λ(a,n,e,md). (a,n,FST (data_live$compile e LN),md)) p in
    let ps = ps ++ [(«after data_live»,Data p)] in
    let p = MAP (λ(a,n,e,md). (a,n,data_simp$simp e Skip,md)) p in
    let ps = ps ++ [(«after data_simp»,Data p)] in
    let p = MAP (λ(a,n,e,md). (a,n,data_space$compile e,md)) p in
    let ps = ps ++ [(«after data_space»,Data p)] in
      ((ps: (mlstring # any_prog) list),c,p)
End -/
def to_data_all (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × config × List (Nat × Nat × dataLang.prog × metadata) :=
  let (ps,c,p) := to_bvi_all c p
  let p := p.map fun (a,n,e,md) => (a,n,(bvi_to_data.compile n (COUNT_LIST n) True [] [e]).1,md)
  let ps := ps ++ [(mlit "after bvi_to_data", Data p)]
  let p := p.map fun (a,n,e,md) => (a,n,(data_live.compile e .LN).1,md)
  let ps := ps ++ [(mlit "after data_live", Data p)]
  let p := p.map fun (a,n,e,md) => (a,n,data_simp.simp e .Skip,md)
  let ps := ps ++ [(mlit "after data_simp", Data p)]
  let p := p.map fun (a,n,e,md) => (a,n,data_space.compile e,md)
  let ps := ps ++ [(mlit "after data_space", Data p)]
  (ps,c,p)

/- HOL4: Definition word_internal_all_def:
  word_internal_all asm_conf ps p =
    let two_reg_arith = asm_conf.two_reg_arith in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,word_simp$compile_exp (isa_bits asm_conf) prog,md))) p in
    let ps = ps ++ [(«after word_simp»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,
                     inst_select (isa_bits asm_conf) asm_conf (max_var (isa_bits asm_conf) prog + 1) prog,md))) p in
    let ps = ps ++ [(«after word_inst»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,full_ssa_cc_trans (isa_bits asm_conf) arg_count prog,md))) p in
    let ps = ps ++ [(«after word_ssa»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,remove_dead_prog (isa_bits asm_conf) prog,md))) p in
    let ps = ps ++ [(«after remove_dead in word_ssa»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,word_common_subexp_elim prog,md))) p in
    let ps = ps ++ [(«after word_cse»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,copy_prop prog,md))) p in
    let ps = ps ++ [(«after word_copy»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,
                   three_to_two_reg_prog two_reg_arith prog,md))) p in
    let ps = ps ++ [(«after three_to_two_reg from word_inst»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,remove_unreach prog,md))) p in
    let ps = ps ++ [(«after word_unreach»,Word p)] in
    let p = MAP (λ((name_num,arg_count,prog,md)).
                  ((name_num,arg_count,remove_dead_prog (isa_bits asm_conf) prog,md))) p in
    let ps = ps ++ [(«after remove_dead in word_alloc»,Word p)] in
    (p,ps)
End -/
def word_internal_all (asm_conf : asm_config) (ps : List (mlstring × any_prog))
    (p : List (Nat × Nat × wordLang.prog × metadata)) :
    List (Nat × Nat × wordLang.prog × metadata) × List (mlstring × any_prog) :=
  let two_reg_arith := asm_conf.two_reg_arith
  let bits := isa_bits asm_conf
  let p := p.map fun (n,a,prog,md) => (n,a,word_simp.compile_exp bits prog,md)
  let ps := ps ++ [(mlit "after word_simp", Word p)]
  let p := p.map fun (n,a,prog,md) =>
    (n,a,word_inst.inst_select bits asm_conf (wordLang.max_var bits prog + 1) prog,md)
  let ps := ps ++ [(mlit "after word_inst", Word p)]
  let p := p.map fun (n,a,prog,md) => (n,a,word_alloc.full_ssa_cc_trans bits a prog,md)
  let ps := ps ++ [(mlit "after word_ssa", Word p)]
  let p := p.map fun (n,a,prog,md) => (n,a,word_alloc.remove_dead_prog bits prog,md)
  let ps := ps ++ [(mlit "after remove_dead in word_ssa", Word p)]
  let p := p.map fun (n,a,prog,md) => (n,a,word_cse.word_common_subexp_elim prog,md)
  let ps := ps ++ [(mlit "after word_cse", Word p)]
  let p := p.map fun (n,a,prog,md) => (n,a,word_copy.copy_prop prog,md)
  let ps := ps ++ [(mlit "after word_copy", Word p)]
  let p := p.map fun (n,a,prog,md) =>
    (n,a,word_inst.three_to_two_reg_prog two_reg_arith prog,md)
  let ps := ps ++ [(mlit "after three_to_two_reg from word_inst", Word p)]
  let p := p.map fun (n,a,prog,md) => (n,a,word_unreach.remove_unreach prog,md)
  let ps := ps ++ [(mlit "after word_unreach", Word p)]
  let p := p.map fun (n,a,prog,md) => (n,a,word_alloc.remove_dead_prog bits prog,md)
  let ps := ps ++ [(mlit "after remove_dead in word_alloc", Word p)]
  (p,ps)

/- HOL4: Definition to_word_all_def:
  to_word_all asm_conf (c:config) p =
    let (ps,c,p) = to_data_all c p in
    let word_conf = c.word_to_word_conf in
    let data_conf = c.data_conf in
    let data_conf =
            data_conf with
            <|has_fp_ops := (1 < asm_conf.fp_reg_count);
              has_fp_tern :=
                (asm_conf.ISA = ARMv7 ∧ 2 < asm_conf.fp_reg_count)|> in
    let p = stubs_md data_conf ++ MAP (compile_part data_conf) p in
    let ps = ps ++ [(«after data_to_word»,Word p)] in
    let (p,ps) = word_internal_all asm_conf ps p in
    let reg_count = asm_conf.reg_count − (5 + LENGTH asm_conf.avoid_regs) in
    let alg = word_conf.reg_alg in
    let (n_oracles,col) = next_n_oracle (LENGTH p) word_conf.col_oracle in
    let p = MAP (λ((name_num,arg_count,prog,md),col_opt).
                  ((name_num,arg_count,
                   remove_must_terminate
                     (word_alloc (isa_bits asm_conf) name_num asm_conf alg reg_count prog col_opt),md))) (ZIP (p,n_oracles)) in
    let ps = ps ++ [(«after word_alloc (and remove_must_terminate)»,Word p)] in
    let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
      ((ps: (mlstring # any_prog) list),c,p)
End -/
def to_word_all (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × config × List (Nat × Nat × wordLang.prog × metadata) :=
  let (ps,c,p) := to_data_all c p
  let word_conf := c.word_to_word_conf
  let data_conf := { c.data_conf with
    has_fp_ops := 1 < asm_conf.fp_reg_count
    has_fp_tern := asm_conf.ISA = .ARMv7 ∧ 2 < asm_conf.fp_reg_count }
  let p := data_to_word.stubs_md data_conf ++ p.map (data_to_word.compile_part data_conf)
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

/- HOL4: Definition to_stack_all_def:
  to_stack_all asm_conf (c:config) p =
    let (ps,c,p) = to_word_all asm_conf c p in
    let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
    let ps = ps ++ [(«after word_to_stack»,Stack p)] in
    let c = c with word_conf := c' in
      ((ps: (mlstring # any_prog) list),bm,c,p)
End -/
def to_stack_all (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × List Nat × config × List (Nat × stackLang.prog × metadata) :=
  let (ps,c,p) := to_word_all asm_conf c p
  let (bm,c',_,p) := word_to_stack.compile asm_conf (decide c.stack_conf.perf_calls) p
  let ps := ps ++ [(mlit "after word_to_stack", Stack p)]
  let c := { c with word_conf := c' }
  (ps,bm,c,p)

/- HOL4: Definition to_lab_all_def:
  to_lab_all asm_conf (c:config) p =
    let (ps,bm,c,p) = to_stack_all asm_conf c p in
    let stack_conf = c.stack_conf in
    let data_conf = c.data_conf in
    let max_heap = &(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1) in
    let sp = asm_conf.reg_count - (LENGTH asm_conf.avoid_regs + 3) in
    let offset = asm_conf.addr_offset in
    let prog = stack_rawcall$compile p in
    let ps = ps ++ [(«after stack_rawcall»,Stack prog)] in
    let prog = stack_alloc$compile (arch_wordsize asm_conf.ISA) data_conf prog in
    let ps = ps ++ [(«after stack_alloc»,Stack prog)] in
    let prog = stack_remove$compile (arch_wordsize asm_conf.ISA) stack_conf.jump offset
                 (is_gen_gc data_conf.gc_kind)
                 max_heap sp InitGlobals_location prog in
    let ps = ps ++ [(«after stack_remove»,Stack prog)] in
    let prog = stack_names$compile stack_conf.reg_names prog in
    let ps = ps ++ [(«after stack_names»,Stack prog)] in
    let p = MAP prog_to_section prog in
    let ps = ps ++ [(«after stack_to_lab»,Lab p)] in
      ((ps: (mlstring # any_prog) list),bm:num list,c,p:labLang$prog)
End -/
def to_lab_all (asm_conf : asm_config) (c : config) (p : List ast.dec) :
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

/- HOL4: Definition to_target_all_def:
  to_target_all asm_conf (c:config) p =
    let (ps,bm,c,p) = to_lab_all asm_conf c p in
    let p = filter_skip p in
    let ps = ps ++ [(«after filter_skip»,Lab p)] in
    let p = compile_lab asm_conf c.lab_conf p in
      ((ps: (mlstring # any_prog) list), attach_bitmaps c bm p)
End -/
def to_target_all (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    List (mlstring × any_prog) × Option (List word8 × List Nat × config) :=
  let (ps,bm,c,p) := to_lab_all asm_conf c p
  let p := lab_filter.filter_skip p
  let ps := ps ++ [(mlit "after filter_skip", Lab p)]
  let p := lab_to_target.compile_lab asm_conf c.lab_conf p
  (ps, attach_bitmaps c bm p)

/- HOL4: Definition from_lab_all_def:
  from_lab_all ps asm_conf (c:config) p (bm:num list) =
    let p = filter_skip p in
    let ps = ps ++ [(«after filter_skip»,Lab p)] in
    let p = compile_lab asm_conf c.lab_conf p in
      ((ps: (mlstring # any_prog) list), attach_bitmaps c bm p)
End -/
def from_lab_all (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config)
    (p : labLang.prog) (bm : List Nat) :
    List (mlstring × any_prog) × Option (List word8 × List Nat × config) :=
  let p := lab_filter.filter_skip p
  let ps := ps ++ [(mlit "after filter_skip", Lab p)]
  let p := lab_to_target.compile_lab asm_conf c.lab_conf p
  (ps, attach_bitmaps c bm p)

/- HOL4: Definition from_stack_all_def:
  from_stack_all ps (asm_conf:asm_config) (c:config) p (bm:num list) =
    let stack_conf = c.stack_conf in
    let data_conf = c.data_conf in
    let max_heap = &(2 * max_heap_limit (isa_bits asm_conf) c.data_conf - 1) in
    let sp = asm_conf.reg_count - (LENGTH asm_conf.avoid_regs + 3) in
    let offset = asm_conf.addr_offset in
    let prog = stack_rawcall$compile p in
    let ps = ps ++ [(«after stack_rawcall»,Stack prog)] in
    let prog = stack_alloc$compile (arch_wordsize asm_conf.ISA) data_conf prog in
    let ps = ps ++ [(«after stack_alloc»,Stack prog)] in
    let prog = stack_remove$compile (arch_wordsize asm_conf.ISA) stack_conf.jump offset
                 (is_gen_gc data_conf.gc_kind)
                 max_heap sp InitGlobals_location prog in
    let ps = ps ++ [(«after stack_remove»,Stack prog)] in
    let prog = stack_names$compile stack_conf.reg_names prog in
    let ps = ps ++ [(«after stack_names»,Stack prog)] in
    let p = MAP prog_to_section prog in
    let ps = ps ++ [(«after stack_to_lab»,Lab p)] in
      from_lab_all ps asm_conf c p bm
End -/
def from_stack_all (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config)
    (p : List (Nat × stackLang.prog × metadata)) (bm : List Nat) :
    List (mlstring × any_prog) × Option (List word8 × List Nat × config) :=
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
  from_lab_all ps asm_conf c p bm

/- HOL4: Definition from_word_all_def:
  from_word_all ps asm_conf (c:config) p =
    let (bm,c',fs,p) = word_to_stack$compile asm_conf c.stack_conf.perf_calls p in
    let ps = ps ++ [(«after word_to_stack»,Stack p)] in
    let c = c with word_conf := c' in
      from_stack_all ps asm_conf c p bm
End -/
def from_word_all (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config)
    (p : List (Nat × Nat × wordLang.prog × metadata)) :
    List (mlstring × any_prog) × Option (List word8 × List Nat × config) :=
  let (bm,c',_,p) := word_to_stack.compile asm_conf (decide c.stack_conf.perf_calls) p
  let ps := ps ++ [(mlit "after word_to_stack", Stack p)]
  let c := { c with word_conf := c' }
  from_stack_all ps asm_conf c p bm

/- HOL4: Definition from_word_0_all_def:
  from_word_0_all ps asm_conf (c:config) p =
    let word_conf = c.word_to_word_conf in
    let (p,ps) = word_internal_all asm_conf ps p in
    let reg_count = asm_conf.reg_count − (5 + LENGTH asm_conf.avoid_regs) in
    let alg = word_conf.reg_alg in
    let (n_oracles,col) = next_n_oracle (LENGTH p) word_conf.col_oracle in
    let p = MAP (λ((name_num,arg_count,prog,md),col_opt).
                  ((name_num,arg_count,
                   remove_must_terminate
                     (word_alloc (isa_bits asm_conf) name_num asm_conf alg reg_count prog col_opt),md))) (ZIP (p,n_oracles)) in
    let ps = ps ++ [(«after word_alloc (and remove_must_terminate)»,Word p)] in
    let c = c with word_to_word_conf updated_by (λc. c with col_oracle := col) in
      from_word_all ps asm_conf c p
End -/
def from_word_0_all (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config)
    (p : List (Nat × Nat × wordLang.prog × metadata)) :
    List (mlstring × any_prog) × Option (List word8 × List Nat × config) :=
  let word_conf := c.word_to_word_conf
  let (p,ps) := word_internal_all asm_conf ps p
  let reg_count := asm_conf.reg_count - (5 + asm_conf.avoid_regs.length)
  let alg := word_conf.reg_alg
  let (n_oracles,col) := word_to_word.next_n_oracle p.length word_conf.col_oracle
  let p := (ZIP (p,n_oracles)).map fun ((name,argc,prog,md),col_opt) =>
    (name,argc,word_remove.remove_must_terminate
      (word_alloc.word_alloc (isa_bits asm_conf) name asm_conf alg reg_count prog col_opt),md)
  let ps := ps ++ [(mlit "after word_alloc (and remove_must_terminate)", Word p)]
  let c := { c with word_to_word_conf.col_oracle := col }
  from_word_all ps asm_conf c p

/- HOL4: Definition from_data_all_def:
  from_data_all ps asm_conf c p =
    let data_conf = c.data_conf in
    let word_conf = c.word_to_word_conf in
    let data_conf =
            data_conf with
            <|has_fp_ops := (1 < asm_conf.fp_reg_count);
              has_fp_tern :=
                (asm_conf.ISA = ARMv7 ∧ 2 < asm_conf.fp_reg_count)|> in
    let p = stubs_md data_conf ++ MAP (compile_part data_conf) p in
    let ps = ps ++ [(«after data_to_word»,Word p)] in
      from_word_0_all ps asm_conf c p
End -/
def from_data_all (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config)
    (p : List (Nat × Nat × dataLang.prog × metadata)) :
    List (mlstring × any_prog) × Option (List word8 × List Nat × config) :=
  let data_conf := { c.data_conf with
    has_fp_ops := 1 < asm_conf.fp_reg_count
    has_fp_tern := asm_conf.ISA = .ARMv7 ∧ 2 < asm_conf.fp_reg_count }
  let p := data_to_word.stubs_md data_conf ++ p.map (data_to_word.compile_part data_conf)
  let ps := ps ++ [(mlit "after data_to_word", Word p)]
  from_word_0_all ps asm_conf c p

/- HOL4: Definition any_prog_pp_def:
  any_prog_pp p = case p of
    | Source p => source_to_strs p
    | Flat p => flat_to_strs p
    | Clos decs funs => clos_to_strs (decs,funs)
    | Bvl p => bvl_to_strs p
    | Bvi p => bvi_to_strs p
    | Data p => data_to_strs p
    | Word p => word_to_strs p
    | Stack p => stack_to_strs p
    | Lab p => lab_to_strs p
End -/
def any_prog_pp : any_prog → app_list mlstring
  | Source p => presLang.source_to_strs p
  | Flat p => presLang.flat_to_strs p
  | Clos decs funs => presLang.clos_to_strs (decs,funs)
  | Bvl p => presLang.bvl_to_strs p
  | Bvi p => presLang.bvi_to_strs p
  | Data p => presLang.data_to_strs p
  | Word p => presLang.word_to_strs p
  | Stack p => presLang.stack_to_strs p
  | Lab p => presLang.lab_to_strs p

/- HOL4: Definition pp_with_title_def:
  pp_with_title pp (title,p) acc =
    Append (List [«# »; title; «\n\n»]) $
    Append (pp p) acc
End -/
def pp_with_title {α : Type} (pp : α → app_list mlstring) (entry : mlstring × α)
    (acc : app_list mlstring) : app_list mlstring :=
  let (title,p) := entry
  .Append (.List [mlit "# ", title, mlit "\n\n"]) (.Append (pp p) acc)

/- HOL4: Definition compile_tap_def:
  compile_tap asm_conf (c:config) p =
    if c.tap_conf.explore_flag then
      let (ps,out) = to_target_all asm_conf c p in
        (out, FOLDR (pp_with_title any_prog_pp) Nil ps)
    else (compile asm_conf c p, Nil)
End -/
def compile_tap (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    Option (List word8 × List Nat × config) × app_list mlstring :=
  if c.tap_conf.explore_flag then
    let (ps,out) := to_target_all asm_conf c p
    (out, FOLDR (pp_with_title any_prog_pp) .Nil ps)
  else (backend.compile asm_conf c p, .Nil)

/- HOL4:
  SND (to_flat_all c p) = to_flat c p
-/
theorem to_flat_thm (c : config) (p : List ast.dec) :
    (to_flat_all c p).2 = backend.to_flat c p := by
  rfl

/- HOL4:
  SND (to_clos_all c p) = to_clos c p
-/
theorem to_clos_thm (c : config) (p : List ast.dec) :
    (to_clos_all c p).2 = backend.to_clos c p := by
  rw [backend.to_clos, ← to_flat_thm]
  rfl

/- HOL4:
  SND (to_bvl_all c p ) = to_bvl c p
-/
theorem to_bvl_thm (c : config) (p : List ast.dec) :
    (to_bvl_all c p).2 = backend.to_bvl c p := by
  rw [backend.to_bvl, ← to_clos_thm]
  rfl

/- HOL4:
  SND (to_bvi_all c p) = to_bvi c p
-/
theorem to_bvi_thm (c : config) (p : List ast.dec) :
    (to_bvi_all c p).2 = backend.to_bvi c p := by
  rw [backend.to_bvi, ← to_bvl_thm]
  simp only [to_bvi_all, bvl_to_bvi.compile, bvl_inline.compile_prog, bvl_inline.compile_inc,
    List.map_map]
  rfl

/- HOL4:
  SND (to_data_all (c:config) p) = to_data c p
-/
theorem to_data_thm (c : config) (p : List ast.dec) :
    (to_data_all c p).2 = backend.to_data c p := by
  rw [backend.to_data, ← to_bvi_thm]
  simp only [to_data_all, List.map_map, bvi_to_data.compile_prog, MAP]
  rfl

/- HOL4:
  next_n_oracle n col = (a,b) ⇒ LENGTH a = n
-/
theorem LENGTH_next_n_oracle (n : Nat) (col a b : List (Option (HOL.num_map Nat))) :
    word_to_word.next_n_oracle n col = (a, b) → LENGTH a = n := by
  unfold word_to_word.next_n_oracle
  split
  · next h =>
      rintro he
      cases he
      exact List.length_take_of_le h
  · intro he
    cases he
    exact List.length_replicate

/- HOL4:
  ∀l1 l2 f1 f2.
    LENGTH l1 = LENGTH l2 ⇒
    ZIP (MAP f1 l1,l2) = MAP (λp. (f1 (FST p),SND p)) (ZIP (l1,l2))
-/
theorem ZIP_MAP_1 {α β γ δ : Type} :
    ∀ (l1 : List α) (l2 : List β) (f1 : α → γ) (f2 : δ),
      LENGTH l1 = LENGTH l2 →
        ZIP (MAP f1 l1, l2) = MAP (fun p => (f1 p.1, p.2)) (ZIP (l1, l2)) := by
  intro l1 l2 f1 _ _
  simp only [Aux.M16PartB.zip_eq, MAP, List.zip_map_left]
  rfl

/- HOL4:
  SND (to_word_all asm_conf (c:config) p) = to_word asm_conf c p
-/
theorem to_word_thm (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    (to_word_all asm_conf c p).2 = backend.to_word asm_conf c p := by
  rw [backend.to_word, ← to_data_thm]
  simp only [to_word_all, word_internal_all, data_to_word.compile, data_to_word.compile_0,
    word_to_word.compile, List.map_map, List.length_map, Aux.M16PartB.zip_eq, List.zip_map_left]

  apply Prod.ext
  · rfl
  · apply List.map_congr_left
    rintro ⟨⟨name, argc, body, md⟩, col⟩ _
    simp only [Function.comp_apply, Prod.map, id_eq, word_to_word.full_compile_single,
      word_to_word.compile_single]

/- HOL4:
  SND (to_stack_all asm_conf (c:config) p) = to_stack asm_conf c p
-/
theorem to_stack_thm (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    (to_stack_all asm_conf c p).2 = backend.to_stack asm_conf c p := by
  rw [backend.to_stack, ← to_word_thm]
  rfl

/- HOL4:
  SND (to_lab_all asm_conf (c:config) p) = to_lab asm_conf c p
-/
theorem to_lab_thm (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    (to_lab_all asm_conf c p).2 = backend.to_lab asm_conf c p := by
  rw [backend.to_lab, ← to_stack_thm]
  rfl

/- HOL4:
  SND (to_target_all asm_conf c p) = to_target asm_conf c p
-/
theorem to_target_thm (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    (to_target_all asm_conf c p).2 = backend.to_target asm_conf c p := by
  rw [backend.to_target, ← to_lab_thm]
  rfl

/- HOL4:
  compile asm_conf c p = SND (to_target_all asm_conf c p)
-/
theorem compile_eq_to_target_all (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    backend.compile asm_conf c p = (to_target_all asm_conf c p).2 := by
  rw [to_target_thm]
  rfl

/- HOL4:
  compile asm_conf c p = FST (compile_tap asm_conf c p)
-/
theorem compile_alt (asm_conf : asm_config) (c : config) (p : List ast.dec) :
    backend.compile asm_conf c p = (compile_tap asm_conf c p).1 := by
  unfold compile_tap
  split
  · exact compile_eq_to_target_all asm_conf c p
  · rfl

end backend_passes

/-! ## More theorems of the script -/

namespace backend_passes
open Classical
open HOL
open asm (asm_config)
open ast (dec)
open backend (config from_data from_lab from_stack from_word_0)
open backend_common (metadata)
open labLang (sec)
open mlstring (mlstring)

/- HOL4: SND (from_lab_all ps asm_conf c p bm) = from_lab asm_conf c p bm -/
theorem from_lab_thm (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config) (p : List sec) (bm : List Nat) :
    Prod.snd (from_lab_all ps asm_conf c p bm) = from_lab asm_conf c p bm := by
  rfl

/- HOL4: SND (from_stack_all ps asm_conf c p bm) = from_stack asm_conf c p bm -/
theorem from_stack_thm (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config) (p : List (Nat × stackLang.prog × metadata)) (bm : List Nat) :
    Prod.snd (from_stack_all ps asm_conf c p bm) = from_stack asm_conf c p bm := by
  rfl

/- HOL4: SND (from_word_all ps asm_conf c p) = from_word asm_conf c p -/
theorem from_word_thm (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × wordLang.prog × metadata)) :
    Prod.snd (from_word_all ps asm_conf c p) = backend.from_word asm_conf c p := by
  rfl

/- HOL4: SND (from_word_0_all ps asm_conf c p) = from_word_0 asm_conf c p -/
theorem from_word_0_thm (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × wordLang.prog × metadata)) :
    Prod.snd (from_word_0_all ps asm_conf c p) = from_word_0 asm_conf c p := by
  simp only [from_word_0_all, from_word_thm, backend.from_word_0, word_internal_all,
    word_to_word.compile, List.map_map, List.length_map, Aux.M16PartB.zip_eq, List.zip_map_left]
  apply congrArg (backend.from_word _ _)
  apply List.map_congr_left
  rintro ⟨⟨name, argc, body, md⟩, col⟩ _
  rfl

/- HOL4: SND (from_data_all ps asm_conf c p) = from_data asm_conf c p -/
theorem from_data_thm (ps : List (mlstring × any_prog)) (asm_conf : asm_config) (c : config) (p : List (Nat × Nat × dataLang.prog × metadata)) :
    Prod.snd (from_data_all ps asm_conf c p) = from_data asm_conf c p := by
  simp only [from_data_all, from_word_0_thm, backend.from_data_thm, data_to_word.compile_0]

/- HOL4: to_target_all asm_conf c p = (let (ps,c',p) = to_data_all c p in from_data_all ps asm_conf c' p) -/
theorem to_data_all_from_data_all_correctness (asm_conf : asm_config) (c : config) (p : List dec) :
    to_target_all asm_conf c p =
      let (ps, (c', p)) := to_data_all c p;
      from_data_all ps asm_conf c' p := by
  rfl

/- HOL4: LENGTH (FST (to_target_all asm_conf c p)) = 44 -/
theorem number_of_passes (asm_conf : asm_config) (c : config) (p : List dec) :
    LENGTH (Prod.fst (to_target_all asm_conf c p)) = 44 := by
  simp only [LENGTH, to_target_all, to_lab_all, to_stack_all, to_word_all, word_internal_all,
    to_data_all, to_bvi_all, to_bvl_all, to_clos_all, to_flat_all, List.length_append,
    List.length_cons, List.length_nil]

end backend_passes
