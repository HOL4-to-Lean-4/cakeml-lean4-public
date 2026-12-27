import CakeML.Compiler.Backend.Backend
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace shift_lit_test
open HOL
open ast (App Arith Con Dlet Dmod Fun Ident Lit Lsl NoLocs Opapp Pany Pvar Shift W64 Word64 WordT arith dec exp locs op pat prim_type shift word_size)
open mlstring (implode mlstring)

/- HOL4: shift_prog =
  [Dmod «Word64»
     [Dlet NoLocs (Pvar «<<»)
        (Fun «a» (Fun «b» (App (Arith (Shift Lsl) (WordT W64)) [Var (Short «a»); Var (Short «b»)])))];
   Dlet NoLocs (Pvar «f»)
     (Fun «w» (App Opapp [App Opapp [Var (Long «Word64» (Short «<<»)); Var (Short «w»)]; Lit (Word64 3w)]));
   Dlet NoLocs (Pvar «g») (Fun «w» (App (Arith (Shift Lsl) (WordT W64)) [Var (Short «w»); Lit (Word64 5w)]));
   Dlet NoLocs Pany
     (Con NONE [App Opapp [Var (Short «f»); Lit (Word64 1w)]; App Opapp [Var (Short «g»); Lit (Word64 1w)]])] -/
def shift_prog : List dec :=
  [Dmod (implode (lit "Word64"))
      [Dlet NoLocs (Pvar (implode (lit "<<")))
          (Fun (implode (lit "a"))
            (Fun (implode (lit "b"))
              (App (Arith (Shift Lsl) (WordT W64))
                [Ident («namespace».Short (implode (lit "a"))), Ident («namespace».Short (implode (lit "b")))])))],
    Dlet NoLocs (Pvar (implode (lit "f")))
      (Fun (implode (lit "w"))
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "Word64")) («namespace».Short (implode (lit "<<")))),
                Ident («namespace».Short (implode (lit "w")))],
            Lit (Word64 (n2w 3))])),
    Dlet NoLocs (Pvar (implode (lit "g")))
      (Fun (implode (lit "w"))
        (App (Arith (Shift Lsl) (WordT W64)) [Ident («namespace».Short (implode (lit "w"))), Lit (Word64 (n2w 5))])),
    Dlet NoLocs Pany
      (Con none
        [App Opapp [Ident («namespace».Short (implode (lit "f"))), Lit (Word64 (n2w 1))],
          App Opapp [Ident («namespace».Short (implode (lit "g"))), Lit (Word64 (n2w 1))]])]

end shift_lit_test

namespace Aux.M16PartZA
open HOL shift_lit_test
open mlstring (implode)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem init_eq : source_eval_init.compile_decs shift_prog =
    source_eval_init.prelude :: shift_prog := by
  simp [shift_prog, source_eval_init.compile_decs, source_eval_init.compile_dec,
    source_eval_init.compile_pat, source_eval_init.compile_exp, source_eval_init.rename_id,
    source_eval_init.rename, mlstring.explode_implode]
  decide

open source_let in
theorem let_eq : source_let.compile_decs shift_prog = shift_prog := by
  simp [shift_prog, compile_decs, lift_lets, lift_let, dest_Let, dest_Letrec]

open source_lift_consts in
theorem lift_eq : source_lift_consts.compile_decs shift_prog = shift_prog := by
  simp [shift_prog, compile_decs, compile_dec, annotate_exp, annotate_exps, lower_exp,
    lift_exp, lift_exps, is_Fun, tree_exp, rename_var, allow_lift, is_lit_shift, is_word64_lit,
    is_shift_call, is_shift_name, mlstring.mlit, make_local, FLOOKUP, fdomsub, DRESTRICT,
    FEMPTY]

open source_dce in
theorem dce_eq : source_dce.compile_decs (source_eval_init.prelude :: shift_prog) =
    shift_prog := by
  have hf : open_free_decs (source_eval_init.prelude :: shift_prog) := by
    simp [shift_prog, source_eval_init.prelude, source_eval_init.init_body,
      source_eval_init.eval_body, source_eval_init.eval_fail, open_free_decs, open_free_dec,
      no_Open, ast.every_exp, is_Open, EVERY]
  rw [source_dce.compile_decs, if_neg (not_not.mpr hf)]
  have fg : lit "f" ≠ lit "g" := by decide
  have z (x y : mlstring.mlstring) :
      (DRESTRICT (FUPDATE FEMPTY (x, ())) (COMPL (INSERT x EMPTY))).look y = none := by
    by_cases hy : y = x <;> simp [Aux.look_DRESTRICT, Aux.look_FUPDATE, COMPL, INSERT, EMPTY, hy, FEMPTY]
  have zz (x y n : mlstring.mlstring) :
      (DRESTRICT (DRESTRICT (FUPDATE (FUPDATE FEMPTY (x, ())) (y, ()))
        (COMPL (INSERT y EMPTY))) (COMPL (INSERT x EMPTY))).look n = none := by
    by_cases hx : n = x <;> by_cases hy : n = y <;>
      simp [Aux.look_DRESTRICT, Aux.look_FUPDATE, COMPL, INSERT, EMPTY, hx, hy, FEMPTY]
  simp [shift_prog, source_eval_init.prelude, dce_decs, dce_dec, can_remove, pure_exp,
    pure_exp_list, pure_op, alloc_app, alloc_op, total_pat, total_pat_list, EVERY,
    is_used, ast.pat_bindings, ast.pats_bindings, union_names, Aux.look_FUNION, z, zz,
    update_names, dec_binds, free_vars_dec, free_vars, free_vars_list, add_name, delete_names,
    delete_name, strip_mod, lookup_mod, insert_mod, upd_alist, empty_names, ALOOKUP,
    prune_dec, prune_pat, FDOM, Aux.look_FUPDATE, fdomsub, Aux.look_DRESTRICT, fg,
    COMPL, INSERT, EMPTY, misc.append, misc.append_aux, misc.SmartAppend,
    has_Denv_dec, has_Denv_decs]

open flat_to_clos flatLang ast in
theorem nops (n : Nat) (es : List flatLang.exp) :
    (dest_nop (GlobalVarAlloc n) es = none ∧ dest_nop (GlobalVarInit n) es = none ∧
     dest_nop (GlobalVarLookup n) es = none) := by
  simp [dest_nop]

open flat_to_clos flatLang ast in
theorem src_nops (es : List flatLang.exp) :
    dest_nop (Src Opref) es = none ∧ dest_nop (Src Opapp) es = none ∧
    dest_nop (Src (Arith (Shift Lsl) (WordT W64))) es = none := by
  simp [dest_nop]

open flat_to_clos in
theorem compile_app (m : List (Option mlstring.mlstring)) (t : backend_common.tra)
    (o : flatLang.op) (es : List flatLang.exp) (h : dest_nop o es = none) :
    compile m [.App t o es] = [compile_op t o (compile m es.reverse)] := by
  rw [compile]
  split <;> simp_all [REVERSE]

open pattern_comp in
theorem any_tree :
    comp [(pattern_semantics.Any, 0)] = pattern_semantics.Leaf 0 := by
  simp [comp, move_const_up, take_until_Any, is_Any, LENGTH, EXISTS, is_Or_row,
    FILTER, is_const_row, insert_Any, pats_to_code, mk_If, is_True, pat_to_guard]

open flat_pattern in
theorem short_name (s : mlstring.mlstring) (h : mlstring.strlen s < 2) :
    dec_name_to_num s = 0 := by
  rw [dec_name_to_num, if_pos h]

open flat_pattern in
theorem shift_name : dec_name_to_num (implode (lit "<<")) = 0 := by
  rw [dec_name_to_num, if_neg (by decide), if_neg (by decide)]

theorem join_shift :
    mlstring.concat [implode (lit "Word64"), source_to_flat.str_sep, implode (lit "<<")] =
    implode (lit "Word64_<<") := by
  simp [mlstring.concat_thm, source_to_flat.str_sep, mlstring.mlit, MAP, mlstring.explode_implode]
  rfl

end Aux.M16PartZA

namespace shift_lit_test
open HOL
open ast (Arith Lsl Opapp Opref Shift W64 Word64 WordT arith dec prim_type shift word_size)
open backend (prim_src_config to_clos to_flat)
open backend_common (None SourceLoc tra)
open closLang (AllocGlobal BlockOp Const ConstWord64 Constant Fn GlobOp Global IntOp MemOp Op Ref SetGlobal Var WordOp WordShift WordShiftVar block_op const glob_op int_op mem_op word_op)
open flatLang (Con Fun GlobalVarAlloc GlobalVarInit GlobalVarLookup Lit Src Var_local)
open mlstring (implode mlstring)

/- HOL4: SND (to_flat (c with source_conf := prim_src_config) shift_prog) =
  [Let (SourceLoc 2 2 1 1 ▷ 1) NONE (App (SourceLoc 2 2 1 1 ▷ 1) (GlobalVarAlloc 4) []) (Con (SourceLoc 2 2 1 1 ▷ 1) NONE []);
   App None (GlobalVarInit 0) [App None (Src Opref) [Con None NONE []]];
   Let None (SOME «..%») (Fun «Word64_<<» «a» (Fun «Word64_<<» «b» (App None (Src (Arith (Shift Lsl) (WordT W64))) [Var_local None «a»; Var_local None «b»])))
     (Let None (SOME «<<») (Var_local None «..%») (App None (GlobalVarInit 1) [Var_local None «<<»]));
   Let None (SOME «..%») (Fun «f» «w» (App None (Src (Arith (Shift Lsl) (WordT W64))) [Var_local None «w»; Lit None (Word64 3w)]))
     (Let None (SOME «f») (Var_local None «..%») (App None (GlobalVarInit 2) [Var_local None «f»]));
   Let None (SOME «..%») (Fun «g» «w» (App None (Src (Arith (Shift Lsl) (WordT W64))) [Var_local None «w»; Lit None (Word64 5w)]))
     (Let None (SOME «g») (Var_local None «..%») (App None (GlobalVarInit 3) [Var_local None «g»]));
   Let None (SOME «..%»)
     (Con None NONE
        [App None (Src Opapp) [App None (GlobalVarLookup 2) []; Lit None (Word64 1w)];
         App None (Src Opapp) [App None (GlobalVarLookup 3) []; Lit None (Word64 1w)]]) (Con None NONE [])] -/
theorem to_flat_shift_lit (c : backend.config) :
    Prod.snd (to_flat { c with source_conf := prim_src_config } shift_prog) =
      [flatLang.Let (backend_common.Cons (SourceLoc 2 2 1 1) 1) none
          (flatLang.App (backend_common.Cons (SourceLoc 2 2 1 1) 1) (GlobalVarAlloc 4) [])
          (Con (backend_common.Cons (SourceLoc 2 2 1 1) 1) none []),
        flatLang.App None (GlobalVarInit 0) [flatLang.App None (Src Opref) [Con None none []]],
        flatLang.Let None (some (implode (lit "..%")))
          (Fun (implode (lit "Word64_<<")) (implode (lit "a"))
            (Fun (implode (lit "Word64_<<")) (implode (lit "b"))
              (flatLang.App None (Src (Arith (Shift Lsl) (WordT W64)))
                [Var_local None (implode (lit "a")), Var_local None (implode (lit "b"))])))
          (flatLang.Let None (some (implode (lit "<<"))) (Var_local None (implode (lit "..%")))
            (flatLang.App None (GlobalVarInit 1) [Var_local None (implode (lit "<<"))])),
        flatLang.Let None (some (implode (lit "..%")))
          (Fun (implode (lit "f")) (implode (lit "w"))
            (flatLang.App None (Src (Arith (Shift Lsl) (WordT W64)))
              [Var_local None (implode (lit "w")), Lit None (Word64 (n2w 3))]))
          (flatLang.Let None (some (implode (lit "f"))) (Var_local None (implode (lit "..%")))
            (flatLang.App None (GlobalVarInit 2) [Var_local None (implode (lit "f"))])),
        flatLang.Let None (some (implode (lit "..%")))
          (Fun (implode (lit "g")) (implode (lit "w"))
            (flatLang.App None (Src (Arith (Shift Lsl) (WordT W64)))
              [Var_local None (implode (lit "w")), Lit None (Word64 (n2w 5))]))
          (flatLang.Let None (some (implode (lit "g"))) (Var_local None (implode (lit "..%")))
            (flatLang.App None (GlobalVarInit 3) [Var_local None (implode (lit "g"))])),
        flatLang.Let None (some (implode (lit "..%")))
          (Con None none
            [flatLang.App None (Src Opapp) [flatLang.App None (GlobalVarLookup 2) [], Lit None (Word64 (n2w 1))],
              flatLang.App None (Src Opapp) [flatLang.App None (GlobalVarLookup 3) [], Lit None (Word64 (n2w 1))]])
          (Con None none [])] := by
  set_option maxHeartbeats 500000 in
  set_option maxRecDepth 3000 in
  simp only [to_flat, source_to_source.compile, Aux.M16PartZA.init_eq, Aux.M16PartZA.dce_eq,
    Aux.M16PartZA.let_eq, Aux.M16PartZA.lift_eq]
  have ab : lit "a" ≠ lit "b" := by decide
  have fg : lit "g" ≠ lit "f" := by decide
  conv =>
    lhs
    simp [source_to_flat.compile, source_to_flat.compile_prog, prim_src_config,
      primTypes.prim_types_program, source_to_flat.empty_config, source_to_flat.empty_env,
      source_to_flat.compile_decs, source_to_flat.simple_dlet, source_to_flat.lift_env,
      source_to_flat.extend_env, source_to_flat.glob_alloc, source_to_flat.alloc_env_ref,
      source_to_flat.alloc_defs, source_to_flat.make_varls, source_to_flat.compile_pat,
      source_to_flat.compile_exp, source_to_flat.compile_exps, source_to_flat.compile_var,
      source_to_flat.dest_inline, source_to_flat.dest_prim_call, source_to_flat.inline_app,
      source_to_flat.dest_call, source_to_flat.inline_op, source_to_flat.exp_info,
      source_to_flat.astOp_to_flatOp, source_to_flat.tick_n, source_to_flat.join_all_names,
      source_to_flat.join_all_names_aux, shift_prog, ast.pat_bindings, REVERSE, LENGTH,
      «namespace».nsEmpty, «namespace».nsAppend, «namespace».nsBind, «namespace».nsLift,
      «namespace».alist_to_ns, «namespace».nsLookup, ALOOKUP, OPTION_JOIN, OPTION_MAP,
      ab, Ne.symm ab, fg]
    simp [source_to_flat.compile_flat, flat_ticks.remove_ticks_decs, flat_ticks.remove_ticks_exps,
      flat_ticks.remove_ticks_exp, flat_ticks.remove_ticks_pes, MAP, Aux.M16PartZA.join_shift,
      flat_pattern.compile_dec, flat_pattern.compile_exp, flat_pattern.compile_exps,
      flat_pattern.compile_match, flat_pattern.op_sets_globals, flat_pattern.max_dec_name,
      flatLang.pat_bindings, REVERSE, Aux.M16PartZA.shift_name,
      Aux.M16PartZA.short_name (implode (lit "a")) (by decide),
      Aux.M16PartZA.short_name (implode (lit "b")) (by decide),
      Aux.M16PartZA.short_name (implode (lit "f")) (by decide),
      Aux.M16PartZA.short_name (implode (lit "g")) (by decide),
      Aux.M16PartZA.short_name (implode (lit "w")) (by decide),
      MAX, flat_pattern.compile_pats, flat_pattern.compile_pat_rhs, flat_pattern.compile_pat_bindings,
      flat_pattern.naive_pattern_match, flat_pattern.naive_pattern_matches, flatLang.SmartIf,
      flatLang.Bool, backend_common.bool_to_tag, ZIP, MAPi, flat_pattern.encode_pat,
      Aux.M16PartZA.any_tree, flat_pattern.decode_dtree, sptree.lookup, sptree.fromList,
      sptree.insert, flat_pattern.enc_num_to_name, flat_pattern.enc_num_to_name_aux]
  rfl

/- HOL4: SND (to_clos (c with source_conf := prim_src_config) shift_prog) =
  [Let None [Op None (GlobOp AllocGlobal) [Op None (IntOp (Const 1)) []]; Op None (BlockOp (Cons 0)) []] (Op None (GlobOp (SetGlobal 0)) [Var None 1]);
   Let (SourceLoc 2 2 1 1 ▷ 1)
     [Let (SourceLoc 2 2 1 1 ▷ 1) [] (Op (SourceLoc 2 2 1 1 ▷ 1) (GlobOp AllocGlobal) [Op (SourceLoc 2 2 1 1 ▷ 1) (IntOp (Const 4)) []])]
     (Op (SourceLoc 2 2 1 1 ▷ 1) (BlockOp (Cons 0)) []); Op None (GlobOp (SetGlobal 1)) [Op None (MemOp Ref) [Op None (BlockOp (Cons 0)) []]];
   Let None [Fn «Word64_<<» NONE NONE 1 (Fn «Word64_<<» NONE NONE 1 (Op None (WordOp (WordShiftVar W64 Lsl)) [Var None 0; Var None 1]))]
     (Let None [Var None 0] (Op None (GlobOp (SetGlobal 2)) [Var None 0]));
   Let None [Fn «f» NONE NONE 1 (Op None (WordOp (WordShift W64 Lsl 3)) [Var None 0])] (Let None [Var None 0] (Op None (GlobOp (SetGlobal 3)) [Var None 0]));
   Let None [Fn «g» NONE NONE 1 (Op None (WordOp (WordShift W64 Lsl 5)) [Var None 0])] (Let None [Var None 0] (Op None (GlobOp (SetGlobal 4)) [Var None 0]));
   Let None
     [Op None (BlockOp (Cons 0))
        [App None NONE (Op None (GlobOp (Global 4)) []) [Op None (BlockOp (Constant (ConstWord64 1w))) []];
         App None NONE (Op None (GlobOp (Global 3)) []) [Op None (BlockOp (Constant (ConstWord64 1w))) []]]] (Op None (BlockOp (Cons 0)) [])] -/
theorem to_clos_shift_lit (c : backend.config) :
    Prod.snd (to_clos { c with source_conf := prim_src_config } shift_prog) =
      [closLang.Let None
          [Op None (GlobOp AllocGlobal) [Op None (IntOp (Const (int_of_num 1))) []],
            Op None (BlockOp (closLang.Cons 0)) []]
          (Op None (GlobOp (SetGlobal 0)) [Var None 1]),
        closLang.Let (backend_common.Cons (SourceLoc 2 2 1 1) 1)
          [closLang.Let (backend_common.Cons (SourceLoc 2 2 1 1) 1) []
              (Op (backend_common.Cons (SourceLoc 2 2 1 1) 1) (GlobOp AllocGlobal)
                [Op (backend_common.Cons (SourceLoc 2 2 1 1) 1) (IntOp (Const (int_of_num 4))) []])]
          (Op (backend_common.Cons (SourceLoc 2 2 1 1) 1) (BlockOp (closLang.Cons 0)) []),
        Op None (GlobOp (SetGlobal 1)) [Op None (MemOp Ref) [Op None (BlockOp (closLang.Cons 0)) []]],
        closLang.Let None
          [Fn (implode (lit "Word64_<<")) none none 1
              (Fn (implode (lit "Word64_<<")) none none 1
                (Op None (WordOp (WordShiftVar W64 Lsl)) [Var None 0, Var None 1]))]
          (closLang.Let None [Var None 0] (Op None (GlobOp (SetGlobal 2)) [Var None 0])),
        closLang.Let None [Fn (implode (lit "f")) none none 1 (Op None (WordOp (WordShift W64 Lsl 3)) [Var None 0])]
          (closLang.Let None [Var None 0] (Op None (GlobOp (SetGlobal 3)) [Var None 0])),
        closLang.Let None [Fn (implode (lit "g")) none none 1 (Op None (WordOp (WordShift W64 Lsl 5)) [Var None 0])]
          (closLang.Let None [Var None 0] (Op None (GlobOp (SetGlobal 4)) [Var None 0])),
        closLang.Let None
          [Op None (BlockOp (closLang.Cons 0))
              [closLang.App None none (Op None (GlobOp (Global 4)) [])
                  [Op None (BlockOp (Constant (ConstWord64 (n2w 1)))) []],
                closLang.App None none (Op None (GlobOp (Global 3)) [])
                  [Op None (BlockOp (Constant (ConstWord64 (n2w 1)))) []]]]
          (Op None (BlockOp (closLang.Cons 0)) [])] := by
  set_option maxHeartbeats 500000 in
  set_option maxRecDepth 3000 in
  change flat_to_clos.compile_prog (to_flat _ shift_prog).2 = _
  rw [to_flat_shift_lit]
  have ab : lit "a" ≠ lit "b" := by decide
  conv =>
    lhs
    simp [↓ Aux.M16PartZA.compile_app, ab, flat_to_clos.compile_prog, flat_to_clos.compile_decs, flat_to_clos.compile,
      Aux.M16PartZA.compile_app, Aux.M16PartZA.nops, Aux.M16PartZA.src_nops,
      flat_to_clos.compile_op, flat_to_clos.compile_arith,
      flat_to_clos.compile_shift, flat_to_clos.compile_lit, flat_to_clos.arg2,
      flat_to_clos.SmartCons, flat_to_clos.dest_Constants, flat_to_clos.dest_Constant,
      HD, REVERSE, NULL, findi, w2n, n2w, Aux.dimindex_64, BitVec.toNat_ofNat,
      clos_interp.attach_interpreter, clos_interp.compile_init, closLang.has_install_list,
      closLang.has_install]
  rfl

end shift_lit_test
