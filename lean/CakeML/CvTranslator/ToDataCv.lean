import CakeML.Compiler.Backend.BviToData
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.FlatToClos
import CakeML.Compiler.Backend.SourceEvalInit
import CakeML.Compiler.Backend.SourceLet
import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.CvTranslator.CvStd
import CakeML.Prelude.CvInference
import CakeML.Aux.M16PartE.Basics
import CakeML.Aux.M16PartF.Closure
import CakeML.Aux.M16PartG.Compare
import CakeML.Aux.M16PartG.SmartOpCases

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace to_data_cv
open HOL
open ast (Assert Denv Dexn Dlet Dletrec Dlocal Dmod Dopen Dtabbrev Dtype Equality Ident Lannot Log NoLocs Opapp Open Ptannot Tannot arith ast_t dec lit_size locs lop prim_type shape_assert test thunk_op)
open backend_common (None SourceLoc bind_tag bvl_to_bvi_namespaces metadata mk_cons smallnum_op tra)
open bvi (LetCall Return)
open bvi_tailrec (LAST1 assoc_op get_bin_args has_rec_sing is_arith is_rec is_rel rewrite scan_expr_list scan_expr_sing v_ty)
open bvi_tmc (bvi_to_cb_aux call_block)
open bvl_const (case_op_const compile_sing dest_simple)
open bvl_handle (compile_seqs dest_Seq dest_handle_If dest_handle_Let dest_handle_Raise)
open bvl_to_bvi (compile_exps_list compile_exps_sing destLet)
open closLang (AllocGlobal BlockOp Const ElemAt Fn GlobOp IntOp ListAppend MemOp Mult block_op glob_op int_op mem_op pure pure_op word_op)
open clos_annotate (alt_free_sing get_var no_overlap shift_letrec shift_list shift_sing shifted_env)
open clos_call (calls_sing calls_sing_list code_list insert_each)
open clos_fvs (remove_fvs_let remove_fvs_list)
open clos_known (Clos ClosNoInline Impossible Other Tuple clos_approx clos_gen_noinline contains_closures gO_destApx globalOpt inlD_Annotate inlD_LetInline inlD_Nothing inliningDecision isGlobal known_op mk_Ticks val_approx)
open clos_letop (let_op_let let_op_list)
open clos_mti (collect_apps collect_args)
open clos_number (renumber_code_locs renumber_code_locs_list)
open clos_op (MakeBool SmartOp dest_Op dont_lift eq_direct lift_exps)
open clos_ticks (remove_ticks_let)
open clos_to_bvl (build_aux code_for_recc_case code_split compile_exp_list compile_exp_sing free_let num_stubs)
open cv_std (list_mapi)
open db_vars (Shift db_var_set list_mk_Union mk_Union vars_to_list)
open flatLang (GlobalVarInit SmartIf Src Var_local encode_ctor_tag)
open flat_pattern (compile_pats config dec_name_to_num enc_num_to_name max_dec_name op_sets_globals)
open flat_to_clos (SmartCons compile_lit compile_op dest_nop dest_pat join_strings)
open misc (any_el app_list enumerate)
open mlstring (implode mlstring mlstring_size strlen)
open pattern_semantics (Any Ref)
open source_dce (add_name dce_decs long_names lookup_mod strip_mod)
open source_eval_init (rename rename_id)
open source_let (lift_lets)
open source_lift_consts (KeepValue Lift LiftFunctions LiftValues allow_lift annotate_exp annotate_funs bind_all choose_name choose_names delete_all emit_dec emit_value is_Fun is_trivial lift_mode lift_tree maps_disjoint rename_var tree_exp tree_fvs tree_value)
open source_to_flat (Glob Local NoInfo alloc_defs alloc_tags compile_funs empty_env env_id_tuple environment environment_generation_store exp_info extend_env glob_info join_all_names lift_env make_varls next_indices open_compile_env simple_dlet var_name)
open sptree (insert inter lookup subspt union)

/- HOL4: ∀v. (∀v0 v1.
         v = v0::v1 ⇒
         ∀v. v = lift_lets [] v0 ⇒
             (v = NONE ⇒
              (∀v0' v1' v2. v0 = Dlet v0' v1' v2 ⇒ source_let_compile_decs_pre v1) ∧
              (∀v0' v1'. v0 = Dletrec v0' v1' ⇒ source_let_compile_decs_pre v1) ∧
              (∀v0' v1'. v0 = Dtype v0' v1' ⇒ source_let_compile_decs_pre v1) ∧
              (∀v0' v1' v2 v3. v0 = Dtabbrev v0' v1' v2 v3 ⇒ source_let_compile_decs_pre v1) ∧
              (∀v0' v1' v2. v0 = Dexn v0' v1' v2 ⇒ source_let_compile_decs_pre v1) ∧
              (∀v0' v1'. v0 = Dmod v0' v1' ⇒ source_let_compile_decs_pre v1' ∧ source_let_compile_decs_pre v1) ∧
              (∀v0' v1'.
                 v0 = Dlocal v0' v1' ⇒
                 (source_let_compile_decs_pre v0' ∧ source_let_compile_decs_pre v1') ∧ source_let_compile_decs_pre v1) ∧
              (∀v0'. v0 = Denv v0' ⇒ source_let_compile_decs_pre v1) ∧
              ∀v0' v1'. v0 = Dopen v0' v1' ⇒ source_let_compile_decs_pre v1) ∧
             ∀v0. v = SOME v0 ⇒ ∀v0' v1'. v0 = (v0',v1') ⇒ source_let_compile_decs_pre v1) ⇒
      source_let_compile_decs_pre v -/
inductive source_let_compile_decs_pre : List dec → Prop where
  | rule1 : ∀ (v : List dec),
        (∀ (v0 : dec) (v1 : List dec),
            v = v0 :: v1 →
              ∀ (v : Option (List dec × dec)),
                v = lift_lets [] v0 →
                  v = none →
                    ∀ (v0' : locs) (v1' : ast.pat) (v2 : ast.exp), v0 = Dlet v0' v1' v2 → source_let_compile_decs_pre v1) →
          (∀ (v0 : dec) (v1 : List dec),
              v = v0 :: v1 →
                ∀ (v : Option (List dec × dec)),
                  v = lift_lets [] v0 →
                    v = none →
                      ∀ (v0' : locs) (v1' : List (mlstring × mlstring × ast.exp)),
                        v0 = Dletrec v0' v1' → source_let_compile_decs_pre v1) →
            (∀ (v0 : dec) (v1 : List dec),
                v = v0 :: v1 →
                  ∀ (v : Option (List dec × dec)),
                    v = lift_lets [] v0 →
                      v = none →
                        ∀ (v0' : locs) (v1' : List (List mlstring × mlstring × List (mlstring × List ast_t))),
                          v0 = Dtype v0' v1' → source_let_compile_decs_pre v1) →
              (∀ (v0 : dec) (v1 : List dec),
                  v = v0 :: v1 →
                    ∀ (v : Option (List dec × dec)),
                      v = lift_lets [] v0 →
                        v = none →
                          ∀ (v0' : locs) (v1' : List mlstring) (v2 : mlstring) (v3 : ast_t),
                            v0 = Dtabbrev v0' v1' v2 v3 → source_let_compile_decs_pre v1) →
                (∀ (v0 : dec) (v1 : List dec),
                    v = v0 :: v1 →
                      ∀ (v : Option (List dec × dec)),
                        v = lift_lets [] v0 →
                          v = none →
                            ∀ (v0' : locs) (v1' : mlstring) (v2 : List ast_t),
                              v0 = Dexn v0' v1' v2 → source_let_compile_decs_pre v1) →
                  (∀ (v0 : dec) (v1 : List dec),
                      v = v0 :: v1 →
                        ∀ (v : Option (List dec × dec)),
                          v = lift_lets [] v0 →
                            v = none →
                              ∀ (v0' : mlstring) (v1' : List dec), v0 = Dmod v0' v1' → source_let_compile_decs_pre v1') →
                    (∀ (v0 : dec) (v1 : List dec),
                        v = v0 :: v1 →
                          ∀ (v : Option (List dec × dec)),
                            v = lift_lets [] v0 →
                              v = none →
                                ∀ (v0' : mlstring) (v1' : List dec), v0 = Dmod v0' v1' → source_let_compile_decs_pre v1) →
                      (∀ (v0 : dec) (v1 : List dec),
                          v = v0 :: v1 →
                            ∀ (v : Option (List dec × dec)),
                              v = lift_lets [] v0 →
                                v = none → ∀ (v0' v1' : List dec), v0 = Dlocal v0' v1' → source_let_compile_decs_pre v0') →
                        (∀ (v0 : dec) (v1 : List dec),
                            v = v0 :: v1 →
                              ∀ (v : Option (List dec × dec)),
                                v = lift_lets [] v0 →
                                  v = none →
                                    ∀ (v0' v1' : List dec), v0 = Dlocal v0' v1' → source_let_compile_decs_pre v1') →
                          (∀ (v0 : dec) (v1 : List dec),
                              v = v0 :: v1 →
                                ∀ (v : Option (List dec × dec)),
                                  v = lift_lets [] v0 →
                                    v = none →
                                      ∀ (v0' v1' : List dec), v0 = Dlocal v0' v1' → source_let_compile_decs_pre v1) →
                            (∀ (v0 : dec) (v1 : List dec),
                                v = v0 :: v1 →
                                  ∀ (v : Option (List dec × dec)),
                                    v = lift_lets [] v0 →
                                      v = none → ∀ (v0' : mlstring), v0 = Denv v0' → source_let_compile_decs_pre v1) →
                              (∀ (v0 : dec) (v1 : List dec),
                                  v = v0 :: v1 →
                                    ∀ (v : Option (List dec × dec)),
                                      v = lift_lets [] v0 →
                                        v = none →
                                          ∀ (v0' : locs) (v1' : List mlstring),
                                            v0 = Dopen v0' v1' → source_let_compile_decs_pre v1) →
                                (∀ (v0 : dec) (v1 : List dec),
                                    v = v0 :: v1 →
                                      ∀ (v : Option (List dec × dec)),
                                        v = lift_lets [] v0 →
                                          ∀ (v0 : List dec × dec),
                                            v = some v0 →
                                              ∀ (v0' : List dec) (v1' : dec),
                                                v0 = (v0', v1') → source_let_compile_decs_pre v1) →
                                  source_let_compile_decs_pre v

/- HOL4: (∀e. no_Open_alt (Raise e) ⇔ no_Open_alt e) ∧ (∀pes e. no_Open_alt (Handle e pes) ⇔ no_Open_alt e ∧ no_Open_pes pes) ∧
  (∀l. no_Open_alt (Lit l) ⇔ T) ∧ (∀es cn. no_Open_alt (Con cn es) ⇔ no_Open_list es) ∧ (∀v. no_Open_alt (Var v) ⇔ T) ∧
  (∀x e. no_Open_alt (Fun x e) ⇔ no_Open_alt e) ∧ (∀op es. no_Open_alt (App op es) ⇔ no_Open_list es) ∧
  (∀lop e2 e1. no_Open_alt (Log lop e1 e2) ⇔ no_Open_alt e1 ∧ no_Open_alt e2) ∧
  (∀e3 e2 e1. no_Open_alt (If e1 e2 e3) ⇔ no_Open_alt e1 ∧ no_Open_alt e2 ∧ no_Open_alt e3) ∧
  (∀pes e. no_Open_alt (Mat e pes) ⇔ no_Open_alt e ∧ no_Open_pes pes) ∧
  (∀xo e2 e1. no_Open_alt (Let xo e1 e2) ⇔ no_Open_alt e1 ∧ no_Open_alt e2) ∧
  (∀funs e. no_Open_alt (Letrec funs e) ⇔ no_Open_alt e ∧ no_Open_funs funs) ∧
  (∀t e. no_Open_alt (Tannot e t) ⇔ no_Open_alt e) ∧ (∀l e. no_Open_alt (Lannot e l) ⇔ no_Open_alt e) ∧
  (∀path e. no_Open_alt (Open path e) ⇔ F) ∧ (∀sa e. no_Open_alt (Assert e sa) ⇔ no_Open_alt e) ∧
  (no_Open_list [] ⇔ T) ∧ (∀es e. no_Open_list (e::es) ⇔ no_Open_alt e ∧ no_Open_list es) ∧ (no_Open_pes [] ⇔ T) ∧
  (∀pes p e. no_Open_pes ((p,e)::pes) ⇔ no_Open_alt e ∧ no_Open_pes pes) ∧ (no_Open_funs [] ⇔ T) ∧
  ∀x funs f e. no_Open_funs ((f,x,e)::funs) ⇔ no_Open_alt e ∧ no_Open_funs funs -/
mutual
def no_Open_alt : ast.exp → Prop
  | ast.Raise e => no_Open_alt e
  | ast.Handle e pes => no_Open_alt e ∧ no_Open_pes pes
  | ast.Lit l => True
  | ast.Con cn es => no_Open_list es
  | Ident v => True
  | ast.Fun x e => no_Open_alt e
  | ast.App op es => no_Open_list es
  | Log lop e1 e2 => no_Open_alt e1 ∧ no_Open_alt e2
  | ast.If e1 e2 e3 => no_Open_alt e1 ∧ no_Open_alt e2 ∧ no_Open_alt e3
  | ast.Mat e pes => no_Open_alt e ∧ no_Open_pes pes
  | ast.Let xo e1 e2 => no_Open_alt e1 ∧ no_Open_alt e2
  | ast.Letrec funs e => no_Open_alt e ∧ no_Open_funs funs
  | Tannot e t => no_Open_alt e
  | Lannot e l => no_Open_alt e
  | Open path e => False
  | Assert e sa => no_Open_alt e
def no_Open_list : List ast.exp → Prop
  | [] => True
  | e :: es => no_Open_alt e ∧ no_Open_list es
def no_Open_pes : List (ast.pat × ast.exp) → Prop
  | [] => True
  | (p, e) :: pes => no_Open_alt e ∧ no_Open_pes pes
def no_Open_funs : List (mlstring × mlstring × ast.exp) → Prop
  | [] => True
  | (f, x, e) :: funs => no_Open_alt e ∧ no_Open_funs funs
end

/- HOL4: ∀v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀v0' v1'. v0 = (v0',v1') ⇒ ∀v0 v1''. v1 = Long v0 v1'' ⇒ source_dce_add_name_pre (lookup_mod v1' v0) v1'') ⇒
    source_dce_add_name_pre v0 v -/
inductive source_dce_add_name_pre : fmap mlstring Unit × long_names → «namespace».id mlstring mlstring → Prop where
  | rule1 : ∀ (v0 : fmap mlstring Unit × long_names) (v : «namespace».id mlstring mlstring),
        (∀ (v' : (fmap mlstring Unit × long_names) × «namespace».id mlstring mlstring),
            v' = (v0, v) →
              ∀ (v0 : fmap mlstring Unit × long_names) (v1 : «namespace».id mlstring mlstring),
                v' = (v0, v1) →
                  ∀ (v0' : fmap mlstring Unit) (v1' : long_names),
                    v0 = (v0', v1') →
                      ∀ (v0 : mlstring) (v1'' : «namespace».id mlstring mlstring),
                        v1 = «namespace».Long v0 v1'' → source_dce_add_name_pre (lookup_mod v1' v0) v1'') →
          source_dce_add_name_pre v0 v

/- HOL4: (∀locals acc n. free_vars_id locals acc (Short n) = if MEM n locals then acc else add_name acc (Short n)) ∧
  ∀locals acc m id. free_vars_id locals acc (Long m id) = add_name acc (Long m id) -/
def free_vars_id : List mlstring → fmap mlstring Unit × long_names → «namespace».id mlstring mlstring → fmap mlstring Unit × long_names
  | locals, acc, «namespace».Short n =>
    if MEM n locals then acc else add_name acc («namespace».Short n)
  | locals, acc, «namespace».Long m id => add_name acc («namespace».Long m id)

/- HOL4: (∀l. opt_cons NONE l = l) ∧ ∀x l. opt_cons (SOME x) l = x::l -/
def opt_cons {α : Type} : Option α → List α → List α
  | none, l => l
  | some x, l => x :: l

/- HOL4: fun_names [] = [] ∧ ∀x funs f e. fun_names ((f,x,e)::funs) = f::fun_names funs -/
def fun_names {α β : Type} : List (α × β × ast.exp) → List α
  | [] => []
  | (f, x, e) :: funs => f :: fun_names funs

/- HOL4: (∀locals e acc. free_vars_alt locals acc (Raise e) = free_vars_alt locals acc e) ∧
  (∀pes locals e acc.
     free_vars_alt locals acc (Handle e pes) = free_vars_alt_pes locals (free_vars_alt locals acc e) pes) ∧
  (∀locals l acc. free_vars_alt locals acc (Lit l) = acc) ∧
  (∀locals es cn acc. free_vars_alt locals acc (Con cn es) = free_vars_alt_list locals acc es) ∧
  (∀locals id acc. free_vars_alt locals acc (Var id) = free_vars_id locals acc id) ∧
  (∀x locals e acc. free_vars_alt locals acc (Fun x e) = free_vars_alt (x::locals) acc e) ∧
  (∀op locals es acc. free_vars_alt locals acc (App op es) = free_vars_alt_list locals acc es) ∧
  (∀lop locals e2 e1 acc.
     free_vars_alt locals acc (Log lop e1 e2) = free_vars_alt locals (free_vars_alt locals acc e1) e2) ∧
  (∀locals e3 e2 e1 acc.
     free_vars_alt locals acc (If e1 e2 e3) =
     free_vars_alt locals (free_vars_alt locals (free_vars_alt locals acc e1) e2) e3) ∧
  (∀pes locals e acc. free_vars_alt locals acc (Mat e pes) = free_vars_alt_pes locals (free_vars_alt locals acc e) pes) ∧
  (∀xo locals e2 e1 acc.
     free_vars_alt locals acc (Let xo e1 e2) = free_vars_alt (opt_cons xo locals) (free_vars_alt locals acc e1) e2) ∧
  (∀locals funs e acc.
     free_vars_alt locals acc (Letrec funs e) =
     free_vars_alt_funs (fun_names funs ++ locals) (free_vars_alt (fun_names funs ++ locals) acc e) funs) ∧
  (∀t locals e acc. free_vars_alt locals acc (Tannot e t) = free_vars_alt locals acc e) ∧
  (∀locals l e acc. free_vars_alt locals acc (Lannot e l) = free_vars_alt locals acc e) ∧
  (∀path locals e acc. free_vars_alt locals acc (Open path e) = free_vars_alt locals acc e) ∧
  (∀sa locals e acc. free_vars_alt locals acc (Assert e sa) = free_vars_alt locals acc e) ∧
  (∀locals acc. free_vars_alt_list locals acc [] = acc) ∧
  (∀locals es e acc. free_vars_alt_list locals acc (e::es) = free_vars_alt_list locals (free_vars_alt locals acc e) es) ∧
  (∀locals acc. free_vars_alt_pes locals acc [] = acc) ∧
  (∀pes p locals e acc.
     free_vars_alt_pes locals acc ((p,e)::pes) =
     free_vars_alt_pes locals (free_vars_alt (pat_bindings p ++ locals) acc e) pes) ∧
  (∀locals acc. free_vars_alt_funs locals acc [] = acc) ∧
  ∀x locals funs f e acc.
    free_vars_alt_funs locals acc ((f,x,e)::funs) = free_vars_alt_funs locals (free_vars_alt (x::locals) acc e) funs -/
mutual
def free_vars_alt : List mlstring → fmap mlstring Unit × long_names → ast.exp → fmap mlstring Unit × long_names
  | locals, acc, ast.Raise e => free_vars_alt locals acc e
  | locals, acc, ast.Handle e pes => free_vars_alt_pes locals (free_vars_alt locals acc e) pes
  | locals, acc, ast.Lit l => acc
  | locals, acc, ast.Con cn es => free_vars_alt_list locals acc es
  | locals, acc, Ident id => free_vars_id locals acc id
  | locals, acc, ast.Fun x e => free_vars_alt (x :: locals) acc e
  | locals, acc, ast.App op es => free_vars_alt_list locals acc es
  | locals, acc, Log lop e1 e2 => free_vars_alt locals (free_vars_alt locals acc e1) e2
  | locals, acc, ast.If e1 e2 e3 =>
    free_vars_alt locals (free_vars_alt locals (free_vars_alt locals acc e1) e2) e3
  | locals, acc, ast.Mat e pes => free_vars_alt_pes locals (free_vars_alt locals acc e) pes
  | locals, acc, ast.Let xo e1 e2 => free_vars_alt (opt_cons xo locals) (free_vars_alt locals acc e1) e2
  | locals, acc, ast.Letrec funs e =>
    free_vars_alt_funs (APPEND (fun_names funs) locals) (free_vars_alt (APPEND (fun_names funs) locals) acc e) funs
  | locals, acc, Tannot e t => free_vars_alt locals acc e
  | locals, acc, Lannot e l => free_vars_alt locals acc e
  | locals, acc, Open path e => free_vars_alt locals acc e
  | locals, acc, Assert e sa => free_vars_alt locals acc e
def free_vars_alt_list : List mlstring → fmap mlstring Unit × long_names → List ast.exp → fmap mlstring Unit × long_names
  | locals, acc, [] => acc
  | locals, acc, e :: es => free_vars_alt_list locals (free_vars_alt locals acc e) es
def free_vars_alt_pes : List mlstring → fmap mlstring Unit × long_names → List (ast.pat × ast.exp) → fmap mlstring Unit × long_names
  | locals, acc, [] => acc
  | locals, acc, (p, e) :: pes =>
    free_vars_alt_pes locals (free_vars_alt (APPEND (ast.pat_bindings p) locals) acc e) pes
def free_vars_alt_funs : List mlstring → fmap mlstring Unit × long_names → List (mlstring × mlstring × ast.exp) → fmap mlstring Unit × long_names
  | locals, acc, [] => acc
  | locals, acc, (f, x, e) :: funs => free_vars_alt_funs locals (free_vars_alt (x :: locals) acc e) funs
end

/- HOL4: (∀used v.
     (∀v0 v1.
        v = v0::v1 ⇒
        source_dce_dce_decs_pre used v1 ∧
        ∀v. v = dce_decs used v1 ⇒ ∀v0' v1. v = (v0',v1) ⇒ source_dce_dce_dec_pre v1 v0) ⇒
     source_dce_dce_decs_pre used v) ∧
  ∀used v.
    (∀v0 v1. v = Dmod v0 v1 ⇒ source_dce_dce_decs_pre (strip_mod v0 used) v1) ∧
    (∀v0 v1.
       v = Dlocal v0 v1 ⇒
       source_dce_dce_decs_pre used v1 ∧
       ∀v. v = dce_decs used v1 ⇒ ∀v0' v1. v = (v0',v1) ⇒ source_dce_dce_decs_pre v1 v0) ⇒
    source_dce_dce_dec_pre used v -/
mutual
inductive source_dce_dce_decs_pre : fmap mlstring Unit × long_names → List dec → Prop where
  | rule1 : ∀ (used : fmap mlstring Unit × long_names) (v : List dec),
        (∀ (v0 : dec) (v1 : List dec), v = v0 :: v1 → source_dce_dce_decs_pre used v1) →
          (∀ (v0 : dec) (v1 : List dec),
              v = v0 :: v1 →
                ∀ (v : app_list dec × fmap mlstring Unit × long_names),
                  v = dce_decs used v1 →
                    ∀ (v0' : app_list dec) (v1 : fmap mlstring Unit × long_names),
                      v = (v0', v1) → source_dce_dce_dec_pre v1 v0) →
            source_dce_dce_decs_pre used v
inductive source_dce_dce_dec_pre : fmap mlstring Unit × long_names → dec → Prop where
  | rule2 : ∀ (used : fmap mlstring Unit × long_names) (v : dec),
        (∀ (v0 : mlstring) (v1 : List dec), v = Dmod v0 v1 → source_dce_dce_decs_pre (strip_mod v0 used) v1) →
          (∀ (v0 v1 : List dec), v = Dlocal v0 v1 → source_dce_dce_decs_pre used v1) →
            (∀ (v0 v1 : List dec),
                v = Dlocal v0 v1 →
                  ∀ (v : app_list dec × fmap mlstring Unit × long_names),
                    v = dce_decs used v1 →
                      ∀ (v0' : app_list dec) (v1 : fmap mlstring Unit × long_names),
                        v = (v0', v1) → source_dce_dce_decs_pre v1 v0) →
              source_dce_dce_dec_pre used v
end

/- HOL4: (every_tree_value [] ⇔ T) ∧ ∀t ts. every_tree_value (t::ts) ⇔ tree_value t ∧ every_tree_value ts -/
def every_tree_value : List lift_tree → Prop
  | [] => True
  | t :: ts => tree_value t ∧ every_tree_value ts

/- HOL4: (∀m. fupdate_pairs m [] = m) ∧ ∀v m kvs k. fupdate_pairs m ((k,v)::kvs) = fupdate_pairs m⟨k ↦ v⟩ kvs -/
def fupdate_pairs {α β : Type} : fmap α β → List (α × β) → fmap α β
  | m, [] => m
  | m, (k, v) :: kvs => fupdate_pairs (FUPDATE m (k, v)) kvs

/- HOL4: fun_params [] = [] ∧ ∀x funs f e. fun_params ((f,x,e)::funs) = x::fun_params funs -/
def fun_params {α β : Type} : List (β × α × ast.exp) → List α
  | [] => []
  | (f, x, e) :: funs => x :: fun_params funs

/- HOL4: fun_heads [] = [] ∧ ∀x funs f e. fun_heads ((f,x,e)::funs) = (f,x)::fun_heads funs -/
def fun_heads {α β : Type} : List (α × β × ast.exp) → List (α × β)
  | [] => []
  | (f, x, e) :: funs => (f, x) :: fun_heads funs

/- HOL4: pes_pats [] = [] ∧ ∀pes p e. pes_pats ((p,e)::pes) = p::pes_pats pes -/
def pes_pats {α : Type} : List (α × ast.exp) → List α
  | [] => []
  | (p, e) :: pes => p :: pes_pats pes

/- HOL4: ∀mode bound t.
    lift_now mode bound t ⇔
    tree_value t ∧ (mode = LiftValues ∨ mode = LiftFunctions ∧ is_Fun (tree_exp t)) ∧ maps_disjoint (tree_fvs t) bound ∧
    ¬is_trivial (tree_exp t) -/
def lift_now {α : Type} (mode : lift_mode) (bound : fmap mlstring α) (t : lift_tree) : Prop :=
  tree_value t ∧
    (mode = LiftValues ∨ mode = LiftFunctions ∧ is_Fun (tree_exp t)) ∧
      maps_disjoint (tree_fvs t) bound ∧ ¬is_trivial (tree_exp t)

/- HOL4: ∀mode bound t. pick_mode mode bound t = if lift_now mode bound t then LiftFunctions else mode -/
def pick_mode {α : Type} (mode : lift_mode) (bound : fmap mlstring α) (t : lift_tree) : lift_mode :=
  if lift_now mode bound t then LiftFunctions else mode

/- HOL4: ∀b r. lift_finish b r = if b then case r of (e,st) => emit_value e st else r -/
def lift_finish (b : Prop) (r : ast.exp × Nat × List dec × fmap mlstring Unit) : ast.exp × Nat × List dec × fmap mlstring Unit :=
  if b then
    match r with
    | (e, st) => emit_value e st
  else r

/- HOL4: (∀value st ren mode fvs es cn children bound.
     lower_alt mode bound ren st (Lift (Con cn es) fvs value children) =
     (let (es,st') = lifts_alt mode bound ren st children in (Con cn es,st'))) ∧
  (∀x value st ren mode fvs e bound body.
     lower_alt mode bound ren st (Lift (Fun x e) fvs value [body]) =
     (let
        bound' = bound⟨x ↦ ()⟩;
        ren' = ren \\ x;
        (e,st') =
          if is_Fun (tree_exp body) then lower_alt LiftValues bound' ren' st body
          else
            lift_finish (lift_now LiftValues bound' body)
              (lower_alt (pick_mode LiftValues bound' body) bound' ren' st body)
      in
        (Fun x e,st'))) ∧
  (∀value st ren mode fvs funs e children bound body.
     lower_alt mode bound ren st (Lift (Letrec funs e) fvs value (body::children)) =
     (let
        names = fun_names funs
      in
        if mode ≠ KeepValue ∧ maps_disjoint fvs bound then
          (let
             (names1,st') = choose_names bound names st;
             ren' = fupdate_pairs ren (ZIP (names,names1));
             bound' = delete_all names bound;
             (funs1,st'') = funs_alt (bind_all names bound') ren' st' (ZIP (names1,fun_params funs)) children;
             st'³' = emit_dec (Dletrec NoLocs funs1) st''
           in
             lift_finish (lift_now mode bound' body) (lower_alt (pick_mode mode bound' body) bound' ren' st'³' body))
        else
          (let
             bound' = bind_all names bound;
             ren' = delete_all names ren;
             (funs1,st') = funs_alt bound' ren' st (fun_heads funs) children;
             (e,st'') =
               lift_finish (lift_now mode bound' body) (lower_alt (pick_mode mode bound' body) bound' ren' st' body)
           in
             (Letrec funs1 e,st'')))) ∧
  (∀value v st ren mode fvs children bound.
     lower_alt mode bound ren st (Lift (Var v) fvs value children) = (Var (rename_var ren v),st)) ∧
  (∀value st ren op mode fvs es children bound.
     lower_alt mode bound ren st (Lift (App op es) fvs value children) =
     (let
        mode' = if allow_lift op es then mode else KeepValue;
        (es',st') = lifts_alt mode' bound ren st children
      in
        (App op es',st'))) ∧
  (∀value st ren mode lop fvs e2 e1 bound b a.
     lower_alt mode bound ren st (Lift (Log lop e1 e2) fvs value [a; b]) =
     (let
        (e1',st') = lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
        (e2,st'') = lift_finish (lift_now mode bound b) (lower_alt (pick_mode mode bound b) bound ren st' b)
      in
        (Log lop e1' e2,st''))) ∧
  (∀value st ren mode fvs e3 e2 e1 c bound b a.
     lower_alt mode bound ren st (Lift (If e1 e2 e3) fvs value [a; b; c]) =
     (let
        (e1',st') = lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
        (e2',st'') = lift_finish (lift_now mode bound b) (lower_alt (pick_mode mode bound b) bound ren st' b);
        (e3,st'³') = lift_finish (lift_now mode bound c) (lower_alt (pick_mode mode bound c) bound ren st'' c)
      in
        (If e1' e2' e3,st'³'))) ∧
  (∀x value st ren mode fvs e2 e1 bound b a.
     lower_alt mode bound ren st (Lift (Let (SOME x) e1 e2) fvs value [a; b]) =
     (let
        rhs = tree_exp a;
        rhs_fvs = tree_fvs a
      in
        if mode ≠ KeepValue ∧ is_Fun rhs ∧ maps_disjoint rhs_fvs bound then
          (let
             (e1',st') = lower_alt mode bound ren st a;
             (y,st'') = choose_name bound x st';
             st'³' = emit_dec (Dlet NoLocs (Pvar y) e1') st''
           in
             lift_finish (lift_now mode (bound \\ x) b)
               (lower_alt (pick_mode mode (bound \\ x) b) (bound \\ x) ren⟨x ↦ y⟩ st'³' b))
        else
          (let
             (e1',st') = lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
             (e2,st'') =
               lift_finish (lift_now mode bound⟨x ↦ ()⟩ b)
                 (lower_alt (pick_mode mode bound⟨x ↦ ()⟩ b) bound⟨x ↦ ()⟩ (ren \\ x) st' b)
           in
             (Let (SOME x) e1' e2,st'')))) ∧
  (∀value st ren mode fvs e2 e1 bound b a.
     lower_alt mode bound ren st (Lift (Let NONE e1 e2) fvs value [a; b]) =
     (let
        (e1',st') = lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
        (e2,st'') = lift_finish (lift_now mode bound b) (lower_alt (pick_mode mode bound b) bound ren st' b)
      in
        (Let NONE e1' e2,st''))) ∧
  (∀value st ren mode fvs e bound a.
     lower_alt mode bound ren st (Lift (Raise e) fvs value [a]) =
     (let
        (e,st') = lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a)
      in
        (Raise e,st'))) ∧
  (∀value st sa ren mode fvs e bound a.
     lower_alt mode bound ren st (Lift (Assert e sa) fvs value [a]) =
     lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a)) ∧
  (∀value st ren pes mode fvs e bs bound a.
     lower_alt mode bound ren st (Lift (Mat e pes) fvs value (a::bs)) =
     (let
        (e',st') = lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
        (pes',st'') = pes_alt mode bound ren st' (pes_pats pes) bs
      in
        (Mat e' pes',st''))) ∧
  (∀value st ren pes mode fvs e bs bound a.
     lower_alt mode bound ren st (Lift (Handle e pes) fvs value (a::bs)) =
     (let
        (e',st') = lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
        (pes',st'') = pes_alt mode bound ren st' (pes_pats pes) bs
      in
        (Handle e' pes',st''))) ∧
  (∀value v15 st ren mode fvs bound. lower_alt mode bound ren st (Lift (Raise v15) fvs value []) = (Raise v15,st)) ∧
  (∀value v84 v83 v79 v15 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Raise v15) fvs value (v79::v83::v84)) = (Raise v15,st)) ∧
  (∀value v17 v16 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Handle v16 v17) fvs value []) = (Handle v16 v17,st)) ∧
  (∀value v18 st ren mode fvs children bound.
     lower_alt mode bound ren st (Lift (Lit v18) fvs value children) = (Lit v18,st)) ∧
  (∀value v23 v22 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Fun v22 v23) fvs value []) = (Fun v22 v23,st)) ∧
  (∀value v96 v95 v91 v23 v22 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Fun v22 v23) fvs value (v91::v95::v96)) = (Fun v22 v23,st)) ∧
  (∀value v28 v27 v26 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Log v26 v27 v28) fvs value []) = (Log v26 v27 v28,st)) ∧
  (∀value v99 v28 v27 v26 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Log v26 v27 v28) fvs value [v99]) = (Log v26 v27 v28,st)) ∧
  (∀value v99 v28 v27 v26 v108 v107 v103 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Log v26 v27 v28) fvs value (v99::v103::v107::v108)) = (Log v26 v27 v28,st)) ∧
  (∀value v31 v30 v29 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (If v29 v30 v31) fvs value []) = (If v29 v30 v31,st)) ∧
  (∀value v31 v30 v29 v111 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (If v29 v30 v31) fvs value [v111]) = (If v29 v30 v31,st)) ∧
  (∀value v31 v30 v29 v115 v111 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (If v29 v30 v31) fvs value [v111; v115]) = (If v29 v30 v31,st)) ∧
  (∀value v31 v30 v29 v124 v123 v119 v115 v111 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (If v29 v30 v31) fvs value (v111::v115::v119::v123::v124)) = (If v29 v30 v31,st)) ∧
  (∀value v33 v32 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Mat v32 v33) fvs value []) = (Mat v32 v33,st)) ∧
  (∀value v36 v35 v34 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Let v34 v35 v36) fvs value []) = (Let v34 v35 v36,st)) ∧
  (∀value v36 v35 v34 v131 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Let v34 v35 v36) fvs value [v131]) = (Let v34 v35 v36,st)) ∧
  (∀value v36 v35 v142 v141 v135 v131 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Let NONE v35 v36) fvs value (v131::v135::v141::v142)) = (Let NONE v35 v36,st)) ∧
  (∀value v36 v35 v146 v145 v139 v135 v131 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Let (SOME v139) v35 v36) fvs value (v131::v135::v145::v146)) =
     (Let (SOME v139) v35 v36,st)) ∧
  (∀value v38 v37 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Letrec v37 v38) fvs value []) = (Letrec v37 v38,st)) ∧
  (∀value v40 v39 st ren mode fvs children bound.
     lower_alt mode bound ren st (Lift (Tannot v39 v40) fvs value children) = (Tannot v39 v40,st)) ∧
  (∀value v42 v41 st ren mode fvs children bound.
     lower_alt mode bound ren st (Lift (Lannot v41 v42) fvs value children) = (Lannot v41 v42,st)) ∧
  (∀value v44 v43 st ren mode fvs children bound.
     lower_alt mode bound ren st (Lift (Open v43 v44) fvs value children) = (Open v43 v44,st)) ∧
  (∀value v46 v45 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Assert v45 v46) fvs value []) = (Assert v45 v46,st)) ∧
  (∀value v46 v45 v158 v157 v153 st ren mode fvs bound.
     lower_alt mode bound ren st (Lift (Assert v45 v46) fvs value (v153::v157::v158)) = (Assert v45 v46,st)) ∧
  (∀st ren mode bound. lifts_alt mode bound ren st [] = ([],st)) ∧
  (∀st ren mode bs bound a.
     lifts_alt mode bound ren st (a::bs) =
     (let
        (e,st') = lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
        (es,st'') = lifts_alt mode bound ren st' bs
      in
        (e::es,st''))) ∧ (∀st ren mode children bound. pes_alt mode bound ren st [] children = ([],st)) ∧
  (∀st ren ps p mode bound. pes_alt mode bound ren st (p::ps) [] = ([],st)) ∧
  (∀st ren ps p mode bs bound a.
     pes_alt mode bound ren st (p::ps) (a::bs) =
     (let
        names = pat_bindings p;
        bound1 = bind_all names bound;
        (e,st') =
          lift_finish (lift_now mode bound1 a) (lower_alt (pick_mode mode bound1 a) bound1 (delete_all names ren) st a);
        (pes,st'') = pes_alt mode bound ren st' ps bs
      in
        ((p,e)::pes,st''))) ∧ (∀st ren children bound. funs_alt bound ren st [] children = ([],st)) ∧
  (∀st ren fs f bound. funs_alt bound ren st (f::fs) [] = ([],st)) ∧
  ∀x st ren fs f bs bound a.
    funs_alt bound ren st ((f,x)::fs) (a::bs) =
    (let
       bound1 = bound⟨x ↦ ()⟩;
       ren1 = ren \\ x;
       (e,st') =
         if is_Fun (tree_exp a) then lower_alt LiftValues bound1 ren1 st a
         else lift_finish (lift_now LiftValues bound1 a) (lower_alt (pick_mode LiftValues bound1 a) bound1 ren1 st a);
       (funs,st'') = funs_alt bound ren st' fs bs
     in
       ((f,x,e)::funs,st'')) -/
mutual
def lower_alt : lift_mode → fmap mlstring Unit → fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → lift_tree → ast.exp × Nat × List dec × fmap mlstring Unit
  | mode, bound, ren, st, Lift (ast.Con cn es) fvs value children =>
    let (es, st') := lifts_alt mode bound ren st children;
    (ast.Con cn es, st')
  | mode, bound, ren, st, Lift (ast.Fun x e) fvs value [body] =>
    let bound' := FUPDATE bound (x, PUnit.unit);
    let ren' := fdomsub ren x;
    let (e, st') :=
      if is_Fun (tree_exp body) then lower_alt LiftValues bound' ren' st body
      else
        lift_finish (lift_now LiftValues bound' body) (lower_alt (pick_mode LiftValues bound' body) bound' ren' st body);
    (ast.Fun x e, st')
  | mode, bound, ren, st, Lift (ast.Letrec funs e) fvs value (body :: children) =>
    let names := fun_names funs;
    if ¬mode = KeepValue ∧ maps_disjoint fvs bound then
      let (names1, st') := choose_names bound names st;
      let ren' := fupdate_pairs ren (ZIP (names, names1));
      let bound' := delete_all names bound;
      let (funs1, st'') := funs_alt (bind_all names bound') ren' st' (ZIP (names1, fun_params funs)) children;
      let st''' := emit_dec (Dletrec NoLocs funs1) st'';
      lift_finish (lift_now mode bound' body) (lower_alt (pick_mode mode bound' body) bound' ren' st''' body)
    else
      let bound' := bind_all names bound;
      let ren' := delete_all names ren;
      let (funs1, st') := funs_alt bound' ren' st (fun_heads funs) children;
      let (e, st'') :=
        lift_finish (lift_now mode bound' body) (lower_alt (pick_mode mode bound' body) bound' ren' st' body);
      (ast.Letrec funs1 e, st'')
  | mode, bound, ren, st, Lift (Ident v) fvs value children => (Ident (rename_var ren v), st)
  | mode, bound, ren, st, Lift (ast.App op es) fvs value children =>
    let mode' := if allow_lift op es then mode else KeepValue;
    let (es', st') := lifts_alt mode' bound ren st children;
    (ast.App op es', st')
  | mode, bound, ren, st, Lift (Log lop e1 e2) fvs value [a, b] =>
    let (e1', st') := lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
    let (e2, st'') := lift_finish (lift_now mode bound b) (lower_alt (pick_mode mode bound b) bound ren st' b);
    (Log lop e1' e2, st'')
  | mode, bound, ren, st, Lift (ast.If e1 e2 e3) fvs value [a, b, c] =>
    let (e1', st') := lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
    let (e2', st'') := lift_finish (lift_now mode bound b) (lower_alt (pick_mode mode bound b) bound ren st' b);
    let (e3, st''') := lift_finish (lift_now mode bound c) (lower_alt (pick_mode mode bound c) bound ren st'' c);
    (ast.If e1' e2' e3, st''')
  | mode, bound, ren, st, Lift (ast.Let (some x) e1 e2) fvs value [a, b] =>
    let rhs := tree_exp a;
    let rhs_fvs := tree_fvs a;
    if ¬mode = KeepValue ∧ is_Fun rhs ∧ maps_disjoint rhs_fvs bound then
      let (e1', st') := lower_alt mode bound ren st a;
      let (y, st'') := choose_name bound x st';
      let st''' := emit_dec (Dlet NoLocs (ast.Pvar y) e1') st'';
      lift_finish (lift_now mode (fdomsub bound x) b)
        (lower_alt (pick_mode mode (fdomsub bound x) b) (fdomsub bound x) (FUPDATE ren (x, y)) st''' b)
    else
      let (e1', st') := lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
      let (e2, st'') :=
        lift_finish (lift_now mode (FUPDATE bound (x, PUnit.unit)) b)
          (lower_alt (pick_mode mode (FUPDATE bound (x, PUnit.unit)) b) (FUPDATE bound (x, PUnit.unit)) (fdomsub ren x)
            st' b);
      (ast.Let (some x) e1' e2, st'')
  | mode, bound, ren, st, Lift (ast.Let none e1 e2) fvs value [a, b] =>
    let (e1', st') := lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
    let (e2, st'') := lift_finish (lift_now mode bound b) (lower_alt (pick_mode mode bound b) bound ren st' b);
    (ast.Let none e1' e2, st'')
  | mode, bound, ren, st, Lift (ast.Raise e) fvs value [a] =>
    let (e, st') := lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
    (ast.Raise e, st')
  | mode, bound, ren, st, Lift (Assert e sa) fvs value [a] =>
    lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a)
  | mode, bound, ren, st, Lift (ast.Mat e pes) fvs value (a :: bs) =>
    let (e', st') := lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
    let (pes', st'') := pes_alt mode bound ren st' (pes_pats pes) bs;
    (ast.Mat e' pes', st'')
  | mode, bound, ren, st, Lift (ast.Handle e pes) fvs value (a :: bs) =>
    let (e', st') := lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
    let (pes', st'') := pes_alt mode bound ren st' (pes_pats pes) bs;
    (ast.Handle e' pes', st'')
  | mode, bound, ren, st, Lift (ast.Raise v15) fvs value [] => (ast.Raise v15, st)
  | mode, bound, ren, st, Lift (ast.Raise v15) fvs value (v79 :: v83 :: v84) => (ast.Raise v15, st)
  | mode, bound, ren, st, Lift (ast.Handle v16 v17) fvs value [] => (ast.Handle v16 v17, st)
  | mode, bound, ren, st, Lift (ast.Lit v18) fvs value children => (ast.Lit v18, st)
  | mode, bound, ren, st, Lift (ast.Fun v22 v23) fvs value [] => (ast.Fun v22 v23, st)
  | mode, bound, ren, st, Lift (ast.Fun v22 v23) fvs value (v91 :: v95 :: v96) => (ast.Fun v22 v23, st)
  | mode, bound, ren, st, Lift (Log v26 v27 v28) fvs value [] => (Log v26 v27 v28, st)
  | mode, bound, ren, st, Lift (Log v26 v27 v28) fvs value [v99] => (Log v26 v27 v28, st)
  | mode, bound, ren, st, Lift (Log v26 v27 v28) fvs value (v99 :: v103 :: v107 :: v108) =>
    (Log v26 v27 v28, st)
  | mode, bound, ren, st, Lift (ast.If v29 v30 v31) fvs value [] => (ast.If v29 v30 v31, st)
  | mode, bound, ren, st, Lift (ast.If v29 v30 v31) fvs value [v111] => (ast.If v29 v30 v31, st)
  | mode, bound, ren, st, Lift (ast.If v29 v30 v31) fvs value [v111, v115] => (ast.If v29 v30 v31, st)
  | mode, bound, ren, st, Lift (ast.If v29 v30 v31) fvs value (v111 :: v115 :: v119 :: v123 :: v124) =>
    (ast.If v29 v30 v31, st)
  | mode, bound, ren, st, Lift (ast.Mat v32 v33) fvs value [] => (ast.Mat v32 v33, st)
  | mode, bound, ren, st, Lift (ast.Let v34 v35 v36) fvs value [] => (ast.Let v34 v35 v36, st)
  | mode, bound, ren, st, Lift (ast.Let v34 v35 v36) fvs value [v131] => (ast.Let v34 v35 v36, st)
  | mode, bound, ren, st, Lift (ast.Let none v35 v36) fvs value (v131 :: v135 :: v141 :: v142) =>
    (ast.Let none v35 v36, st)
  | mode, bound, ren, st, Lift (ast.Let (some v139) v35 v36) fvs value (v131 :: v135 :: v145 :: v146) =>
    (ast.Let (some v139) v35 v36, st)
  | mode, bound, ren, st, Lift (ast.Letrec v37 v38) fvs value [] => (ast.Letrec v37 v38, st)
  | mode, bound, ren, st, Lift (Tannot v39 v40) fvs value children => (Tannot v39 v40, st)
  | mode, bound, ren, st, Lift (Lannot v41 v42) fvs value children => (Lannot v41 v42, st)
  | mode, bound, ren, st, Lift (Open v43 v44) fvs value children => (Open v43 v44, st)
  | mode, bound, ren, st, Lift (Assert v45 v46) fvs value [] => (Assert v45 v46, st)
  | mode, bound, ren, st, Lift (Assert v45 v46) fvs value (v153 :: v157 :: v158) => (Assert v45 v46, st)
def lifts_alt : lift_mode → fmap mlstring Unit → fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → List lift_tree → List ast.exp × Nat × List dec × fmap mlstring Unit
  | mode, bound, ren, st, [] => ([], st)
  | mode, bound, ren, st, a :: bs =>
    let (e, st') := lift_finish (lift_now mode bound a) (lower_alt (pick_mode mode bound a) bound ren st a);
    let (es, st'') := lifts_alt mode bound ren st' bs;
    (e :: es, st'')
def pes_alt : lift_mode → fmap mlstring Unit → fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → List ast.pat → List lift_tree → List (ast.pat × ast.exp) × Nat × List dec × fmap mlstring Unit
  | mode, bound, ren, st, [], children => ([], st)
  | mode, bound, ren, st, p :: ps, [] => ([], st)
  | mode, bound, ren, st, p :: ps, a :: bs =>
    let names := ast.pat_bindings p;
    let bound1 := bind_all names bound;
    let (e, st') :=
      lift_finish (lift_now mode bound1 a) (lower_alt (pick_mode mode bound1 a) bound1 (delete_all names ren) st a);
    let (pes, st'') := pes_alt mode bound ren st' ps bs;
    ((p, e) :: pes, st'')
def funs_alt : fmap mlstring Unit → fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → List (mlstring × mlstring) → List lift_tree → List (mlstring × mlstring × ast.exp) × Nat × List dec × fmap mlstring Unit
  | bound, ren, st, [], children => ([], st)
  | bound, ren, st, f :: fs, [] => ([], st)
  | bound, ren, st, (f, x) :: fs, a :: bs =>
    let bound1 := FUPDATE bound (x, PUnit.unit);
    let ren1 := fdomsub ren x;
    let (e, st') :=
      if is_Fun (tree_exp a) then lower_alt LiftValues bound1 ren1 st a
      else lift_finish (lift_now LiftValues bound1 a) (lower_alt (pick_mode LiftValues bound1 a) bound1 ren1 st a);
    let (funs, st'') := funs_alt bound ren st' fs bs;
    ((f, x, e) :: funs, st'')
end

/- HOL4: (∀t v.
     (∀v0. v = Raise v0 ⇒ source_lift_consts_annotate_exp_pre t v0) ∧
     (∀v0 v1.
        v = Handle v0 v1 ⇒
        source_lift_consts_annotate_exp_pre t v0 ∧
        ∀v. v = annotate_exp t v0 ⇒
            ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ source_lift_consts_annotate_pes_pre t v1) ∧
     (∀v0 v1. v = Con v0 v1 ⇒ source_lift_consts_annotate_exps_pre t v1) ∧
     (∀v0 v1. v = Fun v0 v1 ⇒ source_lift_consts_annotate_exp_pre t v1) ∧
     (∀v0 v1. v = App v0 v1 ⇒ source_lift_consts_annotate_exps_pre t v1) ∧
     (∀v0 v1 v2.
        v = Log v0 v1 v2 ⇒
        source_lift_consts_annotate_exp_pre t v1 ∧
        ∀v. v = annotate_exp t v1 ⇒
            ∀v0 v1. v = (v0,v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ source_lift_consts_annotate_exp_pre t v2) ∧
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        source_lift_consts_annotate_exp_pre t v0 ∧
        ∀v. v = annotate_exp t v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              ∀v0 v1''.
                v1' = (v0,v1'') ⇒
                source_lift_consts_annotate_exp_pre t v1 ∧
                ∀v. v = annotate_exp t v1 ⇒
                    ∀v0 v1. v = (v0,v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ source_lift_consts_annotate_exp_pre t v2) ∧
     (∀v0 v1.
        v = Mat v0 v1 ⇒
        source_lift_consts_annotate_exp_pre t v0 ∧
        ∀v. v = annotate_exp t v0 ⇒
            ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ source_lift_consts_annotate_pes_pre t v1) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        source_lift_consts_annotate_exp_pre t v1 ∧
        ∀v. v = annotate_exp t v1 ⇒
            ∀v0' v1. v = (v0',v1) ⇒ ∀v0' v1'. v1 = (v0',v1') ⇒ source_lift_consts_annotate_exp_pre t v2) ∧
     (∀v0 v1.
        v = Letrec v0 v1 ⇒
        ∀v. v = fun_names v0 ⇒
            source_lift_consts_annotate_funs_pre t v0 ∧
            ∀v'.
              v' = annotate_funs t v0 ⇒
              ∀v0 v1'.
                v' = (v0,v1') ⇒
                ∀v0 v1''. v1' = (v0,v1'') ⇒ ∀v'. v' = delete_all v v1'' ⇒ source_lift_consts_annotate_exp_pre t v1) ∧
     (∀v0 v1. v = Tannot v0 v1 ⇒ source_lift_consts_annotate_exp_pre t v0) ∧
     (∀v0 v1. v = Lannot v0 v1 ⇒ source_lift_consts_annotate_exp_pre t v0) ∧
     (∀v0 v1. v = Assert v0 v1 ⇒ source_lift_consts_annotate_exp_pre t v0) ⇒
     source_lift_consts_annotate_exp_pre t v) ∧
  (∀t v.
     (∀v0 v1.
        v = v0::v1 ⇒
        source_lift_consts_annotate_exp_pre t v0 ∧
        ∀v. v = annotate_exp t v0 ⇒
            ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ ¬NULL v1 ⇒ source_lift_consts_annotate_exps_pre t v1) ⇒
     source_lift_consts_annotate_exps_pre t v) ∧
  (∀t v.
     (∀v0 v1.
        v = v0::v1 ⇒
        ∀v0' v1'.
          v0 = (v0',v1') ⇒
          source_lift_consts_annotate_exp_pre t v1' ∧
          ∀v. v = annotate_exp t v1' ⇒
              ∀v0'' v1'.
                v = (v0'',v1') ⇒
                ∀v0'' v1''.
                  v1' = (v0'',v1'') ⇒
                  ∀v. v = delete_all (pat_bindings v0') v1'' ⇒ source_lift_consts_annotate_pes_pre t v1) ⇒
     source_lift_consts_annotate_pes_pre t v) ∧
  ∀t v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0 v1''.
           v1' = (v0,v1'') ⇒
           source_lift_consts_annotate_exp_pre t v1'' ∧
           ∀v. v = annotate_exp t v1'' ⇒
               ∀v0' v1'.
                 v = (v0',v1') ⇒
                 ∀v0' v1''. v1' = (v0',v1'') ⇒ ∀v. v = v1'' \\ v0 ⇒ source_lift_consts_annotate_funs_pre t v1) ⇒
    source_lift_consts_annotate_funs_pre t v -/
mutual
inductive source_lift_consts_annotate_exp_pre : List mlstring → ast.exp → Prop where
  | rule1 : ∀ (t : List mlstring) (v : ast.exp),
        (∀ (v0 : ast.exp), v = ast.Raise v0 → source_lift_consts_annotate_exp_pre t v0) →
          (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
              v = ast.Handle v0 v1 → source_lift_consts_annotate_exp_pre t v0) →
            (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                v = ast.Handle v0 v1 →
                  ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                    v = annotate_exp t v0 →
                      ∀ (v0 : lift_tree) (v1' : Nat × fmap mlstring Unit),
                        v = (v0, v1') →
                          ∀ (v0 : Nat) (v1'' : fmap mlstring Unit),
                            v1' = (v0, v1'') → source_lift_consts_annotate_pes_pre t v1) →
              (∀ (v0 : Option («namespace».id mlstring mlstring)) (v1 : List ast.exp),
                  v = ast.Con v0 v1 → source_lift_consts_annotate_exps_pre t v1) →
                (∀ (v0 : mlstring) (v1 : ast.exp), v = ast.Fun v0 v1 → source_lift_consts_annotate_exp_pre t v1) →
                  (∀ (v0 : ast.op) (v1 : List ast.exp), v = ast.App v0 v1 → source_lift_consts_annotate_exps_pre t v1) →
                    (∀ (v0 : lop) (v1 v2 : ast.exp), v = Log v0 v1 v2 → source_lift_consts_annotate_exp_pre t v1) →
                      (∀ (v0 : lop) (v1 v2 : ast.exp),
                          v = Log v0 v1 v2 →
                            ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                              v = annotate_exp t v1 →
                                ∀ (v0 : lift_tree) (v1 : Nat × fmap mlstring Unit),
                                  v = (v0, v1) →
                                    ∀ (v0 : Nat) (v1' : fmap mlstring Unit),
                                      v1 = (v0, v1') → source_lift_consts_annotate_exp_pre t v2) →
                        (∀ (v0 v1 v2 : ast.exp), v = ast.If v0 v1 v2 → source_lift_consts_annotate_exp_pre t v0) →
                          (∀ (v0 v1 v2 : ast.exp),
                              v = ast.If v0 v1 v2 →
                                ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                                  v = annotate_exp t v0 →
                                    ∀ (v0 : lift_tree) (v1' : Nat × fmap mlstring Unit),
                                      v = (v0, v1') →
                                        ∀ (v0 : Nat) (v1'' : fmap mlstring Unit),
                                          v1' = (v0, v1'') → source_lift_consts_annotate_exp_pre t v1) →
                            (∀ (v0 v1 v2 : ast.exp),
                                v = ast.If v0 v1 v2 →
                                  ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                                    v = annotate_exp t v0 →
                                      ∀ (v0 : lift_tree) (v1' : Nat × fmap mlstring Unit),
                                        v = (v0, v1') →
                                          ∀ (v0 : Nat) (v1'' : fmap mlstring Unit),
                                            v1' = (v0, v1'') →
                                              ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                                                v = annotate_exp t v1 →
                                                  ∀ (v0 : lift_tree) (v1 : Nat × fmap mlstring Unit),
                                                    v = (v0, v1) →
                                                      ∀ (v0 : Nat) (v1' : fmap mlstring Unit),
                                                        v1 = (v0, v1') → source_lift_consts_annotate_exp_pre t v2) →
                              (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                  v = ast.Mat v0 v1 → source_lift_consts_annotate_exp_pre t v0) →
                                (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                    v = ast.Mat v0 v1 →
                                      ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                                        v = annotate_exp t v0 →
                                          ∀ (v0 : lift_tree) (v1' : Nat × fmap mlstring Unit),
                                            v = (v0, v1') →
                                              ∀ (v0 : Nat) (v1'' : fmap mlstring Unit),
                                                v1' = (v0, v1'') → source_lift_consts_annotate_pes_pre t v1) →
                                  (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                      v = ast.Let v0 v1 v2 → source_lift_consts_annotate_exp_pre t v1) →
                                    (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                        v = ast.Let v0 v1 v2 →
                                          ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                                            v = annotate_exp t v1 →
                                              ∀ (v0' : lift_tree) (v1 : Nat × fmap mlstring Unit),
                                                v = (v0', v1) →
                                                  ∀ (v0' : Nat) (v1' : fmap mlstring Unit),
                                                    v1 = (v0', v1') → source_lift_consts_annotate_exp_pre t v2) →
                                      (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                          v = ast.Letrec v0 v1 →
                                            ∀ (v : List mlstring),
                                              v = fun_names v0 → source_lift_consts_annotate_funs_pre t v0) →
                                        (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                            v = ast.Letrec v0 v1 →
                                              ∀ (v : List mlstring),
                                                v = fun_names v0 →
                                                  ∀ (v' : List lift_tree × Nat × fmap mlstring Unit),
                                                    v' = annotate_funs t v0 →
                                                      ∀ (v0 : List lift_tree) (v1' : Nat × fmap mlstring Unit),
                                                        v' = (v0, v1') →
                                                          ∀ (v0 : Nat) (v1'' : fmap mlstring Unit),
                                                            v1' = (v0, v1'') →
                                                              ∀ (v' : fmap mlstring Unit),
                                                                v' = delete_all v v1'' →
                                                                  source_lift_consts_annotate_exp_pre t v1) →
                                          (∀ (v0 : ast.exp) (v1 : ast_t),
                                              v = Tannot v0 v1 → source_lift_consts_annotate_exp_pre t v0) →
                                            (∀ (v0 : ast.exp) (v1 : locs),
                                                v = Lannot v0 v1 → source_lift_consts_annotate_exp_pre t v0) →
                                              (∀ (v0 : ast.exp) (v1 : shape_assert),
                                                  v = Assert v0 v1 → source_lift_consts_annotate_exp_pre t v0) →
                                                source_lift_consts_annotate_exp_pre t v
inductive source_lift_consts_annotate_exps_pre : List mlstring → List ast.exp → Prop where
  | rule2 : ∀ (t : List mlstring) (v : List ast.exp),
        (∀ (v0 : ast.exp) (v1 : List ast.exp), v = v0 :: v1 → source_lift_consts_annotate_exp_pre t v0) →
          (∀ (v0 : ast.exp) (v1 : List ast.exp),
              v = v0 :: v1 →
                ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                  v = annotate_exp t v0 →
                    ∀ (v0 : lift_tree) (v1' : Nat × fmap mlstring Unit),
                      v = (v0, v1') →
                        ∀ (v0 : Nat) (v1'' : fmap mlstring Unit),
                          v1' = (v0, v1'') → ¬NULL v1 → source_lift_consts_annotate_exps_pre t v1) →
            source_lift_consts_annotate_exps_pre t v
inductive source_lift_consts_annotate_pes_pre : List mlstring → List (ast.pat × ast.exp) → Prop where
  | rule3 : ∀ (t : List mlstring) (v : List (ast.pat × ast.exp)),
        (∀ (v0 : ast.pat × ast.exp) (v1 : List (ast.pat × ast.exp)),
            v = v0 :: v1 → ∀ (v0' : ast.pat) (v1' : ast.exp), v0 = (v0', v1') → source_lift_consts_annotate_exp_pre t v1') →
          (∀ (v0 : ast.pat × ast.exp) (v1 : List (ast.pat × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : ast.pat) (v1' : ast.exp),
                  v0 = (v0', v1') →
                    ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                      v = annotate_exp t v1' →
                        ∀ (v0'' : lift_tree) (v1' : Nat × fmap mlstring Unit),
                          v = (v0'', v1') →
                            ∀ (v0'' : Nat) (v1'' : fmap mlstring Unit),
                              v1' = (v0'', v1'') →
                                ∀ (v : fmap mlstring Unit),
                                  v = delete_all (ast.pat_bindings v0') v1'' → source_lift_consts_annotate_pes_pre t v1) →
            source_lift_consts_annotate_pes_pre t v
inductive source_lift_consts_annotate_funs_pre : List mlstring → List (mlstring × mlstring × ast.exp) → Prop where
  | rule4 : ∀ (t : List mlstring) (v : List (mlstring × mlstring × ast.exp)),
        (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
            v = v0 :: v1 →
              ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                v0 = (v0', v1') →
                  ∀ (v0 : mlstring) (v1'' : ast.exp), v1' = (v0, v1'') → source_lift_consts_annotate_exp_pre t v1'') →
          (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                  v0 = (v0', v1') →
                    ∀ (v0 : mlstring) (v1'' : ast.exp),
                      v1' = (v0, v1'') →
                        ∀ (v : lift_tree × Nat × fmap mlstring Unit),
                          v = annotate_exp t v1'' →
                            ∀ (v0' : lift_tree) (v1' : Nat × fmap mlstring Unit),
                              v = (v0', v1') →
                                ∀ (v0' : Nat) (v1'' : fmap mlstring Unit),
                                  v1' = (v0', v1'') →
                                    ∀ (v : fmap mlstring Unit),
                                      v = fdomsub v1'' v0 → source_lift_consts_annotate_funs_pre t v1) →
            source_lift_consts_annotate_funs_pre t v
end

/- HOL4: (∀mode bound ren st v.
     (∀v0 v1 v2 v3.
        v = Lift v0 v1 v2 v3 ⇒
        (∀v0'. v0 = Raise v0' ⇒ ∀v0 v1. v3 = v0::v1 ⇒ v1 = [] ⇒ lower_alt_pre (pick_mode mode bound v0) bound ren st v0) ∧
        (∀v0' v1.
           v0 = Handle v0' v1 ⇒
           ∀v0 v1'.
             v3 = v0::v1' ⇒
             lower_alt_pre (pick_mode mode bound v0) bound ren st v0 ∧
             ∀v. v = lift_finish (lift_now mode bound v0) (lower_alt (pick_mode mode bound v0) bound ren st v0) ⇒
                 ∀v0 v1''. v = (v0,v1'') ⇒ pes_alt_pre mode bound ren v1'' (pes_pats v1) v1') ∧
        (∀v0' v1. v0 = Con v0' v1 ⇒ lifts_alt_pre mode bound ren st v3) ∧
        (∀v0' v1.
           v0 = Fun v0' v1 ⇒
           ∀v0'' v1.
             v3 = v0''::v1 ⇒
             v1 = [] ⇒
             ∀v. v = bound⟨v0' ↦ ()⟩ ⇒
                 ∀v'.
                   v' = ren \\ v0' ⇒
                   (is_Fun (tree_exp v0'') ⇒ lower_alt_pre LiftValues v v' st v0'') ∧
                   (¬is_Fun (tree_exp v0'') ⇒ lower_alt_pre (pick_mode LiftValues v v0'') v v' st v0'')) ∧
        (∀v0' v1.
           v0 = App v0' v1 ⇒ ∀v. v = (if allow_lift v0' v1 then mode else KeepValue) ⇒ lifts_alt_pre v bound ren st v3) ∧
        (∀v0' v1 v2.
           v0 = Log v0' v1 v2 ⇒
           ∀v0 v1.
             v3 = v0::v1 ⇒
             ∀v0' v1'.
               v1 = v0'::v1' ⇒
               v1' = [] ⇒
               lower_alt_pre (pick_mode mode bound v0) bound ren st v0 ∧
               ∀v. v = lift_finish (lift_now mode bound v0) (lower_alt (pick_mode mode bound v0) bound ren st v0) ⇒
                   ∀v0 v1. v = (v0,v1) ⇒ lower_alt_pre (pick_mode mode bound v0') bound ren v1 v0') ∧
        (∀v0' v1 v2.
           v0 = If v0' v1 v2 ⇒
           ∀v0 v1.
             v3 = v0::v1 ⇒
             ∀v0' v1'.
               v1 = v0'::v1' ⇒
               ∀v0'' v1.
                 v1' = v0''::v1 ⇒
                 v1 = [] ⇒
                 lower_alt_pre (pick_mode mode bound v0) bound ren st v0 ∧
                 ∀v. v = lift_finish (lift_now mode bound v0) (lower_alt (pick_mode mode bound v0) bound ren st v0) ⇒
                     ∀v0 v1.
                       v = (v0,v1) ⇒
                       lower_alt_pre (pick_mode mode bound v0') bound ren v1 v0' ∧
                       ∀v. v =
                           lift_finish (lift_now mode bound v0') (lower_alt (pick_mode mode bound v0') bound ren v1 v0') ⇒
                           ∀v0 v1. v = (v0,v1) ⇒ lower_alt_pre (pick_mode mode bound v0'') bound ren v1 v0'') ∧
        (∀v0' v1.
           v0 = Mat v0' v1 ⇒
           ∀v0 v1'.
             v3 = v0::v1' ⇒
             lower_alt_pre (pick_mode mode bound v0) bound ren st v0 ∧
             ∀v. v = lift_finish (lift_now mode bound v0) (lower_alt (pick_mode mode bound v0) bound ren st v0) ⇒
                 ∀v0 v1''. v = (v0,v1'') ⇒ pes_alt_pre mode bound ren v1'' (pes_pats v1) v1') ∧
        (∀v0' v1 v2.
           v0 = Let v0' v1 v2 ⇒
           (v0' = NONE ⇒
            ∀v0 v1.
              v3 = v0::v1 ⇒
              ∀v0' v1'.
                v1 = v0'::v1' ⇒
                v1' = [] ⇒
                lower_alt_pre (pick_mode mode bound v0) bound ren st v0 ∧
                ∀v. v = lift_finish (lift_now mode bound v0) (lower_alt (pick_mode mode bound v0) bound ren st v0) ⇒
                    ∀v0 v1. v = (v0,v1) ⇒ lower_alt_pre (pick_mode mode bound v0') bound ren v1 v0') ∧
           ∀v0''.
             v0' = SOME v0'' ⇒
             ∀v0' v1.
               v3 = v0'::v1 ⇒
               ∀v0'³' v1'.
                 v1 = v0'³'::v1' ⇒
                 v1' = [] ⇒
                 ∀v. v = tree_exp v0' ⇒
                     ∀v'.
                       v' = tree_fvs v0' ⇒
                       (mode ≠ KeepValue ∧ is_Fun v ∧ maps_disjoint v' bound ⇒
                        lower_alt_pre mode bound ren st v0' ∧
                        ∀v. v = lower_alt mode bound ren st v0' ⇒
                            ∀v0' v1.
                              v = (v0',v1) ⇒
                              ∀v. v = choose_name bound v0'' v1 ⇒
                                  ∀v0'⁴' v1.
                                    v = (v0'⁴',v1) ⇒
                                    ∀v. v = emit_dec (Dlet NoLocs (Pvar v0'⁴') v0') v1 ⇒
                                        lower_alt_pre (pick_mode mode (bound \\ v0'') v0'³') (bound \\ v0'')
                                          ren⟨v0'' ↦ v0'⁴'⟩ v v0'³') ∧
                       (mode = KeepValue ∨ ¬is_Fun v ∨ ¬maps_disjoint v' bound ⇒
                        lower_alt_pre (pick_mode mode bound v0') bound ren st v0' ∧
                        ∀v. v =
                            lift_finish (lift_now mode bound v0')
                              (lower_alt (pick_mode mode bound v0') bound ren st v0') ⇒
                            ∀v0' v1.
                              v = (v0',v1) ⇒
                              lower_alt_pre (pick_mode mode bound⟨v0'' ↦ ()⟩ v0'³') bound⟨v0'' ↦ ()⟩ (ren \\ v0'') v1
                                v0'³')) ∧
        (∀v0' v1'.
           v0 = Letrec v0' v1' ⇒
           ∀v0'' v1'.
             v3 = v0''::v1' ⇒
             ∀v. v = fun_names v0' ⇒
                 (mode ≠ KeepValue ∧ maps_disjoint v1 bound ⇒
                  ∀v'.
                    v' = choose_names bound v st ⇒
                    ∀v0'³' v1.
                      v' = (v0'³',v1) ⇒
                      ∀v'.
                        v' = fupdate_pairs ren (ZIP (v,v0'³')) ⇒
                        ∀v''.
                          v'' = delete_all v bound ⇒
                          funs_alt_pre (bind_all v v'') v' v1 (ZIP (v0'³',fun_params v0')) v1' ∧
                          ∀v'³'.
                            v'³' = funs_alt (bind_all v v'') v' v1 (ZIP (v0'³',fun_params v0')) v1' ⇒
                            ∀v0 v1.
                              v'³' = (v0,v1) ⇒
                              ∀v. v = emit_dec (Dletrec NoLocs v0) v1 ⇒
                                  lower_alt_pre (pick_mode mode v'' v0'') v'' v' v v0'') ∧
                 (mode = KeepValue ∨ ¬maps_disjoint v1 bound ⇒
                  ∀v'.
                    v' = bind_all v bound ⇒
                    ∀v''.
                      v'' = delete_all v ren ⇒
                      funs_alt_pre v' v'' st (fun_heads v0') v1' ∧
                      ∀v'³'.
                        v'³' = funs_alt v' v'' st (fun_heads v0') v1' ⇒
                        ∀v0 v1. v'³' = (v0,v1) ⇒ lower_alt_pre (pick_mode mode v' v0'') v' v'' v1 v0'')) ∧
        ∀v0' v1.
          v0 = Assert v0' v1 ⇒ ∀v0 v1. v3 = v0::v1 ⇒ v1 = [] ⇒ lower_alt_pre (pick_mode mode bound v0) bound ren st v0) ⇒
     lower_alt_pre mode bound ren st v) ∧
  (∀mode bound ren st v.
     (∀v0 v1.
        v = v0::v1 ⇒
        lower_alt_pre (pick_mode mode bound v0) bound ren st v0 ∧
        ∀v. v = lift_finish (lift_now mode bound v0) (lower_alt (pick_mode mode bound v0) bound ren st v0) ⇒
            ∀v0 v1'. v = (v0,v1') ⇒ lifts_alt_pre mode bound ren v1' v1) ⇒
     lifts_alt_pre mode bound ren st v) ∧
  (∀mode bound ren st v0 v.
     (∀v'.
        v' = (v0,v) ⇒
        ∀v0 v1.
          v' = (v0,v1) ⇒
          ∀v0' v1'.
            v0 = v0'::v1' ⇒
            ∀v0'' v1''.
              v1 = v0''::v1'' ⇒
              ∀v. v = pat_bindings v0' ⇒
                  ∀v'.
                    v' = bind_all v bound ⇒
                    lower_alt_pre (pick_mode mode v' v0'') v' (delete_all v ren) st v0'' ∧
                    ∀v''.
                      v'' =
                      lift_finish (lift_now mode v' v0'')
                        (lower_alt (pick_mode mode v' v0'') v' (delete_all v ren) st v0'') ⇒
                      ∀v0 v1'³'. v'' = (v0,v1'³') ⇒ pes_alt_pre mode bound ren v1'³' v1' v1'') ⇒
     pes_alt_pre mode bound ren st v0 v) ∧
  ∀bound ren st v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀v0' v1'.
           v0 = v0'::v1' ⇒
           ∀v0'' v1''.
             v0' = (v0'',v1'') ⇒
             ∀v0 v1'³'.
               v1 = v0::v1'³' ⇒
               ∀v. v = bound⟨v1'' ↦ ()⟩ ⇒
                   ∀v'.
                     v' = ren \\ v1'' ⇒
                     ((is_Fun (tree_exp v0) ⇒ lower_alt_pre LiftValues v v' st v0) ∧
                      (¬is_Fun (tree_exp v0) ⇒ lower_alt_pre (pick_mode LiftValues v v0) v v' st v0)) ∧
                     ∀v''.
                       v'' =
                       (if is_Fun (tree_exp v0) then lower_alt LiftValues v v' st v0
                        else lift_finish (lift_now LiftValues v v0) (lower_alt (pick_mode LiftValues v v0) v v' st v0)) ⇒
                       ∀v0 v1''. v'' = (v0,v1'') ⇒ funs_alt_pre bound ren v1'' v1' v1'³') ⇒
    funs_alt_pre bound ren st v0 v -/
mutual
inductive lower_alt_pre : lift_mode → fmap mlstring Unit → fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → lift_tree → Prop where
  | rule1 : ∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
        (st : Nat × List dec × fmap mlstring Unit) (v : lift_tree),
        (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
            v = Lift v0 v1 v2 v3 →
              ∀ (v0' : ast.exp),
                v0 = ast.Raise v0' →
                  ∀ (v0 : lift_tree) (v1 : List lift_tree),
                    v3 = v0 :: v1 → v1 = [] → lower_alt_pre (pick_mode mode bound v0) bound ren st v0) →
          (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
              v = Lift v0 v1 v2 v3 →
                ∀ (v0' : ast.exp) (v1 : List (ast.pat × ast.exp)),
                  v0 = ast.Handle v0' v1 →
                    ∀ (v0 : lift_tree) (v1' : List lift_tree),
                      v3 = v0 :: v1' → lower_alt_pre (pick_mode mode bound v0) bound ren st v0) →
            (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                v = Lift v0 v1 v2 v3 →
                  ∀ (v0' : ast.exp) (v1 : List (ast.pat × ast.exp)),
                    v0 = ast.Handle v0' v1 →
                      ∀ (v0 : lift_tree) (v1' : List lift_tree),
                        v3 = v0 :: v1' →
                          ∀ (v : ast.exp × Nat × List dec × fmap mlstring Unit),
                            v = lift_finish (lift_now mode bound v0) (lower_alt (pick_mode mode bound v0) bound ren st v0) →
                              ∀ (v0 : ast.exp) (v1'' : Nat × List dec × fmap mlstring Unit),
                                v = (v0, v1'') → pes_alt_pre mode bound ren v1'' (pes_pats v1) v1') →
              (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                  v = Lift v0 v1 v2 v3 →
                    ∀ (v0' : Option («namespace».id mlstring mlstring)) (v1 : List ast.exp),
                      v0 = ast.Con v0' v1 → lifts_alt_pre mode bound ren st v3) →
                (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                    v = Lift v0 v1 v2 v3 →
                      ∀ (v0' : mlstring) (v1 : ast.exp),
                        v0 = ast.Fun v0' v1 →
                          ∀ (v0'' : lift_tree) (v1 : List lift_tree),
                            v3 = v0'' :: v1 →
                              v1 = [] →
                                ∀ (v : fmap mlstring Unit),
                                  v = FUPDATE bound (v0', PUnit.unit) →
                                    ∀ (v' : fmap mlstring mlstring),
                                      v' = fdomsub ren v0' →
                                        is_Fun (tree_exp v0'') → lower_alt_pre LiftValues v v' st v0'') →
                  (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                      v = Lift v0 v1 v2 v3 →
                        ∀ (v0' : mlstring) (v1 : ast.exp),
                          v0 = ast.Fun v0' v1 →
                            ∀ (v0'' : lift_tree) (v1 : List lift_tree),
                              v3 = v0'' :: v1 →
                                v1 = [] →
                                  ∀ (v : fmap mlstring Unit),
                                    v = FUPDATE bound (v0', PUnit.unit) →
                                      ∀ (v' : fmap mlstring mlstring),
                                        v' = fdomsub ren v0' →
                                          ¬is_Fun (tree_exp v0'') →
                                            lower_alt_pre (pick_mode LiftValues v v0'') v v' st v0'') →
                    (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                        v = Lift v0 v1 v2 v3 →
                          ∀ (v0' : ast.op) (v1 : List ast.exp),
                            v0 = ast.App v0' v1 →
                              ∀ (v : lift_mode),
                                (v = if allow_lift v0' v1 then mode else KeepValue) → lifts_alt_pre v bound ren st v3) →
                      (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                          v = Lift v0 v1 v2 v3 →
                            ∀ (v0' : lop) (v1 v2 : ast.exp),
                              v0 = Log v0' v1 v2 →
                                ∀ (v0 : lift_tree) (v1 : List lift_tree),
                                  v3 = v0 :: v1 →
                                    ∀ (v0' : lift_tree) (v1' : List lift_tree),
                                      v1 = v0' :: v1' →
                                        v1' = [] → lower_alt_pre (pick_mode mode bound v0) bound ren st v0) →
                        (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                            v = Lift v0 v1 v2 v3 →
                              ∀ (v0' : lop) (v1 v2 : ast.exp),
                                v0 = Log v0' v1 v2 →
                                  ∀ (v0 : lift_tree) (v1 : List lift_tree),
                                    v3 = v0 :: v1 →
                                      ∀ (v0' : lift_tree) (v1' : List lift_tree),
                                        v1 = v0' :: v1' →
                                          v1' = [] →
                                            ∀ (v : ast.exp × Nat × List dec × fmap mlstring Unit),
                                              v =
                                                  lift_finish (lift_now mode bound v0)
                                                    (lower_alt (pick_mode mode bound v0) bound ren st v0) →
                                                ∀ (v0 : ast.exp) (v1 : Nat × List dec × fmap mlstring Unit),
                                                  v = (v0, v1) →
                                                    lower_alt_pre (pick_mode mode bound v0') bound ren v1 v0') →
                          (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                              v = Lift v0 v1 v2 v3 →
                                ∀ (v0' v1 v2 : ast.exp),
                                  v0 = ast.If v0' v1 v2 →
                                    ∀ (v0 : lift_tree) (v1 : List lift_tree),
                                      v3 = v0 :: v1 →
                                        ∀ (v0' : lift_tree) (v1' : List lift_tree),
                                          v1 = v0' :: v1' →
                                            ∀ (v0'' : lift_tree) (v1 : List lift_tree),
                                              v1' = v0'' :: v1 →
                                                v1 = [] → lower_alt_pre (pick_mode mode bound v0) bound ren st v0) →
                            (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                v = Lift v0 v1 v2 v3 →
                                  ∀ (v0' v1 v2 : ast.exp),
                                    v0 = ast.If v0' v1 v2 →
                                      ∀ (v0 : lift_tree) (v1 : List lift_tree),
                                        v3 = v0 :: v1 →
                                          ∀ (v0' : lift_tree) (v1' : List lift_tree),
                                            v1 = v0' :: v1' →
                                              ∀ (v0'' : lift_tree) (v1 : List lift_tree),
                                                v1' = v0'' :: v1 →
                                                  v1 = [] →
                                                    ∀ (v : ast.exp × Nat × List dec × fmap mlstring Unit),
                                                      v =
                                                          lift_finish (lift_now mode bound v0)
                                                            (lower_alt (pick_mode mode bound v0) bound ren st v0) →
                                                        ∀ (v0 : ast.exp) (v1 : Nat × List dec × fmap mlstring Unit),
                                                          v = (v0, v1) →
                                                            lower_alt_pre (pick_mode mode bound v0') bound ren v1 v0') →
                              (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                  v = Lift v0 v1 v2 v3 →
                                    ∀ (v0' v1 v2 : ast.exp),
                                      v0 = ast.If v0' v1 v2 →
                                        ∀ (v0 : lift_tree) (v1 : List lift_tree),
                                          v3 = v0 :: v1 →
                                            ∀ (v0' : lift_tree) (v1' : List lift_tree),
                                              v1 = v0' :: v1' →
                                                ∀ (v0'' : lift_tree) (v1 : List lift_tree),
                                                  v1' = v0'' :: v1 →
                                                    v1 = [] →
                                                      ∀ (v : ast.exp × Nat × List dec × fmap mlstring Unit),
                                                        v =
                                                            lift_finish (lift_now mode bound v0)
                                                              (lower_alt (pick_mode mode bound v0) bound ren st v0) →
                                                          ∀ (v0 : ast.exp) (v1 : Nat × List dec × fmap mlstring Unit),
                                                            v = (v0, v1) →
                                                              ∀ (v : ast.exp × Nat × List dec × fmap mlstring Unit),
                                                                v =
                                                                    lift_finish (lift_now mode bound v0')
                                                                      (lower_alt (pick_mode mode bound v0') bound ren v1
                                                                        v0') →
                                                                  ∀ (v0 : ast.exp)
                                                                    (v1 : Nat × List dec × fmap mlstring Unit),
                                                                    v = (v0, v1) →
                                                                      lower_alt_pre (pick_mode mode bound v0'') bound ren v1
                                                                        v0'') →
                                (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                    v = Lift v0 v1 v2 v3 →
                                      ∀ (v0' : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                        v0 = ast.Mat v0' v1 →
                                          ∀ (v0 : lift_tree) (v1' : List lift_tree),
                                            v3 = v0 :: v1' → lower_alt_pre (pick_mode mode bound v0) bound ren st v0) →
                                  (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                      v = Lift v0 v1 v2 v3 →
                                        ∀ (v0' : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                          v0 = ast.Mat v0' v1 →
                                            ∀ (v0 : lift_tree) (v1' : List lift_tree),
                                              v3 = v0 :: v1' →
                                                ∀ (v : ast.exp × Nat × List dec × fmap mlstring Unit),
                                                  v =
                                                      lift_finish (lift_now mode bound v0)
                                                        (lower_alt (pick_mode mode bound v0) bound ren st v0) →
                                                    ∀ (v0 : ast.exp) (v1'' : Nat × List dec × fmap mlstring Unit),
                                                      v = (v0, v1'') → pes_alt_pre mode bound ren v1'' (pes_pats v1) v1') →
                                    (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                        v = Lift v0 v1 v2 v3 →
                                          ∀ (v0' : Option mlstring) (v1 v2 : ast.exp),
                                            v0 = ast.Let v0' v1 v2 →
                                              v0' = none →
                                                ∀ (v0 : lift_tree) (v1 : List lift_tree),
                                                  v3 = v0 :: v1 →
                                                    ∀ (v0' : lift_tree) (v1' : List lift_tree),
                                                      v1 = v0' :: v1' →
                                                        v1' = [] →
                                                          lower_alt_pre (pick_mode mode bound v0) bound ren st v0) →
                                      (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                          v = Lift v0 v1 v2 v3 →
                                            ∀ (v0' : Option mlstring) (v1 v2 : ast.exp),
                                              v0 = ast.Let v0' v1 v2 →
                                                v0' = none →
                                                  ∀ (v0 : lift_tree) (v1 : List lift_tree),
                                                    v3 = v0 :: v1 →
                                                      ∀ (v0' : lift_tree) (v1' : List lift_tree),
                                                        v1 = v0' :: v1' →
                                                          v1' = [] →
                                                            ∀ (v : ast.exp × Nat × List dec × fmap mlstring Unit),
                                                              v =
                                                                  lift_finish (lift_now mode bound v0)
                                                                    (lower_alt (pick_mode mode bound v0) bound ren st v0) →
                                                                ∀ (v0 : ast.exp) (v1 : Nat × List dec × fmap mlstring Unit),
                                                                  v = (v0, v1) →
                                                                    lower_alt_pre (pick_mode mode bound v0') bound ren v1
                                                                      v0') →
                                        (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                            v = Lift v0 v1 v2 v3 →
                                              ∀ (v0' : Option mlstring) (v1 v2 : ast.exp),
                                                v0 = ast.Let v0' v1 v2 →
                                                  ∀ (v0'' : mlstring),
                                                    v0' = some v0'' →
                                                      ∀ (v0' : lift_tree) (v1 : List lift_tree),
                                                        v3 = v0' :: v1 →
                                                          ∀ (v0''' : lift_tree) (v1' : List lift_tree),
                                                            v1 = v0''' :: v1' →
                                                              v1' = [] →
                                                                ∀ (v : ast.exp),
                                                                  v = tree_exp v0' →
                                                                    ∀ (v' : fmap mlstring Unit),
                                                                      v' = tree_fvs v0' →
                                                                        ¬mode = KeepValue ∧
                                                                            is_Fun v ∧ maps_disjoint v' bound →
                                                                          lower_alt_pre mode bound ren st v0') →
                                          (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                              v = Lift v0 v1 v2 v3 →
                                                ∀ (v0' : Option mlstring) (v1 v2 : ast.exp),
                                                  v0 = ast.Let v0' v1 v2 →
                                                    ∀ (v0'' : mlstring),
                                                      v0' = some v0'' →
                                                        ∀ (v0' : lift_tree) (v1 : List lift_tree),
                                                          v3 = v0' :: v1 →
                                                            ∀ (v0''' : lift_tree) (v1' : List lift_tree),
                                                              v1 = v0''' :: v1' →
                                                                v1' = [] →
                                                                  ∀ (v : ast.exp),
                                                                    v = tree_exp v0' →
                                                                      ∀ (v' : fmap mlstring Unit),
                                                                        v' = tree_fvs v0' →
                                                                          ¬mode = KeepValue ∧
                                                                              is_Fun v ∧ maps_disjoint v' bound →
                                                                            ∀
                                                                              (v :
                                                                                ast.exp ×
                                                                                  Nat × List dec × fmap mlstring Unit),
                                                                              v = lower_alt mode bound ren st v0' →
                                                                                ∀ (v0' : ast.exp)
                                                                                  (v1 :
                                                                                    Nat × List dec × fmap mlstring Unit),
                                                                                  v = (v0', v1) →
                                                                                    ∀
                                                                                      (v :
                                                                                        mlstring ×
                                                                                          Nat ×
                                                                                            List dec × fmap mlstring Unit),
                                                                                      v = choose_name bound v0'' v1 →
                                                                                        ∀ (v0'''' : mlstring)
                                                                                          (v1 :
                                                                                            Nat ×
                                                                                              List dec ×
                                                                                                fmap mlstring Unit),
                                                                                          v = (v0'''', v1) →
                                                                                            ∀
                                                                                              (v :
                                                                                                Nat ×
                                                                                                  List dec ×
                                                                                                    fmap mlstring Unit),
                                                                                              v =
                                                                                                  emit_dec
                                                                                                    (Dlet NoLocs
                                                                                                      (ast.Pvar v0'''') v0')
                                                                                                    v1 →
                                                                                                lower_alt_pre
                                                                                                  (pick_mode mode
                                                                                                    (fdomsub bound v0'')
                                                                                                    v0''')
                                                                                                  (fdomsub bound v0'')
                                                                                                  (FUPDATE ren
                                                                                                    (v0'', v0''''))
                                                                                                  v v0''') →
                                            (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                                v = Lift v0 v1 v2 v3 →
                                                  ∀ (v0' : Option mlstring) (v1 v2 : ast.exp),
                                                    v0 = ast.Let v0' v1 v2 →
                                                      ∀ (v0'' : mlstring),
                                                        v0' = some v0'' →
                                                          ∀ (v0' : lift_tree) (v1 : List lift_tree),
                                                            v3 = v0' :: v1 →
                                                              ∀ (v0''' : lift_tree) (v1' : List lift_tree),
                                                                v1 = v0''' :: v1' →
                                                                  v1' = [] →
                                                                    ∀ (v : ast.exp),
                                                                      v = tree_exp v0' →
                                                                        ∀ (v' : fmap mlstring Unit),
                                                                          v' = tree_fvs v0' →
                                                                            mode = KeepValue ∨
                                                                                ¬is_Fun v ∨ ¬maps_disjoint v' bound →
                                                                              lower_alt_pre (pick_mode mode bound v0') bound
                                                                                ren st v0') →
                                              (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop) (v3 : List lift_tree),
                                                  v = Lift v0 v1 v2 v3 →
                                                    ∀ (v0' : Option mlstring) (v1 v2 : ast.exp),
                                                      v0 = ast.Let v0' v1 v2 →
                                                        ∀ (v0'' : mlstring),
                                                          v0' = some v0'' →
                                                            ∀ (v0' : lift_tree) (v1 : List lift_tree),
                                                              v3 = v0' :: v1 →
                                                                ∀ (v0''' : lift_tree) (v1' : List lift_tree),
                                                                  v1 = v0''' :: v1' →
                                                                    v1' = [] →
                                                                      ∀ (v : ast.exp),
                                                                        v = tree_exp v0' →
                                                                          ∀ (v' : fmap mlstring Unit),
                                                                            v' = tree_fvs v0' →
                                                                              mode = KeepValue ∨
                                                                                  ¬is_Fun v ∨ ¬maps_disjoint v' bound →
                                                                                ∀
                                                                                  (v :
                                                                                    ast.exp ×
                                                                                      Nat × List dec × fmap mlstring Unit),
                                                                                  v =
                                                                                      lift_finish (lift_now mode bound v0')
                                                                                        (lower_alt
                                                                                          (pick_mode mode bound v0') bound
                                                                                          ren st v0') →
                                                                                    ∀ (v0' : ast.exp)
                                                                                      (v1 :
                                                                                        Nat ×
                                                                                          List dec × fmap mlstring Unit),
                                                                                      v = (v0', v1) →
                                                                                        lower_alt_pre
                                                                                          (pick_mode mode
                                                                                            (FUPDATE bound
                                                                                              (v0'', PUnit.unit))
                                                                                            v0''')
                                                                                          (FUPDATE bound (v0'', PUnit.unit))
                                                                                          (fdomsub ren v0'') v1 v0''') →
                                                (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop)
                                                    (v3 : List lift_tree),
                                                    v = Lift v0 v1 v2 v3 →
                                                      ∀ (v0' : List (mlstring × mlstring × ast.exp)) (v1' : ast.exp),
                                                        v0 = ast.Letrec v0' v1' →
                                                          ∀ (v0'' : lift_tree) (v1' : List lift_tree),
                                                            v3 = v0'' :: v1' →
                                                              ∀ (v : List mlstring),
                                                                v = fun_names v0' →
                                                                  ¬mode = KeepValue ∧ maps_disjoint v1 bound →
                                                                    ∀
                                                                      (v' :
                                                                        List mlstring ×
                                                                          Nat × List dec × fmap mlstring Unit),
                                                                      v' = choose_names bound v st →
                                                                        ∀ (v0''' : List mlstring)
                                                                          (v1 : Nat × List dec × fmap mlstring Unit),
                                                                          v' = (v0''', v1) →
                                                                            ∀ (v' : fmap mlstring mlstring),
                                                                              v' = fupdate_pairs ren (ZIP (v, v0''')) →
                                                                                ∀ (v'' : fmap mlstring Unit),
                                                                                  v'' = delete_all v bound →
                                                                                    funs_alt_pre (bind_all v v'') v' v1
                                                                                      (ZIP (v0''', fun_params v0')) v1') →
                                                  (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop)
                                                      (v3 : List lift_tree),
                                                      v = Lift v0 v1 v2 v3 →
                                                        ∀ (v0' : List (mlstring × mlstring × ast.exp)) (v1' : ast.exp),
                                                          v0 = ast.Letrec v0' v1' →
                                                            ∀ (v0'' : lift_tree) (v1' : List lift_tree),
                                                              v3 = v0'' :: v1' →
                                                                ∀ (v : List mlstring),
                                                                  v = fun_names v0' →
                                                                    ¬mode = KeepValue ∧ maps_disjoint v1 bound →
                                                                      ∀
                                                                        (v' :
                                                                          List mlstring ×
                                                                            Nat × List dec × fmap mlstring Unit),
                                                                        v' = choose_names bound v st →
                                                                          ∀ (v0''' : List mlstring)
                                                                            (v1 : Nat × List dec × fmap mlstring Unit),
                                                                            v' = (v0''', v1) →
                                                                              ∀ (v' : fmap mlstring mlstring),
                                                                                v' = fupdate_pairs ren (ZIP (v, v0''')) →
                                                                                  ∀ (v'' : fmap mlstring Unit),
                                                                                    v'' = delete_all v bound →
                                                                                      ∀
                                                                                        (v''' :
                                                                                          List
                                                                                              (mlstring ×
                                                                                                mlstring × ast.exp) ×
                                                                                            Nat ×
                                                                                              List dec ×
                                                                                                fmap mlstring Unit),
                                                                                        v''' =
                                                                                            funs_alt (bind_all v v'') v' v1
                                                                                              (ZIP (v0''', fun_params v0'))
                                                                                              v1' →
                                                                                          ∀
                                                                                            (v0 :
                                                                                              List
                                                                                                (mlstring ×
                                                                                                  mlstring × ast.exp))
                                                                                            (v1 :
                                                                                              Nat ×
                                                                                                List dec ×
                                                                                                  fmap mlstring Unit),
                                                                                            v''' = (v0, v1) →
                                                                                              ∀
                                                                                                (v :
                                                                                                  Nat ×
                                                                                                    List dec ×
                                                                                                      fmap mlstring Unit),
                                                                                                v =
                                                                                                    emit_dec
                                                                                                      (Dletrec NoLocs v0)
                                                                                                      v1 →
                                                                                                  lower_alt_pre
                                                                                                    (pick_mode mode v''
                                                                                                      v0'')
                                                                                                    v'' v' v v0'') →
                                                    (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop)
                                                        (v3 : List lift_tree),
                                                        v = Lift v0 v1 v2 v3 →
                                                          ∀ (v0' : List (mlstring × mlstring × ast.exp)) (v1' : ast.exp),
                                                            v0 = ast.Letrec v0' v1' →
                                                              ∀ (v0'' : lift_tree) (v1' : List lift_tree),
                                                                v3 = v0'' :: v1' →
                                                                  ∀ (v : List mlstring),
                                                                    v = fun_names v0' →
                                                                      mode = KeepValue ∨ ¬maps_disjoint v1 bound →
                                                                        ∀ (v' : fmap mlstring Unit),
                                                                          v' = bind_all v bound →
                                                                            ∀ (v'' : fmap mlstring mlstring),
                                                                              v'' = delete_all v ren →
                                                                                funs_alt_pre v' v'' st (fun_heads v0')
                                                                                  v1') →
                                                      (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop)
                                                          (v3 : List lift_tree),
                                                          v = Lift v0 v1 v2 v3 →
                                                            ∀ (v0' : List (mlstring × mlstring × ast.exp)) (v1' : ast.exp),
                                                              v0 = ast.Letrec v0' v1' →
                                                                ∀ (v0'' : lift_tree) (v1' : List lift_tree),
                                                                  v3 = v0'' :: v1' →
                                                                    ∀ (v : List mlstring),
                                                                      v = fun_names v0' →
                                                                        mode = KeepValue ∨ ¬maps_disjoint v1 bound →
                                                                          ∀ (v' : fmap mlstring Unit),
                                                                            v' = bind_all v bound →
                                                                              ∀ (v'' : fmap mlstring mlstring),
                                                                                v'' = delete_all v ren →
                                                                                  ∀
                                                                                    (v''' :
                                                                                      List (mlstring × mlstring × ast.exp) ×
                                                                                        Nat ×
                                                                                          List dec × fmap mlstring Unit),
                                                                                    v''' =
                                                                                        funs_alt v' v'' st (fun_heads v0')
                                                                                          v1' →
                                                                                      ∀
                                                                                        (v0 :
                                                                                          List
                                                                                            (mlstring × mlstring × ast.exp))
                                                                                        (v1 :
                                                                                          Nat ×
                                                                                            List dec × fmap mlstring Unit),
                                                                                        v''' = (v0, v1) →
                                                                                          lower_alt_pre
                                                                                            (pick_mode mode v' v0'') v' v''
                                                                                            v1 v0'') →
                                                        (∀ (v0 : ast.exp) (v1 : fmap mlstring Unit) (v2 : Prop)
                                                            (v3 : List lift_tree),
                                                            v = Lift v0 v1 v2 v3 →
                                                              ∀ (v0' : ast.exp) (v1 : shape_assert),
                                                                v0 = Assert v0' v1 →
                                                                  ∀ (v0 : lift_tree) (v1 : List lift_tree),
                                                                    v3 = v0 :: v1 →
                                                                      v1 = [] →
                                                                        lower_alt_pre (pick_mode mode bound v0) bound ren st
                                                                          v0) →
                                                          lower_alt_pre mode bound ren st v
inductive lifts_alt_pre : lift_mode → fmap mlstring Unit → fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → List lift_tree → Prop where
  | rule2 : ∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
        (st : Nat × List dec × fmap mlstring Unit) (v : List lift_tree),
        (∀ (v0 : lift_tree) (v1 : List lift_tree), v = v0 :: v1 → lower_alt_pre (pick_mode mode bound v0) bound ren st v0) →
          (∀ (v0 : lift_tree) (v1 : List lift_tree),
              v = v0 :: v1 →
                ∀ (v : ast.exp × Nat × List dec × fmap mlstring Unit),
                  v = lift_finish (lift_now mode bound v0) (lower_alt (pick_mode mode bound v0) bound ren st v0) →
                    ∀ (v0 : ast.exp) (v1' : Nat × List dec × fmap mlstring Unit),
                      v = (v0, v1') → lifts_alt_pre mode bound ren v1' v1) →
            lifts_alt_pre mode bound ren st v
inductive pes_alt_pre : lift_mode →
  fmap mlstring Unit →
    fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → List ast.pat → List lift_tree → Prop where
  | rule3 : ∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
        (st : Nat × List dec × fmap mlstring Unit) (v0 : List ast.pat) (v : List lift_tree),
        (∀ (v' : List ast.pat × List lift_tree),
            v' = (v0, v) →
              ∀ (v0 : List ast.pat) (v1 : List lift_tree),
                v' = (v0, v1) →
                  ∀ (v0' : ast.pat) (v1' : List ast.pat),
                    v0 = v0' :: v1' →
                      ∀ (v0'' : lift_tree) (v1'' : List lift_tree),
                        v1 = v0'' :: v1'' →
                          ∀ (v : List mlstring),
                            v = ast.pat_bindings v0' →
                              ∀ (v' : fmap mlstring Unit),
                                v' = bind_all v bound →
                                  lower_alt_pre (pick_mode mode v' v0'') v' (delete_all v ren) st v0'') →
          (∀ (v' : List ast.pat × List lift_tree),
              v' = (v0, v) →
                ∀ (v0 : List ast.pat) (v1 : List lift_tree),
                  v' = (v0, v1) →
                    ∀ (v0' : ast.pat) (v1' : List ast.pat),
                      v0 = v0' :: v1' →
                        ∀ (v0'' : lift_tree) (v1'' : List lift_tree),
                          v1 = v0'' :: v1'' →
                            ∀ (v : List mlstring),
                              v = ast.pat_bindings v0' →
                                ∀ (v' : fmap mlstring Unit),
                                  v' = bind_all v bound →
                                    ∀ (v'' : ast.exp × Nat × List dec × fmap mlstring Unit),
                                      v'' =
                                          lift_finish (lift_now mode v' v0'')
                                            (lower_alt (pick_mode mode v' v0'') v' (delete_all v ren) st v0'') →
                                        ∀ (v0 : ast.exp) (v1''' : Nat × List dec × fmap mlstring Unit),
                                          v'' = (v0, v1''') → pes_alt_pre mode bound ren v1''' v1' v1'') →
            pes_alt_pre mode bound ren st v0 v
inductive funs_alt_pre : fmap mlstring Unit →
  fmap mlstring mlstring → Nat × List dec × fmap mlstring Unit → List (mlstring × mlstring) → List lift_tree → Prop where
  | rule4 : ∀ (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring) (st : Nat × List dec × fmap mlstring Unit)
        (v0 : List (mlstring × mlstring)) (v : List lift_tree),
        (∀ (v' : List (mlstring × mlstring) × List lift_tree),
            v' = (v0, v) →
              ∀ (v0 : List (mlstring × mlstring)) (v1 : List lift_tree),
                v' = (v0, v1) →
                  ∀ (v0' : mlstring × mlstring) (v1' : List (mlstring × mlstring)),
                    v0 = v0' :: v1' →
                      ∀ (v0'' v1'' : mlstring),
                        v0' = (v0'', v1'') →
                          ∀ (v0 : lift_tree) (v1''' : List lift_tree),
                            v1 = v0 :: v1''' →
                              ∀ (v : fmap mlstring Unit),
                                v = FUPDATE bound (v1'', PUnit.unit) →
                                  ∀ (v' : fmap mlstring mlstring),
                                    v' = fdomsub ren v1'' → is_Fun (tree_exp v0) → lower_alt_pre LiftValues v v' st v0) →
          (∀ (v' : List (mlstring × mlstring) × List lift_tree),
              v' = (v0, v) →
                ∀ (v0 : List (mlstring × mlstring)) (v1 : List lift_tree),
                  v' = (v0, v1) →
                    ∀ (v0' : mlstring × mlstring) (v1' : List (mlstring × mlstring)),
                      v0 = v0' :: v1' →
                        ∀ (v0'' v1'' : mlstring),
                          v0' = (v0'', v1'') →
                            ∀ (v0 : lift_tree) (v1''' : List lift_tree),
                              v1 = v0 :: v1''' →
                                ∀ (v : fmap mlstring Unit),
                                  v = FUPDATE bound (v1'', PUnit.unit) →
                                    ∀ (v' : fmap mlstring mlstring),
                                      v' = fdomsub ren v1'' →
                                        ¬is_Fun (tree_exp v0) → lower_alt_pre (pick_mode LiftValues v v0) v v' st v0) →
            (∀ (v' : List (mlstring × mlstring) × List lift_tree),
                v' = (v0, v) →
                  ∀ (v0 : List (mlstring × mlstring)) (v1 : List lift_tree),
                    v' = (v0, v1) →
                      ∀ (v0' : mlstring × mlstring) (v1' : List (mlstring × mlstring)),
                        v0 = v0' :: v1' →
                          ∀ (v0'' v1'' : mlstring),
                            v0' = (v0'', v1'') →
                              ∀ (v0 : lift_tree) (v1''' : List lift_tree),
                                v1 = v0 :: v1''' →
                                  ∀ (v : fmap mlstring Unit),
                                    v = FUPDATE bound (v1'', PUnit.unit) →
                                      ∀ (v' : fmap mlstring mlstring),
                                        v' = fdomsub ren v1'' →
                                          ∀ (v'' : ast.exp × Nat × List dec × fmap mlstring Unit),
                                            (v'' =
                                                if is_Fun (tree_exp v0) then lower_alt LiftValues v v' st v0
                                                else
                                                  lift_finish (lift_now LiftValues v v0)
                                                    (lower_alt (pick_mode LiftValues v v0) v v' st v0)) →
                                              ∀ (v0 : ast.exp) (v1'' : Nat × List dec × fmap mlstring Unit),
                                                v'' = (v0, v1'') → funs_alt_pre bound ren v1'' v1' v1''') →
              funs_alt_pre bound ren st v0 v
end

/- HOL4: (∀v. (∀v0 v1. v = Dmod v0 v1 ⇒ source_lift_consts_compile_decs_pre v1) ∧
       (∀v0 v1. v = Dlocal v0 v1 ⇒ source_lift_consts_compile_decs_pre v0 ∧ source_lift_consts_compile_decs_pre v1) ⇒
       source_lift_consts_compile_dec_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ source_lift_consts_compile_dec_pre v0 ∧ source_lift_consts_compile_decs_pre v1) ⇒
      source_lift_consts_compile_decs_pre v -/
mutual
inductive source_lift_consts_compile_dec_pre : dec → Prop where
  | rule1 : ∀ (v : dec),
        (∀ (v0 : mlstring) (v1 : List dec), v = Dmod v0 v1 → source_lift_consts_compile_decs_pre v1) →
          (∀ (v0 v1 : List dec), v = Dlocal v0 v1 → source_lift_consts_compile_decs_pre v0) →
            (∀ (v0 v1 : List dec), v = Dlocal v0 v1 → source_lift_consts_compile_decs_pre v1) →
              source_lift_consts_compile_dec_pre v
inductive source_lift_consts_compile_decs_pre : List dec → Prop where
  | rule2 : ∀ (v : List dec),
        (∀ (v0 : dec) (v1 : List dec), v = v0 :: v1 → source_lift_consts_compile_dec_pre v0) →
          (∀ (v0 : dec) (v1 : List dec), v = v0 :: v1 → source_lift_consts_compile_decs_pre v1) →
            source_lift_consts_compile_decs_pre v
end

/- HOL4: sei_compile_pat_alt Pany = Pany ∧ (∀n. sei_compile_pat_alt (Pvar n) = Pvar (rename n)) ∧
  (∀l. sei_compile_pat_alt (Plit l) = Plit l) ∧
  (∀ps cn. sei_compile_pat_alt (Pcon cn ps) = Pcon cn (sei_compile_pats_alt ps)) ∧
  (∀p. sei_compile_pat_alt (Pref p) = Pref (sei_compile_pat_alt p)) ∧
  (∀p n. sei_compile_pat_alt (Pas p n) = Pas (sei_compile_pat_alt p) (rename n)) ∧
  (∀t p. sei_compile_pat_alt (Ptannot p t) = Ptannot (sei_compile_pat_alt p) t) ∧ sei_compile_pats_alt [] = [] ∧
  ∀ps p. sei_compile_pats_alt (p::ps) = sei_compile_pat_alt p::sei_compile_pats_alt ps -/
mutual
def sei_compile_pat_alt : ast.pat → ast.pat
  | ast.Pany => ast.Pany
  | ast.Pvar n => ast.Pvar (rename n)
  | ast.Plit l => ast.Plit l
  | ast.Pcon cn ps => ast.Pcon cn (sei_compile_pats_alt ps)
  | ast.Pref p => ast.Pref (sei_compile_pat_alt p)
  | ast.Pas p n => ast.Pas (sei_compile_pat_alt p) (rename n)
  | Ptannot p t => Ptannot (sei_compile_pat_alt p) t
def sei_compile_pats_alt : List ast.pat → List ast.pat
  | [] => []
  | p :: ps => sei_compile_pat_alt p :: sei_compile_pats_alt ps
end

/- HOL4: sei_rename_opt NONE = NONE ∧ ∀n. sei_rename_opt (SOME n) = SOME (rename n) -/
def sei_rename_opt : Option mlstring → Option mlstring
  | none => none
  | some n => some (rename n)

/- HOL4: ∀op.
    sei_is_eval op ⇔
    case op of
      Arith v10 v11 => F
    | UnsafeIndexArith v12 => F
    | UnsafeIndexTest v13 => F
    | FromTo v14 v15 => F
    | Equality => F
    | PolyCompare => F
    | PtrEq => F
    | Test v16 v17 => F
    | Opapp => F
    | Opassign => F
    | Opref => F
    | Opderef => F
    | Aw8alloc => F
    | Aw8sub => F
    | Aw8length => F
    | Aw8ScanEq => F
    | Aw8ScanNeq => F
    | Aw8update => F
    | Aw8subBit => F
    | Aw8updateBit => F
    | CopyStrStr => F
    | CopyStrAw8 => F
    | CopyAw8Str => F
    | CopyAw8Aw8 => F
    | CopyVecVec => F
    | CopyVecArr => F
    | CopyArrVec => F
    | CopyArrArr => F
    | XorAw8Str_unsafe => F
    | Implode => F
    | Explode => F
    | Strsub => F
    | Strlen => F
    | StrScanEq => F
    | StrScanNeq => F
    | Strcat => F
    | VfromList => F
    | Vsub => F
    | Vlength => F
    | Aalloc => F
    | AallocEmpty => F
    | AallocFixed => F
    | Asub => F
    | Alength => F
    | Aupdate => F
    | Strsub_unsafe => F
    | Vsub_unsafe => F
    | Asub_unsafe => F
    | Aupdate_unsafe => F
    | Aw8sub_unsafe => F
    | Aw8update_unsafe => F
    | Aw8subBit_unsafe => F
    | Aw8updateBit_unsafe => F
    | ThunkOp v18 => F
    | ListAppend => F
    | ConfigGC => F
    | FFI v19 => F
    | Eval => T
    | Env_id => F -/
def sei_is_eval (op : ast.op) : Prop :=
  match op with
  | .Eval => True
  | _ => False

/- HOL4: ∀op ces.
    sei_app op ces =
    if sei_is_eval op then
      case ces of
        [] => App op ces
      | [c] => App Opapp [Var (Short «$init»); c]
      | [c; c2] => App Opapp [Var (Short «$eval»); Con NONE [c; c2]]
      | c::c2::v10::v11 => App op ces
    else App op ces -/
def sei_app (op : ast.op) (ces : List ast.exp) : ast.exp :=
  if sei_is_eval op then
    match ces with
    | [] => ast.App op ces
    | c :: v3 =>
      match v3 with
      | [] => ast.App Opapp [Ident («namespace».Short (implode (lit "$init"))), c]
      | c2 :: v7 =>
        match v7 with
        | [] => ast.App Opapp [Ident («namespace».Short (implode (lit "$eval"))), ast.Con none [c, c2]]
        | _ :: _ => ast.App op ces
  else ast.App op ces

/- HOL4: (∀e. sei_compile_exp_alt (Raise e) = Raise (sei_compile_exp_alt e)) ∧
  (∀pes e. sei_compile_exp_alt (Handle e pes) = Handle (sei_compile_exp_alt e) (sei_compile_pes_alt pes)) ∧
  (∀l. sei_compile_exp_alt (Lit l) = Lit l) ∧
  (∀es cn. sei_compile_exp_alt (Con cn es) = Con cn (sei_compile_exps_alt es)) ∧
  (∀id. sei_compile_exp_alt (Var id) = Var (rename_id id)) ∧
  (∀n e. sei_compile_exp_alt (Fun n e) = Fun (rename n) (sei_compile_exp_alt e)) ∧
  (∀op es. sei_compile_exp_alt (App op es) = sei_app op (sei_compile_exps_alt es)) ∧
  (∀lop e2 e1. sei_compile_exp_alt (Log lop e1 e2) = Log lop (sei_compile_exp_alt e1) (sei_compile_exp_alt e2)) ∧
  (∀e3 e2 e1.
     sei_compile_exp_alt (If e1 e2 e3) = If (sei_compile_exp_alt e1) (sei_compile_exp_alt e2) (sei_compile_exp_alt e3)) ∧
  (∀pes e. sei_compile_exp_alt (Mat e pes) = Mat (sei_compile_exp_alt e) (sei_compile_pes_alt pes)) ∧
  (∀xo e2 e1.
     sei_compile_exp_alt (Let xo e1 e2) = Let (sei_rename_opt xo) (sei_compile_exp_alt e1) (sei_compile_exp_alt e2)) ∧
  (∀funs e. sei_compile_exp_alt (Letrec funs e) = Letrec (sei_compile_funs_alt funs) (sei_compile_exp_alt e)) ∧
  (∀t e. sei_compile_exp_alt (Tannot e t) = sei_compile_exp_alt e) ∧
  (∀l e. sei_compile_exp_alt (Lannot e l) = sei_compile_exp_alt e) ∧
  (∀path e. sei_compile_exp_alt (Open path e) = Open path (sei_compile_exp_alt e)) ∧
  (∀sa e. sei_compile_exp_alt (Assert e sa) = Assert (sei_compile_exp_alt e) sa) ∧ sei_compile_exps_alt [] = [] ∧
  (∀es e. sei_compile_exps_alt (e::es) = sei_compile_exp_alt e::sei_compile_exps_alt es) ∧ sei_compile_pes_alt [] = [] ∧
  (∀pes p e. sei_compile_pes_alt ((p,e)::pes) = (compile_pat p,sei_compile_exp_alt e)::sei_compile_pes_alt pes) ∧
  sei_compile_funs_alt [] = [] ∧
  ∀x funs f e.
    sei_compile_funs_alt ((f,x,e)::funs) = (rename f,rename x,sei_compile_exp_alt e)::sei_compile_funs_alt funs -/
mutual
def sei_compile_exp_alt : ast.exp → ast.exp
  | ast.Raise e => ast.Raise (sei_compile_exp_alt e)
  | ast.Handle e pes => ast.Handle (sei_compile_exp_alt e) (sei_compile_pes_alt pes)
  | ast.Lit l => ast.Lit l
  | ast.Con cn es => ast.Con cn (sei_compile_exps_alt es)
  | Ident id => Ident (rename_id id)
  | ast.Fun n e => ast.Fun (rename n) (sei_compile_exp_alt e)
  | ast.App op es => sei_app op (sei_compile_exps_alt es)
  | Log lop e1 e2 => Log lop (sei_compile_exp_alt e1) (sei_compile_exp_alt e2)
  | ast.If e1 e2 e3 => ast.If (sei_compile_exp_alt e1) (sei_compile_exp_alt e2) (sei_compile_exp_alt e3)
  | ast.Mat e pes => ast.Mat (sei_compile_exp_alt e) (sei_compile_pes_alt pes)
  | ast.Let xo e1 e2 => ast.Let (sei_rename_opt xo) (sei_compile_exp_alt e1) (sei_compile_exp_alt e2)
  | ast.Letrec funs e => ast.Letrec (sei_compile_funs_alt funs) (sei_compile_exp_alt e)
  | Tannot e t => sei_compile_exp_alt e
  | Lannot e l => sei_compile_exp_alt e
  | Open path e => Open path (sei_compile_exp_alt e)
  | Assert e sa => Assert (sei_compile_exp_alt e) sa
def sei_compile_exps_alt : List ast.exp → List ast.exp
  | [] => []
  | e :: es => sei_compile_exp_alt e :: sei_compile_exps_alt es
def sei_compile_pes_alt : List (ast.pat × ast.exp) → List (ast.pat × ast.exp)
  | [] => []
  | (p, e) :: pes => (source_eval_init.compile_pat p, sei_compile_exp_alt e) :: sei_compile_pes_alt pes
def sei_compile_funs_alt : List (mlstring × mlstring × ast.exp) → List (mlstring × mlstring × ast.exp)
  | [] => []
  | (f, x, e) :: funs => (rename f, rename x, sei_compile_exp_alt e) :: sei_compile_funs_alt funs
end

/- HOL4: (∀p locs e. sei_compile_dec_alt (Dlet locs p e) = Dlet locs (sei_compile_pat_alt p) (sei_compile_exp_alt e)) ∧
  (∀locs funs. sei_compile_dec_alt (Dletrec locs funs) = Dletrec locs (sei_compile_funs_alt funs)) ∧
  (∀tds locs. sei_compile_dec_alt (Dtype locs tds) = Dtype locs tds) ∧
  (∀tvs tn t locs. sei_compile_dec_alt (Dtabbrev locs tvs tn t) = Dtabbrev locs tvs tn t) ∧
  (∀ts locs cn. sei_compile_dec_alt (Dexn locs cn ts) = Dexn locs cn ts) ∧
  (∀mn ds. sei_compile_dec_alt (Dmod mn ds) = Dmod mn (sei_compile_decs_alt ds)) ∧
  (∀lds ds. sei_compile_dec_alt (Dlocal lds ds) = Dlocal (sei_compile_decs_alt lds) (sei_compile_decs_alt ds)) ∧
  (∀n. sei_compile_dec_alt (Denv n) = Denv (rename n)) ∧
  (∀path locs. sei_compile_dec_alt (Dopen locs path) = Dopen locs path) ∧ sei_compile_decs_alt [] = [] ∧
  ∀ds d. sei_compile_decs_alt (d::ds) = sei_compile_dec_alt d::sei_compile_decs_alt ds -/
mutual
def sei_compile_dec_alt : dec → dec
  | Dlet locs p e => Dlet locs (sei_compile_pat_alt p) (sei_compile_exp_alt e)
  | Dletrec locs funs => Dletrec locs (sei_compile_funs_alt funs)
  | Dtype locs tds => Dtype locs tds
  | Dtabbrev locs tvs tn t => Dtabbrev locs tvs tn t
  | Dexn locs cn ts => Dexn locs cn ts
  | Dmod mn ds => Dmod mn (sei_compile_decs_alt ds)
  | Dlocal lds ds => Dlocal (sei_compile_decs_alt lds) (sei_compile_decs_alt ds)
  | Denv n => Denv (rename n)
  | Dopen locs path => Dopen locs path
def sei_compile_decs_alt : List dec → List dec
  | [] => []
  | d :: ds => sei_compile_dec_alt d :: sei_compile_decs_alt ds
end

/- HOL4: (∀v env. compile_pat_alt env (Pvar v) = Pvar v) ∧ (∀env. compile_pat_alt env Pany = Pany) ∧
  (∀l env. compile_pat_alt env (Plit l) = Plit l) ∧
  (∀ps id env.
     compile_pat_alt env (Pcon id ps) = Pcon (OPTION_JOIN (OPTION_MAP (nsLookup env.c) id)) (compile_pats_alt env ps)) ∧
  (∀p env. compile_pat_alt env (Pref p) = Pref (compile_pat_alt env p)) ∧
  (∀p i env. compile_pat_alt env (Pas p i) = Pas (compile_pat_alt env p) i) ∧
  (∀t p env. compile_pat_alt env (Ptannot p t) = compile_pat_alt env p) ∧ (∀env. compile_pats_alt env [] = []) ∧
  ∀ps p env. compile_pats_alt env (p::ps) = compile_pat_alt env p::compile_pats_alt env ps -/
mutual
def compile_pat_alt : environment → ast.pat → flatLang.pat
  | env, ast.Pvar v => flatLang.Pvar v
  | env, ast.Pany => flatLang.Pany
  | env, ast.Plit l => flatLang.Plit l
  | env, ast.Pcon id ps =>
    flatLang.Pcon (OPTION_JOIN (OPTION_MAP («namespace».nsLookup (environment.c env)) id)) (compile_pats_alt env ps)
  | env, ast.Pref p => flatLang.Pref (compile_pat_alt env p)
  | env, ast.Pas p i => flatLang.Pas (compile_pat_alt env p) i
  | env, Ptannot p t => compile_pat_alt env p
def compile_pats_alt : environment → List ast.pat → List flatLang.pat
  | env, [] => []
  | env, p :: ps => compile_pat_alt env p :: compile_pats_alt env ps
end

/- HOL4: (∀idx. make_varls_alt idx [] = Con None NONE []) ∧
  (∀x idx. make_varls_alt idx [x] = App None (GlobalVarInit idx) [Var_local None x]) ∧
  ∀x v5 v4 idx.
    make_varls_alt idx (x::v4::v5) =
    Let None NONE (App None (GlobalVarInit idx) [Var_local None x]) (make_varls_alt (idx + 1) (v4::v5)) -/
def make_varls_alt : Nat → List mlstring → flatLang.exp
  | idx, [] => flatLang.Con None none []
  | idx, [x] => flatLang.App None (GlobalVarInit idx) [Var_local None x]
  | idx, x :: v4 :: v5 =>
    flatLang.Let None none (flatLang.App None (GlobalVarInit idx) [Var_local None x])
      (make_varls_alt (idx + 1) (v4 :: v5))

/- HOL4: (∀v m data. nsMap_alt data (Bind v m) = Bind (MAP (λ(n,x). (n,x,data)) v) (nsMap_alts data m)) ∧
  (∀data. nsMap_alts data [] = []) ∧
  ∀y xs x data. nsMap_alts data ((x,y)::xs) = (x,nsMap_alt data y)::nsMap_alts data xs -/
mutual
def nsMap_alt {α β γ δ : Type} : δ → «namespace».namespace α β γ → «namespace».namespace α β (γ × δ)
  | data, «namespace».Bind v m => «namespace».Bind (MAP (fun (n, x) => (n, x, data)) v) (nsMap_alts data m)
def nsMap_alts {α β γ δ : Type} : δ → List (α × «namespace».namespace α β γ) → List (α × «namespace».namespace α β (γ × δ))
  | data, [] => []
  | data, (x, y) :: xs => (x, nsMap_alt data y) :: nsMap_alts data xs
end

/- HOL4: (∀t p next n locs envs env e.
     compile_dec_alt t n next env envs (Dlet locs p e) =
     case simple_dlet p e of
       NONE =>
         (let
            n' = n + 4;
            xs = REVERSE (pat_bindings p);
            e' = compile_exp (xs ++ t) env e;
            l = LENGTH xs;
            n'' = n' + l
          in
            (n'',next with vidx := next.vidx + l,
             <|v :=
                 alist_to_ns
                   (case (p,alloc_defs n' next.vidx xs) of
                      (Pany,v1) => v1
                    | (Pvar v11,[]) => []
                    | (Pvar v11,[(x,Glob t i v35)]) => [(x,Glob t i (exp_info e))]
                    | (Pvar v11,(x,Glob t i v35)::v40::v41) => (x,Glob t i v35)::v40::v41
                    | (Pvar v11,(x,Local v36 v37)::v23) => (x,Local v36 v37)::v23
                    | (Plit v12,v1) => v1
                    | (Pcon v13 v14,v1) => v1
                    | (Pref v15,v1) => v1
                    | (Pas v16 v17,v1) => v1
                    | (Ptannot v18 v19,v1) => v1); c := nsEmpty|>,envs,
             [Mat None e' [(compile_pat env p,make_varls 0 None next.vidx xs)]]))
     | SOME (pv,v) =>
       case nsLookup env.v v of
         NONE => (n,next,<|v := nsEmpty; c := nsEmpty|>,envs,[])
       | SOME (Glob t i k) => (n,next,<|v := alist_to_ns [(pv,Glob t i k)]; c := nsEmpty|>,envs,[])
       | SOME (Local v10 v11) => (n,next,<|v := nsEmpty; c := nsEmpty|>,envs,[])) ∧
  (∀t next n locs funs envs env.
     compile_dec_alt t n next env envs (Dletrec locs funs) =
     (let
        fun_names = MAP FST funs;
        new_env = nsBindList (MAP (λx. (x,Local None x)) fun_names) env.v;
        flat_funs = compile_funs t (env with v := new_env) funs;
        n' = n + 1;
        env' = <|v := alist_to_ns (alloc_defs n' next.vidx (REVERSE fun_names)); c := nsEmpty|>
      in
        (n' + LENGTH funs,next with vidx := next.vidx + LENGTH funs,env',envs,
         [Letrec (join_all_names t) flat_funs (make_varls 0 None next.vidx (REVERSE fun_names))]))) ∧
  (∀type_def t next n locs envs env.
     compile_dec_alt t n next env envs (Dtype locs type_def) =
     (let
        new_env = MAPi (λtid (_0,_1,constrs). alloc_tags (next.tidx + tid) constrs) type_def
      in
        (n,next with tidx := next.tidx + LENGTH type_def,
         <|v := nsEmpty; c := FOLDL (λns (l,cids). nsAppend l ns) nsEmpty new_env|>,envs,[]))) ∧
  (∀v0 tvs tn t next n locs envs env.
     compile_dec_alt v0 n next env envs (Dtabbrev locs tvs tn t) = (n,next,empty_env,envs,[])) ∧
  (∀ts t next n locs envs env cn.
     compile_dec_alt t n next env envs (Dexn locs cn ts) =
     (n,next with eidx := next.eidx + 1,<|v := nsEmpty; c := nsSing cn (next.eidx,NONE)|>,envs,[])) ∧
  (∀t path next n locs envs env.
     compile_dec_alt t n next env envs (Dopen locs path) =
     case open_compile_env path env of NONE => (n,next,empty_env,envs,[]) | SOME opened => (n,next,opened,envs,[])) ∧
  (∀t next n mn envs env ds.
     compile_dec_alt t n next env envs (Dmod mn ds) =
     (let
        (n',next',new_env,envs',ds') = compile_decs_alt (mn::t) n next env envs ds
      in
        (n',next',lift_env mn new_env,envs',ds'))) ∧
  (∀t next n lds envs env ds.
     compile_dec_alt t n next env envs (Dlocal lds ds) =
     (let
        (n',next1,new_env1,envs',lds') = compile_decs_alt t n next env envs lds;
        (n'',next2,new_env2,envs'',ds') = compile_decs_alt t n' next1 (extend_env new_env1 env) envs' ds
      in
        (n'',next2,new_env2,envs'',lds' ++ ds'))) ∧
  (∀t next nenv n envs env.
     compile_dec_alt t n next env envs (Denv nenv) =
     (n + 1,next with vidx := next.vidx + 1,<|v := nsBind nenv (Glob None next.vidx NoInfo) nsEmpty; c := nsEmpty|>,
      envs with <|next := envs.next + 1; envs := insert envs.next env envs.envs|>,
      [App None (GlobalVarInit next.vidx) [env_id_tuple envs.generation envs.next]])) ∧
  (∀t next n envs env. compile_decs_alt t n next env envs [] = (n,next,empty_env,envs,[])) ∧
  ∀t next n envs env ds d.
    compile_decs_alt t n next env envs (d::ds) =
    (let
       (n',next1,new_env1,envs1,d') = compile_dec_alt t n next env envs d;
       (n'',next2,new_env2,envs2,ds') = compile_decs_alt t n' next1 (extend_env new_env1 env) envs1 ds
     in
       (n'',next2,extend_env new_env2 new_env1,envs2,d' ++ ds')) -/
mutual
def compile_dec_alt : List mlstring → Nat → next_indices → environment → environment_generation_store → dec → Nat × next_indices × environment × environment_generation_store × List flatLang.exp
  | t, n, next, env, envs, Dlet locs p e =>
    match simple_dlet p e with
    | none =>
      (let n' := n + 4;
      let xs := REVERSE (ast.pat_bindings p);
      let e' := source_to_flat.compile_exp (APPEND xs t) env e;
      let l := LENGTH xs;
      let n'' := n' + l;
      (n'', { next with vidx := next_indices.vidx next + l },
        {
          c := «namespace».nsEmpty,
          v :=
            «namespace».alist_to_ns
              (match (p, alloc_defs n' (next_indices.vidx next) xs) with
              | (v, v1) =>
                match v with
                | .Pvar _ =>
                  (match v1 with
                  | [] => []
                  | v22 :: v23 =>
                    match v22 with
                    | (x, v27) =>
                      match v27 with
                      | .Glob t i v35 =>
                        (match v23 with
                        | [] => [(x, Glob t i (exp_info e))]
                        | v40 :: v41 => (x, Glob t i v35) :: v40 :: v41)
                      | .Local v36 v37 => (x, Local v36 v37) :: v23)
                | _ => v1) :
          environment },
        envs, [flatLang.Mat None e' [(source_to_flat.compile_pat env p, make_varls 0 None (next_indices.vidx next) xs)]]))
    | some v2 =>
      match v2 with
      | (pv, v) =>
        match «namespace».nsLookup (environment.v env) v with
        | none => (n, next, { c := «namespace».nsEmpty, v := «namespace».nsEmpty : environment }, envs, [])
        | some v1 =>
          match v1 with
          | .Glob t i k =>
            (n, next, { c := «namespace».nsEmpty, v := «namespace».alist_to_ns [(pv, Glob t i k)] : environment }, envs,
              [])
          | .Local _ _ => (n, next, { c := «namespace».nsEmpty, v := «namespace».nsEmpty : environment }, envs, [])
  | t, n, next, env, envs, Dletrec locs funs =>
    let fun_names := MAP Prod.fst funs;
    let new_env := «namespace».nsBindList (MAP (fun x => (x, Local None x)) fun_names) (environment.v env);
    let flat_funs := compile_funs t { env with v := new_env } funs;
    let n' := n + 1;
    let env' :=
      {
        c := «namespace».nsEmpty,
        v := «namespace».alist_to_ns (alloc_defs n' (next_indices.vidx next) (REVERSE fun_names)) : environment };
    (n' + LENGTH funs, { next with vidx := next_indices.vidx next + LENGTH funs }, env', envs,
      [flatLang.Letrec (join_all_names t) flat_funs (make_varls 0 None (next_indices.vidx next) (REVERSE fun_names))])
  | t, n, next, env, envs, Dtype locs type_def =>
    let new_env := MAPi (fun tid (_, (_, constrs)) => alloc_tags (next_indices.tidx next + tid) constrs) type_def;
    (n, { next with tidx := next_indices.tidx next + LENGTH type_def },
      { c := FOLDL (fun ns (l, _) => «namespace».nsAppend l ns) «namespace».nsEmpty new_env, v := «namespace».nsEmpty :
        environment },
      envs, [])
  | v0, n, next, env, envs, Dtabbrev locs tvs tn t => (n, next, empty_env, envs, [])
  | t, n, next, env, envs, Dexn locs cn ts =>
    (n, { next with eidx := next_indices.eidx next + 1 },
      { c := «namespace».nsSing cn (next_indices.eidx next, none), v := «namespace».nsEmpty : environment }, envs, [])
  | t, n, next, env, envs, Dopen locs path =>
    match open_compile_env path env with
    | none => (n, next, empty_env, envs, [])
    | some opened => (n, next, opened, envs, [])
  | t, n, next, env, envs, Dmod mn ds =>
    let (n', (next', (new_env, (envs', ds')))) := compile_decs_alt (mn :: t) n next env envs ds;
    (n', next', lift_env mn new_env, envs', ds')
  | t, n, next, env, envs, Dlocal lds ds =>
    let (n', (next1, (new_env1, (envs', lds')))) := compile_decs_alt t n next env envs lds;
    let (n'', (next2, (new_env2, (envs'', ds')))) := compile_decs_alt t n' next1 (extend_env new_env1 env) envs' ds;
    (n'', next2, new_env2, envs'', APPEND lds' ds')
  | t, n, next, env, envs, Denv nenv =>
    (n + 1, { next with vidx := next_indices.vidx next + 1 },
      {
        c := «namespace».nsEmpty,
        v := «namespace».nsBind nenv (Glob None (next_indices.vidx next) NoInfo) «namespace».nsEmpty : environment },
      { envs with
        envs := sptree.insert (environment_generation_store.next envs) env (environment_generation_store.envs envs),
        next := environment_generation_store.next envs + 1 },
      [flatLang.App None (GlobalVarInit (next_indices.vidx next))
          [env_id_tuple (environment_generation_store.generation envs) (environment_generation_store.next envs)]])
def compile_decs_alt : List mlstring → Nat → next_indices → environment → environment_generation_store → List dec → Nat × next_indices × environment × environment_generation_store × List flatLang.exp
  | t, n, next, env, envs, [] => (n, next, empty_env, envs, [])
  | t, n, next, env, envs, d :: ds =>
    let (n', (next1, (new_env1, (envs1, d')))) := compile_dec_alt t n next env envs d;
    let (n'', (next2, (new_env2, (envs2, ds')))) := compile_decs_alt t n' next1 (extend_env new_env1 env) envs1 ds;
    (n'', next2, extend_env new_env2 new_env1, envs2, APPEND d' ds')
end

/- HOL4: (∀v2 v1 v0 exp. compile_pat_bindings_clocked v0 v1 v2 [] exp = (LN,exp)) ∧
  (∀v4 v3 v20 v19 exp. compile_pat_bindings_clocked 0 v3 v4 (v19::v20) exp = (LN,exp)) ∧
  (∀v6 v5 t m i exp ck.
     compile_pat_bindings_clocked (SUC ck) t i ((Pany,v5,v6)::m) exp = compile_pat_bindings_clocked ck t i m exp) ∧
  (∀x t s m k i exp ck.
     compile_pat_bindings_clocked (SUC ck) t i ((Pvar s,k,x)::m) exp =
     (let (spt,exp2) = compile_pat_bindings_clocked ck t i m exp in (insert k () spt,Let t (SOME s) x exp2))) ∧
  (∀v9 v8 v7 t m i exp ck.
     compile_pat_bindings_clocked (SUC ck) t i ((Plit v7,v8,v9)::m) exp = compile_pat_bindings_clocked ck t i m exp) ∧
  (∀x v10 t ps m k i exp ck.
     compile_pat_bindings_clocked (SUC ck) t i ((Pcon v10 ps,k,x)::m) exp =
     (let
        j_nms =
          MAP (λ(j,p). (let k = i + 1 + j; nm = enc_num_to_name k in ((j,nm),p,k,Var_local t nm))) (enumerate 0 ps);
        (spt,exp2) = compile_pat_bindings_clocked ck t (i + 2 + LENGTH ps) (MAP SND j_nms ++ m) exp;
        j_nms_used = FILTER (λ(_1,_2,k,_3). IS_SOME (lookup k spt)) j_nms;
        exp3 = FOLDR (λ((j,nm),_0) exp. Let t (SOME nm) (App t (El j) [x]) exp) exp2 j_nms_used;
        spt2 = if NULL j_nms_used then spt else insert k () spt
      in
        (spt2,exp3))) ∧
  (∀x v t p m k i exp ck.
     compile_pat_bindings_clocked (SUC ck) t i ((Pas p v,k,x)::m) exp =
     (let
        nm = enc_num_to_name (i + 1);
        (spt,exp2) = compile_pat_bindings_clocked ck t (i + 2) ((p,i + 1,Var_local t nm)::m) exp
      in
        (insert k () spt,Let t (SOME v) x (Let t (SOME nm) (Var_local t v) exp2)))) ∧
  ∀x t p m k i exp ck.
    compile_pat_bindings_clocked (SUC ck) t i ((Pref p,k,x)::m) exp =
    (let
       nm = enc_num_to_name (i + 1);
       (spt,exp2) = compile_pat_bindings_clocked ck t (i + 2) ((p,i + 1,Var_local t nm)::m) exp
     in
       (insert k () spt,Let t (SOME nm) (App t (El 0) [x]) exp2)) -/
def compile_pat_bindings_clocked : Nat → tra → Nat → List (flatLang.pat × Nat × flatLang.exp) → flatLang.exp → spt Unit × flatLang.exp
  | v0, v1, v2, [], exp => (LN, exp)
  | 0, v3, v4, v19 :: v20, exp => (LN, exp)
  | Nat.succ ck, t, i, (flatLang.Pany, v5, v6) :: m, exp => compile_pat_bindings_clocked ck t i m exp
  | Nat.succ ck, t, i, (flatLang.Pvar s, k, x) :: m, exp =>
    let (spt, exp2) := compile_pat_bindings_clocked ck t i m exp;
    (sptree.insert k PUnit.unit spt, flatLang.Let t (some s) x exp2)
  | Nat.succ ck, t, i, (flatLang.Plit v7, v8, v9) :: m, exp => compile_pat_bindings_clocked ck t i m exp
  | Nat.succ ck, t, i, (flatLang.Pcon v10 ps, k, x) :: m, exp =>
    let j_nms :=
      MAP
        (fun (j, p) =>
          let k := i + 1 + j;
          let nm := enc_num_to_name k;
          ((j, nm), p, k, Var_local t nm))
        (enumerate 0 ps);
    let (spt, exp2) := compile_pat_bindings_clocked ck t (i + 2 + LENGTH ps) (APPEND (MAP Prod.snd j_nms) m) exp;
    let j_nms_used := FILTER (fun (_, (_, (k, _))) => IS_SOME (lookup k spt)) j_nms;
    let exp3 :=
      FOLDR (fun ((j, nm), _) => fun exp => flatLang.Let t (some nm) (flatLang.App t (flatLang.El j) [x]) exp) exp2
        j_nms_used;
    let spt2 := if NULL j_nms_used then spt else sptree.insert k PUnit.unit spt;
    (spt2, exp3)
  | Nat.succ ck, t, i, (flatLang.Pas p v, k, x) :: m, exp =>
    let nm := enc_num_to_name (i + 1);
    let (spt, exp2) := compile_pat_bindings_clocked ck t (i + 2) ((p, i + 1, Var_local t nm) :: m) exp;
    (sptree.insert k PUnit.unit spt, flatLang.Let t (some v) x (flatLang.Let t (some nm) (Var_local t v) exp2))
  | Nat.succ ck, t, i, (flatLang.Pref p, k, x) :: m, exp =>
    let nm := enc_num_to_name (i + 1);
    let (spt, exp2) := compile_pat_bindings_clocked ck t (i + 2) ((p, i + 1, Var_local t nm) :: m) exp;
    (sptree.insert k PUnit.unit spt, flatLang.Let t (some nm) (flatLang.App t (flatLang.El 0) [x]) exp2)

/- HOL4: pat_size_alt Pany = 0 ∧ (∀s. pat_size_alt (Pvar s) = 1 + mlstring_size s) ∧
  (∀l. pat_size_alt (Plit l) = 1 + lit_size l) ∧
  (∀ps c.
     pat_size_alt (Pcon c ps) =
     1 +
     (option_size (pair_size (λx. x) (option_size (pair_size (λx. x) (list_size (pair_size (λx. x) (λx. x)))))) c +
      pat_sizes_alt ps)) ∧ (∀s p. pat_size_alt (Pas p s) = 1 + (pat_size_alt p + mlstring_size s)) ∧
  (∀p. pat_size_alt (Pref p) = 1 + pat_size_alt p) ∧ pat_sizes_alt [] = 0 ∧
  ∀ps p. pat_sizes_alt (p::ps) = 1 + (pat_size_alt p + pat_sizes_alt ps) -/
mutual
def pat_size_alt : flatLang.pat → Nat
  | flatLang.Pany => 0
  | flatLang.Pvar s => 1 + mlstring_size s
  | flatLang.Plit l => 1 + lit_size l
  | flatLang.Pcon c ps =>
    1 +
      (option_size
          (pair_size (fun x => x) (option_size (pair_size (fun x => x) (list_size (pair_size (fun x => x) fun x => x)))))
          c +
        pat_sizes_alt ps)
  | flatLang.Pas p s => 1 + (pat_size_alt p + mlstring_size s)
  | flatLang.Pref p => 1 + pat_size_alt p
def pat_sizes_alt : List flatLang.pat → Nat
  | [] => 0
  | p :: ps => 1 + (pat_size_alt p + pat_sizes_alt ps)
end

/- HOL4: (∀xs t. naive_pattern_match_clocked 0 t xs = Bool t T) ∧
  (∀t ck. naive_pattern_match_clocked (SUC ck) t [] = Bool t T) ∧
  (∀v0 t mats ck. naive_pattern_match_clocked (SUC ck) t ((Pany,v0)::mats) = naive_pattern_match_clocked ck t mats) ∧
  (∀v2 v1 t mats ck. naive_pattern_match_clocked (SUC ck) t ((Pvar v1,v2)::mats) = naive_pattern_match_clocked ck t mats) ∧
  (∀v t mats l ck.
     naive_pattern_match_clocked (SUC ck) t ((Plit l,v)::mats) =
     SmartIf t (App t (Src Equality) [v; Lit t l]) (naive_pattern_match_clocked ck t mats) (Bool t F)) ∧
  (∀v t ps mats ck.
     naive_pattern_match_clocked (SUC ck) t ((Pcon NONE ps,v)::mats) =
     naive_pattern_match_clocked ck t (MAPi (λi p. (p,App t (El i) [v])) ps ++ mats)) ∧
  (∀v t p mats i ck.
     naive_pattern_match_clocked (SUC ck) t ((Pas p i,v)::mats) = naive_pattern_match_clocked ck t ((p,v)::mats)) ∧
  (∀v t stmp ps mats ck.
     naive_pattern_match_clocked (SUC ck) t ((Pcon (SOME stmp) ps,v)::mats) =
     SmartIf t (App t (TagLenEq (encode_ctor_tag (FST stmp) (OPTION_MAP FST (SND stmp))) (LENGTH ps)) [v])
       (naive_pattern_match_clocked ck t (MAPi (λi p. (p,App t (El i) [v])) ps ++ mats)) (Bool t F)) ∧
  ∀v t p mats ck.
    naive_pattern_match_clocked (SUC ck) t ((Pref p,v)::mats) =
    naive_pattern_match_clocked ck t ((p,App t (El 0) [v])::mats) -/
def naive_pattern_match_clocked : Nat → tra → List (flatLang.pat × flatLang.exp) → flatLang.exp
  | 0, t, xs => flatLang.Bool t True
  | Nat.succ ck, t, [] => flatLang.Bool t True
  | Nat.succ ck, t, (flatLang.Pany, v0) :: mats => naive_pattern_match_clocked ck t mats
  | Nat.succ ck, t, (flatLang.Pvar v1, v2) :: mats => naive_pattern_match_clocked ck t mats
  | Nat.succ ck, t, (flatLang.Plit l, v) :: mats =>
    SmartIf t (flatLang.App t (Src Equality) [v, flatLang.Lit t l]) (naive_pattern_match_clocked ck t mats)
      (flatLang.Bool t False)
  | Nat.succ ck, t, (flatLang.Pcon none ps, v) :: mats =>
    naive_pattern_match_clocked ck t (APPEND (MAPi (fun i p => (p, flatLang.App t (flatLang.El i) [v])) ps) mats)
  | Nat.succ ck, t, (flatLang.Pas p i, v) :: mats => naive_pattern_match_clocked ck t ((p, v) :: mats)
  | Nat.succ ck, t, (flatLang.Pcon (some stmp) ps, v) :: mats =>
    SmartIf t
      (flatLang.App t
        (flatLang.TagLenEq (encode_ctor_tag (Prod.fst stmp) (OPTION_MAP Prod.fst (Prod.snd stmp))) (LENGTH ps)) [v])
      (naive_pattern_match_clocked ck t (APPEND (MAPi (fun i p => (p, flatLang.App t (flatLang.El i) [v])) ps) mats))
      (flatLang.Bool t False)
  | Nat.succ ck, t, (flatLang.Pref p, v) :: mats =>
    naive_pattern_match_clocked ck t ((p, flatLang.App t (flatLang.El 0) [v]) :: mats)

/- HOL4: ∀v0 t v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀n. v0 = SUC n ⇒
             ∀v0 v1'.
               v1 = v0::v1' ⇒
               ∀v0' v1''.
                 v0 = (v0',v1'') ⇒
                 (v0' = Pany ⇒ naive_pattern_match_clocked_pre n t v1') ∧
                 (∀v0''. v0' = Pvar v0'' ⇒ naive_pattern_match_clocked_pre n t v1') ∧
                 (∀v0''. v0' = Plit v0'' ⇒ naive_pattern_match_clocked_pre n t v1') ∧
                 (∀v0'' v1'³'.
                    v0' = Pcon v0'' v1'³' ⇒
                    (v0'' = NONE ⇒
                     naive_pattern_match_clocked_pre n t
                       (list_mapi 0 (λv10 v11. (v11,App t (El v10) [v1''])) v1'³' ++ v1')) ∧
                    ∀v0'.
                      v0'' = SOME v0' ⇒
                      naive_pattern_match_clocked_pre n t
                        (list_mapi 0 (λv11 v12. (v12,App t (El v11) [v1''])) v1'³' ++ v1')) ∧
                 (∀v0'' v1'³'. v0' = Pas v0'' v1'³' ⇒ naive_pattern_match_clocked_pre n t ((v0'',v1'')::v1')) ∧
                 ∀v0''. v0' = Pref v0'' ⇒ naive_pattern_match_clocked_pre n t ((v0'',App t (El 0) [v1''])::v1')) ⇒
    naive_pattern_match_clocked_pre v0 t v -/
inductive naive_pattern_match_clocked_pre : Nat → tra → List (flatLang.pat × flatLang.exp) → Prop where
  | rule1 : ∀ (v0 : Nat) (t : tra) (v : List (flatLang.pat × flatLang.exp)),
        (∀ (v' : Nat × List (flatLang.pat × flatLang.exp)),
            v' = (v0, v) →
              ∀ (v0 : Nat) (v1 : List (flatLang.pat × flatLang.exp)),
                v' = (v0, v1) →
                  ∀ (n : Nat),
                    v0 = Nat.succ n →
                      ∀ (v0 : flatLang.pat × flatLang.exp) (v1' : List (flatLang.pat × flatLang.exp)),
                        v1 = v0 :: v1' →
                          ∀ (v0' : flatLang.pat) (v1'' : flatLang.exp),
                            v0 = (v0', v1'') → v0' = flatLang.Pany → naive_pattern_match_clocked_pre n t v1') →
          (∀ (v' : Nat × List (flatLang.pat × flatLang.exp)),
              v' = (v0, v) →
                ∀ (v0 : Nat) (v1 : List (flatLang.pat × flatLang.exp)),
                  v' = (v0, v1) →
                    ∀ (n : Nat),
                      v0 = Nat.succ n →
                        ∀ (v0 : flatLang.pat × flatLang.exp) (v1' : List (flatLang.pat × flatLang.exp)),
                          v1 = v0 :: v1' →
                            ∀ (v0' : flatLang.pat) (v1'' : flatLang.exp),
                              v0 = (v0', v1'') →
                                ∀ (v0'' : mlstring), v0' = flatLang.Pvar v0'' → naive_pattern_match_clocked_pre n t v1') →
            (∀ (v' : Nat × List (flatLang.pat × flatLang.exp)),
                v' = (v0, v) →
                  ∀ (v0 : Nat) (v1 : List (flatLang.pat × flatLang.exp)),
                    v' = (v0, v1) →
                      ∀ (n : Nat),
                        v0 = Nat.succ n →
                          ∀ (v0 : flatLang.pat × flatLang.exp) (v1' : List (flatLang.pat × flatLang.exp)),
                            v1 = v0 :: v1' →
                              ∀ (v0' : flatLang.pat) (v1'' : flatLang.exp),
                                v0 = (v0', v1'') →
                                  ∀ (v0'' : ast.lit), v0' = flatLang.Plit v0'' → naive_pattern_match_clocked_pre n t v1') →
              (∀ (v' : Nat × List (flatLang.pat × flatLang.exp)),
                  v' = (v0, v) →
                    ∀ (v0 : Nat) (v1 : List (flatLang.pat × flatLang.exp)),
                      v' = (v0, v1) →
                        ∀ (n : Nat),
                          v0 = Nat.succ n →
                            ∀ (v0 : flatLang.pat × flatLang.exp) (v1' : List (flatLang.pat × flatLang.exp)),
                              v1 = v0 :: v1' →
                                ∀ (v0' : flatLang.pat) (v1'' : flatLang.exp),
                                  v0 = (v0', v1'') →
                                    ∀ (v0'' : Option (Nat × Option (Nat × List (Nat × Nat)))) (v1''' : List flatLang.pat),
                                      v0' = flatLang.Pcon v0'' v1''' →
                                        v0'' = none →
                                          naive_pattern_match_clocked_pre n t
                                            (APPEND
                                              (list_mapi 0 (fun v10 v11 => (v11, flatLang.App t (flatLang.El v10) [v1'']))
                                                v1''')
                                              v1')) →
                (∀ (v' : Nat × List (flatLang.pat × flatLang.exp)),
                    v' = (v0, v) →
                      ∀ (v0 : Nat) (v1 : List (flatLang.pat × flatLang.exp)),
                        v' = (v0, v1) →
                          ∀ (n : Nat),
                            v0 = Nat.succ n →
                              ∀ (v0 : flatLang.pat × flatLang.exp) (v1' : List (flatLang.pat × flatLang.exp)),
                                v1 = v0 :: v1' →
                                  ∀ (v0' : flatLang.pat) (v1'' : flatLang.exp),
                                    v0 = (v0', v1'') →
                                      ∀ (v0'' : Option (Nat × Option (Nat × List (Nat × Nat)))) (v1''' : List flatLang.pat),
                                        v0' = flatLang.Pcon v0'' v1''' →
                                          ∀ (v0' : Nat × Option (Nat × List (Nat × Nat))),
                                            v0'' = some v0' →
                                              naive_pattern_match_clocked_pre n t
                                                (APPEND
                                                  (list_mapi 0
                                                    (fun v11 v12 => (v12, flatLang.App t (flatLang.El v11) [v1''])) v1''')
                                                  v1')) →
                  (∀ (v' : Nat × List (flatLang.pat × flatLang.exp)),
                      v' = (v0, v) →
                        ∀ (v0 : Nat) (v1 : List (flatLang.pat × flatLang.exp)),
                          v' = (v0, v1) →
                            ∀ (n : Nat),
                              v0 = Nat.succ n →
                                ∀ (v0 : flatLang.pat × flatLang.exp) (v1' : List (flatLang.pat × flatLang.exp)),
                                  v1 = v0 :: v1' →
                                    ∀ (v0' : flatLang.pat) (v1'' : flatLang.exp),
                                      v0 = (v0', v1'') →
                                        ∀ (v0'' : flatLang.pat) (v1''' : mlstring),
                                          v0' = flatLang.Pas v0'' v1''' →
                                            naive_pattern_match_clocked_pre n t ((v0'', v1'') :: v1')) →
                    (∀ (v' : Nat × List (flatLang.pat × flatLang.exp)),
                        v' = (v0, v) →
                          ∀ (v0 : Nat) (v1 : List (flatLang.pat × flatLang.exp)),
                            v' = (v0, v1) →
                              ∀ (n : Nat),
                                v0 = Nat.succ n →
                                  ∀ (v0 : flatLang.pat × flatLang.exp) (v1' : List (flatLang.pat × flatLang.exp)),
                                    v1 = v0 :: v1' →
                                      ∀ (v0' : flatLang.pat) (v1'' : flatLang.exp),
                                        v0 = (v0', v1'') →
                                          ∀ (v0'' : flatLang.pat),
                                            v0' = flatLang.Pref v0'' →
                                              naive_pattern_match_clocked_pre n t
                                                ((v0'', flatLang.App t (flatLang.El 0) [v1'']) :: v1')) →
                      naive_pattern_match_clocked_pre v0 t v

/- HOL4: encode_pat_alt Pany = Any ∧ (∀l. encode_pat_alt (Plit l) = Lit l) ∧ (∀v0. encode_pat_alt (Pvar v0) = Any) ∧
  (∀stmp ps.
     encode_pat_alt (Pcon stmp ps) =
     Cons
       (case stmp of
          NONE => NONE
        | SOME (i,NONE) => SOME (encode_ctor_tag i NONE,NONE)
        | SOME (i,SOME (ty,ctors)) =>
          SOME (encode_ctor_tag i (SOME ty),SOME (MAP (λ(tag,arity). (encode_ctor_tag tag (SOME ty),arity)) ctors)))
       (encode_pats_alt ps)) ∧ (∀v p. encode_pat_alt (Pas p v) = encode_pat_alt p) ∧
  (∀p. encode_pat_alt (Pref p) = Ref (encode_pat_alt p)) ∧ encode_pats_alt [] = [] ∧
  ∀xs x. encode_pats_alt (x::xs) = encode_pat_alt x::encode_pats_alt xs -/
mutual
def encode_pat_alt : flatLang.pat → pattern_semantics.pat
  | flatLang.Pany => Any
  | flatLang.Plit l => pattern_semantics.Lit l
  | flatLang.Pvar v0 => Any
  | flatLang.Pcon stmp ps =>
    pattern_semantics.Cons
      (match stmp with
      | none => none
      | some v =>
        match v with
        | (i, v2) =>
          match v2 with
          | none => some (encode_ctor_tag i none, none)
          | some v3 =>
            match v3 with
            | (ty, ctors) =>
              some
                (encode_ctor_tag i (some ty),
                  some (MAP (fun (tag, arity) => (encode_ctor_tag tag (some ty), arity)) ctors)))
      (encode_pats_alt ps)
  | flatLang.Pas p v => encode_pat_alt p
  | flatLang.Pref p => Ref (encode_pat_alt p)
def encode_pats_alt : List flatLang.pat → List pattern_semantics.pat
  | [] => []
  | x :: xs => encode_pat_alt x :: encode_pats_alt xs
end

/- HOL4: ∀name. (¬(strlen name < 2) ⇒ strlen name ≠ 0 ∧ 1 < strlen name) ⇒ flat_pattern_dec_name_to_num_pre name -/
inductive flat_pattern_dec_name_to_num_pre : mlstring → Prop where
  | rule1 : ∀ (name : mlstring), (¬strlen name < 2 → ¬strlen name = 0 ∧ 1 < strlen name) → flat_pattern_dec_name_to_num_pre name

/- HOL4: (∀vid t cfg. compile_exp_alt cfg (Var_local t vid) = (dec_name_to_num vid,F,Var_local t vid)) ∧
  (∀x t cfg. compile_exp_alt cfg (Raise t x) = (let (i,sg,y) = compile_exp_alt cfg x in (i,sg,Raise t y))) ∧
  (∀x t ps cfg.
     compile_exp_alt cfg (Handle t x ps) =
     (let
        (i,sgx,y) = compile_exp_alt cfg x;
        (j,sgp,ps2) = compile_match_alt cfg ps;
        k = MAX i j + 2;
        nm = enc_num_to_name k;
        v = Var_local t nm;
        r = Raise t v;
        exp = compile_pats cfg sgp t k v r ps2
      in
        (k,sgx ∨ sgp,Handle t y [(Pvar nm,exp)]))) ∧
  (∀xs ts t cfg.
     compile_exp_alt cfg (Con t ts xs) =
     (let (i,sg,ys) = compile_exp_alts_alt cfg (REVERSE xs) in (i,sg,Con t ts (REVERSE ys)))) ∧
  (∀x vs t cfg. compile_exp_alt cfg (Fun t vs x) = (let (i,sg,y) = compile_exp_alt cfg x in (i,sg,Fun t vs y))) ∧
  (∀xs t op cfg.
     compile_exp_alt cfg (App t op xs) =
     (let (i,sg,ys) = compile_exp_alts_alt cfg (REVERSE xs) in (i,sg ∨ op_sets_globals op,App t op (REVERSE ys)))) ∧
  (∀x t ps cfg.
     compile_exp_alt cfg (Mat t x ps) =
     (let
        (i,sgx,y) = compile_exp_alt cfg x;
        (j,sgp,ps2) = compile_match_alt cfg ps;
        k = MAX i j + 2;
        nm = enc_num_to_name k;
        v = Var_local t nm;
        r = Raise t (Con t (SOME (bind_tag,NONE)) []);
        exp = compile_pats cfg sgp t k v r ps2
      in
        (k,sgx ∨ sgp,Let t (SOME nm) y exp))) ∧
  (∀x2 x1 v t cfg.
     compile_exp_alt cfg (Let t v x1 x2) =
     (let
        (i,sg1,y1) = compile_exp_alt cfg x1;
        (j,sg2,y2) = compile_exp_alt cfg x2;
        k = case v of NONE => 0 | SOME vid => dec_name_to_num vid
      in
        (MAX i (MAX j k),sg1 ∨ sg2,Let t v y1 y2))) ∧
  (∀x t fs cfg.
     compile_exp_alt cfg (Letrec t fs x) =
     (let
        ys = compile_letexps_alt cfg fs;
        (i,sgx,y) = compile_exp_alt cfg x;
        j = MAX_LIST (MAP (λ(_6,_7,j,_8,_9). j) ys);
        sgfs = EXISTS (λ(_2,_3,_4,sg,_5). sg) ys;
        fs2 = MAP (λ(a,b,_0,_1,exp). (a,b,exp)) ys
      in
        (MAX i j,sgfs ∨ sgx,Letrec t fs2 y))) ∧
  (∀x3 x2 x1 t cfg.
     compile_exp_alt cfg (If t x1 x2 x3) =
     (let
        (i,sg1,y1) = compile_exp_alt cfg x1;
        (j,sg2,y2) = compile_exp_alt cfg x2;
        (k,sg3,y3) = compile_exp_alt cfg x3
      in
        (MAX i (MAX j k),sg1 ∨ sg2 ∨ sg3,SmartIf t y1 y2 y3))) ∧
  (∀x t cfg. compile_exp_alt cfg (Tick t x) = (let (i,sg,y) = compile_exp_alt cfg x in (i,sg,Tick t y))) ∧
  (∀v11 v10 cfg. compile_exp_alt cfg (Lit v10 v11) = (0,F,Lit v10 v11)) ∧
  (∀cfg. compile_exp_alts_alt cfg [] = (0,F,[])) ∧
  (∀xs x cfg.
     compile_exp_alts_alt cfg (x::xs) =
     (let (i,sgx,y) = compile_exp_alt cfg x; (j,sgy,ys) = compile_exp_alts_alt cfg xs in (MAX i j,sgx ∨ sgy,y::ys))) ∧
  (∀cfg. compile_letexps_alt cfg [] = []) ∧
  (∀xs cfg c b a. compile_letexps_alt cfg ((a,b,c)::xs) = (a,b,compile_exp_alt cfg c)::compile_letexps_alt cfg xs) ∧
  (∀cfg. compile_match_alt cfg [] = (0,F,[])) ∧
  ∀x ps p cfg.
    compile_match_alt cfg ((p,x)::ps) =
    (let
       (i,sgx,y) = compile_exp_alt cfg x;
       j = max_dec_name (pat_bindings p);
       (k,sgp,ps2) = compile_match_alt cfg ps
     in
       (MAX i (MAX j k),sgx ∨ sgp,(p,y)::ps2)) -/
mutual
def compile_exp_alt : config → flatLang.exp → Nat × Prop × flatLang.exp
  | cfg, Var_local t vid => (dec_name_to_num vid, False, Var_local t vid)
  | cfg, flatLang.Raise t x =>
    let (i, (sg, y)) := compile_exp_alt cfg x;
    (i, sg, flatLang.Raise t y)
  | cfg, flatLang.Handle t x ps =>
    let (i, (sgx, y)) := compile_exp_alt cfg x;
    let (j, (sgp, ps2)) := compile_match_alt cfg ps;
    let k := MAX i j + (2 : Nat);
    let nm := enc_num_to_name k;
    let v := Var_local t nm;
    let r := flatLang.Raise t v;
    let exp := compile_pats cfg sgp t k v r ps2;
    (k, sgx ∨ sgp, flatLang.Handle t y [(flatLang.Pvar nm, exp)])
  | cfg, flatLang.Con t ts xs =>
    let (i, (sg, ys)) := compile_exp_alts_alt cfg (REVERSE xs);
    (i, sg, flatLang.Con t ts (REVERSE ys))
  | cfg, flatLang.Fun t vs x =>
    let (i, (sg, y)) := compile_exp_alt cfg x;
    (i, sg, flatLang.Fun t vs y)
  | cfg, flatLang.App t op xs =>
    let (i, (sg, ys)) := compile_exp_alts_alt cfg (REVERSE xs);
    (i, sg ∨ op_sets_globals op, flatLang.App t op (REVERSE ys))
  | cfg, flatLang.Mat t x ps =>
    let (i, (sgx, y)) := compile_exp_alt cfg x;
    let (j, (sgp, ps2)) := compile_match_alt cfg ps;
    let k := MAX i j + (2 : Nat);
    let nm := enc_num_to_name k;
    let v := Var_local t nm;
    let r := flatLang.Raise t (flatLang.Con t (some (bind_tag, none)) []);
    let exp := compile_pats cfg sgp t k v r ps2;
    (k, sgx ∨ sgp, flatLang.Let t (some nm) y exp)
  | cfg, flatLang.Let t v x1 x2 =>
    let (i, (sg1, y1)) := compile_exp_alt cfg x1;
    let (j, (sg2, y2)) := compile_exp_alt cfg x2;
    let k :=
      match hm : v with
      | none => (0 : Nat)
      | some vid => dec_name_to_num vid;
    (MAX i (MAX j k), sg1 ∨ sg2, flatLang.Let t v y1 y2)
  | cfg, flatLang.Letrec t fs x =>
    let ys := compile_letexps_alt cfg fs;
    let (i, (sgx, y)) := compile_exp_alt cfg x;
    let j :=
      MAX_LIST
        (MAP
          (fun x =>
            match hx : x with
            | (_, (_, (j, (_, _)))) => j)
          ys);
    let sgfs :=
      EXISTS
        (fun x =>
          match hx : x with
          | (_, (_, (_, (sg, _)))) => sg)
        ys;
    let fs2 :=
      (MAP
          (fun x =>
            match hx : x with
            | (a, (b, (_, (_, exp)))) => (a, b, exp))
          ys :
        List (mlstring × mlstring × flatLang.exp));
    (MAX i j, sgfs ∨ sgx, flatLang.Letrec t fs2 y)
  | cfg, flatLang.If t x1 x2 x3 =>
    let (i, (sg1, y1)) := compile_exp_alt cfg x1;
    let (j, (sg2, y2)) := compile_exp_alt cfg x2;
    let (k, (sg3, y3)) := compile_exp_alt cfg x3;
    (MAX i (MAX j k), sg1 ∨ sg2 ∨ sg3, SmartIf t y1 y2 y3)
  | cfg, flatLang.Tick t x =>
    let (i, (sg, y)) := compile_exp_alt cfg x;
    (i, sg, flatLang.Tick t y)
  | cfg, flatLang.Lit v10 v11 => (0, False, flatLang.Lit v10 v11)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
def compile_exp_alts_alt : config → List flatLang.exp → Nat × Prop × List flatLang.exp
  | cfg, [] => (0, False, [])
  | cfg, x :: xs =>
    let (i, (sgx, y)) := compile_exp_alt cfg x;
    let (j, (sgy, ys)) := compile_exp_alts_alt cfg xs;
    (MAX i j, sgx ∨ sgy, y :: ys)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
def compile_letexps_alt : config → List (mlstring × mlstring × flatLang.exp) → List (mlstring × mlstring × Nat × Prop × flatLang.exp)
  | cfg, [] => []
  | cfg, (a, b, c) :: xs => (a, b, compile_exp_alt cfg c) :: compile_letexps_alt cfg xs
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
def compile_match_alt : config → List (flatLang.pat × flatLang.exp) → Nat × Prop × List (flatLang.pat × flatLang.exp)
  | cfg, [] => (0, False, [])
  | cfg, (p, x) :: ps =>
    let (i, (sgx, y)) := compile_exp_alt cfg x;
    let j := max_dec_name (flatLang.pat_bindings p);
    let (k, (sgp, ps2)) := compile_match_alt cfg ps;
    (MAX i (MAX j k), sgx ∨ sgp, (p, y) :: ps2)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
end

/- HOL4: (∀cfg v.
     (∀v0 v1. v = Raise v0 v1 ⇒ compile_exp_alt_pre cfg v1) ∧
     (∀v0 v1 v2.
        v = Handle v0 v1 v2 ⇒
        compile_exp_alt_pre cfg v1 ∧
        ∀v. v = compile_exp_alt cfg v1 ⇒
            ∀v0' v1. v = (v0',v1) ⇒ ∀v0'' v1'. v1 = (v0'',v1') ⇒ compile_match_alt_pre cfg v2) ∧
     (∀v0 v1 v2. v = Con v0 v1 v2 ⇒ compile_exp_alts_alt_pre cfg (REVERSE v2)) ∧
     (∀v0 v1 v2. v = Fun v0 v1 v2 ⇒ compile_exp_alt_pre cfg v2) ∧
     (∀v0 v1 v2. v = App v0 v1 v2 ⇒ compile_exp_alts_alt_pre cfg (REVERSE v2)) ∧
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        compile_exp_alt_pre cfg v1 ∧
        ∀v. v = compile_exp_alt cfg v1 ⇒
            ∀v0 v1.
              v = (v0,v1) ⇒
              ∀v0 v1'.
                v1 = (v0,v1') ⇒
                compile_exp_alt_pre cfg v2 ∧
                ∀v. v = compile_exp_alt cfg v2 ⇒
                    ∀v0 v1. v = (v0,v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ compile_exp_alt_pre cfg v3) ∧
     (∀v0 v1 v2.
        v = Mat v0 v1 v2 ⇒
        compile_exp_alt_pre cfg v1 ∧
        ∀v. v = compile_exp_alt cfg v1 ⇒
            ∀v0' v1. v = (v0',v1) ⇒ ∀v0'' v1'. v1 = (v0'',v1') ⇒ compile_match_alt_pre cfg v2) ∧
     (∀v0 v1 v2 v3.
        v = Let v0 v1 v2 v3 ⇒
        compile_exp_alt_pre cfg v2 ∧
        ∀v. v = compile_exp_alt cfg v2 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ compile_exp_alt_pre cfg v3) ∧
     (∀v0 v1 v2.
        v = Letrec v0 v1 v2 ⇒
        compile_letexps_alt_pre cfg v1 ∧ ∀v. v = compile_letexps_alt cfg v1 ⇒ compile_exp_alt_pre cfg v2) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ compile_exp_alt_pre cfg v1) ⇒
     compile_exp_alt_pre cfg v) ∧
  (∀cfg v.
     (∀v0 v1.
        v = v0::v1 ⇒
        compile_exp_alt_pre cfg v0 ∧
        ∀v. v = compile_exp_alt cfg v0 ⇒
            ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ compile_exp_alts_alt_pre cfg v1) ⇒
     compile_exp_alts_alt_pre cfg v) ∧
  (∀cfg v.
     (∀v0 v1.
        v = v0::v1 ⇒
        ∀v0' v1'.
          v0 = (v0',v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ compile_exp_alt_pre cfg v1'' ∧ compile_letexps_alt_pre cfg v1) ⇒
     compile_letexps_alt_pre cfg v) ∧
  ∀cfg v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         compile_exp_alt_pre cfg v1' ∧
         ∀v. v = compile_exp_alt cfg v1' ⇒
             ∀v0'' v1'.
               v = (v0'',v1') ⇒
               ∀v0'' v1''. v1' = (v0'',v1'') ⇒ ∀v. v = max_dec_name (pat_bindings v0') ⇒ compile_match_alt_pre cfg v1) ⇒
    compile_match_alt_pre cfg v -/
mutual
inductive compile_exp_alt_pre : config → flatLang.exp → Prop where
  | rule1 : ∀ (cfg : config) (v : flatLang.exp),
        (∀ (v0 : tra) (v1 : flatLang.exp), v = flatLang.Raise v0 v1 → compile_exp_alt_pre cfg v1) →
          (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
              v = flatLang.Handle v0 v1 v2 → compile_exp_alt_pre cfg v1) →
            (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
                v = flatLang.Handle v0 v1 v2 →
                  ∀ (v : Nat × Prop × flatLang.exp),
                    v = compile_exp_alt cfg v1 →
                      ∀ (v0' : Nat) (v1 : Prop × flatLang.exp),
                        v = (v0', v1) →
                          ∀ (v0'' : Prop) (v1' : flatLang.exp), v1 = (v0'', v1') → compile_match_alt_pre cfg v2) →
              (∀ (v0 : tra) (v1 : Option (Nat × Option Nat)) (v2 : List flatLang.exp),
                  v = flatLang.Con v0 v1 v2 → compile_exp_alts_alt_pre cfg (REVERSE v2)) →
                (∀ (v0 v1 : mlstring) (v2 : flatLang.exp), v = flatLang.Fun v0 v1 v2 → compile_exp_alt_pre cfg v2) →
                  (∀ (v0 : tra) (v1 : flatLang.op) (v2 : List flatLang.exp),
                      v = flatLang.App v0 v1 v2 → compile_exp_alts_alt_pre cfg (REVERSE v2)) →
                    (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp), v = flatLang.If v0 v1 v2 v3 → compile_exp_alt_pre cfg v1) →
                      (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp),
                          v = flatLang.If v0 v1 v2 v3 →
                            ∀ (v : Nat × Prop × flatLang.exp),
                              v = compile_exp_alt cfg v1 →
                                ∀ (v0 : Nat) (v1 : Prop × flatLang.exp),
                                  v = (v0, v1) →
                                    ∀ (v0 : Prop) (v1' : flatLang.exp), v1 = (v0, v1') → compile_exp_alt_pre cfg v2) →
                        (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp),
                            v = flatLang.If v0 v1 v2 v3 →
                              ∀ (v : Nat × Prop × flatLang.exp),
                                v = compile_exp_alt cfg v1 →
                                  ∀ (v0 : Nat) (v1 : Prop × flatLang.exp),
                                    v = (v0, v1) →
                                      ∀ (v0 : Prop) (v1' : flatLang.exp),
                                        v1 = (v0, v1') →
                                          ∀ (v : Nat × Prop × flatLang.exp),
                                            v = compile_exp_alt cfg v2 →
                                              ∀ (v0 : Nat) (v1 : Prop × flatLang.exp),
                                                v = (v0, v1) →
                                                  ∀ (v0 : Prop) (v1' : flatLang.exp),
                                                    v1 = (v0, v1') → compile_exp_alt_pre cfg v3) →
                          (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
                              v = flatLang.Mat v0 v1 v2 → compile_exp_alt_pre cfg v1) →
                            (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
                                v = flatLang.Mat v0 v1 v2 →
                                  ∀ (v : Nat × Prop × flatLang.exp),
                                    v = compile_exp_alt cfg v1 →
                                      ∀ (v0' : Nat) (v1 : Prop × flatLang.exp),
                                        v = (v0', v1) →
                                          ∀ (v0'' : Prop) (v1' : flatLang.exp),
                                            v1 = (v0'', v1') → compile_match_alt_pre cfg v2) →
                              (∀ (v0 : tra) (v1 : Option mlstring) (v2 v3 : flatLang.exp),
                                  v = flatLang.Let v0 v1 v2 v3 → compile_exp_alt_pre cfg v2) →
                                (∀ (v0 : tra) (v1 : Option mlstring) (v2 v3 : flatLang.exp),
                                    v = flatLang.Let v0 v1 v2 v3 →
                                      ∀ (v : Nat × Prop × flatLang.exp),
                                        v = compile_exp_alt cfg v2 →
                                          ∀ (v0 : Nat) (v1' : Prop × flatLang.exp),
                                            v = (v0, v1') →
                                              ∀ (v0 : Prop) (v1'' : flatLang.exp),
                                                v1' = (v0, v1'') → compile_exp_alt_pre cfg v3) →
                                  (∀ (v0 : mlstring) (v1 : List (mlstring × mlstring × flatLang.exp)) (v2 : flatLang.exp),
                                      v = flatLang.Letrec v0 v1 v2 → compile_letexps_alt_pre cfg v1) →
                                    (∀ (v0 : mlstring) (v1 : List (mlstring × mlstring × flatLang.exp)) (v2 : flatLang.exp),
                                        v = flatLang.Letrec v0 v1 v2 →
                                          ∀ (v : List (mlstring × mlstring × Nat × Prop × flatLang.exp)),
                                            v = compile_letexps_alt cfg v1 → compile_exp_alt_pre cfg v2) →
                                      (∀ (v0 : tra) (v1 : flatLang.exp),
                                          v = flatLang.Tick v0 v1 → compile_exp_alt_pre cfg v1) →
                                        compile_exp_alt_pre cfg v
inductive compile_exp_alts_alt_pre : config → List flatLang.exp → Prop where
  | rule2 : ∀ (cfg : config) (v : List flatLang.exp),
        (∀ (v0 : flatLang.exp) (v1 : List flatLang.exp), v = v0 :: v1 → compile_exp_alt_pre cfg v0) →
          (∀ (v0 : flatLang.exp) (v1 : List flatLang.exp),
              v = v0 :: v1 →
                ∀ (v : Nat × Prop × flatLang.exp),
                  v = compile_exp_alt cfg v0 →
                    ∀ (v0 : Nat) (v1' : Prop × flatLang.exp),
                      v = (v0, v1') →
                        ∀ (v0 : Prop) (v1'' : flatLang.exp), v1' = (v0, v1'') → compile_exp_alts_alt_pre cfg v1) →
            compile_exp_alts_alt_pre cfg v
inductive compile_letexps_alt_pre : config → List (mlstring × mlstring × flatLang.exp) → Prop where
  | rule3 : ∀ (cfg : config) (v : List (mlstring × mlstring × flatLang.exp)),
        (∀ (v0 : mlstring × mlstring × flatLang.exp) (v1 : List (mlstring × mlstring × flatLang.exp)),
            v = v0 :: v1 →
              ∀ (v0' : mlstring) (v1' : mlstring × flatLang.exp),
                v0 = (v0', v1') →
                  ∀ (v0 : mlstring) (v1'' : flatLang.exp), v1' = (v0, v1'') → compile_exp_alt_pre cfg v1'') →
          (∀ (v0 : mlstring × mlstring × flatLang.exp) (v1 : List (mlstring × mlstring × flatLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : mlstring) (v1' : mlstring × flatLang.exp),
                  v0 = (v0', v1') →
                    ∀ (v0 : mlstring) (v1'' : flatLang.exp), v1' = (v0, v1'') → compile_letexps_alt_pre cfg v1) →
            compile_letexps_alt_pre cfg v
inductive compile_match_alt_pre : config → List (flatLang.pat × flatLang.exp) → Prop where
  | rule4 : ∀ (cfg : config) (v : List (flatLang.pat × flatLang.exp)),
        (∀ (v0 : flatLang.pat × flatLang.exp) (v1 : List (flatLang.pat × flatLang.exp)),
            v = v0 :: v1 → ∀ (v0' : flatLang.pat) (v1' : flatLang.exp), v0 = (v0', v1') → compile_exp_alt_pre cfg v1') →
          (∀ (v0 : flatLang.pat × flatLang.exp) (v1 : List (flatLang.pat × flatLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : flatLang.pat) (v1' : flatLang.exp),
                  v0 = (v0', v1') →
                    ∀ (v : Nat × Prop × flatLang.exp),
                      v = compile_exp_alt cfg v1' →
                        ∀ (v0'' : Nat) (v1' : Prop × flatLang.exp),
                          v = (v0'', v1') →
                            ∀ (v0'' : Prop) (v1'' : flatLang.exp),
                              v1' = (v0'', v1'') →
                                ∀ (v : Nat), v = max_dec_name (flatLang.pat_bindings v0') → compile_match_alt_pre cfg v1) →
            compile_match_alt_pre cfg v
end

/- HOL4: (∀acc. spt_fold_union acc LN = acc) ∧ (∀acc a. spt_fold_union acc ⦕ 0 ↦ a ⦖ = union a acc) ∧
  (∀acc t1 t2. spt_fold_union acc (BN t1 t2) = spt_fold_union (spt_fold_union acc t1) t2) ∧
  ∀acc t1 a t2. spt_fold_union acc (BS t1 a t2) = spt_fold_union (union a (spt_fold_union acc t1)) t2 -/
def spt_fold_union {α : Type} : spt α → spt (spt α) → spt α
  | acc, LN => acc
  | acc, LS a => union a acc
  | acc, BN t1 t2 => spt_fold_union (spt_fold_union acc t1) t2
  | acc, BS t1 a t2 => spt_fold_union (union a (spt_fold_union acc t1)) t2

/- HOL4: ∀reachable tree.
    (∀v. v = inter tree reachable ⇒
         ∀v'. v' = spt_fold_union LN v ⇒ ¬subspt v' reachable ⇒ spt_closure_closure_spt_pre (union reachable v') tree) ⇒
    spt_closure_closure_spt_pre reachable tree -/
inductive spt_closure_closure_spt_pre : spt Unit → spt (spt Unit) → Prop where
  | rule1 : ∀ (reachable : spt Unit) (tree : spt (spt Unit)),
        (∀ (v : spt (spt Unit)),
            v = inter tree reachable →
              ∀ (v' : spt Unit),
                v' = spt_fold_union LN v → ¬subspt v' reachable → spt_closure_closure_spt_pre (union reachable v') tree) →
          spt_closure_closure_spt_pre reachable tree

/- HOL4: (∀m. flat_to_clos_compile_alts m [] = []) ∧
  (∀xs x m. flat_to_clos_compile_alts m (x::xs) = flat_to_clos_compile_alt m x::flat_to_clos_compile_alts m xs) ∧
  (∀t m e. flat_to_clos_compile_alt m (Raise t e) = Raise t (flat_to_clos_compile_alt m e)) ∧
  (∀t m l. flat_to_clos_compile_alt m (Lit t l) = compile_lit t l) ∧
  (∀v t m. flat_to_clos_compile_alt m (Var_local t v) = Var t (findi (SOME v) m)) ∧
  (∀t n m es.
     flat_to_clos_compile_alt m (Con t n es) =
     (let
        tag = case n of NONE => 0 | SOME (t,ty) => encode_ctor_tag t ty
      in
        SmartCons t tag (flat_to_clos_compile_alts m (REVERSE es)))) ∧
  (∀t op m es.
     flat_to_clos_compile_alt m (App t op es) =
     case dest_nop op es of
       NONE => compile_op t op (flat_to_clos_compile_alts m (REVERSE es))
     | SOME e => flat_to_clos_compile_alt m e) ∧
  (∀v t m e. flat_to_clos_compile_alt m (Fun t v e) = Fn t NONE NONE 1 (flat_to_clos_compile_alt (SOME v::m) e)) ∧
  (∀x3 x2 x1 t m.
     flat_to_clos_compile_alt m (If t x1 x2 x3) =
     If t (flat_to_clos_compile_alt m x1) (flat_to_clos_compile_alt m x2) (flat_to_clos_compile_alt m x3)) ∧
  (∀vo t m e2 e1.
     flat_to_clos_compile_alt m (Let t vo e1 e2) =
     Let t [flat_to_clos_compile_alt m e1] (flat_to_clos_compile_alt (vo::m) e2)) ∧
  (∀t pes m e. flat_to_clos_compile_alt m (Mat t e pes) = Op t (IntOp (Const 0)) []) ∧
  (∀t pes m e.
     flat_to_clos_compile_alt m (Handle t e pes) =
     case dest_pat pes of
       NONE => flat_to_clos_compile_alt m e
     | SOME (v,h) => Handle t (flat_to_clos_compile_alt m e) (flat_to_clos_compile_alt (SOME v::m) h)) ∧
  (∀t m funs e.
     flat_to_clos_compile_alt m (Letrec t funs e) =
     (let
        new_m = MAP (λn. SOME (FST n)) funs ++ m
      in
        Letrec (MAP (λn. join_strings t (FST n)) funs) NONE NONE (flat_to_clos_compile_lets_alt new_m funs)
          (flat_to_clos_compile_alt new_m e))) ∧
  (∀t m e. flat_to_clos_compile_alt m (Tick t e) = Let t [flat_to_clos_compile_alt m e] (Tick t (Var t 0))) ∧
  (∀m. flat_to_clos_compile_lets_alt m [] = []) ∧
  ∀xs x v m f.
    flat_to_clos_compile_lets_alt m ((f,v,x)::xs) =
    (1,flat_to_clos_compile_alt (SOME v::m) x)::flat_to_clos_compile_lets_alt m xs -/
mutual
def flat_to_clos_compile_alts : List (Option mlstring) → List flatLang.exp → List closLang.exp
  | m, [] => []
  | m, x :: xs => flat_to_clos_compile_alt m x :: flat_to_clos_compile_alts m xs
  termination_by _ x => sizeOf x
  decreasing_by all_goals (simp_wf; (try simp only [rev_sizeOf]); first | omega | (have := flat_to_clos.Aux.dest_nop_size (by assumption); omega) | (have := flat_to_clos.Aux.dest_pat_size (by assumption); omega))
def flat_to_clos_compile_alt : List (Option mlstring) → flatLang.exp → closLang.exp
  | m, flatLang.Raise t e => closLang.Raise t (flat_to_clos_compile_alt m e)
  | m, flatLang.Lit t l => compile_lit t l
  | m, Var_local t v => closLang.Var t (findi (some v) m)
  | m, flatLang.Con t n es =>
    let tag :=
      match hm : n with
      | none => (0 : Nat)
      | some v1 =>
        match hm : v1 with
        | (t, ty) => encode_ctor_tag t ty;
    SmartCons t tag (flat_to_clos_compile_alts m (REVERSE es))
  | m, flatLang.App t op es =>
    match hm : dest_nop op es with
    | none => compile_op t op (flat_to_clos_compile_alts m (REVERSE es))
    | some e => flat_to_clos_compile_alt m e
  | m, flatLang.Fun t v e => Fn t none none 1 (flat_to_clos_compile_alt (some v :: m) e)
  | m, flatLang.If t x1 x2 x3 =>
    closLang.If t (flat_to_clos_compile_alt m x1) (flat_to_clos_compile_alt m x2) (flat_to_clos_compile_alt m x3)
  | m, flatLang.Let t vo e1 e2 =>
    closLang.Let t [flat_to_clos_compile_alt m e1] (flat_to_clos_compile_alt (vo :: m) e2)
  | m, flatLang.Mat t e pes => closLang.Op t (IntOp (Const (int_of_num 0))) []
  | m, flatLang.Handle t e pes =>
    match hm : dest_pat pes with
    | none => flat_to_clos_compile_alt m e
    | some v2 =>
      match hm : v2 with
      | (v, h) => closLang.Handle t (flat_to_clos_compile_alt m e) (flat_to_clos_compile_alt (some v :: m) h)
  | m, flatLang.Letrec t funs e =>
    let new_m := APPEND (MAP (fun n => some (Prod.fst n)) funs) m;
    closLang.Letrec (MAP (fun n => join_strings t (Prod.fst n)) funs) none none (flat_to_clos_compile_lets_alt new_m funs)
      (flat_to_clos_compile_alt new_m e)
  | m, flatLang.Tick t e =>
    closLang.Let t [flat_to_clos_compile_alt m e] (closLang.Tick t (closLang.Var t 0))
  termination_by _ x => sizeOf x
  decreasing_by all_goals (simp_wf; (try simp only [rev_sizeOf]); first | omega | (have := flat_to_clos.Aux.dest_nop_size (by assumption); omega) | (have := flat_to_clos.Aux.dest_pat_size (by assumption); omega))
def flat_to_clos_compile_lets_alt : List (Option mlstring) → List (mlstring × mlstring × flatLang.exp) → List (Nat × closLang.exp)
  | m, [] => []
  | m, (f, v, x) :: xs =>
    (1, flat_to_clos_compile_alt (some v :: m) x) :: flat_to_clos_compile_lets_alt m xs
  termination_by _ x => sizeOf x
  decreasing_by all_goals (simp_wf; (try simp only [rev_sizeOf]); first | omega | (have := flat_to_clos.Aux.dest_nop_size (by assumption); omega) | (have := flat_to_clos.Aux.dest_pat_size (by assumption); omega))
end

/- HOL4: (∀m v.
     (∀v0 v1. v = v0::v1 ⇒ flat_to_clos_compile_alt_pre m v0 ∧ flat_to_clos_compile_alts_pre m v1) ⇒
     flat_to_clos_compile_alts_pre m v) ∧
  (∀m v.
     (∀v0 v1. v = Raise v0 v1 ⇒ flat_to_clos_compile_alt_pre m v1) ∧
     (∀v0 v1 v2.
        v = Handle v0 v1 v2 ⇒
        ∀v. v = dest_pat v2 ⇒
            (v = NONE ⇒ flat_to_clos_compile_alt_pre m v1) ∧
            ∀v0.
              v = SOME v0 ⇒
              ∀v0' v1'.
                v0 = (v0',v1') ⇒ flat_to_clos_compile_alt_pre m v1 ∧ flat_to_clos_compile_alt_pre (SOME v0'::m) v1') ∧
     (∀v0 v1 v2.
        v = Con v0 v1 v2 ⇒
        ∀v. v = (case v1 of NONE => 0 | SOME (v4,v5) => encode_ctor_tag v4 v5) ⇒
            flat_to_clos_compile_alts_pre m (REVERSE v2)) ∧
     (∀v0 v1 v2. v = Fun v0 v1 v2 ⇒ flat_to_clos_compile_alt_pre (SOME v1::m) v2) ∧
     (∀v0 v1 v2.
        v = App v0 v1 v2 ⇒
        ∀v. v = dest_nop v1 v2 ⇒
            (v = NONE ⇒ flat_to_clos_compile_alts_pre m (REVERSE v2)) ∧
            ∀v0. v = SOME v0 ⇒ flat_to_clos_compile_alt_pre m v0) ∧
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        flat_to_clos_compile_alt_pre m v1 ∧ flat_to_clos_compile_alt_pre m v2 ∧ flat_to_clos_compile_alt_pre m v3) ∧
     (∀v0 v1 v2 v3. v = Let v0 v1 v2 v3 ⇒ flat_to_clos_compile_alt_pre m v2 ∧ flat_to_clos_compile_alt_pre (v1::m) v3) ∧
     (∀v0 v1 v2.
        v = Letrec v0 v1 v2 ⇒
        ∀v. v = MAP (λv3. SOME (FST v3)) v1 ++ m ⇒
            flat_to_clos_compile_lets_alt_pre v v1 ∧ flat_to_clos_compile_alt_pre v v2) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ flat_to_clos_compile_alt_pre m v1) ⇒
     flat_to_clos_compile_alt_pre m v) ∧
  ∀m v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0 v1''.
           v1' = (v0,v1'') ⇒ flat_to_clos_compile_alt_pre (SOME v0::m) v1'' ∧ flat_to_clos_compile_lets_alt_pre m v1) ⇒
    flat_to_clos_compile_lets_alt_pre m v -/
mutual
inductive flat_to_clos_compile_alts_pre : List (Option mlstring) → List flatLang.exp → Prop where
  | rule1 : ∀ (m : List (Option mlstring)) (v : List flatLang.exp),
        (∀ (v0 : flatLang.exp) (v1 : List flatLang.exp), v = v0 :: v1 → flat_to_clos_compile_alt_pre m v0) →
          (∀ (v0 : flatLang.exp) (v1 : List flatLang.exp), v = v0 :: v1 → flat_to_clos_compile_alts_pre m v1) →
            flat_to_clos_compile_alts_pre m v
inductive flat_to_clos_compile_alt_pre : List (Option mlstring) → flatLang.exp → Prop where
  | rule2 : ∀ (m : List (Option mlstring)) (v : flatLang.exp),
        (∀ (v0 : tra) (v1 : flatLang.exp), v = flatLang.Raise v0 v1 → flat_to_clos_compile_alt_pre m v1) →
          (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
              v = flatLang.Handle v0 v1 v2 →
                ∀ (v : Option (mlstring × flatLang.exp)), v = dest_pat v2 → v = none → flat_to_clos_compile_alt_pre m v1) →
            (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
                v = flatLang.Handle v0 v1 v2 →
                  ∀ (v : Option (mlstring × flatLang.exp)),
                    v = dest_pat v2 →
                      ∀ (v0 : mlstring × flatLang.exp),
                        v = some v0 →
                          ∀ (v0' : mlstring) (v1' : flatLang.exp), v0 = (v0', v1') → flat_to_clos_compile_alt_pre m v1) →
              (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
                  v = flatLang.Handle v0 v1 v2 →
                    ∀ (v : Option (mlstring × flatLang.exp)),
                      v = dest_pat v2 →
                        ∀ (v0 : mlstring × flatLang.exp),
                          v = some v0 →
                            ∀ (v0' : mlstring) (v1' : flatLang.exp),
                              v0 = (v0', v1') → flat_to_clos_compile_alt_pre (some v0' :: m) v1') →
                (∀ (v0 : tra) (v1 : Option (Nat × Option Nat)) (v2 : List flatLang.exp),
                    v = flatLang.Con v0 v1 v2 →
                      ∀ (v : Nat),
                        (v =
                            match v1 with
                            | none => 0
                            | some v3 =>
                              match v3 with
                              | (v4, v5) => encode_ctor_tag v4 v5) →
                          flat_to_clos_compile_alts_pre m (REVERSE v2)) →
                  (∀ (v0 v1 : mlstring) (v2 : flatLang.exp),
                      v = flatLang.Fun v0 v1 v2 → flat_to_clos_compile_alt_pre (some v1 :: m) v2) →
                    (∀ (v0 : tra) (v1 : flatLang.op) (v2 : List flatLang.exp),
                        v = flatLang.App v0 v1 v2 →
                          ∀ (v : Option flatLang.exp),
                            v = dest_nop v1 v2 → v = none → flat_to_clos_compile_alts_pre m (REVERSE v2)) →
                      (∀ (v0 : tra) (v1 : flatLang.op) (v2 : List flatLang.exp),
                          v = flatLang.App v0 v1 v2 →
                            ∀ (v : Option flatLang.exp),
                              v = dest_nop v1 v2 → ∀ (v0 : flatLang.exp), v = some v0 → flat_to_clos_compile_alt_pre m v0) →
                        (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp),
                            v = flatLang.If v0 v1 v2 v3 → flat_to_clos_compile_alt_pre m v1) →
                          (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp),
                              v = flatLang.If v0 v1 v2 v3 → flat_to_clos_compile_alt_pre m v2) →
                            (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp),
                                v = flatLang.If v0 v1 v2 v3 → flat_to_clos_compile_alt_pre m v3) →
                              (∀ (v0 : tra) (v1 : Option mlstring) (v2 v3 : flatLang.exp),
                                  v = flatLang.Let v0 v1 v2 v3 → flat_to_clos_compile_alt_pre m v2) →
                                (∀ (v0 : tra) (v1 : Option mlstring) (v2 v3 : flatLang.exp),
                                    v = flatLang.Let v0 v1 v2 v3 → flat_to_clos_compile_alt_pre (v1 :: m) v3) →
                                  (∀ (v0 : mlstring) (v1 : List (mlstring × mlstring × flatLang.exp)) (v2 : flatLang.exp),
                                      v = flatLang.Letrec v0 v1 v2 →
                                        ∀ (v : List (Option mlstring)),
                                          v = APPEND (MAP (fun v3 => some (Prod.fst v3)) v1) m →
                                            flat_to_clos_compile_lets_alt_pre v v1) →
                                    (∀ (v0 : mlstring) (v1 : List (mlstring × mlstring × flatLang.exp)) (v2 : flatLang.exp),
                                        v = flatLang.Letrec v0 v1 v2 →
                                          ∀ (v : List (Option mlstring)),
                                            v = APPEND (MAP (fun v3 => some (Prod.fst v3)) v1) m →
                                              flat_to_clos_compile_alt_pre v v2) →
                                      (∀ (v0 : tra) (v1 : flatLang.exp),
                                          v = flatLang.Tick v0 v1 → flat_to_clos_compile_alt_pre m v1) →
                                        flat_to_clos_compile_alt_pre m v
inductive flat_to_clos_compile_lets_alt_pre : List (Option mlstring) → List (mlstring × mlstring × flatLang.exp) → Prop where
  | rule3 : ∀ (m : List (Option mlstring)) (v : List (mlstring × mlstring × flatLang.exp)),
        (∀ (v0 : mlstring × mlstring × flatLang.exp) (v1 : List (mlstring × mlstring × flatLang.exp)),
            v = v0 :: v1 →
              ∀ (v0' : mlstring) (v1' : mlstring × flatLang.exp),
                v0 = (v0', v1') →
                  ∀ (v0 : mlstring) (v1'' : flatLang.exp),
                    v1' = (v0, v1'') → flat_to_clos_compile_alt_pre (some v0 :: m) v1'') →
          (∀ (v0 : mlstring × mlstring × flatLang.exp) (v1 : List (mlstring × mlstring × flatLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : mlstring) (v1' : mlstring × flatLang.exp),
                  v0 = (v0', v1') →
                    ∀ (v0 : mlstring) (v1'' : flatLang.exp), v1' = (v0, v1'') → flat_to_clos_compile_lets_alt_pre m v1) →
            flat_to_clos_compile_lets_alt_pre m v
end

/- HOL4: (∀v. (∀v0 v1 v2 v3.
          v = If v0 v1 v2 v3 ⇒ closLang_has_install_pre v1 ∧ closLang_has_install_pre v2 ∧ closLang_has_install_pre v3) ∧
       (∀v0 v1 v2. v = Let v0 v1 v2 ⇒ closLang_has_install_pre v2 ∧ closLang_has_install_list_pre v1) ∧
       (∀v0 v1. v = Raise v0 v1 ⇒ closLang_has_install_pre v1) ∧
       (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ closLang_has_install_pre v1 ∧ closLang_has_install_pre v2) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ closLang_has_install_pre v1) ∧
       (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ closLang_has_install_list_pre v3) ∧
       (∀v0 v1 v2 v3. v = App v0 v1 v2 v3 ⇒ closLang_has_install_pre v2 ∧ closLang_has_install_list_pre v3) ∧
       (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ closLang_has_install_pre v4) ∧
       (∀v0 v1 v2 v3 v4.
          v = Letrec v0 v1 v2 v3 v4 ⇒ closLang_has_install_list_pre (MAP SND v3) ∧ closLang_has_install_pre v4) ∧
       (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ closLang_has_install_list_pre v2) ⇒
       closLang_has_install_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ closLang_has_install_pre v0 ∧ closLang_has_install_list_pre v1) ⇒
      closLang_has_install_list_pre v -/
mutual
inductive closLang_has_install_pre : closLang.exp → Prop where
  | rule1 : ∀ (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → closLang_has_install_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → closLang_has_install_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → closLang_has_install_pre v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → closLang_has_install_pre v2) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 → closLang_has_install_list_pre v1) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → closLang_has_install_pre v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → closLang_has_install_pre v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → closLang_has_install_pre v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → closLang_has_install_pre v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → closLang_has_install_list_pre v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → closLang_has_install_pre v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 → closLang_has_install_list_pre v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → closLang_has_install_pre v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        closLang_has_install_list_pre (MAP Prod.snd v3)) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 → closLang_has_install_pre v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → closLang_has_install_list_pre v2) →
                                        closLang_has_install_pre v
inductive closLang_has_install_list_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → closLang_has_install_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → closLang_has_install_list_pre v1) →
            closLang_has_install_list_pre v
end

/- HOL4: (∀max_app exp. intro_multi_alt 0 max_app exp = Var (SourceLoc 0 0 0 0) 0) ∧
  (∀t n max_app ck. intro_multi_alt (SUC ck) max_app (Var t n) = Var t n) ∧
  (∀t max_app e3 e2 e1 ck.
     intro_multi_alt (SUC ck) max_app (If t e1 e2 e3) =
     If t (intro_multi_alt ck max_app e1) (intro_multi_alt ck max_app e2) (intro_multi_alt ck max_app e3)) ∧
  (∀t max_app es e ck.
     intro_multi_alt (SUC ck) max_app (Let t es e) =
     Let t (intro_multis_alt ck max_app es) (intro_multi_alt ck max_app e)) ∧
  (∀t max_app e ck. intro_multi_alt (SUC ck) max_app (Raise t e) = Raise t (intro_multi_alt ck max_app e)) ∧
  (∀t max_app e2 e1 ck.
     intro_multi_alt (SUC ck) max_app (Handle t e1 e2) =
     Handle t (intro_multi_alt ck max_app e1) (intro_multi_alt ck max_app e2)) ∧
  (∀t max_app e ck. intro_multi_alt (SUC ck) max_app (Tick t e) = Tick t (intro_multi_alt ck max_app e)) ∧
  (∀ticks t n max_app es ck.
     intro_multi_alt (SUC ck) max_app (Call t ticks n es) = Call t ticks n (intro_multis_alt ck max_app es)) ∧
  (∀t max_app es e ck.
     intro_multi_alt (SUC ck) max_app (App t NONE e es) =
     (let
        (es',e') = collect_apps max_app es e
      in
        App t NONE (intro_multi_alt ck max_app e') (intro_multis_alt ck max_app es'))) ∧
  (∀t max_app l es e ck.
     intro_multi_alt (SUC ck) max_app (App t (SOME l) e es) =
     App t (SOME l) (intro_multi_alt ck max_app e) (intro_multis_alt ck max_app es)) ∧
  (∀t num_args max_app e ck.
     intro_multi_alt (SUC ck) max_app (Fn t NONE NONE num_args e) =
     (let (num_args',e') = collect_args max_app num_args e in Fn t NONE NONE num_args' (intro_multi_alt ck max_app e'))) ∧
  (∀v50 t num_args max_app e ck.
     intro_multi_alt (SUC ck) max_app (Fn t NONE (SOME v50) num_args e) =
     Fn t NONE (SOME v50) num_args (intro_multi_alt ck max_app e)) ∧
  (∀v48 t num_args max_app fvs e ck.
     intro_multi_alt (SUC ck) max_app (Fn t (SOME v48) fvs num_args e) =
     Fn t (SOME v48) fvs num_args (intro_multi_alt ck max_app e)) ∧
  (∀t max_app funs e ck.
     intro_multi_alt (SUC ck) max_app (Letrec t NONE NONE funs e) =
     Letrec t NONE NONE (intro_multi_collect_alt ck max_app funs) (intro_multi_alt ck max_app e)) ∧
  (∀t max_app loc fvs funs e ck.
     intro_multi_alt (SUC ck) max_app (Letrec t (SOME loc) fvs funs e) =
     Letrec t (SOME loc) fvs funs (intro_multi_alt ck max_app e)) ∧
  (∀t max_app fvs funs e ck.
     intro_multi_alt (SUC ck) max_app (Letrec t NONE (SOME fvs) funs e) =
     Letrec t NONE (SOME fvs) funs (intro_multi_alt ck max_app e)) ∧
  (∀t op max_app es ck. intro_multi_alt (SUC ck) max_app (Op t op es) = Op t op (intro_multis_alt ck max_app es)) ∧
  (∀v0 max_app. intro_multis_alt 0 max_app v0 = []) ∧ (∀max_app ck. intro_multis_alt (SUC ck) max_app [] = []) ∧
  (∀max_app es e1 ck.
     intro_multis_alt (SUC ck) max_app (e1::es) = intro_multi_alt ck max_app e1::intro_multis_alt ck max_app es) ∧
  (∀v1 max_app. intro_multi_collect_alt 0 max_app v1 = []) ∧
  (∀max_app ck. intro_multi_collect_alt (SUC ck) max_app [] = []) ∧
  ∀num_args max_app fs e ck.
    intro_multi_collect_alt (SUC ck) max_app ((num_args,e)::fs) =
    (let
       (num_args',e') = collect_args max_app num_args e
     in
       (num_args',intro_multi_alt ck max_app e')::intro_multi_collect_alt ck max_app fs) -/
mutual
def intro_multi_alt : Nat → Nat → closLang.exp → closLang.exp
  | 0, max_app, exp => closLang.Var (SourceLoc 0 0 0 0) 0
  | Nat.succ ck, max_app, closLang.Var t n => closLang.Var t n
  | Nat.succ ck, max_app, closLang.If t e1 e2 e3 =>
    closLang.If t (intro_multi_alt ck max_app e1) (intro_multi_alt ck max_app e2) (intro_multi_alt ck max_app e3)
  | Nat.succ ck, max_app, closLang.Let t es e =>
    closLang.Let t (intro_multis_alt ck max_app es) (intro_multi_alt ck max_app e)
  | Nat.succ ck, max_app, closLang.Raise t e => closLang.Raise t (intro_multi_alt ck max_app e)
  | Nat.succ ck, max_app, closLang.Handle t e1 e2 =>
    closLang.Handle t (intro_multi_alt ck max_app e1) (intro_multi_alt ck max_app e2)
  | Nat.succ ck, max_app, closLang.Tick t e => closLang.Tick t (intro_multi_alt ck max_app e)
  | Nat.succ ck, max_app, closLang.Call t ticks n es =>
    closLang.Call t ticks n (intro_multis_alt ck max_app es)
  | Nat.succ ck, max_app, closLang.App t none e es =>
    let (es', e') := collect_apps max_app es e;
    closLang.App t none (intro_multi_alt ck max_app e') (intro_multis_alt ck max_app es')
  | Nat.succ ck, max_app, closLang.App t (some l) e es =>
    closLang.App t (some l) (intro_multi_alt ck max_app e) (intro_multis_alt ck max_app es)
  | Nat.succ ck, max_app, Fn t none none num_args e =>
    let (num_args', e') := collect_args max_app num_args e;
    Fn t none none num_args' (intro_multi_alt ck max_app e')
  | Nat.succ ck, max_app, Fn t none (some v50) num_args e =>
    Fn t none (some v50) num_args (intro_multi_alt ck max_app e)
  | Nat.succ ck, max_app, Fn t (some v48) fvs num_args e =>
    Fn t (some v48) fvs num_args (intro_multi_alt ck max_app e)
  | Nat.succ ck, max_app, closLang.Letrec t none none funs e =>
    closLang.Letrec t none none (intro_multi_collect_alt ck max_app funs) (intro_multi_alt ck max_app e)
  | Nat.succ ck, max_app, closLang.Letrec t (some loc) fvs funs e =>
    closLang.Letrec t (some loc) fvs funs (intro_multi_alt ck max_app e)
  | Nat.succ ck, max_app, closLang.Letrec t none (some fvs) funs e =>
    closLang.Letrec t none (some fvs) funs (intro_multi_alt ck max_app e)
  | Nat.succ ck, max_app, closLang.Op t op es => closLang.Op t op (intro_multis_alt ck max_app es)
def intro_multis_alt : Nat → Nat → List closLang.exp → List closLang.exp
  | 0, max_app, v0 => []
  | Nat.succ ck, max_app, [] => []
  | Nat.succ ck, max_app, e1 :: es => intro_multi_alt ck max_app e1 :: intro_multis_alt ck max_app es
def intro_multi_collect_alt : Nat → Nat → List (Nat × closLang.exp) → List (Nat × closLang.exp)
  | 0, max_app, v1 => []
  | Nat.succ ck, max_app, [] => []
  | Nat.succ ck, max_app, (num_args, e) :: fs =>
    let (num_args', e') := collect_args max_app num_args e;
    (num_args', intro_multi_alt ck max_app e') :: intro_multi_collect_alt ck max_app fs
end

/- HOL4: (∀y x. exp_size_alt (Var x y) = 1) ∧
  (∀d c b a. exp_size_alt (If a b c d) = 1 + exp_size_alt b + exp_size_alt c + exp_size_alt d) ∧
  (∀es e a. exp_size_alt (Let a es e) = 1 + exp_size_alt e + exp_sizes_alt es) ∧
  (∀a2 a1 a0. exp_size_alt (Handle a0 a1 a2) = 1 + exp_size_alt a1 + exp_size_alt a2) ∧
  (∀a1 a0. exp_size_alt (Raise a0 a1) = 1 + exp_size_alt a1) ∧
  (∀a1 a0. exp_size_alt (Tick a0 a1) = 1 + exp_size_alt a1) ∧
  (∀a3 a2 a1 a0. exp_size_alt (Call a0 a1 a2 a3) = 1 + exp_sizes_alt a3) ∧
  (∀a3 a2 a1 a0. exp_size_alt (App a0 a1 a2 a3) = 1 + exp_size_alt a2 + exp_sizes_alt a3) ∧
  (∀a4 a3 a2 a1 a0. exp_size_alt (Fn a0 a1 a2 a3 a4) = 1 + exp_size_alt a4) ∧
  (∀a4 a3 a2 a1 a0. exp_size_alt (Letrec a0 a1 a2 a3 a4) = 1 + exp_sizes_alt (MAP SND a3) + exp_size_alt a4) ∧
  (∀a2 a1 a0. exp_size_alt (Op a0 a1 a2) = 1 + exp_sizes_alt a2) ∧ exp_sizes_alt [] = 0 ∧
  ∀xs x. exp_sizes_alt (x::xs) = 1 + exp_size_alt x + exp_sizes_alt xs -/
mutual
def exp_size_alt : closLang.exp → Nat
  | closLang.Var x y => 1
  | closLang.If a b c d => (1 : Nat) + exp_size_alt b + exp_size_alt c + exp_size_alt d
  | closLang.Let a es e => (1 : Nat) + exp_size_alt e + exp_sizes_alt es
  | closLang.Handle a0 a1 a2 => (1 : Nat) + exp_size_alt a1 + exp_size_alt a2
  | closLang.Raise a0 a1 => (1 : Nat) + exp_size_alt a1
  | closLang.Tick a0 a1 => (1 : Nat) + exp_size_alt a1
  | closLang.Call a0 a1 a2 a3 => (1 : Nat) + exp_sizes_alt a3
  | closLang.App a0 a1 a2 a3 => (1 : Nat) + exp_size_alt a2 + exp_sizes_alt a3
  | Fn a0 a1 a2 a3 a4 => (1 : Nat) + exp_size_alt a4
  | closLang.Letrec a0 a1 a2 a3 a4 => (1 : Nat) + exp_sizes_alt (MAP Prod.snd a3) + exp_size_alt a4
  | closLang.Op a0 a1 a2 => (1 : Nat) + exp_sizes_alt a2
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing
def exp_sizes_alt : List closLang.exp → Nat
  | [] => 0
  | x :: xs => (1 : Nat) + exp_size_alt x + exp_sizes_alt xs
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing
end

/- HOL4: (∀v. (∀v0 v1 v2 v3. v = If v0 v1 v2 v3 ⇒ (exp_size_alt_pre v1 ∧ exp_size_alt_pre v2) ∧ exp_size_alt_pre v3) ∧
       (∀v0 v1 v2. v = Let v0 v1 v2 ⇒ exp_size_alt_pre v2 ∧ exp_sizes_alt_pre v1) ∧
       (∀v0 v1. v = Raise v0 v1 ⇒ exp_size_alt_pre v1) ∧
       (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ exp_size_alt_pre v1 ∧ exp_size_alt_pre v2) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ exp_size_alt_pre v1) ∧ (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ exp_sizes_alt_pre v3) ∧
       (∀v0 v1 v2 v3. v = App v0 v1 v2 v3 ⇒ exp_size_alt_pre v2 ∧ exp_sizes_alt_pre v3) ∧
       (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ exp_size_alt_pre v4) ∧
       (∀v0 v1 v2 v3 v4. v = Letrec v0 v1 v2 v3 v4 ⇒ exp_sizes_alt_pre (MAP SND v3) ∧ exp_size_alt_pre v4) ∧
       (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ exp_sizes_alt_pre v2) ⇒
       exp_size_alt_pre v) ∧ ∀v. (∀v0 v1. v = v0::v1 ⇒ exp_size_alt_pre v0 ∧ exp_sizes_alt_pre v1) ⇒ exp_sizes_alt_pre v -/
mutual
inductive exp_size_alt_pre : closLang.exp → Prop where
  | rule1 : ∀ (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → exp_size_alt_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → exp_size_alt_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → exp_size_alt_pre v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp), v = closLang.Let v0 v1 v2 → exp_size_alt_pre v2) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 → exp_sizes_alt_pre v1) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → exp_size_alt_pre v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → exp_size_alt_pre v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → exp_size_alt_pre v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → exp_size_alt_pre v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → exp_sizes_alt_pre v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → exp_size_alt_pre v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 → exp_sizes_alt_pre v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → exp_size_alt_pre v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 → exp_sizes_alt_pre (MAP Prod.snd v3)) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 → exp_size_alt_pre v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → exp_sizes_alt_pre v2) →
                                        exp_size_alt_pre v
inductive exp_sizes_alt_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → exp_size_alt_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → exp_sizes_alt_pre v1) → exp_sizes_alt_pre v
end

/- HOL4: (∀v0 max_app v.
     (∀v'.
        v' = (v0,v) ⇒
        ∀v0 v1.
          v' = (v0,v1) ⇒
          ∀n. v0 = SUC n ⇒
              (∀v0 v1' v2 v3.
                 v1 = If v0 v1' v2 v3 ⇒
                 intro_multi_alt_pre n max_app v1' ∧ intro_multi_alt_pre n max_app v2 ∧ intro_multi_alt_pre n max_app v3) ∧
              (∀v0 v1' v2. v1 = Let v0 v1' v2 ⇒ intro_multis_alt_pre n max_app v1' ∧ intro_multi_alt_pre n max_app v2) ∧
              (∀v0 v1'. v1 = Raise v0 v1' ⇒ intro_multi_alt_pre n max_app v1') ∧
              (∀v0 v1' v2. v1 = Handle v0 v1' v2 ⇒ intro_multi_alt_pre n max_app v1' ∧ intro_multi_alt_pre n max_app v2) ∧
              (∀v0 v1'. v1 = Tick v0 v1' ⇒ intro_multi_alt_pre n max_app v1') ∧
              (∀v0 v1' v2 v3. v1 = Call v0 v1' v2 v3 ⇒ intro_multis_alt_pre n max_app v3) ∧
              (∀v0 v1' v2 v3.
                 v1 = App v0 v1' v2 v3 ⇒
                 (v1' = NONE ⇒
                  ∀v'.
                    v' = collect_apps max_app v3 v2 ⇒
                    ∀v0 v1. v' = (v0,v1) ⇒ intro_multi_alt_pre n max_app v1 ∧ intro_multis_alt_pre n max_app v0) ∧
                 ∀v0. v1' = SOME v0 ⇒ intro_multi_alt_pre n max_app v2 ∧ intro_multis_alt_pre n max_app v3) ∧
              (∀v0 v1' v2 v3 v4.
                 v1 = Fn v0 v1' v2 v3 v4 ⇒
                 (v1' = NONE ⇒
                  (v2 = NONE ⇒
                   ∀v'. v' = collect_args max_app v3 v4 ⇒ ∀v0 v1. v' = (v0,v1) ⇒ intro_multi_alt_pre n max_app v1) ∧
                  ∀v0. v2 = SOME v0 ⇒ intro_multi_alt_pre n max_app v4) ∧
                 ∀v0. v1' = SOME v0 ⇒ intro_multi_alt_pre n max_app v4) ∧
              (∀v0 v1' v2 v3 v4.
                 v1 = Letrec v0 v1' v2 v3 v4 ⇒
                 (v1' = NONE ⇒
                  (v2 = NONE ⇒ intro_multi_collect_alt_pre n max_app v3 ∧ intro_multi_alt_pre n max_app v4) ∧
                  ∀v0. v2 = SOME v0 ⇒ intro_multi_alt_pre n max_app v4) ∧
                 ∀v0. v1' = SOME v0 ⇒ intro_multi_alt_pre n max_app v4) ∧
              ∀v0 v1' v2. v1 = Op v0 v1' v2 ⇒ intro_multis_alt_pre n max_app v2) ⇒
     intro_multi_alt_pre v0 max_app v) ∧
  (∀v0 max_app v.
     (∀v'.
        v' = (v0,v) ⇒
        ∀v0 v1.
          v' = (v0,v1) ⇒
          ∀n. v0 = SUC n ⇒ ∀v0 v1'. v1 = v0::v1' ⇒ intro_multi_alt_pre n max_app v0 ∧ intro_multis_alt_pre n max_app v1') ⇒
     intro_multis_alt_pre v0 max_app v) ∧
  ∀v0 max_app v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀n. v0 = SUC n ⇒
             ∀v0 v1'.
               v1 = v0::v1' ⇒
               ∀v0' v1''.
                 v0 = (v0',v1'') ⇒
                 ∀v'.
                   v' = collect_args max_app v0' v1'' ⇒
                   ∀v0 v1''.
                     v' = (v0,v1'') ⇒ intro_multi_alt_pre n max_app v1'' ∧ intro_multi_collect_alt_pre n max_app v1') ⇒
    intro_multi_collect_alt_pre v0 max_app v -/
mutual
inductive intro_multi_alt_pre : Nat → Nat → closLang.exp → Prop where
  | rule1 : ∀ (v0 max_app : Nat) (v : closLang.exp),
        (∀ (v' : Nat × closLang.exp),
            v' = (v0, v) →
              ∀ (v0 : Nat) (v1 : closLang.exp),
                v' = (v0, v1) →
                  ∀ (n : Nat),
                    v0 = Nat.succ n →
                      ∀ (v0 : tra) (v1' v2 v3 : closLang.exp),
                        v1 = closLang.If v0 v1' v2 v3 → intro_multi_alt_pre n max_app v1') →
          (∀ (v' : Nat × closLang.exp),
              v' = (v0, v) →
                ∀ (v0 : Nat) (v1 : closLang.exp),
                  v' = (v0, v1) →
                    ∀ (n : Nat),
                      v0 = Nat.succ n →
                        ∀ (v0 : tra) (v1' v2 v3 : closLang.exp),
                          v1 = closLang.If v0 v1' v2 v3 → intro_multi_alt_pre n max_app v2) →
            (∀ (v' : Nat × closLang.exp),
                v' = (v0, v) →
                  ∀ (v0 : Nat) (v1 : closLang.exp),
                    v' = (v0, v1) →
                      ∀ (n : Nat),
                        v0 = Nat.succ n →
                          ∀ (v0 : tra) (v1' v2 v3 : closLang.exp),
                            v1 = closLang.If v0 v1' v2 v3 → intro_multi_alt_pre n max_app v3) →
              (∀ (v' : Nat × closLang.exp),
                  v' = (v0, v) →
                    ∀ (v0 : Nat) (v1 : closLang.exp),
                      v' = (v0, v1) →
                        ∀ (n : Nat),
                          v0 = Nat.succ n →
                            ∀ (v0 : tra) (v1' : List closLang.exp) (v2 : closLang.exp),
                              v1 = closLang.Let v0 v1' v2 → intro_multis_alt_pre n max_app v1') →
                (∀ (v' : Nat × closLang.exp),
                    v' = (v0, v) →
                      ∀ (v0 : Nat) (v1 : closLang.exp),
                        v' = (v0, v1) →
                          ∀ (n : Nat),
                            v0 = Nat.succ n →
                              ∀ (v0 : tra) (v1' : List closLang.exp) (v2 : closLang.exp),
                                v1 = closLang.Let v0 v1' v2 → intro_multi_alt_pre n max_app v2) →
                  (∀ (v' : Nat × closLang.exp),
                      v' = (v0, v) →
                        ∀ (v0 : Nat) (v1 : closLang.exp),
                          v' = (v0, v1) →
                            ∀ (n : Nat),
                              v0 = Nat.succ n →
                                ∀ (v0 : tra) (v1' : closLang.exp),
                                  v1 = closLang.Raise v0 v1' → intro_multi_alt_pre n max_app v1') →
                    (∀ (v' : Nat × closLang.exp),
                        v' = (v0, v) →
                          ∀ (v0 : Nat) (v1 : closLang.exp),
                            v' = (v0, v1) →
                              ∀ (n : Nat),
                                v0 = Nat.succ n →
                                  ∀ (v0 : tra) (v1' v2 : closLang.exp),
                                    v1 = closLang.Handle v0 v1' v2 → intro_multi_alt_pre n max_app v1') →
                      (∀ (v' : Nat × closLang.exp),
                          v' = (v0, v) →
                            ∀ (v0 : Nat) (v1 : closLang.exp),
                              v' = (v0, v1) →
                                ∀ (n : Nat),
                                  v0 = Nat.succ n →
                                    ∀ (v0 : tra) (v1' v2 : closLang.exp),
                                      v1 = closLang.Handle v0 v1' v2 → intro_multi_alt_pre n max_app v2) →
                        (∀ (v' : Nat × closLang.exp),
                            v' = (v0, v) →
                              ∀ (v0 : Nat) (v1 : closLang.exp),
                                v' = (v0, v1) →
                                  ∀ (n : Nat),
                                    v0 = Nat.succ n →
                                      ∀ (v0 : tra) (v1' : closLang.exp),
                                        v1 = closLang.Tick v0 v1' → intro_multi_alt_pre n max_app v1') →
                          (∀ (v' : Nat × closLang.exp),
                              v' = (v0, v) →
                                ∀ (v0 : Nat) (v1 : closLang.exp),
                                  v' = (v0, v1) →
                                    ∀ (n : Nat),
                                      v0 = Nat.succ n →
                                        ∀ (v0 : tra) (v1' v2 : Nat) (v3 : List closLang.exp),
                                          v1 = closLang.Call v0 v1' v2 v3 → intro_multis_alt_pre n max_app v3) →
                            (∀ (v' : Nat × closLang.exp),
                                v' = (v0, v) →
                                  ∀ (v0 : Nat) (v1 : closLang.exp),
                                    v' = (v0, v1) →
                                      ∀ (n : Nat),
                                        v0 = Nat.succ n →
                                          ∀ (v0 : tra) (v1' : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                            v1 = closLang.App v0 v1' v2 v3 →
                                              v1' = none →
                                                ∀ (v' : List closLang.exp × closLang.exp),
                                                  v' = collect_apps max_app v3 v2 →
                                                    ∀ (v0 : List closLang.exp) (v1 : closLang.exp),
                                                      v' = (v0, v1) → intro_multi_alt_pre n max_app v1) →
                              (∀ (v' : Nat × closLang.exp),
                                  v' = (v0, v) →
                                    ∀ (v0 : Nat) (v1 : closLang.exp),
                                      v' = (v0, v1) →
                                        ∀ (n : Nat),
                                          v0 = Nat.succ n →
                                            ∀ (v0 : tra) (v1' : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                              v1 = closLang.App v0 v1' v2 v3 →
                                                v1' = none →
                                                  ∀ (v' : List closLang.exp × closLang.exp),
                                                    v' = collect_apps max_app v3 v2 →
                                                      ∀ (v0 : List closLang.exp) (v1 : closLang.exp),
                                                        v' = (v0, v1) → intro_multis_alt_pre n max_app v0) →
                                (∀ (v' : Nat × closLang.exp),
                                    v' = (v0, v) →
                                      ∀ (v0 : Nat) (v1 : closLang.exp),
                                        v' = (v0, v1) →
                                          ∀ (n : Nat),
                                            v0 = Nat.succ n →
                                              ∀ (v0 : tra) (v1' : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                                v1 = closLang.App v0 v1' v2 v3 →
                                                  ∀ (v0 : Nat), v1' = some v0 → intro_multi_alt_pre n max_app v2) →
                                  (∀ (v' : Nat × closLang.exp),
                                      v' = (v0, v) →
                                        ∀ (v0 : Nat) (v1 : closLang.exp),
                                          v' = (v0, v1) →
                                            ∀ (n : Nat),
                                              v0 = Nat.succ n →
                                                ∀ (v0 : tra) (v1' : Option Nat) (v2 : closLang.exp)
                                                  (v3 : List closLang.exp),
                                                  v1 = closLang.App v0 v1' v2 v3 →
                                                    ∀ (v0 : Nat), v1' = some v0 → intro_multis_alt_pre n max_app v3) →
                                    (∀ (v' : Nat × closLang.exp),
                                        v' = (v0, v) →
                                          ∀ (v0 : Nat) (v1 : closLang.exp),
                                            v' = (v0, v1) →
                                              ∀ (n : Nat),
                                                v0 = Nat.succ n →
                                                  ∀ (v0 : mlstring) (v1' : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                                    (v4 : closLang.exp),
                                                    v1 = Fn v0 v1' v2 v3 v4 →
                                                      v1' = none →
                                                        v2 = none →
                                                          ∀ (v' : Nat × closLang.exp),
                                                            v' = collect_args max_app v3 v4 →
                                                              ∀ (v0 : Nat) (v1 : closLang.exp),
                                                                v' = (v0, v1) → intro_multi_alt_pre n max_app v1) →
                                      (∀ (v' : Nat × closLang.exp),
                                          v' = (v0, v) →
                                            ∀ (v0 : Nat) (v1 : closLang.exp),
                                              v' = (v0, v1) →
                                                ∀ (n : Nat),
                                                  v0 = Nat.succ n →
                                                    ∀ (v0 : mlstring) (v1' : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                                      (v4 : closLang.exp),
                                                      v1 = Fn v0 v1' v2 v3 v4 →
                                                        v1' = none →
                                                          ∀ (v0 : List Nat),
                                                            v2 = some v0 → intro_multi_alt_pre n max_app v4) →
                                        (∀ (v' : Nat × closLang.exp),
                                            v' = (v0, v) →
                                              ∀ (v0 : Nat) (v1 : closLang.exp),
                                                v' = (v0, v1) →
                                                  ∀ (n : Nat),
                                                    v0 = Nat.succ n →
                                                      ∀ (v0 : mlstring) (v1' : Option Nat) (v2 : Option (List Nat))
                                                        (v3 : Nat) (v4 : closLang.exp),
                                                        v1 = Fn v0 v1' v2 v3 v4 →
                                                          ∀ (v0 : Nat), v1' = some v0 → intro_multi_alt_pre n max_app v4) →
                                          (∀ (v' : Nat × closLang.exp),
                                              v' = (v0, v) →
                                                ∀ (v0 : Nat) (v1 : closLang.exp),
                                                  v' = (v0, v1) →
                                                    ∀ (n : Nat),
                                                      v0 = Nat.succ n →
                                                        ∀ (v0 : List mlstring) (v1' : Option Nat) (v2 : Option (List Nat))
                                                          (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                                          v1 = closLang.Letrec v0 v1' v2 v3 v4 →
                                                            v1' = none →
                                                              v2 = none → intro_multi_collect_alt_pre n max_app v3) →
                                            (∀ (v' : Nat × closLang.exp),
                                                v' = (v0, v) →
                                                  ∀ (v0 : Nat) (v1 : closLang.exp),
                                                    v' = (v0, v1) →
                                                      ∀ (n : Nat),
                                                        v0 = Nat.succ n →
                                                          ∀ (v0 : List mlstring) (v1' : Option Nat) (v2 : Option (List Nat))
                                                            (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                                            v1 = closLang.Letrec v0 v1' v2 v3 v4 →
                                                              v1' = none → v2 = none → intro_multi_alt_pre n max_app v4) →
                                              (∀ (v' : Nat × closLang.exp),
                                                  v' = (v0, v) →
                                                    ∀ (v0 : Nat) (v1 : closLang.exp),
                                                      v' = (v0, v1) →
                                                        ∀ (n : Nat),
                                                          v0 = Nat.succ n →
                                                            ∀ (v0 : List mlstring) (v1' : Option Nat)
                                                              (v2 : Option (List Nat)) (v3 : List (Nat × closLang.exp))
                                                              (v4 : closLang.exp),
                                                              v1 = closLang.Letrec v0 v1' v2 v3 v4 →
                                                                v1' = none →
                                                                  ∀ (v0 : List Nat),
                                                                    v2 = some v0 → intro_multi_alt_pre n max_app v4) →
                                                (∀ (v' : Nat × closLang.exp),
                                                    v' = (v0, v) →
                                                      ∀ (v0 : Nat) (v1 : closLang.exp),
                                                        v' = (v0, v1) →
                                                          ∀ (n : Nat),
                                                            v0 = Nat.succ n →
                                                              ∀ (v0 : List mlstring) (v1' : Option Nat)
                                                                (v2 : Option (List Nat)) (v3 : List (Nat × closLang.exp))
                                                                (v4 : closLang.exp),
                                                                v1 = closLang.Letrec v0 v1' v2 v3 v4 →
                                                                  ∀ (v0 : Nat),
                                                                    v1' = some v0 → intro_multi_alt_pre n max_app v4) →
                                                  (∀ (v' : Nat × closLang.exp),
                                                      v' = (v0, v) →
                                                        ∀ (v0 : Nat) (v1 : closLang.exp),
                                                          v' = (v0, v1) →
                                                            ∀ (n : Nat),
                                                              v0 = Nat.succ n →
                                                                ∀ (v0 : tra) (v1' : closLang.op) (v2 : List closLang.exp),
                                                                  v1 = closLang.Op v0 v1' v2 →
                                                                    intro_multis_alt_pre n max_app v2) →
                                                    intro_multi_alt_pre v0 max_app v
inductive intro_multis_alt_pre : Nat → Nat → List closLang.exp → Prop where
  | rule2 : ∀ (v0 max_app : Nat) (v : List closLang.exp),
        (∀ (v' : Nat × List closLang.exp),
            v' = (v0, v) →
              ∀ (v0 : Nat) (v1 : List closLang.exp),
                v' = (v0, v1) →
                  ∀ (n : Nat),
                    v0 = Nat.succ n →
                      ∀ (v0 : closLang.exp) (v1' : List closLang.exp), v1 = v0 :: v1' → intro_multi_alt_pre n max_app v0) →
          (∀ (v' : Nat × List closLang.exp),
              v' = (v0, v) →
                ∀ (v0 : Nat) (v1 : List closLang.exp),
                  v' = (v0, v1) →
                    ∀ (n : Nat),
                      v0 = Nat.succ n →
                        ∀ (v0 : closLang.exp) (v1' : List closLang.exp),
                          v1 = v0 :: v1' → intro_multis_alt_pre n max_app v1') →
            intro_multis_alt_pre v0 max_app v
inductive intro_multi_collect_alt_pre : Nat → Nat → List (Nat × closLang.exp) → Prop where
  | rule3 : ∀ (v0 max_app : Nat) (v : List (Nat × closLang.exp)),
        (∀ (v' : Nat × List (Nat × closLang.exp)),
            v' = (v0, v) →
              ∀ (v0 : Nat) (v1 : List (Nat × closLang.exp)),
                v' = (v0, v1) →
                  ∀ (n : Nat),
                    v0 = Nat.succ n →
                      ∀ (v0 : Nat × closLang.exp) (v1' : List (Nat × closLang.exp)),
                        v1 = v0 :: v1' →
                          ∀ (v0' : Nat) (v1'' : closLang.exp),
                            v0 = (v0', v1'') →
                              ∀ (v' : Nat × closLang.exp),
                                v' = collect_args max_app v0' v1'' →
                                  ∀ (v0 : Nat) (v1'' : closLang.exp),
                                    v' = (v0, v1'') → intro_multi_alt_pre n max_app v1'') →
          (∀ (v' : Nat × List (Nat × closLang.exp)),
              v' = (v0, v) →
                ∀ (v0 : Nat) (v1 : List (Nat × closLang.exp)),
                  v' = (v0, v1) →
                    ∀ (n : Nat),
                      v0 = Nat.succ n →
                        ∀ (v0 : Nat × closLang.exp) (v1' : List (Nat × closLang.exp)),
                          v1 = v0 :: v1' →
                            ∀ (v0' : Nat) (v1'' : closLang.exp),
                              v0 = (v0', v1'') →
                                ∀ (v' : Nat × closLang.exp),
                                  v' = collect_args max_app v0' v1'' →
                                    ∀ (v0 : Nat) (v1'' : closLang.exp),
                                      v' = (v0, v1'') → intro_multi_collect_alt_pre n max_app v1') →
            intro_multi_collect_alt_pre v0 max_app v
end

/- HOL4: (∀n v.
     (∀v0 v1.
        v = v0::v1 ⇒
        clos_number_renumber_code_locs_pre n v0 ∧
        ∀v. v = renumber_code_locs n v0 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ clos_number_renumber_code_locs_list_pre v0 v1) ⇒
     clos_number_renumber_code_locs_list_pre n v) ∧
  ∀n v.
    (∀v0 v1 v2 v3.
       v = If v0 v1 v2 v3 ⇒
       clos_number_renumber_code_locs_pre n v1 ∧
       ∀v. v = renumber_code_locs n v1 ⇒
           ∀v0 v1.
             v = (v0,v1) ⇒
             clos_number_renumber_code_locs_pre v0 v2 ∧
             ∀v. v = renumber_code_locs v0 v2 ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_number_renumber_code_locs_pre v0 v3) ∧
    (∀v0 v1 v2.
       v = Let v0 v1 v2 ⇒
       clos_number_renumber_code_locs_list_pre n v1 ∧
       ∀v. v = renumber_code_locs_list n v1 ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_number_renumber_code_locs_pre v0 v2) ∧
    (∀v0 v1. v = Raise v0 v1 ⇒ clos_number_renumber_code_locs_pre n v1) ∧
    (∀v0 v1 v2.
       v = Handle v0 v1 v2 ⇒
       clos_number_renumber_code_locs_pre n v1 ∧
       ∀v. v = renumber_code_locs n v1 ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_number_renumber_code_locs_pre v0 v2) ∧
    (∀v0 v1. v = Tick v0 v1 ⇒ clos_number_renumber_code_locs_pre n v1) ∧
    (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_number_renumber_code_locs_list_pre n v3) ∧
    (∀v0 v1 v2 v3.
       v = App v0 v1 v2 v3 ⇒
       clos_number_renumber_code_locs_pre n v2 ∧
       ∀v. v = renumber_code_locs n v2 ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_number_renumber_code_locs_list_pre v0 v3) ∧
    (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ clos_number_renumber_code_locs_pre n v4) ∧
    (∀v0 v1 v2 v3 v4.
       v = Letrec v0 v1 v2 v3 v4 ⇒
       clos_number_renumber_code_locs_list_pre n (MAP SND v3) ∧
       ∀v. v = renumber_code_locs_list n (MAP SND v3) ⇒
           ∀v0 v1. v = (v0,v1) ⇒ clos_number_renumber_code_locs_pre (v0 + 2 * LENGTH v1) v4) ∧
    (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_number_renumber_code_locs_list_pre n v2) ⇒
    clos_number_renumber_code_locs_pre n v -/
mutual
inductive clos_number_renumber_code_locs_list_pre : Nat → List closLang.exp → Prop where
  | rule1 : ∀ (n : Nat) (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_number_renumber_code_locs_pre n v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 →
                ∀ (v : Nat × closLang.exp),
                  v = renumber_code_locs n v0 →
                    ∀ (v0 : Nat) (v1' : closLang.exp), v = (v0, v1') → clos_number_renumber_code_locs_list_pre v0 v1) →
            clos_number_renumber_code_locs_list_pre n v
inductive clos_number_renumber_code_locs_pre : Nat → closLang.exp → Prop where
  | rule2 : ∀ (n : Nat) (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_number_renumber_code_locs_pre n v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 →
                ∀ (v : Nat × closLang.exp),
                  v = renumber_code_locs n v1 →
                    ∀ (v0 : Nat) (v1 : closLang.exp), v = (v0, v1) → clos_number_renumber_code_locs_pre v0 v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ∀ (v : Nat × closLang.exp),
                    v = renumber_code_locs n v1 →
                      ∀ (v0 : Nat) (v1 : closLang.exp),
                        v = (v0, v1) →
                          ∀ (v : Nat × closLang.exp),
                            v = renumber_code_locs v0 v2 →
                              ∀ (v0 : Nat) (v1 : closLang.exp), v = (v0, v1) → clos_number_renumber_code_locs_pre v0 v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → clos_number_renumber_code_locs_list_pre n v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : Nat × List closLang.exp),
                        v = renumber_code_locs_list n v1 →
                          ∀ (v0 : Nat) (v1 : List closLang.exp), v = (v0, v1) → clos_number_renumber_code_locs_pre v0 v2) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → clos_number_renumber_code_locs_pre n v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → clos_number_renumber_code_locs_pre n v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 →
                            ∀ (v : Nat × closLang.exp),
                              v = renumber_code_locs n v1 →
                                ∀ (v0 : Nat) (v1 : closLang.exp), v = (v0, v1) → clos_number_renumber_code_locs_pre v0 v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp),
                            v = closLang.Tick v0 v1 → clos_number_renumber_code_locs_pre n v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_number_renumber_code_locs_list_pre n v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → clos_number_renumber_code_locs_pre n v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ∀ (v : Nat × closLang.exp),
                                      v = renumber_code_locs n v2 →
                                        ∀ (v0 : Nat) (v1 : closLang.exp),
                                          v = (v0, v1) → clos_number_renumber_code_locs_list_pre v0 v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → clos_number_renumber_code_locs_pre n v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        clos_number_renumber_code_locs_list_pre n (MAP Prod.snd v3)) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : Nat × List closLang.exp),
                                            v = renumber_code_locs_list n (MAP Prod.snd v3) →
                                              ∀ (v0 : Nat) (v1 : List closLang.exp),
                                                v = (v0, v1) →
                                                  clos_number_renumber_code_locs_pre (v0 + (2 : Nat) * LENGTH v1) v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → clos_number_renumber_code_locs_list_pre n v2) →
                                        clos_number_renumber_code_locs_pre n v
end

/- HOL4: (∀v t n. get_size_sc_aux_alt n (Var t v) = n − 1) ∧
  (∀x3 x2 x1 t n.
     get_size_sc_aux_alt n (If t x1 x2 x3) =
     (let
        n' = n − 1
      in
        if n' = 0 then 0
        else
          (let
             n'' = get_size_sc_aux_alt n' x1
           in
             if n'' = 0 then 0
             else (let n'³' = get_size_sc_aux_alt n'' x2 in if n'³' = 0 then 0 else get_size_sc_aux_alt n'³' x3)))) ∧
  (∀xs x2 t n.
     get_size_sc_aux_alt n (Let t xs x2) =
     (let
        n' = n − 1
      in
        if n' = 0 then 0
        else (let n'' = get_size_sc_aux_alts n' xs in if n'' = 0 then 0 else get_size_sc_aux_alt n'' x2))) ∧
  (∀x1 t n. get_size_sc_aux_alt n (Raise t x1) = (let n' = n − 1 in if n' = 0 then 0 else get_size_sc_aux_alt n' x1)) ∧
  (∀x2 x1 t n.
     get_size_sc_aux_alt n (Handle t x1 x2) =
     (let
        n' = n − 1
      in
        if n' = 0 then 0 else (let n'' = get_size_sc_aux_alt n' x1 in if n'' = 0 then 0 else get_size_sc_aux_alt n'' x2))) ∧
  (∀xs t op n. get_size_sc_aux_alt n (Op t op xs) = (let n' = n − 1 in if n' = 0 then 0 else get_size_sc_aux_alts n' xs)) ∧
  (∀x t n. get_size_sc_aux_alt n (Tick t x) = get_size_sc_aux_alt n x) ∧
  (∀xs ticks t n dest.
     get_size_sc_aux_alt n (Call t ticks dest xs) = (let n' = n − 1 in if n' = 0 then 0 else get_size_sc_aux_alts n' xs)) ∧
  (∀x1 ws_opt t num_args n loc_opt.
     get_size_sc_aux_alt n (Fn t loc_opt ws_opt num_args x1) =
     (let n' = n − 1 in if n' = 0 then 0 else get_size_sc_aux_alt n' x1)) ∧
  (∀x1 ws_opt t n loc_opt fns.
     get_size_sc_aux_alt n (Letrec t loc_opt ws_opt fns x1) =
     (let
        n' = n − 1
      in
        if n' = 0 then 0
        else (let n'' = get_size_sc_aux_alts n' (MAP SND fns) in if n'' = 0 then 0 else get_size_sc_aux_alt n'' x1))) ∧
  (∀xs x1 t n loc_opt.
     get_size_sc_aux_alt n (App t loc_opt x1 xs) =
     (let
        n' = n − 1
      in
        if n' = 0 then 0
        else (let n'' = get_size_sc_aux_alt n' x1 in if n'' = 0 then 0 else get_size_sc_aux_alts n'' xs))) ∧
  (∀n. get_size_sc_aux_alts n [] = n) ∧
  ∀xs x n.
    get_size_sc_aux_alts n (x::xs) =
    if n = 0 then n else (let n' = get_size_sc_aux_alt n x in if n' = 0 then n' else get_size_sc_aux_alts n' xs) -/
mutual
def get_size_sc_aux_alt : Nat → closLang.exp → Nat
  | n, closLang.Var t v => n - (1 : Nat)
  | n, closLang.If t x1 x2 x3 =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0
    else
      let n'' := get_size_sc_aux_alt n' x1;
      if n'' = 0 then 0
      else
        let n''' := get_size_sc_aux_alt n'' x2;
        if n''' = 0 then 0 else get_size_sc_aux_alt n''' x3
  | n, closLang.Let t xs x2 =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0
    else
      let n'' := get_size_sc_aux_alts n' xs;
      if n'' = 0 then 0 else get_size_sc_aux_alt n'' x2
  | n, closLang.Raise t x1 =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0 else get_size_sc_aux_alt n' x1
  | n, closLang.Handle t x1 x2 =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0
    else
      let n'' := get_size_sc_aux_alt n' x1;
      if n'' = 0 then 0 else get_size_sc_aux_alt n'' x2
  | n, closLang.Op t op xs =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0 else get_size_sc_aux_alts n' xs
  | n, closLang.Tick t x => get_size_sc_aux_alt n x
  | n, closLang.Call t ticks dest xs =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0 else get_size_sc_aux_alts n' xs
  | n, Fn t loc_opt ws_opt num_args x1 =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0 else get_size_sc_aux_alt n' x1
  | n, closLang.Letrec t loc_opt ws_opt fns x1 =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0
    else
      let n'' := get_size_sc_aux_alts n' (MAP Prod.snd fns);
      if n'' = 0 then 0 else get_size_sc_aux_alt n'' x1
  | n, closLang.App t loc_opt x1 xs =>
    let n' := n - (1 : Nat);
    if n' = 0 then 0
    else
      let n'' := get_size_sc_aux_alt n' x1;
      if n'' = 0 then 0 else get_size_sc_aux_alts n'' xs
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
def get_size_sc_aux_alts : Nat → List closLang.exp → Nat
  | n, [] => n
  | n, x :: xs =>
    if n = 0 then n
    else
      let n' := get_size_sc_aux_alt n x;
      if n' = 0 then n' else get_size_sc_aux_alts n' xs
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
end

/- HOL4: (∀n v.
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        ∀v. v = n − 1 ⇒
            v ≠ 0 ⇒
            get_size_sc_aux_alt_pre v v1 ∧
            ∀v'.
              v' = get_size_sc_aux_alt v v1 ⇒
              v' ≠ 0 ⇒
              get_size_sc_aux_alt_pre v' v2 ∧
              ∀v''. v'' = get_size_sc_aux_alt v' v2 ⇒ v'' ≠ 0 ⇒ get_size_sc_aux_alt_pre v'' v3) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        ∀v. v = n − 1 ⇒
            v ≠ 0 ⇒
            get_size_sc_aux_alts_pre v v1 ∧ ∀v'. v' = get_size_sc_aux_alts v v1 ⇒ v' ≠ 0 ⇒ get_size_sc_aux_alt_pre v' v2) ∧
     (∀v0 v1. v = Raise v0 v1 ⇒ ∀v. v = n − 1 ⇒ v ≠ 0 ⇒ get_size_sc_aux_alt_pre v v1) ∧
     (∀v0 v1 v2.
        v = Handle v0 v1 v2 ⇒
        ∀v. v = n − 1 ⇒
            v ≠ 0 ⇒
            get_size_sc_aux_alt_pre v v1 ∧ ∀v'. v' = get_size_sc_aux_alt v v1 ⇒ v' ≠ 0 ⇒ get_size_sc_aux_alt_pre v' v2) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ get_size_sc_aux_alt_pre n v1) ∧
     (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ ∀v. v = n − 1 ⇒ v ≠ 0 ⇒ get_size_sc_aux_alts_pre v v3) ∧
     (∀v0 v1 v2 v3.
        v = App v0 v1 v2 v3 ⇒
        ∀v. v = n − 1 ⇒
            v ≠ 0 ⇒
            get_size_sc_aux_alt_pre v v2 ∧ ∀v'. v' = get_size_sc_aux_alt v v2 ⇒ v' ≠ 0 ⇒ get_size_sc_aux_alts_pre v' v3) ∧
     (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ ∀v. v = n − 1 ⇒ v ≠ 0 ⇒ get_size_sc_aux_alt_pre v v4) ∧
     (∀v0 v1 v2 v3 v4.
        v = Letrec v0 v1 v2 v3 v4 ⇒
        ∀v. v = n − 1 ⇒
            v ≠ 0 ⇒
            get_size_sc_aux_alts_pre v (MAP SND v3) ∧
            ∀v'. v' = get_size_sc_aux_alts v (MAP SND v3) ⇒ v' ≠ 0 ⇒ get_size_sc_aux_alt_pre v' v4) ∧
     (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ ∀v. v = n − 1 ⇒ v ≠ 0 ⇒ get_size_sc_aux_alts_pre v v2) ⇒
     get_size_sc_aux_alt_pre n v) ∧
  ∀n v.
    (∀v0 v1.
       v = v0::v1 ⇒
       n ≠ 0 ⇒
       get_size_sc_aux_alt_pre n v0 ∧ ∀v. v = get_size_sc_aux_alt n v0 ⇒ v ≠ 0 ⇒ get_size_sc_aux_alts_pre v v1) ⇒
    get_size_sc_aux_alts_pre n v -/
mutual
inductive get_size_sc_aux_alt_pre : Nat → closLang.exp → Prop where
  | rule1 : ∀ (n : Nat) (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
            v = closLang.If v0 v1 v2 v3 → ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alt_pre v v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 →
                ∀ (v : Nat),
                  v = n - (1 : Nat) →
                    ¬v = 0 → ∀ (v' : Nat), v' = get_size_sc_aux_alt v v1 → ¬v' = 0 → get_size_sc_aux_alt_pre v' v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ∀ (v : Nat),
                    v = n - (1 : Nat) →
                      ¬v = 0 →
                        ∀ (v' : Nat),
                          v' = get_size_sc_aux_alt v v1 →
                            ¬v' = 0 →
                              ∀ (v'' : Nat), v'' = get_size_sc_aux_alt v' v2 → ¬v'' = 0 → get_size_sc_aux_alt_pre v'' v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alts_pre v v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : Nat),
                        v = n - (1 : Nat) →
                          ¬v = 0 → ∀ (v' : Nat), v' = get_size_sc_aux_alts v v1 → ¬v' = 0 → get_size_sc_aux_alt_pre v' v2) →
                  (∀ (v0 : tra) (v1 : closLang.exp),
                      v = closLang.Raise v0 v1 → ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alt_pre v v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 →
                          ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alt_pre v v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 →
                            ∀ (v : Nat),
                              v = n - (1 : Nat) →
                                ¬v = 0 →
                                  ∀ (v' : Nat), v' = get_size_sc_aux_alt v v1 → ¬v' = 0 → get_size_sc_aux_alt_pre v' v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → get_size_sc_aux_alt_pre n v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 →
                                ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alts_pre v v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 →
                                  ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alt_pre v v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ∀ (v : Nat),
                                      v = n - (1 : Nat) →
                                        ¬v = 0 →
                                          ∀ (v' : Nat),
                                            v' = get_size_sc_aux_alt v v2 → ¬v' = 0 → get_size_sc_aux_alts_pre v' v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp),
                                    v = Fn v0 v1 v2 v3 v4 →
                                      ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alt_pre v v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        ∀ (v : Nat),
                                          v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alts_pre v (MAP Prod.snd v3)) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : Nat),
                                            v = n - (1 : Nat) →
                                              ¬v = 0 →
                                                ∀ (v' : Nat),
                                                  v' = get_size_sc_aux_alts v (MAP Prod.snd v3) →
                                                    ¬v' = 0 → get_size_sc_aux_alt_pre v' v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 →
                                            ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → get_size_sc_aux_alts_pre v v2) →
                                        get_size_sc_aux_alt_pre n v
inductive get_size_sc_aux_alts_pre : Nat → List closLang.exp → Prop where
  | rule2 : ∀ (n : Nat) (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → ¬n = 0 → get_size_sc_aux_alt_pre n v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 → ¬n = 0 → ∀ (v : Nat), v = get_size_sc_aux_alt n v0 → ¬v = 0 → get_size_sc_aux_alts_pre v v1) →
            get_size_sc_aux_alts_pre n v
end

/- HOL4: (∀v t. free_alt (Var t v) = (Var t v,Var v)) ∧
  (∀x3 x2 x1 t.
     free_alt (If t x1 x2 x3) =
     (let
        (c1,l1) = free_alt x1;
        (c2,l2) = free_alt x2;
        (c3,l3) = free_alt x3
      in
        (If t c1 c2 c3,mk_Union l1 (mk_Union l2 l3)))) ∧
  (∀xs x2 t.
     free_alt (Let t xs x2) =
     (let (c1,l1) = free_alts xs; (c2,l2) = free_alt x2 in (Let t c1 c2,mk_Union l1 (Shift (LENGTH xs) l2)))) ∧
  (∀x1 t. free_alt (Raise t x1) = (let (c1,l1) = free_alt x1 in (Raise t c1,l1))) ∧
  (∀x1 t. free_alt (Tick t x1) = (let (c1,l1) = free_alt x1 in (Tick t c1,l1))) ∧
  (∀xs t op. free_alt (Op t op xs) = (let (c1,l1) = free_alts xs in (Op t op c1,l1))) ∧
  (∀xs2 x1 t loc_opt.
     free_alt (App t loc_opt x1 xs2) =
     (let (c1,l1) = free_alt x1; (c2,l2) = free_alts xs2 in (App t loc_opt c1 c2,mk_Union l1 l2))) ∧
  (∀x1 v0 t num_args loc.
     free_alt (Fn t loc v0 num_args x1) =
     (let (c1,l1) = free_alt x1; l2 = Shift num_args l1 in (Fn t loc (SOME (vars_to_list l2)) num_args c1,l2))) ∧
  (∀x1 v1 t loc fns.
     free_alt (Letrec t loc v1 fns x1) =
     (let
        m = LENGTH fns;
        res = free_let_alts m fns;
        c1 = MAP FST res;
        l1 = list_mk_Union (MAP SND res);
        (c2,l2) = free_alt x1
      in
        (Letrec t loc (SOME (vars_to_list l1)) c1 c2,mk_Union l1 (Shift (LENGTH fns) l2)))) ∧
  (∀x2 x1 t.
     free_alt (Handle t x1 x2) =
     (let (c1,l1) = free_alt x1; (c2,l2) = free_alt x2 in (Handle t c1 c2,mk_Union l1 (Shift 1 l2)))) ∧
  (∀xs ticks t dest. free_alt (Call t ticks dest xs) = (let (c1,l1) = free_alts xs in (Call t ticks dest c1,l1))) ∧
  free_alts [] = ([],Empty) ∧
  (∀xs x. free_alts (x::xs) = (let (c1,l1) = free_alt x; (c2,l2) = free_alts xs in (c1::c2,mk_Union l1 l2))) ∧
  (∀m. free_let_alts m [] = []) ∧
  ∀xs x n m. free_let_alts m ((n,x)::xs) = (let (c,l) = free_alt x in ((n,c),Shift (n + m) l)::free_let_alts m xs) -/
mutual
def free_alt : closLang.exp → closLang.exp × db_var_set
  | closLang.Var t v => (closLang.Var t v, db_vars.Var v)
  | closLang.If t x1 x2 x3 =>
    let (c1, l1) := free_alt x1;
    let (c2, l2) := free_alt x2;
    let (c3, l3) := free_alt x3;
    (closLang.If t c1 c2 c3, mk_Union l1 (mk_Union l2 l3))
  | closLang.Let t xs x2 =>
    let (c1, l1) := free_alts xs;
    let (c2, l2) := free_alt x2;
    (closLang.Let t c1 c2, mk_Union l1 (Shift (LENGTH xs) l2))
  | closLang.Raise t x1 =>
    let (c1, l1) := free_alt x1;
    (closLang.Raise t c1, l1)
  | closLang.Tick t x1 =>
    let (c1, l1) := free_alt x1;
    (closLang.Tick t c1, l1)
  | closLang.Op t op xs =>
    let (c1, l1) := free_alts xs;
    (closLang.Op t op c1, l1)
  | closLang.App t loc_opt x1 xs2 =>
    let (c1, l1) := free_alt x1;
    let (c2, l2) := free_alts xs2;
    (closLang.App t loc_opt c1 c2, mk_Union l1 l2)
  | Fn t loc v0 num_args x1 =>
    let (c1, l1) := free_alt x1;
    let l2 := Shift num_args l1;
    (Fn t loc (some (vars_to_list l2)) num_args c1, l2)
  | closLang.Letrec t loc v1 fns x1 =>
    let m := LENGTH fns;
    let res := free_let_alts m fns;
    let c1 := MAP Prod.fst res;
    let l1 := list_mk_Union (MAP Prod.snd res);
    let (c2, l2) := free_alt x1;
    (closLang.Letrec t loc (some (vars_to_list l1)) c1 c2, mk_Union l1 (Shift (LENGTH fns) l2))
  | closLang.Handle t x1 x2 =>
    let (c1, l1) := free_alt x1;
    let (c2, l2) := free_alt x2;
    (closLang.Handle t c1 c2, mk_Union l1 (Shift 1 l2))
  | closLang.Call t ticks dest xs =>
    let (c1, l1) := free_alts xs;
    (closLang.Call t ticks dest c1, l1)
def free_alts : List closLang.exp → List closLang.exp × db_var_set
  | [] => ([], db_vars.Empty)
  | x :: xs =>
    let (c1, l1) := free_alt x;
    let (c2, l2) := free_alts xs;
    (c1 :: c2, mk_Union l1 l2)
def free_let_alts : Nat → List (Nat × closLang.exp) → List ((Nat × closLang.exp) × db_var_set)
  | m, [] => []
  | m, (n, x) :: xs =>
    let (c, l) := free_alt x;
    ((n, c), Shift (n + m) l) :: free_let_alts m xs
end

/- HOL4: (∀v. (∀v0 v1 v2 v3.
          v = If v0 v1 v2 v3 ⇒
          free_alt_pre v1 ∧
          ∀v. v = free_alt v1 ⇒
              ∀v0 v1. v = (v0,v1) ⇒ free_alt_pre v2 ∧ ∀v. v = free_alt v2 ⇒ ∀v0 v1. v = (v0,v1) ⇒ free_alt_pre v3) ∧
       (∀v0 v1 v2. v = Let v0 v1 v2 ⇒ free_alts_pre v1 ∧ ∀v. v = free_alts v1 ⇒ ∀v0 v1. v = (v0,v1) ⇒ free_alt_pre v2) ∧
       (∀v0 v1. v = Raise v0 v1 ⇒ free_alt_pre v1) ∧
       (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ free_alt_pre v1 ∧ ∀v. v = free_alt v1 ⇒ ∀v0 v1. v = (v0,v1) ⇒ free_alt_pre v2) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ free_alt_pre v1) ∧ (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ free_alts_pre v3) ∧
       (∀v0 v1 v2 v3.
          v = App v0 v1 v2 v3 ⇒ free_alt_pre v2 ∧ ∀v. v = free_alt v2 ⇒ ∀v0 v1. v = (v0,v1) ⇒ free_alts_pre v3) ∧
       (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ free_alt_pre v4) ∧
       (∀v0 v1 v2 v3 v4.
          v = Letrec v0 v1 v2 v3 v4 ⇒
          ∀v. v = LENGTH v3 ⇒
              free_let_alts_pre v v3 ∧
              ∀v'.
                v' = free_let_alts v v3 ⇒
                ∀v''. v'' = MAP FST v' ⇒ ∀v''. v'' = list_mk_Union (MAP SND v') ⇒ free_alt_pre v4) ∧
       (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ free_alts_pre v2) ⇒
       free_alt_pre v) ∧
  (∀v. (∀v0 v1. v = v0::v1 ⇒ free_alt_pre v0 ∧ ∀v. v = free_alt v0 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ free_alts_pre v1) ⇒
       free_alts_pre v) ∧
  ∀m v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒ free_alt_pre v1' ∧ ∀v. v = free_alt v1' ⇒ ∀v0 v1'. v = (v0,v1') ⇒ free_let_alts_pre m v1) ⇒
    free_let_alts_pre m v -/
mutual
inductive free_alt_pre : closLang.exp → Prop where
  | rule1 : ∀ (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → free_alt_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 →
                ∀ (v : closLang.exp × db_var_set),
                  v = free_alt v1 → ∀ (v0 : closLang.exp) (v1 : db_var_set), v = (v0, v1) → free_alt_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ∀ (v : closLang.exp × db_var_set),
                    v = free_alt v1 →
                      ∀ (v0 : closLang.exp) (v1 : db_var_set),
                        v = (v0, v1) →
                          ∀ (v : closLang.exp × db_var_set),
                            v = free_alt v2 → ∀ (v0 : closLang.exp) (v1 : db_var_set), v = (v0, v1) → free_alt_pre v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp), v = closLang.Let v0 v1 v2 → free_alts_pre v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : List closLang.exp × db_var_set),
                        v = free_alts v1 → ∀ (v0 : List closLang.exp) (v1 : db_var_set), v = (v0, v1) → free_alt_pre v2) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → free_alt_pre v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → free_alt_pre v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 →
                            ∀ (v : closLang.exp × db_var_set),
                              v = free_alt v1 → ∀ (v0 : closLang.exp) (v1 : db_var_set), v = (v0, v1) → free_alt_pre v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → free_alt_pre v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → free_alts_pre v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → free_alt_pre v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ∀ (v : closLang.exp × db_var_set),
                                      v = free_alt v2 →
                                        ∀ (v0 : closLang.exp) (v1 : db_var_set), v = (v0, v1) → free_alts_pre v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → free_alt_pre v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        ∀ (v : Nat), v = LENGTH v3 → free_let_alts_pre v v3) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : Nat),
                                            v = LENGTH v3 →
                                              ∀ (v' : List ((Nat × closLang.exp) × db_var_set)),
                                                v' = free_let_alts v v3 →
                                                  ∀ (v'' : List (Nat × closLang.exp)),
                                                    v'' = MAP Prod.fst v' →
                                                      ∀ (v'' : db_var_set),
                                                        v'' = list_mk_Union (MAP Prod.snd v') → free_alt_pre v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → free_alts_pre v2) →
                                        free_alt_pre v
inductive free_alts_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → free_alt_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 →
                ∀ (v : closLang.exp × db_var_set),
                  v = free_alt v0 → ∀ (v0 : closLang.exp) (v1' : db_var_set), v = (v0, v1') → free_alts_pre v1) →
            free_alts_pre v
inductive free_let_alts_pre : Nat → List (Nat × closLang.exp) → Prop where
  | rule3 : ∀ (m : Nat) (v : List (Nat × closLang.exp)),
        (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
            v = v0 :: v1 → ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → free_alt_pre v1') →
          (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : Nat) (v1' : closLang.exp),
                  v0 = (v0', v1') →
                    ∀ (v : closLang.exp × db_var_set),
                      v = free_alt v1' → ∀ (v0 : closLang.exp) (v1' : db_var_set), v = (v0, v1') → free_let_alts_pre m v1) →
            free_let_alts_pre m v
end

/- HOL4: (∀v t. contains_closures_alt (Var t v) ⇔ F) ∧
  (∀x3 x2 x1 t.
     contains_closures_alt (If t x1 x2 x3) ⇔
     if contains_closures_alt x1 then T else if contains_closures_alt x2 then T else contains_closures_alt x3) ∧
  (∀xs x2 t. contains_closures_alt (Let t xs x2) ⇔ if contains_closures_alts xs then T else contains_closures_alt x2) ∧
  (∀x1 t. contains_closures_alt (Raise t x1) ⇔ contains_closures_alt x1) ∧
  (∀x2 x1 t. contains_closures_alt (Handle t x1 x2) ⇔ if contains_closures_alt x1 then T else contains_closures_alt x2) ∧
  (∀xs t op. contains_closures_alt (Op t op xs) ⇔ contains_closures_alts xs) ∧
  (∀x t. contains_closures_alt (Tick t x) ⇔ contains_closures_alt x) ∧
  (∀xs ticks t dest. contains_closures_alt (Call t ticks dest xs) ⇔ contains_closures_alts xs) ∧
  (∀x1 ws_opt t num_args loc_opt. contains_closures_alt (Fn t loc_opt ws_opt num_args x1) ⇔ T) ∧
  (∀x1 ws_opt t loc_opt fns. contains_closures_alt (Letrec t loc_opt ws_opt fns x1) ⇔ T) ∧
  (∀xs x1 t loc_opt.
     contains_closures_alt (App t loc_opt x1 xs) ⇔ if contains_closures_alt x1 then T else contains_closures_alts xs) ∧
  (contains_closures_alts [] ⇔ F) ∧
  ∀xs x. contains_closures_alts (x::xs) ⇔ if contains_closures_alt x then T else contains_closures_alts xs -/
mutual
def contains_closures_alt : closLang.exp → Prop
  | closLang.Var t v => False
  | closLang.If t x1 x2 x3 =>
    if contains_closures_alt x1 then True else if contains_closures_alt x2 then True else contains_closures_alt x3
  | closLang.Let t xs x2 => if contains_closures_alts xs then True else contains_closures_alt x2
  | closLang.Raise t x1 => contains_closures_alt x1
  | closLang.Handle t x1 x2 => if contains_closures_alt x1 then True else contains_closures_alt x2
  | closLang.Op t op xs => contains_closures_alts xs
  | closLang.Tick t x => contains_closures_alt x
  | closLang.Call t ticks dest xs => contains_closures_alts xs
  | Fn t loc_opt ws_opt num_args x1 => True
  | closLang.Letrec t loc_opt ws_opt fns x1 => True
  | closLang.App t loc_opt x1 xs => if contains_closures_alt x1 then True else contains_closures_alts xs
def contains_closures_alts : List closLang.exp → Prop
  | [] => False
  | x :: xs => if contains_closures_alt x then True else contains_closures_alts xs
end

/- HOL4: (∀v. (∀v0 v1 v2 v3.
          v = If v0 v1 v2 v3 ⇒
          contains_closures_alt_pre v1 ∧
          (¬contains_closures_alt v1 ⇒
           contains_closures_alt_pre v2 ∧ (¬contains_closures_alt v2 ⇒ contains_closures_alt_pre v3))) ∧
       (∀v0 v1 v2.
          v = Let v0 v1 v2 ⇒ contains_closures_alts_pre v1 ∧ (¬contains_closures_alts v1 ⇒ contains_closures_alt_pre v2)) ∧
       (∀v0 v1. v = Raise v0 v1 ⇒ contains_closures_alt_pre v1) ∧
       (∀v0 v1 v2.
          v = Handle v0 v1 v2 ⇒
          contains_closures_alt_pre v1 ∧ (¬contains_closures_alt v1 ⇒ contains_closures_alt_pre v2)) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ contains_closures_alt_pre v1) ∧
       (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ contains_closures_alts_pre v3) ∧
       (∀v0 v1 v2 v3.
          v = App v0 v1 v2 v3 ⇒
          contains_closures_alt_pre v2 ∧ (¬contains_closures_alt v2 ⇒ contains_closures_alts_pre v3)) ∧
       (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ contains_closures_alts_pre v2) ⇒
       contains_closures_alt_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ contains_closures_alt_pre v0 ∧ (¬contains_closures_alt v0 ⇒ contains_closures_alts_pre v1)) ⇒
      contains_closures_alts_pre v -/
mutual
inductive contains_closures_alt_pre : closLang.exp → Prop where
  | rule1 : ∀ (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → contains_closures_alt_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 → ¬contains_closures_alt v1 → contains_closures_alt_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ¬contains_closures_alt v1 → ¬contains_closures_alt v2 → contains_closures_alt_pre v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → contains_closures_alts_pre v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 → ¬contains_closures_alts v1 → contains_closures_alt_pre v2) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → contains_closures_alt_pre v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → contains_closures_alt_pre v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 → ¬contains_closures_alt v1 → contains_closures_alt_pre v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → contains_closures_alt_pre v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → contains_closures_alts_pre v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → contains_closures_alt_pre v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ¬contains_closures_alt v2 → contains_closures_alts_pre v3) →
                                (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                    v = closLang.Op v0 v1 v2 → contains_closures_alts_pre v2) →
                                  contains_closures_alt_pre v
inductive contains_closures_alts_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → contains_closures_alt_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 → ¬contains_closures_alt v0 → contains_closures_alts_pre v1) →
            contains_closures_alts_pre v
end

/- HOL4: (∀y. merge_alt Impossible y = y) ∧ (∀v8 v7. merge_alt (ClosNoInline v7 v8) Impossible = ClosNoInline v7 v8) ∧
  (∀v9 v12 v11 v10. merge_alt (Clos v9 v10 v11 v12) Impossible = Clos v9 v10 v11 v12) ∧
  (∀v14 v13. merge_alt (Tuple v13 v14) Impossible = Tuple v13 v14) ∧ (∀v15. merge_alt (Int v15) Impossible = Int v15) ∧
  merge_alt Other Impossible = Other ∧
  (∀ys xs tg2 tg1.
     merge_alt (Tuple tg1 xs) (Tuple tg2 ys) =
     if LENGTH xs = LENGTH ys ∧ tg1 = tg2 then Tuple tg1 (merge_alts xs ys) else Other) ∧
  (∀n2 n1 m2 m1.
     merge_alt (ClosNoInline m1 n1) (ClosNoInline m2 n2) = if m1 = m2 ∧ n1 = n2 then ClosNoInline m1 n1 else Other) ∧
  (∀s2 s1 n2 n1 m2 m1 e2 e1.
     merge_alt (Clos m1 n1 e1 s1) (Clos m2 n2 e2 s2) =
     if m1 = m2 ∧ n1 = n2 ∧ e1 = e2 ∧ s1 = s2 then Clos m1 n1 e1 s1 else Other) ∧
  (∀j i. merge_alt (Int i) (Int j) = if i = j then Int i else Other) ∧
  (∀v39 v38 v37 v36 v17 v16. merge_alt (ClosNoInline v16 v17) (Clos v36 v37 v38 v39) = Other) ∧
  (∀v41 v40 v17 v16. merge_alt (ClosNoInline v16 v17) (Tuple v40 v41) = Other) ∧
  (∀v42 v17 v16. merge_alt (ClosNoInline v16 v17) (Int v42) = Other) ∧
  (∀v17 v16. merge_alt (ClosNoInline v16 v17) Other = Other) ∧
  (∀v53 v52 v21 v20 v19 v18. merge_alt (Clos v18 v19 v20 v21) (ClosNoInline v52 v53) = Other) ∧
  (∀v59 v58 v21 v20 v19 v18. merge_alt (Clos v18 v19 v20 v21) (Tuple v58 v59) = Other) ∧
  (∀v60 v21 v20 v19 v18. merge_alt (Clos v18 v19 v20 v21) (Int v60) = Other) ∧
  (∀v21 v20 v19 v18. merge_alt (Clos v18 v19 v20 v21) Other = Other) ∧
  (∀v71 v70 v23 v22. merge_alt (Tuple v22 v23) (ClosNoInline v70 v71) = Other) ∧
  (∀v75 v74 v73 v72 v23 v22. merge_alt (Tuple v22 v23) (Clos v72 v73 v74 v75) = Other) ∧
  (∀v78 v23 v22. merge_alt (Tuple v22 v23) (Int v78) = Other) ∧ (∀v23 v22. merge_alt (Tuple v22 v23) Other = Other) ∧
  (∀v89 v88 v24. merge_alt (Int v24) (ClosNoInline v88 v89) = Other) ∧
  (∀v93 v92 v91 v90 v24. merge_alt (Int v24) (Clos v90 v91 v92 v93) = Other) ∧
  (∀v95 v94 v24. merge_alt (Int v24) (Tuple v94 v95) = Other) ∧ (∀v24. merge_alt (Int v24) Other = Other) ∧
  (∀v107 v106. merge_alt Other (ClosNoInline v106 v107) = Other) ∧
  (∀v111 v110 v109 v108. merge_alt Other (Clos v108 v109 v110 v111) = Other) ∧
  (∀v113 v112. merge_alt Other (Tuple v112 v113) = Other) ∧ (∀v114. merge_alt Other (Int v114) = Other) ∧
  merge_alt Other Other = Other ∧ (∀ys y xs x. merge_alts (x::xs) (y::ys) = merge_alt x y::merge_alts xs ys) ∧
  (∀v3. merge_alts [] v3 = []) ∧ ∀v127 v126. merge_alts (v126::v127) [] = [] -/
mutual
def merge_alt : val_approx → val_approx → val_approx
  | Impossible, y => y
  | ClosNoInline v7 v8, Impossible => ClosNoInline v7 v8
  | Clos v9 v10 v11 v12, Impossible => Clos v9 v10 v11 v12
  | Tuple v13 v14, Impossible => Tuple v13 v14
  | val_approx.Int v15, Impossible => val_approx.Int v15
  | Other, Impossible => Other
  | Tuple tg1 xs, Tuple tg2 ys =>
    if LENGTH xs = LENGTH ys ∧ tg1 = tg2 then Tuple tg1 (merge_alts xs ys) else Other
  | ClosNoInline m1 n1, ClosNoInline m2 n2 => if m1 = m2 ∧ n1 = n2 then ClosNoInline m1 n1 else Other
  | Clos m1 n1 e1 s1, Clos m2 n2 e2 s2 =>
    if m1 = m2 ∧ n1 = n2 ∧ e1 = e2 ∧ s1 = s2 then Clos m1 n1 e1 s1 else Other
  | val_approx.Int i, val_approx.Int j => if i = j then val_approx.Int i else Other
  | ClosNoInline v16 v17, Clos v36 v37 v38 v39 => Other
  | ClosNoInline v16 v17, Tuple v40 v41 => Other
  | ClosNoInline v16 v17, val_approx.Int v42 => Other
  | ClosNoInline v16 v17, Other => Other
  | Clos v18 v19 v20 v21, ClosNoInline v52 v53 => Other
  | Clos v18 v19 v20 v21, Tuple v58 v59 => Other
  | Clos v18 v19 v20 v21, val_approx.Int v60 => Other
  | Clos v18 v19 v20 v21, Other => Other
  | Tuple v22 v23, ClosNoInline v70 v71 => Other
  | Tuple v22 v23, Clos v72 v73 v74 v75 => Other
  | Tuple v22 v23, val_approx.Int v78 => Other
  | Tuple v22 v23, Other => Other
  | val_approx.Int v24, ClosNoInline v88 v89 => Other
  | val_approx.Int v24, Clos v90 v91 v92 v93 => Other
  | val_approx.Int v24, Tuple v94 v95 => Other
  | val_approx.Int v24, Other => Other
  | Other, ClosNoInline v106 v107 => Other
  | Other, Clos v108 v109 v110 v111 => Other
  | Other, Tuple v112 v113 => Other
  | Other, val_approx.Int v114 => Other
  | Other, Other => Other
def merge_alts : List val_approx → List val_approx → List val_approx
  | x :: xs, y :: ys => merge_alt x y :: merge_alts xs ys
  | [], v3 => []
  | v126 :: v127, [] => []
end

/- HOL4: (∀v0 v.
     (∀v'.
        v' = (v0,v) ⇒
        ∀v0 v1.
          v' = (v0,v1) ⇒
          ∀v0' v1'.
            v0 = Tuple v0' v1' ⇒
            ∀v0'' v1''. v1 = Tuple v0'' v1'' ⇒ LENGTH v1' = LENGTH v1'' ∧ v0' = v0'' ⇒ merge_alts_pre v1' v1'') ⇒
     merge_alt_pre v0 v) ∧
  ∀v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀v0' v1'. v0 = v0'::v1' ⇒ ∀v0'' v1''. v1 = v0''::v1'' ⇒ merge_alt_pre v0' v0'' ∧ merge_alts_pre v1' v1'') ⇒
    merge_alts_pre v0 v -/
mutual
inductive merge_alt_pre : val_approx → val_approx → Prop where
  | rule1 : ∀ (v0 v : val_approx),
        (∀ (v' : val_approx × val_approx),
            v' = (v0, v) →
              ∀ (v0 v1 : val_approx),
                v' = (v0, v1) →
                  ∀ (v0' : Nat) (v1' : List val_approx),
                    v0 = Tuple v0' v1' →
                      ∀ (v0'' : Nat) (v1'' : List val_approx),
                        v1 = Tuple v0'' v1'' → LENGTH v1' = LENGTH v1'' ∧ v0' = v0'' → merge_alts_pre v1' v1'') →
          merge_alt_pre v0 v
inductive merge_alts_pre : List val_approx → List val_approx → Prop where
  | rule2 : ∀ (v0 v : List val_approx),
        (∀ (v' : List val_approx × List val_approx),
            v' = (v0, v) →
              ∀ (v0 v1 : List val_approx),
                v' = (v0, v1) →
                  ∀ (v0' : val_approx) (v1' : List val_approx),
                    v0 = v0' :: v1' →
                      ∀ (v0'' : val_approx) (v1'' : List val_approx), v1 = v0'' :: v1'' → merge_alt_pre v0' v0'') →
          (∀ (v' : List val_approx × List val_approx),
              v' = (v0, v) →
                ∀ (v0 v1 : List val_approx),
                  v' = (v0, v1) →
                    ∀ (v0' : val_approx) (v1' : List val_approx),
                      v0 = v0' :: v1' →
                        ∀ (v0'' : val_approx) (v1'' : List val_approx), v1 = v0'' :: v1'' → merge_alts_pre v1' v1'') →
            merge_alts_pre v0 v
end

/- HOL4: ∀v as g.
    (∀v0.
       v = MemOp v0 ⇒
       v0 = El ⇒
       ∀v0 v1.
         as = v0::v1 ⇒
         ∀v0' v1'.
           v0 = Tuple v0' v1' ⇒
           ∀v0 v1''. v1 = v0::v1'' ⇒ ∀v0'. v0 = Int v0' ⇒ v1'' = [] ⇒ 0 ≤ v0' ∧ v0' < &LENGTH v1' ⇒ Num v0' < LENGTH v1') ⇒
    clos_known_known_op_pre v as g -/
inductive clos_known_known_op_pre : closLang.op → List val_approx → spt val_approx → Prop where
  | rule1 : ∀ (v : closLang.op) (as : List val_approx) (g : spt val_approx),
        (∀ (v0 : mem_op),
            v = MemOp v0 →
              v0 = closLang.El →
                ∀ (v0 : val_approx) (v1 : List val_approx),
                  as = v0 :: v1 →
                    ∀ (v0' : Nat) (v1' : List val_approx),
                      v0 = Tuple v0' v1' →
                        ∀ (v0 : val_approx) (v1'' : List val_approx),
                          v1 = v0 :: v1'' →
                            ∀ (v0' : Int),
                              v0 = val_approx.Int v0' →
                                v1'' = [] → int_of_num 0 ≤ v0' ∧ v0' < int_of_num (LENGTH v1') → Num v0' < LENGTH v1') →
          clos_known_known_op_pre v as g

/- HOL4: (∀v1 v0. pure_alt (Var v0 v1) ⇔ T) ∧
  (∀v2 e3 e2 e1. pure_alt (If v2 e1 e2 e3) ⇔ pure_alt e1 ∧ pure_alt e2 ∧ pure_alt e3) ∧
  (∀v3 es e2. pure_alt (Let v3 es e2) ⇔ pure_alts es ∧ pure_alt e2) ∧ (∀v5 v4. pure_alt (Raise v4 v5) ⇔ F) ∧
  (∀v6 e2 e1. pure_alt (Handle v6 e1 e2) ⇔ pure_alt e1) ∧ (∀v8 v7. pure_alt (Tick v7 v8) ⇔ F) ∧
  (∀v9 v12 v11 v10. pure_alt (Call v9 v10 v11 v12) ⇔ F) ∧ (∀v16 v15 v14 v13. pure_alt (App v13 v14 v15 v16) ⇔ F) ∧
  (∀v21 v20 v19 v18 v17. pure_alt (Fn v17 v18 v19 v20 v21) ⇔ T) ∧
  (∀x v25 v24 v23 v22. pure_alt (Letrec v22 v23 v24 v25 x) ⇔ pure_alt x) ∧
  (∀v26 opn es. pure_alt (Op v26 opn es) ⇔ pure_alts es ∧ pure_op opn) ∧ (pure_alts [] ⇔ T) ∧
  ∀xs x. pure_alts (x::xs) ⇔ pure_alt x ∧ pure_alts xs -/
mutual
def pure_alt : closLang.exp → Prop
  | closLang.Var v0 v1 => True
  | closLang.If v2 e1 e2 e3 => pure_alt e1 ∧ pure_alt e2 ∧ pure_alt e3
  | closLang.Let v3 es e2 => pure_alts es ∧ pure_alt e2
  | closLang.Raise v4 v5 => False
  | closLang.Handle v6 e1 e2 => pure_alt e1
  | closLang.Tick v7 v8 => False
  | closLang.Call v9 v10 v11 v12 => False
  | closLang.App v13 v14 v15 v16 => False
  | Fn v17 v18 v19 v20 v21 => True
  | closLang.Letrec v22 v23 v24 v25 x => pure_alt x
  | closLang.Op v26 opn es => pure_alts es ∧ pure_op opn
def pure_alts : List closLang.exp → Prop
  | [] => True
  | x :: xs => pure_alt x ∧ pure_alts xs
end

/- HOL4: (∀v. (∀v0 v1 v2 v3. v = If v0 v1 v2 v3 ⇒ pure_alt_pre v1 ∧ pure_alt_pre v2 ∧ pure_alt_pre v3) ∧
       (∀v0 v1 v2. v = Let v0 v1 v2 ⇒ pure_alts_pre v1 ∧ pure_alt_pre v2) ∧
       (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ pure_alt_pre v1) ∧
       (∀v0 v1 v2 v3 v4. v = Letrec v0 v1 v2 v3 v4 ⇒ pure_alt_pre v4) ∧ (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ pure_alts_pre v2) ⇒
       pure_alt_pre v) ∧ ∀v. (∀v0 v1. v = v0::v1 ⇒ pure_alt_pre v0 ∧ pure_alts_pre v1) ⇒ pure_alts_pre v -/
mutual
inductive pure_alt_pre : closLang.exp → Prop where
  | rule1 : ∀ (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → pure_alt_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → pure_alt_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → pure_alt_pre v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp), v = closLang.Let v0 v1 v2 → pure_alts_pre v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp), v = closLang.Let v0 v1 v2 → pure_alt_pre v2) →
                  (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → pure_alt_pre v1) →
                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : List (Nat × closLang.exp))
                        (v4 : closLang.exp), v = closLang.Letrec v0 v1 v2 v3 v4 → pure_alt_pre v4) →
                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                          v = closLang.Op v0 v1 v2 → pure_alts_pre v2) →
                        pure_alt_pre v
inductive pure_alts_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → pure_alt_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → pure_alts_pre v1) → pure_alts_pre v
end

/- HOL4: ∀c fapx app_lopt app_arity.
    decide_inline_alt c fapx app_lopt app_arity =
    case fapx of
      ClosNoInline loc arity => if app_lopt = NONE ∧ app_arity = arity then inlD_Annotate loc else inlD_Nothing
    | Clos loc' arity' body body_size =>
      if app_lopt = NONE ∧ app_arity = arity' then
        if body_size < c * (1 + app_arity) ∧ ¬contains_closures [body] ∧ closed (Fn «» NONE NONE app_arity body) then
          inlD_LetInline body
        else inlD_Annotate loc'
      else inlD_Nothing
    | Tuple v15 v16 => inlD_Nothing
    | Int v17 => inlD_Nothing
    | Other => inlD_Nothing
    | Impossible => inlD_Nothing -/
def decide_inline_alt {α : Type} (c : Nat) (fapx : val_approx) (app_lopt : Option α) (app_arity : Nat) : inliningDecision :=
  match fapx with
  | .ClosNoInline loc arity => if app_lopt = none ∧ app_arity = arity then inlD_Annotate loc else inlD_Nothing
  | .Clos loc' arity' body body_size =>
    if app_lopt = none ∧ app_arity = arity' then
      if
          body_size < c * (1 + app_arity) ∧
            ¬contains_closures [body] ∧ clos_known.closed (Fn (implode []) none none app_arity body) then
        inlD_LetInline body
      else inlD_Annotate loc'
    else inlD_Nothing
  | _ => inlD_Nothing

/- HOL4: (∀vs v t inl_max inl_factor g. known_alt inl_factor inl_max (Var t v) vs g = ((Var t v,any_el v vs Other),g)) ∧
  (∀x3 x2 x1 vs t inl_max inl_factor g.
     known_alt inl_factor inl_max (If t x1 x2 x3) vs g =
     (let
        (ea1,g') = known_alt inl_factor inl_max x1 vs g;
        (ea2,g'') = known_alt inl_factor inl_max x2 vs g';
        (ea3,g'³') = known_alt inl_factor inl_max x3 vs g'';
        (e1,a1) = ea1;
        (e2,a2) = ea2;
        (e3,a3) = ea3
      in
        ((If t e1 e2 e3,merge a2 a3),g'³'))) ∧
  (∀xs x2 vs t inl_max inl_factor g.
     known_alt inl_factor inl_max (Let t xs x2) vs g =
     (let
        (ea1,g') = known_alts inl_factor inl_max xs vs g;
        (ea2,g'') = known_alt inl_factor inl_max x2 (MAP SND ea1 ++ vs) g';
        (e2,a2) = ea2
      in
        ((Let t (MAP FST ea1) e2,a2),g''))) ∧
  (∀x1 vs t inl_max inl_factor g.
     known_alt inl_factor inl_max (Raise t x1) vs g =
     (let (ea1,g') = known_alt inl_factor inl_max x1 vs g; (e1,a1) = ea1 in ((Raise t e1,Impossible),g'))) ∧
  (∀x1 vs t inl_max inl_factor g.
     known_alt inl_factor inl_max (Tick t x1) vs g =
     (let (ea1,g') = known_alt inl_factor inl_max x1 vs g; (e1,a1) = ea1 in ((Tick t e1,a1),g'))) ∧
  (∀x2 x1 vs t inl_max inl_factor g.
     known_alt inl_factor inl_max (Handle t x1 x2) vs g =
     (let
        (ea1,g') = known_alt inl_factor inl_max x1 vs g;
        (ea2,g'') = known_alt inl_factor inl_max x2 (Other::vs) g';
        (e1,a1) = ea1;
        (e2,a2) = ea2
      in
        ((Handle t e1 e2,merge a1 a2),g''))) ∧
  (∀xs vs ticks t inl_max inl_factor g dest.
     known_alt inl_factor inl_max (Call t ticks dest xs) vs g =
     (let (ea1,g') = known_alts inl_factor inl_max xs vs g in ((Call t ticks dest (MAP FST ea1),Other),g'))) ∧
  (∀xs vs t op inl_max inl_factor g.
     known_alt inl_factor inl_max (Op t op xs) vs g =
     (let
        (ea1,g') = known_alts inl_factor inl_max xs vs g;
        (a,g) = known_op op (REVERSE (MAP SND ea1)) g';
        e =
          if isGlobal op then
            case gO_destApx a of
              gO_Int i => Op t (IntOp (Const i)) (MAP FST ea1)
            | gO_NullTuple tag => Op t (BlockOp (Cons tag)) (MAP FST ea1)
            | gO_None => SmartOp t op (MAP FST ea1)
          else SmartOp t op (MAP FST ea1)
      in
        ((e,a),g))) ∧
  (∀xs x vs t loc_opt inl_max inl_factor g.
     known_alt inl_factor inl_max (App t loc_opt x xs) vs g =
     (let
        (ea2,g') = known_alts inl_factor inl_max xs vs g;
        (ea1,g'') = known_alt inl_factor inl_max x vs g';
        (e1,a1) = ea1
      in
        case decide_inline_alt inl_factor a1 loc_opt (LENGTH xs) of
          inlD_Nothing => ((App t loc_opt e1 (MAP FST ea2),Other),g'')
        | inlD_Annotate new_loc => ((App t (SOME new_loc) e1 (MAP FST ea2),Other),g'')
        | inlD_LetInline body =>
          (let
             (eabody,_0) = known_alt (inl_factor DIV 2) inl_max body (MAP SND ea2) g'';
             (ebody,abody) = eabody
           in
             if pure x then ((Let (t § 0) (MAP FST ea2) (mk_Ticks t 1 (LENGTH xs) ebody),abody),g'')
             else ((Let (t § 0) (SNOC e1 (MAP FST ea2)) (mk_Ticks t 1 (LENGTH xs) ebody),abody),g'')))) ∧
  (∀x1 ws_opt vs t num_args loc_opt inl_max inl_factor g.
     known_alt inl_factor inl_max (Fn t loc_opt ws_opt num_args x1) vs g =
     (let
        (ea1,g') = known_alt inl_factor inl_max x1 (REPLICATE num_args Other ++ vs) g;
        (body,a1) = ea1
      in
        ((Fn t loc_opt NONE num_args body,
          case loc_opt of NONE => Other | SOME loc => clos_approx inl_max loc num_args x1),g'))) ∧
  (∀x1 vs v0 t loc_opt inl_max inl_factor g fns.
     known_alt inl_factor inl_max (Letrec t loc_opt v0 fns x1) vs g =
     (let
        clos = case loc_opt of NONE => REPLICATE (LENGTH fns) Other | SOME loc => clos_gen_noinline loc 0 fns;
        new_fns = known_let_alts clos vs inl_factor inl_max g fns;
        (ea1,g') = known_alt inl_factor inl_max x1 (clos ++ vs) g;
        (e1,a1) = ea1
      in
        ((Letrec t loc_opt NONE new_fns e1,a1),g'))) ∧
  (∀vs inl_max inl_factor g. known_alts inl_factor inl_max [] vs g = ([],g)) ∧
  (∀xs x vs inl_max inl_factor g.
     known_alts inl_factor inl_max (x::xs) vs g =
     (let
        (eas1,g') = known_alt inl_factor inl_max x vs g;
        (eas2,g'') = known_alts inl_factor inl_max xs vs g'
      in
        (eas1::eas2,g''))) ∧ (∀v5 v4 v3 v2 v1. known_let_alts v1 v2 v3 v4 v5 [] = []) ∧
  ∀xs x vs num_args inl_max inl_factor g clos.
    known_let_alts clos vs inl_factor inl_max g ((num_args,x)::xs) =
    (let
       new_vs = REPLICATE num_args Other ++ clos ++ vs;
       res = known_alt inl_factor inl_max x new_vs g
     in
       (num_args,FST (FST res))::known_let_alts clos vs inl_factor inl_max g xs) -/
theorem decide_inline_alt_pos {α : Type} {c : Nat} {fapx : clos_known.val_approx} {l : Option α} {n : Nat} {body : closLang.exp}
    (h : decide_inline_alt c fapx l n = clos_known.inliningDecision.inlD_LetInline body) : 0 < c := by
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; unfold decide_inline_alt at h; split at h <;> (repeat' split at h) <;> simp_all
  · exact h0
mutual
def known_alt : Nat → Nat → closLang.exp → List val_approx → spt val_approx → (closLang.exp × val_approx) × spt val_approx
  | inl_factor, inl_max, closLang.Var t v, vs, g => ((closLang.Var t v, any_el v vs Other), g)
  | inl_factor, inl_max, closLang.If t x1 x2 x3, vs, g =>
    let (ea1, g') := known_alt inl_factor inl_max x1 vs g;
    let (ea2, g'') := known_alt inl_factor inl_max x2 vs g';
    let (ea3, g''') := known_alt inl_factor inl_max x3 vs g'';
    let (e1, _) := ea1;
    let (e2, a2) := ea2;
    let (e3, a3) := ea3;
    ((closLang.If t e1 e2 e3, clos_known.merge a2 a3), g''')
  | inl_factor, inl_max, closLang.Let t xs x2, vs, g =>
    let (ea1, g') := known_alts inl_factor inl_max xs vs g;
    let (ea2, g'') := known_alt inl_factor inl_max x2 (APPEND (MAP Prod.snd ea1) vs) g';
    let (e2, a2) := ea2;
    ((closLang.Let t (MAP Prod.fst ea1) e2, a2), g'')
  | inl_factor, inl_max, closLang.Raise t x1, vs, g =>
    let (ea1, g') := known_alt inl_factor inl_max x1 vs g;
    let (e1, _) := ea1;
    ((closLang.Raise t e1, Impossible), g')
  | inl_factor, inl_max, closLang.Tick t x1, vs, g =>
    let (ea1, g') := known_alt inl_factor inl_max x1 vs g;
    let (e1, a1) := ea1;
    ((closLang.Tick t e1, a1), g')
  | inl_factor, inl_max, closLang.Handle t x1 x2, vs, g =>
    let (ea1, g') := known_alt inl_factor inl_max x1 vs g;
    let (ea2, g'') := known_alt inl_factor inl_max x2 (Other :: vs) g';
    let (e1, a1) := ea1;
    let (e2, a2) := ea2;
    ((closLang.Handle t e1 e2, clos_known.merge a1 a2), g'')
  | inl_factor, inl_max, closLang.Call t ticks dest xs, vs, g =>
    let (ea1, g') := known_alts inl_factor inl_max xs vs g;
    ((closLang.Call t ticks dest (MAP Prod.fst ea1), Other), g')
  | inl_factor, inl_max, closLang.Op t op xs, vs, g =>
    let (ea1, g') := known_alts inl_factor inl_max xs vs g;
    let (a, g) := known_op op (REVERSE (MAP Prod.snd ea1)) g';
    let e :=
      if isGlobal op then
        match hm : gO_destApx a with
        | .gO_Int i => closLang.Op t (IntOp (Const i)) (MAP Prod.fst ea1)
        | .gO_NullTuple tag => closLang.Op t (BlockOp (closLang.Cons tag)) (MAP Prod.fst ea1)
        | .gO_None => SmartOp t op (MAP Prod.fst ea1)
      else SmartOp t op (MAP Prod.fst ea1);
    ((e, a), g)
  | inl_factor, inl_max, closLang.App t loc_opt x xs, vs, g =>
    let (ea2, g') := known_alts inl_factor inl_max xs vs g;
    let (ea1, g'') := known_alt inl_factor inl_max x vs g';
    let (e1, a1) := ea1;
    match hm : decide_inline_alt inl_factor a1 loc_opt (LENGTH xs) with
    | .inlD_Nothing => ((closLang.App t loc_opt e1 (MAP Prod.fst ea2), Other), g'')
    | .inlD_Annotate new_loc => ((closLang.App t (some new_loc) e1 (MAP Prod.fst ea2), Other), g'')
    | .inlD_LetInline body =>
      let (eabody, _) := known_alt (inl_factor / (2 : Nat)) inl_max body (MAP Prod.snd ea2) g'';
      let (ebody, abody) := eabody;
      if closLang.pure x then
        ((closLang.Let (mk_cons t 0) (MAP Prod.fst ea2) (mk_Ticks t 1 (LENGTH xs) ebody), abody), g'')
      else ((closLang.Let (mk_cons t 0) (SNOC e1 (MAP Prod.fst ea2)) (mk_Ticks t 1 (LENGTH xs) ebody), abody), g'')
  | inl_factor, inl_max, Fn t loc_opt ws_opt num_args x1, vs, g =>
    let (ea1, g') := known_alt inl_factor inl_max x1 (APPEND (REPLICATE num_args Other) vs) g;
    let (body, _) := ea1;
    ((Fn t loc_opt none num_args body,
        match hm : loc_opt with
        | none => Other
        | some loc => clos_approx inl_max loc num_args x1),
      g')
  | inl_factor, inl_max, closLang.Letrec t loc_opt v0 fns x1, vs, g =>
    let clos :=
      match hm : loc_opt with
      | none => REPLICATE (LENGTH fns) Other
      | some loc => clos_gen_noinline loc 0 fns;
    let new_fns := known_let_alts clos vs inl_factor inl_max g fns;
    let (ea1, g') := known_alt inl_factor inl_max x1 (APPEND clos vs) g;
    let (e1, a1) := ea1;
    ((closLang.Letrec t loc_opt none new_fns e1, a1), g')
  termination_by f _ x _ _ => (f, sizeOf x)
  decreasing_by all_goals first | (simp_wf; apply Prod.Lex.right; hol_decreasing) | (simp_wf; apply Prod.Lex.left; have := decide_inline_alt_pos (by assumption); omega)
def known_alts : Nat → Nat → List closLang.exp → List val_approx → spt val_approx → List (closLang.exp × val_approx) × spt val_approx
  | inl_factor, inl_max, [], vs, g => ([], g)
  | inl_factor, inl_max, x :: xs, vs, g =>
    let (eas1, g') := known_alt inl_factor inl_max x vs g;
    let (eas2, g'') := known_alts inl_factor inl_max xs vs g';
    (eas1 :: eas2, g'')
  termination_by f _ xs _ _ => (f, sizeOf xs)
  decreasing_by all_goals first | (simp_wf; apply Prod.Lex.right; hol_decreasing) | (simp_wf; apply Prod.Lex.left; have := decide_inline_alt_pos (by assumption); omega)
def known_let_alts : List val_approx → List val_approx → Nat → Nat → spt val_approx → List (Nat × closLang.exp) → List (Nat × closLang.exp)
  | v1, v2, v3, v4, v5, [] => []
  | clos, vs, inl_factor, inl_max, g, (num_args, x) :: xs =>
    let new_vs := APPEND (APPEND (REPLICATE num_args Other) clos) vs;
    let res := known_alt inl_factor inl_max x new_vs g;
    (num_args, Prod.fst (Prod.fst res)) :: known_let_alts clos vs inl_factor inl_max g xs
  termination_by _ _ f _ _ xs => (f, sizeOf xs)
  decreasing_by all_goals first | (simp_wf; apply Prod.Lex.right; hol_decreasing) | (simp_wf; apply Prod.Lex.left; have := decide_inline_alt_pos (by assumption); omega)
end

/- HOL4: ∀v n binds.
    (∀v0 v1.
       v = v0::v1 ⇒
       (dont_lift v0 ⇒ clos_op_lift_exps_pre v1 n binds) ∧
       (¬dont_lift v0 ⇒
        ∀v. v = dest_Op dest_Cons v0 ⇒
            (v = NONE ⇒ clos_op_lift_exps_pre v1 (n + 1) (binds ++ [v0])) ∧
            ∀v0.
              v = SOME v0 ⇒
              ∀v0' v1'.
                v0 = (v0',v1') ⇒
                clos_op_lift_exps_pre v1' n binds ∧
                ∀v. v = lift_exps v1' n binds ⇒
                    ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ clos_op_lift_exps_pre v1 v0 v1'')) ⇒
    clos_op_lift_exps_pre v n binds -/
inductive clos_op_lift_exps_pre : List closLang.exp → Nat → List closLang.exp → Prop where
  | rule1 : ∀ (v : List closLang.exp) (n : Nat) (binds : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → dont_lift v0 → clos_op_lift_exps_pre v1 n binds) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 →
                ¬dont_lift v0 →
                  ∀ (v : Option (Nat × List closLang.exp)),
                    v = dest_Op clos_op.dest_Cons v0 →
                      v = none → clos_op_lift_exps_pre v1 (n + (1 : Nat)) (APPEND binds [v0])) →
            (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
                v = v0 :: v1 →
                  ¬dont_lift v0 →
                    ∀ (v : Option (Nat × List closLang.exp)),
                      v = dest_Op clos_op.dest_Cons v0 →
                        ∀ (v0 : Nat × List closLang.exp),
                          v = some v0 →
                            ∀ (v0' : Nat) (v1' : List closLang.exp), v0 = (v0', v1') → clos_op_lift_exps_pre v1' n binds) →
              (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
                  v = v0 :: v1 →
                    ¬dont_lift v0 →
                      ∀ (v : Option (Nat × List closLang.exp)),
                        v = dest_Op clos_op.dest_Cons v0 →
                          ∀ (v0 : Nat × List closLang.exp),
                            v = some v0 →
                              ∀ (v0' : Nat) (v1' : List closLang.exp),
                                v0 = (v0', v1') →
                                  ∀ (v : List closLang.exp × Nat × List closLang.exp),
                                    v = lift_exps v1' n binds →
                                      ∀ (v0 : List closLang.exp) (v1' : Nat × List closLang.exp),
                                        v = (v0, v1') →
                                          ∀ (v0 : Nat) (v1'' : List closLang.exp),
                                            v1' = (v0, v1'') → clos_op_lift_exps_pre v1 v0 v1'') →
                clos_op_lift_exps_pre v n binds

/- HOL4: (∀y x ck.
     eq_pure_list_alt (SUC ck) [(x,y)] =
     case eq_direct x y of
       NONE =>
         (case (dest_Op dest_Cons x,dest_Op dest_Cons y) of
            (NONE,NONE) => List [Op None (BlockOp Equal) [x; y]]
          | (NONE,SOME v3) => eq_pure_list_alt ck [(y,x)]
          | (SOME (t1,xs),NONE) =>
            Append (List [Op None (BlockOp (TagLenEq t1 (LENGTH xs))) [y]])
              (eq_pure_list_alt ck (MAPi (λi x. (x,Op None (BlockOp (ElemAt i)) [y])) (REVERSE xs)))
          | (SOME (t1,xs),SOME (t2,ys)) =>
            if t1 ≠ t2 ∨ LENGTH xs ≠ LENGTH ys then List [MakeBool F]
            else eq_pure_list_alt ck (ZIP (REVERSE xs,REVERSE ys)))
     | SOME z => List [z]) ∧
  (∀xy v14 v13 ck.
     eq_pure_list_alt (SUC ck) (xy::v13::v14) = Append (eq_pure_list_alt ck [xy]) (eq_pure_list_alt ck (v13::v14))) ∧
  (∀v0. eq_pure_list_alt v0 [] = Nil) ∧ ∀v7 v6. eq_pure_list_alt 0 (v6::v7) = Nil -/
def eq_pure_list_alt : Nat → List (closLang.exp × closLang.exp) → app_list closLang.exp
  | Nat.succ ck, [(x, y)] =>
    match eq_direct x y with
    | none =>
      (match (dest_Op clos_op.dest_Cons x, dest_Op clos_op.dest_Cons y) with
      | (v, v1) =>
        match v with
        | none =>
          (match v1 with
          | none => app_list.List [closLang.Op None (BlockOp closLang.Equal) [x, y]]
          | some _ => eq_pure_list_alt ck [(y, x)])
        | some v2 =>
          match v2 with
          | (t1, xs) =>
            match v1 with
            | none =>
              app_list.Append (app_list.List [closLang.Op None (BlockOp (closLang.TagLenEq t1 (LENGTH xs))) [y]])
                (eq_pure_list_alt ck (MAPi (fun i x => (x, closLang.Op None (BlockOp (ElemAt i)) [y])) (REVERSE xs)))
            | some v8 =>
              match v8 with
              | (t2, ys) =>
                if ¬t1 = t2 ∨ ¬LENGTH xs = LENGTH ys then app_list.List [MakeBool False]
                else eq_pure_list_alt ck (ZIP (REVERSE xs, REVERSE ys)))
    | some z => app_list.List [z]
  | Nat.succ ck, xy :: v13 :: v14 =>
    app_list.Append (eq_pure_list_alt ck [xy]) (eq_pure_list_alt ck (v13 :: v14))
  | v0, [] => app_list.Nil
  | 0, v6 :: v7 => app_list.Nil

/- HOL4: ∀v0 v.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀n. v0 = SUC n ⇒
             ∀v0 v1'.
               v1 = v0::v1' ⇒
               ∀v0' v1''.
                 v0 = (v0',v1'') ⇒
                 (v1' = [] ⇒
                  ∀v'.
                    v' = eq_direct v0' v1'' ⇒
                    v' = NONE ⇒
                    ∀v'.
                      v' = (dest_Op dest_Cons v0',dest_Op dest_Cons v1'') ⇒
                      ∀v0'' v1.
                        v' = (v0'',v1) ⇒
                        (v0'' = NONE ⇒ ∀v0''. v1 = SOME v0'' ⇒ eq_pure_list_alt_pre n [(v1'',v0')]) ∧
                        ∀v0.
                          v0'' = SOME v0 ⇒
                          ∀v0' v1'³'.
                            v0 = (v0',v1'³') ⇒
                            (v1 = NONE ⇒
                             eq_pure_list_alt_pre n
                               (list_mapi 0 (λv15 v16. (v16,Op None (BlockOp (ElemAt v15)) [v1''])) (REVERSE v1'³'))) ∧
                            ∀v0''.
                              v1 = SOME v0'' ⇒
                              ∀v0'³' v1.
                                v0'' = (v0'³',v1) ⇒
                                v0' = v0'³' ∧ LENGTH v1'³' = LENGTH v1 ⇒
                                eq_pure_list_alt_pre n (ZIP (REVERSE v1'³',REVERSE v1))) ∧
                 ∀v0'' v1'³'.
                   v1' = v0''::v1'³' ⇒ eq_pure_list_alt_pre n [(v0',v1'')] ∧ eq_pure_list_alt_pre n (v0''::v1'³')) ⇒
    eq_pure_list_alt_pre v0 v -/
inductive eq_pure_list_alt_pre : Nat → List (closLang.exp × closLang.exp) → Prop where
  | rule1 : ∀ (v0 : Nat) (v : List (closLang.exp × closLang.exp)),
        (∀ (v' : Nat × List (closLang.exp × closLang.exp)),
            v' = (v0, v) →
              ∀ (v0 : Nat) (v1 : List (closLang.exp × closLang.exp)),
                v' = (v0, v1) →
                  ∀ (n : Nat),
                    v0 = Nat.succ n →
                      ∀ (v0 : closLang.exp × closLang.exp) (v1' : List (closLang.exp × closLang.exp)),
                        v1 = v0 :: v1' →
                          ∀ (v0' v1'' : closLang.exp),
                            v0 = (v0', v1'') →
                              v1' = [] →
                                ∀ (v' : Option closLang.exp),
                                  v' = eq_direct v0' v1'' →
                                    v' = none →
                                      ∀ (v' : Option (Nat × List closLang.exp) × Option (Nat × List closLang.exp)),
                                        v' = (dest_Op clos_op.dest_Cons v0', dest_Op clos_op.dest_Cons v1'') →
                                          ∀ (v0'' v1 : Option (Nat × List closLang.exp)),
                                            v' = (v0'', v1) →
                                              v0'' = none →
                                                ∀ (v0'' : Nat × List closLang.exp),
                                                  v1 = some v0'' → eq_pure_list_alt_pre n [(v1'', v0')]) →
          (∀ (v' : Nat × List (closLang.exp × closLang.exp)),
              v' = (v0, v) →
                ∀ (v0 : Nat) (v1 : List (closLang.exp × closLang.exp)),
                  v' = (v0, v1) →
                    ∀ (n : Nat),
                      v0 = Nat.succ n →
                        ∀ (v0 : closLang.exp × closLang.exp) (v1' : List (closLang.exp × closLang.exp)),
                          v1 = v0 :: v1' →
                            ∀ (v0' v1'' : closLang.exp),
                              v0 = (v0', v1'') →
                                v1' = [] →
                                  ∀ (v' : Option closLang.exp),
                                    v' = eq_direct v0' v1'' →
                                      v' = none →
                                        ∀ (v' : Option (Nat × List closLang.exp) × Option (Nat × List closLang.exp)),
                                          v' = (dest_Op clos_op.dest_Cons v0', dest_Op clos_op.dest_Cons v1'') →
                                            ∀ (v0'' v1 : Option (Nat × List closLang.exp)),
                                              v' = (v0'', v1) →
                                                ∀ (v0 : Nat × List closLang.exp),
                                                  v0'' = some v0 →
                                                    ∀ (v0' : Nat) (v1''' : List closLang.exp),
                                                      v0 = (v0', v1''') →
                                                        v1 = none →
                                                          eq_pure_list_alt_pre n
                                                            (list_mapi 0
                                                              (fun v15 v16 =>
                                                                (v16, closLang.Op None (BlockOp (ElemAt v15)) [v1'']))
                                                              (REVERSE v1'''))) →
            (∀ (v' : Nat × List (closLang.exp × closLang.exp)),
                v' = (v0, v) →
                  ∀ (v0 : Nat) (v1 : List (closLang.exp × closLang.exp)),
                    v' = (v0, v1) →
                      ∀ (n : Nat),
                        v0 = Nat.succ n →
                          ∀ (v0 : closLang.exp × closLang.exp) (v1' : List (closLang.exp × closLang.exp)),
                            v1 = v0 :: v1' →
                              ∀ (v0' v1'' : closLang.exp),
                                v0 = (v0', v1'') →
                                  v1' = [] →
                                    ∀ (v' : Option closLang.exp),
                                      v' = eq_direct v0' v1'' →
                                        v' = none →
                                          ∀ (v' : Option (Nat × List closLang.exp) × Option (Nat × List closLang.exp)),
                                            v' = (dest_Op clos_op.dest_Cons v0', dest_Op clos_op.dest_Cons v1'') →
                                              ∀ (v0'' v1 : Option (Nat × List closLang.exp)),
                                                v' = (v0'', v1) →
                                                  ∀ (v0 : Nat × List closLang.exp),
                                                    v0'' = some v0 →
                                                      ∀ (v0' : Nat) (v1''' : List closLang.exp),
                                                        v0 = (v0', v1''') →
                                                          ∀ (v0'' : Nat × List closLang.exp),
                                                            v1 = some v0'' →
                                                              ∀ (v0''' : Nat) (v1 : List closLang.exp),
                                                                v0'' = (v0''', v1) →
                                                                  v0' = v0''' ∧ LENGTH v1''' = LENGTH v1 →
                                                                    eq_pure_list_alt_pre n
                                                                      (ZIP (REVERSE v1''', REVERSE v1))) →
              (∀ (v' : Nat × List (closLang.exp × closLang.exp)),
                  v' = (v0, v) →
                    ∀ (v0 : Nat) (v1 : List (closLang.exp × closLang.exp)),
                      v' = (v0, v1) →
                        ∀ (n : Nat),
                          v0 = Nat.succ n →
                            ∀ (v0 : closLang.exp × closLang.exp) (v1' : List (closLang.exp × closLang.exp)),
                              v1 = v0 :: v1' →
                                ∀ (v0' v1'' : closLang.exp),
                                  v0 = (v0', v1'') →
                                    ∀ (v0'' : closLang.exp × closLang.exp) (v1''' : List (closLang.exp × closLang.exp)),
                                      v1' = v0'' :: v1''' → eq_pure_list_alt_pre n [(v0', v1'')]) →
                (∀ (v' : Nat × List (closLang.exp × closLang.exp)),
                    v' = (v0, v) →
                      ∀ (v0 : Nat) (v1 : List (closLang.exp × closLang.exp)),
                        v' = (v0, v1) →
                          ∀ (n : Nat),
                            v0 = Nat.succ n →
                              ∀ (v0 : closLang.exp × closLang.exp) (v1' : List (closLang.exp × closLang.exp)),
                                v1 = v0 :: v1' →
                                  ∀ (v0' v1'' : closLang.exp),
                                    v0 = (v0', v1'') →
                                      ∀ (v0'' : closLang.exp × closLang.exp) (v1''' : List (closLang.exp × closLang.exp)),
                                        v1' = v0'' :: v1''' → eq_pure_list_alt_pre n (v0'' :: v1''')) →
                  eq_pure_list_alt_pre v0 v

/- HOL4: (∀x. cons_measure_alt x = case dest_Op dest_Cons x of NONE => 0 | SOME (v1,xs) => cons_measures_alt xs + LENGTH xs + 1) ∧
  cons_measures_alt [] = 0 ∧ ∀xs x. cons_measures_alt (x::xs) = cons_measure_alt x + cons_measures_alt xs -/
theorem dest_Op_sizeOf {α : Type} (f : closLang.op → Option α) (x : closLang.exp) (v : α × List closLang.exp)
    (h : clos_op.dest_Op f x = some v) : sizeOf v.2 < sizeOf x := by
  cases x <;> simp [clos_op.dest_Op] at h
  obtain ⟨a, _, h⟩ := h
  subst h; simp; omega
mutual
def cons_measure_alt : closLang.exp → Nat
  | x =>
    match hm : dest_Op clos_op.dest_Cons x with
    | none => 0
    | some v =>
      match hm : v with
      | (_, xs) => cons_measures_alt xs + LENGTH xs + (1 : Nat)
  termination_by x => sizeOf x
  decreasing_by
    subst_vars
    exact dest_Op_sizeOf _ _ _ (by assumption)
def cons_measures_alt : List closLang.exp → Nat
  | [] => 0
  | x :: xs => cons_measure_alt x + cons_measures_alt xs
  termination_by l => sizeOf l
  decreasing_by all_goals (simp_wf; omega)
end

/- HOL4: (∀x. (∀v. v = dest_Op dest_Cons x ⇒ ∀v0. v = SOME v0 ⇒ ∀v0' v1. v0 = (v0',v1) ⇒ cons_measures_alt_pre v1) ⇒
       cons_measure_alt_pre x) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ cons_measure_alt_pre v0 ∧ cons_measures_alt_pre v1) ⇒ cons_measures_alt_pre v -/
mutual
inductive cons_measure_alt_pre : closLang.exp → Prop where
  | rule1 : ∀ (x : closLang.exp),
        (∀ (v : Option (Nat × List closLang.exp)),
            v = dest_Op clos_op.dest_Cons x →
              ∀ (v0 : Nat × List closLang.exp),
                v = some v0 → ∀ (v0' : Nat) (v1 : List closLang.exp), v0 = (v0', v1) → cons_measures_alt_pre v1) →
          cons_measure_alt_pre x
inductive cons_measures_alt_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → cons_measure_alt_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → cons_measures_alt_pre v1) →
            cons_measures_alt_pre v
end

/- HOL4: (∀inl_factor inl_max v vs g.
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        known_alt_pre inl_factor inl_max v1 vs g ∧
        ∀v. v = known_alt inl_factor inl_max v1 vs g ⇒
            ∀v0 v1.
              v = (v0,v1) ⇒
              known_alt_pre inl_factor inl_max v2 vs v1 ∧
              ∀v. v = known_alt inl_factor inl_max v2 vs v1 ⇒
                  ∀v0' v1. v = (v0',v1) ⇒ known_alt_pre inl_factor inl_max v3 vs v1) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        known_alts_pre inl_factor inl_max v1 vs g ∧
        ∀v. v = known_alts inl_factor inl_max v1 vs g ⇒
            ∀v0 v1. v = (v0,v1) ⇒ known_alt_pre inl_factor inl_max v2 (MAP SND v0 ++ vs) v1) ∧
     (∀v0 v1. v = Raise v0 v1 ⇒ known_alt_pre inl_factor inl_max v1 vs g) ∧
     (∀v0 v1 v2.
        v = Handle v0 v1 v2 ⇒
        known_alt_pre inl_factor inl_max v1 vs g ∧
        ∀v. v = known_alt inl_factor inl_max v1 vs g ⇒
            ∀v0 v1. v = (v0,v1) ⇒ known_alt_pre inl_factor inl_max v2 (Other::vs) v1) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ known_alt_pre inl_factor inl_max v1 vs g) ∧
     (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ known_alts_pre inl_factor inl_max v3 vs g) ∧
     (∀v0 v1 v2 v3.
        v = App v0 v1 v2 v3 ⇒
        known_alts_pre inl_factor inl_max v3 vs g ∧
        ∀v. v = known_alts inl_factor inl_max v3 vs g ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              known_alt_pre inl_factor inl_max v2 vs v1' ∧
              ∀v. v = known_alt inl_factor inl_max v2 vs v1' ⇒
                  ∀v0' v1'.
                    v = (v0',v1') ⇒
                    ∀v. v = v0' ⇒
                        ∀v0' v1''.
                          v = (v0',v1'') ⇒
                          ∀v. v = decide_inline_alt inl_factor v1'' v1 (LENGTH v3) ⇒
                              ∀v0'.
                                v = inlD_LetInline v0' ⇒ known_alt_pre (inl_factor DIV 2) inl_max v0' (MAP SND v0) v1') ∧
     (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ known_alt_pre inl_factor inl_max v4 (REPLICATE v3 Other ++ vs) g) ∧
     (∀v0 v1 v2 v3 v4.
        v = Letrec v0 v1 v2 v3 v4 ⇒
        ∀v. v = (case v1 of NONE => REPLICATE (LENGTH v3) Other | SOME v5 => clos_gen_noinline v5 0 v3) ⇒
            known_let_alts_pre v vs inl_factor inl_max g v3 ∧
            ∀v'. v' = known_let_alts v vs inl_factor inl_max g v3 ⇒ known_alt_pre inl_factor inl_max v4 (v ++ vs) g) ∧
     (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ known_alts_pre inl_factor inl_max v2 vs g) ⇒
     known_alt_pre inl_factor inl_max v vs g) ∧
  (∀inl_factor inl_max v vs g.
     (∀v0 v1.
        v = v0::v1 ⇒
        known_alt_pre inl_factor inl_max v0 vs g ∧
        ∀v. v = known_alt inl_factor inl_max v0 vs g ⇒
            ∀v0 v1'. v = (v0,v1') ⇒ known_alts_pre inl_factor inl_max v1 vs v1') ⇒
     known_alts_pre inl_factor inl_max v vs g) ∧
  ∀v1 v2 v3 v4 v5 v.
    (∀v0 v1'.
       v = v0::v1' ⇒
       ∀v0' v1''.
         v0 = (v0',v1'') ⇒
         ∀v. v = REPLICATE v0' Other ++ v1 ++ v2 ⇒
             known_alt_pre v3 v4 v1'' v v5 ∧ ∀v'. v' = known_alt v3 v4 v1'' v v5 ⇒ known_let_alts_pre v1 v2 v3 v4 v5 v1') ⇒
    known_let_alts_pre v1 v2 v3 v4 v5 v -/
mutual
inductive known_alt_pre : Nat → Nat → closLang.exp → List val_approx → spt val_approx → Prop where
  | rule1 : ∀ (inl_factor inl_max : Nat) (v : closLang.exp) (vs : List val_approx) (g : spt val_approx),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → known_alt_pre inl_factor inl_max v1 vs g) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 →
                ∀ (v : (closLang.exp × val_approx) × spt val_approx),
                  v = known_alt inl_factor inl_max v1 vs g →
                    ∀ (v0 : closLang.exp × val_approx) (v1 : spt val_approx),
                      v = (v0, v1) → known_alt_pre inl_factor inl_max v2 vs v1) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ∀ (v : (closLang.exp × val_approx) × spt val_approx),
                    v = known_alt inl_factor inl_max v1 vs g →
                      ∀ (v0 : closLang.exp × val_approx) (v1 : spt val_approx),
                        v = (v0, v1) →
                          ∀ (v : (closLang.exp × val_approx) × spt val_approx),
                            v = known_alt inl_factor inl_max v2 vs v1 →
                              ∀ (v0' : closLang.exp × val_approx) (v1 : spt val_approx),
                                v = (v0', v1) → known_alt_pre inl_factor inl_max v3 vs v1) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → known_alts_pre inl_factor inl_max v1 vs g) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : List (closLang.exp × val_approx) × spt val_approx),
                        v = known_alts inl_factor inl_max v1 vs g →
                          ∀ (v0 : List (closLang.exp × val_approx)) (v1 : spt val_approx),
                            v = (v0, v1) → known_alt_pre inl_factor inl_max v2 (APPEND (MAP Prod.snd v0) vs) v1) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → known_alt_pre inl_factor inl_max v1 vs g) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → known_alt_pre inl_factor inl_max v1 vs g) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 →
                            ∀ (v : (closLang.exp × val_approx) × spt val_approx),
                              v = known_alt inl_factor inl_max v1 vs g →
                                ∀ (v0 : closLang.exp × val_approx) (v1 : spt val_approx),
                                  v = (v0, v1) → known_alt_pre inl_factor inl_max v2 (Other :: vs) v1) →
                        (∀ (v0 : tra) (v1 : closLang.exp),
                            v = closLang.Tick v0 v1 → known_alt_pre inl_factor inl_max v1 vs g) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → known_alts_pre inl_factor inl_max v3 vs g) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → known_alts_pre inl_factor inl_max v3 vs g) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ∀ (v : List (closLang.exp × val_approx) × spt val_approx),
                                      v = known_alts inl_factor inl_max v3 vs g →
                                        ∀ (v0 : List (closLang.exp × val_approx)) (v1' : spt val_approx),
                                          v = (v0, v1') → known_alt_pre inl_factor inl_max v2 vs v1') →
                                (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                    v = closLang.App v0 v1 v2 v3 →
                                      ∀ (v : List (closLang.exp × val_approx) × spt val_approx),
                                        v = known_alts inl_factor inl_max v3 vs g →
                                          ∀ (v0 : List (closLang.exp × val_approx)) (v1' : spt val_approx),
                                            v = (v0, v1') →
                                              ∀ (v : (closLang.exp × val_approx) × spt val_approx),
                                                v = known_alt inl_factor inl_max v2 vs v1' →
                                                  ∀ (v0' : closLang.exp × val_approx) (v1' : spt val_approx),
                                                    v = (v0', v1') →
                                                      ∀ (v : closLang.exp × val_approx),
                                                        v = v0' →
                                                          ∀ (v0' : closLang.exp) (v1'' : val_approx),
                                                            v = (v0', v1'') →
                                                              ∀ (v : inliningDecision),
                                                                v = decide_inline_alt inl_factor v1'' v1 (LENGTH v3) →
                                                                  ∀ (v0' : closLang.exp),
                                                                    v = inlD_LetInline v0' →
                                                                      known_alt_pre (inl_factor / (2 : Nat)) inl_max v0'
                                                                        (MAP Prod.snd v0) v1') →
                                  (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                      (v4 : closLang.exp),
                                      v = Fn v0 v1 v2 v3 v4 →
                                        known_alt_pre inl_factor inl_max v4 (APPEND (REPLICATE v3 Other) vs) g) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : List val_approx),
                                            (v =
                                                match v1 with
                                                | none => REPLICATE (LENGTH v3) Other
                                                | some v5 => clos_gen_noinline v5 0 v3) →
                                              known_let_alts_pre v vs inl_factor inl_max g v3) →
                                      (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                          (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                          v = closLang.Letrec v0 v1 v2 v3 v4 →
                                            ∀ (v : List val_approx),
                                              (v =
                                                  match v1 with
                                                  | none => REPLICATE (LENGTH v3) Other
                                                  | some v5 => clos_gen_noinline v5 0 v3) →
                                                ∀ (v' : List (Nat × closLang.exp)),
                                                  v' = known_let_alts v vs inl_factor inl_max g v3 →
                                                    known_alt_pre inl_factor inl_max v4 (APPEND v vs) g) →
                                        (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                            v = closLang.Op v0 v1 v2 → known_alts_pre inl_factor inl_max v2 vs g) →
                                          known_alt_pre inl_factor inl_max v vs g
inductive known_alts_pre : Nat → Nat → List closLang.exp → List val_approx → spt val_approx → Prop where
  | rule2 : ∀ (inl_factor inl_max : Nat) (v : List closLang.exp) (vs : List val_approx) (g : spt val_approx),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → known_alt_pre inl_factor inl_max v0 vs g) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 →
                ∀ (v : (closLang.exp × val_approx) × spt val_approx),
                  v = known_alt inl_factor inl_max v0 vs g →
                    ∀ (v0 : closLang.exp × val_approx) (v1' : spt val_approx),
                      v = (v0, v1') → known_alts_pre inl_factor inl_max v1 vs v1') →
            known_alts_pre inl_factor inl_max v vs g
inductive known_let_alts_pre : List val_approx → List val_approx → Nat → Nat → spt val_approx → List (Nat × closLang.exp) → Prop where
  | rule3 : ∀ (v1 v2 : List val_approx) (v3 v4 : Nat) (v5 : spt val_approx) (v : List (Nat × closLang.exp)),
        (∀ (v0 : Nat × closLang.exp) (v1' : List (Nat × closLang.exp)),
            v = v0 :: v1' →
              ∀ (v0' : Nat) (v1'' : closLang.exp),
                v0 = (v0', v1'') →
                  ∀ (v : List val_approx),
                    v = APPEND (APPEND (REPLICATE v0' Other) v1) v2 → known_alt_pre v3 v4 v1'' v v5) →
          (∀ (v0 : Nat × closLang.exp) (v1' : List (Nat × closLang.exp)),
              v = v0 :: v1' →
                ∀ (v0' : Nat) (v1'' : closLang.exp),
                  v0 = (v0', v1'') →
                    ∀ (v : List val_approx),
                      v = APPEND (APPEND (REPLICATE v0' Other) v1) v2 →
                        ∀ (v' : (closLang.exp × val_approx) × spt val_approx),
                          v' = known_alt v3 v4 v1'' v v5 → known_let_alts_pre v1 v2 v3 v4 v5 v1') →
            known_let_alts_pre v1 v2 v3 v4 v5 v
end

/- HOL4: (∀fvs v.
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        clos_fvs_remove_fvs_sing_pre fvs v1 ∧ clos_fvs_remove_fvs_sing_pre fvs v2 ∧ clos_fvs_remove_fvs_sing_pre fvs v3) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        clos_fvs_remove_fvs_list_pre fvs v1 ∧
        ∀v. v = remove_fvs_list fvs v1 ⇒ ∀v'. v' = LENGTH v ⇒ clos_fvs_remove_fvs_sing_pre (fvs + v') v2) ∧
     (∀v0 v1. v = Raise v0 v1 ⇒ clos_fvs_remove_fvs_sing_pre fvs v1) ∧
     (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ clos_fvs_remove_fvs_sing_pre fvs v1 ∧ clos_fvs_remove_fvs_sing_pre (fvs + 1) v2) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ clos_fvs_remove_fvs_sing_pre fvs v1) ∧
     (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_fvs_remove_fvs_list_pre fvs v3) ∧
     (∀v0 v1 v2 v3. v = App v0 v1 v2 v3 ⇒ clos_fvs_remove_fvs_sing_pre fvs v2 ∧ clos_fvs_remove_fvs_list_pre fvs v3) ∧
     (∀v0 v1 v2 v3 v4.
        v = Fn v0 v1 v2 v3 v4 ⇒
        ∀v. v = (case v2 of NONE => fvs | SOME v5 => LENGTH v5) ⇒ clos_fvs_remove_fvs_sing_pre (v3 + v) v4) ∧
     (∀v0 v1 v2 v3 v4.
        v = Letrec v0 v1 v2 v3 v4 ⇒
        ∀v. v = LENGTH v3 ⇒
            ∀v'.
              v' = (case v2 of NONE => fvs | SOME v6 => LENGTH v6) ⇒
              clos_fvs_remove_fvs_let_pre v v' v3 ∧
              ∀v''. v'' = remove_fvs_let v v' v3 ⇒ clos_fvs_remove_fvs_sing_pre (v + fvs) v4) ∧
     (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_fvs_remove_fvs_list_pre fvs v2) ⇒
     clos_fvs_remove_fvs_sing_pre fvs v) ∧
  (∀fvs v.
     (∀v0 v1. v = v0::v1 ⇒ clos_fvs_remove_fvs_sing_pre fvs v0 ∧ clos_fvs_remove_fvs_list_pre fvs v1) ⇒
     clos_fvs_remove_fvs_list_pre fvs v) ∧
  ∀m fvs v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒ clos_fvs_remove_fvs_sing_pre (v0' + m + fvs) v1' ∧ clos_fvs_remove_fvs_let_pre m fvs v1) ⇒
    clos_fvs_remove_fvs_let_pre m fvs v -/
mutual
inductive clos_fvs_remove_fvs_sing_pre : Nat → closLang.exp → Prop where
  | rule1 : ∀ (fvs : Nat) (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_fvs_remove_fvs_sing_pre fvs v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_fvs_remove_fvs_sing_pre fvs v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_fvs_remove_fvs_sing_pre fvs v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → clos_fvs_remove_fvs_list_pre fvs v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : List closLang.exp),
                        v = remove_fvs_list fvs v1 →
                          ∀ (v' : Nat), v' = LENGTH v → clos_fvs_remove_fvs_sing_pre (fvs + v') v2) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → clos_fvs_remove_fvs_sing_pre fvs v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → clos_fvs_remove_fvs_sing_pre fvs v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 → clos_fvs_remove_fvs_sing_pre (fvs + (1 : Nat)) v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → clos_fvs_remove_fvs_sing_pre fvs v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_fvs_remove_fvs_list_pre fvs v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → clos_fvs_remove_fvs_sing_pre fvs v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 → clos_fvs_remove_fvs_list_pre fvs v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp),
                                    v = Fn v0 v1 v2 v3 v4 →
                                      ∀ (v : Nat),
                                        (v =
                                            match v2 with
                                            | none => fvs
                                            | some v5 => LENGTH v5) →
                                          clos_fvs_remove_fvs_sing_pre (v3 + v) v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        ∀ (v : Nat),
                                          v = LENGTH v3 →
                                            ∀ (v' : Nat),
                                              (v' =
                                                  match v2 with
                                                  | none => fvs
                                                  | some v6 => LENGTH v6) →
                                                clos_fvs_remove_fvs_let_pre v v' v3) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : Nat),
                                            v = LENGTH v3 →
                                              ∀ (v' : Nat),
                                                (v' =
                                                    match v2 with
                                                    | none => fvs
                                                    | some v6 => LENGTH v6) →
                                                  ∀ (v'' : List (Nat × closLang.exp)),
                                                    v'' = remove_fvs_let v v' v3 →
                                                      clos_fvs_remove_fvs_sing_pre (v + fvs) v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → clos_fvs_remove_fvs_list_pre fvs v2) →
                                        clos_fvs_remove_fvs_sing_pre fvs v
inductive clos_fvs_remove_fvs_list_pre : Nat → List closLang.exp → Prop where
  | rule2 : ∀ (fvs : Nat) (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_fvs_remove_fvs_sing_pre fvs v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_fvs_remove_fvs_list_pre fvs v1) →
            clos_fvs_remove_fvs_list_pre fvs v
inductive clos_fvs_remove_fvs_let_pre : Nat → Nat → List (Nat × closLang.exp) → Prop where
  | rule3 : ∀ (m fvs : Nat) (v : List (Nat × closLang.exp)),
        (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → clos_fvs_remove_fvs_sing_pre (v0' + m + fvs) v1') →
          (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
              v = v0 :: v1 → ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → clos_fvs_remove_fvs_let_pre m fvs v1) →
            clos_fvs_remove_fvs_let_pre m fvs v
end

/- HOL4: (∀v. (∀v0 v1 v2 v3.
          v = If v0 v1 v2 v3 ⇒
          clos_ticks_remove_ticks_sing_pre v1 ∧ clos_ticks_remove_ticks_sing_pre v2 ∧
          clos_ticks_remove_ticks_sing_pre v3) ∧
       (∀v0 v1 v2. v = Let v0 v1 v2 ⇒ clos_ticks_remove_ticks_list_pre v1 ∧ clos_ticks_remove_ticks_sing_pre v2) ∧
       (∀v0 v1. v = Raise v0 v1 ⇒ clos_ticks_remove_ticks_sing_pre v1) ∧
       (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ clos_ticks_remove_ticks_sing_pre v1 ∧ clos_ticks_remove_ticks_sing_pre v2) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ clos_ticks_remove_ticks_sing_pre v1) ∧
       (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_ticks_remove_ticks_list_pre v3) ∧
       (∀v0 v1 v2 v3. v = App v0 v1 v2 v3 ⇒ clos_ticks_remove_ticks_sing_pre v2 ∧ clos_ticks_remove_ticks_list_pre v3) ∧
       (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ clos_ticks_remove_ticks_sing_pre v4) ∧
       (∀v0 v1 v2 v3 v4.
          v = Letrec v0 v1 v2 v3 v4 ⇒
          clos_ticks_remove_ticks_let_pre v3 ∧ ∀v. v = remove_ticks_let v3 ⇒ clos_ticks_remove_ticks_sing_pre v4) ∧
       (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_ticks_remove_ticks_list_pre v2) ⇒
       clos_ticks_remove_ticks_sing_pre v) ∧
  (∀v. (∀v0 v1. v = v0::v1 ⇒ clos_ticks_remove_ticks_sing_pre v0 ∧ clos_ticks_remove_ticks_list_pre v1) ⇒
       clos_ticks_remove_ticks_list_pre v) ∧
  ∀v. (∀v0 v1.
         v = v0::v1 ⇒
         ∀v0' v1'. v0 = (v0',v1') ⇒ clos_ticks_remove_ticks_sing_pre v1' ∧ clos_ticks_remove_ticks_let_pre v1) ⇒
      clos_ticks_remove_ticks_let_pre v -/
mutual
inductive clos_ticks_remove_ticks_sing_pre : closLang.exp → Prop where
  | rule1 : ∀ (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_ticks_remove_ticks_sing_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_ticks_remove_ticks_sing_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_ticks_remove_ticks_sing_pre v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → clos_ticks_remove_ticks_list_pre v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 → clos_ticks_remove_ticks_sing_pre v2) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → clos_ticks_remove_ticks_sing_pre v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → clos_ticks_remove_ticks_sing_pre v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 → clos_ticks_remove_ticks_sing_pre v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → clos_ticks_remove_ticks_sing_pre v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_ticks_remove_ticks_list_pre v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → clos_ticks_remove_ticks_sing_pre v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 → clos_ticks_remove_ticks_list_pre v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → clos_ticks_remove_ticks_sing_pre v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 → clos_ticks_remove_ticks_let_pre v3) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : List (Nat × closLang.exp)),
                                            v = remove_ticks_let v3 → clos_ticks_remove_ticks_sing_pre v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → clos_ticks_remove_ticks_list_pre v2) →
                                        clos_ticks_remove_ticks_sing_pre v
inductive clos_ticks_remove_ticks_list_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_ticks_remove_ticks_sing_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_ticks_remove_ticks_list_pre v1) →
            clos_ticks_remove_ticks_list_pre v
inductive clos_ticks_remove_ticks_let_pre : List (Nat × closLang.exp) → Prop where
  | rule3 : ∀ (v : List (Nat × closLang.exp)),
        (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
            v = v0 :: v1 → ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → clos_ticks_remove_ticks_sing_pre v1') →
          (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
              v = v0 :: v1 → ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → clos_ticks_remove_ticks_let_pre v1) →
            clos_ticks_remove_ticks_let_pre v
end

/- HOL4: (∀v. (∀v0 v1 v2 v3.
          v = If v0 v1 v2 v3 ⇒
          clos_letop_let_op_sing_pre v1 ∧ clos_letop_let_op_sing_pre v2 ∧ clos_letop_let_op_sing_pre v3) ∧
       (∀v0 v1 v2.
          v = Let v0 v1 v2 ⇒ clos_letop_let_op_list_pre v1 ∧ ∀v. v = let_op_list v1 ⇒ clos_letop_let_op_sing_pre v2) ∧
       (∀v0 v1. v = Raise v0 v1 ⇒ clos_letop_let_op_sing_pre v1) ∧
       (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ clos_letop_let_op_sing_pre v1 ∧ clos_letop_let_op_sing_pre v2) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ clos_letop_let_op_sing_pre v1) ∧
       (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_letop_let_op_list_pre v3) ∧
       (∀v0 v1 v2 v3. v = App v0 v1 v2 v3 ⇒ clos_letop_let_op_sing_pre v2 ∧ clos_letop_let_op_list_pre v3) ∧
       (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ clos_letop_let_op_sing_pre v4) ∧
       (∀v0 v1 v2 v3 v4.
          v = Letrec v0 v1 v2 v3 v4 ⇒
          clos_letop_let_op_let_pre v3 ∧ ∀v. v = let_op_let v3 ⇒ clos_letop_let_op_sing_pre v4) ∧
       (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_letop_let_op_list_pre v2) ⇒
       clos_letop_let_op_sing_pre v) ∧
  (∀v. (∀v0 v1. v = v0::v1 ⇒ clos_letop_let_op_sing_pre v0 ∧ clos_letop_let_op_list_pre v1) ⇒
       clos_letop_let_op_list_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ ∀v0' v1'. v0 = (v0',v1') ⇒ clos_letop_let_op_sing_pre v1' ∧ clos_letop_let_op_let_pre v1) ⇒
      clos_letop_let_op_let_pre v -/
mutual
inductive clos_letop_let_op_sing_pre : closLang.exp → Prop where
  | rule1 : ∀ (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_letop_let_op_sing_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_letop_let_op_sing_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_letop_let_op_sing_pre v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → clos_letop_let_op_list_pre v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : List closLang.exp), v = let_op_list v1 → clos_letop_let_op_sing_pre v2) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → clos_letop_let_op_sing_pre v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → clos_letop_let_op_sing_pre v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → clos_letop_let_op_sing_pre v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → clos_letop_let_op_sing_pre v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_letop_let_op_list_pre v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → clos_letop_let_op_sing_pre v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 → clos_letop_let_op_list_pre v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → clos_letop_let_op_sing_pre v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 → clos_letop_let_op_let_pre v3) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : List (Nat × closLang.exp)),
                                            v = let_op_let v3 → clos_letop_let_op_sing_pre v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → clos_letop_let_op_list_pre v2) →
                                        clos_letop_let_op_sing_pre v
inductive clos_letop_let_op_list_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_letop_let_op_sing_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_letop_let_op_list_pre v1) →
            clos_letop_let_op_list_pre v
inductive clos_letop_let_op_let_pre : List (Nat × closLang.exp) → Prop where
  | rule3 : ∀ (v : List (Nat × closLang.exp)),
        (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
            v = v0 :: v1 → ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → clos_letop_let_op_sing_pre v1') →
          (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
              v = v0 :: v1 → ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → clos_letop_let_op_let_pre v1) →
            clos_letop_let_op_let_pre v
end

/- HOL4: (∀v g.
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        clos_call_calls_sing_pre v1 g ∧
        ∀v. v = calls_sing v1 g ⇒
            ∀v0 v1.
              v = (v0,v1) ⇒
              clos_call_calls_sing_pre v2 v1 ∧
              ∀v. v = calls_sing v2 v1 ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_call_calls_sing_pre v3 v1) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        clos_call_calls_sing_list_pre v1 g ∧
        ∀v. v = calls_sing_list v1 g ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_call_calls_sing_pre v2 v1) ∧
     (∀v0 v1. v = Raise v0 v1 ⇒ clos_call_calls_sing_pre v1 g) ∧
     (∀v0 v1 v2.
        v = Handle v0 v1 v2 ⇒
        clos_call_calls_sing_pre v1 g ∧ ∀v. v = calls_sing v1 g ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_call_calls_sing_pre v2 v1) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ clos_call_calls_sing_pre v1 g) ∧
     (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_call_calls_sing_list_pre v3 g) ∧
     (∀v0 v1 v2 v3.
        v = App v0 v1 v2 v3 ⇒
        clos_call_calls_sing_list_pre v3 g ∧
        ∀v. v = calls_sing_list v3 g ⇒ ∀v0 v1'. v = (v0,v1') ⇒ clos_call_calls_sing_pre v2 v1') ∧
     (∀v0 v1 v2 v3 v4.
        v = Fn v0 v1 v2 v3 v4 ⇒
        ∀v. v = (case v1 of NONE => 0 | SOME v5 => v5) ⇒
            ∀v'.
              v' = insert_each v 1 g ⇒
              clos_call_calls_sing_pre v4 v' ∧
              ∀v''.
                v'' = calls_sing v4 v' ⇒
                ∀v0' v1'.
                  v'' = (v0',v1') ⇒
                  ∀v'.
                    v' = (FST v1',(v + 1,v3,v0')::SND v1') ⇒
                    ¬closed (Fn v0 v1 v2 v3 v0') ⇒
                    clos_call_calls_sing_pre v4 g) ∧
     (∀v0 v1 v2 v3 v4.
        v = Letrec v0 v1 v2 v3 v4 ⇒
        ∀v. v = (case v1 of NONE => 0 | SOME v5 => v5) ⇒
            ∀v'.
              v' = insert_each v (LENGTH v3) g ⇒
              clos_call_calls_sing_list_pre (MAP SND v3) v' ∧
              ∀v''.
                v'' = calls_sing_list (MAP SND v3) v' ⇒
                ∀v0 v1.
                  v'' = (v0,v1) ⇒
                  (LENGTH v3 = LENGTH v0 ∧
                   EVERY (λ(v10,v11). case v10 of (v12,v13) => closed (Fn «» NONE NONE v12 v11)) (ZIP (v3,v0)) ⇒
                   ∀v'. v' = code_list v (ZIP (MAP FST v3,v0)) v1 ⇒ clos_call_calls_sing_pre v4 v') ∧
                  ((LENGTH v3 = LENGTH v0 ⇒
                    ¬EVERY (λ(v10,v11). case v10 of (v12,v13) => closed (Fn «» NONE NONE v12 v11)) (ZIP (v3,v0))) ⇒
                   clos_call_calls_sing_list_pre (MAP SND v3) g ∧
                   ∀v. v = calls_sing_list (MAP SND v3) g ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_call_calls_sing_pre v4 v1)) ∧
     (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_call_calls_sing_list_pre v2 g) ⇒
     clos_call_calls_sing_pre v g) ∧
  ∀v g.
    (∀v0 v1.
       v = v0::v1 ⇒
       clos_call_calls_sing_pre v0 g ∧
       ∀v. v = calls_sing v0 g ⇒ ∀v0 v1'. v = (v0,v1') ⇒ clos_call_calls_sing_list_pre v1 v1') ⇒
    clos_call_calls_sing_list_pre v g -/
mutual
inductive clos_call_calls_sing_pre : closLang.exp → spt Unit × List (Nat × Nat × closLang.exp) → Prop where
  | rule1 : ∀ (v : closLang.exp) (g : spt Unit × List (Nat × Nat × closLang.exp)),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_call_calls_sing_pre v1 g) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 →
                ∀ (v : closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                  v = calls_sing v1 g →
                    ∀ (v0 : closLang.exp) (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                      v = (v0, v1) → clos_call_calls_sing_pre v2 v1) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ∀ (v : closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                    v = calls_sing v1 g →
                      ∀ (v0 : closLang.exp) (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                        v = (v0, v1) →
                          ∀ (v : closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                            v = calls_sing v2 v1 →
                              ∀ (v0 : closLang.exp) (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                                v = (v0, v1) → clos_call_calls_sing_pre v3 v1) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → clos_call_calls_sing_list_pre v1 g) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : List closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                        v = calls_sing_list v1 g →
                          ∀ (v0 : List closLang.exp) (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                            v = (v0, v1) → clos_call_calls_sing_pre v2 v1) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → clos_call_calls_sing_pre v1 g) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp), v = closLang.Handle v0 v1 v2 → clos_call_calls_sing_pre v1 g) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 →
                            ∀ (v : closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                              v = calls_sing v1 g →
                                ∀ (v0 : closLang.exp) (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                                  v = (v0, v1) → clos_call_calls_sing_pre v2 v1) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → clos_call_calls_sing_pre v1 g) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_call_calls_sing_list_pre v3 g) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → clos_call_calls_sing_list_pre v3 g) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ∀ (v : List closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                                      v = calls_sing_list v3 g →
                                        ∀ (v0 : List closLang.exp) (v1' : spt Unit × List (Nat × Nat × closLang.exp)),
                                          v = (v0, v1') → clos_call_calls_sing_pre v2 v1') →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp),
                                    v = Fn v0 v1 v2 v3 v4 →
                                      ∀ (v : Nat),
                                        (v =
                                            match v1 with
                                            | none => 0
                                            | some v5 => v5) →
                                          ∀ (v' : spt Unit × List (Nat × Nat × closLang.exp)),
                                            v' = insert_each v 1 g → clos_call_calls_sing_pre v4 v') →
                                  (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                      (v4 : closLang.exp),
                                      v = Fn v0 v1 v2 v3 v4 →
                                        ∀ (v : Nat),
                                          (v =
                                              match v1 with
                                              | none => 0
                                              | some v5 => v5) →
                                            ∀ (v' : spt Unit × List (Nat × Nat × closLang.exp)),
                                              v' = insert_each v 1 g →
                                                ∀ (v'' : closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                                                  v'' = calls_sing v4 v' →
                                                    ∀ (v0' : closLang.exp)
                                                      (v1' : spt Unit × List (Nat × Nat × closLang.exp)),
                                                      v'' = (v0', v1') →
                                                        ∀ (v' : spt Unit × List (Nat × Nat × closLang.exp)),
                                                          v' = (Prod.fst v1', (v + (1 : Nat), v3, v0') :: Prod.snd v1') →
                                                            ¬clos_call.closed (Fn v0 v1 v2 v3 v0') →
                                                              clos_call_calls_sing_pre v4 g) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : Nat),
                                            (v =
                                                match v1 with
                                                | none => 0
                                                | some v5 => v5) →
                                              ∀ (v' : spt Unit × List (Nat × Nat × closLang.exp)),
                                                v' = insert_each v (LENGTH v3) g →
                                                  clos_call_calls_sing_list_pre (MAP Prod.snd v3) v') →
                                      (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                          (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                          v = closLang.Letrec v0 v1 v2 v3 v4 →
                                            ∀ (v : Nat),
                                              (v =
                                                  match v1 with
                                                  | none => 0
                                                  | some v5 => v5) →
                                                ∀ (v' : spt Unit × List (Nat × Nat × closLang.exp)),
                                                  v' = insert_each v (LENGTH v3) g →
                                                    ∀
                                                      (v'' :
                                                        List closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                                                      v'' = calls_sing_list (MAP Prod.snd v3) v' →
                                                        ∀ (v0 : List closLang.exp)
                                                          (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                                                          v'' = (v0, v1) →
                                                            LENGTH v3 = LENGTH v0 ∧
                                                                EVERY
                                                                  (fun (v10, v11) =>
                                                                    match v10 with
                                                                    | (v12, _) =>
                                                                      clos_call.closed (Fn (implode []) none none v12 v11))
                                                                  (ZIP (v3, v0)) →
                                                              ∀ (v' : spt Unit × List (Nat × Nat × closLang.exp)),
                                                                v' = code_list v (ZIP (MAP Prod.fst v3, v0)) v1 →
                                                                  clos_call_calls_sing_pre v4 v') →
                                        (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                            (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                            v = closLang.Letrec v0 v1 v2 v3 v4 →
                                              ∀ (v : Nat),
                                                (v =
                                                    match v1 with
                                                    | none => 0
                                                    | some v5 => v5) →
                                                  ∀ (v' : spt Unit × List (Nat × Nat × closLang.exp)),
                                                    v' = insert_each v (LENGTH v3) g →
                                                      ∀
                                                        (v'' :
                                                          List closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                                                        v'' = calls_sing_list (MAP Prod.snd v3) v' →
                                                          ∀ (v0 : List closLang.exp)
                                                            (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                                                            v'' = (v0, v1) →
                                                              (LENGTH v3 = LENGTH v0 →
                                                                  ¬EVERY
                                                                      (fun (v10, v11) =>
                                                                        match v10 with
                                                                        | (v12, _) =>
                                                                          clos_call.closed
                                                                            (Fn (implode []) none none v12 v11))
                                                                      (ZIP (v3, v0))) →
                                                                clos_call_calls_sing_list_pre (MAP Prod.snd v3) g) →
                                          (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                              (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                              v = closLang.Letrec v0 v1 v2 v3 v4 →
                                                ∀ (v : Nat),
                                                  (v =
                                                      match v1 with
                                                      | none => 0
                                                      | some v5 => v5) →
                                                    ∀ (v' : spt Unit × List (Nat × Nat × closLang.exp)),
                                                      v' = insert_each v (LENGTH v3) g →
                                                        ∀
                                                          (v'' :
                                                            List closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                                                          v'' = calls_sing_list (MAP Prod.snd v3) v' →
                                                            ∀ (v0 : List closLang.exp)
                                                              (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                                                              v'' = (v0, v1) →
                                                                (LENGTH v3 = LENGTH v0 →
                                                                    ¬EVERY
                                                                        (fun (v10, v11) =>
                                                                          match v10 with
                                                                          | (v12, _) =>
                                                                            clos_call.closed
                                                                              (Fn (implode []) none none v12 v11))
                                                                        (ZIP (v3, v0))) →
                                                                  ∀
                                                                    (v :
                                                                      List closLang.exp ×
                                                                        spt Unit × List (Nat × Nat × closLang.exp)),
                                                                    v = calls_sing_list (MAP Prod.snd v3) g →
                                                                      ∀ (v0 : List closLang.exp)
                                                                        (v1 : spt Unit × List (Nat × Nat × closLang.exp)),
                                                                        v = (v0, v1) → clos_call_calls_sing_pre v4 v1) →
                                            (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                                v = closLang.Op v0 v1 v2 → clos_call_calls_sing_list_pre v2 g) →
                                              clos_call_calls_sing_pre v g
inductive clos_call_calls_sing_list_pre : List closLang.exp → spt Unit × List (Nat × Nat × closLang.exp) → Prop where
  | rule2 : ∀ (v : List closLang.exp) (g : spt Unit × List (Nat × Nat × closLang.exp)),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_call_calls_sing_pre v0 g) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 →
                ∀ (v : closLang.exp × spt Unit × List (Nat × Nat × closLang.exp)),
                  v = calls_sing v0 g →
                    ∀ (v0 : closLang.exp) (v1' : spt Unit × List (Nat × Nat × closLang.exp)),
                      v = (v0, v1') → clos_call_calls_sing_list_pre v1 v1') →
            clos_call_calls_sing_list_pre v g
end

/- HOL4: (∀v m l i.
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        clos_annotate_shift_sing_pre v1 m l i ∧
        ∀v. v = shift_sing v1 m l i ⇒
            clos_annotate_shift_sing_pre v2 m l i ∧ ∀v. v = shift_sing v2 m l i ⇒ clos_annotate_shift_sing_pre v3 m l i) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        clos_annotate_shift_list_pre v1 m l i ∧
        ∀v. v = shift_list v1 m l i ⇒ clos_annotate_shift_sing_pre v2 m (l + LENGTH v1) i) ∧
     (∀v0 v1. v = Raise v0 v1 ⇒ clos_annotate_shift_sing_pre v1 m l i) ∧
     (∀v0 v1 v2.
        v = Handle v0 v1 v2 ⇒
        clos_annotate_shift_sing_pre v1 m l i ∧
        ∀v. v = shift_sing v1 m l i ⇒ clos_annotate_shift_sing_pre v2 m (l + 1) i) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ clos_annotate_shift_sing_pre v1 m l i) ∧
     (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_annotate_shift_list_pre v3 m l i) ∧
     (∀v0 v1 v2 v3.
        v = App v0 v1 v2 v3 ⇒
        clos_annotate_shift_sing_pre v2 m l i ∧ ∀v. v = shift_sing v2 m l i ⇒ clos_annotate_shift_list_pre v3 m l i) ∧
     (∀v0 v1 v2 v3 v4.
        v = Fn v0 v1 v2 v3 v4 ⇒
        ∀v. v = m + l ⇒
            ∀v'.
              v' = (case v2 of NONE => [] | SOME v6 => v6) ⇒
              ∀v''.
                v'' = FILTER (λv7. v7 < v) v' ⇒
                ∀v'³'. v'³' = MAP (get_var m l i) v'' ⇒ clos_annotate_shift_sing_pre v4 v v3 (shifted_env 0 v'')) ∧
     (∀v0 v1 v2 v3 v4.
        v = Letrec v0 v1 v2 v3 v4 ⇒
        ∀v. v = (case v2 of NONE => [] | SOME v5 => v5) ⇒
            ∀v'.
              v' = m + l ⇒
              ∀v''.
                v'' = FILTER (λv7. v7 < v') v ⇒
                ∀v'³'.
                  v'³' = MAP (get_var m l i) v'' ⇒
                  ∀v'³'.
                    v'³' = shifted_env 0 v'' ⇒
                    ∀v''.
                      v'' = LENGTH v3 ⇒
                      clos_annotate_shift_letrec_pre v'' v' v'³' v3 ∧
                      ∀v'⁴'. v'⁴' = shift_letrec v'' v' v'³' v3 ⇒ clos_annotate_shift_sing_pre v4 m (l + LENGTH v3) i) ∧
     (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_annotate_shift_list_pre v2 m l i) ⇒
     clos_annotate_shift_sing_pre v m l i) ∧
  (∀v m l i.
     (∀v0 v1.
        v = v0::v1 ⇒
        clos_annotate_shift_sing_pre v0 m l i ∧ ∀v. v = shift_sing v0 m l i ⇒ clos_annotate_shift_list_pre v1 m l i) ⇒
     clos_annotate_shift_list_pre v m l i) ∧
  ∀fns_len k new_i v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         clos_annotate_shift_sing_pre v1' k (v0' + fns_len) new_i ∧
         ∀v. v = shift_sing v1' k (v0' + fns_len) new_i ⇒ clos_annotate_shift_letrec_pre fns_len k new_i v1) ⇒
    clos_annotate_shift_letrec_pre fns_len k new_i v -/
mutual
inductive clos_annotate_shift_sing_pre : closLang.exp → Nat → Nat → spt Nat → Prop where
  | rule1 : ∀ (v : closLang.exp) (m l : Nat) (i : spt Nat),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_annotate_shift_sing_pre v1 m l i) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 →
                ∀ (v : closLang.exp), v = shift_sing v1 m l i → clos_annotate_shift_sing_pre v2 m l i) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ∀ (v : closLang.exp),
                    v = shift_sing v1 m l i →
                      ∀ (v : closLang.exp), v = shift_sing v2 m l i → clos_annotate_shift_sing_pre v3 m l i) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → clos_annotate_shift_list_pre v1 m l i) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : List closLang.exp),
                        v = shift_list v1 m l i → clos_annotate_shift_sing_pre v2 m (l + LENGTH v1) i) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → clos_annotate_shift_sing_pre v1 m l i) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → clos_annotate_shift_sing_pre v1 m l i) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 →
                            ∀ (v : closLang.exp),
                              v = shift_sing v1 m l i → clos_annotate_shift_sing_pre v2 m (l + (1 : Nat)) i) →
                        (∀ (v0 : tra) (v1 : closLang.exp),
                            v = closLang.Tick v0 v1 → clos_annotate_shift_sing_pre v1 m l i) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_annotate_shift_list_pre v3 m l i) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → clos_annotate_shift_sing_pre v2 m l i) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ∀ (v : closLang.exp), v = shift_sing v2 m l i → clos_annotate_shift_list_pre v3 m l i) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp),
                                    v = Fn v0 v1 v2 v3 v4 →
                                      ∀ (v : Nat),
                                        v = m + l →
                                          ∀ (v' : List Nat),
                                            (v' =
                                                match v2 with
                                                | none => []
                                                | some v6 => v6) →
                                              ∀ (v'' : List Nat),
                                                v'' = FILTER (fun v7 => v7 < v) v' →
                                                  ∀ (v''' : List Nat),
                                                    v''' = MAP (get_var m l i) v'' →
                                                      clos_annotate_shift_sing_pre v4 v v3 (shifted_env 0 v'')) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        ∀ (v : List Nat),
                                          (v =
                                              match v2 with
                                              | none => []
                                              | some v5 => v5) →
                                            ∀ (v' : Nat),
                                              v' = m + l →
                                                ∀ (v'' : List Nat),
                                                  v'' = FILTER (fun v7 => v7 < v') v →
                                                    ∀ (v''' : List Nat),
                                                      v''' = MAP (get_var m l i) v'' →
                                                        ∀ (v''' : spt Nat),
                                                          v''' = shifted_env 0 v'' →
                                                            ∀ (v'' : Nat),
                                                              v'' = LENGTH v3 →
                                                                clos_annotate_shift_letrec_pre v'' v' v''' v3) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : List Nat),
                                            (v =
                                                match v2 with
                                                | none => []
                                                | some v5 => v5) →
                                              ∀ (v' : Nat),
                                                v' = m + l →
                                                  ∀ (v'' : List Nat),
                                                    v'' = FILTER (fun v7 => v7 < v') v →
                                                      ∀ (v''' : List Nat),
                                                        v''' = MAP (get_var m l i) v'' →
                                                          ∀ (v''' : spt Nat),
                                                            v''' = shifted_env 0 v'' →
                                                              ∀ (v'' : Nat),
                                                                v'' = LENGTH v3 →
                                                                  ∀ (v'''' : List (Nat × closLang.exp)),
                                                                    v'''' = shift_letrec v'' v' v''' v3 →
                                                                      clos_annotate_shift_sing_pre v4 m (l + LENGTH v3) i) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → clos_annotate_shift_list_pre v2 m l i) →
                                        clos_annotate_shift_sing_pre v m l i
inductive clos_annotate_shift_list_pre : List closLang.exp → Nat → Nat → spt Nat → Prop where
  | rule2 : ∀ (v : List closLang.exp) (m l : Nat) (i : spt Nat),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_annotate_shift_sing_pre v0 m l i) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 → ∀ (v : closLang.exp), v = shift_sing v0 m l i → clos_annotate_shift_list_pre v1 m l i) →
            clos_annotate_shift_list_pre v m l i
inductive clos_annotate_shift_letrec_pre : Nat → Nat → spt Nat → List (Nat × closLang.exp) → Prop where
  | rule3 : ∀ (fns_len k : Nat) (new_i : spt Nat) (v : List (Nat × closLang.exp)),
        (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : closLang.exp),
                v0 = (v0', v1') → clos_annotate_shift_sing_pre v1' k (v0' + fns_len) new_i) →
          (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : Nat) (v1' : closLang.exp),
                  v0 = (v0', v1') →
                    ∀ (v : closLang.exp),
                      v = shift_sing v1' k (v0' + fns_len) new_i → clos_annotate_shift_letrec_pre fns_len k new_i v1) →
            clos_annotate_shift_letrec_pre fns_len k new_i v
end

/- HOL4: (∀v. (∀v0 v1 v2 v3.
          v = If v0 v1 v2 v3 ⇒
          clos_annotate_alt_free_sing_pre v1 ∧
          ∀v. v = alt_free_sing v1 ⇒
              ∀v0 v1.
                v = (v0,v1) ⇒
                clos_annotate_alt_free_sing_pre v2 ∧
                ∀v. v = alt_free_sing v2 ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_annotate_alt_free_sing_pre v3) ∧
       (∀v0 v1 v2.
          v = Let v0 v1 v2 ⇒
          ∀v. v = LENGTH v1 ⇒
              clos_annotate_alt_free_sing_pre v2 ∧
              ∀v'.
                v' = alt_free_sing v2 ⇒
                ∀v0 v1'. v' = (v0,v1') ⇒ ¬no_overlap v v1' ∨ ¬EVERY pure v1 ⇒ clos_annotate_alt_free_list_pre v1) ∧
       (∀v0 v1. v = Raise v0 v1 ⇒ clos_annotate_alt_free_sing_pre v1) ∧
       (∀v0 v1 v2.
          v = Handle v0 v1 v2 ⇒
          clos_annotate_alt_free_sing_pre v1 ∧
          ∀v. v = alt_free_sing v1 ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_annotate_alt_free_sing_pre v2) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ clos_annotate_alt_free_sing_pre v1) ∧
       (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_annotate_alt_free_list_pre v3) ∧
       (∀v0 v1 v2 v3.
          v = App v0 v1 v2 v3 ⇒
          clos_annotate_alt_free_sing_pre v2 ∧
          ∀v. v = alt_free_sing v2 ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_annotate_alt_free_list_pre v3) ∧
       (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ clos_annotate_alt_free_sing_pre v4) ∧
       (∀v0 v1 v2 v3 v4.
          v = Letrec v0 v1 v2 v3 v4 ⇒
          ∀v. v = LENGTH v3 ⇒
              clos_annotate_alt_free_sing_pre v4 ∧
              ∀v'. v' = alt_free_sing v4 ⇒ ∀v0 v1. v' = (v0,v1) ⇒ clos_annotate_alt_free_letrec_pre v v3) ∧
       (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_annotate_alt_free_list_pre v2) ⇒
       clos_annotate_alt_free_sing_pre v) ∧
  (∀v. (∀v0 v1.
          v = v0::v1 ⇒
          clos_annotate_alt_free_sing_pre v0 ∧
          ∀v. v = alt_free_sing v0 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ clos_annotate_alt_free_list_pre v1) ⇒
       clos_annotate_alt_free_list_pre v) ∧
  ∀m v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         clos_annotate_alt_free_sing_pre v1' ∧
         ∀v. v = alt_free_sing v1' ⇒ ∀v0 v1'. v = (v0,v1') ⇒ clos_annotate_alt_free_letrec_pre m v1) ⇒
    clos_annotate_alt_free_letrec_pre m v -/
mutual
inductive clos_annotate_alt_free_sing_pre : closLang.exp → Prop where
  | rule1 : ∀ (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_annotate_alt_free_sing_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 →
                ∀ (v : closLang.exp × db_var_set),
                  v = alt_free_sing v1 →
                    ∀ (v0 : closLang.exp) (v1 : db_var_set), v = (v0, v1) → clos_annotate_alt_free_sing_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ∀ (v : closLang.exp × db_var_set),
                    v = alt_free_sing v1 →
                      ∀ (v0 : closLang.exp) (v1 : db_var_set),
                        v = (v0, v1) →
                          ∀ (v : closLang.exp × db_var_set),
                            v = alt_free_sing v2 →
                              ∀ (v0 : closLang.exp) (v1 : db_var_set), v = (v0, v1) → clos_annotate_alt_free_sing_pre v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → ∀ (v : Nat), v = LENGTH v1 → clos_annotate_alt_free_sing_pre v2) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : Nat),
                        v = LENGTH v1 →
                          ∀ (v' : closLang.exp × db_var_set),
                            v' = alt_free_sing v2 →
                              ∀ (v0 : closLang.exp) (v1' : db_var_set),
                                v' = (v0, v1') →
                                  ¬no_overlap v v1' ∨ ¬EVERY closLang.pure v1 → clos_annotate_alt_free_list_pre v1) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → clos_annotate_alt_free_sing_pre v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → clos_annotate_alt_free_sing_pre v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 →
                            ∀ (v : closLang.exp × db_var_set),
                              v = alt_free_sing v1 →
                                ∀ (v0 : closLang.exp) (v1 : db_var_set),
                                  v = (v0, v1) → clos_annotate_alt_free_sing_pre v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → clos_annotate_alt_free_sing_pre v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_annotate_alt_free_list_pre v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → clos_annotate_alt_free_sing_pre v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ∀ (v : closLang.exp × db_var_set),
                                      v = alt_free_sing v2 →
                                        ∀ (v0 : closLang.exp) (v1 : db_var_set),
                                          v = (v0, v1) → clos_annotate_alt_free_list_pre v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → clos_annotate_alt_free_sing_pre v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        ∀ (v : Nat), v = LENGTH v3 → clos_annotate_alt_free_sing_pre v4) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : Nat),
                                            v = LENGTH v3 →
                                              ∀ (v' : closLang.exp × db_var_set),
                                                v' = alt_free_sing v4 →
                                                  ∀ (v0 : closLang.exp) (v1 : db_var_set),
                                                    v' = (v0, v1) → clos_annotate_alt_free_letrec_pre v v3) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → clos_annotate_alt_free_list_pre v2) →
                                        clos_annotate_alt_free_sing_pre v
inductive clos_annotate_alt_free_list_pre : List closLang.exp → Prop where
  | rule2 : ∀ (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_annotate_alt_free_sing_pre v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 →
                ∀ (v : closLang.exp × db_var_set),
                  v = alt_free_sing v0 →
                    ∀ (v0 : closLang.exp) (v1' : db_var_set), v = (v0, v1') → clos_annotate_alt_free_list_pre v1) →
            clos_annotate_alt_free_list_pre v
inductive clos_annotate_alt_free_letrec_pre : Nat → List (Nat × closLang.exp) → Prop where
  | rule3 : ∀ (m : Nat) (v : List (Nat × closLang.exp)),
        (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
            v = v0 :: v1 → ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → clos_annotate_alt_free_sing_pre v1') →
          (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : Nat) (v1' : closLang.exp),
                  v0 = (v0', v1') →
                    ∀ (v : closLang.exp × db_var_set),
                      v = alt_free_sing v1' →
                        ∀ (v0 : closLang.exp) (v1' : db_var_set), v = (v0, v1') → clos_annotate_alt_free_letrec_pre m v1) →
            clos_annotate_alt_free_letrec_pre m v
end

/- HOL4: ∀n nargs k rest.
    (k ≠ 0 ⇒ ∀v. v = k − 1 ⇒ nargs ≠ [] ∧ clos_to_bvl_recc_Lets_pre n (TL nargs) v rest) ⇒
    clos_to_bvl_recc_Lets_pre n nargs k rest -/
inductive clos_to_bvl_recc_Lets_pre : Nat → List Nat → Nat → bvl.exp → Prop where
  | rule1 : ∀ (n : Nat) (nargs : List Nat) (k : Nat) (rest : bvl.exp),
        (¬k = 0 → ∀ (v : Nat), v = k - (1 : Nat) → ¬nargs = []) →
          (¬k = 0 → ∀ (v : Nat), v = k - (1 : Nat) → clos_to_bvl_recc_Lets_pre n (TL nargs) v rest) →
            clos_to_bvl_recc_Lets_pre n nargs k rest

/- HOL4: ∀nargs vs n1 fns_l c3.
    REVERSE nargs ≠ [] ∧ fns_l ≤ 1 + LENGTH (TL (REVERSE nargs)) ⇒ clos_to_bvl_build_recc_lets_pre nargs vs n1 fns_l c3 -/
inductive clos_to_bvl_build_recc_lets_pre : List Nat → List Nat → Nat → Nat → bvl.exp → Prop where
  | rule1 : ∀ (nargs vs : List Nat) (n1 fns_l : Nat) (c3 : bvl.exp),
        ¬REVERSE nargs = [] ∧ fns_l ≤ (1 : Nat) + LENGTH (TL (REVERSE nargs)) →
          clos_to_bvl_build_recc_lets_pre nargs vs n1 fns_l c3

/- HOL4: (∀max_app v aux.
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        clos_to_bvl_compile_exp_sing_pre max_app v1 aux ∧
        ∀v. v = compile_exp_sing max_app v1 aux ⇒
            ∀v0 v1.
              v = (v0,v1) ⇒
              clos_to_bvl_compile_exp_sing_pre max_app v2 v1 ∧
              ∀v. v = compile_exp_sing max_app v2 v1 ⇒
                  ∀v0 v1. v = (v0,v1) ⇒ clos_to_bvl_compile_exp_sing_pre max_app v3 v1) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        clos_to_bvl_compile_exp_list_pre max_app v1 aux ∧
        ∀v. v = compile_exp_list max_app v1 aux ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_to_bvl_compile_exp_sing_pre max_app v2 v1) ∧
     (∀v0 v1. v = Raise v0 v1 ⇒ clos_to_bvl_compile_exp_sing_pre max_app v1 aux) ∧
     (∀v0 v1 v2.
        v = Handle v0 v1 v2 ⇒
        clos_to_bvl_compile_exp_sing_pre max_app v1 aux ∧
        ∀v. v = compile_exp_sing max_app v1 aux ⇒ ∀v0 v1. v = (v0,v1) ⇒ clos_to_bvl_compile_exp_sing_pre max_app v2 v1) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ clos_to_bvl_compile_exp_sing_pre max_app v1 aux) ∧
     (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_to_bvl_compile_exp_list_pre max_app v3 aux) ∧
     (∀v0 v1 v2 v3.
        v = App v0 v1 v2 v3 ⇒
        clos_to_bvl_compile_exp_sing_pre max_app v2 aux ∧
        ∀v. v = compile_exp_sing max_app v2 aux ⇒
            ∀v0 v1'. v = (v0,v1') ⇒ clos_to_bvl_compile_exp_list_pre max_app v3 v1') ∧
     (∀v0 v1 v2 v3 v4.
        v = Fn v0 v1 v2 v3 v4 ⇒
        ∀v. v = (case v1 of NONE => 0 | SOME v5 => v5) ⇒
            ∀v. v = (case v2 of NONE => [] | SOME v6 => v6) ⇒ clos_to_bvl_compile_exp_sing_pre max_app v4 aux) ∧
     (∀v0 v1 v2 v3 v4.
        v = Letrec v0 v1 v2 v3 v4 ⇒
        ∀v. v = (case v1 of NONE => 0 | SOME v5 => v5) ⇒
            ∀v'.
              v' = (case v2 of NONE => [] | SOME v6 => v6) ⇒
              (v3 = [] ⇒ clos_to_bvl_compile_exp_sing_pre max_app v4 aux) ∧
              ∀v0 v1.
                v3 = v0::v1 ⇒
                (v1 = [] ⇒
                 ∀v0' v1.
                   v0 = (v0',v1) ⇒
                   clos_to_bvl_compile_exp_sing_pre max_app v1 aux ∧
                   ∀v''.
                     v'' = compile_exp_sing max_app v1 aux ⇒
                     ∀v0'' v1.
                       v'' = (v0'',v1) ⇒
                       ∀v''.
                         v'' = Let (genlist 0 Var v0' ++ [Var v0'] ++ free_let (Var v0') (LENGTH v')) v0'' ⇒
                         clos_to_bvl_compile_exp_sing_pre max_app v4 ((v + num_stubs max_app,v0' + 1,v'')::v1)) ∧
                ∀v0 v1'.
                  v1 = v0::v1' ⇒
                  ∀v''.
                    v'' = LENGTH v3 ⇒
                    ∀v'³'.
                      v'³' = v'' + LENGTH v' ⇒
                      clos_to_bvl_compile_exp_list_pre max_app (MAP SND v3) aux ∧
                      ∀v'⁴'.
                        v'⁴' = compile_exp_list max_app (MAP SND v3) aux ⇒
                        ∀v0 v1.
                          v'⁴' = (v0,v1) ⇒
                          ∀v'⁴'.
                            v'⁴' = MAP2 (code_for_recc_case v'³') (MAP FST v3) v0 ⇒
                            ∀v'⁵'.
                              v'⁵' = build_aux (v + num_stubs max_app) v'⁴' v1 ⇒
                              ∀v0 v1.
                                v'⁵' = (v0,v1) ⇒
                                clos_to_bvl_compile_exp_sing_pre max_app v4 v1 ∧
                                ∀v'³'.
                                  v'³' = compile_exp_sing max_app v4 v1 ⇒
                                  ∀v0 v1. v'³' = (v0,v1) ⇒ MAP FST v3 ≠ [] ∧ v'' ≤ LENGTH (MAP FST v3)) ∧
     (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_to_bvl_compile_exp_list_pre max_app v2 aux) ⇒
     clos_to_bvl_compile_exp_sing_pre max_app v aux) ∧
  ∀max_app v aux.
    (∀v0 v1.
       v = v0::v1 ⇒
       clos_to_bvl_compile_exp_sing_pre max_app v0 aux ∧
       ∀v. v = compile_exp_sing max_app v0 aux ⇒ ∀v0 v1'. v = (v0,v1') ⇒ clos_to_bvl_compile_exp_list_pre max_app v1 v1') ⇒
    clos_to_bvl_compile_exp_list_pre max_app v aux -/
mutual
inductive clos_to_bvl_compile_exp_sing_pre : Nat → closLang.exp → List (Nat × Nat × bvl.exp) → Prop where
  | rule1 : ∀ (max_app : Nat) (v : closLang.exp) (aux : List (Nat × Nat × bvl.exp)),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
            v = closLang.If v0 v1 v2 v3 → clos_to_bvl_compile_exp_sing_pre max_app v1 aux) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 →
                ∀ (v : bvl.exp × List (Nat × Nat × bvl.exp)),
                  v = compile_exp_sing max_app v1 aux →
                    ∀ (v0 : bvl.exp) (v1 : List (Nat × Nat × bvl.exp)),
                      v = (v0, v1) → clos_to_bvl_compile_exp_sing_pre max_app v2 v1) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  ∀ (v : bvl.exp × List (Nat × Nat × bvl.exp)),
                    v = compile_exp_sing max_app v1 aux →
                      ∀ (v0 : bvl.exp) (v1 : List (Nat × Nat × bvl.exp)),
                        v = (v0, v1) →
                          ∀ (v : bvl.exp × List (Nat × Nat × bvl.exp)),
                            v = compile_exp_sing max_app v2 v1 →
                              ∀ (v0 : bvl.exp) (v1 : List (Nat × Nat × bvl.exp)),
                                v = (v0, v1) → clos_to_bvl_compile_exp_sing_pre max_app v3 v1) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → clos_to_bvl_compile_exp_list_pre max_app v1 aux) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 →
                      ∀ (v : List bvl.exp × List (Nat × Nat × bvl.exp)),
                        v = compile_exp_list max_app v1 aux →
                          ∀ (v0 : List bvl.exp) (v1 : List (Nat × Nat × bvl.exp)),
                            v = (v0, v1) → clos_to_bvl_compile_exp_sing_pre max_app v2 v1) →
                  (∀ (v0 : tra) (v1 : closLang.exp),
                      v = closLang.Raise v0 v1 → clos_to_bvl_compile_exp_sing_pre max_app v1 aux) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → clos_to_bvl_compile_exp_sing_pre max_app v1 aux) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 →
                            ∀ (v : bvl.exp × List (Nat × Nat × bvl.exp)),
                              v = compile_exp_sing max_app v1 aux →
                                ∀ (v0 : bvl.exp) (v1 : List (Nat × Nat × bvl.exp)),
                                  v = (v0, v1) → clos_to_bvl_compile_exp_sing_pre max_app v2 v1) →
                        (∀ (v0 : tra) (v1 : closLang.exp),
                            v = closLang.Tick v0 v1 → clos_to_bvl_compile_exp_sing_pre max_app v1 aux) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_to_bvl_compile_exp_list_pre max_app v3 aux) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → clos_to_bvl_compile_exp_sing_pre max_app v2 aux) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 →
                                    ∀ (v : bvl.exp × List (Nat × Nat × bvl.exp)),
                                      v = compile_exp_sing max_app v2 aux →
                                        ∀ (v0 : bvl.exp) (v1' : List (Nat × Nat × bvl.exp)),
                                          v = (v0, v1') → clos_to_bvl_compile_exp_list_pre max_app v3 v1') →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp),
                                    v = Fn v0 v1 v2 v3 v4 →
                                      ∀ (v : Nat),
                                        (v =
                                            match v1 with
                                            | none => 0
                                            | some v5 => v5) →
                                          ∀ (v : List Nat),
                                            (v =
                                                match v2 with
                                                | none => []
                                                | some v6 => v6) →
                                              clos_to_bvl_compile_exp_sing_pre max_app v4 aux) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        ∀ (v : Nat),
                                          (v =
                                              match v1 with
                                              | none => 0
                                              | some v5 => v5) →
                                            ∀ (v' : List Nat),
                                              (v' =
                                                  match v2 with
                                                  | none => []
                                                  | some v6 => v6) →
                                                v3 = [] → clos_to_bvl_compile_exp_sing_pre max_app v4 aux) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : Nat),
                                            (v =
                                                match v1 with
                                                | none => 0
                                                | some v5 => v5) →
                                              ∀ (v' : List Nat),
                                                (v' =
                                                    match v2 with
                                                    | none => []
                                                    | some v6 => v6) →
                                                  ∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
                                                    v3 = v0 :: v1 →
                                                      v1 = [] →
                                                        ∀ (v0' : Nat) (v1 : closLang.exp),
                                                          v0 = (v0', v1) →
                                                            clos_to_bvl_compile_exp_sing_pre max_app v1 aux) →
                                      (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                          (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                          v = closLang.Letrec v0 v1 v2 v3 v4 →
                                            ∀ (v : Nat),
                                              (v =
                                                  match v1 with
                                                  | none => 0
                                                  | some v5 => v5) →
                                                ∀ (v' : List Nat),
                                                  (v' =
                                                      match v2 with
                                                      | none => []
                                                      | some v6 => v6) →
                                                    ∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
                                                      v3 = v0 :: v1 →
                                                        v1 = [] →
                                                          ∀ (v0' : Nat) (v1 : closLang.exp),
                                                            v0 = (v0', v1) →
                                                              ∀ (v'' : bvl.exp × List (Nat × Nat × bvl.exp)),
                                                                v'' = compile_exp_sing max_app v1 aux →
                                                                  ∀ (v0'' : bvl.exp) (v1 : List (Nat × Nat × bvl.exp)),
                                                                    v'' = (v0'', v1) →
                                                                      ∀ (v'' : bvl.exp),
                                                                        v'' =
                                                                            bvl.Let
                                                                              (APPEND
                                                                                (APPEND (genlist 0 bvl.Var v0')
                                                                                  [bvl.Var v0'])
                                                                                (free_let (bvl.Var v0') (LENGTH v')))
                                                                              v0'' →
                                                                          clos_to_bvl_compile_exp_sing_pre max_app v4
                                                                            ((v + num_stubs max_app, v0' + (1 : Nat),
                                                                                v'') ::
                                                                              v1)) →
                                        (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                            (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                            v = closLang.Letrec v0 v1 v2 v3 v4 →
                                              ∀ (v : Nat),
                                                (v =
                                                    match v1 with
                                                    | none => 0
                                                    | some v5 => v5) →
                                                  ∀ (v' : List Nat),
                                                    (v' =
                                                        match v2 with
                                                        | none => []
                                                        | some v6 => v6) →
                                                      ∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
                                                        v3 = v0 :: v1 →
                                                          ∀ (v0 : Nat × closLang.exp) (v1' : List (Nat × closLang.exp)),
                                                            v1 = v0 :: v1' →
                                                              ∀ (v'' : Nat),
                                                                v'' = LENGTH v3 →
                                                                  ∀ (v''' : Nat),
                                                                    v''' = v'' + LENGTH v' →
                                                                      clos_to_bvl_compile_exp_list_pre max_app
                                                                        (MAP Prod.snd v3) aux) →
                                          (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                              (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                              v = closLang.Letrec v0 v1 v2 v3 v4 →
                                                ∀ (v : Nat),
                                                  (v =
                                                      match v1 with
                                                      | none => 0
                                                      | some v5 => v5) →
                                                    ∀ (v' : List Nat),
                                                      (v' =
                                                          match v2 with
                                                          | none => []
                                                          | some v6 => v6) →
                                                        ∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
                                                          v3 = v0 :: v1 →
                                                            ∀ (v0 : Nat × closLang.exp) (v1' : List (Nat × closLang.exp)),
                                                              v1 = v0 :: v1' →
                                                                ∀ (v'' : Nat),
                                                                  v'' = LENGTH v3 →
                                                                    ∀ (v''' : Nat),
                                                                      v''' = v'' + LENGTH v' →
                                                                        ∀
                                                                          (v'''' :
                                                                            List bvl.exp × List (Nat × Nat × bvl.exp)),
                                                                          v'''' =
                                                                              compile_exp_list max_app (MAP Prod.snd v3)
                                                                                aux →
                                                                            ∀ (v0 : List bvl.exp)
                                                                              (v1 : List (Nat × Nat × bvl.exp)),
                                                                              v'''' = (v0, v1) →
                                                                                ∀ (v'''' : List (Nat × bvl.exp)),
                                                                                  v'''' =
                                                                                      MAP2 (code_for_recc_case v''')
                                                                                        (MAP Prod.fst v3) v0 →
                                                                                    ∀
                                                                                      (v''''' :
                                                                                        Nat × List (Nat × Nat × bvl.exp)),
                                                                                      v''''' =
                                                                                          build_aux (v + num_stubs max_app)
                                                                                            v'''' v1 →
                                                                                        ∀ (v0 : Nat)
                                                                                          (v1 : List (Nat × Nat × bvl.exp)),
                                                                                          v''''' = (v0, v1) →
                                                                                            clos_to_bvl_compile_exp_sing_pre
                                                                                              max_app v4 v1) →
                                            (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                                (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                                v = closLang.Letrec v0 v1 v2 v3 v4 →
                                                  ∀ (v : Nat),
                                                    (v =
                                                        match v1 with
                                                        | none => 0
                                                        | some v5 => v5) →
                                                      ∀ (v' : List Nat),
                                                        (v' =
                                                            match v2 with
                                                            | none => []
                                                            | some v6 => v6) →
                                                          ∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
                                                            v3 = v0 :: v1 →
                                                              ∀ (v0 : Nat × closLang.exp) (v1' : List (Nat × closLang.exp)),
                                                                v1 = v0 :: v1' →
                                                                  ∀ (v'' : Nat),
                                                                    v'' = LENGTH v3 →
                                                                      ∀ (v''' : Nat),
                                                                        v''' = v'' + LENGTH v' →
                                                                          ∀
                                                                            (v'''' :
                                                                              List bvl.exp × List (Nat × Nat × bvl.exp)),
                                                                            v'''' =
                                                                                compile_exp_list max_app (MAP Prod.snd v3)
                                                                                  aux →
                                                                              ∀ (v0 : List bvl.exp)
                                                                                (v1 : List (Nat × Nat × bvl.exp)),
                                                                                v'''' = (v0, v1) →
                                                                                  ∀ (v'''' : List (Nat × bvl.exp)),
                                                                                    v'''' =
                                                                                        MAP2 (code_for_recc_case v''')
                                                                                          (MAP Prod.fst v3) v0 →
                                                                                      ∀
                                                                                        (v''''' :
                                                                                          Nat × List (Nat × Nat × bvl.exp)),
                                                                                        v''''' =
                                                                                            build_aux
                                                                                              (v + num_stubs max_app) v''''
                                                                                              v1 →
                                                                                          ∀ (v0 : Nat)
                                                                                            (v1 :
                                                                                              List (Nat × Nat × bvl.exp)),
                                                                                            v''''' = (v0, v1) →
                                                                                              ∀
                                                                                                (v''' :
                                                                                                  bvl.exp ×
                                                                                                    List
                                                                                                      (Nat ×
                                                                                                        Nat × bvl.exp)),
                                                                                                v''' =
                                                                                                    compile_exp_sing max_app
                                                                                                      v4 v1 →
                                                                                                  ∀ (v0 : bvl.exp)
                                                                                                    (v1 :
                                                                                                      List
                                                                                                        (Nat ×
                                                                                                          Nat × bvl.exp)),
                                                                                                    v''' = (v0, v1) →
                                                                                                      ¬(MAP Prod.fst v3 :
                                                                                                            List Nat) =
                                                                                                          []) →
                                              (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                                  (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                                  v = closLang.Letrec v0 v1 v2 v3 v4 →
                                                    ∀ (v : Nat),
                                                      (v =
                                                          match v1 with
                                                          | none => 0
                                                          | some v5 => v5) →
                                                        ∀ (v' : List Nat),
                                                          (v' =
                                                              match v2 with
                                                              | none => []
                                                              | some v6 => v6) →
                                                            ∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
                                                              v3 = v0 :: v1 →
                                                                ∀ (v0 : Nat × closLang.exp)
                                                                  (v1' : List (Nat × closLang.exp)),
                                                                  v1 = v0 :: v1' →
                                                                    ∀ (v'' : Nat),
                                                                      v'' = LENGTH v3 →
                                                                        ∀ (v''' : Nat),
                                                                          v''' = v'' + LENGTH v' →
                                                                            ∀
                                                                              (v'''' :
                                                                                List bvl.exp × List (Nat × Nat × bvl.exp)),
                                                                              v'''' =
                                                                                  compile_exp_list max_app (MAP Prod.snd v3)
                                                                                    aux →
                                                                                ∀ (v0 : List bvl.exp)
                                                                                  (v1 : List (Nat × Nat × bvl.exp)),
                                                                                  v'''' = (v0, v1) →
                                                                                    ∀ (v'''' : List (Nat × bvl.exp)),
                                                                                      v'''' =
                                                                                          MAP2 (code_for_recc_case v''')
                                                                                            (MAP Prod.fst v3) v0 →
                                                                                        ∀
                                                                                          (v''''' :
                                                                                            Nat ×
                                                                                              List (Nat × Nat × bvl.exp)),
                                                                                          v''''' =
                                                                                              build_aux
                                                                                                (v + num_stubs max_app)
                                                                                                v'''' v1 →
                                                                                            ∀ (v0 : Nat)
                                                                                              (v1 :
                                                                                                List (Nat × Nat × bvl.exp)),
                                                                                              v''''' = (v0, v1) →
                                                                                                ∀
                                                                                                  (v''' :
                                                                                                    bvl.exp ×
                                                                                                      List
                                                                                                        (Nat ×
                                                                                                          Nat × bvl.exp)),
                                                                                                  v''' =
                                                                                                      compile_exp_sing
                                                                                                        max_app v4 v1 →
                                                                                                    ∀ (v0 : bvl.exp)
                                                                                                      (v1 :
                                                                                                        List
                                                                                                          (Nat ×
                                                                                                            Nat × bvl.exp)),
                                                                                                      v''' = (v0, v1) →
                                                                                                        v'' ≤
                                                                                                          LENGTH
                                                                                                            (MAP Prod.fst
                                                                                                                v3 :
                                                                                                              List Nat)) →
                                                (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                                    v = closLang.Op v0 v1 v2 →
                                                      clos_to_bvl_compile_exp_list_pre max_app v2 aux) →
                                                  clos_to_bvl_compile_exp_sing_pre max_app v aux
inductive clos_to_bvl_compile_exp_list_pre : Nat → List closLang.exp → List (Nat × Nat × bvl.exp) → Prop where
  | rule2 : ∀ (max_app : Nat) (v : List closLang.exp) (aux : List (Nat × Nat × bvl.exp)),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_to_bvl_compile_exp_sing_pre max_app v0 aux) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 →
                ∀ (v : bvl.exp × List (Nat × Nat × bvl.exp)),
                  v = compile_exp_sing max_app v0 aux →
                    ∀ (v0 : bvl.exp) (v1' : List (Nat × Nat × bvl.exp)),
                      v = (v0, v1') → clos_to_bvl_compile_exp_list_pre max_app v1 v1') →
            clos_to_bvl_compile_exp_list_pre max_app v aux
end

/- HOL4: ∀cv_v cv_xs cv_ys.
    cv_clos_to_bvl_code_split cv_v cv_xs cv_ys =
    cv_if (cv_ispair cv_v) (cv_clos_to_bvl_code_split (cv_snd cv_v) (cv$Pair (cv_fst cv_v) cv_ys) cv_xs)
      (cv$Pair cv_xs cv_ys) -/
def cv_clos_to_bvl_code_split : cv → cv → cv → cv
  | cv_v, cv_xs, cv_ys =>
    cv_if (cv_ispair cv_v) (cv_clos_to_bvl_code_split (cv_snd cv_v) (cv.Pair (cv_fst cv_v) cv_ys) cv_xs)
      (cv.Pair cv_xs cv_ys)
  termination_by x _ _ => sizeOf x
  decreasing_by exact cv_snd_lt (by assumption)

/- HOL4: ∀v. (∀v0 v1.
         v = v0::v1 ⇒
         ∀v0' v1'.
           v1 = v0'::v1' ⇒
           ∀v. v = code_split v1' [v0] [v0'] ⇒
               ∀v0 v1. v = (v0,v1) ⇒ clos_to_bvl_code_sort_pre v0 ∧ clos_to_bvl_code_sort_pre v1) ⇒
      clos_to_bvl_code_sort_pre v -/
inductive clos_to_bvl_code_sort_pre : {α : Type} → List (Nat × α) → Prop where
  | rule1 : ∀ (v : List (Nat × α)),
        (∀ (v0 : Nat × α) (v1 : List (Nat × α)),
            v = v0 :: v1 →
              ∀ (v0' : Nat × α) (v1' : List (Nat × α)),
                v1 = v0' :: v1' →
                  ∀ (v : List (Nat × α) × List (Nat × α)),
                    v = code_split v1' [v0] [v0'] →
                      ∀ (v0 v1 : List (Nat × α)), v = (v0, v1) → clos_to_bvl_code_sort_pre v0) →
          (∀ (v0 : Nat × α) (v1 : List (Nat × α)),
              v = v0 :: v1 →
                ∀ (v0' : Nat × α) (v1' : List (Nat × α)),
                  v1 = v0' :: v1' →
                    ∀ (v : List (Nat × α) × List (Nat × α)),
                      v = code_split v1' [v0] [v0'] →
                        ∀ (v0 v1 : List (Nat × α)), v = (v0, v1) → clos_to_bvl_code_sort_pre v1) →
            clos_to_bvl_code_sort_pre v

/- HOL4: mk_add_const = (λx1 c2. if c2 = 0 then x1 else Op (IntOp Add) [x1; Op (IntOp (Const c2)) []]) -/
def mk_add_const : bvl.exp → Int → bvl.exp :=
  fun x1 c2 => if c2 = int_of_num 0 then x1 else bvl.Op (IntOp int_op.Add) [x1, bvl.Op (IntOp (Const c2)) []]

/- HOL4: mk_add =
  (λx1 x2.
     (let
        default = Op (IntOp Add) [x1; x2]
      in
        case dest_simple x2 of
          NONE =>
            (case case_op_const x1 of
               NONE => default
             | SOME v5 =>
               case case_op_const x2 of
                 NONE => default
               | SOME (op2,x21,n22) =>
                 case v5 of
                   (op1,x11,n12) =>
                     if op1 = IntOp Add ∧ op2 = IntOp Add then mk_add_const (Op (IntOp Add) [x11; x21]) (n22 + n12)
                     else if op1 = IntOp Add ∧ op2 = IntOp Sub then
                       Op (IntOp Sub) [Op (IntOp Sub) [x11; x21]; Op (IntOp (Const (n22 + n12))) []]
                     else if op1 = IntOp Sub ∧ op2 = IntOp Add then mk_add_const (Op (IntOp Sub) [x11; x21]) (n22 + n12)
                     else default)
        | SOME n2 =>
          case case_op_const x1 of
            NONE => (case dest_simple x1 of NONE => mk_add_const x1 n2 | SOME n1 => Op (IntOp (Const (n2 + n1))) [])
          | SOME (Label v13,x11,n12) => default
          | SOME (FFI v14,x11,n12) => default
          | SOME (IntOp (Const v24),x11,n12) => default
          | SOME (IntOp Add,x11,n12) => mk_add_const x11 (n2 + n12)
          | SOME (IntOp Sub,x11,n12) => Op (IntOp Sub) [x11; Op (IntOp (Const (n2 + n12))) []]
          | SOME (IntOp Mult,x11,n12) => default
          | SOME (IntOp Div,x11,n12) => default
          | SOME (IntOp Mod,x11,n12) => default
          | SOME (IntOp Less,x11,n12) => default
          | SOME (IntOp LessEq,x11,n12) => default
          | SOME (IntOp Greater,x11,n12) => default
          | SOME (IntOp GreaterEq,x11,n12) => default
          | SOME (IntOp (IsSmallnum v25),x11,n12) => default
          | SOME (IntOp (Smallnum v26),x11,n12) => default
          | SOME (WordOp v16,x11,n12) => default
          | SOME (BlockOp v17,x11,n12) => default
          | SOME (GlobOp v18,x11,n12) => default
          | SOME (MemOp v19,x11,n12) => default
          | SOME (Install,x11,n12) => default
          | SOME (ThunkOp v20,x11,n12) => default)) -/
def mk_add : bvl.exp → bvl.exp → bvl.exp :=
  fun x1 x2 =>
    let default := bvl.Op (IntOp int_op.Add) [x1, x2];
    match dest_simple x2 with
    | none =>
      (match case_op_const x1 with
      | none => default
      | some v5 =>
        match case_op_const x2 with
        | none => default
        | some v =>
          match v with
          | (op2, v3) =>
            match v3 with
            | (x21, n22) =>
              match v5 with
              | (op1, v1) =>
                match v1 with
                | (x11, n12) =>
                  if op1 = IntOp int_op.Add ∧ op2 = IntOp int_op.Add then
                    mk_add_const (bvl.Op (IntOp int_op.Add) [x11, x21]) (n22 + n12)
                  else
                    if op1 = IntOp int_op.Add ∧ op2 = IntOp int_op.Sub then
                      bvl.Op (IntOp int_op.Sub)
                        [bvl.Op (IntOp int_op.Sub) [x11, x21], bvl.Op (IntOp (Const (n22 + n12))) []]
                    else
                      if op1 = IntOp int_op.Sub ∧ op2 = IntOp int_op.Add then
                        mk_add_const (bvl.Op (IntOp int_op.Sub) [x11, x21]) (n22 + n12)
                      else default)
    | some n2 =>
      match case_op_const x1 with
      | none =>
        (match dest_simple x1 with
        | none => mk_add_const x1 n2
        | some n1 => bvl.Op (IntOp (Const (n2 + n1))) [])
      | some v =>
        match v with
        | (v1, v2) =>
          match v2 with
          | (x11, n12) =>
            match v1 with
            | .IntOp v15 =>
              (match v15 with
              | .Add => mk_add_const x11 (n2 + n12)
              | .Sub => bvl.Op (IntOp int_op.Sub) [x11, bvl.Op (IntOp (Const (n2 + n12))) []]
              | _ => default)
            | _ => default

/- HOL4: mk_sub =
  (λx1 x2.
     (let
        default = Op (IntOp Sub) [x1; x2]
      in
        case dest_simple x2 of
          NONE =>
            (case case_op_const x1 of
               NONE => default
             | SOME v5 =>
               case case_op_const x2 of
                 NONE => default
               | SOME (op2,x21,n22) =>
                 case v5 of
                   (op1,x11,n12) =>
                     if op1 = IntOp Add ∧ op2 = IntOp Add then
                       Op (IntOp Add) [Op (IntOp Sub) [x11; x21]; Op (IntOp (Const (n22 − n12))) []]
                     else if op1 = IntOp Add ∧ op2 = IntOp Sub then
                       Op (IntOp Sub) [Op (IntOp Add) [x11; x21]; Op (IntOp (Const (n22 − n12))) []]
                     else if op1 = IntOp Sub ∧ op2 = IntOp Add then mk_add_const (Op (IntOp Add) [x11; x21]) (n22 − n12)
                     else default)
        | SOME n2 =>
          case case_op_const x1 of
            NONE => (case dest_simple x1 of NONE => default | SOME n1 => Op (IntOp (Const (n2 − n1))) [])
          | SOME (Label v13,x11,n12) => default
          | SOME (FFI v14,x11,n12) => default
          | SOME (IntOp (Const v24),x11,n12) => default
          | SOME (IntOp Add,x11,n12) => Op (IntOp Sub) [x11; Op (IntOp (Const (n2 − n12))) []]
          | SOME (IntOp Sub,x11,n12) => mk_add_const x11 (n2 − n12)
          | SOME (IntOp Mult,x11,n12) => default
          | SOME (IntOp Div,x11,n12) => default
          | SOME (IntOp Mod,x11,n12) => default
          | SOME (IntOp Less,x11,n12) => default
          | SOME (IntOp LessEq,x11,n12) => default
          | SOME (IntOp Greater,x11,n12) => default
          | SOME (IntOp GreaterEq,x11,n12) => default
          | SOME (IntOp (IsSmallnum v25),x11,n12) => default
          | SOME (IntOp (Smallnum v26),x11,n12) => default
          | SOME (WordOp v16,x11,n12) => default
          | SOME (BlockOp v17,x11,n12) => default
          | SOME (GlobOp v18,x11,n12) => default
          | SOME (MemOp v19,x11,n12) => default
          | SOME (Install,x11,n12) => default
          | SOME (ThunkOp v20,x11,n12) => default)) -/
def mk_sub : bvl.exp → bvl.exp → bvl.exp :=
  fun x1 x2 =>
    let default := bvl.Op (IntOp int_op.Sub) [x1, x2];
    match dest_simple x2 with
    | none =>
      (match case_op_const x1 with
      | none => default
      | some v5 =>
        match case_op_const x2 with
        | none => default
        | some v =>
          match v with
          | (op2, v3) =>
            match v3 with
            | (x21, n22) =>
              match v5 with
              | (op1, v1) =>
                match v1 with
                | (x11, n12) =>
                  if op1 = IntOp int_op.Add ∧ op2 = IntOp int_op.Add then
                    bvl.Op (IntOp int_op.Add)
                      [bvl.Op (IntOp int_op.Sub) [x11, x21], bvl.Op (IntOp (Const (n22 - n12))) []]
                  else
                    if op1 = IntOp int_op.Add ∧ op2 = IntOp int_op.Sub then
                      bvl.Op (IntOp int_op.Sub)
                        [bvl.Op (IntOp int_op.Add) [x11, x21], bvl.Op (IntOp (Const (n22 - n12))) []]
                    else
                      if op1 = IntOp int_op.Sub ∧ op2 = IntOp int_op.Add then
                        mk_add_const (bvl.Op (IntOp int_op.Add) [x11, x21]) (n22 - n12)
                      else default)
    | some n2 =>
      match case_op_const x1 with
      | none =>
        (match dest_simple x1 with
        | none => default
        | some n1 => bvl.Op (IntOp (Const (n2 - n1))) [])
      | some v =>
        match v with
        | (v1, v2) =>
          match v2 with
          | (x11, n12) =>
            match v1 with
            | .IntOp v15 =>
              (match v15 with
              | .Add => bvl.Op (IntOp int_op.Sub) [x11, bvl.Op (IntOp (Const (n2 - n12))) []]
              | .Sub => mk_add_const x11 (n2 - n12)
              | _ => default)
            | _ => default

/- HOL4: mk_mul =
  (λx1 x2.
     (let
        default = Op (IntOp Mult) [x1; x2]
      in
        case dest_simple x2 of
          NONE =>
            (case case_op_const x1 of
               NONE => default
             | SOME v5 =>
               case case_op_const x2 of
                 NONE => default
               | SOME (op2,x21,n22) =>
                 case v5 of
                   (op1,x11,n12) =>
                     if op1 = IntOp Mult ∧ op2 = IntOp Mult then
                       Op (IntOp Mult) [Op (IntOp (Const (n22 * n12))) []; Op (IntOp Mult) [x11; x21]]
                     else default)
        | SOME n2 =>
          case case_op_const x1 of
            NONE =>
              (case dest_simple x1 of
                 NONE =>
                   if n2 = 1 then x1
                   else if n2 = -1 then
                     (let
                        default = Op (IntOp Sub) [x1; Op (IntOp (Const 0)) []]
                      in
                        case case_op_const x1 of
                          NONE => (case dest_simple x1 of NONE => default | SOME n1 => Op (IntOp (Const (-n1))) [])
                        | SOME (Label v13,x11,n12) => default
                        | SOME (FFI v14,x11,n12) => default
                        | SOME (IntOp (Const v24),x11,n12) => default
                        | SOME (IntOp Add,x11,n12) => Op (IntOp Sub) [x11; Op (IntOp (Const (-n12))) []]
                        | SOME (IntOp Sub,x11,n12) => mk_add_const x11 (-n12)
                        | SOME (IntOp Mult,x11,n12) => default
                        | SOME (IntOp Div,x11,n12) => default
                        | SOME (IntOp Mod,x11,n12) => default
                        | SOME (IntOp Less,x11,n12) => default
                        | SOME (IntOp LessEq,x11,n12) => default
                        | SOME (IntOp Greater,x11,n12) => default
                        | SOME (IntOp GreaterEq,x11,n12) => default
                        | SOME (IntOp (IsSmallnum v25),x11,n12) => default
                        | SOME (IntOp (Smallnum v26),x11,n12) => default
                        | SOME (WordOp v16,x11,n12) => default
                        | SOME (BlockOp v17,x11,n12) => default
                        | SOME (GlobOp v18,x11,n12) => default
                        | SOME (MemOp v19,x11,n12) => default
                        | SOME (Install,x11,n12) => default
                        | SOME (ThunkOp v20,x11,n12) => default)
                   else default
               | SOME n1 => Op (IntOp (Const (n2 * n1))) [])
          | SOME (Label v22,v5) => default
          | SOME (FFI v23,v5) => default
          | SOME (IntOp (Const v40),v5) => default
          | SOME (IntOp Add,v5) => default
          | SOME (IntOp Sub,v5) => default
          | SOME (IntOp Mult,x11,n12) => Op (IntOp Mult) [x11; Op (IntOp (Const (n2 * n12))) []]
          | SOME (IntOp Div,v5) => default
          | SOME (IntOp Mod,v5) => default
          | SOME (IntOp Less,v5) => default
          | SOME (IntOp LessEq,v5) => default
          | SOME (IntOp Greater,v5) => default
          | SOME (IntOp GreaterEq,v5) => default
          | SOME (IntOp (IsSmallnum v41),v5) => default
          | SOME (IntOp (Smallnum v42),v5) => default
          | SOME (WordOp v28,v5) => default
          | SOME (BlockOp v29,v5) => default
          | SOME (GlobOp v30,v5) => default
          | SOME (MemOp v31,v5) => default
          | SOME (Install,v5) => default
          | SOME (ThunkOp v32,v5) => default)) -/
def mk_mul : bvl.exp → bvl.exp → bvl.exp :=
  fun x1 x2 =>
    let default := bvl.Op (IntOp Mult) [x1, x2];
    match dest_simple x2 with
    | none =>
      (match case_op_const x1 with
      | none => default
      | some v5 =>
        match case_op_const x2 with
        | none => default
        | some v =>
          match v with
          | (op2, v3) =>
            match v3 with
            | (x21, n22) =>
              match v5 with
              | (op1, v1) =>
                match v1 with
                | (x11, n12) =>
                  if op1 = IntOp Mult ∧ op2 = IntOp Mult then
                    bvl.Op (IntOp Mult) [bvl.Op (IntOp (Const (n22 * n12))) [], bvl.Op (IntOp Mult) [x11, x21]]
                  else default)
    | some n2 =>
      match case_op_const x1 with
      | none =>
        (match dest_simple x1 with
        | none =>
          (if n2 = int_of_num 1 then x1
          else
            if n2 = -int_of_num 1 then
              let default := bvl.Op (IntOp int_op.Sub) [x1, bvl.Op (IntOp (Const (int_of_num 0))) []];
              match case_op_const x1 with
              | none =>
                (match dest_simple x1 with
                | none => default
                | some n1 => bvl.Op (IntOp (Const (-n1))) [])
              | some v =>
                match v with
                | (v1, v2) =>
                  match v2 with
                  | (x11, n12) =>
                    match v1 with
                    | .IntOp v15 =>
                      (match v15 with
                      | .Add => bvl.Op (IntOp int_op.Sub) [x11, bvl.Op (IntOp (Const (-n12))) []]
                      | .Sub => mk_add_const x11 (-n12)
                      | _ => default)
                    | _ => default
            else default)
        | some n1 => bvl.Op (IntOp (Const (n2 * n1))) [])
      | some v3 =>
        match v3 with
        | (v4, v5) =>
          match v4 with
          | .IntOp v27 =>
            (match v27 with
            | .Mult =>
              (match v5 with
              | (x11, n12) => bvl.Op (IntOp Mult) [x11, bvl.Op (IntOp (Const (n2 * n12))) []])
            | _ => default)
          | _ => default

/- HOL4: (∀env v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvl_const_compile_sing_pre env v0 ∧
        ∀v. v = compile_sing env v0 ⇒
            bvl_const_compile_sing_pre env v1 ∧ ∀v'. v' = compile_sing env v1 ⇒ bvl_const_compile_sing_pre env v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        bvl_const_compile_list_pre env v0 ∧
        ∀v. v = compile_list env v0 ⇒ bvl_const_compile_sing_pre (extract_list v ++ env) v1) ∧
     (∀v0. v = Raise v0 ⇒ bvl_const_compile_sing_pre env v0) ∧
     (∀v0 v1. v = Handle v0 v1 ⇒ bvl_const_compile_sing_pre env v0 ∧ bvl_const_compile_sing_pre (NONE::env) v1) ∧
     (∀v0. v = Tick v0 ⇒ bvl_const_compile_sing_pre env v0) ∧
     (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ bvl_const_compile_list_pre env v2) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvl_const_compile_list_pre env v1) ⇒
     bvl_const_compile_sing_pre env v) ∧
  ∀env v.
    (∀v0 v1. v = v0::v1 ⇒ bvl_const_compile_sing_pre env v0 ∧ bvl_const_compile_list_pre env v1) ⇒
    bvl_const_compile_list_pre env v -/
mutual
inductive bvl_const_compile_sing_pre : List (Option bvl.exp) → bvl.exp → Prop where
  | rule1 : ∀ (env : List (Option bvl.exp)) (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_const_compile_sing_pre env v0) →
          (∀ (v0 v1 v2 : bvl.exp),
              v = bvl.If v0 v1 v2 → ∀ (v : bvl.exp), v = compile_sing env v0 → bvl_const_compile_sing_pre env v1) →
            (∀ (v0 v1 v2 : bvl.exp),
                v = bvl.If v0 v1 v2 →
                  ∀ (v : bvl.exp),
                    v = compile_sing env v0 →
                      ∀ (v' : bvl.exp), v' = compile_sing env v1 → bvl_const_compile_sing_pre env v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_const_compile_list_pre env v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                    v = bvl.Let v0 v1 →
                      ∀ (v : List bvl.exp),
                        v = bvl_const.compile_list env v0 →
                          bvl_const_compile_sing_pre (APPEND (bvl_const.extract_list v) env) v1) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_const_compile_sing_pre env v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_const_compile_sing_pre env v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_const_compile_sing_pre (none :: env) v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_const_compile_sing_pre env v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 → bvl_const_compile_list_pre env v2) →
                            (∀ (v0 : closLang.op) (v1 : List bvl.exp),
                                v = bvl.Op v0 v1 → bvl_const_compile_list_pre env v1) →
                              bvl_const_compile_sing_pre env v
inductive bvl_const_compile_list_pre : List (Option bvl.exp) → List bvl.exp → Prop where
  | rule2 : ∀ (env : List (Option bvl.exp)) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_const_compile_sing_pre env v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_const_compile_list_pre env v1) →
            bvl_const_compile_list_pre env v
end

/- HOL4: (∀l d v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvl_handle_handle_adj_vars_pre l d v0 ∧ bvl_handle_handle_adj_vars_pre l d v1 ∧
        bvl_handle_handle_adj_vars_pre l d v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒ bvl_handle_handle_adj_vars1_pre l d v0 ∧ bvl_handle_handle_adj_vars_pre (l + LENGTH v0) d v1) ∧
     (∀v0. v = Raise v0 ⇒ bvl_handle_handle_adj_vars_pre l d v0) ∧
     (∀v0 v1. v = Handle v0 v1 ⇒ bvl_handle_handle_adj_vars_pre l d v0 ∧ bvl_handle_handle_adj_vars_pre (l + 1) d v1) ∧
     (∀v0. v = Tick v0 ⇒ bvl_handle_handle_adj_vars_pre l d v0) ∧
     (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ bvl_handle_handle_adj_vars1_pre l d v2) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvl_handle_handle_adj_vars1_pre l d v1) ⇒
     bvl_handle_handle_adj_vars_pre l d v) ∧
  ∀l d v.
    (∀v0 v1. v = v0::v1 ⇒ bvl_handle_handle_adj_vars_pre l d v0 ∧ bvl_handle_handle_adj_vars1_pre l d v1) ⇒
    bvl_handle_handle_adj_vars1_pre l d v -/
mutual
inductive bvl_handle_handle_adj_vars_pre : Nat → Nat → bvl.exp → Prop where
  | rule1 : ∀ (l d : Nat) (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_handle_handle_adj_vars_pre l d v0) →
          (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_handle_handle_adj_vars_pre l d v1) →
            (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_handle_handle_adj_vars_pre l d v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_handle_handle_adj_vars1_pre l d v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                    v = bvl.Let v0 v1 → bvl_handle_handle_adj_vars_pre (l + LENGTH v0) d v1) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_handle_handle_adj_vars_pre l d v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_handle_handle_adj_vars_pre l d v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_handle_handle_adj_vars_pre (l + (1 : Nat)) d v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_handle_handle_adj_vars_pre l d v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 → bvl_handle_handle_adj_vars1_pre l d v2) →
                            (∀ (v0 : closLang.op) (v1 : List bvl.exp),
                                v = bvl.Op v0 v1 → bvl_handle_handle_adj_vars1_pre l d v1) →
                              bvl_handle_handle_adj_vars_pre l d v
inductive bvl_handle_handle_adj_vars1_pre : Nat → Nat → List bvl.exp → Prop where
  | rule2 : ∀ (l d : Nat) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_handle_handle_adj_vars_pre l d v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_handle_handle_adj_vars1_pre l d v1) →
            bvl_handle_handle_adj_vars1_pre l d v
end

/- HOL4: (∀v. (∀v0 v1 v2.
          v = If v0 v1 v2 ⇒
          bvl_handle_handle_simp_pre v0 ∧ bvl_handle_handle_simp_pre v1 ∧ bvl_handle_handle_simp_pre v2) ∧
       (∀v0 v1. v = Let v0 v1 ⇒ bvl_handle_handle_simp_list_pre v0 ∧ bvl_handle_handle_simp_pre v1) ∧
       (∀v0. v = Raise v0 ⇒ bvl_handle_handle_simp_pre v0) ∧
       (∀v0 v1. v = Handle v0 v1 ⇒ bvl_handle_make_handle_pre v0 v1 0) ∧
       (∀v0. v = Tick v0 ⇒ bvl_handle_handle_simp_pre v0) ∧
       (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ bvl_handle_handle_simp_list_pre v2) ∧
       (∀v0 v1. v = Op v0 v1 ⇒ bvl_handle_handle_simp_list_pre v1) ⇒
       bvl_handle_handle_simp_pre v) ∧
  (∀v. (∀v0 v1. v = v0::v1 ⇒ bvl_handle_handle_simp_pre v0 ∧ bvl_handle_handle_simp_list_pre v1) ⇒
       bvl_handle_handle_simp_list_pre v) ∧
  ∀x1 x2 l.
    (∀v. v = dest_handle_Raise x1 ⇒
         (v = NONE ⇒
          ∀v. v = dest_handle_Let x1 ⇒
              (v = NONE ⇒
               ∀v. v = dest_handle_If x1 ⇒
                   (v = NONE ⇒ bvl_handle_handle_simp_pre x1 ∧ bvl_handle_handle_simp_pre x2) ∧
                   ∀v0.
                     v = SOME v0 ⇒
                     (∀v0'.
                        v0 = INL v0' ⇒
                        ∀v0'' v1.
                          v0' = (v0'',v1) ⇒
                          ∀v0' v1'.
                            v1 = (v0',v1') ⇒
                            bvl_handle_handle_simp_pre v0'' ∧ bvl_handle_make_handle_pre v0' x2 l ∧
                            bvl_handle_handle_simp_pre v1') ∧
                     ∀v0'.
                       v0 = INR v0' ⇒
                       ∀v0'' v1.
                         v0' = (v0'',v1) ⇒
                         ∀v0' v1'.
                           v1 = (v0',v1') ⇒
                           bvl_handle_handle_simp_pre v0'' ∧ bvl_handle_handle_simp_pre v0' ∧
                           bvl_handle_make_handle_pre v1' x2 l) ∧
              ∀v0.
                v = SOME v0 ⇒
                ∀v0' v1.
                  v0 = (v0',v1) ⇒
                  bvl_handle_handle_simp_list_pre v0' ∧ bvl_handle_make_handle_pre v1 x2 (l + LENGTH v0')) ∧
         ∀v0. v = SOME v0 ⇒ bvl_handle_handle_simp_pre x2) ⇒
    bvl_handle_make_handle_pre x1 x2 l -/
mutual
inductive bvl_handle_handle_simp_pre : bvl.exp → Prop where
  | rule1 : ∀ (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_handle_handle_simp_pre v0) →
          (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_handle_handle_simp_pre v1) →
            (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_handle_handle_simp_pre v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_handle_handle_simp_list_pre v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_handle_handle_simp_pre v1) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_handle_handle_simp_pre v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_handle_make_handle_pre v0 v1 0) →
                      (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_handle_handle_simp_pre v0) →
                        (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                            v = bvl.Call v0 v1 v2 → bvl_handle_handle_simp_list_pre v2) →
                          (∀ (v0 : closLang.op) (v1 : List bvl.exp),
                              v = bvl.Op v0 v1 → bvl_handle_handle_simp_list_pre v1) →
                            bvl_handle_handle_simp_pre v
inductive bvl_handle_handle_simp_list_pre : List bvl.exp → Prop where
  | rule2 : ∀ (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_handle_handle_simp_pre v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_handle_handle_simp_list_pre v1) →
            bvl_handle_handle_simp_list_pre v
inductive bvl_handle_make_handle_pre : bvl.exp → bvl.exp → Nat → Prop where
  | rule3 : ∀ (x1 x2 : bvl.exp) (l : Nat),
        (∀ (v : Option bvl.exp),
            v = dest_handle_Raise x1 →
              v = none →
                ∀ (v : Option (List bvl.exp × bvl.exp)),
                  v = dest_handle_Let x1 →
                    v = none →
                      ∀ (v : Option (bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp)),
                        v = dest_handle_If x1 → v = none → bvl_handle_handle_simp_pre x1) →
          (∀ (v : Option bvl.exp),
              v = dest_handle_Raise x1 →
                v = none →
                  ∀ (v : Option (List bvl.exp × bvl.exp)),
                    v = dest_handle_Let x1 →
                      v = none →
                        ∀ (v : Option (bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp)),
                          v = dest_handle_If x1 → v = none → bvl_handle_handle_simp_pre x2) →
            (∀ (v : Option bvl.exp),
                v = dest_handle_Raise x1 →
                  v = none →
                    ∀ (v : Option (List bvl.exp × bvl.exp)),
                      v = dest_handle_Let x1 →
                        v = none →
                          ∀ (v : Option (bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp)),
                            v = dest_handle_If x1 →
                              ∀ (v0 : bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp),
                                v = some v0 →
                                  ∀ (v0' : bvl.exp × bvl.exp × bvl.exp),
                                    v0 = Sum.inl v0' →
                                      ∀ (v0'' : bvl.exp) (v1 : bvl.exp × bvl.exp),
                                        v0' = (v0'', v1) →
                                          ∀ (v0' v1' : bvl.exp), v1 = (v0', v1') → bvl_handle_handle_simp_pre v0'') →
              (∀ (v : Option bvl.exp),
                  v = dest_handle_Raise x1 →
                    v = none →
                      ∀ (v : Option (List bvl.exp × bvl.exp)),
                        v = dest_handle_Let x1 →
                          v = none →
                            ∀ (v : Option (bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp)),
                              v = dest_handle_If x1 →
                                ∀ (v0 : bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp),
                                  v = some v0 →
                                    ∀ (v0' : bvl.exp × bvl.exp × bvl.exp),
                                      v0 = Sum.inl v0' →
                                        ∀ (v0'' : bvl.exp) (v1 : bvl.exp × bvl.exp),
                                          v0' = (v0'', v1) →
                                            ∀ (v0' v1' : bvl.exp), v1 = (v0', v1') → bvl_handle_make_handle_pre v0' x2 l) →
                (∀ (v : Option bvl.exp),
                    v = dest_handle_Raise x1 →
                      v = none →
                        ∀ (v : Option (List bvl.exp × bvl.exp)),
                          v = dest_handle_Let x1 →
                            v = none →
                              ∀ (v : Option (bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp)),
                                v = dest_handle_If x1 →
                                  ∀ (v0 : bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp),
                                    v = some v0 →
                                      ∀ (v0' : bvl.exp × bvl.exp × bvl.exp),
                                        v0 = Sum.inl v0' →
                                          ∀ (v0'' : bvl.exp) (v1 : bvl.exp × bvl.exp),
                                            v0' = (v0'', v1) →
                                              ∀ (v0' v1' : bvl.exp), v1 = (v0', v1') → bvl_handle_handle_simp_pre v1') →
                  (∀ (v : Option bvl.exp),
                      v = dest_handle_Raise x1 →
                        v = none →
                          ∀ (v : Option (List bvl.exp × bvl.exp)),
                            v = dest_handle_Let x1 →
                              v = none →
                                ∀ (v : Option (bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp)),
                                  v = dest_handle_If x1 →
                                    ∀ (v0 : bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp),
                                      v = some v0 →
                                        ∀ (v0' : bvl.exp × bvl.exp × bvl.exp),
                                          v0 = Sum.inr v0' →
                                            ∀ (v0'' : bvl.exp) (v1 : bvl.exp × bvl.exp),
                                              v0' = (v0'', v1) →
                                                ∀ (v0' v1' : bvl.exp), v1 = (v0', v1') → bvl_handle_handle_simp_pre v0'') →
                    (∀ (v : Option bvl.exp),
                        v = dest_handle_Raise x1 →
                          v = none →
                            ∀ (v : Option (List bvl.exp × bvl.exp)),
                              v = dest_handle_Let x1 →
                                v = none →
                                  ∀ (v : Option (bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp)),
                                    v = dest_handle_If x1 →
                                      ∀ (v0 : bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp),
                                        v = some v0 →
                                          ∀ (v0' : bvl.exp × bvl.exp × bvl.exp),
                                            v0 = Sum.inr v0' →
                                              ∀ (v0'' : bvl.exp) (v1 : bvl.exp × bvl.exp),
                                                v0' = (v0'', v1) →
                                                  ∀ (v0' v1' : bvl.exp), v1 = (v0', v1') → bvl_handle_handle_simp_pre v0') →
                      (∀ (v : Option bvl.exp),
                          v = dest_handle_Raise x1 →
                            v = none →
                              ∀ (v : Option (List bvl.exp × bvl.exp)),
                                v = dest_handle_Let x1 →
                                  v = none →
                                    ∀ (v : Option (bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp)),
                                      v = dest_handle_If x1 →
                                        ∀ (v0 : bvl.exp × bvl.exp × bvl.exp ⊕ bvl.exp × bvl.exp × bvl.exp),
                                          v = some v0 →
                                            ∀ (v0' : bvl.exp × bvl.exp × bvl.exp),
                                              v0 = Sum.inr v0' →
                                                ∀ (v0'' : bvl.exp) (v1 : bvl.exp × bvl.exp),
                                                  v0' = (v0'', v1) →
                                                    ∀ (v0' v1' : bvl.exp),
                                                      v1 = (v0', v1') → bvl_handle_make_handle_pre v1' x2 l) →
                        (∀ (v : Option bvl.exp),
                            v = dest_handle_Raise x1 →
                              v = none →
                                ∀ (v : Option (List bvl.exp × bvl.exp)),
                                  v = dest_handle_Let x1 →
                                    ∀ (v0 : List bvl.exp × bvl.exp),
                                      v = some v0 →
                                        ∀ (v0' : List bvl.exp) (v1 : bvl.exp),
                                          v0 = (v0', v1) → bvl_handle_handle_simp_list_pre v0') →
                          (∀ (v : Option bvl.exp),
                              v = dest_handle_Raise x1 →
                                v = none →
                                  ∀ (v : Option (List bvl.exp × bvl.exp)),
                                    v = dest_handle_Let x1 →
                                      ∀ (v0 : List bvl.exp × bvl.exp),
                                        v = some v0 →
                                          ∀ (v0' : List bvl.exp) (v1 : bvl.exp),
                                            v0 = (v0', v1) → bvl_handle_make_handle_pre v1 x2 (l + LENGTH v0')) →
                            (∀ (v : Option bvl.exp),
                                v = dest_handle_Raise x1 → ∀ (v0 : bvl.exp), v = some v0 → bvl_handle_handle_simp_pre x2) →
                              bvl_handle_make_handle_pre x1 x2 l
end

/- HOL4: ∀cut_size e acc.
    (∀v. v = dest_Seq e ⇒
         ∀v0.
           v = SOME v0 ⇒
           ∀v0' v1.
             v0 = (v0',v1) ⇒
             bvl_handle_compile_seqs_pre cut_size v1 acc ∧
             bvl_handle_compile_seqs_pre cut_size v0' (SOME (compile_seqs cut_size v1 acc))) ⇒
    bvl_handle_compile_seqs_pre cut_size e acc -/
inductive bvl_handle_compile_seqs_pre : Nat → bvl.exp → Option bvl.exp → Prop where
  | rule1 : ∀ (cut_size : Nat) (e : bvl.exp) (acc : Option bvl.exp),
        (∀ (v : Option (bvl.exp × bvl.exp)),
            v = dest_Seq e →
              ∀ (v0 : bvl.exp × bvl.exp),
                v = some v0 → ∀ (v0' v1 : bvl.exp), v0 = (v0', v1) → bvl_handle_compile_seqs_pre cut_size v1 acc) →
          (∀ (v : Option (bvl.exp × bvl.exp)),
              v = dest_Seq e →
                ∀ (v0 : bvl.exp × bvl.exp),
                  v = some v0 →
                    ∀ (v0' v1 : bvl.exp),
                      v0 = (v0', v1) → bvl_handle_compile_seqs_pre cut_size v0' (some (compile_seqs cut_size v1 acc))) →
            bvl_handle_compile_seqs_pre cut_size e acc

/- HOL4: ∀ts list v.
    (∀v0 v1.
       v = Op v0 v1 ⇒
       ∀v. v = get_bin_args (Op v0 v1) ⇒
           ∀v0'.
             v = SOME v0' ⇒
             ∀v0'' v1.
               v0' = (v0'',v1) ⇒
               (v0 = BlockOp ListAppend ⇒ bvi_tailrec_term_ok_any_pre ts T v0'' ∧ bvi_tailrec_term_ok_any_pre ts T v1) ∧
               (v0 ≠ BlockOp ListAppend ⇒
                list ∨ ¬is_arith v0 ⇒
                list ∨ ¬is_rel v0 ⇒
                v0 = BlockOp (Cons 0) ⇒
                bvi_tailrec_term_ok_any_pre ts T v0'' ∧ bvi_tailrec_term_ok_any_pre ts F v1)) ⇒
    bvi_tailrec_term_ok_any_pre ts list v -/
inductive bvi_tailrec_term_ok_any_pre : List v_ty → Prop → bvi.exp → Prop where
  | rule1 : ∀ (ts : List v_ty) (list : Prop) (v : bvi.exp),
        (∀ (v0 : closLang.op) (v1 : List bvi.exp),
            v = bvi.Op v0 v1 →
              ∀ (v : Option (bvi.exp × bvi.exp)),
                v = get_bin_args (bvi.Op v0 v1) →
                  ∀ (v0' : bvi.exp × bvi.exp),
                    v = some v0' →
                      ∀ (v0'' v1 : bvi.exp),
                        v0' = (v0'', v1) → v0 = BlockOp ListAppend → bvi_tailrec_term_ok_any_pre ts True v0'') →
          (∀ (v0 : closLang.op) (v1 : List bvi.exp),
              v = bvi.Op v0 v1 →
                ∀ (v : Option (bvi.exp × bvi.exp)),
                  v = get_bin_args (bvi.Op v0 v1) →
                    ∀ (v0' : bvi.exp × bvi.exp),
                      v = some v0' →
                        ∀ (v0'' v1 : bvi.exp),
                          v0' = (v0'', v1) → v0 = BlockOp ListAppend → bvi_tailrec_term_ok_any_pre ts True v1) →
            (∀ (v0 : closLang.op) (v1 : List bvi.exp),
                v = bvi.Op v0 v1 →
                  ∀ (v : Option (bvi.exp × bvi.exp)),
                    v = get_bin_args (bvi.Op v0 v1) →
                      ∀ (v0' : bvi.exp × bvi.exp),
                        v = some v0' →
                          ∀ (v0'' v1 : bvi.exp),
                            v0' = (v0'', v1) →
                              ¬v0 = BlockOp ListAppend →
                                list ∨ ¬is_arith v0 →
                                  list ∨ ¬is_rel v0 →
                                    v0 = BlockOp (closLang.Cons 0) → bvi_tailrec_term_ok_any_pre ts True v0'') →
              (∀ (v0 : closLang.op) (v1 : List bvi.exp),
                  v = bvi.Op v0 v1 →
                    ∀ (v : Option (bvi.exp × bvi.exp)),
                      v = get_bin_args (bvi.Op v0 v1) →
                        ∀ (v0' : bvi.exp × bvi.exp),
                          v = some v0' →
                            ∀ (v0'' v1 : bvi.exp),
                              v0' = (v0'', v1) →
                                ¬v0 = BlockOp ListAppend →
                                  list ∨ ¬is_arith v0 →
                                    list ∨ ¬is_rel v0 →
                                      v0 = BlockOp (closLang.Cons 0) → bvi_tailrec_term_ok_any_pre ts False v1) →
                bvi_tailrec_term_ok_any_pre ts list v

/- HOL4: (∀ts loc v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvi_tailrec_scan_expr_sing_pre ts loc v0 ∧
        ∀v. v = scan_expr_sing ts loc v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              ∀v0' v1''.
                v1' = (v0',v1'') ⇒
                ∀v0' v1'³'.
                  v1'' = (v0',v1'³') ⇒
                  bvi_tailrec_scan_expr_sing_pre v0 loc v1 ∧
                  ∀v. v = scan_expr_sing v0 loc v1 ⇒
                      ∀v0' v1.
                        v = (v0',v1) ⇒
                        ∀v0' v1'.
                          v1 = (v0',v1') ⇒ ∀v0'' v1''. v1' = (v0'',v1'') ⇒ bvi_tailrec_scan_expr_sing_pre v0 loc v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        bvi_tailrec_scan_expr_list_pre ts loc v0 ∧
        ∀v. v = scan_expr_list ts loc v0 ⇒
            ∀v'.
              v' = MAP (FST ∘ SND) v ⇒
              ∀v''.
                v'' = (let v4 = LAST1 v in case v4 of NONE => ts | SOME v5 => FST v5) ⇒
                bvi_tailrec_scan_expr_sing_pre (v' ++ v'') loc v1) ∧
     (∀v0. v = Tick v0 ⇒ bvi_tailrec_scan_expr_sing_pre ts loc v0) ⇒
     bvi_tailrec_scan_expr_sing_pre ts loc v) ∧
  ∀ts loc v.
    (∀v0 v1.
       v = v0::v1 ⇒
       bvi_tailrec_scan_expr_sing_pre ts loc v0 ∧
       ∀v. v = scan_expr_sing ts loc v0 ⇒
           ∀v0 v1'.
             v = (v0,v1') ⇒
             ∀v0' v1''. v1' = (v0',v1'') ⇒ ∀v0' v1'³'. v1'' = (v0',v1'³') ⇒ bvi_tailrec_scan_expr_list_pre v0 loc v1) ⇒
    bvi_tailrec_scan_expr_list_pre ts loc v -/
mutual
inductive bvi_tailrec_scan_expr_sing_pre : List v_ty → Nat → bvi.exp → Prop where
  | rule1 : ∀ (ts : List v_ty) (loc : Nat) (v : bvi.exp),
        (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_tailrec_scan_expr_sing_pre ts loc v0) →
          (∀ (v0 v1 v2 : bvi.exp),
              v = bvi.If v0 v1 v2 →
                ∀ (v : List v_ty × v_ty × Prop × Option assoc_op),
                  v = scan_expr_sing ts loc v0 →
                    ∀ (v0 : List v_ty) (v1' : v_ty × Prop × Option assoc_op),
                      v = (v0, v1') →
                        ∀ (v0' : v_ty) (v1'' : Prop × Option assoc_op),
                          v1' = (v0', v1'') →
                            ∀ (v0' : Prop) (v1''' : Option assoc_op),
                              v1'' = (v0', v1''') → bvi_tailrec_scan_expr_sing_pre v0 loc v1) →
            (∀ (v0 v1 v2 : bvi.exp),
                v = bvi.If v0 v1 v2 →
                  ∀ (v : List v_ty × v_ty × Prop × Option assoc_op),
                    v = scan_expr_sing ts loc v0 →
                      ∀ (v0 : List v_ty) (v1' : v_ty × Prop × Option assoc_op),
                        v = (v0, v1') →
                          ∀ (v0' : v_ty) (v1'' : Prop × Option assoc_op),
                            v1' = (v0', v1'') →
                              ∀ (v0' : Prop) (v1''' : Option assoc_op),
                                v1'' = (v0', v1''') →
                                  ∀ (v : List v_ty × v_ty × Prop × Option assoc_op),
                                    v = scan_expr_sing v0 loc v1 →
                                      ∀ (v0' : List v_ty) (v1 : v_ty × Prop × Option assoc_op),
                                        v = (v0', v1) →
                                          ∀ (v0' : v_ty) (v1' : Prop × Option assoc_op),
                                            v1 = (v0', v1') →
                                              ∀ (v0'' : Prop) (v1'' : Option assoc_op),
                                                v1' = (v0'', v1'') → bvi_tailrec_scan_expr_sing_pre v0 loc v2) →
              (∀ (v0 : List bvi.exp) (v1 : bvi.exp), v = bvi.Let v0 v1 → bvi_tailrec_scan_expr_list_pre ts loc v0) →
                (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                    v = bvi.Let v0 v1 →
                      ∀ (v : List (List v_ty × v_ty × Prop × Option assoc_op)),
                        v = scan_expr_list ts loc v0 →
                          ∀ (v' : List v_ty),
                            v' = MAP ((Prod.fst : v_ty × Prop × Option assoc_op → v_ty) ∘ Prod.snd) v →
                              ∀ (v'' : List v_ty),
                                (v'' =
                                    let v4 := LAST1 v;
                                    match v4 with
                                    | none => ts
                                    | some v5 => Prod.fst v5) →
                                  bvi_tailrec_scan_expr_sing_pre (APPEND v' v'') loc v1) →
                  (∀ (v0 : bvi.exp), v = bvi.Tick v0 → bvi_tailrec_scan_expr_sing_pre ts loc v0) →
                    bvi_tailrec_scan_expr_sing_pre ts loc v
inductive bvi_tailrec_scan_expr_list_pre : List v_ty → Nat → List bvi.exp → Prop where
  | rule2 : ∀ (ts : List v_ty) (loc : Nat) (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_tailrec_scan_expr_sing_pre ts loc v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp),
              v = v0 :: v1 →
                ∀ (v : List v_ty × v_ty × Prop × Option assoc_op),
                  v = scan_expr_sing ts loc v0 →
                    ∀ (v0 : List v_ty) (v1' : v_ty × Prop × Option assoc_op),
                      v = (v0, v1') →
                        ∀ (v0' : v_ty) (v1'' : Prop × Option assoc_op),
                          v1' = (v0', v1'') →
                            ∀ (v0' : Prop) (v1''' : Option assoc_op),
                              v1'' = (v0', v1''') → bvi_tailrec_scan_expr_list_pre v0 loc v1) →
            bvi_tailrec_scan_expr_list_pre ts loc v
end

/- HOL4: ∀loc next opr acc ts v.
    (∀v0 v1 v2.
       v = If v0 v1 v2 ⇒
       ∀v. v = FST (scan_expr_sing ts loc v0) ⇒
           bvi_tailrec_rewrite_pre loc next opr acc v v1 ∧
           ∀v'.
             v' = rewrite loc next opr acc v v1 ⇒ ∀v0 v1'. v' = (v0,v1') ⇒ bvi_tailrec_rewrite_pre loc next opr acc v v2) ∧
    (∀v0 v1.
       v = Let v0 v1 ⇒
       ∀v. v = scan_expr_list ts loc v0 ⇒
           ∀v'.
             v' = MAP (FST ∘ SND) v ⇒
             ∀v''.
               v'' = (let v4 = LAST1 v in case v4 of NONE => ts | SOME v5 => FST v5) ⇒
               bvi_tailrec_rewrite_pre loc next opr (acc + LENGTH v0) (v' ++ v'') v1) ∧
    (∀v0. v = Tick v0 ⇒ bvi_tailrec_rewrite_pre loc next opr acc ts v0) ⇒
    bvi_tailrec_rewrite_pre loc next opr acc ts v -/
inductive bvi_tailrec_rewrite_pre : Nat → Nat → assoc_op → Nat → List v_ty → bvi.exp → Prop where
  | rule1 : ∀ (loc next : Nat) (opr : assoc_op) (acc : Nat) (ts : List v_ty) (v : bvi.exp),
        (∀ (v0 v1 v2 : bvi.exp),
            v = bvi.If v0 v1 v2 →
              ∀ (v : List v_ty), v = Prod.fst (scan_expr_sing ts loc v0) → bvi_tailrec_rewrite_pre loc next opr acc v v1) →
          (∀ (v0 v1 v2 : bvi.exp),
              v = bvi.If v0 v1 v2 →
                ∀ (v : List v_ty),
                  v = Prod.fst (scan_expr_sing ts loc v0) →
                    ∀ (v' : Prop × bvi.exp),
                      v' = rewrite loc next opr acc v v1 →
                        ∀ (v0 : Prop) (v1' : bvi.exp), v' = (v0, v1') → bvi_tailrec_rewrite_pre loc next opr acc v v2) →
            (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                v = bvi.Let v0 v1 →
                  ∀ (v : List (List v_ty × v_ty × Prop × Option assoc_op)),
                    v = scan_expr_list ts loc v0 →
                      ∀ (v' : List v_ty),
                        v' = MAP ((Prod.fst : v_ty × Prop × Option assoc_op → v_ty) ∘ Prod.snd) v →
                          ∀ (v'' : List v_ty),
                            (v'' =
                                let v4 := LAST1 v;
                                match v4 with
                                | none => ts
                                | some v5 => Prod.fst v5) →
                              bvi_tailrec_rewrite_pre loc next opr (acc + LENGTH v0) (APPEND v' v'') v1) →
              (∀ (v0 : bvi.exp), v = bvi.Tick v0 → bvi_tailrec_rewrite_pre loc next opr acc ts v0) →
                bvi_tailrec_rewrite_pre loc next opr acc ts v

/- HOL4: (∀loc v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvi_tailrec_has_rec_sing_pre loc v1 ∧ (¬has_rec_sing loc v1 ⇒ bvi_tailrec_has_rec_sing_pre loc v2)) ∧
     (∀v0 v1. v = Let v0 v1 ⇒ bvi_tailrec_has_rec_sing_pre loc v1) ∧
     (∀v0. v = Tick v0 ⇒ bvi_tailrec_has_rec_sing_pre loc v0) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ ¬EXISTS (is_rec loc) v1 ⇒ bvi_tailrec_has_rec_list_pre loc v1) ⇒
     bvi_tailrec_has_rec_sing_pre loc v) ∧
  ∀loc v.
    (∀v0 v1.
       v = v0::v1 ⇒ bvi_tailrec_has_rec_sing_pre loc v0 ∧ (¬has_rec_sing loc v0 ⇒ bvi_tailrec_has_rec_list_pre loc v1)) ⇒
    bvi_tailrec_has_rec_list_pre loc v -/
mutual
inductive bvi_tailrec_has_rec_sing_pre : Nat → bvi.exp → Prop where
  | rule1 : ∀ (loc : Nat) (v : bvi.exp),
        (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_tailrec_has_rec_sing_pre loc v1) →
          (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → ¬has_rec_sing loc v1 → bvi_tailrec_has_rec_sing_pre loc v2) →
            (∀ (v0 : List bvi.exp) (v1 : bvi.exp), v = bvi.Let v0 v1 → bvi_tailrec_has_rec_sing_pre loc v1) →
              (∀ (v0 : bvi.exp), v = bvi.Tick v0 → bvi_tailrec_has_rec_sing_pre loc v0) →
                (∀ (v0 : closLang.op) (v1 : List bvi.exp),
                    v = bvi.Op v0 v1 → ¬EXISTS (is_rec loc) v1 → bvi_tailrec_has_rec_list_pre loc v1) →
                  bvi_tailrec_has_rec_sing_pre loc v
inductive bvi_tailrec_has_rec_list_pre : Nat → List bvi.exp → Prop where
  | rule2 : ∀ (loc : Nat) (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_tailrec_has_rec_sing_pre loc v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp),
              v = v0 :: v1 → ¬has_rec_sing loc v0 → bvi_tailrec_has_rec_list_pre loc v1) →
            bvi_tailrec_has_rec_list_pre loc v
end

/- HOL4: ∀next v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0'' v1''.
           v1' = (v0'',v1'') ⇒
           ∀v0'³' v1'³'.
             v1'' = (v0'³',v1'³') ⇒
             ∀v. v = compile_exp v0' next v0'' v0'³' ⇒
                 (v = NONE ⇒ bvi_tailrec_compile_each_pre next v1) ∧
                 ∀v0.
                   v = SOME v0 ⇒
                   ∀v0' v1'. v0 = (v0',v1') ⇒ bvi_tailrec_compile_each_pre (next + bvl_to_bvi_namespaces) v1) ⇒
    bvi_tailrec_compile_each_pre next v -/
inductive bvi_tailrec_compile_each_pre : Nat → List (Nat × Nat × bvi.exp × metadata) → Prop where
  | rule1 : ∀ (next : Nat) (v : List (Nat × Nat × bvi.exp × metadata)),
        (∀ (v0 : Nat × Nat × bvi.exp × metadata) (v1 : List (Nat × Nat × bvi.exp × metadata)),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : Nat × bvi.exp × metadata),
                v0 = (v0', v1') →
                  ∀ (v0'' : Nat) (v1'' : bvi.exp × metadata),
                    v1' = (v0'', v1'') →
                      ∀ (v0''' : bvi.exp) (v1''' : metadata),
                        v1'' = (v0''', v1''') →
                          ∀ (v : Option (bvi.exp × bvi.exp)),
                            v = bvi_tailrec.compile_exp v0' next v0'' v0''' →
                              v = none → bvi_tailrec_compile_each_pre next v1) →
          (∀ (v0 : Nat × Nat × bvi.exp × metadata) (v1 : List (Nat × Nat × bvi.exp × metadata)),
              v = v0 :: v1 →
                ∀ (v0' : Nat) (v1' : Nat × bvi.exp × metadata),
                  v0 = (v0', v1') →
                    ∀ (v0'' : Nat) (v1'' : bvi.exp × metadata),
                      v1' = (v0'', v1'') →
                        ∀ (v0''' : bvi.exp) (v1''' : metadata),
                          v1'' = (v0''', v1''') →
                            ∀ (v : Option (bvi.exp × bvi.exp)),
                              v = bvi_tailrec.compile_exp v0' next v0'' v0''' →
                                ∀ (v0 : bvi.exp × bvi.exp),
                                  v = some v0 →
                                    ∀ (v0' v1' : bvi.exp),
                                      v0 = (v0', v1') → bvi_tailrec_compile_each_pre (next + bvl_to_bvi_namespaces) v1) →
            bvi_tailrec_compile_each_pre next v

/- HOL4: (∀env d v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvi_let_compile_sing_pre env d v0 ∧ bvi_let_compile_sing_pre env d v1 ∧ bvi_let_compile_sing_pre env d v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        ∀v. v = LENGTH v0 ⇒
            (v ≠ 0 ⇒
             ∀v'.
               v' = v − 1 ⇒
               (v1 = Var v' ⇒
                (v0 ≠ [] ∧ bvi_let_compile_list_pre env d (FRONT v0)) ∧
                ∀v''.
                  v'' = compile_list env d (FRONT v0) ⇒
                  v0 ≠ [] ∧ bvi_let_compile_sing_pre (MAP ($+ v') env) (d + v') (LAST v0)) ∧
               (v1 ≠ Var v' ⇒
                bvi_let_compile_list_pre env d v0 ∧
                ∀v. v = compile_list env d v0 ⇒ bvi_let_compile_sing_pre (extract_list v ++ env) d v1)) ∧
            (v = 0 ⇒ bvi_let_compile_sing_pre env d v1)) ∧ (∀v0. v = Raise v0 ⇒ bvi_let_compile_sing_pre env d v0) ∧
     (∀v0. v = Tick v0 ⇒ bvi_let_compile_sing_pre env d v0) ∧
     (∀v0 v1 v2 v3.
        v = Call v0 v1 v2 v3 ⇒
        bvi_let_compile_list_pre env d v2 ∧ ∀v0. v3 = SOME v0 ⇒ bvi_let_compile_sing_pre (0::env) d v0) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvi_let_compile_list_pre env d v1) ∧
     (∀v0 v1 v2 v3 v4.
        v = LetCall v0 v1 v2 v3 v4 ⇒
        bvi_let_compile_list_pre env d v3 ∧ bvi_let_compile_sing_pre (REPLICATE v0 0 ++ env) d v4) ∧
     (∀v0. v = Return v0 ⇒ bvi_let_compile_list_pre env d v0) ⇒
     bvi_let_compile_sing_pre env d v) ∧
  ∀env d v.
    (∀v0 v1. v = v0::v1 ⇒ bvi_let_compile_sing_pre env d v0 ∧ bvi_let_compile_list_pre env d v1) ⇒
    bvi_let_compile_list_pre env d v -/
mutual
inductive bvi_let_compile_sing_pre : List Nat → Nat → bvi.exp → Prop where
  | rule1 : ∀ (env : List Nat) (d : Nat) (v : bvi.exp),
        (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_let_compile_sing_pre env d v0) →
          (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_let_compile_sing_pre env d v1) →
            (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_let_compile_sing_pre env d v2) →
              (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                  v = bvi.Let v0 v1 →
                    ∀ (v : Nat), v = LENGTH v0 → ¬v = 0 → ∀ (v' : Nat), v' = v - (1 : Nat) → v1 = bvi.Var v' → ¬v0 = []) →
                (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                    v = bvi.Let v0 v1 →
                      ∀ (v : Nat),
                        v = LENGTH v0 →
                          ¬v = 0 →
                            ∀ (v' : Nat),
                              v' = v - (1 : Nat) → v1 = bvi.Var v' → bvi_let_compile_list_pre env d (FRONT v0)) →
                  (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                      v = bvi.Let v0 v1 →
                        ∀ (v : Nat),
                          v = LENGTH v0 →
                            ¬v = 0 →
                              ∀ (v' : Nat),
                                v' = v - (1 : Nat) →
                                  v1 = bvi.Var v' →
                                    ∀ (v'' : List bvi.exp), v'' = bvi_let.compile_list env d (FRONT v0) → ¬v0 = []) →
                    (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                        v = bvi.Let v0 v1 →
                          ∀ (v : Nat),
                            v = LENGTH v0 →
                              ¬v = 0 →
                                ∀ (v' : Nat),
                                  v' = v - (1 : Nat) →
                                    v1 = bvi.Var v' →
                                      ∀ (v'' : List bvi.exp),
                                        v'' = bvi_let.compile_list env d (FRONT v0) →
                                          bvi_let_compile_sing_pre (MAP (HAdd.hAdd v') env) (d + v') (LAST v0)) →
                      (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                          v = bvi.Let v0 v1 →
                            ∀ (v : Nat),
                              v = LENGTH v0 →
                                ¬v = 0 →
                                  ∀ (v' : Nat), v' = v - (1 : Nat) → ¬v1 = bvi.Var v' → bvi_let_compile_list_pre env d v0) →
                        (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                            v = bvi.Let v0 v1 →
                              ∀ (v : Nat),
                                v = LENGTH v0 →
                                  ¬v = 0 →
                                    ∀ (v' : Nat),
                                      v' = v - (1 : Nat) →
                                        ¬v1 = bvi.Var v' →
                                          ∀ (v : List bvi.exp),
                                            v = bvi_let.compile_list env d v0 →
                                              bvi_let_compile_sing_pre (APPEND (bvi_let.extract_list v) env) d v1) →
                          (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                              v = bvi.Let v0 v1 → ∀ (v : Nat), v = LENGTH v0 → v = 0 → bvi_let_compile_sing_pre env d v1) →
                            (∀ (v0 : bvi.exp), v = bvi.Raise v0 → bvi_let_compile_sing_pre env d v0) →
                              (∀ (v0 : bvi.exp), v = bvi.Tick v0 → bvi_let_compile_sing_pre env d v0) →
                                (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                                    v = bvi.Call v0 v1 v2 v3 → bvi_let_compile_list_pre env d v2) →
                                  (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                                      v = bvi.Call v0 v1 v2 v3 →
                                        ∀ (v0 : bvi.exp), v3 = some v0 → bvi_let_compile_sing_pre (0 :: env) d v0) →
                                    (∀ (v0 : closLang.op) (v1 : List bvi.exp),
                                        v = bvi.Op v0 v1 → bvi_let_compile_list_pre env d v1) →
                                      (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                          v = LetCall v0 v1 v2 v3 v4 → bvi_let_compile_list_pre env d v3) →
                                        (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                            v = LetCall v0 v1 v2 v3 v4 →
                                              bvi_let_compile_sing_pre (APPEND (REPLICATE v0 0) env) d v4) →
                                          (∀ (v0 : List bvi.exp), v = Return v0 → bvi_let_compile_list_pre env d v0) →
                                            bvi_let_compile_sing_pre env d v
inductive bvi_let_compile_list_pre : List Nat → Nat → List bvi.exp → Prop where
  | rule2 : ∀ (env : List Nat) (d : Nat) (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_let_compile_sing_pre env d v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_let_compile_list_pre env d v1) →
            bvi_let_compile_list_pre env d v
end

/- HOL4: (∀n loc tag v.
     (∀v0 v1. v = Op v0 v1 ⇒ ∀v. v = dest_Cons v0 ⇒ ∀v0'. v = SOME v0' ⇒ bvi_tmc_bvi_to_cb_aux_pre n loc v0' v1) ⇒
     bvi_tmc_bvi_to_cb_aux_sing_pre n loc tag v) ∧
  ∀v2 v3 v4 v.
    (∀v0 v1.
       v = v0::v1 ⇒
       (v1 = [] ⇒ bvi_tmc_bvi_to_cb_aux_sing_pre v2 v3 v4 v0) ∧
       ∀v0' v1'.
         v1 = v0'::v1' ⇒
         bvi_tmc_bvi_to_cb_aux_pre v2 v3 v4 (v0'::v1') ∧
         ∀v. v = bvi_to_cb_aux v2 v3 v4 (v0'::v1') ⇒
             ∀v0'.
               v = SOME v0' ⇒
               ∀v0'' v1. v0' = (v0'',v1) ⇒ ∀v0'. v1 = INL v0' ⇒ bvi_tmc_bvi_to_cb_aux_sing_pre v2 v3 v4 v0) ⇒
    bvi_tmc_bvi_to_cb_aux_pre v2 v3 v4 v -/
mutual
inductive bvi_tmc_bvi_to_cb_aux_sing_pre : Nat → Nat → Nat → bvi.exp → Prop where
  | rule1 : ∀ (n loc tag : Nat) (v : bvi.exp),
        (∀ (v0 : closLang.op) (v1 : List bvi.exp),
            v = bvi.Op v0 v1 →
              ∀ (v : Option Nat),
                v = bvi_tmc.dest_Cons v0 → ∀ (v0' : Nat), v = some v0' → bvi_tmc_bvi_to_cb_aux_pre n loc v0' v1) →
          bvi_tmc_bvi_to_cb_aux_sing_pre n loc tag v
inductive bvi_tmc_bvi_to_cb_aux_pre : Nat → Nat → Nat → List bvi.exp → Prop where
  | rule2 : ∀ (v2 v3 v4 : Nat) (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → v1 = [] → bvi_tmc_bvi_to_cb_aux_sing_pre v2 v3 v4 v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp),
              v = v0 :: v1 →
                ∀ (v0' : bvi.exp) (v1' : List bvi.exp), v1 = v0' :: v1' → bvi_tmc_bvi_to_cb_aux_pre v2 v3 v4 (v0' :: v1')) →
            (∀ (v0 : bvi.exp) (v1 : List bvi.exp),
                v = v0 :: v1 →
                  ∀ (v0' : bvi.exp) (v1' : List bvi.exp),
                    v1 = v0' :: v1' →
                      ∀ (v : Option (List bvi.exp × (List Nat ⊕ call_block))),
                        v = bvi_to_cb_aux v2 v3 v4 (v0' :: v1') →
                          ∀ (v0' : List bvi.exp × (List Nat ⊕ call_block)),
                            v = some v0' →
                              ∀ (v0'' : List bvi.exp) (v1 : List Nat ⊕ call_block),
                                v0' = (v0'', v1) →
                                  ∀ (v0' : List Nat), v1 = Sum.inl v0' → bvi_tmc_bvi_to_cb_aux_sing_pre v2 v3 v4 v0) →
              bvi_tmc_bvi_to_cb_aux_pre v2 v3 v4 v
end

/- HOL4: ∀next v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0'' v1''.
           v1' = (v0'',v1'') ⇒
           ∀v0'³' v1'³'.
             v1'' = (v0'³',v1'³') ⇒
             ∀v. v = compile_exp v0' next v0'' v0'³' ⇒
                 (v = NONE ⇒ bvi_tmc_compile_each_pre next v1) ∧
                 ∀v0.
                   v = SOME v0 ⇒ ∀v0' v1'. v0 = (v0',v1') ⇒ bvi_tmc_compile_each_pre (next + bvl_to_bvi_namespaces) v1) ⇒
    bvi_tmc_compile_each_pre next v -/
inductive bvi_tmc_compile_each_pre : Nat → List (Nat × Nat × bvi.exp × metadata) → Prop where
  | rule1 : ∀ (next : Nat) (v : List (Nat × Nat × bvi.exp × metadata)),
        (∀ (v0 : Nat × Nat × bvi.exp × metadata) (v1 : List (Nat × Nat × bvi.exp × metadata)),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : Nat × bvi.exp × metadata),
                v0 = (v0', v1') →
                  ∀ (v0'' : Nat) (v1'' : bvi.exp × metadata),
                    v1' = (v0'', v1'') →
                      ∀ (v0''' : bvi.exp) (v1''' : metadata),
                        v1'' = (v0''', v1''') →
                          ∀ (v : Option (bvi.exp × bvi.exp)),
                            v = bvi_tmc.compile_exp v0' next v0'' v0''' → v = none → bvi_tmc_compile_each_pre next v1) →
          (∀ (v0 : Nat × Nat × bvi.exp × metadata) (v1 : List (Nat × Nat × bvi.exp × metadata)),
              v = v0 :: v1 →
                ∀ (v0' : Nat) (v1' : Nat × bvi.exp × metadata),
                  v0 = (v0', v1') →
                    ∀ (v0'' : Nat) (v1'' : bvi.exp × metadata),
                      v1' = (v0'', v1'') →
                        ∀ (v0''' : bvi.exp) (v1''' : metadata),
                          v1'' = (v0''', v1''') →
                            ∀ (v : Option (bvi.exp × bvi.exp)),
                              v = bvi_tmc.compile_exp v0' next v0'' v0''' →
                                ∀ (v0 : bvi.exp × bvi.exp),
                                  v = some v0 →
                                    ∀ (v0' v1' : bvi.exp),
                                      v0 = (v0', v1') → bvi_tmc_compile_each_pre (next + bvl_to_bvi_namespaces) v1) →
            bvi_tmc_compile_each_pre next v

/- HOL4: (∀n v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvl_to_bvi_compile_exps_sing_pre n v0 ∧
        ∀v. v = compile_exps_sing n v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              ∀v0 v1''.
                v1' = (v0,v1'') ⇒
                bvl_to_bvi_compile_exps_sing_pre v1'' v1 ∧
                ∀v. v = compile_exps_sing v1'' v1 ⇒
                    ∀v0 v1. v = (v0,v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ bvl_to_bvi_compile_exps_sing_pre v1' v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        (NULL v0 ⇒
         ∀v. v = destLet v1 ⇒
             ∀v0 v1.
               v = (v0,v1) ⇒
               bvl_to_bvi_compile_exps_list_pre n v0 ∧
               ∀v. v = compile_exps_list n v0 ⇒
                   ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ bvl_to_bvi_compile_exps_sing_pre v1'' v1) ∧
        (¬NULL v0 ⇒
         bvl_to_bvi_compile_exps_list_pre n v0 ∧
         ∀v. v = compile_exps_list n v0 ⇒
             ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ bvl_to_bvi_compile_exps_sing_pre v1'' v1)) ∧
     (∀v0. v = Raise v0 ⇒ bvl_to_bvi_compile_exps_sing_pre n v0) ∧
     (∀v0 v1.
        v = Handle v0 v1 ⇒
        ∀v. v = destLet v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              bvl_to_bvi_compile_exps_list_pre n v0 ∧
              ∀v. v = compile_exps_list n v0 ⇒
                  ∀v0' v1''.
                    v = (v0',v1'') ⇒
                    ∀v0' v1'³'.
                      v1'' = (v0',v1'³') ⇒
                      bvl_to_bvi_compile_exps_sing_pre v1'³' v1' ∧
                      ∀v. v = compile_exps_sing v1'³' v1' ⇒
                          ∀v0' v1'.
                            v = (v0',v1') ⇒ ∀v0'' v1''. v1' = (v0'',v1'') ⇒ bvl_to_bvi_compile_exps_sing_pre v1'' v1) ∧
     (∀v0. v = Tick v0 ⇒ bvl_to_bvi_compile_exps_sing_pre n v0) ∧
     (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ bvl_to_bvi_compile_exps_list_pre n v2) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvl_to_bvi_compile_exps_list_pre n v1) ⇒
     bvl_to_bvi_compile_exps_sing_pre n v) ∧
  ∀n v.
    (∀v0 v1.
       v = v0::v1 ⇒
       bvl_to_bvi_compile_exps_sing_pre n v0 ∧
       ∀v. v = compile_exps_sing n v0 ⇒
           ∀v0 v1'. v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ bvl_to_bvi_compile_exps_list_pre v1'' v1) ⇒
    bvl_to_bvi_compile_exps_list_pre n v -/
mutual
inductive bvl_to_bvi_compile_exps_sing_pre : Nat → bvl.exp → Prop where
  | rule1 : ∀ (n : Nat) (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_to_bvi_compile_exps_sing_pre n v0) →
          (∀ (v0 v1 v2 : bvl.exp),
              v = bvl.If v0 v1 v2 →
                ∀ (v : bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                  v = compile_exps_sing n v0 →
                    ∀ (v0 : bvi.exp) (v1' : app_list (Nat × Nat × bvi.exp) × Nat),
                      v = (v0, v1') →
                        ∀ (v0 : app_list (Nat × Nat × bvi.exp)) (v1'' : Nat),
                          v1' = (v0, v1'') → bvl_to_bvi_compile_exps_sing_pre v1'' v1) →
            (∀ (v0 v1 v2 : bvl.exp),
                v = bvl.If v0 v1 v2 →
                  ∀ (v : bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                    v = compile_exps_sing n v0 →
                      ∀ (v0 : bvi.exp) (v1' : app_list (Nat × Nat × bvi.exp) × Nat),
                        v = (v0, v1') →
                          ∀ (v0 : app_list (Nat × Nat × bvi.exp)) (v1'' : Nat),
                            v1' = (v0, v1'') →
                              ∀ (v : bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                                v = compile_exps_sing v1'' v1 →
                                  ∀ (v0 : bvi.exp) (v1 : app_list (Nat × Nat × bvi.exp) × Nat),
                                    v = (v0, v1) →
                                      ∀ (v0 : app_list (Nat × Nat × bvi.exp)) (v1' : Nat),
                                        v1 = (v0, v1') → bvl_to_bvi_compile_exps_sing_pre v1' v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                  v = bvl.Let v0 v1 →
                    NULL v0 →
                      ∀ (v : List bvl.exp × bvl.exp),
                        v = destLet v1 →
                          ∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = (v0, v1) → bvl_to_bvi_compile_exps_list_pre n v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                    v = bvl.Let v0 v1 →
                      NULL v0 →
                        ∀ (v : List bvl.exp × bvl.exp),
                          v = destLet v1 →
                            ∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                              v = (v0, v1) →
                                ∀ (v : List bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                                  v = compile_exps_list n v0 →
                                    ∀ (v0 : List bvi.exp) (v1' : app_list (Nat × Nat × bvi.exp) × Nat),
                                      v = (v0, v1') →
                                        ∀ (v0 : app_list (Nat × Nat × bvi.exp)) (v1'' : Nat),
                                          v1' = (v0, v1'') → bvl_to_bvi_compile_exps_sing_pre v1'' v1) →
                  (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                      v = bvl.Let v0 v1 → ¬NULL v0 → bvl_to_bvi_compile_exps_list_pre n v0) →
                    (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                        v = bvl.Let v0 v1 →
                          ¬NULL v0 →
                            ∀ (v : List bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                              v = compile_exps_list n v0 →
                                ∀ (v0 : List bvi.exp) (v1' : app_list (Nat × Nat × bvi.exp) × Nat),
                                  v = (v0, v1') →
                                    ∀ (v0 : app_list (Nat × Nat × bvi.exp)) (v1'' : Nat),
                                      v1' = (v0, v1'') → bvl_to_bvi_compile_exps_sing_pre v1'' v1) →
                      (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_to_bvi_compile_exps_sing_pre n v0) →
                        (∀ (v0 v1 : bvl.exp),
                            v = bvl.Handle v0 v1 →
                              ∀ (v : List bvl.exp × bvl.exp),
                                v = destLet v0 →
                                  ∀ (v0 : List bvl.exp) (v1' : bvl.exp),
                                    v = (v0, v1') → bvl_to_bvi_compile_exps_list_pre n v0) →
                          (∀ (v0 v1 : bvl.exp),
                              v = bvl.Handle v0 v1 →
                                ∀ (v : List bvl.exp × bvl.exp),
                                  v = destLet v0 →
                                    ∀ (v0 : List bvl.exp) (v1' : bvl.exp),
                                      v = (v0, v1') →
                                        ∀ (v : List bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                                          v = compile_exps_list n v0 →
                                            ∀ (v0' : List bvi.exp) (v1'' : app_list (Nat × Nat × bvi.exp) × Nat),
                                              v = (v0', v1'') →
                                                ∀ (v0' : app_list (Nat × Nat × bvi.exp)) (v1''' : Nat),
                                                  v1'' = (v0', v1''') → bvl_to_bvi_compile_exps_sing_pre v1''' v1') →
                            (∀ (v0 v1 : bvl.exp),
                                v = bvl.Handle v0 v1 →
                                  ∀ (v : List bvl.exp × bvl.exp),
                                    v = destLet v0 →
                                      ∀ (v0 : List bvl.exp) (v1' : bvl.exp),
                                        v = (v0, v1') →
                                          ∀ (v : List bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                                            v = compile_exps_list n v0 →
                                              ∀ (v0' : List bvi.exp) (v1'' : app_list (Nat × Nat × bvi.exp) × Nat),
                                                v = (v0', v1'') →
                                                  ∀ (v0' : app_list (Nat × Nat × bvi.exp)) (v1''' : Nat),
                                                    v1'' = (v0', v1''') →
                                                      ∀ (v : bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                                                        v = compile_exps_sing v1''' v1' →
                                                          ∀ (v0' : bvi.exp) (v1' : app_list (Nat × Nat × bvi.exp) × Nat),
                                                            v = (v0', v1') →
                                                              ∀ (v0'' : app_list (Nat × Nat × bvi.exp)) (v1'' : Nat),
                                                                v1' = (v0'', v1'') →
                                                                  bvl_to_bvi_compile_exps_sing_pre v1'' v1) →
                              (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_to_bvi_compile_exps_sing_pre n v0) →
                                (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                                    v = bvl.Call v0 v1 v2 → bvl_to_bvi_compile_exps_list_pre n v2) →
                                  (∀ (v0 : closLang.op) (v1 : List bvl.exp),
                                      v = bvl.Op v0 v1 → bvl_to_bvi_compile_exps_list_pre n v1) →
                                    bvl_to_bvi_compile_exps_sing_pre n v
inductive bvl_to_bvi_compile_exps_list_pre : Nat → List bvl.exp → Prop where
  | rule2 : ∀ (n : Nat) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_to_bvi_compile_exps_sing_pre n v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp),
              v = v0 :: v1 →
                ∀ (v : bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat),
                  v = compile_exps_sing n v0 →
                    ∀ (v0 : bvi.exp) (v1' : app_list (Nat × Nat × bvi.exp) × Nat),
                      v = (v0, v1') →
                        ∀ (v0 : app_list (Nat × Nat × bvi.exp)) (v1'' : Nat),
                          v1' = (v0, v1'') → bvl_to_bvi_compile_exps_list_pre v1'' v1) →
            bvl_to_bvi_compile_exps_list_pre n v
end

/- HOL4: (∀v. (∀v0 v1 v2.
          v = If v0 v1 v2 ⇒
          (bvl_to_bvi_global_count_sing_pre v0 ∧ bvl_to_bvi_global_count_sing_pre v1) ∧
          bvl_to_bvi_global_count_sing_pre v2) ∧
       (∀v0 v1. v = Let v0 v1 ⇒ bvl_to_bvi_global_count_sing_pre v1 ∧ bvl_to_bvi_global_count_list_pre v0) ∧
       (∀v0. v = Raise v0 ⇒ bvl_to_bvi_global_count_sing_pre v0) ∧
       (∀v0 v1. v = Handle v0 v1 ⇒ bvl_to_bvi_global_count_sing_pre v0 ∧ bvl_to_bvi_global_count_sing_pre v1) ∧
       (∀v0. v = Tick v0 ⇒ bvl_to_bvi_global_count_sing_pre v0) ∧
       (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ bvl_to_bvi_global_count_list_pre v2) ∧
       (∀v0 v1.
          v = Op v0 v1 ⇒
          (v0 = GlobOp AllocGlobal ⇒ bvl_to_bvi_global_count_list_pre v1) ∧
          (v0 ≠ GlobOp AllocGlobal ⇒ bvl_to_bvi_global_count_list_pre v1)) ⇒
       bvl_to_bvi_global_count_sing_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ bvl_to_bvi_global_count_sing_pre v0 ∧ bvl_to_bvi_global_count_list_pre v1) ⇒
      bvl_to_bvi_global_count_list_pre v -/
mutual
inductive bvl_to_bvi_global_count_sing_pre : bvl.exp → Prop where
  | rule1 : ∀ (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_to_bvi_global_count_sing_pre v0) →
          (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_to_bvi_global_count_sing_pre v1) →
            (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_to_bvi_global_count_sing_pre v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_to_bvi_global_count_sing_pre v1) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_to_bvi_global_count_list_pre v0) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_to_bvi_global_count_sing_pre v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_to_bvi_global_count_sing_pre v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_to_bvi_global_count_sing_pre v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_to_bvi_global_count_sing_pre v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 → bvl_to_bvi_global_count_list_pre v2) →
                            (∀ (v0 : closLang.op) (v1 : List bvl.exp),
                                v = bvl.Op v0 v1 → v0 = GlobOp AllocGlobal → bvl_to_bvi_global_count_list_pre v1) →
                              (∀ (v0 : closLang.op) (v1 : List bvl.exp),
                                  v = bvl.Op v0 v1 → ¬v0 = GlobOp AllocGlobal → bvl_to_bvi_global_count_list_pre v1) →
                                bvl_to_bvi_global_count_sing_pre v
inductive bvl_to_bvi_global_count_list_pre : List bvl.exp → Prop where
  | rule2 : ∀ (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_to_bvi_global_count_sing_pre v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_to_bvi_global_count_list_pre v1) →
            bvl_to_bvi_global_count_list_pre v
end

/- HOL4: ∀n acc. num_size_acc n acc = if n < 2 ** 32 then acc + 2 else num_size_acc (n DIV 2 ** 32) (acc + 1) -/
def num_size_acc (n : Nat) (acc : Nat) : Nat :=
  if n < 2 ^ 32 then acc + 2 else num_size_acc (n / 2 ^ 32) (acc + 1)

/- HOL4: ∀n. (n < 10 ⇒ 48 + n < 256) ∧ (¬(n < 10) ⇒ n < 16 ⇒ 55 + n < 256) ⇒ jsonLang_num_to_hex_digit_pre n -/
inductive jsonLang_num_to_hex_digit_pre : Nat → Prop where
  | rule1 : ∀ (n : Nat),
        (n < 10 → (48 : Nat) + n < 256) ∧ (¬n < 10 → n < 16 → (55 : Nat) + n < 256) → jsonLang_num_to_hex_digit_pre n

/- HOL4: ∀n. (¬(n < 16) ⇒ presLang_num_to_hex_pre (n DIV 16)) ⇒ presLang_num_to_hex_pre n -/
inductive presLang_num_to_hex_pre : Nat → Prop where
  | rule1 : ∀ (n : Nat), (¬n < 16 → presLang_num_to_hex_pre (n / (16 : Nat))) → presLang_num_to_hex_pre n

/- HOL4: (∀c. (∀v0. c = Raise v0 ⇒ presLang_exp_to_display_pre v0) ∧
       (∀v0 v1. c = Handle v0 v1 ⇒ presLang_exp_to_display_pre v0 ∧ presLang_pat_exp_to_display_list_pre v1) ∧
       (∀v0 v1. c = Con v0 v1 ⇒ presLang_exp_to_display_list_pre v1) ∧
       (∀v0 v1. c = Fun v0 v1 ⇒ presLang_exp_to_display_pre v1) ∧
       (∀v0 v1. c = App v0 v1 ⇒ presLang_exp_to_display_list_pre v1) ∧
       (∀v0 v1 v2. c = Log v0 v1 v2 ⇒ presLang_exp_to_display_pre v1 ∧ presLang_exp_to_display_pre v2) ∧
       (∀v0 v1 v2.
          c = If v0 v1 v2 ⇒
          presLang_exp_to_display_pre v0 ∧ presLang_exp_to_display_pre v1 ∧ presLang_exp_to_display_pre v2) ∧
       (∀v0 v1. c = Mat v0 v1 ⇒ presLang_exp_to_display_pre v0 ∧ presLang_pat_exp_to_display_list_pre v1) ∧
       (∀v0 v1 v2. c = Let v0 v1 v2 ⇒ presLang_exp_to_display_pre v1 ∧ presLang_exp_to_display_pre v2) ∧
       (∀v0 v1. c = Letrec v0 v1 ⇒ presLang_fun_to_display_list_pre v0 ∧ presLang_exp_to_display_pre v1) ∧
       (∀v0 v1. c = Tannot v0 v1 ⇒ presLang_exp_to_display_pre v0) ∧
       (∀v0 v1. c = Lannot v0 v1 ⇒ presLang_exp_to_display_pre v0) ∧
       (∀v0 v1. c = Open v0 v1 ⇒ presLang_exp_to_display_pre v1) ∧
       (∀v0 v1. c = Assert v0 v1 ⇒ presLang_exp_to_display_pre v0) ⇒
       presLang_exp_to_display_pre c) ∧
  (∀v. (∀v0 v1. v = v0::v1 ⇒ presLang_exp_to_display_pre v0 ∧ presLang_exp_to_display_list_pre v1) ⇒
       presLang_exp_to_display_list_pre v) ∧
  (∀v. (∀v0 v1.
          v = v0::v1 ⇒
          ∀v0' v1'. v0 = (v0',v1') ⇒ presLang_exp_to_display_pre v1' ∧ presLang_pat_exp_to_display_list_pre v1) ⇒
       presLang_pat_exp_to_display_list_pre v) ∧
  ∀v. (∀v0 v1.
         v = v0::v1 ⇒
         ∀v0' v1'.
           v0 = (v0',v1') ⇒
           ∀v0 v1''. v1' = (v0,v1'') ⇒ presLang_exp_to_display_pre v1'' ∧ presLang_fun_to_display_list_pre v1) ⇒
      presLang_fun_to_display_list_pre v -/
mutual
inductive presLang_exp_to_display_pre : ast.exp → Prop where
  | rule1 : ∀ (c : ast.exp),
        (∀ (v0 : ast.exp), c = ast.Raise v0 → presLang_exp_to_display_pre v0) →
          (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)), c = ast.Handle v0 v1 → presLang_exp_to_display_pre v0) →
            (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                c = ast.Handle v0 v1 → presLang_pat_exp_to_display_list_pre v1) →
              (∀ (v0 : Option («namespace».id mlstring mlstring)) (v1 : List ast.exp),
                  c = ast.Con v0 v1 → presLang_exp_to_display_list_pre v1) →
                (∀ (v0 : mlstring) (v1 : ast.exp), c = ast.Fun v0 v1 → presLang_exp_to_display_pre v1) →
                  (∀ (v0 : ast.op) (v1 : List ast.exp), c = ast.App v0 v1 → presLang_exp_to_display_list_pre v1) →
                    (∀ (v0 : lop) (v1 v2 : ast.exp), c = Log v0 v1 v2 → presLang_exp_to_display_pre v1) →
                      (∀ (v0 : lop) (v1 v2 : ast.exp), c = Log v0 v1 v2 → presLang_exp_to_display_pre v2) →
                        (∀ (v0 v1 v2 : ast.exp), c = ast.If v0 v1 v2 → presLang_exp_to_display_pre v0) →
                          (∀ (v0 v1 v2 : ast.exp), c = ast.If v0 v1 v2 → presLang_exp_to_display_pre v1) →
                            (∀ (v0 v1 v2 : ast.exp), c = ast.If v0 v1 v2 → presLang_exp_to_display_pre v2) →
                              (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                  c = ast.Mat v0 v1 → presLang_exp_to_display_pre v0) →
                                (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                    c = ast.Mat v0 v1 → presLang_pat_exp_to_display_list_pre v1) →
                                  (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                      c = ast.Let v0 v1 v2 → presLang_exp_to_display_pre v1) →
                                    (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                        c = ast.Let v0 v1 v2 → presLang_exp_to_display_pre v2) →
                                      (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                          c = ast.Letrec v0 v1 → presLang_fun_to_display_list_pre v0) →
                                        (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                            c = ast.Letrec v0 v1 → presLang_exp_to_display_pre v1) →
                                          (∀ (v0 : ast.exp) (v1 : ast_t),
                                              c = Tannot v0 v1 → presLang_exp_to_display_pre v0) →
                                            (∀ (v0 : ast.exp) (v1 : locs),
                                                c = Lannot v0 v1 → presLang_exp_to_display_pre v0) →
                                              (∀ (v0 : List mlstring) (v1 : ast.exp),
                                                  c = Open v0 v1 → presLang_exp_to_display_pre v1) →
                                                (∀ (v0 : ast.exp) (v1 : shape_assert),
                                                    c = Assert v0 v1 → presLang_exp_to_display_pre v0) →
                                                  presLang_exp_to_display_pre c
inductive presLang_exp_to_display_list_pre : List ast.exp → Prop where
  | rule2 : ∀ (v : List ast.exp),
        (∀ (v0 : ast.exp) (v1 : List ast.exp), v = v0 :: v1 → presLang_exp_to_display_pre v0) →
          (∀ (v0 : ast.exp) (v1 : List ast.exp), v = v0 :: v1 → presLang_exp_to_display_list_pre v1) →
            presLang_exp_to_display_list_pre v
inductive presLang_pat_exp_to_display_list_pre : List (ast.pat × ast.exp) → Prop where
  | rule3 : ∀ (v : List (ast.pat × ast.exp)),
        (∀ (v0 : ast.pat × ast.exp) (v1 : List (ast.pat × ast.exp)),
            v = v0 :: v1 → ∀ (v0' : ast.pat) (v1' : ast.exp), v0 = (v0', v1') → presLang_exp_to_display_pre v1') →
          (∀ (v0 : ast.pat × ast.exp) (v1 : List (ast.pat × ast.exp)),
              v = v0 :: v1 → ∀ (v0' : ast.pat) (v1' : ast.exp), v0 = (v0', v1') → presLang_pat_exp_to_display_list_pre v1) →
            presLang_pat_exp_to_display_list_pre v
inductive presLang_fun_to_display_list_pre : List (mlstring × mlstring × ast.exp) → Prop where
  | rule4 : ∀ (v : List (mlstring × mlstring × ast.exp)),
        (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
            v = v0 :: v1 →
              ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                v0 = (v0', v1') → ∀ (v0 : mlstring) (v1'' : ast.exp), v1' = (v0, v1'') → presLang_exp_to_display_pre v1'') →
          (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                  v0 = (v0', v1') →
                    ∀ (v0 : mlstring) (v1'' : ast.exp), v1' = (v0, v1'') → presLang_fun_to_display_list_pre v1) →
            presLang_fun_to_display_list_pre v
end

/- HOL4: (∀v. (∀v0 v1. v = Raise v0 v1 ⇒ presLang_flat_to_display_pre v1) ∧
       (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ presLang_flat_to_display_pre v1 ∧ presLang_pat_flat_to_display_list_pre v2) ∧
       (∀v0 v1 v2. v = Con v0 v1 v2 ⇒ presLang_flat_to_display_list_pre v2) ∧
       (∀v0 v1 v2. v = Fun v0 v1 v2 ⇒ presLang_flat_to_display_pre v2) ∧
       (∀v0 v1 v2. v = App v0 v1 v2 ⇒ presLang_flat_to_display_list_pre v2) ∧
       (∀v0 v1 v2 v3.
          v = If v0 v1 v2 v3 ⇒
          presLang_flat_to_display_pre v1 ∧ presLang_flat_to_display_pre v2 ∧ presLang_flat_to_display_pre v3) ∧
       (∀v0 v1 v2. v = Mat v0 v1 v2 ⇒ presLang_flat_to_display_pre v1 ∧ presLang_pat_flat_to_display_list_pre v2) ∧
       (∀v0 v1 v2 v3. v = Let v0 v1 v2 v3 ⇒ presLang_flat_to_display_pre v2 ∧ presLang_flat_to_display_pre v3) ∧
       (∀v0 v1 v2. v = Letrec v0 v1 v2 ⇒ presLang_fun_flat_to_display_list_pre v1 ∧ presLang_flat_to_display_pre v2) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ presLang_flat_to_display_pre v1) ⇒
       presLang_flat_to_display_pre v) ∧
  (∀v. (∀v0 v1. v = v0::v1 ⇒ presLang_flat_to_display_pre v0 ∧ presLang_flat_to_display_list_pre v1) ⇒
       presLang_flat_to_display_list_pre v) ∧
  (∀v. (∀v0 v1.
          v = v0::v1 ⇒
          ∀v0' v1'. v0 = (v0',v1') ⇒ presLang_flat_to_display_pre v1' ∧ presLang_pat_flat_to_display_list_pre v1) ⇒
       presLang_pat_flat_to_display_list_pre v) ∧
  ∀v. (∀v0 v1.
         v = v0::v1 ⇒
         ∀v0' v1'.
           v0 = (v0',v1') ⇒
           ∀v0 v1''. v1' = (v0,v1'') ⇒ presLang_flat_to_display_pre v1'' ∧ presLang_fun_flat_to_display_list_pre v1) ⇒
      presLang_fun_flat_to_display_list_pre v -/
mutual
inductive presLang_flat_to_display_pre : flatLang.exp → Prop where
  | rule1 : ∀ (v : flatLang.exp),
        (∀ (v0 : tra) (v1 : flatLang.exp), v = flatLang.Raise v0 v1 → presLang_flat_to_display_pre v1) →
          (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
              v = flatLang.Handle v0 v1 v2 → presLang_flat_to_display_pre v1) →
            (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
                v = flatLang.Handle v0 v1 v2 → presLang_pat_flat_to_display_list_pre v2) →
              (∀ (v0 : tra) (v1 : Option (Nat × Option Nat)) (v2 : List flatLang.exp),
                  v = flatLang.Con v0 v1 v2 → presLang_flat_to_display_list_pre v2) →
                (∀ (v0 v1 : mlstring) (v2 : flatLang.exp), v = flatLang.Fun v0 v1 v2 → presLang_flat_to_display_pre v2) →
                  (∀ (v0 : tra) (v1 : flatLang.op) (v2 : List flatLang.exp),
                      v = flatLang.App v0 v1 v2 → presLang_flat_to_display_list_pre v2) →
                    (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp),
                        v = flatLang.If v0 v1 v2 v3 → presLang_flat_to_display_pre v1) →
                      (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp),
                          v = flatLang.If v0 v1 v2 v3 → presLang_flat_to_display_pre v2) →
                        (∀ (v0 : tra) (v1 v2 v3 : flatLang.exp),
                            v = flatLang.If v0 v1 v2 v3 → presLang_flat_to_display_pre v3) →
                          (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
                              v = flatLang.Mat v0 v1 v2 → presLang_flat_to_display_pre v1) →
                            (∀ (v0 : tra) (v1 : flatLang.exp) (v2 : List (flatLang.pat × flatLang.exp)),
                                v = flatLang.Mat v0 v1 v2 → presLang_pat_flat_to_display_list_pre v2) →
                              (∀ (v0 : tra) (v1 : Option mlstring) (v2 v3 : flatLang.exp),
                                  v = flatLang.Let v0 v1 v2 v3 → presLang_flat_to_display_pre v2) →
                                (∀ (v0 : tra) (v1 : Option mlstring) (v2 v3 : flatLang.exp),
                                    v = flatLang.Let v0 v1 v2 v3 → presLang_flat_to_display_pre v3) →
                                  (∀ (v0 : mlstring) (v1 : List (mlstring × mlstring × flatLang.exp)) (v2 : flatLang.exp),
                                      v = flatLang.Letrec v0 v1 v2 → presLang_fun_flat_to_display_list_pre v1) →
                                    (∀ (v0 : mlstring) (v1 : List (mlstring × mlstring × flatLang.exp)) (v2 : flatLang.exp),
                                        v = flatLang.Letrec v0 v1 v2 → presLang_flat_to_display_pre v2) →
                                      (∀ (v0 : tra) (v1 : flatLang.exp),
                                          v = flatLang.Tick v0 v1 → presLang_flat_to_display_pre v1) →
                                        presLang_flat_to_display_pre v
inductive presLang_flat_to_display_list_pre : List flatLang.exp → Prop where
  | rule2 : ∀ (v : List flatLang.exp),
        (∀ (v0 : flatLang.exp) (v1 : List flatLang.exp), v = v0 :: v1 → presLang_flat_to_display_pre v0) →
          (∀ (v0 : flatLang.exp) (v1 : List flatLang.exp), v = v0 :: v1 → presLang_flat_to_display_list_pre v1) →
            presLang_flat_to_display_list_pre v
inductive presLang_pat_flat_to_display_list_pre : List (flatLang.pat × flatLang.exp) → Prop where
  | rule3 : ∀ (v : List (flatLang.pat × flatLang.exp)),
        (∀ (v0 : flatLang.pat × flatLang.exp) (v1 : List (flatLang.pat × flatLang.exp)),
            v = v0 :: v1 →
              ∀ (v0' : flatLang.pat) (v1' : flatLang.exp), v0 = (v0', v1') → presLang_flat_to_display_pre v1') →
          (∀ (v0 : flatLang.pat × flatLang.exp) (v1 : List (flatLang.pat × flatLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : flatLang.pat) (v1' : flatLang.exp), v0 = (v0', v1') → presLang_pat_flat_to_display_list_pre v1) →
            presLang_pat_flat_to_display_list_pre v
inductive presLang_fun_flat_to_display_list_pre : List (mlstring × mlstring × flatLang.exp) → Prop where
  | rule4 : ∀ (v : List (mlstring × mlstring × flatLang.exp)),
        (∀ (v0 : mlstring × mlstring × flatLang.exp) (v1 : List (mlstring × mlstring × flatLang.exp)),
            v = v0 :: v1 →
              ∀ (v0' : mlstring) (v1' : mlstring × flatLang.exp),
                v0 = (v0', v1') →
                  ∀ (v0 : mlstring) (v1'' : flatLang.exp), v1' = (v0, v1'') → presLang_flat_to_display_pre v1'') →
          (∀ (v0 : mlstring × mlstring × flatLang.exp) (v1 : List (mlstring × mlstring × flatLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : mlstring) (v1' : mlstring × flatLang.exp),
                  v0 = (v0', v1') →
                    ∀ (v0 : mlstring) (v1'' : flatLang.exp), v1' = (v0, v1'') → presLang_fun_flat_to_display_list_pre v1) →
            presLang_fun_flat_to_display_list_pre v
end

/- HOL4: ∀n. (n < 26 ⇒ 97 + n < 256) ∧ (¬(n < 26) ⇒ presLang_num_to_varn_aux_pre (n DIV 26 − 1) ∧ 97 + n MOD 26 < 256) ⇒
      presLang_num_to_varn_aux_pre n -/
inductive presLang_num_to_varn_aux_pre : Nat → Prop where
  | rule1 : ∀ (n : Nat),
        (n < 26 → (97 : Nat) + n < 256) →
          (¬n < 26 → presLang_num_to_varn_aux_pre (n / (26 : Nat) - (1 : Nat))) →
            (¬n < 26 → (97 : Nat) + n % (26 : Nat) < 256) → presLang_num_to_varn_aux_pre n

/- HOL4: ∀h n. (n ≠ 0 ⇒ presLang_num_to_varn_list_pre h (n − 1)) ⇒ presLang_num_to_varn_list_pre h n -/
inductive presLang_num_to_varn_list_pre : Nat → Nat → Prop where
  | rule1 : ∀ (h n : Nat), (¬n = 0 → presLang_num_to_varn_list_pre h (n - (1 : Nat))) → presLang_num_to_varn_list_pre h n

/- HOL4: (∀ns h v.
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        presLang_clos_to_display_pre ns h v1 ∧ presLang_clos_to_display_pre ns h v2 ∧
        presLang_clos_to_display_pre ns h v3) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        presLang_clos_to_display_lets_pre ns h (LENGTH v1 − 1) v1 ∧ presLang_clos_to_display_pre ns (h + LENGTH v1) v2) ∧
     (∀v0 v1. v = Raise v0 v1 ⇒ presLang_clos_to_display_pre ns h v1) ∧
     (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ presLang_clos_to_display_pre ns h v1 ∧ presLang_clos_to_display_pre ns (h + 1) v2) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ presLang_clos_to_display_pre ns h v1) ∧
     (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ presLang_clos_to_display_list_pre ns h v3) ∧
     (∀v0 v1 v2 v3.
        v = App v0 v1 v2 v3 ⇒ presLang_clos_to_display_pre ns h v2 ∧ presLang_clos_to_display_list_pre ns h v3) ∧
     (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ presLang_clos_to_display_pre ns h v4) ∧
     (∀v0 v1 v2 v3 v4.
        v = Letrec v0 v1 v2 v3 v4 ⇒
        presLang_clos_to_display_letrecs_pre ns h (LENGTH v3 − 1) (LENGTH v3) v3 ∧ presLang_clos_to_display_pre ns h v4) ∧
     (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ presLang_clos_to_display_list_pre ns h v2) ⇒
     presLang_clos_to_display_pre ns h v) ∧
  (∀ns h v.
     (∀v0 v1. v = v0::v1 ⇒ presLang_clos_to_display_pre ns h v0 ∧ presLang_clos_to_display_list_pre ns h v1) ⇒
     presLang_clos_to_display_list_pre ns h v) ∧
  (∀ns h i v.
     (∀v0 v1. v = v0::v1 ⇒ presLang_clos_to_display_pre ns h v0 ∧ presLang_clos_to_display_lets_pre ns h (i − 1) v1) ⇒
     presLang_clos_to_display_lets_pre ns h i v) ∧
  ∀ns h i len v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         presLang_clos_to_display_pre ns (h + len + v0') v1' ∧ presLang_clos_to_display_letrecs_pre ns h (i − 1) len v1) ⇒
    presLang_clos_to_display_letrecs_pre ns h i len v -/
mutual
inductive presLang_clos_to_display_pre : spt mlstring → Nat → closLang.exp → Prop where
  | rule1 : ∀ (ns : spt mlstring) (h : Nat) (v : closLang.exp),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → presLang_clos_to_display_pre ns h v1) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → presLang_clos_to_display_pre ns h v2) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → presLang_clos_to_display_pre ns h v3) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → presLang_clos_to_display_lets_pre ns h (LENGTH v1 - (1 : Nat)) v1) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 → presLang_clos_to_display_pre ns (h + LENGTH v1) v2) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → presLang_clos_to_display_pre ns h v1) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → presLang_clos_to_display_pre ns h v1) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 → presLang_clos_to_display_pre ns (h + (1 : Nat)) v2) →
                        (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Tick v0 v1 → presLang_clos_to_display_pre ns h v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → presLang_clos_to_display_list_pre ns h v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = closLang.App v0 v1 v2 v3 → presLang_clos_to_display_pre ns h v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = closLang.App v0 v1 v2 v3 → presLang_clos_to_display_list_pre ns h v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → presLang_clos_to_display_pre ns h v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = closLang.Letrec v0 v1 v2 v3 v4 →
                                        presLang_clos_to_display_letrecs_pre ns h (LENGTH v3 - (1 : Nat)) (LENGTH v3) v3) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = closLang.Letrec v0 v1 v2 v3 v4 → presLang_clos_to_display_pre ns h v4) →
                                      (∀ (v0 : tra) (v1 : closLang.op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → presLang_clos_to_display_list_pre ns h v2) →
                                        presLang_clos_to_display_pre ns h v
inductive presLang_clos_to_display_list_pre : spt mlstring → Nat → List closLang.exp → Prop where
  | rule2 : ∀ (ns : spt mlstring) (h : Nat) (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → presLang_clos_to_display_pre ns h v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → presLang_clos_to_display_list_pre ns h v1) →
            presLang_clos_to_display_list_pre ns h v
inductive presLang_clos_to_display_lets_pre : spt mlstring → Nat → Nat → List closLang.exp → Prop where
  | rule3 : ∀ (ns : spt mlstring) (h i : Nat) (v : List closLang.exp),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → presLang_clos_to_display_pre ns h v0) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 → presLang_clos_to_display_lets_pre ns h (i - (1 : Nat)) v1) →
            presLang_clos_to_display_lets_pre ns h i v
inductive presLang_clos_to_display_letrecs_pre : spt mlstring → Nat → Nat → Nat → List (Nat × closLang.exp) → Prop where
  | rule4 : ∀ (ns : spt mlstring) (h i len : Nat) (v : List (Nat × closLang.exp)),
        (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : closLang.exp), v0 = (v0', v1') → presLang_clos_to_display_pre ns (h + len + v0') v1') →
          (∀ (v0 : Nat × closLang.exp) (v1 : List (Nat × closLang.exp)),
              v = v0 :: v1 →
                ∀ (v0' : Nat) (v1' : closLang.exp),
                  v0 = (v0', v1') → presLang_clos_to_display_letrecs_pre ns h (i - (1 : Nat)) len v1) →
            presLang_clos_to_display_letrecs_pre ns h i len v
end

/- HOL4: (∀ns h v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        presLang_bvl_to_display_pre ns h v0 ∧ presLang_bvl_to_display_pre ns h v1 ∧ presLang_bvl_to_display_pre ns h v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        presLang_bvl_to_display_lets_pre ns h (LENGTH v0 − 1) v0 ∧ presLang_bvl_to_display_pre ns (h + LENGTH v0) v1) ∧
     (∀v0. v = Raise v0 ⇒ presLang_bvl_to_display_pre ns h v0) ∧
     (∀v0 v1. v = Handle v0 v1 ⇒ presLang_bvl_to_display_pre ns h v0 ∧ presLang_bvl_to_display_pre ns (h + 1) v1) ∧
     (∀v0. v = Tick v0 ⇒ presLang_bvl_to_display_pre ns h v0) ∧
     (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ presLang_bvl_to_display_list_pre ns h v2) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ presLang_bvl_to_display_list_pre ns h v1) ⇒
     presLang_bvl_to_display_pre ns h v) ∧
  (∀ns h v.
     (∀v0 v1. v = v0::v1 ⇒ presLang_bvl_to_display_pre ns h v0 ∧ presLang_bvl_to_display_list_pre ns h v1) ⇒
     presLang_bvl_to_display_list_pre ns h v) ∧
  ∀ns h i v.
    (∀v0 v1. v = v0::v1 ⇒ presLang_bvl_to_display_pre ns h v0 ∧ presLang_bvl_to_display_lets_pre ns h (i − 1) v1) ⇒
    presLang_bvl_to_display_lets_pre ns h i v -/
mutual
inductive presLang_bvl_to_display_pre : spt mlstring → Nat → bvl.exp → Prop where
  | rule1 : ∀ (ns : spt mlstring) (h : Nat) (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → presLang_bvl_to_display_pre ns h v0) →
          (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → presLang_bvl_to_display_pre ns h v1) →
            (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → presLang_bvl_to_display_pre ns h v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                  v = bvl.Let v0 v1 → presLang_bvl_to_display_lets_pre ns h (LENGTH v0 - (1 : Nat)) v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                    v = bvl.Let v0 v1 → presLang_bvl_to_display_pre ns (h + LENGTH v0) v1) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → presLang_bvl_to_display_pre ns h v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → presLang_bvl_to_display_pre ns h v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → presLang_bvl_to_display_pre ns (h + (1 : Nat)) v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → presLang_bvl_to_display_pre ns h v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 → presLang_bvl_to_display_list_pre ns h v2) →
                            (∀ (v0 : closLang.op) (v1 : List bvl.exp),
                                v = bvl.Op v0 v1 → presLang_bvl_to_display_list_pre ns h v1) →
                              presLang_bvl_to_display_pre ns h v
inductive presLang_bvl_to_display_list_pre : spt mlstring → Nat → List bvl.exp → Prop where
  | rule2 : ∀ (ns : spt mlstring) (h : Nat) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → presLang_bvl_to_display_pre ns h v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → presLang_bvl_to_display_list_pre ns h v1) →
            presLang_bvl_to_display_list_pre ns h v
inductive presLang_bvl_to_display_lets_pre : spt mlstring → Nat → Nat → List bvl.exp → Prop where
  | rule3 : ∀ (ns : spt mlstring) (h i : Nat) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → presLang_bvl_to_display_pre ns h v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → presLang_bvl_to_display_lets_pre ns h (i - (1 : Nat)) v1) →
            presLang_bvl_to_display_lets_pre ns h i v
end

/- HOL4: (∀ns h v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        presLang_bvi_to_display_pre ns h v0 ∧ presLang_bvi_to_display_pre ns h v1 ∧ presLang_bvi_to_display_pre ns h v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        presLang_bvi_to_display_lets_pre ns h (LENGTH v0 − 1) v0 ∧ presLang_bvi_to_display_pre ns (h + LENGTH v0) v1) ∧
     (∀v0. v = Raise v0 ⇒ presLang_bvi_to_display_pre ns h v0) ∧
     (∀v0. v = Tick v0 ⇒ presLang_bvi_to_display_pre ns h v0) ∧
     (∀v0 v1 v2 v3.
        v = Call v0 v1 v2 v3 ⇒
        presLang_bvi_to_display_list_pre ns h v2 ∧ ∀v0. v3 = SOME v0 ⇒ presLang_bvi_to_display_pre ns (h + 1) v0) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ presLang_bvi_to_display_list_pre ns h v1) ∧
     (∀v0 v1 v2 v3 v4.
        v = LetCall v0 v1 v2 v3 v4 ⇒
        presLang_bvi_to_display_list_pre ns h v3 ∧ presLang_bvi_to_display_pre ns (h + v0) v4) ∧
     (∀v0. v = Return v0 ⇒ presLang_bvi_to_display_list_pre ns h v0) ⇒
     presLang_bvi_to_display_pre ns h v) ∧
  (∀ns h v.
     (∀v0 v1. v = v0::v1 ⇒ presLang_bvi_to_display_pre ns h v0 ∧ presLang_bvi_to_display_list_pre ns h v1) ⇒
     presLang_bvi_to_display_list_pre ns h v) ∧
  ∀ns h i v.
    (∀v0 v1. v = v0::v1 ⇒ presLang_bvi_to_display_pre ns h v0 ∧ presLang_bvi_to_display_lets_pre ns h (i − 1) v1) ⇒
    presLang_bvi_to_display_lets_pre ns h i v -/
mutual
inductive presLang_bvi_to_display_pre : spt mlstring → Nat → bvi.exp → Prop where
  | rule1 : ∀ (ns : spt mlstring) (h : Nat) (v : bvi.exp),
        (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → presLang_bvi_to_display_pre ns h v0) →
          (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → presLang_bvi_to_display_pre ns h v1) →
            (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → presLang_bvi_to_display_pre ns h v2) →
              (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                  v = bvi.Let v0 v1 → presLang_bvi_to_display_lets_pre ns h (LENGTH v0 - (1 : Nat)) v0) →
                (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                    v = bvi.Let v0 v1 → presLang_bvi_to_display_pre ns (h + LENGTH v0) v1) →
                  (∀ (v0 : bvi.exp), v = bvi.Raise v0 → presLang_bvi_to_display_pre ns h v0) →
                    (∀ (v0 : bvi.exp), v = bvi.Tick v0 → presLang_bvi_to_display_pre ns h v0) →
                      (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                          v = bvi.Call v0 v1 v2 v3 → presLang_bvi_to_display_list_pre ns h v2) →
                        (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                            v = bvi.Call v0 v1 v2 v3 →
                              ∀ (v0 : bvi.exp), v3 = some v0 → presLang_bvi_to_display_pre ns (h + (1 : Nat)) v0) →
                          (∀ (v0 : closLang.op) (v1 : List bvi.exp),
                              v = bvi.Op v0 v1 → presLang_bvi_to_display_list_pre ns h v1) →
                            (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                v = LetCall v0 v1 v2 v3 v4 → presLang_bvi_to_display_list_pre ns h v3) →
                              (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                  v = LetCall v0 v1 v2 v3 v4 → presLang_bvi_to_display_pre ns (h + v0) v4) →
                                (∀ (v0 : List bvi.exp), v = Return v0 → presLang_bvi_to_display_list_pre ns h v0) →
                                  presLang_bvi_to_display_pre ns h v
inductive presLang_bvi_to_display_list_pre : spt mlstring → Nat → List bvi.exp → Prop where
  | rule2 : ∀ (ns : spt mlstring) (h : Nat) (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → presLang_bvi_to_display_pre ns h v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → presLang_bvi_to_display_list_pre ns h v1) →
            presLang_bvi_to_display_list_pre ns h v
inductive presLang_bvi_to_display_lets_pre : spt mlstring → Nat → Nat → List bvi.exp → Prop where
  | rule3 : ∀ (ns : spt mlstring) (h i : Nat) (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → presLang_bvi_to_display_pre ns h v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → presLang_bvi_to_display_lets_pre ns h (i - (1 : Nat)) v1) →
            presLang_bvi_to_display_lets_pre ns h i v
end

end to_data_cv

namespace to_data_cv
open HOL
open ast (AallocEmpty Andalso App Assert Con Dlocal Dmod Env_id Eval Fun Handle If Lannot Let Letrec Log Mat Open Orelse Raise Tannot ast_t dec locs lop op pat_bindings shape_assert)
open backend_common (None tra)
open flatLang (Pany Pas Pcon Plit Pref Pvar Var_local)
open flat_pattern (enc_num_to_name)
open misc (enumerate)
open mlstring (mlstring)
open source_dce (long_names)
open source_to_flat (Local dest_inline environment environment_generation_store extend_env next_indices open_compile_env pat_tups var_name)

/- HOL4: (∀locals acc v.
     (∀v0. v = Raise v0 ⇒ free_vars_alt_pre locals acc v0) ∧
     (∀v0 v1.
        v = Handle v0 v1 ⇒
        free_vars_alt_pre locals acc v0 ∧ free_vars_alt_pes_pre locals (free_vars_alt locals acc v0) v1) ∧
     (∀v0 v1. v = Con v0 v1 ⇒ free_vars_alt_list_pre locals acc v1) ∧
     (∀v0 v1. v = Fun v0 v1 ⇒ free_vars_alt_pre (v0::locals) acc v1) ∧
     (∀v0 v1. v = App v0 v1 ⇒ free_vars_alt_list_pre locals acc v1) ∧
     (∀v0 v1 v2.
        v = Log v0 v1 v2 ⇒ free_vars_alt_pre locals acc v1 ∧ free_vars_alt_pre locals (free_vars_alt locals acc v1) v2) ∧
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        (free_vars_alt_pre locals acc v0 ∧ free_vars_alt_pre locals (free_vars_alt locals acc v0) v1) ∧
        free_vars_alt_pre locals (free_vars_alt locals (free_vars_alt locals acc v0) v1) v2) ∧
     (∀v0 v1.
        v = Mat v0 v1 ⇒ free_vars_alt_pre locals acc v0 ∧ free_vars_alt_pes_pre locals (free_vars_alt locals acc v0) v1) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        free_vars_alt_pre locals acc v1 ∧ free_vars_alt_pre (opt_cons v0 locals) (free_vars_alt locals acc v1) v2) ∧
     (∀v0 v1.
        v = Letrec v0 v1 ⇒
        free_vars_alt_pre (fun_names v0 ++ locals) acc v1 ∧
        free_vars_alt_funs_pre (fun_names v0 ++ locals) (free_vars_alt (fun_names v0 ++ locals) acc v1) v0) ∧
     (∀v0 v1. v = Tannot v0 v1 ⇒ free_vars_alt_pre locals acc v0) ∧
     (∀v0 v1. v = Lannot v0 v1 ⇒ free_vars_alt_pre locals acc v0) ∧
     (∀v0 v1. v = Open v0 v1 ⇒ free_vars_alt_pre locals acc v1) ∧
     (∀v0 v1. v = Assert v0 v1 ⇒ free_vars_alt_pre locals acc v0) ⇒
     free_vars_alt_pre locals acc v) ∧
  (∀locals acc v.
     (∀v0 v1.
        v = v0::v1 ⇒ free_vars_alt_pre locals acc v0 ∧ free_vars_alt_list_pre locals (free_vars_alt locals acc v0) v1) ⇒
     free_vars_alt_list_pre locals acc v) ∧
  (∀locals acc v.
     (∀v0 v1.
        v = v0::v1 ⇒
        ∀v0' v1'.
          v0 = (v0',v1') ⇒
          free_vars_alt_pre (pat_bindings v0' ++ locals) acc v1' ∧
          free_vars_alt_pes_pre locals (free_vars_alt (pat_bindings v0' ++ locals) acc v1') v1) ⇒
     free_vars_alt_pes_pre locals acc v) ∧
  ∀locals acc v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0 v1''.
           v1' = (v0,v1'') ⇒
           free_vars_alt_pre (v0::locals) acc v1'' ∧
           free_vars_alt_funs_pre locals (free_vars_alt (v0::locals) acc v1'') v1) ⇒
    free_vars_alt_funs_pre locals acc v -/
mutual
inductive free_vars_alt_pre : List mlstring → fmap mlstring Unit × long_names → ast.exp → Prop where
  | rule1 : ∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : ast.exp),
        (∀ (v0 : ast.exp), v = Raise v0 → free_vars_alt_pre locals acc v0) →
          (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)), v = Handle v0 v1 → free_vars_alt_pre locals acc v0) →
            (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                v = Handle v0 v1 → free_vars_alt_pes_pre locals (free_vars_alt locals acc v0) v1) →
              (∀ (v0 : Option («namespace».id mlstring mlstring)) (v1 : List ast.exp),
                  v = Con v0 v1 → free_vars_alt_list_pre locals acc v1) →
                (∀ (v0 : mlstring) (v1 : ast.exp), v = Fun v0 v1 → free_vars_alt_pre (v0 :: locals) acc v1) →
                  (∀ (v0 : op) (v1 : List ast.exp), v = App v0 v1 → free_vars_alt_list_pre locals acc v1) →
                    (∀ (v0 : lop) (v1 v2 : ast.exp), v = Log v0 v1 v2 → free_vars_alt_pre locals acc v1) →
                      (∀ (v0 : lop) (v1 v2 : ast.exp),
                          v = Log v0 v1 v2 → free_vars_alt_pre locals (free_vars_alt locals acc v1) v2) →
                        (∀ (v0 v1 v2 : ast.exp), v = If v0 v1 v2 → free_vars_alt_pre locals acc v0) →
                          (∀ (v0 v1 v2 : ast.exp),
                              v = If v0 v1 v2 → free_vars_alt_pre locals (free_vars_alt locals acc v0) v1) →
                            (∀ (v0 v1 v2 : ast.exp),
                                v = If v0 v1 v2 →
                                  free_vars_alt_pre locals (free_vars_alt locals (free_vars_alt locals acc v0) v1) v2) →
                              (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                  v = Mat v0 v1 → free_vars_alt_pre locals acc v0) →
                                (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                    v = Mat v0 v1 → free_vars_alt_pes_pre locals (free_vars_alt locals acc v0) v1) →
                                  (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                      v = Let v0 v1 v2 → free_vars_alt_pre locals acc v1) →
                                    (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                        v = Let v0 v1 v2 →
                                          free_vars_alt_pre (opt_cons v0 locals) (free_vars_alt locals acc v1) v2) →
                                      (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                          v = Letrec v0 v1 → free_vars_alt_pre (APPEND (fun_names v0) locals) acc v1) →
                                        (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                            v = Letrec v0 v1 →
                                              free_vars_alt_funs_pre (APPEND (fun_names v0) locals)
                                                (free_vars_alt (APPEND (fun_names v0) locals) acc v1) v0) →
                                          (∀ (v0 : ast.exp) (v1 : ast_t),
                                              v = Tannot v0 v1 → free_vars_alt_pre locals acc v0) →
                                            (∀ (v0 : ast.exp) (v1 : locs),
                                                v = Lannot v0 v1 → free_vars_alt_pre locals acc v0) →
                                              (∀ (v0 : List mlstring) (v1 : ast.exp),
                                                  v = Open v0 v1 → free_vars_alt_pre locals acc v1) →
                                                (∀ (v0 : ast.exp) (v1 : shape_assert),
                                                    v = Assert v0 v1 → free_vars_alt_pre locals acc v0) →
                                                  free_vars_alt_pre locals acc v
inductive free_vars_alt_list_pre : List mlstring → fmap mlstring Unit × long_names → List ast.exp → Prop where
  | rule2 : ∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : List ast.exp),
        (∀ (v0 : ast.exp) (v1 : List ast.exp), v = v0 :: v1 → free_vars_alt_pre locals acc v0) →
          (∀ (v0 : ast.exp) (v1 : List ast.exp),
              v = v0 :: v1 → free_vars_alt_list_pre locals (free_vars_alt locals acc v0) v1) →
            free_vars_alt_list_pre locals acc v
inductive free_vars_alt_pes_pre : List mlstring → fmap mlstring Unit × long_names → List (ast.pat × ast.exp) → Prop where
  | rule3 : ∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : List (ast.pat × ast.exp)),
        (∀ (v0 : ast.pat × ast.exp) (v1 : List (ast.pat × ast.exp)),
            v = v0 :: v1 →
              ∀ (v0' : ast.pat) (v1' : ast.exp),
                v0 = (v0', v1') → free_vars_alt_pre (APPEND (pat_bindings v0') locals) acc v1') →
          (∀ (v0 : ast.pat × ast.exp) (v1 : List (ast.pat × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : ast.pat) (v1' : ast.exp),
                  v0 = (v0', v1') →
                    free_vars_alt_pes_pre locals (free_vars_alt (APPEND (pat_bindings v0') locals) acc v1') v1) →
            free_vars_alt_pes_pre locals acc v
inductive free_vars_alt_funs_pre : List mlstring → fmap mlstring Unit × long_names → List (mlstring × mlstring × ast.exp) → Prop where
  | rule4 : ∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : List (mlstring × mlstring × ast.exp)),
        (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
            v = v0 :: v1 →
              ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                v0 = (v0', v1') →
                  ∀ (v0 : mlstring) (v1'' : ast.exp), v1' = (v0, v1'') → free_vars_alt_pre (v0 :: locals) acc v1'') →
          (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                  v0 = (v0', v1') →
                    ∀ (v0 : mlstring) (v1'' : ast.exp),
                      v1' = (v0, v1'') → free_vars_alt_funs_pre locals (free_vars_alt (v0 :: locals) acc v1'') v1) →
            free_vars_alt_funs_pre locals acc v
end

/- HOL4: (∀t env v.
     (∀v0. v = Raise v0 ⇒ source_to_flat_compile_exp_pre t env v0) ∧
     (∀v0 v1. v = Handle v0 v1 ⇒ source_to_flat_compile_exp_pre t env v0 ∧ source_to_flat_compile_pes_pre t env v1) ∧
     (∀v0 v1. v = Con v0 v1 ⇒ source_to_flat_compile_exps_pre t env v1) ∧
     (∀v0 v1.
        v = Fun v0 v1 ⇒
        source_to_flat_compile_exp_pre t
          (case env of environment v2 v3 => environment v2 (nsBind v0 (Local None v0) (environment v2 v3).v)) v1) ∧
     (∀v0 v1.
        v = App v0 v1 ⇒
        ∀v. v = dest_inline env v0 v1 ⇒
            (v = NONE ⇒
             (v0 = AallocEmpty ⇒ source_to_flat_compile_exps_pre t env v1) ∧
             (v0 ≠ AallocEmpty ⇒
              (v0 = Eval ⇒ source_to_flat_compile_exps_pre t env v1) ∧
              (v0 ≠ Eval ⇒
               (v0 = Env_id ⇒
                (v1 = [] ⇒ source_to_flat_compile_exps_pre t env v1) ∧
                ∀v0 v1'.
                  v1 = v0::v1' ⇒
                  (v1' = [] ⇒ source_to_flat_compile_exps_pre t env v1) ∧
                  ∀v0 v1''. v1' = v0::v1'' ⇒ source_to_flat_compile_exps_pre t env v1) ∧
               (v0 ≠ Env_id ⇒ source_to_flat_compile_exps_pre t env v1)))) ∧
            ∀v0. v = SOME v0 ⇒ ∀v0' v1'. v0 = (v0',v1') ⇒ source_to_flat_compile_exps_pre t env v1) ∧
     (∀v0 v1 v2.
        v = Log v0 v1 v2 ⇒
        (v0 = Andalso ⇒ source_to_flat_compile_exp_pre t env v1 ∧ source_to_flat_compile_exp_pre t env v2) ∧
        (v0 = Orelse ⇒ source_to_flat_compile_exp_pre t env v1 ∧ source_to_flat_compile_exp_pre t env v2)) ∧
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        source_to_flat_compile_exp_pre t env v0 ∧ source_to_flat_compile_exp_pre t env v1 ∧
        source_to_flat_compile_exp_pre t env v2) ∧
     (∀v0 v1. v = Mat v0 v1 ⇒ source_to_flat_compile_exp_pre t env v0 ∧ source_to_flat_compile_pes_pre t env v1) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        (v0 = NONE ⇒ source_to_flat_compile_exp_pre t env v1 ∧ source_to_flat_compile_exp_pre t env v2) ∧
        ∀v0'.
          v0 = SOME v0' ⇒
          source_to_flat_compile_exp_pre (v0'::t) env v1 ∧
          source_to_flat_compile_exp_pre t
            (case env of environment v4 v5 => environment v4 (nsBind v0' (Local None v0') (environment v4 v5).v)) v2) ∧
     (∀v0 v1.
        v = Letrec v0 v1 ⇒
        ∀v. v = MAP FST v0 ⇒
            ∀v'.
              v' = nsBindList (MAP (λv3. (v3,Local None v3)) v) env.v ⇒
              source_to_flat_compile_funs_pre t (case env of environment v4 v5 => environment v4 v') v0 ∧
              source_to_flat_compile_exp_pre t (case env of environment v4 v5 => environment v4 v') v1) ∧
     (∀v0 v1. v = Tannot v0 v1 ⇒ source_to_flat_compile_exp_pre t env v0) ∧
     (∀v0 v1. v = Lannot v0 v1 ⇒ source_to_flat_compile_exp_pre t env v0) ∧
     (∀v0 v1.
        v = Open v0 v1 ⇒
        ∀v. v = open_compile_env v0 env ⇒ ∀v0. v = SOME v0 ⇒ source_to_flat_compile_exp_pre t (extend_env v0 env) v1) ∧
     (∀v0 v1. v = Assert v0 v1 ⇒ source_to_flat_compile_exp_pre t env v0) ⇒
     source_to_flat_compile_exp_pre t env v) ∧
  (∀t env v.
     (∀v0 v1. v = v0::v1 ⇒ source_to_flat_compile_exp_pre t env v0 ∧ source_to_flat_compile_exps_pre t env v1) ⇒
     source_to_flat_compile_exps_pre t env v) ∧
  (∀t env v.
     (∀v0 v1.
        v = v0::v1 ⇒
        ∀v0' v1'.
          v0 = (v0',v1') ⇒
          ∀v. v = pat_bindings v0' ⇒
              ∀v'.
                v' = pat_tups None v ⇒
                source_to_flat_compile_exp_pre t
                  (case env of environment v6 v7 => environment v6 (nsBindList v' (environment v6 v7).v)) v1' ∧
                source_to_flat_compile_pes_pre t env v1) ⇒
     source_to_flat_compile_pes_pre t env v) ∧
  ∀t env v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0'' v1''.
           v1' = (v0'',v1'') ⇒
           source_to_flat_compile_exp_pre (v0'::t)
             (case env of environment v6 v7 => environment v6 (nsBind v0'' (Local None v0'') (environment v6 v7).v))
             v1'' ∧ source_to_flat_compile_funs_pre t env v1) ⇒
    source_to_flat_compile_funs_pre t env v -/
mutual
inductive source_to_flat_compile_exp_pre : List mlstring → environment → ast.exp → Prop where
  | rule1 : ∀ (t : List mlstring) (env : environment) (v : ast.exp),
        (∀ (v0 : ast.exp), v = Raise v0 → source_to_flat_compile_exp_pre t env v0) →
          (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)), v = Handle v0 v1 → source_to_flat_compile_exp_pre t env v0) →
            (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)), v = Handle v0 v1 → source_to_flat_compile_pes_pre t env v1) →
              (∀ (v0 : Option («namespace».id mlstring mlstring)) (v1 : List ast.exp),
                  v = Con v0 v1 → source_to_flat_compile_exps_pre t env v1) →
                (∀ (v0 : mlstring) (v1 : ast.exp),
                    v = Fun v0 v1 →
                      source_to_flat_compile_exp_pre t
                        (match env with
                        | .mk v2 v3 =>
                          { c := v2, v := «namespace».nsBind v0 (Local None v0) (environment.v { c := v2, v := v3 }) })
                        v1) →
                  (∀ (v0 : op) (v1 : List ast.exp),
                      v = App v0 v1 →
                        ∀ (v : Option (op × Nat)),
                          v = dest_inline env v0 v1 →
                            v = none → v0 = AallocEmpty → source_to_flat_compile_exps_pre t env v1) →
                    (∀ (v0 : op) (v1 : List ast.exp),
                        v = App v0 v1 →
                          ∀ (v : Option (op × Nat)),
                            v = dest_inline env v0 v1 →
                              v = none → ¬v0 = AallocEmpty → v0 = Eval → source_to_flat_compile_exps_pre t env v1) →
                      (∀ (v0 : op) (v1 : List ast.exp),
                          v = App v0 v1 →
                            ∀ (v : Option (op × Nat)),
                              v = dest_inline env v0 v1 →
                                v = none →
                                  ¬v0 = AallocEmpty →
                                    ¬v0 = Eval → v0 = Env_id → v1 = [] → source_to_flat_compile_exps_pre t env v1) →
                        (∀ (v0 : op) (v1 : List ast.exp),
                            v = App v0 v1 →
                              ∀ (v : Option (op × Nat)),
                                v = dest_inline env v0 v1 →
                                  v = none →
                                    ¬v0 = AallocEmpty →
                                      ¬v0 = Eval →
                                        v0 = Env_id →
                                          ∀ (v0 : ast.exp) (v1' : List ast.exp),
                                            v1 = v0 :: v1' → v1' = [] → source_to_flat_compile_exps_pre t env v1) →
                          (∀ (v0 : op) (v1 : List ast.exp),
                              v = App v0 v1 →
                                ∀ (v : Option (op × Nat)),
                                  v = dest_inline env v0 v1 →
                                    v = none →
                                      ¬v0 = AallocEmpty →
                                        ¬v0 = Eval →
                                          v0 = Env_id →
                                            ∀ (v0 : ast.exp) (v1' : List ast.exp),
                                              v1 = v0 :: v1' →
                                                ∀ (v0 : ast.exp) (v1'' : List ast.exp),
                                                  v1' = v0 :: v1'' → source_to_flat_compile_exps_pre t env v1) →
                            (∀ (v0 : op) (v1 : List ast.exp),
                                v = App v0 v1 →
                                  ∀ (v : Option (op × Nat)),
                                    v = dest_inline env v0 v1 →
                                      v = none →
                                        ¬v0 = AallocEmpty →
                                          ¬v0 = Eval → ¬v0 = Env_id → source_to_flat_compile_exps_pre t env v1) →
                              (∀ (v0 : op) (v1 : List ast.exp),
                                  v = App v0 v1 →
                                    ∀ (v : Option (op × Nat)),
                                      v = dest_inline env v0 v1 →
                                        ∀ (v0 : op × Nat),
                                          v = some v0 →
                                            ∀ (v0' : op) (v1' : Nat),
                                              v0 = (v0', v1') → source_to_flat_compile_exps_pre t env v1) →
                                (∀ (v0 : lop) (v1 v2 : ast.exp),
                                    v = Log v0 v1 v2 → v0 = Andalso → source_to_flat_compile_exp_pre t env v1) →
                                  (∀ (v0 : lop) (v1 v2 : ast.exp),
                                      v = Log v0 v1 v2 → v0 = Andalso → source_to_flat_compile_exp_pre t env v2) →
                                    (∀ (v0 : lop) (v1 v2 : ast.exp),
                                        v = Log v0 v1 v2 → v0 = Orelse → source_to_flat_compile_exp_pre t env v1) →
                                      (∀ (v0 : lop) (v1 v2 : ast.exp),
                                          v = Log v0 v1 v2 → v0 = Orelse → source_to_flat_compile_exp_pre t env v2) →
                                        (∀ (v0 v1 v2 : ast.exp),
                                            v = If v0 v1 v2 → source_to_flat_compile_exp_pre t env v0) →
                                          (∀ (v0 v1 v2 : ast.exp),
                                              v = If v0 v1 v2 → source_to_flat_compile_exp_pre t env v1) →
                                            (∀ (v0 v1 v2 : ast.exp),
                                                v = If v0 v1 v2 → source_to_flat_compile_exp_pre t env v2) →
                                              (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                                  v = Mat v0 v1 → source_to_flat_compile_exp_pre t env v0) →
                                                (∀ (v0 : ast.exp) (v1 : List (ast.pat × ast.exp)),
                                                    v = Mat v0 v1 → source_to_flat_compile_pes_pre t env v1) →
                                                  (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                                      v = Let v0 v1 v2 →
                                                        v0 = none → source_to_flat_compile_exp_pre t env v1) →
                                                    (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                                        v = Let v0 v1 v2 →
                                                          v0 = none → source_to_flat_compile_exp_pre t env v2) →
                                                      (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                                          v = Let v0 v1 v2 →
                                                            ∀ (v0' : mlstring),
                                                              v0 = some v0' →
                                                                source_to_flat_compile_exp_pre (v0' :: t) env v1) →
                                                        (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                                            v = Let v0 v1 v2 →
                                                              ∀ (v0' : mlstring),
                                                                v0 = some v0' →
                                                                  source_to_flat_compile_exp_pre t
                                                                    (match env with
                                                                    | .mk v4 v5 =>
                                                                      { c := v4,
                                                                        v :=
                                                                          «namespace».nsBind v0' (Local None v0')
                                                                            (environment.v { c := v4, v := v5 }) })
                                                                    v2) →
                                                          (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                                              v = Letrec v0 v1 →
                                                                ∀ (v : List mlstring),
                                                                  v = MAP Prod.fst v0 →
                                                                    ∀
                                                                      (v' :
                                                                        «namespace».namespace mlstring mlstring var_name),
                                                                      v' =
                                                                          «namespace».nsBindList
                                                                            (MAP (fun v3 => (v3, Local None v3)) v)
                                                                            (environment.v env) →
                                                                        source_to_flat_compile_funs_pre t
                                                                          (match env with
                                                                          | .mk v4 _ => { c := v4, v := v' })
                                                                          v0) →
                                                            (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                                                v = Letrec v0 v1 →
                                                                  ∀ (v : List mlstring),
                                                                    v = MAP Prod.fst v0 →
                                                                      ∀
                                                                        (v' :
                                                                          «namespace».namespace mlstring mlstring var_name),
                                                                        v' =
                                                                            «namespace».nsBindList
                                                                              (MAP (fun v3 => (v3, Local None v3)) v)
                                                                              (environment.v env) →
                                                                          source_to_flat_compile_exp_pre t
                                                                            (match env with
                                                                            | .mk v4 _ => { c := v4, v := v' })
                                                                            v1) →
                                                              (∀ (v0 : ast.exp) (v1 : ast_t),
                                                                  v = Tannot v0 v1 →
                                                                    source_to_flat_compile_exp_pre t env v0) →
                                                                (∀ (v0 : ast.exp) (v1 : locs),
                                                                    v = Lannot v0 v1 →
                                                                      source_to_flat_compile_exp_pre t env v0) →
                                                                  (∀ (v0 : List mlstring) (v1 : ast.exp),
                                                                      v = Open v0 v1 →
                                                                        ∀ (v : Option environment),
                                                                          v = open_compile_env v0 env →
                                                                            ∀ (v0 : environment),
                                                                              v = some v0 →
                                                                                source_to_flat_compile_exp_pre t
                                                                                  (extend_env v0 env) v1) →
                                                                    (∀ (v0 : ast.exp) (v1 : shape_assert),
                                                                        v = Assert v0 v1 →
                                                                          source_to_flat_compile_exp_pre t env v0) →
                                                                      source_to_flat_compile_exp_pre t env v
inductive source_to_flat_compile_exps_pre : List mlstring → environment → List ast.exp → Prop where
  | rule2 : ∀ (t : List mlstring) (env : environment) (v : List ast.exp),
        (∀ (v0 : ast.exp) (v1 : List ast.exp), v = v0 :: v1 → source_to_flat_compile_exp_pre t env v0) →
          (∀ (v0 : ast.exp) (v1 : List ast.exp), v = v0 :: v1 → source_to_flat_compile_exps_pre t env v1) →
            source_to_flat_compile_exps_pre t env v
inductive source_to_flat_compile_pes_pre : List mlstring → environment → List (ast.pat × ast.exp) → Prop where
  | rule3 : ∀ (t : List mlstring) (env : environment) (v : List (ast.pat × ast.exp)),
        (∀ (v0 : ast.pat × ast.exp) (v1 : List (ast.pat × ast.exp)),
            v = v0 :: v1 →
              ∀ (v0' : ast.pat) (v1' : ast.exp),
                v0 = (v0', v1') →
                  ∀ (v : List mlstring),
                    v = pat_bindings v0' →
                      ∀ (v' : List (mlstring × var_name)),
                        v' = pat_tups None v →
                          source_to_flat_compile_exp_pre t
                            (match env with
                            | .mk v6 v7 => { c := v6, v := «namespace».nsBindList v' (environment.v { c := v6, v := v7 }) })
                            v1') →
          (∀ (v0 : ast.pat × ast.exp) (v1 : List (ast.pat × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : ast.pat) (v1' : ast.exp),
                  v0 = (v0', v1') →
                    ∀ (v : List mlstring),
                      v = pat_bindings v0' →
                        ∀ (v' : List (mlstring × var_name)),
                          v' = pat_tups None v → source_to_flat_compile_pes_pre t env v1) →
            source_to_flat_compile_pes_pre t env v
inductive source_to_flat_compile_funs_pre : List mlstring → environment → List (mlstring × mlstring × ast.exp) → Prop where
  | rule4 : ∀ (t : List mlstring) (env : environment) (v : List (mlstring × mlstring × ast.exp)),
        (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
            v = v0 :: v1 →
              ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                v0 = (v0', v1') →
                  ∀ (v0'' : mlstring) (v1'' : ast.exp),
                    v1' = (v0'', v1'') →
                      source_to_flat_compile_exp_pre (v0' :: t)
                        (match env with
                        | .mk v6 v7 =>
                          { c := v6, v := «namespace».nsBind v0'' (Local None v0'') (environment.v { c := v6, v := v7 }) })
                        v1'') →
          (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                  v0 = (v0', v1') →
                    ∀ (v0'' : mlstring) (v1'' : ast.exp), v1' = (v0'', v1'') → source_to_flat_compile_funs_pre t env v1) →
            source_to_flat_compile_funs_pre t env v
end

/- HOL4: (∀t0 n next env envs v.
     (∀v0 v1. v = Dmod v0 v1 ⇒ compile_decs_alt_pre (v0::t0) n next env envs v1) ∧
     (∀v0 v1.
        v = Dlocal v0 v1 ⇒
        compile_decs_alt_pre t0 n next env envs v0 ∧
        ∀v. v = compile_decs_alt t0 n next env envs v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              ∀v0' v1''.
                v1' = (v0',v1'') ⇒
                ∀v0'' v1'³'.
                  v1'' = (v0'',v1'³') ⇒
                  ∀v0'³' v1''. v1'³' = (v0'³',v1'') ⇒ compile_decs_alt_pre t0 v0 v0' (extend_env v0'' env) v0'³' v1) ⇒
     compile_dec_alt_pre t0 n next env envs v) ∧
  ∀t n next env envs v.
    (∀v0 v1.
       v = v0::v1 ⇒
       compile_dec_alt_pre t n next env envs v0 ∧
       ∀v. v = compile_dec_alt t n next env envs v0 ⇒
           ∀v0 v1'.
             v = (v0,v1') ⇒
             ∀v0' v1''.
               v1' = (v0',v1'') ⇒
               ∀v0'' v1'³'.
                 v1'' = (v0'',v1'³') ⇒
                 ∀v0'³' v1''. v1'³' = (v0'³',v1'') ⇒ compile_decs_alt_pre t v0 v0' (extend_env v0'' env) v0'³' v1) ⇒
    compile_decs_alt_pre t n next env envs v -/
mutual
inductive compile_dec_alt_pre : List mlstring → Nat → next_indices → environment → environment_generation_store → dec → Prop where
  | rule1 : ∀ (t0 : List mlstring) (n : Nat) (next : next_indices) (env : environment) (envs : environment_generation_store)
        (v : dec),
        (∀ (v0 : mlstring) (v1 : List dec), v = Dmod v0 v1 → compile_decs_alt_pre (v0 :: t0) n next env envs v1) →
          (∀ (v0 v1 : List dec), v = Dlocal v0 v1 → compile_decs_alt_pre t0 n next env envs v0) →
            (∀ (v0 v1 : List dec),
                v = Dlocal v0 v1 →
                  ∀ (v : Nat × next_indices × environment × environment_generation_store × List flatLang.exp),
                    v = compile_decs_alt t0 n next env envs v0 →
                      ∀ (v0 : Nat) (v1' : next_indices × environment × environment_generation_store × List flatLang.exp),
                        v = (v0, v1') →
                          ∀ (v0' : next_indices) (v1'' : environment × environment_generation_store × List flatLang.exp),
                            v1' = (v0', v1'') →
                              ∀ (v0'' : environment) (v1''' : environment_generation_store × List flatLang.exp),
                                v1'' = (v0'', v1''') →
                                  ∀ (v0''' : environment_generation_store) (v1'' : List flatLang.exp),
                                    v1''' = (v0''', v1'') → compile_decs_alt_pre t0 v0 v0' (extend_env v0'' env) v0''' v1) →
              compile_dec_alt_pre t0 n next env envs v
inductive compile_decs_alt_pre : List mlstring → Nat → next_indices → environment → environment_generation_store → List dec → Prop where
  | rule2 : ∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment) (envs : environment_generation_store)
        (v : List dec),
        (∀ (v0 : dec) (v1 : List dec), v = v0 :: v1 → compile_dec_alt_pre t n next env envs v0) →
          (∀ (v0 : dec) (v1 : List dec),
              v = v0 :: v1 →
                ∀ (v : Nat × next_indices × environment × environment_generation_store × List flatLang.exp),
                  v = compile_dec_alt t n next env envs v0 →
                    ∀ (v0 : Nat) (v1' : next_indices × environment × environment_generation_store × List flatLang.exp),
                      v = (v0, v1') →
                        ∀ (v0' : next_indices) (v1'' : environment × environment_generation_store × List flatLang.exp),
                          v1' = (v0', v1'') →
                            ∀ (v0'' : environment) (v1''' : environment_generation_store × List flatLang.exp),
                              v1'' = (v0'', v1''') →
                                ∀ (v0''' : environment_generation_store) (v1'' : List flatLang.exp),
                                  v1''' = (v0''', v1'') → compile_decs_alt_pre t v0 v0' (extend_env v0'' env) v0''' v1) →
            compile_decs_alt_pre t n next env envs v
end

/- HOL4: ∀v0 v1 v2 v exp.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1'.
         v' = (v0,v1') ⇒
         ∀n. v0 = SUC n ⇒
             ∀v0 v1''.
               v1' = v0::v1'' ⇒
               ∀v0' v1'³'.
                 v0 = (v0',v1'³') ⇒
                 (v0' = Pany ⇒ ∀v0 v1'⁴'. v1'³' = (v0,v1'⁴') ⇒ compile_pat_bindings_clocked_pre n v1 v2 v1'' exp) ∧
                 (∀v0''.
                    v0' = Pvar v0'' ⇒ ∀v0 v1'⁴'. v1'³' = (v0,v1'⁴') ⇒ compile_pat_bindings_clocked_pre n v1 v2 v1'' exp) ∧
                 (∀v0''.
                    v0' = Plit v0'' ⇒ ∀v0 v1'⁴'. v1'³' = (v0,v1'⁴') ⇒ compile_pat_bindings_clocked_pre n v1 v2 v1'' exp) ∧
                 (∀v0'' v1'⁴'.
                    v0' = Pcon v0'' v1'⁴' ⇒
                    ∀v0 v1'⁵'.
                      v1'³' = (v0,v1'⁵') ⇒
                      ∀v'.
                        v' =
                        MAP
                          (λv12.
                             (let
                                v15 = v2 + 1 + FST v12;
                                v16 = enc_num_to_name v15
                              in
                                ((FST v12,v16),SND v12,v15,Var_local v1 v16))) (enumerate 0 v1'⁴') ⇒
                        compile_pat_bindings_clocked_pre n v1 (v2 + 2 + LENGTH v1'⁴') (MAP SND v' ++ v1'') exp) ∧
                 (∀v0'' v1'⁴'.
                    v0' = Pas v0'' v1'⁴' ⇒
                    ∀v0' v1'⁴'.
                      v1'³' = (v0',v1'⁴') ⇒
                      ∀v'.
                        v' = enc_num_to_name (v2 + 1) ⇒
                        compile_pat_bindings_clocked_pre n v1 (v2 + 2) ((v0'',v2 + 1,Var_local v1 v')::v1'') exp) ∧
                 ∀v0''.
                   v0' = Pref v0'' ⇒
                   ∀v0' v1'⁴'.
                     v1'³' = (v0',v1'⁴') ⇒
                     ∀v'.
                       v' = enc_num_to_name (v2 + 1) ⇒
                       compile_pat_bindings_clocked_pre n v1 (v2 + 2) ((v0'',v2 + 1,Var_local v1 v')::v1'') exp) ⇒
    compile_pat_bindings_clocked_pre v0 v1 v2 v exp -/
inductive compile_pat_bindings_clocked_pre : Nat → tra → Nat → List (flatLang.pat × Nat × flatLang.exp) → flatLang.exp → Prop where
  | rule1 : ∀ (v0 : Nat) (v1 : tra) (v2 : Nat) (v : List (flatLang.pat × Nat × flatLang.exp)) (exp : flatLang.exp),
        (∀ (v' : Nat × List (flatLang.pat × Nat × flatLang.exp)),
            v' = (v0, v) →
              ∀ (v0 : Nat) (v1' : List (flatLang.pat × Nat × flatLang.exp)),
                v' = (v0, v1') →
                  ∀ (n : Nat),
                    v0 = Nat.succ n →
                      ∀ (v0 : flatLang.pat × Nat × flatLang.exp) (v1'' : List (flatLang.pat × Nat × flatLang.exp)),
                        v1' = v0 :: v1'' →
                          ∀ (v0' : flatLang.pat) (v1''' : Nat × flatLang.exp),
                            v0 = (v0', v1''') →
                              v0' = Pany →
                                ∀ (v0 : Nat) (v1'''' : flatLang.exp),
                                  v1''' = (v0, v1'''') → compile_pat_bindings_clocked_pre n v1 v2 v1'' exp) →
          (∀ (v' : Nat × List (flatLang.pat × Nat × flatLang.exp)),
              v' = (v0, v) →
                ∀ (v0 : Nat) (v1' : List (flatLang.pat × Nat × flatLang.exp)),
                  v' = (v0, v1') →
                    ∀ (n : Nat),
                      v0 = Nat.succ n →
                        ∀ (v0 : flatLang.pat × Nat × flatLang.exp) (v1'' : List (flatLang.pat × Nat × flatLang.exp)),
                          v1' = v0 :: v1'' →
                            ∀ (v0' : flatLang.pat) (v1''' : Nat × flatLang.exp),
                              v0 = (v0', v1''') →
                                ∀ (v0'' : mlstring),
                                  v0' = Pvar v0'' →
                                    ∀ (v0 : Nat) (v1'''' : flatLang.exp),
                                      v1''' = (v0, v1'''') → compile_pat_bindings_clocked_pre n v1 v2 v1'' exp) →
            (∀ (v' : Nat × List (flatLang.pat × Nat × flatLang.exp)),
                v' = (v0, v) →
                  ∀ (v0 : Nat) (v1' : List (flatLang.pat × Nat × flatLang.exp)),
                    v' = (v0, v1') →
                      ∀ (n : Nat),
                        v0 = Nat.succ n →
                          ∀ (v0 : flatLang.pat × Nat × flatLang.exp) (v1'' : List (flatLang.pat × Nat × flatLang.exp)),
                            v1' = v0 :: v1'' →
                              ∀ (v0' : flatLang.pat) (v1''' : Nat × flatLang.exp),
                                v0 = (v0', v1''') →
                                  ∀ (v0'' : ast.lit),
                                    v0' = Plit v0'' →
                                      ∀ (v0 : Nat) (v1'''' : flatLang.exp),
                                        v1''' = (v0, v1'''') → compile_pat_bindings_clocked_pre n v1 v2 v1'' exp) →
              (∀ (v' : Nat × List (flatLang.pat × Nat × flatLang.exp)),
                  v' = (v0, v) →
                    ∀ (v0 : Nat) (v1' : List (flatLang.pat × Nat × flatLang.exp)),
                      v' = (v0, v1') →
                        ∀ (n : Nat),
                          v0 = Nat.succ n →
                            ∀ (v0 : flatLang.pat × Nat × flatLang.exp) (v1'' : List (flatLang.pat × Nat × flatLang.exp)),
                              v1' = v0 :: v1'' →
                                ∀ (v0' : flatLang.pat) (v1''' : Nat × flatLang.exp),
                                  v0 = (v0', v1''') →
                                    ∀ (v0'' : Option (Nat × Option (Nat × List (Nat × Nat)))) (v1'''' : List flatLang.pat),
                                      v0' = Pcon v0'' v1'''' →
                                        ∀ (v0 : Nat) (v1''''' : flatLang.exp),
                                          v1''' = (v0, v1''''') →
                                            ∀ (v' : List ((Nat × mlstring) × flatLang.pat × Nat × flatLang.exp)),
                                              v' =
                                                  MAP
                                                    (fun v12 =>
                                                      let v15 := v2 + (1 : Nat) + Prod.fst v12;
                                                      let v16 := enc_num_to_name v15;
                                                      ((Prod.fst v12, v16), Prod.snd v12, v15, Var_local v1 v16))
                                                    (enumerate 0 v1'''') →
                                                compile_pat_bindings_clocked_pre n v1 (v2 + (2 : Nat) + LENGTH v1'''')
                                                  (APPEND (MAP Prod.snd v') v1'') exp) →
                (∀ (v' : Nat × List (flatLang.pat × Nat × flatLang.exp)),
                    v' = (v0, v) →
                      ∀ (v0 : Nat) (v1' : List (flatLang.pat × Nat × flatLang.exp)),
                        v' = (v0, v1') →
                          ∀ (n : Nat),
                            v0 = Nat.succ n →
                              ∀ (v0 : flatLang.pat × Nat × flatLang.exp) (v1'' : List (flatLang.pat × Nat × flatLang.exp)),
                                v1' = v0 :: v1'' →
                                  ∀ (v0' : flatLang.pat) (v1''' : Nat × flatLang.exp),
                                    v0 = (v0', v1''') →
                                      ∀ (v0'' : flatLang.pat) (v1'''' : mlstring),
                                        v0' = Pas v0'' v1'''' →
                                          ∀ (v0' : Nat) (v1'''' : flatLang.exp),
                                            v1''' = (v0', v1'''') →
                                              ∀ (v' : mlstring),
                                                v' = enc_num_to_name (v2 + (1 : Nat)) →
                                                  compile_pat_bindings_clocked_pre n v1 (v2 + (2 : Nat))
                                                    ((v0'', v2 + (1 : Nat), Var_local v1 v') :: v1'') exp) →
                  (∀ (v' : Nat × List (flatLang.pat × Nat × flatLang.exp)),
                      v' = (v0, v) →
                        ∀ (v0 : Nat) (v1' : List (flatLang.pat × Nat × flatLang.exp)),
                          v' = (v0, v1') →
                            ∀ (n : Nat),
                              v0 = Nat.succ n →
                                ∀ (v0 : flatLang.pat × Nat × flatLang.exp)
                                  (v1'' : List (flatLang.pat × Nat × flatLang.exp)),
                                  v1' = v0 :: v1'' →
                                    ∀ (v0' : flatLang.pat) (v1''' : Nat × flatLang.exp),
                                      v0 = (v0', v1''') →
                                        ∀ (v0'' : flatLang.pat),
                                          v0' = Pref v0'' →
                                            ∀ (v0' : Nat) (v1'''' : flatLang.exp),
                                              v1''' = (v0', v1'''') →
                                                ∀ (v' : mlstring),
                                                  v' = enc_num_to_name (v2 + (1 : Nat)) →
                                                    compile_pat_bindings_clocked_pre n v1 (v2 + (2 : Nat))
                                                      ((v0'', v2 + (1 : Nat), Var_local v1 v') :: v1'') exp) →
                    compile_pat_bindings_clocked_pre v0 v1 v2 v exp

end to_data_cv

namespace to_data_cv
open HOL
open backend_common (tra)
open bvi (LetCall Return Var)
open bvi_inline (inline_exps)
open bvi_tailrec (is_const v_ty)
open bvi_tmc (subst)
open bvl_inline (is_rec_list is_rec_sing is_small_list is_small_sing let_op_list must_inline tick_inline_sing)
open closLang (App ConstCons Fn Letrec const const_part op)
open clos_to_bvl (add_parts get_src_names_list get_src_names_sing)
open dataLang (prog)
open data_live (compile)
open db_vars (db_var_set)
open mlstring (mlstring)
open sptree (insert lookup)

/- HOL4: (∀v l.
     (∀v0 v1 v2 v3.
        v = If v0 v1 v2 v3 ⇒
        (clos_to_bvl_get_src_names_sing_pre v3 l ∧ clos_to_bvl_get_src_names_sing_pre v2 (get_src_names_sing v3 l)) ∧
        clos_to_bvl_get_src_names_sing_pre v1 (get_src_names_sing v2 (get_src_names_sing v3 l))) ∧
     (∀v0 v1 v2.
        v = Let v0 v1 v2 ⇒
        clos_to_bvl_get_src_names_sing_pre v2 l ∧ clos_to_bvl_get_src_names_list_pre v1 (get_src_names_sing v2 l)) ∧
     (∀v0 v1. v = Raise v0 v1 ⇒ clos_to_bvl_get_src_names_sing_pre v1 l) ∧
     (∀v0 v1 v2.
        v = Handle v0 v1 v2 ⇒
        clos_to_bvl_get_src_names_sing_pre v2 l ∧ clos_to_bvl_get_src_names_sing_pre v1 (get_src_names_sing v2 l)) ∧
     (∀v0 v1. v = Tick v0 v1 ⇒ clos_to_bvl_get_src_names_sing_pre v1 l) ∧
     (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ clos_to_bvl_get_src_names_list_pre v3 l) ∧
     (∀v0 v1 v2 v3.
        v = App v0 v1 v2 v3 ⇒
        clos_to_bvl_get_src_names_sing_pre v2 l ∧ clos_to_bvl_get_src_names_list_pre v3 (get_src_names_sing v2 l)) ∧
     (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ clos_to_bvl_get_src_names_sing_pre v4 l) ∧
     (∀v0 v1 v2 v3 v4.
        v = Letrec v0 v1 v2 v3 v4 ⇒
        clos_to_bvl_get_src_names_list_pre (MAP SND v3) l ∧
        ∀v. v = get_src_names_list (MAP SND v3) l ⇒ clos_to_bvl_get_src_names_sing_pre v4 v) ∧
     (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ clos_to_bvl_get_src_names_list_pre v2 l) ⇒
     clos_to_bvl_get_src_names_sing_pre v l) ∧
  ∀v l.
    (∀v0 v1.
       v = v0::v1 ⇒
       clos_to_bvl_get_src_names_sing_pre v0 l ∧ clos_to_bvl_get_src_names_list_pre v1 (get_src_names_sing v0 l)) ⇒
    clos_to_bvl_get_src_names_list_pre v l -/
mutual
inductive clos_to_bvl_get_src_names_sing_pre : closLang.exp → spt mlstring → Prop where
  | rule1 : ∀ (v : closLang.exp) (l : spt mlstring),
        (∀ (v0 : tra) (v1 v2 v3 : closLang.exp), v = closLang.If v0 v1 v2 v3 → clos_to_bvl_get_src_names_sing_pre v3 l) →
          (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
              v = closLang.If v0 v1 v2 v3 → clos_to_bvl_get_src_names_sing_pre v2 (get_src_names_sing v3 l)) →
            (∀ (v0 : tra) (v1 v2 v3 : closLang.exp),
                v = closLang.If v0 v1 v2 v3 →
                  clos_to_bvl_get_src_names_sing_pre v1 (get_src_names_sing v2 (get_src_names_sing v3 l))) →
              (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                  v = closLang.Let v0 v1 v2 → clos_to_bvl_get_src_names_sing_pre v2 l) →
                (∀ (v0 : tra) (v1 : List closLang.exp) (v2 : closLang.exp),
                    v = closLang.Let v0 v1 v2 → clos_to_bvl_get_src_names_list_pre v1 (get_src_names_sing v2 l)) →
                  (∀ (v0 : tra) (v1 : closLang.exp), v = closLang.Raise v0 v1 → clos_to_bvl_get_src_names_sing_pre v1 l) →
                    (∀ (v0 : tra) (v1 v2 : closLang.exp),
                        v = closLang.Handle v0 v1 v2 → clos_to_bvl_get_src_names_sing_pre v2 l) →
                      (∀ (v0 : tra) (v1 v2 : closLang.exp),
                          v = closLang.Handle v0 v1 v2 → clos_to_bvl_get_src_names_sing_pre v1 (get_src_names_sing v2 l)) →
                        (∀ (v0 : tra) (v1 : closLang.exp),
                            v = closLang.Tick v0 v1 → clos_to_bvl_get_src_names_sing_pre v1 l) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List closLang.exp),
                              v = closLang.Call v0 v1 v2 v3 → clos_to_bvl_get_src_names_list_pre v3 l) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                v = App v0 v1 v2 v3 → clos_to_bvl_get_src_names_sing_pre v2 l) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : closLang.exp) (v3 : List closLang.exp),
                                  v = App v0 v1 v2 v3 → clos_to_bvl_get_src_names_list_pre v3 (get_src_names_sing v2 l)) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat)
                                    (v4 : closLang.exp), v = Fn v0 v1 v2 v3 v4 → clos_to_bvl_get_src_names_sing_pre v4 l) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                      (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                      v = Letrec v0 v1 v2 v3 v4 → clos_to_bvl_get_src_names_list_pre (MAP Prod.snd v3) l) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × closLang.exp)) (v4 : closLang.exp),
                                        v = Letrec v0 v1 v2 v3 v4 →
                                          ∀ (v : spt mlstring),
                                            v = get_src_names_list (MAP Prod.snd v3) l →
                                              clos_to_bvl_get_src_names_sing_pre v4 v) →
                                      (∀ (v0 : tra) (v1 : op) (v2 : List closLang.exp),
                                          v = closLang.Op v0 v1 v2 → clos_to_bvl_get_src_names_list_pre v2 l) →
                                        clos_to_bvl_get_src_names_sing_pre v l
inductive clos_to_bvl_get_src_names_list_pre : List closLang.exp → spt mlstring → Prop where
  | rule2 : ∀ (v : List closLang.exp) (l : spt mlstring),
        (∀ (v0 : closLang.exp) (v1 : List closLang.exp), v = v0 :: v1 → clos_to_bvl_get_src_names_sing_pre v0 l) →
          (∀ (v0 : closLang.exp) (v1 : List closLang.exp),
              v = v0 :: v1 → clos_to_bvl_get_src_names_list_pre v1 (get_src_names_sing v0 l)) →
            clos_to_bvl_get_src_names_list_pre v l
end

/- HOL4: (∀v n aux acc.
     (∀v0 v1. v = ConstCons v0 v1 ⇒ clos_to_bvl_add_parts_list_pre v1 n aux acc) ⇒ clos_to_bvl_add_parts_pre v n aux acc) ∧
  ∀v n aux acc.
    (∀v0 v1.
       v = v0::v1 ⇒
       clos_to_bvl_add_parts_pre v0 n aux acc ∧
       ∀v. v = add_parts v0 n aux acc ⇒
           ∀v0 v1'.
             v = (v0,v1') ⇒
             ∀v0' v1''.
               v1' = (v0',v1'') ⇒ ∀v0' v1'³'. v1'' = (v0',v1'³') ⇒ clos_to_bvl_add_parts_list_pre v1 v0 v0' v1'³') ⇒
    clos_to_bvl_add_parts_list_pre v n aux acc -/
mutual
inductive clos_to_bvl_add_parts_pre : const → Nat → spt (List (const_part × Nat)) → List const_part → Prop where
  | rule1 : ∀ (v : const) (n : Nat) (aux : spt (List (const_part × Nat))) (acc : List const_part),
        (∀ (v0 : Nat) (v1 : List const), v = ConstCons v0 v1 → clos_to_bvl_add_parts_list_pre v1 n aux acc) →
          clos_to_bvl_add_parts_pre v n aux acc
inductive clos_to_bvl_add_parts_list_pre : List const → Nat → spt (List (const_part × Nat)) → List const_part → Prop where
  | rule2 : ∀ (v : List const) (n : Nat) (aux : spt (List (const_part × Nat))) (acc : List const_part),
        (∀ (v0 : const) (v1 : List const), v = v0 :: v1 → clos_to_bvl_add_parts_pre v0 n aux acc) →
          (∀ (v0 : const) (v1 : List const),
              v = v0 :: v1 →
                ∀ (v : Nat × Nat × spt (List (const_part × Nat)) × List const_part),
                  v = add_parts v0 n aux acc →
                    ∀ (v0 : Nat) (v1' : Nat × spt (List (const_part × Nat)) × List const_part),
                      v = (v0, v1') →
                        ∀ (v0' : Nat) (v1'' : spt (List (const_part × Nat)) × List const_part),
                          v1' = (v0', v1'') →
                            ∀ (v0' : spt (List (const_part × Nat))) (v1''' : List const_part),
                              v1'' = (v0', v1''') → clos_to_bvl_add_parts_list_pre v1 v0 v0' v1''') →
            clos_to_bvl_add_parts_list_pre v n aux acc
end

/- HOL4: (∀l n v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvl_handle_compile_sing_pre l n v0 ∧
        ∀v. v = compile_sing l n v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              ∀v0 v1''.
                v1' = (v0,v1'') ⇒
                ∀v0 v1'³'.
                  v1'' = (v0,v1'³') ⇒
                  bvl_handle_compile_sing_pre l n v1 ∧
                  ∀v. v = compile_sing l n v1 ⇒
                      ∀v0 v1.
                        v = (v0,v1) ⇒
                        ∀v0 v1'. v1 = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ bvl_handle_compile_sing_pre l n v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        (NULL v0 ⇒ bvl_handle_compile_sing_pre l n v1) ∧
        (¬NULL v0 ⇒
         ∀v. v = LENGTH v0 ⇒
             bvl_handle_compile_list_pre l n v0 ∧
             ∀v'.
               v' = compile_list l n v0 ⇒
               ∀v0 v1'.
                 v' = (v0,v1') ⇒
                 ∀v0 v1''. v1' = (v0,v1'') ⇒ ∀v0 v1'³'. v1'' = (v0,v1'³') ⇒ bvl_handle_compile_sing_pre l (n + v) v1)) ∧
     (∀v0. v = Raise v0 ⇒ bvl_handle_compile_sing_pre l n v0) ∧
     (∀v0 v1.
        v = Handle v0 v1 ⇒
        bvl_handle_compile_sing_pre l n v0 ∧
        ∀v. v = compile_sing l n v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              ∀v0 v1''.
                v1' = (v0,v1'') ⇒ ∀v0 v1'³'. v1'' = (v0,v1'³') ⇒ ¬v1'³' ⇒ bvl_handle_compile_sing_pre l (n + 1) v1) ∧
     (∀v0. v = Tick v0 ⇒ bvl_handle_compile_sing_pre l n v0) ∧
     (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ bvl_handle_compile_list_pre l n v2) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvl_handle_compile_list_pre l n v1) ⇒
     bvl_handle_compile_sing_pre l n v) ∧
  ∀l n v.
    (∀v0 v1.
       v = v0::v1 ⇒
       bvl_handle_compile_sing_pre l n v0 ∧
       ∀v. v = compile_sing l n v0 ⇒
           ∀v0 v1'.
             v = (v0,v1') ⇒
             ∀v0 v1''. v1' = (v0,v1'') ⇒ ∀v0 v1'³'. v1'' = (v0,v1'³') ⇒ bvl_handle_compile_list_pre l n v1) ⇒
    bvl_handle_compile_list_pre l n v -/
mutual
inductive bvl_handle_compile_sing_pre : Nat → Nat → bvl.exp → Prop where
  | rule1 : ∀ (l n : Nat) (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_handle_compile_sing_pre l n v0) →
          (∀ (v0 v1 v2 : bvl.exp),
              v = bvl.If v0 v1 v2 →
                ∀ (v : bvl.exp × db_var_set × Nat × Prop),
                  v = bvl_handle.compile_sing l n v0 →
                    ∀ (v0 : bvl.exp) (v1' : db_var_set × Nat × Prop),
                      v = (v0, v1') →
                        ∀ (v0 : db_var_set) (v1'' : Nat × Prop),
                          v1' = (v0, v1'') →
                            ∀ (v0 : Nat) (v1''' : Prop), v1'' = (v0, v1''') → bvl_handle_compile_sing_pre l n v1) →
            (∀ (v0 v1 v2 : bvl.exp),
                v = bvl.If v0 v1 v2 →
                  ∀ (v : bvl.exp × db_var_set × Nat × Prop),
                    v = bvl_handle.compile_sing l n v0 →
                      ∀ (v0 : bvl.exp) (v1' : db_var_set × Nat × Prop),
                        v = (v0, v1') →
                          ∀ (v0 : db_var_set) (v1'' : Nat × Prop),
                            v1' = (v0, v1'') →
                              ∀ (v0 : Nat) (v1''' : Prop),
                                v1'' = (v0, v1''') →
                                  ∀ (v : bvl.exp × db_var_set × Nat × Prop),
                                    v = bvl_handle.compile_sing l n v1 →
                                      ∀ (v0 : bvl.exp) (v1 : db_var_set × Nat × Prop),
                                        v = (v0, v1) →
                                          ∀ (v0 : db_var_set) (v1' : Nat × Prop),
                                            v1 = (v0, v1') →
                                              ∀ (v0 : Nat) (v1'' : Prop),
                                                v1' = (v0, v1'') → bvl_handle_compile_sing_pre l n v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → NULL v0 → bvl_handle_compile_sing_pre l n v1) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                    v = bvl.Let v0 v1 → ¬NULL v0 → ∀ (v : Nat), v = LENGTH v0 → bvl_handle_compile_list_pre l n v0) →
                  (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                      v = bvl.Let v0 v1 →
                        ¬NULL v0 →
                          ∀ (v : Nat),
                            v = LENGTH v0 →
                              ∀ (v' : List bvl.exp × db_var_set × Nat × Prop),
                                v' = bvl_handle.compile_list l n v0 →
                                  ∀ (v0 : List bvl.exp) (v1' : db_var_set × Nat × Prop),
                                    v' = (v0, v1') →
                                      ∀ (v0 : db_var_set) (v1'' : Nat × Prop),
                                        v1' = (v0, v1'') →
                                          ∀ (v0 : Nat) (v1''' : Prop),
                                            v1'' = (v0, v1''') → bvl_handle_compile_sing_pre l (n + v) v1) →
                    (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_handle_compile_sing_pre l n v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_handle_compile_sing_pre l n v0) →
                        (∀ (v0 v1 : bvl.exp),
                            v = bvl.Handle v0 v1 →
                              ∀ (v : bvl.exp × db_var_set × Nat × Prop),
                                v = bvl_handle.compile_sing l n v0 →
                                  ∀ (v0 : bvl.exp) (v1' : db_var_set × Nat × Prop),
                                    v = (v0, v1') →
                                      ∀ (v0 : db_var_set) (v1'' : Nat × Prop),
                                        v1' = (v0, v1'') →
                                          ∀ (v0 : Nat) (v1''' : Prop),
                                            v1'' = (v0, v1''') →
                                              ¬v1''' → bvl_handle_compile_sing_pre l (n + (1 : Nat)) v1) →
                          (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_handle_compile_sing_pre l n v0) →
                            (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                                v = bvl.Call v0 v1 v2 → bvl_handle_compile_list_pre l n v2) →
                              (∀ (v0 : op) (v1 : List bvl.exp), v = bvl.Op v0 v1 → bvl_handle_compile_list_pre l n v1) →
                                bvl_handle_compile_sing_pre l n v
inductive bvl_handle_compile_list_pre : Nat → Nat → List bvl.exp → Prop where
  | rule2 : ∀ (l n : Nat) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_handle_compile_sing_pre l n v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp),
              v = v0 :: v1 →
                ∀ (v : bvl.exp × db_var_set × Nat × Prop),
                  v = bvl_handle.compile_sing l n v0 →
                    ∀ (v0 : bvl.exp) (v1' : db_var_set × Nat × Prop),
                      v = (v0, v1') →
                        ∀ (v0 : db_var_set) (v1'' : Nat × Prop),
                          v1' = (v0, v1'') →
                            ∀ (v0 : Nat) (v1''' : Prop), v1'' = (v0, v1''') → bvl_handle_compile_list_pre l n v1) →
            bvl_handle_compile_list_pre l n v
end

/- HOL4: (∀cs v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvl_inline_tick_inline_sing_pre cs v0 ∧ bvl_inline_tick_inline_sing_pre cs v1 ∧
        bvl_inline_tick_inline_sing_pre cs v2) ∧
     (∀v0 v1. v = Let v0 v1 ⇒ bvl_inline_tick_inline_list_pre cs v0 ∧ bvl_inline_tick_inline_sing_pre cs v1) ∧
     (∀v0. v = Raise v0 ⇒ bvl_inline_tick_inline_sing_pre cs v0) ∧
     (∀v0 v1. v = Handle v0 v1 ⇒ bvl_inline_tick_inline_sing_pre cs v0 ∧ bvl_inline_tick_inline_sing_pre cs v1) ∧
     (∀v0. v = Tick v0 ⇒ bvl_inline_tick_inline_sing_pre cs v0) ∧
     (∀v0 v1 v2.
        v = Call v0 v1 v2 ⇒
        (v1 = NONE ⇒ bvl_inline_tick_inline_list_pre cs v2) ∧
        ∀v0.
          v1 = SOME v0 ⇒
          ∀v. v = lookup v0 cs ⇒
              (v = NONE ⇒ bvl_inline_tick_inline_list_pre cs v2) ∧
              ∀v0. v = SOME v0 ⇒ ∀v0' v1. v0 = (v0',v1) ⇒ bvl_inline_tick_inline_list_pre cs v2) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvl_inline_tick_inline_list_pre cs v1) ⇒
     bvl_inline_tick_inline_sing_pre cs v) ∧
  ∀cs v.
    (∀v0 v1. v = v0::v1 ⇒ bvl_inline_tick_inline_sing_pre cs v0 ∧ bvl_inline_tick_inline_list_pre cs v1) ⇒
    bvl_inline_tick_inline_list_pre cs v -/
mutual
inductive bvl_inline_tick_inline_sing_pre : {α : Type} → spt (α × bvl.exp) → bvl.exp → Prop where
  | rule1 : ∀ (cs : spt (α × bvl.exp)) (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_tick_inline_sing_pre cs v0) →
          (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_tick_inline_sing_pre cs v1) →
            (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_tick_inline_sing_pre cs v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_inline_tick_inline_list_pre cs v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_inline_tick_inline_sing_pre cs v1) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_inline_tick_inline_sing_pre cs v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_inline_tick_inline_sing_pre cs v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_inline_tick_inline_sing_pre cs v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_inline_tick_inline_sing_pre cs v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 → v1 = none → bvl_inline_tick_inline_list_pre cs v2) →
                            (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                                v = bvl.Call v0 v1 v2 →
                                  ∀ (v0 : Nat),
                                    v1 = some v0 →
                                      ∀ (v : Option (α × bvl.exp)),
                                        v = lookup v0 cs → v = none → bvl_inline_tick_inline_list_pre cs v2) →
                              (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                                  v = bvl.Call v0 v1 v2 →
                                    ∀ (v0 : Nat),
                                      v1 = some v0 →
                                        ∀ (v : Option (α × bvl.exp)),
                                          v = lookup v0 cs →
                                            ∀ (v0 : α × bvl.exp),
                                              v = some v0 →
                                                ∀ (v0' : α) (v1 : bvl.exp),
                                                  v0 = (v0', v1) → bvl_inline_tick_inline_list_pre cs v2) →
                                (∀ (v0 : op) (v1 : List bvl.exp),
                                    v = bvl.Op v0 v1 → bvl_inline_tick_inline_list_pre cs v1) →
                                  bvl_inline_tick_inline_sing_pre cs v
inductive bvl_inline_tick_inline_list_pre : {α : Type} → spt (α × bvl.exp) → List bvl.exp → Prop where
  | rule2 : ∀ (cs : spt (α × bvl.exp)) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_inline_tick_inline_sing_pre cs v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_inline_tick_inline_list_pre cs v1) →
            bvl_inline_tick_inline_list_pre cs v
end

/- HOL4: (∀n v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        ∀v. v = n − 1 ⇒
            v ≠ 0 ⇒
            bvl_inline_is_small_sing_pre v v0 ∧
            ∀v'.
              v' = is_small_sing v v0 ⇒
              v' ≠ 0 ⇒
              bvl_inline_is_small_sing_pre v' v1 ∧
              ∀v''. v'' = is_small_sing v' v1 ⇒ v'' ≠ 0 ⇒ bvl_inline_is_small_sing_pre v'' v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        ∀v. v = n − 1 ⇒
            v ≠ 0 ⇒
            bvl_inline_is_small_list_pre v v0 ∧
            ∀v'. v' = is_small_list v v0 ⇒ v' ≠ 0 ⇒ bvl_inline_is_small_sing_pre v' v1) ∧
     (∀v0. v = Raise v0 ⇒ ∀v. v = n − 1 ⇒ v ≠ 0 ⇒ bvl_inline_is_small_sing_pre v v0) ∧
     (∀v0 v1.
        v = Handle v0 v1 ⇒
        ∀v. v = n − 1 ⇒
            v ≠ 0 ⇒
            bvl_inline_is_small_sing_pre v v0 ∧
            ∀v'. v' = is_small_sing v v0 ⇒ v' ≠ 0 ⇒ bvl_inline_is_small_sing_pre v' v1) ∧
     (∀v0. v = Tick v0 ⇒ bvl_inline_is_small_sing_pre n v0) ∧
     (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ ∀v. v = n − 1 ⇒ v ≠ 0 ⇒ bvl_inline_is_small_list_pre v v2) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ ∀v. v = n − 1 ⇒ v ≠ 0 ⇒ bvl_inline_is_small_list_pre v v1) ⇒
     bvl_inline_is_small_sing_pre n v) ∧
  ∀n v.
    (∀v0 v1.
       v = v0::v1 ⇒
       n ≠ 0 ⇒
       bvl_inline_is_small_sing_pre n v0 ∧ ∀v. v = is_small_sing n v0 ⇒ v ≠ 0 ⇒ bvl_inline_is_small_list_pre v v1) ⇒
    bvl_inline_is_small_list_pre n v -/
mutual
inductive bvl_inline_is_small_sing_pre : Nat → bvl.exp → Prop where
  | rule1 : ∀ (n : Nat) (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp),
            v = bvl.If v0 v1 v2 → ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → bvl_inline_is_small_sing_pre v v0) →
          (∀ (v0 v1 v2 : bvl.exp),
              v = bvl.If v0 v1 v2 →
                ∀ (v : Nat),
                  v = n - (1 : Nat) →
                    ¬v = 0 → ∀ (v' : Nat), v' = is_small_sing v v0 → ¬v' = 0 → bvl_inline_is_small_sing_pre v' v1) →
            (∀ (v0 v1 v2 : bvl.exp),
                v = bvl.If v0 v1 v2 →
                  ∀ (v : Nat),
                    v = n - (1 : Nat) →
                      ¬v = 0 →
                        ∀ (v' : Nat),
                          v' = is_small_sing v v0 →
                            ¬v' = 0 →
                              ∀ (v'' : Nat), v'' = is_small_sing v' v1 → ¬v'' = 0 → bvl_inline_is_small_sing_pre v'' v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                  v = bvl.Let v0 v1 → ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → bvl_inline_is_small_list_pre v v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                    v = bvl.Let v0 v1 →
                      ∀ (v : Nat),
                        v = n - (1 : Nat) →
                          ¬v = 0 → ∀ (v' : Nat), v' = is_small_list v v0 → ¬v' = 0 → bvl_inline_is_small_sing_pre v' v1) →
                  (∀ (v0 : bvl.exp),
                      v = bvl.Raise v0 → ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → bvl_inline_is_small_sing_pre v v0) →
                    (∀ (v0 v1 : bvl.exp),
                        v = bvl.Handle v0 v1 →
                          ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → bvl_inline_is_small_sing_pre v v0) →
                      (∀ (v0 v1 : bvl.exp),
                          v = bvl.Handle v0 v1 →
                            ∀ (v : Nat),
                              v = n - (1 : Nat) →
                                ¬v = 0 →
                                  ∀ (v' : Nat), v' = is_small_sing v v0 → ¬v' = 0 → bvl_inline_is_small_sing_pre v' v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_inline_is_small_sing_pre n v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 →
                                ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → bvl_inline_is_small_list_pre v v2) →
                            (∀ (v0 : op) (v1 : List bvl.exp),
                                v = bvl.Op v0 v1 →
                                  ∀ (v : Nat), v = n - (1 : Nat) → ¬v = 0 → bvl_inline_is_small_list_pre v v1) →
                              bvl_inline_is_small_sing_pre n v
inductive bvl_inline_is_small_list_pre : Nat → List bvl.exp → Prop where
  | rule2 : ∀ (n : Nat) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → ¬n = 0 → bvl_inline_is_small_sing_pre n v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp),
              v = v0 :: v1 → ¬n = 0 → ∀ (v : Nat), v = is_small_sing n v0 → ¬v = 0 → bvl_inline_is_small_list_pre v v1) →
            bvl_inline_is_small_list_pre n v
end

/- HOL4: (∀n v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvl_inline_is_rec_sing_pre n v0 ∧
        (¬is_rec_sing n v0 ⇒ bvl_inline_is_rec_sing_pre n v1 ∧ (¬is_rec_sing n v1 ⇒ bvl_inline_is_rec_sing_pre n v2))) ∧
     (∀v0 v1. v = Let v0 v1 ⇒ bvl_inline_is_rec_list_pre n v0 ∧ (¬is_rec_list n v0 ⇒ bvl_inline_is_rec_sing_pre n v1)) ∧
     (∀v0. v = Raise v0 ⇒ bvl_inline_is_rec_sing_pre n v0) ∧
     (∀v0 v1. v = Handle v0 v1 ⇒ bvl_inline_is_rec_sing_pre n v0 ∧ (¬is_rec_sing n v0 ⇒ bvl_inline_is_rec_sing_pre n v1)) ∧
     (∀v0. v = Tick v0 ⇒ bvl_inline_is_rec_sing_pre n v0) ∧
     (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ v1 ≠ SOME n ⇒ bvl_inline_is_rec_list_pre n v2) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvl_inline_is_rec_list_pre n v1) ⇒
     bvl_inline_is_rec_sing_pre n v) ∧
  ∀n v.
    (∀v0 v1. v = v0::v1 ⇒ bvl_inline_is_rec_sing_pre n v0 ∧ (¬is_rec_sing n v0 ⇒ bvl_inline_is_rec_list_pre n v1)) ⇒
    bvl_inline_is_rec_list_pre n v -/
mutual
inductive bvl_inline_is_rec_sing_pre : Nat → bvl.exp → Prop where
  | rule1 : ∀ (n : Nat) (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_is_rec_sing_pre n v0) →
          (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → ¬is_rec_sing n v0 → bvl_inline_is_rec_sing_pre n v1) →
            (∀ (v0 v1 v2 : bvl.exp),
                v = bvl.If v0 v1 v2 → ¬is_rec_sing n v0 → ¬is_rec_sing n v1 → bvl_inline_is_rec_sing_pre n v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_inline_is_rec_list_pre n v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                    v = bvl.Let v0 v1 → ¬is_rec_list n v0 → bvl_inline_is_rec_sing_pre n v1) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_inline_is_rec_sing_pre n v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_inline_is_rec_sing_pre n v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → ¬is_rec_sing n v0 → bvl_inline_is_rec_sing_pre n v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_inline_is_rec_sing_pre n v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 → ¬v1 = some n → bvl_inline_is_rec_list_pre n v2) →
                            (∀ (v0 : op) (v1 : List bvl.exp), v = bvl.Op v0 v1 → bvl_inline_is_rec_list_pre n v1) →
                              bvl_inline_is_rec_sing_pre n v
inductive bvl_inline_is_rec_list_pre : Nat → List bvl.exp → Prop where
  | rule2 : ∀ (n : Nat) (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_inline_is_rec_sing_pre n v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → ¬is_rec_sing n v0 → bvl_inline_is_rec_list_pre n v1) →
            bvl_inline_is_rec_list_pre n v
end

/- HOL4: ∀limit cs v aux.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0'' v1''.
           v1' = (v0'',v1'') ⇒
           ∀v0'³' v1'³'.
             v1'' = (v0'³',v1'³') ⇒
             ∀v. v = tick_inline_sing cs v0'³' ⇒
                 ∀v'.
                   v' = (if must_inline v0' limit v then insert v0' (v0'',v) cs else cs) ⇒
                   bvl_inline_tick_inline_all_pre limit v' v1 ((v0',v0'',v,v1'³')::aux)) ⇒
    bvl_inline_tick_inline_all_pre limit cs v aux -/
inductive bvl_inline_tick_inline_all_pre : {α : Type} → Nat → spt (Nat × bvl.exp) → List (Nat × Nat × bvl.exp × α) → List (Nat × Nat × bvl.exp × α) → Prop where
  | rule1 : ∀ (limit : Nat) (cs : spt (Nat × bvl.exp)) (v aux : List (Nat × Nat × bvl.exp × α)),
        (∀ (v0 : Nat × Nat × bvl.exp × α) (v1 : List (Nat × Nat × bvl.exp × α)),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : Nat × bvl.exp × α),
                v0 = (v0', v1') →
                  ∀ (v0'' : Nat) (v1'' : bvl.exp × α),
                    v1' = (v0'', v1'') →
                      ∀ (v0''' : bvl.exp) (v1''' : α),
                        v1'' = (v0''', v1''') →
                          ∀ (v : bvl.exp),
                            v = tick_inline_sing cs v0''' →
                              ∀ (v' : spt (Nat × bvl.exp)),
                                (v' = if must_inline v0' limit v then sptree.insert v0' (v0'', v) cs else cs) →
                                  bvl_inline_tick_inline_all_pre limit v' v1 ((v0', v0'', v, v1''') :: aux)) →
          bvl_inline_tick_inline_all_pre limit cs v aux

/- HOL4: (∀v. (∀v0 v1 v2.
          v = If v0 v1 v2 ⇒ bvl_inline_let_op_one_pre v0 ∧ bvl_inline_let_op_one_pre v1 ∧ bvl_inline_let_op_one_pre v2) ∧
       (∀v0 v1. v = Let v0 v1 ⇒ bvl_inline_let_op_list_pre v0 ∧ ∀v. v = let_op_list v0 ⇒ bvl_inline_let_op_one_pre v1) ∧
       (∀v0. v = Raise v0 ⇒ bvl_inline_let_op_one_pre v0) ∧
       (∀v0 v1. v = Handle v0 v1 ⇒ bvl_inline_let_op_one_pre v0 ∧ bvl_inline_let_op_one_pre v1) ∧
       (∀v0. v = Tick v0 ⇒ bvl_inline_let_op_one_pre v0) ∧
       (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ bvl_inline_let_op_list_pre v2) ∧
       (∀v0 v1. v = Op v0 v1 ⇒ bvl_inline_let_op_list_pre v1) ⇒
       bvl_inline_let_op_one_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ bvl_inline_let_op_one_pre v0 ∧ bvl_inline_let_op_list_pre v1) ⇒ bvl_inline_let_op_list_pre v -/
mutual
inductive bvl_inline_let_op_one_pre : bvl.exp → Prop where
  | rule1 : ∀ (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_let_op_one_pre v0) →
          (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_let_op_one_pre v1) →
            (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_let_op_one_pre v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_inline_let_op_list_pre v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp),
                    v = bvl.Let v0 v1 → ∀ (v : List bvl.exp), v = let_op_list v0 → bvl_inline_let_op_one_pre v1) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_inline_let_op_one_pre v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_inline_let_op_one_pre v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_inline_let_op_one_pre v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_inline_let_op_one_pre v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 → bvl_inline_let_op_list_pre v2) →
                            (∀ (v0 : op) (v1 : List bvl.exp), v = bvl.Op v0 v1 → bvl_inline_let_op_list_pre v1) →
                              bvl_inline_let_op_one_pre v
inductive bvl_inline_let_op_list_pre : List bvl.exp → Prop where
  | rule2 : ∀ (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_inline_let_op_one_pre v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_inline_let_op_list_pre v1) →
            bvl_inline_let_op_list_pre v
end

/- HOL4: (∀v. (∀v0 v1 v2.
          v = If v0 v1 v2 ⇒
          bvl_inline_remove_ticks_sing_pre v0 ∧ bvl_inline_remove_ticks_sing_pre v1 ∧
          bvl_inline_remove_ticks_sing_pre v2) ∧
       (∀v0 v1. v = Let v0 v1 ⇒ bvl_inline_remove_ticks_list_pre v0 ∧ bvl_inline_remove_ticks_sing_pre v1) ∧
       (∀v0. v = Raise v0 ⇒ bvl_inline_remove_ticks_sing_pre v0) ∧
       (∀v0 v1. v = Handle v0 v1 ⇒ bvl_inline_remove_ticks_sing_pre v0 ∧ bvl_inline_remove_ticks_sing_pre v1) ∧
       (∀v0. v = Tick v0 ⇒ bvl_inline_remove_ticks_sing_pre v0) ∧
       (∀v0 v1 v2. v = Call v0 v1 v2 ⇒ bvl_inline_remove_ticks_list_pre v2) ∧
       (∀v0 v1. v = Op v0 v1 ⇒ bvl_inline_remove_ticks_list_pre v1) ⇒
       bvl_inline_remove_ticks_sing_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ bvl_inline_remove_ticks_sing_pre v0 ∧ bvl_inline_remove_ticks_list_pre v1) ⇒
      bvl_inline_remove_ticks_list_pre v -/
mutual
inductive bvl_inline_remove_ticks_sing_pre : bvl.exp → Prop where
  | rule1 : ∀ (v : bvl.exp),
        (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_remove_ticks_sing_pre v0) →
          (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_remove_ticks_sing_pre v1) →
            (∀ (v0 v1 v2 : bvl.exp), v = bvl.If v0 v1 v2 → bvl_inline_remove_ticks_sing_pre v2) →
              (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_inline_remove_ticks_list_pre v0) →
                (∀ (v0 : List bvl.exp) (v1 : bvl.exp), v = bvl.Let v0 v1 → bvl_inline_remove_ticks_sing_pre v1) →
                  (∀ (v0 : bvl.exp), v = bvl.Raise v0 → bvl_inline_remove_ticks_sing_pre v0) →
                    (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_inline_remove_ticks_sing_pre v0) →
                      (∀ (v0 v1 : bvl.exp), v = bvl.Handle v0 v1 → bvl_inline_remove_ticks_sing_pre v1) →
                        (∀ (v0 : bvl.exp), v = bvl.Tick v0 → bvl_inline_remove_ticks_sing_pre v0) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvl.exp),
                              v = bvl.Call v0 v1 v2 → bvl_inline_remove_ticks_list_pre v2) →
                            (∀ (v0 : op) (v1 : List bvl.exp), v = bvl.Op v0 v1 → bvl_inline_remove_ticks_list_pre v1) →
                              bvl_inline_remove_ticks_sing_pre v
inductive bvl_inline_remove_ticks_list_pre : List bvl.exp → Prop where
  | rule2 : ∀ (v : List bvl.exp),
        (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_inline_remove_ticks_sing_pre v0) →
          (∀ (v0 : bvl.exp) (v1 : List bvl.exp), v = v0 :: v1 → bvl_inline_remove_ticks_list_pre v1) →
            bvl_inline_remove_ticks_list_pre v
end

/- HOL4: ∀ts expr.
    (∀v0 v1.
       expr = Op v0 v1 ⇒
       (v1 = [] ⇒ ¬is_const v0) ⇒
       ∀v0 v1'.
         v1 = v0::v1' ⇒
         ∀v0' v1''. v1' = v0'::v1'' ⇒ v1'' = [] ⇒ bvi_tailrec_term_ok_int_pre ts v0 ∧ bvi_tailrec_term_ok_int_pre ts v0') ⇒
    bvi_tailrec_term_ok_int_pre ts expr -/
inductive bvi_tailrec_term_ok_int_pre : List v_ty → bvi.exp → Prop where
  | rule1 : ∀ (ts : List v_ty) (expr : bvi.exp),
        (∀ (v0 : op) (v1 : List bvi.exp),
            expr = bvi.Op v0 v1 →
              (v1 = [] → ¬is_const v0) →
                ∀ (v0 : bvi.exp) (v1' : List bvi.exp),
                  v1 = v0 :: v1' →
                    ∀ (v0' : bvi.exp) (v1'' : List bvi.exp),
                      v1' = v0' :: v1'' → v1'' = [] → bvi_tailrec_term_ok_int_pre ts v0) →
          (∀ (v0 : op) (v1 : List bvi.exp),
              expr = bvi.Op v0 v1 →
                (v1 = [] → ¬is_const v0) →
                  ∀ (v0 : bvi.exp) (v1' : List bvi.exp),
                    v1 = v0 :: v1' →
                      ∀ (v0' : bvi.exp) (v1'' : List bvi.exp),
                        v1' = v0' :: v1'' → v1'' = [] → bvi_tailrec_term_ok_int_pre ts v0') →
            bvi_tailrec_term_ok_int_pre ts expr

/- HOL4: ∀cv_op.
    cv_bvi_tailrec_get_bin_args cv_op =
    cv_if (cv_lt (cv$Num 4) (cv_fst cv_op))
      (cv_if (cv_lt (cv$Num 6) (cv_fst cv_op))
         (cv_if (cv_lt (cv$Num 7) (cv_fst cv_op)) (cv$Num 0)
            (cv_if (cv_ispair (cv_snd (cv_snd cv_op)))
               (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
                  (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_op))))) (cv$Num 0)
                     (cv$Pair (cv$Num 1)
                        (cv$Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv_fst (cv_snd (cv_snd (cv_snd cv_op)))))))
                  (cv$Num 0)) (cv$Num 0))) (cv$Num 0)) (cv$Num 0) -/
def cv_bvi_tailrec_get_bin_args (cv_op : cv) : cv :=
  cv_if (cv_lt (cv.Num 4) (cv_fst cv_op))
    (cv_if (cv_lt (cv.Num 6) (cv_fst cv_op))
      (cv_if (cv_lt (cv.Num 7) (cv_fst cv_op)) (cv.Num 0)
        (cv_if (cv_ispair (cv_snd (cv_snd cv_op)))
          (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd cv_op))))
            (cv_if (cv_ispair (cv_snd (cv_snd (cv_snd (cv_snd cv_op))))) (cv.Num 0)
              (cv.Pair (cv.Num 1) (cv.Pair (cv_fst (cv_snd (cv_snd cv_op))) (cv_fst (cv_snd (cv_snd (cv_snd cv_op)))))))
            (cv.Num 0))
          (cv.Num 0)))
      (cv.Num 0))
    (cv.Num 0)

/- HOL4: ∀n e. (n ≠ 0 ⇒ bvi_inline_bvi_mk_tick_pre (n − 1) e) ⇒ bvi_inline_bvi_mk_tick_pre n e -/
inductive bvi_inline_bvi_mk_tick_pre : Nat → bvi.exp → Prop where
  | rule1 : ∀ (n : Nat) (e : bvi.exp), (¬n = 0 → bvi_inline_bvi_mk_tick_pre (n - (1 : Nat)) e) → bvi_inline_bvi_mk_tick_pre n e

/- HOL4: (∀cs v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvi_inline_inline_exp_pre cs v0 ∧ bvi_inline_inline_exp_pre cs v1 ∧ bvi_inline_inline_exp_pre cs v2) ∧
     (∀v0 v1. v = Let v0 v1 ⇒ bvi_inline_inline_exps_pre cs v0 ∧ bvi_inline_inline_exp_pre cs v1) ∧
     (∀v0. v = Raise v0 ⇒ bvi_inline_inline_exp_pre cs v0) ∧ (∀v0. v = Tick v0 ⇒ bvi_inline_inline_exp_pre cs v0) ∧
     (∀v0 v1 v2 v3.
        v = Call v0 v1 v2 v3 ⇒
        bvi_inline_inline_exps_pre cs v2 ∧
        ∀v. v = inline_exps cs v2 ⇒ ∀v0. v3 = SOME v0 ⇒ bvi_inline_inline_exp_pre cs v0) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvi_inline_inline_exps_pre cs v1) ∧
     (∀v0 v1 v2 v3 v4. v = LetCall v0 v1 v2 v3 v4 ⇒ bvi_inline_inline_exps_pre cs v3 ∧ bvi_inline_inline_exp_pre cs v4) ∧
     (∀v0. v = Return v0 ⇒ bvi_inline_inline_exps_pre cs v0) ⇒
     bvi_inline_inline_exp_pre cs v) ∧
  ∀cs v.
    (∀v0 v1. v = v0::v1 ⇒ bvi_inline_inline_exp_pre cs v0 ∧ bvi_inline_inline_exps_pre cs v1) ⇒
    bvi_inline_inline_exps_pre cs v -/
mutual
inductive bvi_inline_inline_exp_pre : spt (Nat × bvi.exp) → bvi.exp → Prop where
  | rule1 : ∀ (cs : spt (Nat × bvi.exp)) (v : bvi.exp),
        (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_inline_inline_exp_pre cs v0) →
          (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_inline_inline_exp_pre cs v1) →
            (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_inline_inline_exp_pre cs v2) →
              (∀ (v0 : List bvi.exp) (v1 : bvi.exp), v = bvi.Let v0 v1 → bvi_inline_inline_exps_pre cs v0) →
                (∀ (v0 : List bvi.exp) (v1 : bvi.exp), v = bvi.Let v0 v1 → bvi_inline_inline_exp_pre cs v1) →
                  (∀ (v0 : bvi.exp), v = bvi.Raise v0 → bvi_inline_inline_exp_pre cs v0) →
                    (∀ (v0 : bvi.exp), v = bvi.Tick v0 → bvi_inline_inline_exp_pre cs v0) →
                      (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                          v = bvi.Call v0 v1 v2 v3 → bvi_inline_inline_exps_pre cs v2) →
                        (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                            v = bvi.Call v0 v1 v2 v3 →
                              ∀ (v : List bvi.exp),
                                v = inline_exps cs v2 → ∀ (v0 : bvi.exp), v3 = some v0 → bvi_inline_inline_exp_pre cs v0) →
                          (∀ (v0 : op) (v1 : List bvi.exp), v = bvi.Op v0 v1 → bvi_inline_inline_exps_pre cs v1) →
                            (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                v = LetCall v0 v1 v2 v3 v4 → bvi_inline_inline_exps_pre cs v3) →
                              (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                  v = LetCall v0 v1 v2 v3 v4 → bvi_inline_inline_exp_pre cs v4) →
                                (∀ (v0 : List bvi.exp), v = Return v0 → bvi_inline_inline_exps_pre cs v0) →
                                  bvi_inline_inline_exp_pre cs v
inductive bvi_inline_inline_exps_pre : spt (Nat × bvi.exp) → List bvi.exp → Prop where
  | rule2 : ∀ (cs : spt (Nat × bvi.exp)) (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_inline_inline_exp_pre cs v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_inline_inline_exps_pre cs v1) →
            bvi_inline_inline_exps_pre cs v
end

/- HOL4: (∀v. (∀v0 v1 v2.
          v = If v0 v1 v2 ⇒
          bvi_inline_remove_ticks_exp_pre v0 ∧ bvi_inline_remove_ticks_exp_pre v1 ∧ bvi_inline_remove_ticks_exp_pre v2) ∧
       (∀v0 v1. v = Let v0 v1 ⇒ bvi_inline_remove_ticks_exps_pre v0 ∧ bvi_inline_remove_ticks_exp_pre v1) ∧
       (∀v0. v = Raise v0 ⇒ bvi_inline_remove_ticks_exp_pre v0) ∧
       (∀v0. v = Tick v0 ⇒ bvi_inline_remove_ticks_exp_pre v0) ∧
       (∀v0 v1 v2 v3.
          v = Call v0 v1 v2 v3 ⇒
          bvi_inline_remove_ticks_exps_pre v2 ∧ ∀v0. v3 = SOME v0 ⇒ bvi_inline_remove_ticks_exp_pre v0) ∧
       (∀v0 v1. v = Op v0 v1 ⇒ bvi_inline_remove_ticks_exps_pre v1) ∧
       (∀v0 v1 v2 v3 v4.
          v = LetCall v0 v1 v2 v3 v4 ⇒ bvi_inline_remove_ticks_exps_pre v3 ∧ bvi_inline_remove_ticks_exp_pre v4) ∧
       (∀v0. v = Return v0 ⇒ bvi_inline_remove_ticks_exps_pre v0) ⇒
       bvi_inline_remove_ticks_exp_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ bvi_inline_remove_ticks_exp_pre v0 ∧ bvi_inline_remove_ticks_exps_pre v1) ⇒
      bvi_inline_remove_ticks_exps_pre v -/
mutual
inductive bvi_inline_remove_ticks_exp_pre : bvi.exp → Prop where
  | rule1 : ∀ (v : bvi.exp),
        (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_inline_remove_ticks_exp_pre v0) →
          (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_inline_remove_ticks_exp_pre v1) →
            (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_inline_remove_ticks_exp_pre v2) →
              (∀ (v0 : List bvi.exp) (v1 : bvi.exp), v = bvi.Let v0 v1 → bvi_inline_remove_ticks_exps_pre v0) →
                (∀ (v0 : List bvi.exp) (v1 : bvi.exp), v = bvi.Let v0 v1 → bvi_inline_remove_ticks_exp_pre v1) →
                  (∀ (v0 : bvi.exp), v = bvi.Raise v0 → bvi_inline_remove_ticks_exp_pre v0) →
                    (∀ (v0 : bvi.exp), v = bvi.Tick v0 → bvi_inline_remove_ticks_exp_pre v0) →
                      (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                          v = bvi.Call v0 v1 v2 v3 → bvi_inline_remove_ticks_exps_pre v2) →
                        (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                            v = bvi.Call v0 v1 v2 v3 →
                              ∀ (v0 : bvi.exp), v3 = some v0 → bvi_inline_remove_ticks_exp_pre v0) →
                          (∀ (v0 : op) (v1 : List bvi.exp), v = bvi.Op v0 v1 → bvi_inline_remove_ticks_exps_pre v1) →
                            (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                v = LetCall v0 v1 v2 v3 v4 → bvi_inline_remove_ticks_exps_pre v3) →
                              (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                  v = LetCall v0 v1 v2 v3 v4 → bvi_inline_remove_ticks_exp_pre v4) →
                                (∀ (v0 : List bvi.exp), v = Return v0 → bvi_inline_remove_ticks_exps_pre v0) →
                                  bvi_inline_remove_ticks_exp_pre v
inductive bvi_inline_remove_ticks_exps_pre : List bvi.exp → Prop where
  | rule2 : ∀ (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_inline_remove_ticks_exp_pre v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_inline_remove_ticks_exps_pre v1) →
            bvi_inline_remove_ticks_exps_pre v
end

/- HOL4: (∀xs v. (∀v0 v1. v = Op v0 v1 ⇒ bvi_tmc_substs_pre xs v1) ⇒ bvi_tmc_subst_pre xs v) ∧
  ∀xs v.
    (∀v0 v1.
       v = v0::v1 ⇒
       bvi_tmc_subst_pre xs v0 ∧
       ∀v. v = subst xs v0 ⇒ ∀v0. v = SOME v0 ⇒ ∀v0' v1'. v0 = (v0',v1') ⇒ bvi_tmc_substs_pre xs v1) ⇒
    bvi_tmc_substs_pre xs v -/
mutual
inductive bvi_tmc_subst_pre : List bvi.exp → bvi.exp → Prop where
  | rule1 : ∀ (xs : List bvi.exp) (v : bvi.exp),
        (∀ (v0 : op) (v1 : List bvi.exp), v = bvi.Op v0 v1 → bvi_tmc_substs_pre xs v1) → bvi_tmc_subst_pre xs v
inductive bvi_tmc_substs_pre : List bvi.exp → List bvi.exp → Prop where
  | rule2 : ∀ (xs v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_tmc_subst_pre xs v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp),
              v = v0 :: v1 →
                ∀ (v : Option (bvi.exp × List Nat)),
                  v = subst xs v0 →
                    ∀ (v0 : bvi.exp × List Nat),
                      v = some v0 → ∀ (v0' : bvi.exp) (v1' : List Nat), v0 = (v0', v1') → bvi_tmc_substs_pre xs v1) →
            bvi_tmc_substs_pre xs v
end

/- HOL4: ∀cv_v.
    cv_bvl_to_bvi_destLet cv_v =
    cv_if (cv_lt (cv$Num 3) (cv_fst cv_v)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
      (cv_if (cv_lt (cv$Num 1) (cv_fst cv_v))
         (cv_if (cv_lt (cv$Num 2) (cv_fst cv_v)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
            (cv$Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
         (cv_if (cv_lt (cv$Num 0) (cv_fst cv_v)) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0)))
            (cv_if (cv_ispair cv_v) (cv$Pair (cv$Num 0) (cv$Pair (cv$Num 0) (cv$Num 0))) (cv$Num 0)))) -/
def cv_bvl_to_bvi_destLet (cv_v : cv) : cv :=
  cv_if (cv_lt (cv.Num 3) (cv_fst cv_v)) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
    (cv_if (cv_lt (cv.Num 1) (cv_fst cv_v))
      (cv_if (cv_lt (cv.Num 2) (cv_fst cv_v)) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
        (cv.Pair (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd cv_v))))
      (cv_if (cv_lt (cv.Num 0) (cv_fst cv_v)) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0)))
        (cv_if (cv_ispair cv_v) (cv.Pair (cv.Num 0) (cv.Pair (cv.Num 0) (cv.Num 0))) (cv.Num 0))))

/- HOL4: ∀v live.
    (∀v0 v1 v2 v3.
       v = Call v0 v1 v2 v3 ⇒
       ∀v0'.
         v0 = SOME v0' ⇒
         ∀v0'' v1.
           v0' = (v0'',v1) ⇒ ∀v0'. v3 = SOME v0' ⇒ ∀v0'³' v1'. v0' = (v0'³',v1') ⇒ data_live_compile_pre v1' live) ∧
    (∀v0 v1.
       v = Seq v0 v1 ⇒
       data_live_compile_pre v1 live ∧ ∀v. v = compile v1 live ⇒ ∀v0' v1. v = (v0',v1) ⇒ data_live_compile_pre v0 v1) ∧
    (∀v0 v1 v2.
       v = If v0 v1 v2 ⇒
       data_live_compile_pre v2 live ∧ ∀v. v = compile v2 live ⇒ ∀v0 v1'. v = (v0,v1') ⇒ data_live_compile_pre v1 live) ⇒
    data_live_compile_pre v live -/
inductive data_live_compile_pre : prog → spt Unit → Prop where
  | rule1 : ∀ (v : prog) (live : spt Unit),
        (∀ (v0 : Option (List Nat × spt Unit)) (v1 : Option Nat) (v2 : List Nat) (v3 : Option (Nat × prog)),
            v = dataLang.Call v0 v1 v2 v3 →
              ∀ (v0' : List Nat × spt Unit),
                v0 = some v0' →
                  ∀ (v0'' : List Nat) (v1 : spt Unit),
                    v0' = (v0'', v1) →
                      ∀ (v0' : Nat × prog),
                        v3 = some v0' → ∀ (v0''' : Nat) (v1' : prog), v0' = (v0''', v1') → data_live_compile_pre v1' live) →
          (∀ (v0 v1 : prog), v = dataLang.Seq v0 v1 → data_live_compile_pre v1 live) →
            (∀ (v0 v1 : prog),
                v = dataLang.Seq v0 v1 →
                  ∀ (v : prog × spt Unit),
                    v = compile v1 live → ∀ (v0' : prog) (v1 : spt Unit), v = (v0', v1) → data_live_compile_pre v0 v1) →
              (∀ (v0 : Nat) (v1 v2 : prog), v = dataLang.If v0 v1 v2 → data_live_compile_pre v2 live) →
                (∀ (v0 : Nat) (v1 v2 : prog),
                    v = dataLang.If v0 v1 v2 →
                      ∀ (v : prog × spt Unit),
                        v = compile v2 live →
                          ∀ (v0 : prog) (v1' : spt Unit), v = (v0, v1') → data_live_compile_pre v1 live) →
                  data_live_compile_pre v live

/- HOL4: (∀n env tail live v.
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        bvi_to_data_compile_sing_pre n env F live v0 ∧
        ∀v. v = compile_sing n env F live v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒
              ∀v0 v1''.
                v1' = (v0,v1'') ⇒
                bvi_to_data_compile_sing_pre v1'' env tail live v1 ∧
                ∀v. v = compile_sing v1'' env tail live v1 ⇒
                    ∀v0 v1. v = (v0,v1) ⇒ ∀v0 v1'. v1 = (v0,v1') ⇒ bvi_to_data_compile_sing_pre v1' env tail live v2) ∧
     (∀v0 v1.
        v = Let v0 v1 ⇒
        bvi_to_data_compile_list_pre n env live v0 ∧
        ∀v. v = compile_list n env live v0 ⇒
            ∀v0 v1'.
              v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ bvi_to_data_compile_sing_pre v1'' (v0 ++ env) tail live v1) ∧
     (∀v0. v = Raise v0 ⇒ bvi_to_data_compile_sing_pre n env F live v0) ∧
     (∀v0. v = Tick v0 ⇒ bvi_to_data_compile_sing_pre n env tail live v0) ∧
     (∀v0 v1 v2 v3.
        v = Call v0 v1 v2 v3 ⇒
        (v3 = NONE ⇒ bvi_to_data_compile_list_pre n env live v2) ∧
        ∀v0.
          v3 = SOME v0 ⇒
          bvi_to_data_compile_list_pre n env live v2 ∧
          ∀v. v = compile_list n env live v2 ⇒
              ∀v0' v1.
                v = (v0',v1) ⇒ ∀v0' v1'. v1 = (v0',v1') ⇒ bvi_to_data_compile_sing_pre (v1' + 1) (v1'::env) F live v0) ∧
     (∀v0 v1. v = Op v0 v1 ⇒ bvi_to_data_compile_list_pre n env live v1) ∧
     (∀v0 v1 v2 v3 v4.
        v = LetCall v0 v1 v2 v3 v4 ⇒
        bvi_to_data_compile_list_pre n env live v3 ∧
        ∀v. v = compile_list n env live v3 ⇒
            ∀v0' v1.
              v = (v0',v1) ⇒
              ∀v0' v1'.
                v1 = (v0',v1') ⇒
                v4 ≠ Return (genlist 0 Var v0) ⇒
                ∀v. v = genlist 0 (λv10. v1' + v10) v0 ⇒ bvi_to_data_compile_sing_pre (v1' + v0) (v ++ env) tail live v4) ∧
     (∀v0. v = Return v0 ⇒ bvi_to_data_compile_list_pre n env live v0) ⇒
     bvi_to_data_compile_sing_pre n env tail live v) ∧
  ∀n env live v.
    (∀v0 v1.
       v = v0::v1 ⇒
       bvi_to_data_compile_sing_pre n env F live v0 ∧
       ∀v. v = compile_sing n env F live v0 ⇒
           ∀v0 v1'.
             v = (v0,v1') ⇒ ∀v0 v1''. v1' = (v0,v1'') ⇒ ¬NULL v1 ⇒ bvi_to_data_compile_list_pre v1'' env (v0::live) v1) ⇒
    bvi_to_data_compile_list_pre n env live v -/
mutual
inductive bvi_to_data_compile_sing_pre : Nat → List Nat → Prop → List Nat → bvi.exp → Prop where
  | rule1 : ∀ (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (v : bvi.exp),
        (∀ (v0 v1 v2 : bvi.exp), v = bvi.If v0 v1 v2 → bvi_to_data_compile_sing_pre n env False live v0) →
          (∀ (v0 v1 v2 : bvi.exp),
              v = bvi.If v0 v1 v2 →
                ∀ (v : prog × Nat × Nat),
                  v = bvi_to_data.compile_sing n env False live v0 →
                    ∀ (v0 : prog) (v1' : Nat × Nat),
                      v = (v0, v1') →
                        ∀ (v0 v1'' : Nat), v1' = (v0, v1'') → bvi_to_data_compile_sing_pre v1'' env tail live v1) →
            (∀ (v0 v1 v2 : bvi.exp),
                v = bvi.If v0 v1 v2 →
                  ∀ (v : prog × Nat × Nat),
                    v = bvi_to_data.compile_sing n env False live v0 →
                      ∀ (v0 : prog) (v1' : Nat × Nat),
                        v = (v0, v1') →
                          ∀ (v0 v1'' : Nat),
                            v1' = (v0, v1'') →
                              ∀ (v : prog × Nat × Nat),
                                v = bvi_to_data.compile_sing v1'' env tail live v1 →
                                  ∀ (v0 : prog) (v1 : Nat × Nat),
                                    v = (v0, v1) →
                                      ∀ (v0 v1' : Nat),
                                        v1 = (v0, v1') → bvi_to_data_compile_sing_pre v1' env tail live v2) →
              (∀ (v0 : List bvi.exp) (v1 : bvi.exp), v = bvi.Let v0 v1 → bvi_to_data_compile_list_pre n env live v0) →
                (∀ (v0 : List bvi.exp) (v1 : bvi.exp),
                    v = bvi.Let v0 v1 →
                      ∀ (v : prog × List Nat × Nat),
                        v = bvi_to_data.compile_list n env live v0 →
                          ∀ (v0 : prog) (v1' : List Nat × Nat),
                            v = (v0, v1') →
                              ∀ (v0 : List Nat) (v1'' : Nat),
                                v1' = (v0, v1'') → bvi_to_data_compile_sing_pre v1'' (APPEND v0 env) tail live v1) →
                  (∀ (v0 : bvi.exp), v = bvi.Raise v0 → bvi_to_data_compile_sing_pre n env False live v0) →
                    (∀ (v0 : bvi.exp), v = bvi.Tick v0 → bvi_to_data_compile_sing_pre n env tail live v0) →
                      (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                          v = bvi.Call v0 v1 v2 v3 → v3 = none → bvi_to_data_compile_list_pre n env live v2) →
                        (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                            v = bvi.Call v0 v1 v2 v3 →
                              ∀ (v0 : bvi.exp), v3 = some v0 → bvi_to_data_compile_list_pre n env live v2) →
                          (∀ (v0 : Nat) (v1 : Option Nat) (v2 : List bvi.exp) (v3 : Option bvi.exp),
                              v = bvi.Call v0 v1 v2 v3 →
                                ∀ (v0 : bvi.exp),
                                  v3 = some v0 →
                                    ∀ (v : prog × List Nat × Nat),
                                      v = bvi_to_data.compile_list n env live v2 →
                                        ∀ (v0' : prog) (v1 : List Nat × Nat),
                                          v = (v0', v1) →
                                            ∀ (v0' : List Nat) (v1' : Nat),
                                              v1 = (v0', v1') →
                                                bvi_to_data_compile_sing_pre (v1' + (1 : Nat)) (v1' :: env) False live v0) →
                            (∀ (v0 : op) (v1 : List bvi.exp),
                                v = bvi.Op v0 v1 → bvi_to_data_compile_list_pre n env live v1) →
                              (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                  v = LetCall v0 v1 v2 v3 v4 → bvi_to_data_compile_list_pre n env live v3) →
                                (∀ (v0 v1 v2 : Nat) (v3 : List bvi.exp) (v4 : bvi.exp),
                                    v = LetCall v0 v1 v2 v3 v4 →
                                      ∀ (v : prog × List Nat × Nat),
                                        v = bvi_to_data.compile_list n env live v3 →
                                          ∀ (v0' : prog) (v1 : List Nat × Nat),
                                            v = (v0', v1) →
                                              ∀ (v0' : List Nat) (v1' : Nat),
                                                v1 = (v0', v1') →
                                                  ¬v4 = Return (genlist 0 Var v0) →
                                                    ∀ (v : List Nat),
                                                      v = genlist 0 (fun v10 => v1' + v10) v0 →
                                                        bvi_to_data_compile_sing_pre (v1' + v0) (APPEND v env) tail live
                                                          v4) →
                                  (∀ (v0 : List bvi.exp), v = Return v0 → bvi_to_data_compile_list_pre n env live v0) →
                                    bvi_to_data_compile_sing_pre n env tail live v
inductive bvi_to_data_compile_list_pre : Nat → List Nat → List Nat → List bvi.exp → Prop where
  | rule2 : ∀ (n : Nat) (env live : List Nat) (v : List bvi.exp),
        (∀ (v0 : bvi.exp) (v1 : List bvi.exp), v = v0 :: v1 → bvi_to_data_compile_sing_pre n env False live v0) →
          (∀ (v0 : bvi.exp) (v1 : List bvi.exp),
              v = v0 :: v1 →
                ∀ (v : prog × Nat × Nat),
                  v = bvi_to_data.compile_sing n env False live v0 →
                    ∀ (v0 : prog) (v1' : Nat × Nat),
                      v = (v0, v1') →
                        ∀ (v0 v1'' : Nat),
                          v1' = (v0, v1'') → ¬NULL v1 → bvi_to_data_compile_list_pre v1'' env (v0 :: live) v1) →
            bvi_to_data_compile_list_pre n env live v
end

end to_data_cv

namespace to_data_cv
open HOL
open ast (Eval ast_t dec locs lop shape_assert thunk_op)
open backend_common (metadata smallnum_op tra)
open bvi_tailrec (assoc_op is_arith is_const term_ok_int v_ty)
open bvi_to_data (compile_sing)
open bvl (Op)
open bvl_const (SmartOp2 case_op_const dest_simple)
open closLang (BlockOp Const El ElemAt EqualConst GreaterEq IntOp LessEq MemOp Mult block_op const const_part glob_op int_op mem_op pure word_op)
open clos_known (Other contains_closures decide_inline get_size_sc_aux inlD_LetInline inliningDecision known val_approx)
open clos_mti (collect_apps collect_args intro_multi)
open clos_op (cons_measure dest_Cons dest_Op eq_pure_list)
open dataLang (prog)
open data_space (num_size)
open db_vars (Shift db_var_set)
open flatLang (pat_size)
open flat_pattern (compile_exps compile_match compile_pat_bindings encode_pat naive_pattern_match)
open misc (app_list)
open mlstring (explode implode mlstring)
open source_dce (free_vars free_vars_funs free_vars_list free_vars_pes long_names no_Open)
open source_eval_init (compile_dec rename)
open source_lift_consts (bump is_trivial lift_exp lift_exps lift_funs lift_mode lift_pes lift_tree lower_exp maps_disjoint tree_value)
open source_to_flat (compile_decs environment environment_generation_store extend_env make_varls next_indices)
open sptree (spt_fold union)

/- HOL4: (∀x. MEM x [] ⇔ F) ∧ ∀x h t. MEM x (h::t) ⇔ x = h ∨ MEM x t -/
theorem list_mem {α : Type} :
    (∀ (x : α), IN x (LIST_TO_SET []) = False) ∧
      ∀ (x h : α) (t : List α), MEM x (h :: t) = (x = h ∨ MEM x t) := by
  simp [IN, LIST_TO_SET]

/- HOL4: ∀v. source_let_compile_decs_pre v -/
theorem source_let_compile_decs_pre_thm (v : List dec) : source_let_compile_decs_pre v := by
  induction v using ast.dec.rec_1
    (motive_1 := fun d => ∀ ds, source_let_compile_decs_pre ds → source_let_compile_decs_pre (d :: ds))
  case cons d ds hd hs => exact hd ds hs
  all_goals intros; apply source_let_compile_decs_pre.rule1 <;> intros <;> simp_all

/- HOL4: (∀e. no_Open_alt e ⇔ no_Open e) ∧ (∀es. no_Open_list es ⇔ EVERY no_Open es) ∧
  (∀pes. no_Open_pes pes ⇔ EVERY (λ(p,e). no_Open e) pes) ∧ ∀funs. no_Open_funs funs ⇔ EVERY (λ(f,x,e). no_Open e) funs -/
theorem no_Open_alt_thm :
    (∀ (e : ast.exp), no_Open_alt e = no_Open e) ∧
      (∀ (es : List ast.exp), no_Open_list es = EVERY no_Open es) ∧
        (∀ (pes : List (ast.pat × ast.exp)), no_Open_pes pes = EVERY (fun (_, e) => no_Open e) pes) ∧
          ∀ (funs : List (mlstring × mlstring × ast.exp)), no_Open_funs funs = EVERY (fun (_, (_, e)) => no_Open e) funs := by
  suffices h : (∀ e, no_Open_alt e = no_Open e) ∧
      (∀ fs, no_Open_funs fs = EVERY (fun (_, (_, e)) => no_Open e) fs) ∧
      (∀ es, no_Open_list es = EVERY no_Open es) ∧
      (∀ ps, no_Open_pes ps = EVERY (fun (_, e) => no_Open e) ps) from
    ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩
  apply no_Open_alt.mutual_induct <;> intros <;>
    simp_all [no_Open_alt, no_Open_list, no_Open_pes, no_Open_funs,
      no_Open, ast.every_exp, source_dce.is_Open, EVERY]

/- HOL4: ∀v0 v. source_dce_add_name_pre v0 v -/
theorem source_dce_add_name_pre_thm (v0 : fmap mlstring Unit × long_names) (v : «namespace».id mlstring mlstring) :
    source_dce_add_name_pre v0 v := by
  induction v generalizing v0 with
  | Short n =>
    apply source_dce_add_name_pre.rule1
    intros
    simp_all
  | Long n v ih =>
    apply source_dce_add_name_pre.rule1
    intros
    simp_all

/- HOL4: ∀funs. fun_names funs = MAP FST funs -/
theorem fun_names_thm {β α : Type} (funs : List (α × β × ast.exp)) : fun_names funs = MAP Prod.fst funs := by
  induction funs with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨f, x, e⟩; simp [fun_names, ih]

/- HOL4: (∀locals acc e. free_vars_alt locals acc e = free_vars locals acc e) ∧
  (∀locals acc es. free_vars_alt_list locals acc es = free_vars_list locals acc es) ∧
  (∀locals acc pes. free_vars_alt_pes locals acc pes = free_vars_pes locals acc pes) ∧
  ∀locals acc funs. free_vars_alt_funs locals acc funs = free_vars_funs locals acc funs -/
theorem free_vars_alt_thm :
    (∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (e : ast.exp),
        free_vars_alt locals acc e = free_vars locals acc e) ∧
      (∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (es : List ast.exp),
          free_vars_alt_list locals acc es = free_vars_list locals acc es) ∧
        (∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (pes : List (ast.pat × ast.exp)),
            free_vars_alt_pes locals acc pes = free_vars_pes locals acc pes) ∧
          ∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names)
            (funs : List (mlstring × mlstring × ast.exp)),
            free_vars_alt_funs locals acc funs = free_vars_funs locals acc funs := by
  suffices h :
      (∀ l a e, free_vars_alt l a e = free_vars l a e) ∧
      (∀ l a fs, free_vars_alt_funs l a fs = free_vars_funs l a fs) ∧
      (∀ l a es, free_vars_alt_list l a es = free_vars_list l a es) ∧
      (∀ l a ps, free_vars_alt_pes l a ps = free_vars_pes l a ps) from
    ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩
  apply free_vars_alt.mutual_induct <;> intros <;>
    simp_all [free_vars_alt, free_vars_alt_list, free_vars_alt_pes, free_vars_alt_funs,
      free_vars, free_vars_list, free_vars_pes, free_vars_funs, fun_names_thm]
  · rename_i i; cases i <;> rfl
  · rename_i xo _ _ _ _; cases xo <;> simp_all [free_vars, opt_cons]

/- HOL4: (∀locals acc v. free_vars_alt_pre locals acc v) ∧ (∀locals acc v. free_vars_alt_list_pre locals acc v) ∧ (∀locals acc v. free_vars_alt_pes_pre locals acc v) ∧
  ∀locals acc v. free_vars_alt_funs_pre locals acc v -/
theorem free_vars_alt_pre_thm :
    (∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : ast.exp), free_vars_alt_pre locals acc v) ∧
      (∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : List ast.exp),
          free_vars_alt_list_pre locals acc v) ∧
        (∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : List (ast.pat × ast.exp)),
            free_vars_alt_pes_pre locals acc v) ∧
          ∀ (locals : List mlstring) (acc : fmap mlstring Unit × long_names) (v : List (mlstring × mlstring × ast.exp)),
            free_vars_alt_funs_pre locals acc v := by
  suffices h :
      (∀ l a e, free_vars_alt_pre l a e) ∧
      (∀ l a fs, free_vars_alt_funs_pre l a fs) ∧
      (∀ l a es, free_vars_alt_list_pre l a es) ∧
      (∀ l a ps, free_vars_alt_pes_pre l a ps) from
    ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩
  apply free_vars_alt.mutual_induct <;> intros <;>
    first | apply free_vars_alt_pre.rule1 | apply free_vars_alt_funs_pre.rule4 |
      apply free_vars_alt_list_pre.rule2 | apply free_vars_alt_pes_pre.rule3
  all_goals intros; simp_all

/- HOL4: (∀used v. source_dce_dce_decs_pre used v) ∧ ∀used v. source_dce_dce_dec_pre used v -/
theorem source_dce_dce_decs_pre_thm :
    (∀ (used : fmap mlstring Unit × long_names) (v : List dec), source_dce_dce_decs_pre used v) ∧
      ∀ (used : fmap mlstring Unit × long_names) (v : dec), source_dce_dce_dec_pre used v := by
  have hd : ∀ v used, source_dce_dce_dec_pre used v := by
    intro v
    induction v using ast.dec.rec (motive_2 := fun ds => ∀ u, source_dce_dce_decs_pre u ds)
    all_goals intros
    all_goals first | apply source_dce_dce_dec_pre.rule2 | apply source_dce_dce_decs_pre.rule1
    all_goals intros; simp_all
  refine ⟨?_, fun u v => hd v u⟩
  intro u v
  induction v with
  | nil => apply source_dce_dce_decs_pre.rule1 <;> intros <;> simp_all
  | cons d ds ih => apply source_dce_dce_decs_pre.rule1 <;> intros <;> simp_all [hd]

/- HOL4: maps_disjoint fvs bound ⇔ FCARD (FINTER fvs bound) = 0 -/
theorem maps_disjoint_FCARD {α : Type} (fvs : fmap mlstring Unit) (bound : fmap mlstring α) :
    maps_disjoint fvs bound = (FCARD (FINTER fvs bound) = 0) := by
  simp only [maps_disjoint, FINTER, source_lift_consts.str_empty]
  rw [Aux.M16PartE.fmap_card_zero]
  exact propext eq_comm

/- HOL4: bump x n = if "constant_" ≼ explode x then MAX n (STRLEN (explode x) + 1) else n -/
theorem bump_explode (x : mlstring) (n : Nat) :
    bump x n = if isPREFIX (lit "constant_") (explode x) then MAX n (LENGTH (explode x) + 1) else n := by
  simp only [bump, mlstring.isprefix_thm, mlstring.LENGTH_explode,
    source_lift_consts.constant_prefix, mlstring.mlit, mlstring.explode_implode]
  split <;> simp_all [MAX, Nat.max_def]
  split <;> split <;> omega

/- HOL4: (∀ts. every_tree_value ts ⇔ EVERY tree_value ts) ∧ (∀kvs m. fupdate_pairs m kvs = m |++ kvs) ∧ (∀funs. fun_params funs = MAP (FST ∘ SND) funs) ∧
  (∀funs. fun_heads funs = MAP (λ(f,x,e). (f,x)) funs) ∧ ∀pes. pes_pats pes = MAP FST pes -/
theorem lift_consts_list_thms {ζ φ ε δ γ β α : Type} :
    (∀ (ts : List lift_tree), every_tree_value ts = EVERY tree_value ts) ∧
      (∀ (kvs : List (α × β)) (m : fmap α β), fupdate_pairs m kvs = FUPDATE_LIST m kvs) ∧
        (∀ (funs : List (γ × δ × ast.exp)), fun_params funs = MAP (Prod.fst ∘ Prod.snd) funs) ∧
          (∀ (funs : List (ε × φ × ast.exp)), fun_heads funs = MAP (fun (f, (x, _)) => (f, x)) funs) ∧
            ∀ (pes : List (ζ × ast.exp)), pes_pats pes = MAP Prod.fst pes := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ts; induction ts <;> simp_all [every_tree_value, EVERY]
  · intro kvs; induction kvs with
    | nil => intro m; rfl
    | cons p ps ih => rcases p with ⟨k, v⟩; intro m; simp [fupdate_pairs, FUPDATE_LIST, ih]
  · intro fs; induction fs with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨f, x, e⟩; simp [fun_params, ih]
  · intro fs; induction fs with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨f, x, e⟩; simp [fun_heads, ih]
  · intro ps; induction ps with
    | nil => rfl
    | cons p ps ih => rcases p with ⟨p, e⟩; simp [pes_pats, ih]

/- HOL4: lift_exp mode bound ren st t = lift_finish (lift_now mode bound t) (lower_exp (pick_mode mode bound t) bound ren st t) -/
theorem lift_exp_unfold (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring) (st : Nat × List dec × fmap mlstring Unit) (t : lift_tree) :
    lift_exp mode bound ren st t = lift_finish (lift_now mode bound t) (lower_exp (pick_mode mode bound t) bound ren st t) := by
  cases t with
  | Lift e f v cs =>
    simp only [lift_exp, lift_now, tree_value, source_lift_consts.tree_exp,
      source_lift_consts.tree_fvs, pick_mode, lift_finish]
    split <;> simp_all

/- HOL4: (∀mode bound ren st t. lower_alt mode bound ren st t = lower_exp mode bound ren st t) ∧
  (∀mode bound ren st bs. lifts_alt mode bound ren st bs = lift_exps mode bound ren st bs) ∧
  (∀mode bound ren st ps bs. pes_alt mode bound ren st ps bs = lift_pes mode bound ren st ps bs) ∧
  ∀bound ren st fs bs. funs_alt bound ren st fs bs = lift_funs bound ren st fs bs -/
theorem lower_alt_thm :
    (∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
        (st : Nat × List dec × fmap mlstring Unit) (t : lift_tree),
        lower_alt mode bound ren st t = lower_exp mode bound ren st t) ∧
      (∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
          (st : Nat × List dec × fmap mlstring Unit) (bs : List lift_tree),
          lifts_alt mode bound ren st bs = lift_exps mode bound ren st bs) ∧
        (∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
            (st : Nat × List dec × fmap mlstring Unit) (ps : List ast.pat) (bs : List lift_tree),
            pes_alt mode bound ren st ps bs = lift_pes mode bound ren st ps bs) ∧
          ∀ (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring) (st : Nat × List dec × fmap mlstring Unit)
            (fs : List (mlstring × mlstring)) (bs : List lift_tree),
            funs_alt bound ren st fs bs = lift_funs bound ren st fs bs := by
  suffices h :
      (∀ m b r s t, lower_alt m b r s t = lower_exp m b r s t) ∧
      (∀ m b r s ps ts, pes_alt m b r s ps ts = lift_pes m b r s ps ts) ∧
      (∀ b r s fs ts, funs_alt b r s fs ts = lift_funs b r s fs ts) ∧
      (∀ m b r s ts, lifts_alt m b r s ts = lift_exps m b r s ts) from
    ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩
  apply lower_alt.mutual_induct <;> intros <;> dsimp +zetaDelta only at *
  all_goals
    simp_all [lower_alt, lifts_alt, pes_alt, funs_alt, lower_exp, lift_exps, lift_pes, lift_funs,
      lift_exp_unfold, fun_names_thm, MAP, Function.comp_def,
      lift_consts_list_thms (ζ := ast.pat) (φ := mlstring) (ε := mlstring) (δ := mlstring)
        (γ := mlstring) (β := mlstring) (α := mlstring)]
  all_goals grind

/- HOL4: (∀t v. source_lift_consts_annotate_exp_pre t v) ∧ (∀t v. source_lift_consts_annotate_exps_pre t v) ∧
  (∀t v. source_lift_consts_annotate_pes_pre t v) ∧ ∀t v. source_lift_consts_annotate_funs_pre t v -/
theorem source_lift_consts_annotate_exp_pre_thm :
    (∀ (t : List mlstring) (v : ast.exp), source_lift_consts_annotate_exp_pre t v) ∧
      (∀ (t : List mlstring) (v : List ast.exp), source_lift_consts_annotate_exps_pre t v) ∧
        (∀ (t : List mlstring) (v : List (ast.pat × ast.exp)), source_lift_consts_annotate_pes_pre t v) ∧
          ∀ (t : List mlstring) (v : List (mlstring × mlstring × ast.exp)), source_lift_consts_annotate_funs_pre t v := by
  suffices h :
      (∀ e t, source_lift_consts_annotate_exp_pre t e) ∧
      (∀ fs t, source_lift_consts_annotate_funs_pre t fs) ∧
      (∀ es t, source_lift_consts_annotate_exps_pre t es) ∧
      (∀ ps t, source_lift_consts_annotate_pes_pre t ps) from
    ⟨fun t e => h.1 e t, fun t es => h.2.2.1 es t,
      fun t ps => h.2.2.2 ps t, fun t fs => h.2.1 fs t⟩
  apply sei_compile_exp_alt.mutual_induct <;> intros
  all_goals first | apply source_lift_consts_annotate_exp_pre.rule1 |
    apply source_lift_consts_annotate_funs_pre.rule4 | apply source_lift_consts_annotate_exps_pre.rule2 |
    apply source_lift_consts_annotate_pes_pre.rule3
  all_goals intros; simp_all

/- HOL4: is_trivial e ⇔
  case e of
    Raise v32 => F
  | Handle v33 v34 => F
  | Lit (IntLit i) => -2147483648 < i ∧ i < 2147483648
  | Lit (Char c) => T
  | Lit (StrLit v72) => F
  | Lit (Word8 b) => T
  | Lit (Word64 v74) => F
  | Lit (Float64 v75) => F
  | Con v36 es => NULL es
  | Var v38 => F
  | Fun v39 v40 => F
  | App v41 v42 => F
  | Log v43 v44 v45 => F
  | If v46 v47 v48 => F
  | Mat v49 v50 => F
  | Let v51 v52 v53 => F
  | Letrec v54 v55 => F
  | Tannot v56 v57 => F
  | Lannot v58 v59 => F
  | Open v60 v61 => F
  | Assert v62 v63 => F -/
theorem is_trivial_alt (e : ast.exp) :
    is_trivial e =
      match e with
      | .Lit v35 =>
        (match v35 with
        | .IntLit i => -int_of_num 2147483648 < i ∧ i < int_of_num 2147483648
        | .Char _ => True
        | .Word8 _ => True
        | _ => False)
      | .Con _ es => NULL es
      | _ => False := by
  cases e <;> try rfl
  case Lit l => cases l <;> rfl
  case Con cn es => cases es <;> simp [is_trivial, NULL]

/- HOL4: (∀mode bound ren st v. lower_alt_pre mode bound ren st v) ∧
  (∀mode bound ren st v. lifts_alt_pre mode bound ren st v) ∧
  (∀mode bound ren st ps v. pes_alt_pre mode bound ren st ps v) ∧ ∀bound ren st fs v. funs_alt_pre bound ren st fs v -/
theorem lower_alt_pre_thm :
    (∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
        (st : Nat × List dec × fmap mlstring Unit) (v : lift_tree), lower_alt_pre mode bound ren st v) ∧
      (∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
          (st : Nat × List dec × fmap mlstring Unit) (v : List lift_tree), lifts_alt_pre mode bound ren st v) ∧
        (∀ (mode : lift_mode) (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring)
            (st : Nat × List dec × fmap mlstring Unit) (ps : List ast.pat) (v : List lift_tree),
            pes_alt_pre mode bound ren st ps v) ∧
          ∀ (bound : fmap mlstring Unit) (ren : fmap mlstring mlstring) (st : Nat × List dec × fmap mlstring Unit)
            (fs : List (mlstring × mlstring)) (v : List lift_tree), funs_alt_pre bound ren st fs v := by
  suffices h :
      (∀ m b r s t, lower_alt_pre m b r s t) ∧
      (∀ m b r s ps ts, pes_alt_pre m b r s ps ts) ∧
      (∀ b r s fs ts, funs_alt_pre b r s fs ts) ∧
      (∀ m b r s ts, lifts_alt_pre m b r s ts) from
    ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩
  apply lower_alt.mutual_induct <;> intros <;> dsimp +zetaDelta only at *
  all_goals first | apply lower_alt_pre.rule1 | apply pes_alt_pre.rule3 |
    apply funs_alt_pre.rule4 | apply lifts_alt_pre.rule2
  all_goals intros; simp_all
  all_goals grind

/- HOL4: (∀v. source_lift_consts_compile_dec_pre v) ∧ ∀v. source_lift_consts_compile_decs_pre v -/
theorem source_lift_consts_compile_dec_pre_thm :
    (∀ (v : dec), source_lift_consts_compile_dec_pre v) ∧ ∀ (v : List dec), source_lift_consts_compile_decs_pre v := by
  have hd : ∀ v, source_lift_consts_compile_dec_pre v := by
    intro v
    induction v using ast.dec.rec (motive_2 := source_lift_consts_compile_decs_pre)
    all_goals first | apply source_lift_consts_compile_dec_pre.rule1 | apply source_lift_consts_compile_decs_pre.rule2
    all_goals intros; simp_all
  refine ⟨hd, ?_⟩
  intro v
  induction v with
  | nil => apply source_lift_consts_compile_decs_pre.rule2 <;> intros <;> simp_all
  | cons d ds ih => apply source_lift_consts_compile_decs_pre.rule2 <;> intros <;> simp_all [hd]

/- HOL4: rename n = if case explode n of "" => F | STRING c v1 => c = #"$" then implode (STRING #"$" (explode n)) else n -/
theorem sei_rename_alt (n : mlstring) :
    rename n =
      if
          match explode n with
          | [] => False
          | c :: _ => c = CHR 36 then
        implode (CHR 36 :: explode n)
      else n := by
  unfold rename
  cases h : explode n with
  | nil => simp
  | cons c cs =>
    change (if some c = some (CHR 36) then _ else _) = _
    simp [chr]

/- HOL4: (∀p. sei_compile_pat_alt p = compile_pat p) ∧ ∀ps. sei_compile_pats_alt ps = MAP compile_pat ps -/
theorem sei_compile_pat_alt_thm :
    (∀ (p : ast.pat), sei_compile_pat_alt p = source_eval_init.compile_pat p) ∧
      ∀ (ps : List ast.pat), sei_compile_pats_alt ps = MAP source_eval_init.compile_pat ps := by
  apply sei_compile_pat_alt.mutual_induct <;>
    intros <;> simp_all [sei_compile_pat_alt, sei_compile_pats_alt, source_eval_init.compile_pat]

/- HOL4: sei_rename_opt xo = OPTION_MAP rename xo -/
theorem sei_rename_opt_thm (xo : Option mlstring) : sei_rename_opt xo = OPTION_MAP rename xo := by
  cases xo <;> rfl

/- HOL4: sei_is_eval op ⇔ op = Eval -/
theorem sei_is_eval_thm (op : ast.op) : sei_is_eval op = (op = Eval) := by
  cases op <;> simp [sei_is_eval]

/- HOL4: (∀e. sei_compile_exp_alt e = compile_exp e) ∧ (∀es. sei_compile_exps_alt es = MAP compile_exp es) ∧
  (∀pes. sei_compile_pes_alt pes = MAP (λ(p,e). (compile_pat p,compile_exp e)) pes) ∧
  ∀funs. sei_compile_funs_alt funs = MAP (λ(f,x,e). (rename f,rename x,compile_exp e)) funs -/
theorem sei_compile_exp_alt_thm :
    (∀ (e : ast.exp), sei_compile_exp_alt e = source_eval_init.compile_exp e) ∧
      (∀ (es : List ast.exp), sei_compile_exps_alt es = MAP source_eval_init.compile_exp es) ∧
        (∀ (pes : List (ast.pat × ast.exp)),
            sei_compile_pes_alt pes =
              MAP (fun (p, e) => (source_eval_init.compile_pat p, source_eval_init.compile_exp e)) pes) ∧
          ∀ (funs : List (mlstring × mlstring × ast.exp)),
            sei_compile_funs_alt funs = MAP (fun (f, (x, e)) => (rename f, rename x, source_eval_init.compile_exp e)) funs := by
  suffices h :
      (∀ e, sei_compile_exp_alt e = source_eval_init.compile_exp e) ∧
      (∀ fs, sei_compile_funs_alt fs = MAP (fun (f,(x,e)) => (rename f, rename x, source_eval_init.compile_exp e)) fs) ∧
      (∀ es, sei_compile_exps_alt es = MAP source_eval_init.compile_exp es) ∧
      (∀ ps, sei_compile_pes_alt ps = MAP (fun (p,e) => (source_eval_init.compile_pat p, source_eval_init.compile_exp e)) ps) from
    ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩
  apply sei_compile_exp_alt.mutual_induct <;> intros <;>
    simp_all [sei_compile_exp_alt, sei_compile_funs_alt, sei_compile_exps_alt, sei_compile_pes_alt,
      source_eval_init.compile_exp, sei_rename_opt_thm, OPTION_MAP]
  · rename_i op es ih
    conv => rhs; rw [source_eval_init.compile_exp.eq_def]
    simp only [sei_app, sei_is_eval_thm]
    split
    · cases es with
      | nil => simp_all
      | cons e es => cases es with
        | nil => simp_all [mlstring.mlit]
        | cons e2 es => cases es <;> simp_all [mlstring.mlit]
    · simp_all
  · rename_i xo _ _ _ _; cases xo <;> rfl

/- HOL4: (∀d. sei_compile_dec_alt d = compile_dec d) ∧ ∀ds. sei_compile_decs_alt ds = MAP compile_dec ds -/
theorem sei_compile_dec_alt_thm :
    (∀ (d : dec), sei_compile_dec_alt d = compile_dec d) ∧ ∀ (ds : List dec), sei_compile_decs_alt ds = MAP compile_dec ds := by
  apply sei_compile_dec_alt.mutual_induct <;> intros <;>
    simp_all [sei_compile_dec_alt, sei_compile_decs_alt, compile_dec,
      sei_compile_pat_alt_thm.1, sei_compile_exp_alt_thm.1,
      sei_compile_exp_alt_thm.2.2.2]

/- HOL4: (∀env v. compile_pat_alt env v = compile_pat env v) ∧ ∀env v. compile_pats_alt env v = MAP (compile_pat env) v -/
theorem compile_pat_alt_thm :
    (∀ (env : environment) (v : ast.pat), compile_pat_alt env v = source_to_flat.compile_pat env v) ∧
      ∀ (env : environment) (v : List ast.pat), compile_pats_alt env v = MAP (source_to_flat.compile_pat env) v := by
  have h := compile_pat_alt.mutual_induct
    (fun env p => compile_pat_alt env p = source_to_flat.compile_pat env p)
    (fun env ps => compile_pats_alt env ps = MAP (source_to_flat.compile_pat env) ps)
  apply h <;> intros <;>
    simp_all [compile_pat_alt, compile_pats_alt, source_to_flat.compile_pat]

/- HOL4: (∀t env v. source_to_flat_compile_exp_pre t env v) ∧ (∀t env v. source_to_flat_compile_exps_pre t env v) ∧
  (∀t env v. source_to_flat_compile_pes_pre t env v) ∧ ∀t env v. source_to_flat_compile_funs_pre t env v -/
theorem source_to_flat_compile_exp_pre_thm :
    (∀ (t : List mlstring) (env : environment) (v : ast.exp), source_to_flat_compile_exp_pre t env v) ∧
      (∀ (t : List mlstring) (env : environment) (v : List ast.exp), source_to_flat_compile_exps_pre t env v) ∧
        (∀ (t : List mlstring) (env : environment) (v : List (ast.pat × ast.exp)),
            source_to_flat_compile_pes_pre t env v) ∧
          ∀ (t : List mlstring) (env : environment) (v : List (mlstring × mlstring × ast.exp)),
            source_to_flat_compile_funs_pre t env v := by
  suffices h :
      (∀ e t env, source_to_flat_compile_exp_pre t env e) ∧
      (∀ fs t env, source_to_flat_compile_funs_pre t env fs) ∧
      (∀ es t env, source_to_flat_compile_exps_pre t env es) ∧
      (∀ ps t env, source_to_flat_compile_pes_pre t env ps) from
    ⟨fun t env e => h.1 e t env, fun t env es => h.2.2.1 es t env,
      fun t env ps => h.2.2.2 ps t env, fun t env fs => h.2.1 fs t env⟩
  apply sei_compile_exp_alt.mutual_induct <;> intros
  all_goals first | apply source_to_flat_compile_exp_pre.rule1 |
    apply source_to_flat_compile_funs_pre.rule4 | apply source_to_flat_compile_exps_pre.rule2 |
    apply source_to_flat_compile_pes_pre.rule3
  all_goals intros; simp_all

/- HOL4: ∀n tra idx xs. make_varls n tra idx xs = make_varls_alt idx xs -/
theorem make_varls_alt_thm (n : Nat) (tra : backend_common.tra) (idx : Nat) (xs : List mlstring) :
    make_varls n tra idx xs = make_varls_alt idx xs := by
  induction xs generalizing n tra idx with
  | nil => rfl
  | cons x xs ih =>
    cases xs <;> simp [make_varls, make_varls_alt, ih]

/- HOL4: (∀data b. nsMap_alt data b = nsMap (λtag. (tag,data)) b) ∧
  ∀data xs. nsMap_alts data xs = MAP (λ(mn,e). (mn,nsMap (λtag. (tag,data)) e)) xs -/
theorem nsMap_alt_thm {α β γ δ : Type} :
    (∀ (data : δ) (b : «namespace».namespace α β γ), nsMap_alt data b = «namespace».nsMap (fun tag => (tag, data)) b) ∧
      ∀ (data : δ) (xs : List (α × «namespace».namespace α β γ)),
        nsMap_alts data xs = MAP (fun (mn, e) => (mn, «namespace».nsMap (fun tag => (tag, data)) e)) xs := by
  apply nsMap_alt.mutual_induct <;> intros <;>
    simp_all [nsMap_alt, nsMap_alts, «namespace».nsMap]

/- HOL4: compile_decs t n next env envs (d::ds) =
  (let
     (n',next1,new_env1,envs1,d') = compile_decs t n next env envs [d];
     (n'',next2,new_env2,envs2,ds') = compile_decs t n' next1 (extend_env new_env1 env) envs1 ds
   in
     (n'',next2,extend_env new_env2 new_env1,envs2,d' ++ ds')) -/
theorem compile_decs_cons (t : List mlstring) (n : Nat) (next : next_indices) (env : environment) (envs : environment_generation_store) (d : dec) (ds : List dec) :
    compile_decs t n next env envs (d :: ds) =
      let (n', (next1, (new_env1, (envs1, d')))) := compile_decs t n next env envs [d];
      let (n'', (next2, (new_env2, (envs2, ds')))) := compile_decs t n' next1 (extend_env new_env1 env) envs1 ds;
      (n'', next2, extend_env new_env2 new_env1, envs2, APPEND d' ds') := by
  cases ds with
  | cons d2 ds => rw [compile_decs]
  | nil =>
    generalize compile_decs t n next env envs [d] = q
    rcases q with ⟨n', nx', e, s, es⟩
    rcases e with ⟨c,v⟩
    cases c; cases v
    simp [compile_decs, extend_env, source_to_flat.empty_env, «namespace».nsEmpty, «namespace».nsAppend]

/- HOL4: ∀t n next env envs xs. compile_decs t n next env envs xs = compile_decs_alt t n next env envs xs -/
theorem compile_decs_thm (t : List mlstring) (n : Nat) (next : next_indices) (env : environment) (envs : environment_generation_store) (xs : List dec) :
    compile_decs t n next env envs xs = compile_decs_alt t n next env envs xs := by
  revert t n next env envs
  induction xs using ast.dec.rec_1
    (motive_1 := fun d => ∀ t n nx env envs, compile_decs t n nx env envs [d] = compile_dec_alt t n nx env envs d)
  case cons d ds hd hs =>
    intros
    rw [compile_decs_cons]
    simp_all [compile_decs_alt]
  all_goals intros; simp_all [compile_decs, compile_dec_alt, compile_decs_alt]
  case Dopen => rfl
  case Dlet loc p e t n nx env envs =>
    cases h : source_to_flat.simple_dlet p e with
    | none =>
      simp only [h]
      cases p <;> simp [ast.pat_bindings, source_to_flat.alloc_defs]
    | some q =>
      rcases q with ⟨pv,v⟩
      cases h2 : «namespace».nsLookup env.v v with
      | none => simp_all
      | some vn => cases vn <;> simp_all

/- HOL4: (∀t n next env envs v. compile_dec_alt_pre t n next env envs v) ∧ ∀t n next env envs v. compile_decs_alt_pre t n next env envs v -/
theorem compile_dec_alt_pre_thm :
    (∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment) (envs : environment_generation_store)
        (v : dec), compile_dec_alt_pre t n next env envs v) ∧
      ∀ (t : List mlstring) (n : Nat) (next : next_indices) (env : environment) (envs : environment_generation_store)
        (v : List dec), compile_decs_alt_pre t n next env envs v := by
  have hd : ∀ d t n nx env envs, compile_dec_alt_pre t n nx env envs d := by
    intro d
    induction d using ast.dec.rec
      (motive_2 := fun ds => ∀ t n nx env envs, compile_decs_alt_pre t n nx env envs ds)
    all_goals intros
    all_goals first | apply compile_dec_alt_pre.rule1 | apply compile_decs_alt_pre.rule2
    all_goals intros; simp_all
  refine ⟨fun t n nx env envs d => hd d t n nx env envs, ?_⟩
  intro t n nx env envs ds
  induction ds generalizing n nx env envs with
  | nil => apply compile_decs_alt_pre.rule2 <;> intros <;> simp_all
  | cons d ds ih => apply compile_decs_alt_pre.rule2 <;> intros <;> simp_all [hd]

/- HOL4: ∀v0 v1 v2 v exp. compile_pat_bindings_clocked_pre v0 v1 v2 v exp -/
theorem compile_pat_bindings_clocked_pre_thm (v0 : Nat) (v1 : tra) (v2 : Nat) (v : List (flatLang.pat × Nat × flatLang.exp)) (exp : flatLang.exp) :
    compile_pat_bindings_clocked_pre v0 v1 v2 v exp := by
  induction v0 generalizing v2 v exp with
  | zero => apply compile_pat_bindings_clocked_pre.rule1 <;> intros <;> simp_all
  | succ n ih => apply compile_pat_bindings_clocked_pre.rule1 <;> intros <;> simp_all

/- HOL4: ∀n t i m exp.
    SUM (MAP (pat_size ∘ FST) m) + LENGTH m ≤ n ⇒
    compile_pat_bindings_clocked n t i m exp = compile_pat_bindings t i m exp -/
theorem compile_pat_bindings_thm (n : Nat) (t : tra) (i : Nat) (m : List (flatLang.pat × Nat × flatLang.exp)) (exp : flatLang.exp) :
    SUM (MAP (pat_size ∘ Prod.fst) m) + LENGTH m ≤ n →
      compile_pat_bindings_clocked n t i m exp = compile_pat_bindings t i m exp := by
  rw [Aux.M16PartE.pattern_budget]
  induction n generalizing i m exp with
  | zero =>
    cases m with
    | nil => simp [compile_pat_bindings_clocked, compile_pat_bindings]
    | cons x xs => simp [flatLang.Aux.pats_size]
  | succ ck ih =>
    intro h
    cases m with
    | nil => simp [compile_pat_bindings_clocked, compile_pat_bindings]
    | cons x xs =>
      rcases x with ⟨p, k, v⟩
      cases p <;> simp only [List.map_cons, flatLang.Aux.pats_size, pat_size] at h
      all_goals simp only [compile_pat_bindings_clocked, compile_pat_bindings]
      all_goals try (rw [ih _ _ _ (by simp only [MAP, List.map_cons, flatLang.Aux.pats_size]; omega)])
      case Pcon c ps =>
        rw [ih _ _ _ (by
          simp only [MAP, List.map_append, List.map_map, flat_pattern.Aux.size_append]
          have hm := flat_pattern.Aux.map_enumerate
            (fun q => ((q.1, flat_pattern.enc_num_to_name (i + 1 + q.1)),
              (q.2, i + 1 + q.1, flatLang.exp.Var_local t (flat_pattern.enc_num_to_name (i + 1 + q.1)))))
            (fun _ => rfl) 0 ps
          simp only [MAP, List.map_map] at hm
          rw [hm]
          omega)]

/- HOL4: compile_pat_bindings t i m exp = compile_pat_bindings_clocked (SUM (MAP (pat_size ∘ FST) m) + LENGTH m) t i m exp -/
theorem compile_pat_bindings_clocked_eq (t : tra) (i : Nat) (m : List (flatLang.pat × Nat × flatLang.exp)) (exp : flatLang.exp) :
    compile_pat_bindings t i m exp = compile_pat_bindings_clocked (SUM (MAP (pat_size ∘ Prod.fst) m) + LENGTH m) t i m exp := by
  exact (compile_pat_bindings_thm _ t i m exp (Nat.le_refl _)).symm

/- HOL4: (∀p. pat_size_alt p = pat_size p) ∧ ∀ps. pat_sizes_alt ps = list_size pat_size ps -/
theorem pat_size_alt_thm :
    (∀ (p : flatLang.pat), pat_size_alt p = pat_size p) ∧
      ∀ (ps : List flatLang.pat), pat_sizes_alt ps = list_size pat_size ps := by
  have hs (ps : List flatLang.pat) : flatLang.Aux.pats_size ps = list_size pat_size ps := by
    induction ps <;> simp_all [flatLang.Aux.pats_size, list_size, Nat.add_assoc]
  apply pat_size_alt.mutual_induct <;> intros <;>
    simp_all [pat_size_alt, pat_sizes_alt, flatLang.pat_size, list_size, hs, id, Nat.add_assoc]
  rfl

/- HOL4: ∀v0 t v. naive_pattern_match_clocked_pre v0 t v -/
theorem naive_pattern_match_clocked_pre_thm (v0 : Nat) (t : tra) (v : List (flatLang.pat × flatLang.exp)) :
    naive_pattern_match_clocked_pre v0 t v := by
  induction v0 generalizing v with
  | zero =>
    apply naive_pattern_match_clocked_pre.rule1 <;> intros <;> simp_all
  | succ n ih =>
    apply naive_pattern_match_clocked_pre.rule1 <;> intros <;> simp_all

/- HOL4: ∀ck t xs.
    SUM (MAP (pat_size ∘ FST) xs) + LENGTH xs ≤ ck ⇒ naive_pattern_match_clocked ck t xs = naive_pattern_match t xs -/
theorem naive_pattern_match_clocked_thm (ck : Nat) (t : tra) (xs : List (flatLang.pat × flatLang.exp)) :
    SUM (MAP (pat_size ∘ Prod.fst) xs) + LENGTH xs ≤ ck → naive_pattern_match_clocked ck t xs = naive_pattern_match t xs := by
  rw [Aux.M16PartE.pattern_budget]
  induction ck generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [naive_pattern_match_clocked, naive_pattern_match]
    | cons x xs => simp [flatLang.Aux.pats_size]
  | succ ck ih =>
    intro h
    cases xs with
    | nil => simp [naive_pattern_match_clocked, naive_pattern_match]
    | cons x xs =>
      rcases x with ⟨p, e⟩
      cases p <;> try (simp only [List.map_cons, flatLang.Aux.pats_size, pat_size] at h)
      all_goals try simp only [naive_pattern_match_clocked, naive_pattern_match]
      all_goals try (rw [ih _ (by simp only [MAP, List.map_cons, flatLang.Aux.pats_size]; omega)])
      case Pcon c ps =>
        have hm := flat_pattern.Aux.map_mapi (fun i p => (p, flatLang.exp.App t (.El i) [e])) (fun _ _ => rfl) ps
        simp only [MAP] at hm
        cases c <;> simp only [naive_pattern_match_clocked, naive_pattern_match]
        all_goals rw [ih _ (by simp only [List.map_append, hm, flat_pattern.Aux.size_append]; omega)]

/- HOL4: naive_pattern_match t xs = naive_pattern_match_clocked (SUM (MAP (pat_size ∘ FST) xs) + LENGTH xs) t xs -/
theorem naive_pattern_matched_clocked_eq (t : tra) (xs : List (flatLang.pat × flatLang.exp)) :
    naive_pattern_match t xs = naive_pattern_match_clocked (SUM (MAP (pat_size ∘ Prod.fst) xs) + LENGTH xs) t xs := by
  exact (naive_pattern_match_clocked_thm _ t xs (Nat.le_refl _)).symm

/- HOL4: (∀p. encode_pat_alt p = encode_pat p) ∧ ∀ps. encode_pats_alt ps = MAP encode_pat ps -/
theorem encode_pat_alt_thm :
    (∀ (p : flatLang.pat), encode_pat_alt p = encode_pat p) ∧
      ∀ (ps : List flatLang.pat), encode_pats_alt ps = MAP encode_pat ps := by
  apply encode_pat_alt.mutual_induct <;> intros <;>
    simp_all [encode_pat_alt, encode_pats_alt, encode_pat]
  rename_i stmp ps ih
  cases stmp with
  | none => simp [encode_pat]
  | some q =>
    rcases q with ⟨i, ot⟩
    cases ot with
    | none => simp [encode_pat]
    | some q => rcases q with ⟨ty, ctors⟩; simp [encode_pat]

/- HOL4: ∀name. flat_pattern_dec_name_to_num_pre name -/
theorem flat_pattern_dec_name_to_num_pre_thm (name : mlstring) : flat_pattern_dec_name_to_num_pre name := by
  apply flat_pattern_dec_name_to_num_pre.rule1
  omega

/- HOL4: ∀x acc. cv_size (cv_REV x acc) ≤ cv_size x + cv_size acc -/
theorem cv_REV_size (x : cv) (acc : cv) : cv_size (cv_REV x acc) ≤ cv_size x + cv_size acc := by
  induction x generalizing acc with
  | Num n => simp [cv_REV, cv_size]
  | Pair x xs _ ih =>
    have h := ih (.Pair x acc)
    simp only [cv_REV, cv_size] at *
    omega

/- HOL4: ∀x. cv_size (cv_REVERSE x) ≤ cv_size x -/
theorem cv_REVERSE_size (x : cv) : cv_size (cv_REVERSE x) ≤ cv_size x := by
  simpa [cv_REVERSE, cv_size] using cv_REV_size x (.Num 0)

/- HOL4: (∀cfg v. compile_exp_alt_pre cfg v) ∧ (∀cfg v. compile_exp_alts_alt_pre cfg v) ∧
  (∀cfg v. compile_letexps_alt_pre cfg v) ∧ ∀cfg v. compile_match_alt_pre cfg v -/
theorem compile_exp_alt_pre_thm :
    (∀ (cfg : flat_pattern.config) (v : flatLang.exp), compile_exp_alt_pre cfg v) ∧
      (∀ (cfg : flat_pattern.config) (v : List flatLang.exp), compile_exp_alts_alt_pre cfg v) ∧
        (∀ (cfg : flat_pattern.config) (v : List (mlstring × mlstring × flatLang.exp)), compile_letexps_alt_pre cfg v) ∧
          ∀ (cfg : flat_pattern.config) (v : List (flatLang.pat × flatLang.exp)), compile_match_alt_pre cfg v := by
  suffices h : ∀ k : Nat,
      (∀ a x, sizeOf x < k → compile_exp_alt_pre a x) ∧
      (∀ a x, sizeOf x < k → compile_exp_alts_alt_pre a x) ∧
      (∀ a x, sizeOf x < k → compile_letexps_alt_pre a x) ∧
      (∀ a x, sizeOf x < k → compile_match_alt_pre a x) by
    exact ⟨fun a x => (h _).1 a x (Nat.lt_succ_self _),
      fun a x => (h _).2.1 a x (Nat.lt_succ_self _),
      fun a x => (h _).2.2.1 a x (Nat.lt_succ_self _),
      fun a x => (h _).2.2.2 a x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a x hx
      apply compile_exp_alt_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2.1 | apply ih.2.2.2
      all_goals simp at hx <;> try omega
      all_goals rw [flat_to_clos.Aux.sizeOf_reverse]; omega
    · intro a x hx
      apply compile_exp_alts_alt_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2.1 | apply ih.2.2.2
      all_goals simp at hx <;> try omega
    · intro a x hx
      apply compile_letexps_alt_pre.rule3 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2.1 | apply ih.2.2.2
      all_goals simp at hx <;> try omega
    · intro a x hx
      apply compile_match_alt_pre.rule4 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2.1 | apply ih.2.2.2
      all_goals simp at hx <;> try omega

/- HOL4: (∀cfg exp. compile_exp_alt cfg exp = compile_exp cfg exp) ∧
  (∀cfg xs. compile_exp_alts_alt cfg xs = compile_exps cfg xs) ∧
  (∀cfg xs. compile_letexps_alt cfg xs = MAP (λ(x,y,z). (x,y,compile_exp cfg z)) xs) ∧
  ∀cfg xs. compile_match_alt cfg xs = compile_match cfg xs -/
theorem compile_exp_alt_thm :
    (∀ (cfg : flat_pattern.config) (exp : flatLang.exp), compile_exp_alt cfg exp = flat_pattern.compile_exp cfg exp) ∧
      (∀ (cfg : flat_pattern.config) (xs : List flatLang.exp), compile_exp_alts_alt cfg xs = compile_exps cfg xs) ∧
        (∀ (cfg : flat_pattern.config) (xs : List (mlstring × mlstring × flatLang.exp)),
            compile_letexps_alt cfg xs = MAP (fun (x, (y, z)) => (x, y, flat_pattern.compile_exp cfg z)) xs) ∧
          ∀ (cfg : flat_pattern.config) (xs : List (flatLang.pat × flatLang.exp)),
            compile_match_alt cfg xs = compile_match cfg xs := by
  conv => rhs; rw [and_left_comm]
  apply compile_exp_alt.mutual_induct
  case case8 =>
    intro cfg t v
    cases v <;> intros <;> simp_all only [compile_exp_alt, flat_pattern.compile_exp]
  all_goals
    intros
    simp_all only [compile_exp_alt, compile_exp_alts_alt, compile_match_alt, compile_letexps_alt,
      flat_pattern.compile_exp, compile_exps, compile_match, MAP, List.map_cons, List.map_nil]
    try rfl

/- HOL4: ∀z. cv_size (cv_map_snd z) ≤ cv_size z -/
theorem cv_size_map_snd (z : cv) : cv_size (cv_map_snd z) ≤ cv_size z := by
  induction z with
  | Num n => simp [cv_map_snd, cv_size]
  | Pair x xs _ ih => cases x <;> simp only [cv_map_snd, cv_size, cv_snd] <;> omega

/- HOL4: ∀acc t. spt_fold_union acc t = spt_fold union acc t -/
theorem spt_fold_union_thm {α : Type} (acc : spt α) (t : spt (spt α)) :
    spt_fold_union acc t = spt_fold union acc t := by
  induction t generalizing acc <;> simp_all [spt_fold_union, spt_fold]

/- HOL4: ∀reachable tree. spt_closure_closure_spt_pre reachable tree -/
theorem spt_closure_closure_spt_pre_thm (reachable : spt Unit) (tree : spt (spt Unit)) :
    spt_closure_closure_spt_pre reachable tree := by
  let b := max (Aux.M16PartF.capacity reachable) (Aux.M16PartF.limit tree)
  suffices h : ∀ n : Nat, ∀ r : spt Unit, Aux.M16PartF.capacity r ≤ b →
      b - sptree.size r < n → spt_closure_closure_spt_pre r tree by
    exact h _ reachable (Nat.le_max_left _ _) (Nat.lt_succ_self _)
  have ht : Aux.M16PartF.limit tree ≤ b := Nat.le_max_right _ _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro r hr hn
    constructor
    rintro v rfl w rfl hnot
    rw [spt_fold_union_thm] at hnot ⊢
    let w := spt_fold union LN (sptree.inter tree r)
    have hw : Aux.M16PartF.capacity w ≤ b := by
      apply Nat.le_trans (Aux.M16PartF.fold_bound _ _)
      have := Aux.M16PartF.inter_bound tree r
      rw [Aux.M16PartF.capacity]
      omega
    have hu := Nat.le_trans (Aux.M16PartF.union_bound r w) (show max (Aux.M16PartF.capacity r) (Aux.M16PartF.capacity w) ≤ b by omega)
    apply ih _ hu
    have hs := Nat.le_trans (Aux.M16PartF.size_bound _) hu
    have hg : sptree.size r < sptree.size (union r w) :=
      Nat.lt_of_not_ge (fun hle => hnot ((Aux.M16PartF.union_growth r w).2 hle))
    omega

/- HOL4: (∀m v. flat_to_clos_compile_alts_pre m v) ∧ (∀m v. flat_to_clos_compile_alt_pre m v) ∧
  ∀m v. flat_to_clos_compile_lets_alt_pre m v -/
theorem flat_to_clos_compile_alts_pre_thm :
    (∀ (m : List (Option mlstring)) (v : List flatLang.exp), flat_to_clos_compile_alts_pre m v) ∧
      (∀ (m : List (Option mlstring)) (v : flatLang.exp), flat_to_clos_compile_alt_pre m v) ∧
        ∀ (m : List (Option mlstring)) (v : List (mlstring × mlstring × flatLang.exp)),
          flat_to_clos_compile_lets_alt_pre m v := by
  suffices h : ∀ k : Nat,
      (∀ a x, sizeOf x < k → flat_to_clos_compile_alts_pre a x) ∧
      (∀ a x, sizeOf x < k → flat_to_clos_compile_alt_pre a x) ∧
      (∀ a x, sizeOf x < k → flat_to_clos_compile_lets_alt_pre a x) by
    exact ⟨fun a x => (h _).1 a x (Nat.lt_succ_self _),
      fun a x => (h _).2.1 a x (Nat.lt_succ_self _),
      fun a x => (h _).2.2 a x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro a x hx
      apply flat_to_clos_compile_alts_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega
    · intro a x hx
      apply flat_to_clos_compile_alt_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega
      all_goals
        first
        | rw [flat_to_clos.Aux.sizeOf_reverse]; omega
        | have := flat_to_clos.Aux.dest_nop_size (by assumption); omega
        | have := flat_to_clos.Aux.dest_pat_size (by assumption); omega
    · intro a x hx
      apply flat_to_clos_compile_lets_alt_pre.rule3 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega

/- HOL4: (∀m xs. flat_to_clos_compile_alts m xs = compile m xs) ∧ (∀m x. flat_to_clos_compile_alt m x = HD (compile m [x])) ∧
  ∀m xs. flat_to_clos_compile_lets_alt m xs = MAP (λ(f,v,x). (1,HD (compile (SOME v::m) [x]))) xs -/
theorem flat_to_clos_compile_alt_thm :
    (∀ (m : List (Option mlstring)) (xs : List flatLang.exp),
        flat_to_clos_compile_alts m xs = flat_to_clos.compile m xs) ∧
      (∀ (m : List (Option mlstring)) (x : flatLang.exp),
          flat_to_clos_compile_alt m x = HD (flat_to_clos.compile m [x])) ∧
        ∀ (m : List (Option mlstring)) (xs : List (mlstring × mlstring × flatLang.exp)),
          flat_to_clos_compile_lets_alt m xs =
            MAP (fun (_, (v, x)) => (1, HD (flat_to_clos.compile (some v :: m) [x]))) xs := by
  have single (m : List (Option mlstring)) (x : flatLang.exp) :
      flat_to_clos.compile m [x] = [HD (flat_to_clos.compile m [x])] := by
    suffices h : ∀ k : Nat, ∀ y : flatLang.exp, sizeOf y < k →
        flat_to_clos.compile m [y] = [HD (flat_to_clos.compile m [y])] from
      h _ x (Nat.lt_succ_self _)
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro y hy
      cases y <;> rw [flat_to_clos.compile.eq_def] <;> try rfl
      all_goals
        simp at hy
        dsimp only
        split <;> try rfl
        apply ih
        first
        | omega
        | have := flat_to_clos.Aux.dest_nop_size (by assumption); omega
  have cons (m : List (Option mlstring)) (x : flatLang.exp) (xs : List flatLang.exp) :
      flat_to_clos.compile m (x :: xs) =
        HD (flat_to_clos.compile m [x]) :: flat_to_clos.compile m xs := by
    cases xs with
    | nil => simpa only [flat_to_clos.compile] using single m x
    | cons y ys =>
      rw [flat_to_clos.compile, single m x]
      rfl
  apply flat_to_clos_compile_alts.mutual_induct
  all_goals intros
  · simp [flat_to_clos_compile_alts, flat_to_clos.compile]
  · rw [flat_to_clos_compile_alts, cons]
    clear single cons
    simp_all only
  all_goals
    clear cons
    first
    | rw [flat_to_clos_compile_alt.eq_def, flat_to_clos.compile.eq_def]; dsimp only
    | rw [flat_to_clos_compile_lets_alt]
    try rfl
  case case11 =>
    rename_i m t v e1 e2 ih1 ih2
    rw [single m e1]
    clear single
    simp_all only [HD]
  case case6 =>
    rename_i m t n es ih
    rw [ih]
    cases n <;> rfl
  all_goals
    clear single
    simp_all +zetaDelta only [HD, APPEND, MAP, List.map_cons]
    try rfl
  case case15 =>
    rename_i m t fs e env ihfs ihe
    have he : fs.attach.map (fun x => some x.val.1) = fs.map (fun x => some x.1) :=
      List.attach_map_val (l := fs) (f := fun x => some x.1)
    rw [he] at ihfs ihe
    rw [ihfs, ihe]
  all_goals
    split <;> split <;> grind

/- HOL4: (∀v. closLang_has_install_pre v) ∧ ∀v. closLang_has_install_list_pre v -/
theorem closLang_has_install_pre_thm :
    (∀ (v : closLang.exp), closLang_has_install_pre v) ∧ ∀ (v : List closLang.exp), closLang_has_install_list_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → closLang_has_install_pre x) ∧
      (∀ x, sizeOf x < k → closLang_has_install_list_pre x) by
    exact ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
      fun x => (h _).2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x hx
      apply closLang_has_install_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
      all_goals
        rename_i _ _ _ fs _
        have := map_snd_sizeOf fs
        unfold MAP
        omega
    · intro x hx
      apply closLang_has_install_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega

/- HOL4: (∀v. exp_size_alt_pre v) ∧ ∀v. exp_sizes_alt_pre v -/
theorem exp_size_alt_pre_thm :
    (∀ (v : closLang.exp), exp_size_alt_pre v) ∧ ∀ (v : List closLang.exp), exp_sizes_alt_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → exp_size_alt_pre x) ∧
      (∀ x, sizeOf x < k → exp_sizes_alt_pre x) by
    exact ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
      fun x => (h _).2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x hx
      apply exp_size_alt_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
      all_goals
        rename_i _ _ _ fs _
        have := map_snd_sizeOf fs
        unfold MAP
        omega
    · intro x hx
      apply exp_sizes_alt_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega

/- HOL4: exp_sizes_alt (x::xs) = 1 + exp_size_alt x + exp_sizes_alt xs -/
theorem exp_sizes_alt_cons (x : closLang.exp) (xs : List closLang.exp) :
    exp_sizes_alt (x :: xs) = 1 + exp_size_alt x + exp_sizes_alt xs := by
  rw [exp_sizes_alt]

/- HOL4: ∀xs ys. exp_sizes_alt (xs ++ ys) = exp_sizes_alt xs + exp_sizes_alt ys -/
theorem exp_sizes_alt_append (xs : List closLang.exp) (ys : List closLang.exp) :
    exp_sizes_alt (APPEND xs ys) = exp_sizes_alt xs + exp_sizes_alt ys := by
  induction xs with
  | nil => simp [APPEND, exp_sizes_alt]
  | cons x xs ih => rw [show APPEND (x :: xs) ys = x :: APPEND xs ys from rfl,
      exp_sizes_alt_cons, exp_sizes_alt_cons, ih]; omega

/- HOL4: (∀v0 max_app v. intro_multi_alt_pre v0 max_app v) ∧ (∀v0 max_app v. intro_multis_alt_pre v0 max_app v) ∧
  ∀v0 max_app v. intro_multi_collect_alt_pre v0 max_app v -/
theorem intro_multi_alt_pre_thm :
    (∀ (v0 max_app : Nat) (v : closLang.exp), intro_multi_alt_pre v0 max_app v) ∧
      (∀ (v0 max_app : Nat) (v : List closLang.exp), intro_multis_alt_pre v0 max_app v) ∧
        ∀ (v0 max_app : Nat) (v : List (Nat × closLang.exp)), intro_multi_collect_alt_pre v0 max_app v := by
  suffices h : ∀ k m, (∀ e, intro_multi_alt_pre k m e) ∧
      (∀ es, intro_multis_alt_pre k m es) ∧ (∀ fs, intro_multi_collect_alt_pre k m fs) by
    exact ⟨fun k m => (h k m).1, fun k m => (h k m).2.1, fun k m => (h k m).2.2⟩
  intro k m
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intro x <;> constructor <;>
      intro p hp a b hab n hn <;> subst p <;> cases hab <;> cases hn
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩ <;> intro x <;> constructor <;>
      intro p hp a b hab n hn <;> subst p <;> cases hab <;> cases hn <;> intros
    all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2

/- HOL4: ∀e. exp_size_alt e = 0 ⇔ F -/
theorem exp_size_alt_pos (e : closLang.exp) : (exp_size_alt e = 0) = False := by
  cases e <;> simp [exp_size_alt]

/- HOL4: ∀es. exp_sizes_alt es = 0 ⇔ es = [] -/
theorem exp_sizes_alt_pos (es : List closLang.exp) : (exp_sizes_alt es = 0) = (es = []) := by
  cases es <;> simp [exp_sizes_alt]

/- HOL4: ∀max_app args e args' e'. collect_apps max_app args e = (args',e') ⇒ exp_size_alt e' ≤ exp_size_alt e -/
theorem collect_apps_size_alt (max_app : Nat) (args : List closLang.exp) (e : closLang.exp) (args' : List closLang.exp) (e' : closLang.exp) :
    collect_apps max_app args e = (args', e') → exp_size_alt e' ≤ exp_size_alt e := by
  fun_induction collect_apps max_app args e
  · rename_i ih
    intro h
    exact Nat.le_trans (ih h) (by rw [exp_size_alt]; omega)
  all_goals simp only [Prod.mk.injEq]; rintro ⟨rfl, rfl⟩; exact Nat.le_refl _

/- HOL4: ∀max_app args e args' e'.
    collect_apps max_app args e = (args',e') ⇒
    exp_size_alt e' + exp_sizes_alt args' ≤ exp_size_alt e + exp_sizes_alt args -/
theorem collect_apps_sizes_alt (max_app : Nat) (args : List closLang.exp) (e : closLang.exp) (args' : List closLang.exp) (e' : closLang.exp) :
    collect_apps max_app args e = (args', e') →
      exp_size_alt e' + exp_sizes_alt args' ≤ exp_size_alt e + exp_sizes_alt args := by
  fun_induction collect_apps max_app args e
  · rename_i ih
    intro h
    apply Nat.le_trans (ih h)
    rw [exp_size_alt, ← APPEND, exp_sizes_alt_append]
    omega
  all_goals simp only [Prod.mk.injEq]; rintro ⟨rfl, rfl⟩; exact Nat.le_refl _

/- HOL4: ∀max_app args e args' e'. collect_args max_app args e = (args',e') ⇒ exp_size_alt e' ≤ exp_size_alt e -/
theorem collect_args_size_alt (max_app : Nat) (args : Nat) (e : closLang.exp) (args' : Nat) (e' : closLang.exp) :
    collect_args max_app args e = (args', e') → exp_size_alt e' ≤ exp_size_alt e := by
  fun_induction collect_args max_app args e
  · rename_i ih
    intro h
    exact Nat.le_trans (ih h) (by rw [exp_size_alt]; omega)
  all_goals simp only [Prod.mk.injEq]; rintro ⟨rfl, rfl⟩; exact Nat.le_refl _

/- HOL4: ∀e es. intro_multi max_app (e::es) = HD (intro_multi max_app [e])::intro_multi max_app es -/
theorem intro_multi_cons (max_app : Nat) (e : closLang.exp) (es : List closLang.exp) :
    intro_multi max_app (e :: es) = HD (intro_multi max_app [e]) :: intro_multi max_app es := by
  rfl

/- HOL4: (∀ck max_app e. exp_size_alt e ≤ ck ⇒ intro_multi_alt ck max_app e = HD (intro_multi max_app [e])) ∧
  (∀ck max_app es. exp_sizes_alt es ≤ ck ⇒ intro_multis_alt ck max_app es = intro_multi max_app es) ∧
  ∀ck max_app es.
    exp_sizes_alt (MAP SND es) ≤ ck ⇒
    intro_multi_collect_alt ck max_app es =
    MAP
      (λ(num_args,e).
         (let (num_args',e') = collect_args max_app num_args e in (num_args',HD (intro_multi max_app [e'])))) es -/
theorem intro_multi_thm :
    (∀ (ck max_app : Nat) (e : closLang.exp),
        exp_size_alt e ≤ ck → intro_multi_alt ck max_app e = HD (intro_multi max_app [e])) ∧
      (∀ (ck max_app : Nat) (es : List closLang.exp),
          exp_sizes_alt es ≤ ck → intro_multis_alt ck max_app es = intro_multi max_app es) ∧
        ∀ (ck max_app : Nat) (es : List (Nat × closLang.exp)),
          exp_sizes_alt (MAP Prod.snd es) ≤ ck →
            intro_multi_collect_alt ck max_app es =
              MAP
                (fun (num_args, e) =>
                  let (num_args', e') := collect_args max_app num_args e;
                  (num_args', HD (intro_multi max_app [e'])))
                es := by
  conv => rhs; rw [and_comm]
  apply intro_multi_alt.mutual_induct
  case case1 =>
    intro m e h
    exfalso
    rw [← exp_size_alt_pos e]
    omega
  case case18 =>
    intro m fs h
    have := exp_sizes_alt_pos (MAP Prod.snd fs)
    cases fs <;> simp_all [MAP, intro_multi_collect_alt]
  case case21 =>
    intro m es h
    have := exp_sizes_alt_pos es
    have : es = [] := by rw [← this]; omega
    subst es
    rfl
  all_goals
    intros
    try simp only [exp_size_alt, exp_sizes_alt, MAP, List.map_cons] at *
    try have := collect_apps_sizes_alt _ _ _ _ _ (by assumption)
    try have := collect_args_size_alt _ _ _ _ _ (by assumption)
    simp (disch := omega) only [*, intro_multi_alt, intro_multis_alt, intro_multi_collect_alt,
      intro_multi, clos_mti.Aux.multi, List.map_cons, List.map_nil, HD, List.attach_map_val]
  case case14 =>
    congr 1
    exact List.attach_map_val.symm
  all_goals
    conv => rhs; rw [clos_mti.Aux.multi.eq_def]
  all_goals simp only [List.attach_map_val]

/- HOL4: intro_multi max_app es = intro_multis_alt (exp_sizes_alt es) max_app es -/
theorem intro_multi_alt_eq (max_app : Nat) (es : List closLang.exp) :
    intro_multi max_app es = intro_multis_alt (exp_sizes_alt es) max_app es := by
  exact (intro_multi_thm.2.1 _ _ _ (Nat.le_refl _)).symm

/- HOL4: (∀n v. clos_number_renumber_code_locs_list_pre n v) ∧ ∀n v. clos_number_renumber_code_locs_pre n v -/
theorem clos_number_renumber_code_locs_list_pre_thm :
    (∀ (n : Nat) (v : List closLang.exp), clos_number_renumber_code_locs_list_pre n v) ∧
      ∀ (n : Nat) (v : closLang.exp), clos_number_renumber_code_locs_pre n v := by
  suffices h : ∀ k : Nat,
      (∀ a x, sizeOf x < k → clos_number_renumber_code_locs_list_pre a x) ∧
      (∀ a x, sizeOf x < k → clos_number_renumber_code_locs_pre a x) by
    exact ⟨fun a x => (h _).1 a x (Nat.lt_succ_self _),
      fun a x => (h _).2 a x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro a x hx
      apply clos_number_renumber_code_locs_list_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
    · intro a x hx
      apply clos_number_renumber_code_locs_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
      all_goals
        rename_i _ _ _ fs _
        have := map_snd_sizeOf fs
        unfold MAP
        omega

/- HOL4: (∀n v. get_size_sc_aux_alt_pre n v) ∧ ∀n v. get_size_sc_aux_alts_pre n v -/
theorem get_size_sc_aux_alt_pre_thm :
    (∀ (n : Nat) (v : closLang.exp), get_size_sc_aux_alt_pre n v) ∧
      ∀ (n : Nat) (v : List closLang.exp), get_size_sc_aux_alts_pre n v := by
  suffices h : ∀ k : Nat,
      (∀ a x, sizeOf x < k → get_size_sc_aux_alt_pre a x) ∧
      (∀ a x, sizeOf x < k → get_size_sc_aux_alts_pre a x) by
    exact ⟨fun a x => (h _).1 a x (Nat.lt_succ_self _),
      fun a x => (h _).2 a x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro a x hx
      apply get_size_sc_aux_alt_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
      all_goals
        apply Nat.lt_of_le_of_lt (map_snd_sizeOf _)
        omega
    · intro a x hx
      apply get_size_sc_aux_alts_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega

/- HOL4: (∀n v. get_size_sc_aux_alt n v = get_size_sc_aux n [v]) ∧ ∀n vs. get_size_sc_aux_alts n vs = get_size_sc_aux n vs -/
theorem get_size_aux_sc_alt_thm :
    (∀ (n : Nat) (v : closLang.exp), get_size_sc_aux_alt n v = get_size_sc_aux n [v]) ∧
      ∀ (n : Nat) (vs : List closLang.exp), get_size_sc_aux_alts n vs = get_size_sc_aux n vs := by
  have fns (n : Nat) (fs : List (Nat × closLang.exp)) :
      get_size_sc_aux n (MAP Prod.snd fs) = clos_known.Aux.sizeFns n fs := by
    induction fs generalizing n with
    | nil => simp [MAP, get_size_sc_aux, clos_known.Aux.sizeFns]
    | cons p fs ih =>
      rcases p with ⟨k, e⟩
      simp only [MAP, List.map_cons, get_size_sc_aux, clos_known.Aux.sizeFns, ih]
  have h : (∀ n e, get_size_sc_aux_alt n e = clos_known.Aux.sizeOne n e) ∧
      (∀ n es, get_size_sc_aux_alts n es = get_size_sc_aux n es) := by
    apply get_size_sc_aux_alt.mutual_induct
    all_goals
      intros
      simp_all only [get_size_sc_aux_alt, get_size_sc_aux_alts, get_size_sc_aux,
        clos_known.Aux.sizeOne]
      try grind
  have zero (e : closLang.exp) : clos_known.Aux.sizeOne 0 e = 0 := by
    suffices hz : ∀ k : Nat, ∀ x : closLang.exp, sizeOf x < k → clos_known.Aux.sizeOne 0 x = 0 from
      hz _ e (Nat.lt_succ_self _)
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      cases x <;> simp [clos_known.Aux.sizeOne]
      apply ih
      simp at hx
      omega
  refine ⟨?_, h.2⟩
  intro n e
  simp only [h.1, get_size_sc_aux]
  split <;> simp_all <;> split <;> simp_all

/- HOL4: (∀v. free_alt_pre v) ∧ (∀v. free_alts_pre v) ∧ ∀m v. free_let_alts_pre m v -/
theorem free_alt_pre_thm :
    (∀ (v : closLang.exp), free_alt_pre v) ∧
      (∀ (v : List closLang.exp), free_alts_pre v) ∧ ∀ (m : Nat) (v : List (Nat × closLang.exp)), free_let_alts_pre m v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → free_alt_pre x) ∧
      (∀ x, sizeOf x < k → free_alts_pre x) ∧
      (∀ a x, sizeOf x < k → free_let_alts_pre a x) by
    exact ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
      fun x => (h _).2.1 x (Nat.lt_succ_self _),
      fun a x => (h _).2.2 a x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      apply free_alt_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega
    · intro x hx
      apply free_alts_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega
    · intro a x hx
      apply free_let_alts_pre.rule3 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega

/- HOL4: ∀xs ys s1. free xs = (ys,s1) ⇒ LENGTH xs = LENGTH ys -/
theorem free_LENGTH_LEMMA (xs : List closLang.exp) (ys : List closLang.exp) (s1 : db_var_set) :
    clos_known.free xs = (ys, s1) → LENGTH xs = LENGTH ys := by
  have h : LENGTH (clos_known.free xs).1 = LENGTH xs := by
    induction xs with
    | nil => simp [clos_known.free]
    | cons x xs ih => simpa [clos_known.free, LENGTH] using ih
  intro e
  rw [e] at h
  exact h.symm

/- HOL4: (∀v. free_alt v = (λ(x,y). (HD x,y)) (free [v])) ∧ (∀v. free_alts v = free v) ∧
  ∀m v. free_let_alts m v = MAP (λ(n,x). (let (c,l) = free [x] in ((n,HD c),Shift (n + m) l))) v -/
theorem free_alt_thm :
    (∀ (v : closLang.exp),
        free_alt v =
          let (x, y) := clos_known.free [v];
          (HD x, y)) ∧
      (∀ (v : List closLang.exp), free_alts v = clos_known.free v) ∧
        ∀ (m : Nat) (v : List (Nat × closLang.exp)),
          free_let_alts m v =
            MAP
              (fun (n, x) =>
                let (c, l) := clos_known.free [x];
                ((n, HD c), Shift (n + m) l))
              v := by
  have h : (∀ x, free_alt x = clos_known.Aux.freeOne x) ∧
      (∀ m xs, free_let_alts m xs = clos_known.Aux.free_letrec m xs) ∧
      (∀ xs, free_alts xs = clos_known.free xs) := by
    apply free_alt.mutual_induct
    all_goals
      intros
      simp_all +zetaDelta only [free_alt, free_let_alts, free_alts, clos_known.Aux.freeOne,
        clos_known.Aux.free_letrec, clos_known.free, MAP, LENGTH]
  have empty (x : db_var_set) : db_vars.mk_Union x db_vars.Empty = x := by
    unfold db_vars.mk_Union
    split <;> simp_all
  refine ⟨?_, h.2.2, ?_⟩
  · intro x
    simp [h.1, clos_known.free, empty, HD]
  · intro m xs
    rw [h.2.1]
    induction xs with
    | nil => simp [clos_known.Aux.free_letrec, MAP]
    | cons p xs ih =>
      rcases p with ⟨n, x⟩
      simp only [clos_known.Aux.free_letrec, ih, MAP, List.map_cons, clos_known.free, empty, HD]

/- HOL4: (∀v. contains_closures_alt_pre v) ∧ ∀v. contains_closures_alts_pre v -/
theorem contains_closures_alt_pre_thm :
    (∀ (v : closLang.exp), contains_closures_alt_pre v) ∧ ∀ (v : List closLang.exp), contains_closures_alts_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → contains_closures_alt_pre x) ∧
      (∀ x, sizeOf x < k → contains_closures_alts_pre x) by
    exact ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
      fun x => (h _).2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x hx
      apply contains_closures_alt_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
    · intro x hx
      apply contains_closures_alts_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega

/- HOL4: ∀v vs. contains_closures (v::vs) ⇔ contains_closures [v] ∨ contains_closures vs -/
theorem contains_closures_cons (v : closLang.exp) (vs : List closLang.exp) :
    contains_closures (v :: vs) = (contains_closures [v] ∨ contains_closures vs) := by
  simp [contains_closures]

/- HOL4: (∀v. contains_closures_alt v ⇔ contains_closures [v]) ∧ ∀v. contains_closures_alts v ⇔ contains_closures v -/
theorem contains_closures_alt_thm :
    (∀ (v : closLang.exp), contains_closures_alt v = contains_closures [v]) ∧
      ∀ (v : List closLang.exp), contains_closures_alts v = contains_closures v := by
  have h : (∀ x, contains_closures_alt x = clos_known.Aux.contains x) ∧
      (∀ xs, contains_closures_alts xs = contains_closures xs) := by
    apply contains_closures_alt.mutual_induct
    all_goals
      intros
      simp_all [contains_closures_alt, contains_closures_alts, clos_known.Aux.contains,
        contains_closures, or_comm]
      try grind
  exact ⟨fun x => by simp [h.1, contains_closures], h.2⟩

/- HOL4: (∀v0 v. merge_alt_pre v0 v) ∧ ∀v0 v. merge_alts_pre v0 v -/
theorem merge_alt_pre_thm :
    (∀ (v0 v : val_approx), merge_alt_pre v0 v) ∧ ∀ (v0 v : List val_approx), merge_alts_pre v0 v := by
  suffices h : ∀ k : Nat,
      (∀ a x, sizeOf x < k → merge_alt_pre a x) ∧
      (∀ a x, sizeOf x < k → merge_alts_pre a x) by
    exact ⟨fun a x => (h _).1 a x (Nat.lt_succ_self _),
      fun a x => (h _).2 a x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro a x hx
      apply merge_alt_pre.rule1 <;> intro p hp b c hbc <;> subst p <;> cases hbc <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
    · intro a x hx
      apply merge_alts_pre.rule2 <;> intro p hp b c hbc <;> subst p <;> cases hbc <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega

/- HOL4: (∀v0 v. merge_alt v0 v = merge v0 v) ∧ ∀v0 v. merge_alts v0 v = MAP2 merge v0 v -/
theorem merge_alt_thm :
    (∀ (v0 v : val_approx), merge_alt v0 v = clos_known.merge v0 v) ∧
      ∀ (v0 v : List val_approx), merge_alts v0 v = MAP2 clos_known.merge v0 v := by
  have h : (∀ x y, merge_alt x y = clos_known.merge x y) ∧
      (∀ xs ys, merge_alts xs ys = clos_known.Aux.merges xs ys) := by
    apply merge_alt.mutual_induct
    all_goals
      intros
      simp_all [merge_alt, merge_alts, clos_known.merge, clos_known.Aux.merges, LENGTH]
    grind
  refine ⟨h.1, ?_⟩
  intro xs ys
  rw [h.2]
  induction xs generalizing ys with
  | nil => simp [clos_known.Aux.merges, MAP2]
  | cons x xs ih => cases ys <;> simp [clos_known.Aux.merges, MAP2, ih]

/- HOL4: ∀v as g. clos_known_known_op_pre v as g -/
theorem clos_known_known_op_pre_thm (v : closLang.op) (as : List val_approx) (g : spt val_approx) :
    clos_known_known_op_pre v as g := by
  have num_lt (i : Int) (n : Nat) (h : int_of_num 0 ≤ i ∧ i < int_of_num n) : Num i < n := by
    change (0 : Int) ≤ i ∧ i < ↑n at h
    have e : if 0 ≤ i then i = (Num i : Int) else i = -(Num i : Int) := by
      unfold Num
      apply Classical.epsilon_spec (p := fun n : Nat => if 0 ≤ i then i = ↑n else i = -↑n)
      exact ⟨i.toNat, by rw [if_pos h.1]; omega⟩
    rw [if_pos h.1] at e
    omega
  constructor
  intros
  apply num_lt
  assumption

/- HOL4: (∀v. pure_alt_pre v) ∧ ∀v. pure_alts_pre v -/
theorem pure_alt_pre_thm :
    (∀ (v : closLang.exp), pure_alt_pre v) ∧ ∀ (v : List closLang.exp), pure_alts_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → pure_alt_pre x) ∧
      (∀ x, sizeOf x < k → pure_alts_pre x) by
    exact ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
      fun x => (h _).2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x hx
      apply pure_alt_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
    · intro x hx
      apply pure_alts_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega

/- HOL4: (∀v. pure_alt v ⇔ pure v) ∧ ∀v. pure_alts v ⇔ EVERY pure v -/
theorem pure_alt_thm :
    (∀ (v : closLang.exp), pure_alt v = closLang.pure v) ∧ ∀ (v : List closLang.exp), pure_alts v = EVERY closLang.pure v := by
  have ev (xs : List closLang.exp) :
      EVERY closLang.pure xs = (∀ x ∈ xs, closLang.pure x) := by
    induction xs <;> simp_all [EVERY]
  apply pure_alt.mutual_induct
  all_goals intros; simp_all [pure_alt, pure_alts, closLang.pure]

/- HOL4: decide_inline c fapx app_lopt app_arity = decide_inline_alt c.inline_factor fapx app_lopt app_arity -/
theorem decide_inline_alt_thm {α : Type} (c : clos_known.config) (fapx : val_approx) (app_lopt : Option α) (app_arity : Nat) :
    decide_inline c fapx app_lopt app_arity =
      decide_inline_alt (clos_known.config.inline_factor c) fapx app_lopt app_arity := by
  cases fapx <;> rfl

/- HOL4: ∀c fapx lopt arity body. decide_inline_alt c fapx lopt arity = inlD_LetInline body ⇒ 0 < c -/
theorem decide_inline_alt_LetInline {α : Type} (c : Nat) (fapx : val_approx) (lopt : Option α) (arity : Nat) (body : closLang.exp) :
    decide_inline_alt c fapx lopt arity = inlD_LetInline body → 0 < c := by
  cases c with
  | zero => cases fapx <;> simp [decide_inline_alt] <;> split <;> simp
  | succ k => exact fun _ => Nat.succ_pos _

/- HOL4: ∀v n binds. clos_op_lift_exps_pre v n binds -/
theorem clos_op_lift_exps_pre_thm (v : List closLang.exp) (n : Nat) (binds : List closLang.exp) :
    clos_op_lift_exps_pre v n binds := by
  have smaller {x : closLang.exp} {k : Nat} {xs : List closLang.exp}
      (e : dest_Op clos_op.dest_Cons x = some (k, xs)) : sizeOf xs < sizeOf x := by
    cases x <;> simp [dest_Op] at e
    obtain ⟨_, _, _, rfl⟩ := e
    simp
    omega
  suffices h : ∀ k : Nat, ∀ v : List closLang.exp, sizeOf v < k →
      ∀ n binds, clos_op_lift_exps_pre v n binds from h _ v (Nat.lt_succ_self _) n binds
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro xs hx m bs
    constructor <;> intros <;> subst_vars <;> apply ih <;> simp at hx <;> try omega
    have := smaller (by assumption)
    omega

/- HOL4: ∀v0 v. eq_pure_list_alt_pre v0 v -/
theorem eq_pure_list_alt_pre_thm (v0 : Nat) (v : List (closLang.exp × closLang.exp)) :
    eq_pure_list_alt_pre v0 v := by
  revert v
  induction v0 with
  | zero =>
      intro v
      apply eq_pure_list_alt_pre.rule1
      all_goals intros <;> subst_vars <;> simp_all
  | succ n ih =>
      intro v
      apply eq_pure_list_alt_pre.rule1
      all_goals intros <;> subst_vars <;> simp_all
      all_goals (try omega; simpa using ih _)

/- HOL4: ∀f ls. SUM (MAP (λx'. f x' + x) ls) = SUM (MAP f ls) + LENGTH ls * x -/
theorem SUM_MAP_const {α : Type} (x : Nat) (f : α → Nat) (ls : List α) :
    SUM (MAP (fun x' => f x' + x) ls) = SUM (MAP f ls) + LENGTH ls * x := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp [SUM, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at *
    have ih' : SUM (List.map (fun x' => x + f x') ls) = LENGTH ls * x + SUM (MAP f ls) := by
      simpa using ih
    rw [ih']
    simp only [HOL.MAP]
    change x + (f a + (ls.length * x + SUM (List.map f ls))) =
      f a + (SUM (List.map f ls) + (ls.length + 1) * x)
    clear ih ih'
    rw [Nat.add_mul, Nat.one_mul]
    omega

/- HOL4: ∀ck xs.
    SUM (MAP (λ(x,y). 1 + cons_measure x + cons_measure y + if cons_measure x < cons_measure y then 1 else 0) xs) ≤ ck ⇒
    eq_pure_list_alt ck xs = eq_pure_list xs -/
theorem eq_pure_list_alt_thm (ck : Nat) (xs : List (closLang.exp × closLang.exp)) :
    SUM (MAP (fun (x, y) => 1 + cons_measure x + cons_measure y + if cons_measure x < cons_measure y then 1 else 0) xs) ≤
        ck →
      eq_pure_list_alt ck xs = eq_pure_list xs := by
  change Aux.M16PartG.cost xs ≤ ck → _
  induction ck generalizing xs with
  | zero =>
    cases xs with
    | nil => intro; rfl
    | cons p ps => rcases p with ⟨x,y⟩; rw [Aux.M16PartG.cost_cons]; omega
  | succ k ih =>
    intro h
    match xs with
    | [] => rfl
    | (x,y) :: (u,v) :: ps =>
      rw [eq_pure_list_alt, ih, ih]
      · rfl
      · rw [Aux.M16PartG.cost_cons] at h
        omega
      · rw [Aux.M16PartG.cost_cons, Aux.M16PartG.cost_cons] at h
        rw [Aux.M16PartG.cost_cons]
        have e : Aux.M16PartG.cost [] = 0 := rfl
        omega
    | [(x,y)] =>
      rw [Aux.M16PartG.cost_cons] at h
      rw [eq_pure_list_alt]
      change _ = clos_op.Aux.comparePair x y
      rw [clos_op.Aux.comparePair]
      cases hd : clos_op.eq_direct x y with
      | some z => rfl
      | none =>
        have mx := clos_op.Aux.dest_measure x
        have my := clos_op.Aux.dest_measure y
        cases hx : clos_op.dest_Op_Cons x with
        | none =>
          cases hy : clos_op.dest_Op_Cons y with
          | none => simp [clos_op.dest_Op_Cons] at hx hy; simp [hx, hy]
          | some p =>
            rcases p with ⟨t,ys⟩
            rw [hx] at mx
            rw [hy] at my
            simp only [clos_op.dest_Op_Cons] at hx hy ⊢
            simp only [hx, hy]
            apply ih [(y,x)]
            rw [Aux.M16PartG.cost_cons]
            simp at mx my
            simp only [mx, my, Nat.zero_lt_succ, if_true, Nat.not_lt_zero, if_false] at h ⊢
            omega
        | some p =>
          rcases p with ⟨t,as⟩
          have ax := (clos_op.cons_measure_lemma x t as 0 y).1 hx
          cases hy : clos_op.dest_Op_Cons y with
          | none =>
            simp only [clos_op.dest_Op_Cons] at hx hy ⊢
            simp only [hx, hy]
            rw [ih _ (by rw [Aux.M16PartG.cost_proj]; omega), Aux.M16PartG.map_proj]
          | some q =>
            rcases q with ⟨u,bs⟩
            have ay := (clos_op.cons_measure_lemma y u bs 0 x).1 hy
            simp only [clos_op.dest_Op_Cons] at hx hy ⊢
            simp only [hx, hy, LENGTH, ne_eq]
            split
            · rfl
            · rw [ih _ (by have := Aux.M16PartG.cost_zip as bs; omega), Aux.M16PartG.map_zip]

/- HOL4: ∀xs.
    eq_pure_list xs =
    eq_pure_list_alt
      (SUM (MAP (λ(x,y). 1 + cons_measure x + cons_measure y + if cons_measure x < cons_measure y then 1 else 0) xs)) xs -/
theorem eq_pure_list_alt_eq (xs : List (closLang.exp × closLang.exp)) :
    eq_pure_list xs =
      eq_pure_list_alt
        (SUM
          (MAP (fun (x, y) => 1 + cons_measure x + cons_measure y + if cons_measure x < cons_measure y then 1 else 0) xs))
        xs := by
  symm
  apply eq_pure_list_alt_thm
  exact Nat.le_refl _

/- HOL4: (∀x. cons_measure_alt_pre x) ∧ ∀v. cons_measures_alt_pre v -/
theorem cons_measure_alt_pre_thm :
    (∀ (x : closLang.exp), cons_measure_alt_pre x) ∧ ∀ (v : List closLang.exp), cons_measures_alt_pre v := by
  let P : closLang.exp → Prop := cons_measure_alt_pre
  let Q : List closLang.exp → Prop := cons_measures_alt_pre
  have hop : ∀ t op ys, cons_measures_alt_pre ys → cons_measure_alt_pre (closLang.Op t op ys) := by
    intro t op ys hq
    apply cons_measure_alt_pre.rule1
    intro v hv p hp a xs hpa
    cases op <;> simp_all [clos_op.dest_Op, clos_op.dest_Cons]
    rcases hp with ⟨i, hi, ha, hys⟩
    subst xs
    exact hq
  have h : ∀ x : closLang.exp, P x := by
    intro x
    refine closLang.exp.rec (motive_1 := P) (motive_2 := Q) (motive_3 := fun _ => True)
      (motive_4 := fun _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
    all_goals
      first
      | exact hop
      | (intros; apply cons_measure_alt_pre.rule1; intros <;> simp_all [clos_op.dest_Op, clos_op.dest_Cons])
      | (intros; apply cons_measures_alt_pre.rule2 <;> intros <;> simp_all [clos_op.dest_Op, clos_op.dest_Cons])
      | simp
    all_goals try { obtain ⟨rfl, rfl⟩ := ‹_ ∧ _› <;> assumption }
  constructor
  · exact h
  · intro xs
    induction xs with
    | nil => apply cons_measures_alt_pre.rule2 <;> simp
    | cons x xs ihs =>
      apply cons_measures_alt_pre.rule2
      · intro a b hab
        rcases hab with ⟨rfl, rfl⟩
        exact h _
      · intro a b hab
        rcases hab with ⟨rfl, rfl⟩
        exact ihs

/- HOL4: ∀x. cons_measure x = case dest_Op dest_Cons x of NONE => 0 | SOME (v1,xs) => SUM (MAP cons_measure xs) + LENGTH xs + 1 -/
theorem cons_measure_pmatch_elim (x : closLang.exp) :
    cons_measure x =
      match dest_Op dest_Cons x with
      | none => 0
      | some v =>
        match v with
        | (_, xs) => SUM (MAP cons_measure xs) + LENGTH xs + 1 := by
  have hm : ∀ zs : List closLang.exp, clos_op.Aux.measures zs = SUM (MAP cons_measure zs) + LENGTH zs := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      simp [clos_op.Aux.measures, HOL.SUM, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [clos_op.Aux.dest_measure]
  split <;> simp_all

/- HOL4: (∀x. cons_measure_alt x = cons_measure x) ∧ ∀v. cons_measures_alt v = SUM (MAP cons_measure v) -/
theorem cons_measure_alt_thm :
    (∀ (x : closLang.exp), cons_measure_alt x = cons_measure x) ∧
      ∀ (v : List closLang.exp), cons_measures_alt v = SUM (MAP cons_measure v) := by
  apply cons_measure_alt.mutual_induct
  · intro a x h
    rw [cons_measure_alt, (clos_op.cons_measure_lemma a 0 [] 0 a).2.1 h]
    split <;> simp_all +zetaDelta
  · intro a x t xs h _ ih
    rw [cons_measure_alt, (clos_op.cons_measure_lemma a t xs 0 a).1 h]
    split <;> simp_all +zetaDelta
  · simp [cons_measures_alt, MAP, SUM]
  · intros; simp_all [cons_measures_alt, MAP, SUM]

/- HOL4: cv_mul (cv$Num 0) x = cv$Num 0 -/
theorem cv_mul_zero (x : cv) : cv_mul (cv.Num 0) x = cv.Num 0 := by
  cases x <;> simp [cv_mul, c2n]

/- HOL4: cv_lt x (cv$Num 0) = cv$Num 0 -/
theorem cv_lt_zero (x : cv) : cv_lt x (cv.Num 0) = cv.Num 0 := by
  cases x <;> simp [cv_lt]

/- HOL4: cv_lt x y = cv$Num (SUC k) ⇔ k = 0 ∧ ∃n m. x = cv$Num n ∧ y = cv$Num m ∧ n < m -/
theorem cv_lt_eq_SUC (x : cv) (y : cv) (k : Nat) :
    (cv_lt x y = cv.Num (Nat.succ k)) = (k = 0 ∧ ∃ n m, x = cv.Num n ∧ y = cv.Num m ∧ n < m) := by
  cases x <;> cases y <;> simp [cv_lt]
  · split <;> simp_all

/- HOL4: cv_mul x y =
  case (x,y) of
    (cv$Num m,cv$Num n) => cv$Num (m * n)
  | (cv$Num m,cv$Pair v14 v15) => cv$Num 0
  | (cv$Pair v8 v9,v3) => cv$Num 0 -/
theorem cv_mul_oneline (x : cv) (y : cv) :
    cv_mul x y =
      match (x, y) with
      | (v2, v3) =>
        match v2 with
        | .Num m =>
          (match v3 with
          | .Num n => cv.Num (m * n)
          | .Pair _ _ => cv.Num 0)
        | .Pair _ _ => cv.Num 0 := by
  cases x <;> cases y <;> simp [cv_mul, c2n]

/- HOL4: cv_add x y =
  case (x,y) of
    (cv$Num m,cv$Num n) => cv$Num (m + n)
  | (cv$Num m,cv$Pair v20 v21) => cv$Num m
  | (cv$Pair v11 v12,cv$Num v25) => cv$Num v25
  | (cv$Pair v11 v12,cv$Pair v26 v27) => cv$Num 0 -/
theorem cv_add_oneline (x : cv) (y : cv) :
    cv_add x y =
      match (x, y) with
      | (v2, v3) =>
        match v2 with
        | .Num m =>
          (match v3 with
          | .Num n => cv.Num (m + n)
          | .Pair _ _ => cv.Num m)
        | .Pair _ _ =>
          match v3 with
          | .Num v25 => cv.Num v25
          | .Pair _ _ => cv.Num 0 := by
  cases x <;> cases y <;> simp [cv_add, c2n]

/- HOL4: (∀inl_factor inl_max v vs g. known_alt_pre inl_factor inl_max v vs g) ∧
  (∀inl_factor inl_max v vs g. known_alts_pre inl_factor inl_max v vs g) ∧
  ∀v1 v2 v3 v4 v5 v. known_let_alts_pre v1 v2 v3 v4 v5 v -/
theorem known_alt_pre_thm :
    (∀ (inl_factor inl_max : Nat) (v : closLang.exp) (vs : List val_approx) (g : spt val_approx),
        known_alt_pre inl_factor inl_max v vs g) ∧
      (∀ (inl_factor inl_max : Nat) (v : List closLang.exp) (vs : List val_approx) (g : spt val_approx),
          known_alts_pre inl_factor inl_max v vs g) ∧
        ∀ (v1 v2 : List val_approx) (v3 v4 : Nat) (v5 : spt val_approx) (v : List (Nat × closLang.exp)),
          known_let_alts_pre v1 v2 v3 v4 v5 v := by
  suffices h : ∀ f k : Nat,
      (∀ m x vs g, sizeOf x < k → known_alt_pre f m x vs g) ∧
      (∀ m x vs g, sizeOf x < k → known_alts_pre f m x vs g) ∧
      (∀ cs vs m g x, sizeOf x < k → known_let_alts_pre cs vs f m g x) from
    ⟨fun f m x vs g => (h f _).1 m x vs g (Nat.lt_succ_self _),
     fun f m x vs g => (h f _).2.1 m x vs g (Nat.lt_succ_self _),
     fun cs vs f m g x => (h f _).2.2 cs vs m g x (Nat.lt_succ_self _)⟩
  intro f
  induction f using Nat.strongRecOn with
  | ind f outer =>
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro m x vs g hx
        apply known_alt_pre.rule1 <;> intros <;> subst_vars
        all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2 |
          (have hp := decide_inline_alt_pos (by assumption); exact (outer (f / 2) (by omega) _).1 _ _ _ _ (Nat.lt_succ_self _))
        all_goals simp at hx <;> omega
      · intro m x vs g hx
        apply known_alts_pre.rule2 <;> intros <;> subst_vars
        all_goals first | apply ih.1 | apply ih.2.1
        all_goals simp at hx <;> omega
      · intro cs vs m g x hx
        apply known_let_alts_pre.rule3 <;> intros <;> subst_vars
        all_goals first | apply ih.1 | apply ih.2.2
        all_goals simp at hx <;> omega

/- HOL4: (∀inf inm v vs g c.
     inf = c.inline_factor ∧ inm = c.inline_max_body_size ⇒
     known_alt c.inline_factor c.inline_max_body_size v vs g = (λ(x,y). (HD x,y)) (known c [v] vs g)) ∧
  (∀inf inm v vs g c.
     inf = c.inline_factor ∧ inm = c.inline_max_body_size ⇒
     known_alts c.inline_factor c.inline_max_body_size v vs g = known c v vs g) ∧
  ∀clos vs inf inm g fns c.
    inf = c.inline_factor ∧ inm = c.inline_max_body_size ⇒
    known_let_alts clos vs c.inline_factor c.inline_max_body_size g fns =
    MAP
      (λ(num_args,x).
         (let
            new_vs = REPLICATE num_args Other ++ clos ++ vs;
            res = known c [x] new_vs g
          in
            (num_args,FST (HD (FST res))))) fns -/
theorem known_alt_thm :
    (∀ (inf inm : Nat) (v : closLang.exp) (vs : List val_approx) (g : spt val_approx) (c : clos_known.config),
        inf = clos_known.config.inline_factor c ∧ inm = clos_known.config.inline_max_body_size c →
          known_alt (clos_known.config.inline_factor c) (clos_known.config.inline_max_body_size c) v vs g =
            let (x, y) := known c [v] vs g;
            (HD x, y)) ∧
      (∀ (inf inm : Nat) (v : List closLang.exp) (vs : List val_approx) (g : spt val_approx) (c : clos_known.config),
          inf = clos_known.config.inline_factor c ∧ inm = clos_known.config.inline_max_body_size c →
            known_alts (clos_known.config.inline_factor c) (clos_known.config.inline_max_body_size c) v vs g =
              known c v vs g) ∧
        ∀ (clos vs : List val_approx) (inf inm : Nat) (g : spt val_approx) (fns : List (Nat × closLang.exp))
          (c : clos_known.config),
          inf = clos_known.config.inline_factor c ∧ inm = clos_known.config.inline_max_body_size c →
            known_let_alts clos vs (clos_known.config.inline_factor c) (clos_known.config.inline_max_body_size c) g fns =
              MAP
                (fun (num_args, x) =>
                  let new_vs := APPEND (APPEND (REPLICATE num_args Other) clos) vs;
                  let res := known c [x] new_vs g;
                  (num_args, Prod.fst (HD (Prod.fst res))))
                fns := by
  have inlineEq (c : clos_known.config) (a : val_approx) (l : Option Nat) (n : Nat) :
      decide_inline c a l n = decide_inline_alt c.inline_factor a l n := by
    cases a <;> rfl
  let rb (c : clos_known.config) : clos_known.Aux.Inline := fun b v s =>
    if c.inline_factor = 0 then (b,Other)
    else HD (known (clos_known.dec_inline_factor c) [b] v s).1
  have km (c : clos_known.config) xs vs g :
      known c xs vs g = clos_known.Aux.many c (rb c) xs vs g := by
    rw [known]
    rfl
  have rep (n : Nat) : REPLICATE n Other = List.replicate n Other := by
    induction n <;> simp_all [REPLICATE, List.replicate_succ]
  have sn (x : closLang.exp) (xs : List closLang.exp) : SNOC x xs = xs ++ [x] := by
    induction xs <;> simp_all [SNOC]
  suffices h : ∀ c : clos_known.config, ∀ k : Nat,
      (∀ x vs g, sizeOf x < k → known_alt c.inline_factor c.inline_max_body_size x vs g =
        clos_known.Aux.one c (rb c) x vs g) ∧
      (∀ xs vs g, sizeOf xs < k → known_alts c.inline_factor c.inline_max_body_size xs vs g =
        clos_known.Aux.many c (rb c) xs vs g) ∧
      (∀ cs vs g fs, sizeOf fs < k → known_let_alts cs vs c.inline_factor c.inline_max_body_size g fs =
        clos_known.Aux.funs c (rb c) fs (cs ++ vs) g) by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ x vs g c _
      rw [(h c _).1 x vs g (Nat.lt_succ_self _), km]
      simp [clos_known.Aux.many, HD]
    · intro _ _ xs vs g c _
      rw [km]
      exact (h c _).2.1 xs vs g (Nat.lt_succ_self _)
    · intro cs vs _ _ g fs c _
      rw [(h c _).2.2 cs vs g fs (Nat.lt_succ_self _)]
      induction fs with
      | nil => rfl
      | cons p fs ih =>
        rcases p with ⟨n,x⟩
        simp only [clos_known.Aux.funs, ih, MAP, List.map_cons, km, clos_known.Aux.many,
          HD, APPEND, List.append_assoc, rep]
  intro c
  induction c using (_root_.measure clos_known.config.inline_factor).wf.induction with
  | h c outer =>
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro x vs g hx
        cases x <;> simp at hx
        case' Fn t l w n x => cases l
        case' Letrec t l w fs x => cases l
        all_goals rw [known_alt, clos_known.Aux.one]
        all_goals
          simp (disch := omega) only [ih.1, ih.2.1, ih.2.2, APPEND, MAP, REVERSE, LENGTH, rep,
            inlineEq] <;> try rfl
        case Op =>
          split
          · split <;> rename_i h <;> simp (disch := omega) only [ih.2.1] at h <;> rw [h]
          · rfl
        case App =>
          split <;> rename_i h <;>
            simp (disch := omega) only [ih.1, ih.2.1] at h <;> rw [h]
          have pos := decide_inline_alt_pos h
          have recEq (b : closLang.exp) (v : List val_approx) (s : spt val_approx) :
              (known_alt (c.inline_factor / 2) c.inline_max_body_size b v s).1 = rb c b v s := by
            have lt : (clos_known.dec_inline_factor c).inline_factor < c.inline_factor := by
              simp only [clos_known.dec_inline_factor]
              omega
            have e := (outer (clos_known.dec_inline_factor c) lt _).1 b v s (Nat.lt_succ_self _)
            change known_alt (c.inline_factor / 2) c.inline_max_body_size b v s = _ at e
            rw [e]
            conv => rhs; unfold rb
            simp only [if_neg (Nat.ne_of_gt pos), km, clos_known.Aux.many, HD]
          simp only [recEq, sn]
          split <;> rfl
      · intro xs vs g hx
        cases xs with
        | nil => rw [known_alts, clos_known.Aux.many]
        | cons x xs =>
          simp at hx
          rw [known_alts, clos_known.Aux.many, ih.1 _ _ _ (by omega)]
          simp (disch := omega) only [ih.2.1]
      · intro cs vs g fs hx
        cases fs with
        | nil => rw [known_let_alts, clos_known.Aux.funs]
        | cons p fs =>
          rcases p with ⟨n,x⟩
          simp at hx
          rw [known_let_alts, clos_known.Aux.funs]
          simp (disch := omega) only [ih.1, ih.2.2, APPEND, List.append_assoc, rep]

/- HOL4: (∀fvs v. clos_fvs_remove_fvs_sing_pre fvs v) ∧ (∀fvs v. clos_fvs_remove_fvs_list_pre fvs v) ∧
  ∀m fvs v. clos_fvs_remove_fvs_let_pre m fvs v -/
theorem clos_fvs_remove_fvs_sing_pre_thm :
    (∀ (fvs : Nat) (v : closLang.exp), clos_fvs_remove_fvs_sing_pre fvs v) ∧
      (∀ (fvs : Nat) (v : List closLang.exp), clos_fvs_remove_fvs_list_pre fvs v) ∧
        ∀ (m fvs : Nat) (v : List (Nat × closLang.exp)), clos_fvs_remove_fvs_let_pre m fvs v := by
  suffices h : ∀ k : Nat,
      (∀ f x, sizeOf x < k → clos_fvs_remove_fvs_sing_pre f x) ∧
      (∀ f x, sizeOf x < k → clos_fvs_remove_fvs_list_pre f x) ∧
      ∀ m f x, sizeOf x < k → clos_fvs_remove_fvs_let_pre m f x from
    ⟨fun f x => (h _).1 f x (Nat.lt_succ_self _),
     fun f x => (h _).2.1 f x (Nat.lt_succ_self _),
     fun m f x => (h _).2.2 m f x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro f x hx
      apply clos_fvs_remove_fvs_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega
    · intro f x hx
      apply clos_fvs_remove_fvs_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega
    · intro m f x hx
      apply clos_fvs_remove_fvs_let_pre.rule3 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega

/- HOL4: (∀v. clos_ticks_remove_ticks_sing_pre v) ∧ (∀v. clos_ticks_remove_ticks_list_pre v) ∧
  ∀v. clos_ticks_remove_ticks_let_pre v -/
theorem clos_ticks_remove_ticks_sing_pre_thm :
    (∀ (v : closLang.exp), clos_ticks_remove_ticks_sing_pre v) ∧
      (∀ (v : List closLang.exp), clos_ticks_remove_ticks_list_pre v) ∧
        ∀ (v : List (Nat × closLang.exp)), clos_ticks_remove_ticks_let_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → clos_ticks_remove_ticks_sing_pre x) ∧
      (∀ x, sizeOf x < k → clos_ticks_remove_ticks_list_pre x) ∧
      ∀ x, sizeOf x < k → clos_ticks_remove_ticks_let_pre x from
    ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
     fun x => (h _).2.1 x (Nat.lt_succ_self _),
     fun x => (h _).2.2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      apply clos_ticks_remove_ticks_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega
    · intro x hx
      apply clos_ticks_remove_ticks_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega
    · intro x hx
      apply clos_ticks_remove_ticks_let_pre.rule3 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega

/- HOL4: (∀v. clos_letop_let_op_sing_pre v) ∧ (∀v. clos_letop_let_op_list_pre v) ∧ ∀v. clos_letop_let_op_let_pre v -/
theorem clos_letop_let_op_sing_pre_thm :
    (∀ (v : closLang.exp), clos_letop_let_op_sing_pre v) ∧
      (∀ (v : List closLang.exp), clos_letop_let_op_list_pre v) ∧
        ∀ (v : List (Nat × closLang.exp)), clos_letop_let_op_let_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → clos_letop_let_op_sing_pre x) ∧
      (∀ x, sizeOf x < k → clos_letop_let_op_list_pre x) ∧
      ∀ x, sizeOf x < k → clos_letop_let_op_let_pre x from
    ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
     fun x => (h _).2.1 x (Nat.lt_succ_self _),
     fun x => (h _).2.2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      apply clos_letop_let_op_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega
    · intro x hx
      apply clos_letop_let_op_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega
    · intro x hx
      apply clos_letop_let_op_let_pre.rule3 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega

/- HOL4: ∀xs. free xs = free xs -/
theorem free_eq_free (xs : List closLang.exp) : clos_known.free xs = clos_call.free xs := by
  have h : (∀ x, clos_known.Aux.freeOne x = clos_call.free_sing x) ∧
      (∀ m fs, clos_known.Aux.free_letrec m fs = clos_call.Aux.free_letrec m fs) ∧
      (∀ es, clos_known.free es = clos_call.free_list es) := by
    apply clos_known.Aux.freeOne.mutual_induct
    all_goals intros
    all_goals simp_all [clos_known.Aux.freeOne, clos_call.free_sing,
      clos_known.Aux.free_letrec, clos_call.Aux.free_letrec, clos_known.free, clos_call.free_list]
  have empty (x : db_vars.db_var_set) : db_vars.mk_Union x db_vars.Empty = x := by
    unfold db_vars.mk_Union
    split <;> simp_all
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [clos_known.free, h.1, ih]
    cases xs <;> simp [clos_call.free, empty]

/- HOL4: (∀v g. clos_call_calls_sing_pre v g) ∧ ∀v g. clos_call_calls_sing_list_pre v g -/
theorem clos_call_calls_sing_pre_thm :
    (∀ (v : closLang.exp) (g : spt Unit × List (Nat × Nat × closLang.exp)), clos_call_calls_sing_pre v g) ∧
      ∀ (v : List closLang.exp) (g : spt Unit × List (Nat × Nat × closLang.exp)), clos_call_calls_sing_list_pre v g := by
  suffices h : ∀ k : Nat,
      (∀ x g, sizeOf x < k → clos_call_calls_sing_pre x g) ∧
      ∀ x g, sizeOf x < k → clos_call_calls_sing_list_pre x g from
    ⟨fun x g => (h _).1 x g (Nat.lt_succ_self _),
     fun x g => (h _).2 x g (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x g hx
      apply clos_call_calls_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
      all_goals apply Nat.lt_of_le_of_lt (closLang.Aux.sizeOf_map_snd _) <;> omega
    · intro x g hx
      apply clos_call_calls_sing_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega

/- HOL4: (∀v m l i. clos_annotate_shift_sing_pre v m l i) ∧ (∀v m l i. clos_annotate_shift_list_pre v m l i) ∧
  ∀fns_len k new_i v. clos_annotate_shift_letrec_pre fns_len k new_i v -/
theorem clos_annotate_shift_sing_pre_thm :
    (∀ (v : closLang.exp) (m l : Nat) (i : spt Nat), clos_annotate_shift_sing_pre v m l i) ∧
      (∀ (v : List closLang.exp) (m l : Nat) (i : spt Nat), clos_annotate_shift_list_pre v m l i) ∧
        ∀ (fns_len k : Nat) (new_i : spt Nat) (v : List (Nat × closLang.exp)),
          clos_annotate_shift_letrec_pre fns_len k new_i v := by
  suffices h : ∀ k : Nat,
      (∀ x m l a, sizeOf x < k → clos_annotate_shift_sing_pre x m l a) ∧
      (∀ x m l a, sizeOf x < k → clos_annotate_shift_list_pre x m l a) ∧
      ∀ m n a x, sizeOf x < k → clos_annotate_shift_letrec_pre m n a x from
    ⟨fun x m l a => (h _).1 x m l a (Nat.lt_succ_self _),
     fun x m l a => (h _).2.1 x m l a (Nat.lt_succ_self _),
     fun m n a x => (h _).2.2 m n a x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro x m l a hx
      apply clos_annotate_shift_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega
    · intro x m l a hx
      apply clos_annotate_shift_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega
    · intro m n a x hx
      apply clos_annotate_shift_letrec_pre.rule3 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega

/- HOL4: (∀v. clos_annotate_alt_free_sing_pre v) ∧ (∀v. clos_annotate_alt_free_list_pre v) ∧
  ∀m v. clos_annotate_alt_free_letrec_pre m v -/
theorem clos_annotate_alt_free_sing_pre_thm :
    (∀ (v : closLang.exp), clos_annotate_alt_free_sing_pre v) ∧
      (∀ (v : List closLang.exp), clos_annotate_alt_free_list_pre v) ∧
        ∀ (m : Nat) (v : List (Nat × closLang.exp)), clos_annotate_alt_free_letrec_pre m v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → clos_annotate_alt_free_sing_pre x) ∧
      (∀ x, sizeOf x < k → clos_annotate_alt_free_list_pre x) ∧
      ∀ m x, sizeOf x < k → clos_annotate_alt_free_letrec_pre m x from
    ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
     fun x => (h _).2.1 x (Nat.lt_succ_self _),
     fun m x => (h _).2.2 m x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      apply clos_annotate_alt_free_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega
    · intro x hx
      apply clos_annotate_alt_free_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega
    · intro m x hx
      apply clos_annotate_alt_free_letrec_pre.rule3 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> try omega

/- HOL4: cv_LENGTH cv_xs = cv$Num (cv_right_depth cv_xs) -/
theorem cv_LENGTH_right_depth (cv_xs : cv) : cv_LENGTH cv_xs = cv.Num (cv_right_depth cv_xs) := by
  have h : ∀ (y : cv) (n : Nat), cv_LEN y (cv.Num n) = cv.Num (cv_right_depth y + n) := by
    intro y
    induction y using cv.rec with
    | Num m =>
        intro n
        rw [cv_LEN]
        simp [c2b, cv_ispair, cv_right_depth]
    | Pair x y ihx ihy =>
        intro n
        rw [cv_LEN]
        simp [c2b, cv_ispair, cv_snd, cv_add, c2n]
        rw [ihy]
        simp [cv_right_depth]
        omega
  rw [cv_LENGTH, h cv_xs 0]
  simp [cv_right_depth]

/- HOL4: ∀cv_xs n. n ≤ cv_right_depth cv_xs ⇒ cv_right_depth (cv_TAKE (cv$Num n) cv_xs) = n -/
theorem cv_right_depth_cv_TAKE (cv_xs : cv) (n : Nat) :
    n ≤ cv_right_depth cv_xs → cv_right_depth (cv_TAKE (cv.Num n) cv_xs) = n := by
  induction cv_xs using cv.rec generalizing n with
  | Num m =>
      intro hn
      simp [cv_right_depth] at hn
      subst n
      rw [cv_TAKE]
      simp [cv_if, cv_ispair, c2b, cv_right_depth]
  | Pair x y ihx ihy =>
      intro hn
      cases n with
      | zero =>
          rw [cv_TAKE]
          simp [cv_if, cv_ispair, c2b, cv_lt, cv_fst, cv_snd, cv_right_depth]
      | succ n =>
          have hny : n ≤ cv_right_depth y := by
            simp [cv_right_depth] at hn ⊢
            omega
          have hred : cv_TAKE (cv.Num (Nat.succ n)) (cv.Pair x y) =
              cv.Pair x (cv_TAKE (cv.Num n) y) := by
            rw [cv_TAKE]
            simp [cv_if, cv_ispair, c2b, cv_lt, cv_sub, c2n, cv_fst, cv_snd]
          rw [hred, cv_right_depth, ihy n hny]

/- HOL4: ∀cv_xs n. n ≤ cv_right_depth cv_xs ⇒ cv_right_depth (cv_DROP (cv$Num n) cv_xs) = cv_right_depth cv_xs − n -/
theorem cv_right_depth_cv_DROP (cv_xs : cv) (n : Nat) :
    n ≤ cv_right_depth cv_xs → cv_right_depth (cv_DROP (cv.Num n) cv_xs) = cv_right_depth cv_xs - n := by
  induction cv_xs using cv.rec generalizing n with
  | Num m =>
      intro hn
      simp [cv_right_depth] at hn
      subst n
      rw [cv_DROP]
      simp [cv_if, cv_ispair, c2b, cv_right_depth]
  | Pair x y ihx ihy =>
      intro hn
      cases n with
      | zero =>
          rw [cv_DROP]
          simp [cv_if, cv_ispair, c2b, cv_lt, cv_fst, cv_snd, cv_right_depth]
      | succ n =>
          have hny : n ≤ cv_right_depth y := by
            simp [cv_right_depth] at hn ⊢
            omega
          have hred : cv_DROP (cv.Num (Nat.succ n)) (cv.Pair x y) =
              cv_DROP (cv.Num n) y := by
            rw [cv_DROP]
            simp [cv_if, cv_ispair, c2b, cv_lt, cv_sub, c2n, cv_fst, cv_snd]
          rw [hred, ihy n hny]
          simp [cv_right_depth]

/- HOL4: ∀xs. cv_size (cv_map_snd xs) ≤ cv_size xs -/
theorem cv_size_cv_map_snd_le (xs : cv) : cv_size (cv_map_snd xs) ≤ cv_size xs := by
  induction xs using cv.rec with
  | Num n => simp [cv_map_snd, cv_size]
  | Pair x y ihx ihy =>
      have hx : cv_size (cv_snd x) ≤ cv_size x := by
        cases x <;> simp [cv_snd, cv_size] <;> omega
      cases x <;> simp [cv_map_snd, cv_size, cv_snd, ihy] <;> omega

/- HOL4: (∀v l. clos_to_bvl_get_src_names_sing_pre v l) ∧ ∀v l. clos_to_bvl_get_src_names_list_pre v l -/
theorem clos_to_bvl_get_src_names_sing_pre_thm :
    (∀ (v : closLang.exp) (l : spt mlstring), clos_to_bvl_get_src_names_sing_pre v l) ∧
      ∀ (v : List closLang.exp) (l : spt mlstring), clos_to_bvl_get_src_names_list_pre v l := by
  suffices h : ∀ k : Nat,
      (∀ x l, sizeOf x < k → clos_to_bvl_get_src_names_sing_pre x l) ∧
      ∀ x l, sizeOf x < k → clos_to_bvl_get_src_names_list_pre x l from
    ⟨fun x l => (h _).1 x l (Nat.lt_succ_self _),
     fun x l => (h _).2 x l (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x l hx
      apply clos_to_bvl_get_src_names_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
      all_goals apply Nat.lt_of_le_of_lt (closLang.Aux.sizeOf_map_snd _) <;> omega
    · intro x l hx
      apply clos_to_bvl_get_src_names_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega

/- HOL4: ∀n nargs k rest. clos_to_bvl_recc_Lets_pre n nargs k rest ⇔ k ≤ LENGTH nargs -/
theorem clos_to_bvl_recc_Lets_pre_thm (n : Nat) (nargs : List Nat) (k : Nat) (rest : bvl.exp) :
    clos_to_bvl_recc_Lets_pre n nargs k rest = (k ≤ LENGTH nargs) := by
  induction k generalizing nargs with
  | zero =>
      apply propext
      constructor
      · intro _
        simp
      · intro _
        apply clos_to_bvl_recc_Lets_pre.rule1 <;> simp
  | succ k ih =>
      apply propext
      constructor
      · intro hp
        cases hp with
        | rule1 =>
            rename_i h1 h2
            have hn : ¬ (k + 1) = 0 := by omega
            have hne := h1 hn k rfl
            have hrec := h2 hn k rfl
            have hk : k ≤ LENGTH (TL nargs) := (ih (nargs := TL nargs)).mp hrec
            cases nargs with
            | nil => simp at hne
            | cons a as => simp [TL, LENGTH] at hk ⊢; omega
      · intro hk
        apply clos_to_bvl_recc_Lets_pre.rule1
        · intro hz v hv
          cases nargs with
          | nil => simp at hk
          | cons a as => simp
        · intro hz v hv
          subst v
          apply (ih (nargs := TL nargs)).mpr
          cases nargs with
          | nil => simp at hk
          | cons a as => simp [TL, LENGTH] at hk ⊢; omega

/- HOL4: ∀nargs vs n1 fns_l c3. clos_to_bvl_build_recc_lets_pre nargs vs n1 fns_l c3 ⇔ nargs ≠ [] ∧ fns_l ≤ LENGTH nargs -/
theorem clos_to_bvl_build_recc_lets_pre_thm (nargs : List Nat) (vs : List Nat) (n1 : Nat) (fns_l : Nat) (c3 : bvl.exp) :
    clos_to_bvl_build_recc_lets_pre nargs vs n1 fns_l c3 = (¬nargs = [] ∧ fns_l ≤ LENGTH nargs) := by
  have hlen : ∀ l : List Nat, l ≠ [] → 1 + LENGTH (TL (REVERSE l)) = LENGTH l := by
    intro l hl
    cases l with
    | nil => contradiction
    | cons a as =>
      have h : LENGTH (TL (REVERSE (a :: as))) + 1 = LENGTH (REVERSE (a :: as)) := by
        cases hq : REVERSE (a :: as) with
        | nil => simp at hq
        | cons b bs => simp [TL, LENGTH]
      simp [LENGTH] at h ⊢
      omega
  apply propext
  constructor
  · intro h
    cases h with
    | rule1 hc =>
      have hn : ¬nargs = [] := by
        intro he
        subst nargs
        simp at hc
      constructor
      · exact hn
      · have heq := hlen nargs hn
        have hc' : fns_l ≤ 1 + LENGTH (TL (REVERSE nargs)) := hc.2
        omega
  · rintro ⟨hn, hf⟩
    apply clos_to_bvl_build_recc_lets_pre.rule1
    constructor
    · intro he
      apply hn
      have : REVERSE nargs = [] := he
      simpa using congrArg REVERSE this
    · have heq := hlen nargs hn
      omega

/- HOL4: (∀v n aux acc. clos_to_bvl_add_parts_pre v n aux acc) ∧ ∀v n aux acc. clos_to_bvl_add_parts_list_pre v n aux acc -/
theorem clos_to_bvl_add_parts_pre_thm :
    (∀ (v : const) (n : Nat) (aux : spt (List (const_part × Nat))) (acc : List const_part),
        clos_to_bvl_add_parts_pre v n aux acc) ∧
      ∀ (v : List const) (n : Nat) (aux : spt (List (const_part × Nat))) (acc : List const_part),
        clos_to_bvl_add_parts_list_pre v n aux acc := by
  suffices h : ∀ k : Nat,
      (∀ x n a b, sizeOf x < k → clos_to_bvl_add_parts_pre x n a b) ∧
      (∀ xs n a b, sizeOf xs < k → clos_to_bvl_add_parts_list_pre xs n a b) from
    ⟨fun x n a b => (h _).1 x n a b (Nat.lt_succ_self _),
     fun xs n a b => (h _).2 xs n a b (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro x n a b hx <;> constructor <;> intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: (∀max_app v aux. clos_to_bvl_compile_exp_sing_pre max_app v aux) ∧
  ∀max_app v aux. clos_to_bvl_compile_exp_list_pre max_app v aux -/
theorem clos_to_bvl_compile_exp_sing_pre_thm :
    (∀ (max_app : Nat) (v : closLang.exp) (aux : List (Nat × Nat × bvl.exp)),
        clos_to_bvl_compile_exp_sing_pre max_app v aux) ∧
      ∀ (max_app : Nat) (v : List closLang.exp) (aux : List (Nat × Nat × bvl.exp)),
        clos_to_bvl_compile_exp_list_pre max_app v aux := by
  have smaller (xs : List (Nat × closLang.exp)) :
      sizeOf (MAP Prod.snd xs) ≤ sizeOf xs := by
    induction xs with
    | nil => simp [MAP]
    | cons p ps ih =>
      cases p
      simp [MAP] at ih ⊢
      omega
  suffices h : ∀ k : Nat,
      (∀ m x a, sizeOf x < k → clos_to_bvl_compile_exp_sing_pre m x a) ∧
      (∀ m xs a, sizeOf xs < k → clos_to_bvl_compile_exp_list_pre m xs a) from
    ⟨fun m x a => (h _).1 m x a (Nat.lt_succ_self _),
     fun m xs a => (h _).2 m xs a (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro m x a hx <;> constructor <;> intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2 | simp [MAP, LENGTH]
    all_goals try apply Nat.lt_of_le_of_lt (smaller _)
    all_goals simp at hx ⊢ <;> omega

/- HOL4: ∀x y z r1 r2.
    cv_clos_to_bvl_code_split x y z = cv$Pair r1 r2 ∧ cv_size y ≠ 0 ∧ cv_size z ≠ 0 ⇒
    cv_size r1 < cv_size x + cv_size y + cv_size z ∧ cv_size r2 < cv_size x + cv_size y + cv_size z -/
theorem cv_clos_to_bvl_code_split_imp (x : cv) (y : cv) (z : cv) (r1 : cv) (r2 : cv) :
    cv_clos_to_bvl_code_split x y z = cv.Pair r1 r2 ∧ ¬cv_size y = 0 ∧ ¬cv_size z = 0 →
      cv_size r1 < cv_size x + cv_size y + cv_size z ∧ cv_size r2 < cv_size x + cv_size y + cv_size z := by
  rintro ⟨eq, hy, hz⟩
  induction x generalizing y z with
  | Num n =>
    rw [cv_clos_to_bvl_code_split] at eq
    simp [cv_if, cv_ispair, c2b] at eq
    obtain ⟨rfl, rfl⟩ := eq
    omega
  | Pair a b _ ih =>
    rw [cv_clos_to_bvl_code_split] at eq
    simp [cv_if, cv_ispair, c2b, cv_fst, cv_snd] at eq
    have h := ih (cv.Pair a z) y eq (by simp [cv_size]) hy
    simp only [cv_size] at h ⊢
    omega

/- HOL4: ∀v. clos_to_bvl_code_sort_pre v -/
theorem clos_to_bvl_code_sort_pre_thm {α : Type} (v : List (Nat × α)) : clos_to_bvl_code_sort_pre v := by
  suffices h : ∀ k : Nat, ∀ xs : List (Nat × α), xs.length < k → clos_to_bvl_code_sort_pre xs from
    h _ v (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro xs hx
    constructor <;> intro a as' ha b bs hb p hp ys zs he <;> subst xs as' p <;> apply ih
    all_goals
      have bound := clos_to_bvl.Aux.split_bound bs [a] [b]
      rw [he] at bound
      simp only [List.length_cons, List.length_nil] at hx bound
      omega

/- HOL4: ∀op x1 x2.
    SmartOp2 (op,x1,x2) =
    (let
       default = Op op [x1; x2]
     in
       if op = IntOp Add then
         (let
            default = Op (IntOp Add) [x1; x2]
          in
            case dest_simple x2 of
              NONE =>
                (case case_op_const x1 of
                   NONE => default
                 | SOME v5 =>
                   case case_op_const x2 of
                     NONE => default
                   | SOME (op2,x21,n22) =>
                     case v5 of
                       (op1,x11,n12) =>
                         if op1 = IntOp Add ∧ op2 = IntOp Add then mk_add_const (Op (IntOp Add) [x11; x21]) (n22 + n12)
                         else if op1 = IntOp Add ∧ op2 = IntOp Sub then
                           Op (IntOp Sub) [Op (IntOp Sub) [x11; x21]; Op (IntOp (Const (n22 + n12))) []]
                         else if op1 = IntOp Sub ∧ op2 = IntOp Add then
                           mk_add_const (Op (IntOp Sub) [x11; x21]) (n22 + n12)
                         else default)
            | SOME n2 =>
              case case_op_const x1 of
                NONE => (case dest_simple x1 of NONE => mk_add_const x1 n2 | SOME n1 => Op (IntOp (Const (n2 + n1))) [])
              | SOME (IntOp Add,x11,n12) => mk_add_const x11 (n2 + n12)
              | SOME (IntOp Sub,x11,n12) => Op (IntOp Sub) [x11; Op (IntOp (Const (n2 + n12))) []]
              | SOME (op,x11,n12) => default)
       else if op = IntOp Sub then
         (let
            default = Op (IntOp Sub) [x1; x2]
          in
            case dest_simple x2 of
              NONE =>
                (case case_op_const x1 of
                   NONE => default
                 | SOME v5 =>
                   case case_op_const x2 of
                     NONE => default
                   | SOME (op2,x21,n22) =>
                     case v5 of
                       (op1,x11,n12) =>
                         if op1 = IntOp Add ∧ op2 = IntOp Add then
                           Op (IntOp Add) [Op (IntOp Sub) [x11; x21]; Op (IntOp (Const (n22 − n12))) []]
                         else if op1 = IntOp Add ∧ op2 = IntOp Sub then
                           Op (IntOp Sub) [Op (IntOp Add) [x11; x21]; Op (IntOp (Const (n22 − n12))) []]
                         else if op1 = IntOp Sub ∧ op2 = IntOp Add then
                           mk_add_const (Op (IntOp Add) [x11; x21]) (n22 − n12)
                         else default)
            | SOME n2 =>
              case case_op_const x1 of
                NONE => (case dest_simple x1 of NONE => default | SOME n1 => Op (IntOp (Const (n2 − n1))) [])
              | SOME (IntOp Add,x11,n12) => Op (IntOp Sub) [x11; Op (IntOp (Const (n2 − n12))) []]
              | SOME (IntOp Sub,x11,n12) => mk_add_const x11 (n2 − n12)
              | SOME (op,x11,n12) => default)
       else if op = IntOp Mult then
         (let
            default = Op (IntOp Mult) [x1; x2]
          in
            case dest_simple x2 of
              NONE =>
                (case case_op_const x1 of
                   NONE => default
                 | SOME v5 =>
                   case case_op_const x2 of
                     NONE => default
                   | SOME (op2,x21,n22) =>
                     case v5 of
                       (op1,x11,n12) =>
                         if op1 = IntOp Mult ∧ op2 = IntOp Mult then
                           Op (IntOp Mult) [Op (IntOp (Const (n22 * n12))) []; Op (IntOp Mult) [x11; x21]]
                         else default)
            | SOME n2 =>
              case case_op_const x1 of
                NONE =>
                  (case dest_simple x1 of
                     NONE =>
                       if n2 = 1 then x1
                       else if n2 = -1 then
                         (let
                            default = Op (IntOp Sub) [x1; Op (IntOp (Const 0)) []]
                          in
                            case case_op_const x1 of
                              NONE => (case dest_simple x1 of NONE => default | SOME n1 => Op (IntOp (Const (-n1))) [])
                            | SOME (IntOp Add,x11,n12) => Op (IntOp Sub) [x11; Op (IntOp (Const (-n12))) []]
                            | SOME (IntOp Sub,x11,n12) => mk_add_const x11 (-n12)
                            | SOME (op,x11,n12) => default)
                       else default
                   | SOME n1 => Op (IntOp (Const (n2 * n1))) [])
              | SOME (IntOp Mult,x11,n12) => Op (IntOp Mult) [x11; Op (IntOp (Const (n2 * n12))) []]
              | SOME (op,x11,n12) => default)
       else if
         op = IntOp Div ∨ op = IntOp Mod ∨ op = IntOp Less ∨ op = IntOp LessEq ∨ op = IntOp Greater ∨
         op = IntOp GreaterEq
       then
         case dest_simple x1 of
           NONE => default
         | SOME x1 =>
           case dest_simple x2 of
             NONE => default
           | SOME x2 =>
             case op of
               Label v8 => default
             | FFI v9 => default
             | IntOp (Const v19) => default
             | IntOp Add => default
             | IntOp Sub => default
             | IntOp Mult => default
             | IntOp Div => if x1 = 0 then default else Op (IntOp (Const (x2 / x1))) []
             | IntOp Mod => if x1 = 0 then default else Op (IntOp (Const (x2 % x1))) []
             | IntOp Less => Bool (x2 < x1)
             | IntOp LessEq => Bool (x2 ≤ x1)
             | IntOp Greater => Bool (x2 > x1)
             | IntOp GreaterEq => Bool (x2 ≥ x1)
             | IntOp (IsSmallnum v20) => default
             | IntOp (Smallnum v21) => default
             | WordOp v11 => default
             | BlockOp v12 => default
             | GlobOp v13 => default
             | MemOp v14 => default
             | Install => default
             | ThunkOp v15 => default
       else if op = BlockOp Equal then
         case dest_simple x1 of
           NONE => (case dest_simple x2 of NONE => default | SOME v8 => Op (BlockOp (EqualConst (Int v8))) [x1])
         | SOME i => case dest_simple x2 of NONE => Op (BlockOp (EqualConst (Int i))) [x2] | SOME j => Bool (j = i)
       else if op = MemOp El then
         case dest_simple x1 of NONE => default | SOME i => if i < 0 then default else mk_elem_at x2 (Num i)
       else default) -/
theorem SmartOp2_eq (op : closLang.op) (x1 : bvl.exp) (x2 : bvl.exp) :
    SmartOp2 (op, x1, x2) =
      let default := Op op [x1, x2];
      if op = IntOp int_op.Add then
        let default := Op (IntOp int_op.Add) [x1, x2];
        match dest_simple x2 with
        | none =>
          (match case_op_const x1 with
          | none => default
          | some v5 =>
            match case_op_const x2 with
            | none => default
            | some v7 =>
              match v7 with
              | (op2, v11) =>
                match v11 with
                | (x21, n22) =>
                  match v5 with
                  | (op1, v19) =>
                    match v19 with
                    | (x11, n12) =>
                      if op1 = IntOp int_op.Add ∧ op2 = IntOp int_op.Add then
                        mk_add_const (Op (IntOp int_op.Add) [x11, x21]) (n22 + n12)
                      else
                        if op1 = IntOp int_op.Add ∧ op2 = IntOp int_op.Sub then
                          Op (IntOp int_op.Sub) [Op (IntOp int_op.Sub) [x11, x21], Op (IntOp (Const (n22 + n12))) []]
                        else
                          if op1 = IntOp int_op.Sub ∧ op2 = IntOp int_op.Add then
                            mk_add_const (Op (IntOp int_op.Sub) [x11, x21]) (n22 + n12)
                          else default)
        | some n2 =>
          match case_op_const x1 with
          | none =>
            (match dest_simple x1 with
            | none => mk_add_const x1 n2
            | some n1 => Op (IntOp (Const (n2 + n1))) [])
          | some v1 =>
            match v1 with
            | (op, v5) =>
              match v5 with
              | (x11, n12) =>
                if op = IntOp int_op.Add then mk_add_const x11 (n2 + n12)
                else
                  if op = IntOp int_op.Sub then Op (IntOp int_op.Sub) [x11, Op (IntOp (Const (n2 + n12))) []] else default
      else
        if op = IntOp int_op.Sub then
          let default := Op (IntOp int_op.Sub) [x1, x2];
          match dest_simple x2 with
          | none =>
            (match case_op_const x1 with
            | none => default
            | some v5 =>
              match case_op_const x2 with
              | none => default
              | some v7 =>
                match v7 with
                | (op2, v11) =>
                  match v11 with
                  | (x21, n22) =>
                    match v5 with
                    | (op1, v19) =>
                      match v19 with
                      | (x11, n12) =>
                        if op1 = IntOp int_op.Add ∧ op2 = IntOp int_op.Add then
                          Op (IntOp int_op.Add) [Op (IntOp int_op.Sub) [x11, x21], Op (IntOp (Const (n22 - n12))) []]
                        else
                          if op1 = IntOp int_op.Add ∧ op2 = IntOp int_op.Sub then
                            Op (IntOp int_op.Sub) [Op (IntOp int_op.Add) [x11, x21], Op (IntOp (Const (n22 - n12))) []]
                          else
                            if op1 = IntOp int_op.Sub ∧ op2 = IntOp int_op.Add then
                              mk_add_const (Op (IntOp int_op.Add) [x11, x21]) (n22 - n12)
                            else default)
          | some n2 =>
            match case_op_const x1 with
            | none =>
              (match dest_simple x1 with
              | none => default
              | some n1 => Op (IntOp (Const (n2 - n1))) [])
            | some v1 =>
              match v1 with
              | (op, v5) =>
                match v5 with
                | (x11, n12) =>
                  if op = IntOp int_op.Add then Op (IntOp int_op.Sub) [x11, Op (IntOp (Const (n2 - n12))) []]
                  else if op = IntOp int_op.Sub then mk_add_const x11 (n2 - n12) else default
        else
          if op = IntOp Mult then
            let default := Op (IntOp Mult) [x1, x2];
            match dest_simple x2 with
            | none =>
              (match case_op_const x1 with
              | none => default
              | some v5 =>
                match case_op_const x2 with
                | none => default
                | some v7 =>
                  match v7 with
                  | (op2, v11) =>
                    match v11 with
                    | (x21, n22) =>
                      match v5 with
                      | (op1, v19) =>
                        match v19 with
                        | (x11, n12) =>
                          if op1 = IntOp Mult ∧ op2 = IntOp Mult then
                            Op (IntOp Mult) [Op (IntOp (Const (n22 * n12))) [], Op (IntOp Mult) [x11, x21]]
                          else default)
            | some n2 =>
              match case_op_const x1 with
              | none =>
                (match dest_simple x1 with
                | none =>
                  (if n2 = int_of_num 1 then x1
                  else
                    if n2 = -int_of_num 1 then
                      let default := Op (IntOp int_op.Sub) [x1, Op (IntOp (Const (int_of_num 0))) []];
                      match case_op_const x1 with
                      | none =>
                        (match dest_simple x1 with
                        | none => default
                        | some n1 => Op (IntOp (Const (-n1))) [])
                      | some v1 =>
                        match v1 with
                        | (op, v5) =>
                          match v5 with
                          | (x11, n12) =>
                            if op = IntOp int_op.Add then Op (IntOp int_op.Sub) [x11, Op (IntOp (Const (-n12))) []]
                            else if op = IntOp int_op.Sub then mk_add_const x11 (-n12) else default
                    else default)
                | some n1 => Op (IntOp (Const (n2 * n1))) [])
              | some v1 =>
                match v1 with
                | (op, v5) =>
                  match v5 with
                  | (x11, n12) =>
                    if op = IntOp Mult then Op (IntOp Mult) [x11, Op (IntOp (Const (n2 * n12))) []] else default
          else
            if
                op = IntOp int_op.Div ∨
                  op = IntOp int_op.Mod ∨
                    op = IntOp closLang.Less ∨ op = IntOp LessEq ∨ op = IntOp closLang.Greater ∨ op = IntOp GreaterEq then
              match dest_simple x1 with
              | none => default
              | some x1 =>
                match dest_simple x2 with
                | none => default
                | some x2 =>
                  match op with
                  | .IntOp v10 =>
                    (match v10 with
                    | .Div => if x1 = int_of_num 0 then default else Op (IntOp (Const (int_div x2 x1))) []
                    | .Mod => if x1 = int_of_num 0 then default else Op (IntOp (Const (int_mod x2 x1))) []
                    | .Less => bvl.Bool (x2 < x1)
                    | .LessEq => bvl.Bool (x2 ≤ x1)
                    | .Greater => bvl.Bool (x2 > x1)
                    | .GreaterEq => bvl.Bool (x2 ≥ x1)
                    | _ => default)
                  | _ => default
            else
              if op = BlockOp closLang.Equal then
                match dest_simple x1 with
                | none =>
                  (match dest_simple x2 with
                  | none => default
                  | some v8 => Op (BlockOp (EqualConst (const_part.Int v8))) [x1])
                | some i =>
                  match dest_simple x2 with
                  | none => Op (BlockOp (EqualConst (const_part.Int i))) [x2]
                  | some j => bvl.Bool (j = i)
              else
                if op = MemOp El then
                  match dest_simple x1 with
                  | none => default
                  | some i => if i < int_of_num 0 then default else Op (BlockOp (ElemAt (Num i))) [x2]
                else default := by
  simpa using bvl_const.SmartOp2_pmatch op x1 x2

/- HOL4: (∀env v. bvl_const_compile_sing_pre env v) ∧ ∀env v. bvl_const_compile_list_pre env v -/
theorem bvl_const_compile_sing_pre_thm :
    (∀ (env : List (Option bvl.exp)) (v : bvl.exp), bvl_const_compile_sing_pre env v) ∧
      ∀ (env : List (Option bvl.exp)) (v : List bvl.exp), bvl_const_compile_list_pre env v := by
  suffices h : ∀ k : Nat,
      (∀ env x, sizeOf x < k → bvl_const_compile_sing_pre env x) ∧
      (∀ env xs, sizeOf xs < k → bvl_const_compile_list_pre env xs) from
    ⟨fun env x => (h _).1 env x (Nat.lt_succ_self _),
     fun env xs => (h _).2 env xs (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro env x hx <;> constructor <;> intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: (∀l n v. bvl_handle_compile_sing_pre l n v) ∧ ∀l n v. bvl_handle_compile_list_pre l n v -/
theorem bvl_handle_compile_sing_pre_thm :
    (∀ (l n : Nat) (v : bvl.exp), bvl_handle_compile_sing_pre l n v) ∧
      ∀ (l n : Nat) (v : List bvl.exp), bvl_handle_compile_list_pre l n v := by
  suffices h : ∀ k : Nat,
      (∀ l n x, sizeOf x < k → bvl_handle_compile_sing_pre l n x) ∧
      (∀ l n xs, sizeOf xs < k → bvl_handle_compile_list_pre l n xs) from
    ⟨fun l n x => (h _).1 l n x (Nat.lt_succ_self _),
     fun l n xs => (h _).2 l n xs (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro l n x hx <;> constructor <;> intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: (∀l d v. bvl_handle_handle_adj_vars_pre l d v) ∧ ∀l d v. bvl_handle_handle_adj_vars1_pre l d v -/
theorem bvl_handle_handle_adj_vars_pre_thm :
    (∀ (l d : Nat) (v : bvl.exp), bvl_handle_handle_adj_vars_pre l d v) ∧
      ∀ (l d : Nat) (v : List bvl.exp), bvl_handle_handle_adj_vars1_pre l d v := by
  suffices h : ∀ k : Nat,
      (∀ l d x, sizeOf x < k → bvl_handle_handle_adj_vars_pre l d x) ∧
      (∀ l d xs, sizeOf xs < k → bvl_handle_handle_adj_vars1_pre l d xs) from
    ⟨fun l d x => (h _).1 l d x (Nat.lt_succ_self _),
     fun l d xs => (h _).2 l d xs (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro l d x hx <;> constructor <;> intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: (∀v. bvl_handle_handle_simp_pre v) ∧ (∀v. bvl_handle_handle_simp_list_pre v) ∧
  ∀x1 x2 l. bvl_handle_make_handle_pre x1 x2 l -/
theorem bvl_handle_handle_simp_pre_thm :
    (∀ (v : bvl.exp), bvl_handle_handle_simp_pre v) ∧
      (∀ (v : List bvl.exp), bvl_handle_handle_simp_list_pre v) ∧
        ∀ (x1 x2 : bvl.exp) (l : Nat), bvl_handle_make_handle_pre x1 x2 l := by
  have if_shape {x a b c : bvl.exp}
      (e : bvl_handle.dest_handle_If x = some (.inl (a, b, c)) ∨
           bvl_handle.dest_handle_If x = some (.inr (a, b, c))) : x = .If a b c := by
    cases x <;> simp [bvl_handle.dest_handle_If] at e
    grind
  have let_shape {x y : bvl.exp} {xs : List bvl.exp}
      (e : bvl_handle.dest_handle_Let x = some (xs, y)) : x = .Let xs y := by
    cases x <;> simp [bvl_handle.dest_handle_Let] at e
    grind
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → bvl_handle_handle_simp_pre x) ∧
      (∀ xs, sizeOf xs < k → bvl_handle_handle_simp_list_pre xs) ∧
      (∀ x y l, sizeOf x + sizeOf y < k → bvl_handle_make_handle_pre x y l) from
    ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
     fun xs => (h _).2.1 xs (Nat.lt_succ_self _),
     fun x y l => (h _).2.2 x y l (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx <;> omega
    · intro xs hx
      constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1
      all_goals simp at hx <;> omega
    · intro x y l hx
      have pos (e : bvl.exp) : 0 < sizeOf e := by cases e <;> simp <;> omega
      have px := pos x
      have py := pos y
      constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals try omega
      all_goals
        first
        | have shape := if_shape (.inl (by assumption))
        | have shape := if_shape (.inr (by assumption))
        | have shape := let_shape (by assumption)
        rw [shape] at hx
        simp at hx
        omega

/- HOL4: ∀cut_size e acc. bvl_handle_compile_seqs_pre cut_size e acc -/
theorem bvl_handle_compile_seqs_pre_thm (cut_size : Nat) (e : bvl.exp) (acc : Option bvl.exp) :
    bvl_handle_compile_seqs_pre cut_size e acc := by
  have shape {x a b : bvl.exp} (h : bvl_handle.dest_Seq x = some (a, b)) :
      x = bvl.Let [a, b] (.Var 1) := by
    unfold bvl_handle.dest_Seq at h
    split at h <;> simp_all
  suffices p : ∀ k : Nat, ∀ x acc, sizeOf x < k → bvl_handle_compile_seqs_pre cut_size x acc from
    p _ e acc (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro x rest hx
    constructor <;> intros <;> subst_vars <;> apply ih
    all_goals
      have eq := shape (by assumption)
      rw [eq] at hx
      simp at hx
      omega

/- HOL4: (∀cs v. bvl_inline_tick_inline_sing_pre cs v) ∧ ∀cs v. bvl_inline_tick_inline_list_pre cs v -/
theorem bvl_inline_tick_inline_sing_pre_thm {α : Type} :
    (∀ (cs : spt (α × bvl.exp)) (v : bvl.exp), bvl_inline_tick_inline_sing_pre cs v) ∧
      ∀ (cs : spt (α × bvl.exp)) (v : List bvl.exp), bvl_inline_tick_inline_list_pre cs v := by
  suffices h : ∀ k : Nat,
      (∀ (cs : spt (α × bvl.exp)) x, sizeOf x < k → bvl_inline_tick_inline_sing_pre cs x) ∧
      (∀ (cs : spt (α × bvl.exp)) xs, sizeOf xs < k → bvl_inline_tick_inline_list_pre cs xs) from
    ⟨fun cs x => (h _).1 cs x (Nat.lt_succ_self _),
     fun cs xs => (h _).2 cs xs (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro cs x hx <;> constructor <;> intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: (∀n v. bvl_inline_is_small_sing_pre n v) ∧ ∀n v. bvl_inline_is_small_list_pre n v -/
theorem bvl_inline_is_small_sing_pre_thm :
    (∀ (n : Nat) (v : bvl.exp), bvl_inline_is_small_sing_pre n v) ∧
      ∀ (n : Nat) (v : List bvl.exp), bvl_inline_is_small_list_pre n v := by
  suffices h : ∀ k : Nat,
      (∀ n x, sizeOf x < k → bvl_inline_is_small_sing_pre n x) ∧
      (∀ n x, sizeOf x < k → bvl_inline_is_small_list_pre n x) by
    exact ⟨fun n x => (h _).1 n x (Nat.lt_succ_self _),
      fun n x => (h _).2 n x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    all_goals intro n x hx
    all_goals first | apply bvl_inline_is_small_sing_pre.rule1 | apply bvl_inline_is_small_list_pre.rule2
    all_goals intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: (∀n v. bvl_inline_is_rec_sing_pre n v) ∧ ∀n v. bvl_inline_is_rec_list_pre n v -/
theorem bvl_inline_is_rec_sing_pre_thm :
    (∀ (n : Nat) (v : bvl.exp), bvl_inline_is_rec_sing_pre n v) ∧
      ∀ (n : Nat) (v : List bvl.exp), bvl_inline_is_rec_list_pre n v := by
  suffices h : ∀ k : Nat,
      (∀ n x, sizeOf x < k → bvl_inline_is_rec_sing_pre n x) ∧
      (∀ n x, sizeOf x < k → bvl_inline_is_rec_list_pre n x) by
    exact ⟨fun n x => (h _).1 n x (Nat.lt_succ_self _),
      fun n x => (h _).2 n x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    all_goals intro n x hx
    all_goals first | apply bvl_inline_is_rec_sing_pre.rule1 | apply bvl_inline_is_rec_list_pre.rule2
    all_goals intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: ∀v limit cs aux. bvl_inline_tick_inline_all_pre limit cs v aux -/
theorem bvl_inline_tick_inline_all_pre_thm {α : Type} (v : List (Nat × Nat × bvl.exp × α)) (limit : Nat) (cs : spt (Nat × bvl.exp)) (aux : List (Nat × Nat × bvl.exp × α)) :
    bvl_inline_tick_inline_all_pre limit cs v aux := by
  induction v generalizing cs aux with
  | nil => apply bvl_inline_tick_inline_all_pre.rule1; simp
  | cons a v ih =>
    apply bvl_inline_tick_inline_all_pre.rule1
    intro b w eq
    cases eq
    intros
    apply ih

/- HOL4: (∀v. bvl_inline_let_op_one_pre v) ∧ ∀v. bvl_inline_let_op_list_pre v -/
theorem bvl_inline_let_op_one_pre_thm :
    (∀ (v : bvl.exp), bvl_inline_let_op_one_pre v) ∧ ∀ (v : List bvl.exp), bvl_inline_let_op_list_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → bvl_inline_let_op_one_pre x) ∧
      (∀ x, sizeOf x < k → bvl_inline_let_op_list_pre x) by
    exact ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
      fun x => (h _).2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    all_goals intro x hx
    all_goals first | apply bvl_inline_let_op_one_pre.rule1 | apply bvl_inline_let_op_list_pre.rule2
    all_goals intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: (∀v. bvl_inline_remove_ticks_sing_pre v) ∧ ∀v. bvl_inline_remove_ticks_list_pre v -/
theorem bvl_inline_remove_ticks_sing_pre_thm :
    (∀ (v : bvl.exp), bvl_inline_remove_ticks_sing_pre v) ∧ ∀ (v : List bvl.exp), bvl_inline_remove_ticks_list_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → bvl_inline_remove_ticks_sing_pre x) ∧
      (∀ x, sizeOf x < k → bvl_inline_remove_ticks_list_pre x) by
    exact ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
      fun x => (h _).2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    all_goals intro x hx
    all_goals first | apply bvl_inline_remove_ticks_sing_pre.rule1 | apply bvl_inline_remove_ticks_list_pre.rule2
    all_goals intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: term_ok_int ts expr ⇔
  case expr of
    Var i => if i < LENGTH ts then ts❲i❳ = Int else F
  | If v27 v28 v29 => F
  | Let v30 v31 => F
  | Raise v32 => F
  | Tick v33 => F
  | Call v34 v35 v36 v37 => F
  | Force v38 v39 => F
  | Op op xs =>
    if xs = [] ∧ is_const op then T else (case xs of [] => F | [x] => F | [x; y] => is_arith op ∧ term_ok_int ts x ∧ term_ok_int ts y | x::y::v10::v11 => F)
  | LetCall v42 v43 v44 v45 v46 => F
  | Return v47 => F -/
theorem term_ok_int_eq (ts : List v_ty) (expr : bvi.exp) :
    term_ok_int ts expr =
      match expr with
      | .Var i => if i < LENGTH ts then EL i ts = v_ty.Int else False
      | .Op op xs =>
        (if xs = [] ∧ is_const op then True
        else
          match xs with
          | [] => False
          | x :: v3 =>
            match v3 with
            | [] => False
            | y :: v7 =>
              match v7 with
              | [] => is_arith op ∧ term_ok_int ts x ∧ term_ok_int ts y
              | _ :: _ => False)
      | _ => False := by
  cases expr
  case Var i =>
    by_cases h : i < ts.length
    · have get : ts[i]? = some (EL i ts) := by
        induction i generalizing ts with
        | zero => cases ts <;> simp_all [EL, HD]
        | succ i ih =>
          cases ts with
          | nil => simp at h
          | cons a ts => simpa [EL, TL] using ih ts (by simpa using h)
      simp only [term_ok_int, get]
      simp [LENGTH, h]
    · simp [term_ok_int, LENGTH, h]
  case Op op xs =>
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [term_ok_int]
  all_goals simp [term_ok_int]

/- HOL4: ∀ts expr. bvi_tailrec_term_ok_int_pre ts expr -/
theorem bvi_tailrec_term_ok_int_pre_thm (ts : List v_ty) (expr : bvi.exp) :
    bvi_tailrec_term_ok_int_pre ts expr := by
  suffices h : ∀ k : Nat, ∀ e, sizeOf e < k → bvi_tailrec_term_ok_int_pre ts e from
    h _ expr (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro e he
    apply bvi_tailrec_term_ok_int_pre.rule1 <;> intros <;> subst_vars
    all_goals apply ih <;> simp at he <;> omega

/- HOL4: cv_bvi_tailrec_get_bin_args (cv$Pair t v) = cv$Pair x (cv$Pair y z) ⇒ cv_size y ≤ cv_size v ∧ cv_size z ≤ cv_size v -/
theorem cv_bvi_tailrec_get_bin_args_lemma (t : cv) (v : cv) (x : cv) (y : cv) (z : cv) :
    cv_bvi_tailrec_get_bin_args (cv.Pair t v) = cv.Pair x (cv.Pair y z) → cv_size y ≤ cv_size v ∧ cv_size z ≤ cv_size v := by
  have fst_le (u : cv) : cv_size (cv_fst u) ≤ cv_size u := by
    cases u <;> simp [cv_fst, cv_size] <;> omega
  have snd_le (u : cv) : cv_size (cv_snd u) ≤ cv_size u := by
    cases u <;> simp [cv_snd, cv_size] <;> omega
  intro h
  unfold cv_bvi_tailrec_get_bin_args cv_if at h
  repeat' split at h <;> try contradiction
  cases h
  exact ⟨Nat.le_trans (fst_le _) (snd_le v), Nat.le_trans (fst_le _) (Nat.le_trans (snd_le _) (snd_le v))⟩

/- HOL4: ∀ts list v. bvi_tailrec_term_ok_any_pre ts list v -/
theorem bvi_tailrec_term_ok_any_pre_thm (ts : List v_ty) (list : Prop) (v : bvi.exp) :
    bvi_tailrec_term_ok_any_pre ts list v := by
  have args {op : closLang.op} {xs : List bvi.exp} {x y : bvi.exp}
      (h : bvi_tailrec.get_bin_args (.Op op xs) = some (x, y)) : xs = [x, y] := by
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
      simp [bvi_tailrec.get_bin_args] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  suffices h : ∀ k : Nat, ∀ l e, sizeOf e < k → bvi_tailrec_term_ok_any_pre ts l e from
    h _ list v (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro l e he
    apply bvi_tailrec_term_ok_any_pre.rule1 <;> intros <;> subst_vars
    all_goals
      have := args (by symm; assumption)
      subst_vars
      apply ih
      simp at he
      omega

/- HOL4: (∀ts loc v. bvi_tailrec_scan_expr_sing_pre ts loc v) ∧ ∀ts loc v. bvi_tailrec_scan_expr_list_pre ts loc v -/
theorem bvi_tailrec_scan_expr_sing_pre_thm :
    (∀ (ts : List v_ty) (loc : Nat) (v : bvi.exp), bvi_tailrec_scan_expr_sing_pre ts loc v) ∧
      ∀ (ts : List v_ty) (loc : Nat) (v : List bvi.exp), bvi_tailrec_scan_expr_list_pre ts loc v := by
  suffices h : ∀ k : Nat,
      (∀ ts loc x, sizeOf x < k → bvi_tailrec_scan_expr_sing_pre ts loc x) ∧
      (∀ ts loc x, sizeOf x < k → bvi_tailrec_scan_expr_list_pre ts loc x) by
    exact ⟨fun ts loc x => (h _).1 ts loc x (Nat.lt_succ_self _),
      fun ts loc x => (h _).2 ts loc x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    all_goals intro ts loc x hx
    all_goals first | apply bvi_tailrec_scan_expr_sing_pre.rule1 | apply bvi_tailrec_scan_expr_list_pre.rule2
    all_goals intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: ∀loc next opr acc ts v. bvi_tailrec_rewrite_pre loc next opr acc ts v -/
theorem bvi_tailrec_rewrite_pre_thm (loc : Nat) (next : Nat) (opr : assoc_op) (acc : Nat) (ts : List v_ty) (v : bvi.exp) :
    bvi_tailrec_rewrite_pre loc next opr acc ts v := by
  suffices h : ∀ k : Nat, ∀ a t e, sizeOf e < k → bvi_tailrec_rewrite_pre loc next opr a t e from
    h _ acc ts v (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro a t e he
    apply bvi_tailrec_rewrite_pre.rule1 <;> intros <;> subst_vars
    all_goals apply ih <;> simp at he <;> omega

/- HOL4: (∀loc v. bvi_tailrec_has_rec_sing_pre loc v) ∧ ∀loc v. bvi_tailrec_has_rec_list_pre loc v -/
theorem bvi_tailrec_has_rec_sing_pre_thm :
    (∀ (loc : Nat) (v : bvi.exp), bvi_tailrec_has_rec_sing_pre loc v) ∧
      ∀ (loc : Nat) (v : List bvi.exp), bvi_tailrec_has_rec_list_pre loc v := by
  suffices h : ∀ k : Nat,
      (∀ loc x, sizeOf x < k → bvi_tailrec_has_rec_sing_pre loc x) ∧
      (∀ loc x, sizeOf x < k → bvi_tailrec_has_rec_list_pre loc x) by
    exact ⟨fun loc x => (h _).1 loc x (Nat.lt_succ_self _),
      fun loc x => (h _).2 loc x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    all_goals intro loc x hx
    all_goals first | apply bvi_tailrec_has_rec_sing_pre.rule1 | apply bvi_tailrec_has_rec_list_pre.rule2
    all_goals intros <;> subst_vars
    all_goals first | apply ih.1 | apply ih.2
    all_goals simp at hx <;> omega

/- HOL4: ∀next v. bvi_tailrec_compile_each_pre next v -/
theorem bvi_tailrec_compile_each_pre_thm (next : Nat) (v : List (Nat × Nat × bvi.exp × metadata)) :
    bvi_tailrec_compile_each_pre next v := by
  induction v generalizing next with
  | nil => constructor <;> intros <;> contradiction
  | cons x xs ih =>
    constructor <;> intro y ys he <;> cases he <;> intros <;> apply ih

/- HOL4: ∀g. cv_size (cv_LAST g) ≤ cv_size g -/
theorem cv_size_LAST (g : cv) : cv_size (cv_LAST g) ≤ cv_size g := by
  induction g with
  | Num n =>
    rw [cv_LAST]
    simp [cv_if, cv_ispair, c2b, cv_size]
  | Pair a b _ ih =>
    rw [cv_LAST]
    simp only [cv_if, cv_snd, cv_fst, cv_size]
    (repeat' split) <;> (try simp only [cv_size]) <;> omega

/- HOL4: ∀g. cv_size (cv_FRONT g) ≤ cv_size g -/
theorem cv_size_FRONT (g : cv) : cv_size (cv_FRONT g) ≤ cv_size g := by
  induction g with
  | Num n =>
    rw [cv_FRONT]
    simp [cv_if, cv_ispair, c2b, cv_size]
  | Pair a b _ ih =>
    rw [cv_FRONT]
    simp only [cv_if, cv_snd, cv_fst, cv_size]
    (repeat' split) <;> (try simp only [cv_size]) <;> omega

/- HOL4: (∀env d v. bvi_let_compile_sing_pre env d v) ∧ ∀env d v. bvi_let_compile_list_pre env d v -/
theorem bvi_let_compile_sing_pre_thm :
    (∀ (env : List Nat) (d : Nat) (v : bvi.exp), bvi_let_compile_sing_pre env d v) ∧
      ∀ (env : List Nat) (d : Nat) (v : List bvi.exp), bvi_let_compile_list_pre env d v := by
  suffices h : ∀ k : Nat,
      (∀ env d x, sizeOf x < k → bvi_let_compile_sing_pre env d x) ∧
      (∀ env d x, sizeOf x < k → bvi_let_compile_list_pre env d x) by
    exact ⟨fun env d x => (h _).1 env d x (Nat.lt_succ_self _),
      fun env d x => (h _).2 env d x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro env d x hx
      apply bvi_let_compile_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2 | simp_all [LENGTH]
      all_goals simp at hx <;> try omega
      all_goals
        rename_i args hn
        have hne : args ≠ [] := fun he => hn (by rw [he]; rfl)
        have hf := bvi_let.Aux.sizeOf_front_lt_exp args hne
        have hl := bvi_let.Aux.sizeOf_last_lt_exp args hne
        omega
    · intro env d x hx
      apply bvi_let_compile_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega

/- HOL4: ∀n e. bvi_inline_bvi_mk_tick_pre n e -/
theorem bvi_inline_bvi_mk_tick_pre_thm (n : Nat) (e : bvi.exp) : bvi_inline_bvi_mk_tick_pre n e := by
  induction n with
  | zero => exact bvi_inline_bvi_mk_tick_pre.rule1 _ _ (by simp)
  | succ n ih => apply bvi_inline_bvi_mk_tick_pre.rule1; simp; exact ih

/- HOL4: (∀cs v. bvi_inline_inline_exp_pre cs v) ∧ ∀cs v. bvi_inline_inline_exps_pre cs v -/
theorem bvi_inline_inline_exp_pre_thm :
    (∀ (cs : spt (Nat × bvi.exp)) (v : bvi.exp), bvi_inline_inline_exp_pre cs v) ∧
      ∀ (cs : spt (Nat × bvi.exp)) (v : List bvi.exp), bvi_inline_inline_exps_pre cs v := by
  suffices h : ∀ k : Nat,
      (∀ cs x, sizeOf x < k → bvi_inline_inline_exp_pre cs x) ∧
      (∀ cs x, sizeOf x < k → bvi_inline_inline_exps_pre cs x) by
    exact ⟨fun cs x => (h _).1 cs x (Nat.lt_succ_self _),
      fun cs x => (h _).2 cs x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro cs x hx
      apply bvi_inline_inline_exp_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega
    · intro cs x hx
      apply bvi_inline_inline_exps_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega

/- HOL4: (∀v. bvi_inline_remove_ticks_exp_pre v) ∧ ∀v. bvi_inline_remove_ticks_exps_pre v -/
theorem bvi_inline_remove_ticks_exp_pre_thm :
    (∀ (v : bvi.exp), bvi_inline_remove_ticks_exp_pre v) ∧ ∀ (v : List bvi.exp), bvi_inline_remove_ticks_exps_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → bvi_inline_remove_ticks_exp_pre x) ∧
      (∀ x, sizeOf x < k → bvi_inline_remove_ticks_exps_pre x) by
    exact ⟨fun x => (h _).1 x (Nat.lt_succ_self _),
      fun x => (h _).2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro x hx
      apply bvi_inline_remove_ticks_exp_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega
    · intro x hx
      apply bvi_inline_remove_ticks_exps_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega

/- HOL4: (∀n loc tag v. bvi_tmc_bvi_to_cb_aux_sing_pre n loc tag v) ∧ ∀n loc tag v. bvi_tmc_bvi_to_cb_aux_pre n loc tag v -/
theorem bvi_tmc_bvi_to_cb_aux_pre_thm :
    (∀ (n loc tag : Nat) (v : bvi.exp), bvi_tmc_bvi_to_cb_aux_sing_pre n loc tag v) ∧
      ∀ (n loc tag : Nat) (v : List bvi.exp), bvi_tmc_bvi_to_cb_aux_pre n loc tag v := by
  suffices h : ∀ k : Nat,
      (∀ n loc tag x, sizeOf x < k → bvi_tmc_bvi_to_cb_aux_sing_pre n loc tag x) ∧
      (∀ n loc tag x, sizeOf x < k → bvi_tmc_bvi_to_cb_aux_pre n loc tag x) by
    exact ⟨fun n loc tag x => (h _).1 n loc tag x (Nat.lt_succ_self _),
      fun n loc tag x => (h _).2 n loc tag x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro n loc tag x hx
      apply bvi_tmc_bvi_to_cb_aux_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega
    · intro n loc tag x hx
      apply bvi_tmc_bvi_to_cb_aux_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx ⊢ <;> omega

/- HOL4: (∀xs v. bvi_tmc_subst_pre xs v) ∧ ∀xs v. bvi_tmc_substs_pre xs v -/
theorem bvi_tmc_subst_pre_thm :
    (∀ (xs : List bvi.exp) (v : bvi.exp), bvi_tmc_subst_pre xs v) ∧ ∀ (xs v : List bvi.exp), bvi_tmc_substs_pre xs v := by
  suffices h : ∀ k : Nat,
      (∀ xs x, sizeOf x < k → bvi_tmc_subst_pre xs x) ∧
      (∀ xs x, sizeOf x < k → bvi_tmc_substs_pre xs x) by
    exact ⟨fun xs x => (h _).1 xs x (Nat.lt_succ_self _),
      fun xs x => (h _).2 xs x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro xs x hx
      apply bvi_tmc_subst_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega
    · intro xs x hx
      apply bvi_tmc_substs_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega

/- HOL4: ∀next v. bvi_tmc_compile_each_pre next v -/
theorem bvi_tmc_compile_each_pre_thm (next : Nat) (v : List (Nat × Nat × bvi.exp × metadata)) :
    bvi_tmc_compile_each_pre next v := by
  induction v generalizing next with
  | nil => constructor <;> intros <;> contradiction
  | cons x xs ih =>
    constructor <;> intro y ys he <;> cases he <;> intros <;> apply ih

/- HOL4: cv_bvl_to_bvi_destLet (cv_fst z) = cv$Pair x1 x2 ⇒ cv_size x1 ≤ cv_size z ∧ cv_size x2 ≤ cv_size z -/
theorem destLet_lemma (z : cv) (x1 : cv) (x2 : cv) :
    cv_bvl_to_bvi_destLet (cv_fst z) = cv.Pair x1 x2 → cv_size x1 ≤ cv_size z ∧ cv_size x2 ≤ cv_size z := by
  intro h
  cases z with
  | Num n =>
    simp [cv_fst, cv_bvl_to_bvi_destLet, cv_if, cv_lt, cv_ispair, c2b] at h
  | Pair a b =>
    have ha := HOL.Aux.cv_size_fst_snd a
    have hs := HOL.Aux.cv_size_fst_snd (cv_snd a)
    change cv_bvl_to_bvi_destLet a = cv.Pair x1 x2 at h
    unfold cv_bvl_to_bvi_destLet cv_if at h
    (repeat' split at h) <;> cases h <;> simp only [cv_size] <;> omega

/- HOL4: cv_bvl_to_bvi_destLet (cv_snd z) = cv$Pair x1 x2 ⇒ cv_size x1 ≤ cv_size z ∧ cv_size x2 ≤ cv_size z -/
theorem destLet_lemma2 (z : cv) (x1 : cv) (x2 : cv) :
    cv_bvl_to_bvi_destLet (cv_snd z) = cv.Pair x1 x2 → cv_size x1 ≤ cv_size z ∧ cv_size x2 ≤ cv_size z := by
  cases z with
  | Num n => exact destLet_lemma (cv.Num n) x1 x2
  | Pair a b =>
    simpa only [cv_fst, cv_snd, cv_size, Nat.add_comm (cv_size b) (cv_size a)] using
      destLet_lemma (cv.Pair b a) x1 x2

/- HOL4: (∀n v. bvl_to_bvi_compile_exps_sing_pre n v) ∧ ∀n v. bvl_to_bvi_compile_exps_list_pre n v -/
theorem bvl_to_bvi_compile_exps_sing_pre_thm :
    (∀ (n : Nat) (v : bvl.exp), bvl_to_bvi_compile_exps_sing_pre n v) ∧
      ∀ (n : Nat) (v : List bvl.exp), bvl_to_bvi_compile_exps_list_pre n v := by
  have smaller {e : bvl.exp} {xs : List bvl.exp} {body : bvl.exp}
      (he : bvl_to_bvi.destLet e = (xs, body)) :
      sizeOf xs ≤ sizeOf e ∧ sizeOf body ≤ sizeOf e := by
    cases e <;> simp only [bvl_to_bvi.destLet] at he <;> cases he <;> simp <;> omega
  suffices h : ∀ k : Nat,
      (∀ n x, sizeOf x < k → bvl_to_bvi_compile_exps_sing_pre n x) ∧
      (∀ n x, sizeOf x < k → bvl_to_bvi_compile_exps_list_pre n x) by
    exact ⟨fun n x => (h _).1 n x (Nat.lt_succ_self _),
      fun n x => (h _).2 n x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro n x hx
      apply bvl_to_bvi_compile_exps_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> try omega
      all_goals
        have := smaller (by assumption)
        omega
    · intro n x hx
      apply bvl_to_bvi_compile_exps_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx <;> omega

/- HOL4: (∀v. bvl_to_bvi_global_count_sing_pre v) ∧ ∀v. bvl_to_bvi_global_count_list_pre v -/
theorem bvl_to_bvi_global_count_sing_pre_thm :
    (∀ (v : bvl.exp), bvl_to_bvi_global_count_sing_pre v) ∧ ∀ (v : List bvl.exp), bvl_to_bvi_global_count_list_pre v := by
  suffices h : ∀ k : Nat,
      (∀ x, sizeOf x < k → bvl_to_bvi_global_count_sing_pre x) ∧
      (∀ xs, sizeOf xs < k → bvl_to_bvi_global_count_list_pre xs) from
    ⟨fun x => (h _).1 x (Nat.lt_succ_self _), fun xs => (h _).2 xs (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro x hx
    · apply bvl_to_bvi_global_count_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx; omega
    · apply bvl_to_bvi_global_count_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx; omega

/- HOL4: num_size n = num_size_acc n 0 -/
theorem num_size_eq_acc (n : Nat) : num_size n = num_size_acc n 0 := by
  have h : ∀ n acc, num_size n + acc = num_size_acc n acc := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro acc
      by_cases hn : n < 2 ^ 32
      · simp [data_space.num_size, num_size_acc, hn]; omega
      · rw [data_space.num_size, num_size_acc]
        simp only [dif_neg hn, if_neg hn]
        have hh' := ih (n / 2 ^ 32)
          (Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_not_gt hn)) (by decide)) (acc + 1)
        calc
          1 + num_size (n / 2 ^ 32) + acc = num_size (n / 2 ^ 32) + (acc + 1) := by omega
          _ = num_size_acc (n / 2 ^ 32) (acc + 1) := hh'
  simpa using h n 0

/- HOL4: ∀v live. data_live_compile_pre v live -/
theorem data_live_compile_pre_thm (v : prog) (live : spt Unit) : data_live_compile_pre v live := by
  suffices h : ∀ k : Nat, ∀ x : prog, sizeOf x < k → ∀ s, data_live_compile_pre x s from
    h _ v (Nat.lt_succ_self _) live
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx s
    apply data_live_compile_pre.rule1 <;> intros <;> subst_vars <;> apply ih
    all_goals simp at hx; omega

/- HOL4: (∀n env tail live v. bvi_to_data_compile_sing_pre n env tail live v) ∧ ∀n env live v. bvi_to_data_compile_list_pre n env live v -/
theorem bvi_to_data_compile_sing_pre_thm :
    (∀ (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (v : bvi.exp),
        bvi_to_data_compile_sing_pre n env tail live v) ∧
      ∀ (n : Nat) (env live : List Nat) (v : List bvi.exp), bvi_to_data_compile_list_pre n env live v := by
  suffices h : ∀ k : Nat,
      (∀ n e t l x, sizeOf x < k → bvi_to_data_compile_sing_pre n e t l x) ∧
      (∀ n e l xs, sizeOf xs < k → bvi_to_data_compile_list_pre n e l xs) from
    ⟨fun n e t l x => (h _).1 n e t l x (Nat.lt_succ_self _),
      fun n e l xs => (h _).2 n e l xs (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro n e t l x hx
      apply bvi_to_data_compile_sing_pre.rule1 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx; omega
    · intro n e l xs hx
      apply bvi_to_data_compile_list_pre.rule2 <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hx; omega

/- HOL4: FST (compile n env t l [x]) = FST (compile_sing n env t l x) -/
theorem bvi_to_data_compile_sing (n : Nat) (env : List Nat) (t : Prop) (l : List Nat) (x : bvi.exp) :
    Prod.fst (bvi_to_data.compile n env t l [x]) = Prod.fst (compile_sing n env t l x) := by
  have h :
      (∀ a e b s y, bvi_to_data.compile a e b s [y] =
        let (p, v, m) := compile_sing a e b s y
        (p, [v], m)) ∧
      (∀ a e s ys, bvi_to_data.compile a e False s ys = bvi_to_data.compile_list a e s ys) := by
    apply bvi_to_data.compile_sing.mutual_induct
    case case16 =>
      intro a e s y ys p v m hp he ih
      cases ys <;> simp_all [NULL, bvi_to_data.compile_list]
    case case17 =>
      intro a e s y ys p v m hp he q vs r hq ih it
      cases ys <;> simp_all [NULL, bvi_to_data.compile_list, bvi_to_data.compile, HD]
    all_goals
      intros
      simp_all +zetaDelta [bvi_to_data.compile, compile_sing, bvi_to_data.compile_list, HD]
  rw [h.1]

/- HOL4: ∀n. jsonLang_num_to_hex_digit_pre n -/
theorem jsonLang_num_to_hex_digit_pre_thm (n : Nat) : jsonLang_num_to_hex_digit_pre n := by
  apply jsonLang_num_to_hex_digit_pre.rule1
  constructor <;> omega

/- HOL4: ∀n. presLang_num_to_hex_pre n -/
theorem presLang_num_to_hex_pre_thm (n : Nat) : presLang_num_to_hex_pre n := by
  apply presLang_num_to_hex_pre.rule1
  intro h
  apply presLang_num_to_hex_pre_thm

/- HOL4: (∀c. presLang_exp_to_display_pre c) ∧ (∀v. presLang_exp_to_display_list_pre v) ∧
  (∀v. presLang_pat_exp_to_display_list_pre v) ∧ ∀v. presLang_fun_to_display_list_pre v -/
theorem presLang_exp_to_display_pre_thm :
    (∀ (c : ast.exp), presLang_exp_to_display_pre c) ∧
      (∀ (v : List ast.exp), presLang_exp_to_display_list_pre v) ∧
        (∀ (v : List (ast.pat × ast.exp)), presLang_pat_exp_to_display_list_pre v) ∧
          ∀ (v : List (mlstring × mlstring × ast.exp)), presLang_fun_to_display_list_pre v := by
  suffices hs : ∀ k : Nat,
      (∀ x, sizeOf x < k → presLang_exp_to_display_pre x) ∧
      (∀ x, sizeOf x < k → presLang_exp_to_display_list_pre x) ∧
      (∀ x, sizeOf x < k → presLang_pat_exp_to_display_list_pre x) ∧
      (∀ x, sizeOf x < k → presLang_fun_to_display_list_pre x) from
    ⟨fun x => (hs _).1 x (Nat.lt_succ_self _),
      fun x => (hs _).2.1 x (Nat.lt_succ_self _),
      fun x => (hs _).2.2.1 x (Nat.lt_succ_self _),
      fun x => (hs _).2.2.2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      intro x hx
      constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2.1 | apply ih.2.2.2
      all_goals simp at hx; omega

/- HOL4: (∀v. presLang_flat_to_display_pre v) ∧ (∀v. presLang_flat_to_display_list_pre v) ∧
  (∀v. presLang_pat_flat_to_display_list_pre v) ∧ ∀v. presLang_fun_flat_to_display_list_pre v -/
theorem presLang_flat_to_display_pre_thm :
    (∀ (v : flatLang.exp), presLang_flat_to_display_pre v) ∧
      (∀ (v : List flatLang.exp), presLang_flat_to_display_list_pre v) ∧
        (∀ (v : List (flatLang.pat × flatLang.exp)), presLang_pat_flat_to_display_list_pre v) ∧
          ∀ (v : List (mlstring × mlstring × flatLang.exp)), presLang_fun_flat_to_display_list_pre v := by
  suffices hs : ∀ k : Nat,
      (∀ x, sizeOf x < k → presLang_flat_to_display_pre x) ∧
      (∀ x, sizeOf x < k → presLang_flat_to_display_list_pre x) ∧
      (∀ x, sizeOf x < k → presLang_pat_flat_to_display_list_pre x) ∧
      (∀ x, sizeOf x < k → presLang_fun_flat_to_display_list_pre x) from
    ⟨fun x => (hs _).1 x (Nat.lt_succ_self _),
      fun x => (hs _).2.1 x (Nat.lt_succ_self _),
      fun x => (hs _).2.2.1 x (Nat.lt_succ_self _),
      fun x => (hs _).2.2.2 x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      intro x hx
      constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2.1 | apply ih.2.2.2
      all_goals simp at hx; omega

/- HOL4: ∀n. presLang_num_to_varn_aux_pre n -/
theorem presLang_num_to_varn_aux_pre_thm (n : Nat) : presLang_num_to_varn_aux_pre n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · omega
    · intro hn
      apply ih
      omega
    · omega

/- HOL4: ∀ls n. presLang_num_to_varn_list_pre ls n -/
theorem presLang_num_to_varn_list_pre_thm (ls : Nat) (n : Nat) : presLang_num_to_varn_list_pre ls n := by
  induction n with
  | zero => constructor; simp
  | succ n ih =>
    constructor
    intro _
    exact ih

/- HOL4: (∀ns h v. presLang_clos_to_display_pre ns h v) ∧ (∀ns h v. presLang_clos_to_display_list_pre ns h v) ∧
  (∀ns h i v. presLang_clos_to_display_lets_pre ns h i v) ∧
  ∀ns h i len v. presLang_clos_to_display_letrecs_pre ns h i len v -/
theorem presLang_clos_to_display_pre_thm :
    (∀ (ns : spt mlstring) (h : Nat) (v : closLang.exp), presLang_clos_to_display_pre ns h v) ∧
      (∀ (ns : spt mlstring) (h : Nat) (v : List closLang.exp), presLang_clos_to_display_list_pre ns h v) ∧
        (∀ (ns : spt mlstring) (h i : Nat) (v : List closLang.exp), presLang_clos_to_display_lets_pre ns h i v) ∧
          ∀ (ns : spt mlstring) (h i len : Nat) (v : List (Nat × closLang.exp)),
            presLang_clos_to_display_letrecs_pre ns h i len v := by
  suffices hs : ∀ k : Nat,
      (∀ ns h x, sizeOf x < k → presLang_clos_to_display_pre ns h x) ∧
      (∀ ns h x, sizeOf x < k → presLang_clos_to_display_list_pre ns h x) ∧
      (∀ ns h i x, sizeOf x < k → presLang_clos_to_display_lets_pre ns h i x) ∧
      (∀ ns h i len x, sizeOf x < k → presLang_clos_to_display_letrecs_pre ns h i len x) from
    ⟨fun ns h x => (hs _).1 ns h x (Nat.lt_succ_self _),
      fun ns h x => (hs _).2.1 ns h x (Nat.lt_succ_self _),
      fun ns h i x => (hs _).2.2.1 ns h i x (Nat.lt_succ_self _),
      fun ns h i len x => (hs _).2.2.2 ns h i len x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      intros
      rename_i hx
      constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2.1 | apply ih.2.2.2
      all_goals simp at hx; omega

/- HOL4: (∀ns h v. presLang_bvl_to_display_pre ns h v) ∧ (∀ns h v. presLang_bvl_to_display_list_pre ns h v) ∧
  ∀ns h i v. presLang_bvl_to_display_lets_pre ns h i v -/
theorem presLang_bvl_to_display_pre_thm :
    (∀ (ns : spt mlstring) (h : Nat) (v : bvl.exp), presLang_bvl_to_display_pre ns h v) ∧
      (∀ (ns : spt mlstring) (h : Nat) (v : List bvl.exp), presLang_bvl_to_display_list_pre ns h v) ∧
        ∀ (ns : spt mlstring) (h i : Nat) (v : List bvl.exp), presLang_bvl_to_display_lets_pre ns h i v := by
  suffices hs : ∀ k : Nat,
      (∀ ns h x, sizeOf x < k → presLang_bvl_to_display_pre ns h x) ∧
      (∀ ns h x, sizeOf x < k → presLang_bvl_to_display_list_pre ns h x) ∧
      (∀ ns h i x, sizeOf x < k → presLang_bvl_to_display_lets_pre ns h i x) from
    ⟨fun ns h x => (hs _).1 ns h x (Nat.lt_succ_self _),
      fun ns h x => (hs _).2.1 ns h x (Nat.lt_succ_self _),
      fun ns h i x => (hs _).2.2 ns h i x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intros
      rename_i hx
      constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx; omega

/- HOL4: (∀ns h v. presLang_bvi_to_display_pre ns h v) ∧ (∀ns h v. presLang_bvi_to_display_list_pre ns h v) ∧
  ∀ns h i v. presLang_bvi_to_display_lets_pre ns h i v -/
theorem presLang_bvi_to_display_pre_thm :
    (∀ (ns : spt mlstring) (h : Nat) (v : bvi.exp), presLang_bvi_to_display_pre ns h v) ∧
      (∀ (ns : spt mlstring) (h : Nat) (v : List bvi.exp), presLang_bvi_to_display_list_pre ns h v) ∧
        ∀ (ns : spt mlstring) (h i : Nat) (v : List bvi.exp), presLang_bvi_to_display_lets_pre ns h i v := by
  suffices hs : ∀ k : Nat,
      (∀ ns h x, sizeOf x < k → presLang_bvi_to_display_pre ns h x) ∧
      (∀ ns h x, sizeOf x < k → presLang_bvi_to_display_list_pre ns h x) ∧
      (∀ ns h i x, sizeOf x < k → presLang_bvi_to_display_lets_pre ns h i x) from
    ⟨fun ns h x => (hs _).1 ns h x (Nat.lt_succ_self _),
      fun ns h x => (hs _).2.1 ns h x (Nat.lt_succ_self _),
      fun ns h i x => (hs _).2.2 ns h i x (Nat.lt_succ_self _)⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    all_goals
      intros
      rename_i hx
      constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hx; omega

end to_data_cv
