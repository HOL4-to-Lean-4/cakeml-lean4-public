import CakeML.Basis.Pure.BasisCv
import CakeML.Compiler.Backend.Export
import CakeML.Compiler.Backend.Serialiser.BackendEncDec
import CakeML.Aux.M16PartI.Induction
import CakeML.Aux.M16PartI.Colour

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_cv
open HOL
open asm (addr asm binop cmp inst memop reg_imm)
open ast (Assert Con Dlocal Dmod Fun Ident Lannot Lit Log Mat Open Tannot ast_t dec locs lop pat shape_assert shift)
open backend_common (metadata tra)
open backend_enc_dec (backend_common_tra_enc' closLang_exp_enc' closLang_op_enc' mlstring_enc')
open balanced_map (Bin balanced_map)
open basis_cv (mlint_toChar_pre)
open bvi (LetCall Return)
open closLang (ConstCons ConstInt ConstStr ConstWord64 Fn const)
open clos_known (Clos ClosNoInline Impossible Other Tuple val_approx)
open data_to_word (adjust_var compile_part config)
open evaluate_dec (check_cons_dec check_cons_dec_list)
open ffi (SharedMem ffiname shmem_op)
open labLang (Asm Asmi LabAsm Label Section ShareMem asm_or_shmem asm_with_lab line sec)
open lab_to_target (get_memop_info lines_upd_lab_len shmem_info_num)
open misc (SmartAppend app_list)
open mllist (sort)
open mlstring (mlstring)
open num_tree_enc_dec (int_enc' list_enc' num_enc' num_tree option_enc' word64_enc')
open reg_alloc (Branch check_clash_tree check_col check_partial_col clash_tree)
open semanticPrimitives (do_con_check stamp)
open wordLang (Load Loop MustTerminate Shift every_name every_stack_var max_var_exp)
open word_alloc (apply_colour apply_colour_exp apply_colour_imm apply_colour_inst apply_nummap_key apply_nummaps_key big_union get_live_exp get_reads_exp ssa_cc_trans_exp total_colour)
open word_copy (copy_prop_prog copy_state empty_eq lookup_eq lookup_eq_imm)
open word_cse (listCmp)
open word_inst (flatten_exp pull_exp)
open word_simp (const_fp_exp push_out_if_aux)

inductive con_check where
  | ConCheck (_ : «namespace».id mlstring mlstring) (_ : Nat)
  | OpenCheck (_ : List mlstring) (_ : List con_check)
  deriving Inhabited

/- HOL4: (∀p e. collect_conses p (Raise e) = collect_conses p e) ∧
  (∀pes p e. collect_conses p (Handle e pes) = collect_conses_list2 (collect_conses p e) pes) ∧
  (∀pes p e. collect_conses p (Mat e pes) = collect_conses_list2 (collect_conses p e) pes) ∧
  (∀p l. collect_conses p (Lit l) = p) ∧
  (∀p es cn.
     collect_conses p (Con cn es) =
     case cn of
       NONE => collect_conses_list p es
     | SOME c => (let x = ConCheck c (LENGTH es) in collect_conses_list (if MEM x p then p else (x::p)) es)) ∧
  (∀v p. collect_conses p (Var v) = p) ∧ (∀x p e. collect_conses p (Fun x e) = collect_conses p e) ∧
  (∀p op es. collect_conses p (App op es) = collect_conses_list p es) ∧
  (∀p lop e2 e1. collect_conses p (Log lop e1 e2) = collect_conses (collect_conses p e2) e1) ∧
  (∀p e3 e2 e1. collect_conses p (If e1 e2 e3) = collect_conses (collect_conses (collect_conses p e3) e2) e1) ∧
  (∀x p e2 e1. collect_conses p (Let x e1 e2) = collect_conses (collect_conses p e2) e1) ∧
  (∀p e a. collect_conses p (Tannot e a) = collect_conses p e) ∧
  (∀p e a. collect_conses p (Lannot e a) = collect_conses p e) ∧
  (∀sa p e. collect_conses p (Assert e sa) = collect_conses p e) ∧
  (∀path p e. collect_conses p (Open path e) = OpenCheck path (collect_conses [] e)::p) ∧
  (∀p funs e. collect_conses p (Letrec funs e) = collect_conses_list3 (collect_conses p e) funs) ∧
  (∀p. collect_conses_list p [] = p) ∧
  (∀p es e. collect_conses_list p (e::es) = collect_conses_list (collect_conses p e) es) ∧
  (∀p. collect_conses_list2 p [] = p) ∧
  (∀v p es e. collect_conses_list2 p ((v,e)::es) = collect_conses_list2 (collect_conses p e) es) ∧
  (∀p. collect_conses_list3 p [] = p) ∧
  ∀x v p es e. collect_conses_list3 p ((v,x,e)::es) = collect_conses_list3 (collect_conses p e) es -/
mutual
def collect_conses : List con_check → ast.exp → List con_check
  | p, ast.Raise e => collect_conses p e
  | p, ast.Handle e pes => collect_conses_list2 (collect_conses p e) pes
  | p, Mat e pes => collect_conses_list2 (collect_conses p e) pes
  | p, Lit l => p
  | p, Con cn es =>
    match cn with
    | none => collect_conses_list p es
    | some c =>
      let x := con_check.ConCheck c (LENGTH es);
      collect_conses_list (if MEM x p then p else x :: p) es
  | p, Ident v => p
  | p, Fun x e => collect_conses p e
  | p, ast.App op es => collect_conses_list p es
  | p, Log lop e1 e2 => collect_conses (collect_conses p e2) e1
  | p, ast.If e1 e2 e3 => collect_conses (collect_conses (collect_conses p e3) e2) e1
  | p, ast.Let x e1 e2 => collect_conses (collect_conses p e2) e1
  | p, Tannot e a => collect_conses p e
  | p, Lannot e a => collect_conses p e
  | p, Assert e sa => collect_conses p e
  | p, Open path e => con_check.OpenCheck path (collect_conses [] e) :: p
  | p, ast.Letrec funs e => collect_conses_list3 (collect_conses p e) funs
def collect_conses_list : List con_check → List ast.exp → List con_check
  | p, [] => p
  | p, e :: es => collect_conses_list (collect_conses p e) es
def collect_conses_list2 : List con_check → List (pat × ast.exp) → List con_check
  | p, [] => p
  | p, (v, e) :: es => collect_conses_list2 (collect_conses p e) es
def collect_conses_list3 : List con_check → List (mlstring × mlstring × ast.exp) → List con_check
  | p, [] => p
  | p, (v, x, e) :: es => collect_conses_list3 (collect_conses p e) es
end

/- HOL4: (∀p v.
     (∀v0. v = Raise v0 ⇒ collect_conses_pre p v0) ∧
     (∀v0 v1. v = Handle v0 v1 ⇒ collect_conses_pre p v0 ∧ collect_conses_list2_pre (collect_conses p v0) v1) ∧
     (∀v0 v1.
        v = Con v0 v1 ⇒
        (v0 = NONE ⇒ collect_conses_list_pre p v1) ∧
        ∀v0'.
          v0 = SOME v0' ⇒ ∀v. v = ConCheck v0' (LENGTH v1) ⇒ collect_conses_list_pre (if MEM v p then p else (v::p)) v1) ∧
     (∀v0 v1. v = Fun v0 v1 ⇒ collect_conses_pre p v1) ∧ (∀v0 v1. v = App v0 v1 ⇒ collect_conses_list_pre p v1) ∧
     (∀v0 v1 v2. v = Log v0 v1 v2 ⇒ collect_conses_pre p v2 ∧ collect_conses_pre (collect_conses p v2) v1) ∧
     (∀v0 v1 v2.
        v = If v0 v1 v2 ⇒
        (collect_conses_pre p v2 ∧ collect_conses_pre (collect_conses p v2) v1) ∧
        collect_conses_pre (collect_conses (collect_conses p v2) v1) v0) ∧
     (∀v0 v1. v = Mat v0 v1 ⇒ collect_conses_pre p v0 ∧ collect_conses_list2_pre (collect_conses p v0) v1) ∧
     (∀v0 v1 v2. v = Let v0 v1 v2 ⇒ collect_conses_pre p v2 ∧ collect_conses_pre (collect_conses p v2) v1) ∧
     (∀v0 v1. v = Letrec v0 v1 ⇒ collect_conses_pre p v1 ∧ collect_conses_list3_pre (collect_conses p v1) v0) ∧
     (∀v0 v1. v = Tannot v0 v1 ⇒ collect_conses_pre p v0) ∧ (∀v0 v1. v = Lannot v0 v1 ⇒ collect_conses_pre p v0) ∧
     (∀v0 v1. v = Open v0 v1 ⇒ collect_conses_pre [] v1) ∧ (∀v0 v1. v = Assert v0 v1 ⇒ collect_conses_pre p v0) ⇒
     collect_conses_pre p v) ∧
  (∀p v.
     (∀v0 v1. v = v0::v1 ⇒ collect_conses_pre p v0 ∧ collect_conses_list_pre (collect_conses p v0) v1) ⇒
     collect_conses_list_pre p v) ∧
  (∀p v.
     (∀v0 v1.
        v = v0::v1 ⇒
        ∀v0' v1'. v0 = (v0',v1') ⇒ collect_conses_pre p v1' ∧ collect_conses_list2_pre (collect_conses p v1') v1) ⇒
     collect_conses_list2_pre p v) ∧
  ∀p v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1'.
         v0 = (v0',v1') ⇒
         ∀v0 v1''. v1' = (v0,v1'') ⇒ collect_conses_pre p v1'' ∧ collect_conses_list3_pre (collect_conses p v1'') v1) ⇒
    collect_conses_list3_pre p v -/
mutual
inductive collect_conses_pre : List con_check → ast.exp → Prop where
  | rule1 : ∀ (p : List con_check) (v : ast.exp),
        (∀ (v0 : ast.exp), v = ast.Raise v0 → collect_conses_pre p v0) →
          (∀ (v0 : ast.exp) (v1 : List (pat × ast.exp)), v = ast.Handle v0 v1 → collect_conses_pre p v0) →
            (∀ (v0 : ast.exp) (v1 : List (pat × ast.exp)),
                v = ast.Handle v0 v1 → collect_conses_list2_pre (collect_conses p v0) v1) →
              (∀ (v0 : Option («namespace».id mlstring mlstring)) (v1 : List ast.exp),
                  v = Con v0 v1 → v0 = none → collect_conses_list_pre p v1) →
                (∀ (v0 : Option («namespace».id mlstring mlstring)) (v1 : List ast.exp),
                    v = Con v0 v1 →
                      ∀ (v0' : «namespace».id mlstring mlstring),
                        v0 = some v0' →
                          ∀ (v : con_check),
                            v = con_check.ConCheck v0' (LENGTH v1) →
                              collect_conses_list_pre (if MEM v p then p else v :: p) v1) →
                  (∀ (v0 : mlstring) (v1 : ast.exp), v = Fun v0 v1 → collect_conses_pre p v1) →
                    (∀ (v0 : ast.op) (v1 : List ast.exp), v = ast.App v0 v1 → collect_conses_list_pre p v1) →
                      (∀ (v0 : lop) (v1 v2 : ast.exp), v = Log v0 v1 v2 → collect_conses_pre p v2) →
                        (∀ (v0 : lop) (v1 v2 : ast.exp), v = Log v0 v1 v2 → collect_conses_pre (collect_conses p v2) v1) →
                          (∀ (v0 v1 v2 : ast.exp), v = ast.If v0 v1 v2 → collect_conses_pre p v2) →
                            (∀ (v0 v1 v2 : ast.exp), v = ast.If v0 v1 v2 → collect_conses_pre (collect_conses p v2) v1) →
                              (∀ (v0 v1 v2 : ast.exp),
                                  v = ast.If v0 v1 v2 → collect_conses_pre (collect_conses (collect_conses p v2) v1) v0) →
                                (∀ (v0 : ast.exp) (v1 : List (pat × ast.exp)), v = Mat v0 v1 → collect_conses_pre p v0) →
                                  (∀ (v0 : ast.exp) (v1 : List (pat × ast.exp)),
                                      v = Mat v0 v1 → collect_conses_list2_pre (collect_conses p v0) v1) →
                                    (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                        v = ast.Let v0 v1 v2 → collect_conses_pre p v2) →
                                      (∀ (v0 : Option mlstring) (v1 v2 : ast.exp),
                                          v = ast.Let v0 v1 v2 → collect_conses_pre (collect_conses p v2) v1) →
                                        (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                            v = ast.Letrec v0 v1 → collect_conses_pre p v1) →
                                          (∀ (v0 : List (mlstring × mlstring × ast.exp)) (v1 : ast.exp),
                                              v = ast.Letrec v0 v1 → collect_conses_list3_pre (collect_conses p v1) v0) →
                                            (∀ (v0 : ast.exp) (v1 : ast_t), v = Tannot v0 v1 → collect_conses_pre p v0) →
                                              (∀ (v0 : ast.exp) (v1 : locs), v = Lannot v0 v1 → collect_conses_pre p v0) →
                                                (∀ (v0 : List mlstring) (v1 : ast.exp),
                                                    v = Open v0 v1 → collect_conses_pre [] v1) →
                                                  (∀ (v0 : ast.exp) (v1 : shape_assert),
                                                      v = Assert v0 v1 → collect_conses_pre p v0) →
                                                    collect_conses_pre p v
inductive collect_conses_list_pre : List con_check → List ast.exp → Prop where
  | rule2 : ∀ (p : List con_check) (v : List ast.exp),
        (∀ (v0 : ast.exp) (v1 : List ast.exp), v = v0 :: v1 → collect_conses_pre p v0) →
          (∀ (v0 : ast.exp) (v1 : List ast.exp), v = v0 :: v1 → collect_conses_list_pre (collect_conses p v0) v1) →
            collect_conses_list_pre p v
inductive collect_conses_list2_pre : List con_check → List (pat × ast.exp) → Prop where
  | rule3 : ∀ (p : List con_check) (v : List (pat × ast.exp)),
        (∀ (v0 : pat × ast.exp) (v1 : List (pat × ast.exp)),
            v = v0 :: v1 → ∀ (v0' : pat) (v1' : ast.exp), v0 = (v0', v1') → collect_conses_pre p v1') →
          (∀ (v0 : pat × ast.exp) (v1 : List (pat × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : pat) (v1' : ast.exp), v0 = (v0', v1') → collect_conses_list2_pre (collect_conses p v1') v1) →
            collect_conses_list2_pre p v
inductive collect_conses_list3_pre : List con_check → List (mlstring × mlstring × ast.exp) → Prop where
  | rule4 : ∀ (p : List con_check) (v : List (mlstring × mlstring × ast.exp)),
        (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
            v = v0 :: v1 →
              ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                v0 = (v0', v1') → ∀ (v0 : mlstring) (v1'' : ast.exp), v1' = (v0, v1'') → collect_conses_pre p v1'') →
          (∀ (v0 : mlstring × mlstring × ast.exp) (v1 : List (mlstring × mlstring × ast.exp)),
              v = v0 :: v1 →
                ∀ (v0' : mlstring) (v1' : mlstring × ast.exp),
                  v0 = (v0', v1') →
                    ∀ (v0 : mlstring) (v1'' : ast.exp),
                      v1' = (v0, v1'') → collect_conses_list3_pre (collect_conses p v1'') v1) →
            collect_conses_list3_pre p v
end

/- HOL4: (∀cenv. do_con_checks cenv [] ⇔ T) ∧
  (∀rest n cenv c. do_con_checks cenv (ConCheck c n::rest) ⇔ do_con_check cenv (SOME c) n ∧ do_con_checks cenv rest) ∧
  ∀rest path checks cenv.
    do_con_checks cenv (OpenCheck path checks::rest) ⇔
    (case nsOpen path cenv of NONE => F | SOME opened => do_con_checks (nsAppend opened cenv) checks) ∧
    do_con_checks cenv rest -/
def do_con_checks : «namespace».namespace mlstring mlstring (Nat × stamp) → List con_check → Prop
  | cenv, [] => True
  | cenv, con_check.ConCheck c n :: rest => do_con_check cenv (some c) n ∧ do_con_checks cenv rest
  | cenv, con_check.OpenCheck path checks :: rest =>
    (match «namespace».nsOpen path cenv with
      | none => False
      | some opened => do_con_checks («namespace».nsAppend opened cenv) checks) ∧
      do_con_checks cenv rest

/- HOL4: ∀cenv v.
    (∀v0 v1.
       v = v0::v1 ⇒
       (∀v0' v1'. v0 = ConCheck v0' v1' ⇒ do_con_checks_pre cenv v1) ∧
       ∀v0' v1'.
         v0 = OpenCheck v0' v1' ⇒
         (∀v. v = nsOpen v0' cenv ⇒ ∀v0. v = SOME v0 ⇒ do_con_checks_pre (nsAppend v0 cenv) v1') ∧
         do_con_checks_pre cenv v1) ⇒
    do_con_checks_pre cenv v -/
inductive do_con_checks_pre : «namespace».namespace mlstring mlstring (Nat × stamp) → List con_check → Prop where
  | rule1 : ∀ (cenv : «namespace».namespace mlstring mlstring (Nat × stamp)) (v : List con_check),
        (∀ (v0 : con_check) (v1 : List con_check),
            v = v0 :: v1 →
              ∀ (v0' : «namespace».id mlstring mlstring) (v1' : Nat),
                v0 = con_check.ConCheck v0' v1' → do_con_checks_pre cenv v1) →
          (∀ (v0 : con_check) (v1 : List con_check),
              v = v0 :: v1 →
                ∀ (v0' : List mlstring) (v1' : List con_check),
                  v0 = con_check.OpenCheck v0' v1' →
                    ∀ (v : Option («namespace».namespace mlstring mlstring (Nat × stamp))),
                      v = «namespace».nsOpen v0' cenv →
                        ∀ (v0 : «namespace».namespace mlstring mlstring (Nat × stamp)),
                          v = some v0 → do_con_checks_pre («namespace».nsAppend v0 cenv) v1') →
            (∀ (v0 : con_check) (v1 : List con_check),
                v = v0 :: v1 →
                  ∀ (v0' : List mlstring) (v1' : List con_check),
                    v0 = con_check.OpenCheck v0' v1' → do_con_checks_pre cenv v1) →
              do_con_checks_pre cenv v

/- HOL4: (∀env_c v.
     (∀v0 v1.
        v = v0::v1 ⇒
        evaluate_dec_check_cons_dec_pre env_c v0 ∧
        ∀v. v = check_cons_dec env_c v0 ⇒ ∀v0. v = SOME v0 ⇒ evaluate_dec_check_cons_dec_list_pre (nsAppend v0 env_c) v1) ⇒
     evaluate_dec_check_cons_dec_list_pre env_c v) ∧
  ∀env_c v.
    (∀v0 v1. v = Dmod v0 v1 ⇒ evaluate_dec_check_cons_dec_list_pre env_c v1) ∧
    (∀v0 v1.
       v = Dlocal v0 v1 ⇒
       evaluate_dec_check_cons_dec_list_pre env_c v0 ∧
       ∀v. v = check_cons_dec_list env_c v0 ⇒
           ∀v0. v = SOME v0 ⇒ evaluate_dec_check_cons_dec_list_pre (nsAppend v0 env_c) v1) ⇒
    evaluate_dec_check_cons_dec_pre env_c v -/
mutual
inductive evaluate_dec_check_cons_dec_list_pre : «namespace».namespace mlstring mlstring (Nat × stamp) → List dec → Prop where
  | rule1 : ∀ (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (v : List dec),
        (∀ (v0 : dec) (v1 : List dec), v = v0 :: v1 → evaluate_dec_check_cons_dec_pre env_c v0) →
          (∀ (v0 : dec) (v1 : List dec),
              v = v0 :: v1 →
                ∀ (v : Option («namespace».namespace mlstring mlstring (Nat × stamp))),
                  v = check_cons_dec env_c v0 →
                    ∀ (v0 : «namespace».namespace mlstring mlstring (Nat × stamp)),
                      v = some v0 → evaluate_dec_check_cons_dec_list_pre («namespace».nsAppend v0 env_c) v1) →
            evaluate_dec_check_cons_dec_list_pre env_c v
inductive evaluate_dec_check_cons_dec_pre : «namespace».namespace mlstring mlstring (Nat × stamp) → dec → Prop where
  | rule2 : ∀ (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (v : dec),
        (∀ (v0 : mlstring) (v1 : List dec), v = Dmod v0 v1 → evaluate_dec_check_cons_dec_list_pre env_c v1) →
          (∀ (v0 v1 : List dec), v = Dlocal v0 v1 → evaluate_dec_check_cons_dec_list_pre env_c v0) →
            (∀ (v0 v1 : List dec),
                v = Dlocal v0 v1 →
                  ∀ (v : Option («namespace».namespace mlstring mlstring (Nat × stamp))),
                    v = check_cons_dec_list env_c v0 →
                      ∀ (v0 : «namespace».namespace mlstring mlstring (Nat × stamp)),
                        v = some v0 → evaluate_dec_check_cons_dec_list_pre («namespace».nsAppend v0 env_c) v1) →
              evaluate_dec_check_cons_dec_pre env_c v
end

/- HOL4: (∀v1 v0. const_enc_aux (ConstCons v0 v1) = Tree 0 [num_enc' v0; Tree 0 (const_enc_aux_list v1)]) ∧
  (∀v0. const_enc_aux (ConstInt v0) = Tree 1 [int_enc' v0]) ∧
  (∀v0. const_enc_aux (ConstStr v0) = Tree 2 [mlstring_enc' v0]) ∧
  (∀v0. const_enc_aux (ConstWord64 v0) = Tree 3 [word64_enc' v0]) ∧ const_enc_aux_list [] = [] ∧
  ∀t h. const_enc_aux_list (h::t) = const_enc_aux h::const_enc_aux_list t -/
mutual
def const_enc_aux : const → num_tree
  | ConstCons v0 v1 => num_tree.Tree 0 [num_enc' v0, num_tree.Tree 0 (const_enc_aux_list v1)]
  | ConstInt v0 => num_tree.Tree 1 [int_enc' v0]
  | ConstStr v0 => num_tree.Tree 2 [mlstring_enc' v0]
  | ConstWord64 v0 => num_tree.Tree 3 [word64_enc' v0]
def const_enc_aux_list : List const → List num_tree
  | [] => []
  | h :: t => const_enc_aux h :: const_enc_aux_list t
end

/- HOL4: (∀v0. bvl_exp_enc_aux (Var v0) = Tree 0 [num_enc' v0]) ∧
  (∀v2 v1 v0. bvl_exp_enc_aux (If v0 v1 v2) = Tree 1 [bvl_exp_enc_aux v0; bvl_exp_enc_aux v1; bvl_exp_enc_aux v2]) ∧
  (∀v1 v0. bvl_exp_enc_aux (Let v0 v1) = Tree 2 [Tree 0 (bvl_exp_enc_aux_list v0); bvl_exp_enc_aux v1]) ∧
  (∀v0. bvl_exp_enc_aux (Raise v0) = Tree 3 [bvl_exp_enc_aux v0]) ∧
  (∀v1 v0. bvl_exp_enc_aux (Handle v0 v1) = Tree 4 [bvl_exp_enc_aux v0; bvl_exp_enc_aux v1]) ∧
  (∀v0. bvl_exp_enc_aux (Tick v0) = Tree 5 [bvl_exp_enc_aux v0]) ∧
  (∀v2 v1 v0.
     bvl_exp_enc_aux (Call v0 v1 v2) = Tree 6 [num_enc' v0; option_enc' num_enc' v1; Tree 0 (bvl_exp_enc_aux_list v2)]) ∧
  (∀v1 v0. bvl_exp_enc_aux (Force v0 v1) = Tree 7 [num_enc' v0; num_enc' v1]) ∧
  (∀v1 v0. bvl_exp_enc_aux (Op v0 v1) = Tree 8 [closLang_op_enc' v0; Tree 0 (bvl_exp_enc_aux_list v1)]) ∧
  bvl_exp_enc_aux_list [] = [] ∧ ∀t h. bvl_exp_enc_aux_list (h::t) = bvl_exp_enc_aux h::bvl_exp_enc_aux_list t -/
mutual
def bvl_exp_enc_aux : bvl.exp → num_tree
  | bvl.Var v0 => num_tree.Tree 0 [num_enc' v0]
  | bvl.If v0 v1 v2 => num_tree.Tree 1 [bvl_exp_enc_aux v0, bvl_exp_enc_aux v1, bvl_exp_enc_aux v2]
  | bvl.Let v0 v1 => num_tree.Tree 2 [num_tree.Tree 0 (bvl_exp_enc_aux_list v0), bvl_exp_enc_aux v1]
  | bvl.Raise v0 => num_tree.Tree 3 [bvl_exp_enc_aux v0]
  | bvl.Handle v0 v1 => num_tree.Tree 4 [bvl_exp_enc_aux v0, bvl_exp_enc_aux v1]
  | bvl.Tick v0 => num_tree.Tree 5 [bvl_exp_enc_aux v0]
  | bvl.Call v0 v1 v2 =>
    num_tree.Tree 6 [num_enc' v0, option_enc' num_enc' v1, num_tree.Tree 0 (bvl_exp_enc_aux_list v2)]
  | bvl.Force v0 v1 => num_tree.Tree 7 [num_enc' v0, num_enc' v1]
  | bvl.Op v0 v1 => num_tree.Tree 8 [closLang_op_enc' v0, num_tree.Tree 0 (bvl_exp_enc_aux_list v1)]
def bvl_exp_enc_aux_list : List bvl.exp → List num_tree
  | [] => []
  | h :: t => bvl_exp_enc_aux h :: bvl_exp_enc_aux_list t
end

/- HOL4: (∀v0. bvi_exp_enc_aux (Var v0) = Tree 0 [num_enc' v0]) ∧
  (∀v2 v1 v0. bvi_exp_enc_aux (If v0 v1 v2) = Tree 1 [bvi_exp_enc_aux v0; bvi_exp_enc_aux v1; bvi_exp_enc_aux v2]) ∧
  (∀v1 v0. bvi_exp_enc_aux (Let v0 v1) = Tree 2 [Tree 0 (bvi_exp_enc_aux_list v0); bvi_exp_enc_aux v1]) ∧
  (∀v0. bvi_exp_enc_aux (Raise v0) = Tree 3 [bvi_exp_enc_aux v0]) ∧
  (∀v0. bvi_exp_enc_aux (Tick v0) = Tree 4 [bvi_exp_enc_aux v0]) ∧
  (∀v3 v2 v1 v0.
     bvi_exp_enc_aux (Call v0 v1 v2 v3) =
     Tree 5
       [num_enc' v0; case v1 of NONE => Tree 0 [] | SOME x => Tree 1 [num_enc' x]; Tree 0 (bvi_exp_enc_aux_list v2);
        case v3 of NONE => Tree 0 [] | SOME x => Tree 1 [bvi_exp_enc_aux x]]) ∧
  (∀v1 v0. bvi_exp_enc_aux (Force v0 v1) = Tree 6 [num_enc' v0; num_enc' v1]) ∧
  (∀v1 v0. bvi_exp_enc_aux (Op v0 v1) = Tree 7 [closLang_op_enc' v0; Tree 0 (bvi_exp_enc_aux_list v1)]) ∧
  (∀v4 v3 v2 v1 v0.
     bvi_exp_enc_aux (LetCall v0 v1 v2 v3 v4) =
     Tree 8 [num_enc' v0; num_enc' v1; num_enc' v2; Tree 0 (bvi_exp_enc_aux_list v3); bvi_exp_enc_aux v4]) ∧
  (∀v0. bvi_exp_enc_aux (Return v0) = Tree 9 [Tree 0 (bvi_exp_enc_aux_list v0)]) ∧ bvi_exp_enc_aux_list [] = [] ∧
  ∀t h. bvi_exp_enc_aux_list (h::t) = bvi_exp_enc_aux h::bvi_exp_enc_aux_list t -/
mutual
def bvi_exp_enc_aux : bvi.exp → num_tree
  | bvi.Var v0 => num_tree.Tree 0 [num_enc' v0]
  | bvi.If v0 v1 v2 => num_tree.Tree 1 [bvi_exp_enc_aux v0, bvi_exp_enc_aux v1, bvi_exp_enc_aux v2]
  | bvi.Let v0 v1 => num_tree.Tree 2 [num_tree.Tree 0 (bvi_exp_enc_aux_list v0), bvi_exp_enc_aux v1]
  | bvi.Raise v0 => num_tree.Tree 3 [bvi_exp_enc_aux v0]
  | bvi.Tick v0 => num_tree.Tree 4 [bvi_exp_enc_aux v0]
  | bvi.Call v0 v1 v2 v3 =>
    num_tree.Tree 5
      [num_enc' v0,
        match v1 with
        | none => num_tree.Tree 0 []
        | some x => num_tree.Tree 1 [num_enc' x],
        num_tree.Tree 0 (bvi_exp_enc_aux_list v2),
        match v3 with
        | none => num_tree.Tree 0 []
        | some x => num_tree.Tree 1 [bvi_exp_enc_aux x]]
  | bvi.Force v0 v1 => num_tree.Tree 6 [num_enc' v0, num_enc' v1]
  | bvi.Op v0 v1 => num_tree.Tree 7 [closLang_op_enc' v0, num_tree.Tree 0 (bvi_exp_enc_aux_list v1)]
  | LetCall v0 v1 v2 v3 v4 =>
    num_tree.Tree 8 [num_enc' v0, num_enc' v1, num_enc' v2, num_tree.Tree 0 (bvi_exp_enc_aux_list v3), bvi_exp_enc_aux v4]
  | Return v0 => num_tree.Tree 9 [num_tree.Tree 0 (bvi_exp_enc_aux_list v0)]
def bvi_exp_enc_aux_list : List bvi.exp → List num_tree
  | [] => []
  | h :: t => bvi_exp_enc_aux h :: bvi_exp_enc_aux_list t
end

/- HOL4: (∀v1 v0. closLang_exp_enc_aux (Var v0 v1) = Tree 0 [backend_common_tra_enc' v0; num_enc' v1]) ∧
  (∀v3 v2 v1 v0.
     closLang_exp_enc_aux (If v0 v1 v2 v3) =
     Tree 1 [backend_common_tra_enc' v0; closLang_exp_enc_aux v1; closLang_exp_enc_aux v2; closLang_exp_enc_aux v3]) ∧
  (∀v2 v1 v0.
     closLang_exp_enc_aux (Let v0 v1 v2) =
     Tree 2 [backend_common_tra_enc' v0; Tree 0 (closLang_exp_enc_aux_list v1); closLang_exp_enc_aux v2]) ∧
  (∀v1 v0. closLang_exp_enc_aux (Raise v0 v1) = Tree 3 [backend_common_tra_enc' v0; closLang_exp_enc_aux v1]) ∧
  (∀v2 v1 v0.
     closLang_exp_enc_aux (Handle v0 v1 v2) =
     Tree 4 [backend_common_tra_enc' v0; closLang_exp_enc_aux v1; closLang_exp_enc_aux v2]) ∧
  (∀v1 v0. closLang_exp_enc_aux (Tick v0 v1) = Tree 5 [backend_common_tra_enc' v0; closLang_exp_enc_aux v1]) ∧
  (∀v3 v2 v1 v0.
     closLang_exp_enc_aux (Call v0 v1 v2 v3) =
     Tree 6 [backend_common_tra_enc' v0; num_enc' v1; num_enc' v2; Tree 0 (closLang_exp_enc_aux_list v3)]) ∧
  (∀v3 v2 v1 v0.
     closLang_exp_enc_aux (App v0 v1 v2 v3) =
     Tree 7
       [backend_common_tra_enc' v0; option_enc' num_enc' v1; closLang_exp_enc_aux v2;
        Tree 0 (closLang_exp_enc_aux_list v3)]) ∧
  (∀v4 v3 v2 v1 v0.
     closLang_exp_enc_aux (Fn v0 v1 v2 v3 v4) =
     Tree 8
       [mlstring_enc' v0; option_enc' num_enc' v1; option_enc' (list_enc' num_enc') v2; num_enc' v3;
        closLang_exp_enc_aux v4]) ∧
  (∀v4 v3 v2 v1 v0.
     closLang_exp_enc_aux (Letrec v0 v1 v2 v3 v4) =
     Tree 9
       [Tree 0 (MAP mlstring_enc' v0); option_enc' num_enc' v1; option_enc' (list_enc' num_enc') v2;
        Tree 0 (closLang_exp_enc_aux_list1 v3); closLang_exp_enc_aux v4]) ∧
  (∀v2 v1 v0.
     closLang_exp_enc_aux (Op v0 v1 v2) =
     Tree 10 [backend_common_tra_enc' v0; closLang_op_enc' v1; Tree 0 (closLang_exp_enc_aux_list v2)]) ∧
  closLang_exp_enc_aux_list [] = [] ∧
  (∀t h. closLang_exp_enc_aux_list (h::t) = closLang_exp_enc_aux h::closLang_exp_enc_aux_list t) ∧
  closLang_exp_enc_aux_list1 [] = [] ∧
  ∀t p_2 p_1.
    closLang_exp_enc_aux_list1 ((p_1,p_2)::t) =
    Tree 0 [num_enc' p_1; closLang_exp_enc_aux p_2]::closLang_exp_enc_aux_list1 t -/
mutual
def closLang_exp_enc_aux : closLang.exp → num_tree
  | closLang.Var v0 v1 => num_tree.Tree 0 [backend_common_tra_enc' v0, num_enc' v1]
  | closLang.If v0 v1 v2 v3 =>
    num_tree.Tree 1
      [backend_common_tra_enc' v0, closLang_exp_enc_aux v1, closLang_exp_enc_aux v2, closLang_exp_enc_aux v3]
  | closLang.Let v0 v1 v2 =>
    num_tree.Tree 2 [backend_common_tra_enc' v0, num_tree.Tree 0 (closLang_exp_enc_aux_list v1), closLang_exp_enc_aux v2]
  | closLang.Raise v0 v1 => num_tree.Tree 3 [backend_common_tra_enc' v0, closLang_exp_enc_aux v1]
  | closLang.Handle v0 v1 v2 =>
    num_tree.Tree 4 [backend_common_tra_enc' v0, closLang_exp_enc_aux v1, closLang_exp_enc_aux v2]
  | closLang.Tick v0 v1 => num_tree.Tree 5 [backend_common_tra_enc' v0, closLang_exp_enc_aux v1]
  | closLang.Call v0 v1 v2 v3 =>
    num_tree.Tree 6 [backend_common_tra_enc' v0, num_enc' v1, num_enc' v2, num_tree.Tree 0 (closLang_exp_enc_aux_list v3)]
  | closLang.App v0 v1 v2 v3 =>
    num_tree.Tree 7
      [backend_common_tra_enc' v0, option_enc' num_enc' v1, closLang_exp_enc_aux v2,
        num_tree.Tree 0 (closLang_exp_enc_aux_list v3)]
  | Fn v0 v1 v2 v3 v4 =>
    num_tree.Tree 8
      [mlstring_enc' v0, option_enc' num_enc' v1, option_enc' (list_enc' num_enc') v2, num_enc' v3,
        closLang_exp_enc_aux v4]
  | closLang.Letrec v0 v1 v2 v3 v4 =>
    num_tree.Tree 9
      [num_tree.Tree 0 (MAP mlstring_enc' v0), option_enc' num_enc' v1, option_enc' (list_enc' num_enc') v2,
        num_tree.Tree 0 (closLang_exp_enc_aux_list1 v3), closLang_exp_enc_aux v4]
  | closLang.Op v0 v1 v2 =>
    num_tree.Tree 10 [backend_common_tra_enc' v0, closLang_op_enc' v1, num_tree.Tree 0 (closLang_exp_enc_aux_list v2)]
def closLang_exp_enc_aux_list : List closLang.exp → List num_tree
  | [] => []
  | h :: t => closLang_exp_enc_aux h :: closLang_exp_enc_aux_list t
def closLang_exp_enc_aux_list1 : List (Nat × closLang.exp) → List num_tree
  | [] => []
  | (p_1, p_2) :: t =>
    num_tree.Tree 0 [num_enc' p_1, closLang_exp_enc_aux p_2] :: closLang_exp_enc_aux_list1 t
end

/- HOL4: (∀v1 v0. val_approx_enc_aux (ClosNoInline v0 v1) = Tree 0 [num_enc' v0; num_enc' v1]) ∧
  (∀v3 v2 v1 v0.
     val_approx_enc_aux (Clos v0 v1 v2 v3) = Tree 1 [num_enc' v0; num_enc' v1; closLang_exp_enc' v2; num_enc' v3]) ∧
  (∀v1 v0. val_approx_enc_aux (Tuple v0 v1) = Tree 2 [num_enc' v0; Tree 0 (val_approx_enc_aux_list v1)]) ∧
  (∀v0. val_approx_enc_aux (Int v0) = Tree 3 [int_enc' v0]) ∧ val_approx_enc_aux Other = Tree 4 [] ∧
  val_approx_enc_aux Impossible = Tree 5 [] ∧ val_approx_enc_aux_list [] = [] ∧
  ∀t h. val_approx_enc_aux_list (h::t) = val_approx_enc_aux h::val_approx_enc_aux_list t -/
mutual
def val_approx_enc_aux : val_approx → num_tree
  | ClosNoInline v0 v1 => num_tree.Tree 0 [num_enc' v0, num_enc' v1]
  | Clos v0 v1 v2 v3 => num_tree.Tree 1 [num_enc' v0, num_enc' v1, closLang_exp_enc' v2, num_enc' v3]
  | Tuple v0 v1 => num_tree.Tree 2 [num_enc' v0, num_tree.Tree 0 (val_approx_enc_aux_list v1)]
  | val_approx.Int v0 => num_tree.Tree 3 [int_enc' v0]
  | Other => num_tree.Tree 4 []
  | Impossible => num_tree.Tree 5 []
def val_approx_enc_aux_list : List val_approx → List num_tree
  | [] => []
  | h :: t => val_approx_enc_aux h :: val_approx_enc_aux_list t
end

/- HOL4: ∀a offset i. (∀v. v = offset ⇒ ∀v0 v1. v = (v0,v1) ⇒ &(2 ** a) ≠ 0) ⇒ asm_offset_ok_pre a offset i -/
inductive asm_offset_ok_pre : Nat → Int × Int → Int → Prop where
  | rule1 : ∀ (a : Nat) (offset : Int × Int) (i : Int),
        (∀ (v : Int × Int), v = offset → ∀ (v0 v1 : Int), v = (v0, v1) → ¬int_of_num ((2 : Nat) ^ a) = int_of_num 0) →
          asm_offset_ok_pre a offset i

/- HOL4: ∀pos v.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1' v2.
         v0 = Section v0' v1' v2 ⇒
         ∀v. v = lines_upd_lab_len pos v1' [] ⇒ ∀v0 v1'. v = (v0,v1') ⇒ lab_to_target_upd_lab_len_pre v1' v1) ⇒
    lab_to_target_upd_lab_len_pre pos v -/
inductive lab_to_target_upd_lab_len_pre : Nat → List sec → Prop where
  | rule1 : ∀ (pos : Nat) (v : List sec),
        (∀ (v0 : sec) (v1 : List sec),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : List line) (v2 : metadata),
                v0 = Section v0' v1' v2 →
                  ∀ (v : List line × Nat),
                    v = lines_upd_lab_len pos v1' [] →
                      ∀ (v0 : List line) (v1' : Nat), v = (v0, v1') → lab_to_target_upd_lab_len_pre v1' v1) →
          lab_to_target_upd_lab_len_pre pos v

/- HOL4: ∀v pos ffi_names shmem_info.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v0' v1' v2.
         v0 = Section v0' v1' v2 ⇒
         (v1' = [] ⇒ lab_to_target_get_shmem_info_pre v1 pos ffi_names shmem_info) ∧
         ∀v0'' v1''.
           v1' = v0''::v1'' ⇒
           (∀v0'³' v1'³' v2'.
              v0'' = Label v0'³' v1'³' v2' ⇒
              lab_to_target_get_shmem_info_pre (Section v0' v1'' v2::v1) pos ffi_names shmem_info) ∧
           (∀v0'³' v1'³' v2'.
              v0'' = Asm v0'³' v1'³' v2' ⇒
              (∀v0''.
                 v0'³' = Asmi v0'' ⇒
                 lab_to_target_get_shmem_info_pre (Section v0' v1'' v2::v1) (pos + LENGTH v1'³') ffi_names shmem_info) ∧
              ∀v0'' v1'⁴' v2'.
                v0'³' = ShareMem v0'' v1'⁴' v2' ⇒
                ∀v. v = get_memop_info v0'' ⇒
                    ∀v0'' v1'⁵'.
                      v = (v0'',v1'⁵') ⇒
                      lab_to_target_get_shmem_info_pre (Section v0' v1'' v2::v1) (pos + LENGTH v1'³')
                        (ffi_names ++ [SharedMem v0''])
                        (shmem_info ++
                         [shmem_info_num pos v1'⁵' (case v2' of Addr v16 v17 => v16) (case v2' of Addr v16 v17 => v17)
                            v1'⁴' (pos + LENGTH v1'³')])) ∧
           ∀v0'³' v1'³' v2' v3.
             v0'' = LabAsm v0'³' v1'³' v2' v3 ⇒
             lab_to_target_get_shmem_info_pre (Section v0' v1'' v2::v1) (pos + LENGTH v2') ffi_names shmem_info) ⇒
    lab_to_target_get_shmem_info_pre v pos ffi_names shmem_info -/
inductive lab_to_target_get_shmem_info_pre : List sec → Nat → List ffiname → List shmem_info_num → Prop where
  | rule1 : ∀ (v : List sec) (pos : Nat) (ffi_names : List ffiname) (shmem_info : List shmem_info_num),
        (∀ (v0 : sec) (v1 : List sec),
            v = v0 :: v1 →
              ∀ (v0' : Nat) (v1' : List line) (v2 : metadata),
                v0 = Section v0' v1' v2 → v1' = [] → lab_to_target_get_shmem_info_pre v1 pos ffi_names shmem_info) →
          (∀ (v0 : sec) (v1 : List sec),
              v = v0 :: v1 →
                ∀ (v0' : Nat) (v1' : List line) (v2 : metadata),
                  v0 = Section v0' v1' v2 →
                    ∀ (v0'' : line) (v1'' : List line),
                      v1' = v0'' :: v1'' →
                        ∀ (v0''' v1''' v2' : Nat),
                          v0'' = Label v0''' v1''' v2' →
                            lab_to_target_get_shmem_info_pre (Section v0' v1'' v2 :: v1) pos ffi_names shmem_info) →
            (∀ (v0 : sec) (v1 : List sec),
                v = v0 :: v1 →
                  ∀ (v0' : Nat) (v1' : List line) (v2 : metadata),
                    v0 = Section v0' v1' v2 →
                      ∀ (v0'' : line) (v1'' : List line),
                        v1' = v0'' :: v1'' →
                          ∀ (v0''' : asm_or_shmem) (v1''' : List (word (Fin 8))) (v2' : Nat),
                            v0'' = Asm v0''' v1''' v2' →
                              ∀ (v0'' : asm),
                                v0''' = Asmi v0'' →
                                  lab_to_target_get_shmem_info_pre (Section v0' v1'' v2 :: v1) (pos + LENGTH v1''')
                                    ffi_names shmem_info) →
              (∀ (v0 : sec) (v1 : List sec),
                  v = v0 :: v1 →
                    ∀ (v0' : Nat) (v1' : List line) (v2 : metadata),
                      v0 = Section v0' v1' v2 →
                        ∀ (v0'' : line) (v1'' : List line),
                          v1' = v0'' :: v1'' →
                            ∀ (v0''' : asm_or_shmem) (v1''' : List (word (Fin 8))) (v2' : Nat),
                              v0'' = Asm v0''' v1''' v2' →
                                ∀ (v0'' : memop) (v1'''' : Nat) (v2' : addr),
                                  v0''' = ShareMem v0'' v1'''' v2' →
                                    ∀ (v : shmem_op × word (Fin 8)),
                                      v = get_memop_info v0'' →
                                        ∀ (v0'' : shmem_op) (v1''''' : word (Fin 8)),
                                          v = (v0'', v1''''') →
                                            lab_to_target_get_shmem_info_pre (Section v0' v1'' v2 :: v1)
                                              (pos + LENGTH v1''') (APPEND ffi_names [SharedMem v0''])
                                              (APPEND shmem_info
                                                [{ entry_pc := pos, nbytes := v1''''',
                                                    addr_reg :=
                                                      match v2' with
                                                      | .Addr v16 _ => v16,
                                                    addr_off :=
                                                      match v2' with
                                                      | .Addr _ v17 => v17,
                                                    reg := v1'''', exit_pc := pos + LENGTH v1''' }])) →
                (∀ (v0 : sec) (v1 : List sec),
                    v = v0 :: v1 →
                      ∀ (v0' : Nat) (v1' : List line) (v2 : metadata),
                        v0 = Section v0' v1' v2 →
                          ∀ (v0'' : line) (v1'' : List line),
                            v1' = v0'' :: v1'' →
                              ∀ (v0''' : asm_with_lab) (v1''' : Int) (v2' : List (word (Fin 8))) (v3 : Nat),
                                v0'' = LabAsm v0''' v1''' v2' v3 →
                                  lab_to_target_get_shmem_info_pre (Section v0' v1'' v2 :: v1) (pos + LENGTH v2') ffi_names
                                    shmem_info) →
                  lab_to_target_get_shmem_info_pre v pos ffi_names shmem_info

/- HOL4: (∀p k i acc. split_at_pki p k [] i acc = k (REVERSE acc) []) ∧
  ∀p k h t i acc.
    split_at_pki p k (h::t) i acc = if p i h then k (REVERSE acc) (h::t) else split_at_pki p k t (i + 1) (h::acc) -/
def split_at_pki {α β : Type} : (Nat → β → Prop) → (List β → List β → α) → List β → Nat → List β → α
  | p, k, [], i, acc => k (REVERSE acc) []
  | p, k, h :: t, i, acc =>
    if p i h then k (REVERSE acc) (h :: t) else split_at_pki p k t (i + 1) (h :: acc)

/- HOL4: (∀g f. map_pair f g [] = []) ∧ ∀y xs x g f. map_pair f g ((x,y)::xs) = (f x,g y)::map_pair f g xs -/
def map_pair {α β γ δ : Type} : (γ → α) → (δ → β) → List (γ × δ) → List (α × β)
  | f, g, [] => []
  | f, g, (x, y) :: xs => (f x, g y) :: map_pair f g xs

/- HOL4: ∀ls. max_var_exp_list ls = MAX_LIST (MAP max_var_exp ls) -/
def max_var_exp_list (ls : List wordLang.exp) : Nat := MAX_LIST (MAP max_var_exp ls)

/- HOL4: ∀f xs t ft. check_partial_col' f xs t ft = check_partial_col (total_colour f) xs t ft -/
def check_partial_col' (f : spt Nat) (xs : List Nat) (t : spt Unit) (ft : spt Unit) : Option (spt Unit × spt Unit) :=
  check_partial_col (total_colour f) xs t ft

/- HOL4: ∀f t. check_col' f t = check_col (total_colour f) t -/
def check_col' {α : Type} (f : spt Nat) (t : spt α) : Option (spt α × spt Unit) :=
  check_col (total_colour f) t

/- HOL4: ∀f x live flive. check_clash_tree' f x live flive = check_clash_tree (total_colour f) x live flive -/
def check_clash_tree' (f : spt Nat) (x : clash_tree) (live : spt Unit) (flive : spt Unit) : Option (spt Unit × spt Unit) :=
  check_clash_tree (total_colour f) x live flive

/- HOL4: ∀f. apply_nummap_key' f = apply_nummap_key (total_colour f) -/
def apply_nummap_key' {α : Type} (f : spt Nat) : spt α → spt α := apply_nummap_key (total_colour f)

/- HOL4: ∀f. apply_nummaps_key' f = apply_nummaps_key (total_colour f) -/
def apply_nummaps_key' {α β : Type} (f : spt Nat) : spt α × spt β → spt α × spt β :=
  apply_nummaps_key (total_colour f)

/- HOL4: ∀f. apply_colour_imm' f = apply_colour_imm (total_colour f) -/
def apply_colour_imm' (f : spt Nat) : reg_imm → reg_imm := apply_colour_imm (total_colour f)

/- HOL4: ∀f. apply_colour_exp' f = apply_colour_exp (total_colour f) -/
def apply_colour_exp' (f : spt Nat) : wordLang.exp → wordLang.exp := apply_colour_exp (total_colour f)

/- HOL4: ∀f. apply_colour_exp'_list f = MAP (λx. apply_colour_exp' f x) -/
def apply_colour_exp'_list (f : spt Nat) : List wordLang.exp → List wordLang.exp :=
  MAP fun x => apply_colour_exp' f x

/- HOL4: ∀f. apply_colour_inst' f = apply_colour_inst (total_colour f) -/
def apply_colour_inst' (f : spt Nat) : inst → inst := apply_colour_inst (total_colour f)

/- HOL4: ∀f. apply_colour' f = apply_colour (total_colour f) -/
def apply_colour' (f : spt Nat) : wordLang.prog → wordLang.prog := apply_colour (total_colour f)

/- HOL4: ∀m. every_stack_var' m = every_stack_var (λn. m ≤ n) -/
def every_stack_var' (m : Nat) : wordLang.prog → Prop := every_stack_var fun n => m ≤ n

/- HOL4: ∀m. every_name' m = every_name (λn. m ≤ n) -/
def every_name' (m : Nat) : spt Unit × spt Unit → Prop := every_name fun n => m ≤ n

/- HOL4: ∀colour v t ft.
    (∀v0 v1.
       v = v0::v1 ⇒
       ∀v. v = lookup v0 t ⇒
           (v = NONE ⇒
            ∀v. v = lookup (total_colour colour v0) ft ⇒
                v = NONE ⇒
                check_partial_col'_pre colour v1 (insert v0 () t) (insert (total_colour colour v0) () ft)) ∧
           ∀v0. v = SOME v0 ⇒ check_partial_col'_pre colour v1 t ft) ⇒
    check_partial_col'_pre colour v t ft -/
inductive check_partial_col'_pre : spt Nat → List Nat → spt Unit → spt Unit → Prop where
  | rule1 : ∀ (colour : spt Nat) (v : List Nat) (t ft : spt Unit),
        (∀ (v0 : Nat) (v1 : List Nat),
            v = v0 :: v1 →
              ∀ (v : Option Unit),
                v = sptree.lookup v0 t →
                  v = none →
                    ∀ (v : Option Unit),
                      v = sptree.lookup (total_colour colour v0) ft →
                        v = none →
                          check_partial_col'_pre colour v1 (sptree.insert v0 PUnit.unit t)
                            (sptree.insert (total_colour colour v0) PUnit.unit ft)) →
          (∀ (v0 : Nat) (v1 : List Nat),
              v = v0 :: v1 →
                ∀ (v : Option Unit),
                  v = sptree.lookup v0 t → ∀ (v0 : Unit), v = some v0 → check_partial_col'_pre colour v1 t ft) →
            check_partial_col'_pre colour v t ft

/- HOL4: ∀colour v live flive.
    (∀v0 v1 v2.
       v = Branch v0 v1 v2 ⇒
       check_clash_tree'_pre colour v1 live flive ∧
       ∀v. v = check_clash_tree' colour v1 live flive ⇒
           ∀v0'. v = SOME v0' ⇒ ∀v0'' v1. v0' = (v0'',v1) ⇒ check_clash_tree'_pre colour v2 live flive) ∧
    (∀v0 v1.
       v = Seq v0 v1 ⇒
       check_clash_tree'_pre colour v1 live flive ∧
       ∀v. v = check_clash_tree' colour v1 live flive ⇒
           ∀v0'. v = SOME v0' ⇒ ∀v0'' v1. v0' = (v0'',v1) ⇒ check_clash_tree'_pre colour v0 v0'' v1) ⇒
    check_clash_tree'_pre colour v live flive -/
inductive check_clash_tree'_pre : spt Nat → clash_tree → spt Unit → spt Unit → Prop where
  | rule1 : ∀ (colour : spt Nat) (v : clash_tree) (live flive : spt Unit),
        (∀ (v0 : Option (spt Unit)) (v1 v2 : clash_tree),
            v = Branch v0 v1 v2 → check_clash_tree'_pre colour v1 live flive) →
          (∀ (v0 : Option (spt Unit)) (v1 v2 : clash_tree),
              v = Branch v0 v1 v2 →
                ∀ (v : Option (spt Unit × spt Unit)),
                  v = check_clash_tree' colour v1 live flive →
                    ∀ (v0' : spt Unit × spt Unit),
                      v = some v0' →
                        ∀ (v0'' v1 : spt Unit), v0' = (v0'', v1) → check_clash_tree'_pre colour v2 live flive) →
            (∀ (v0 v1 : clash_tree), v = reg_alloc.Seq v0 v1 → check_clash_tree'_pre colour v1 live flive) →
              (∀ (v0 v1 : clash_tree),
                  v = reg_alloc.Seq v0 v1 →
                    ∀ (v : Option (spt Unit × spt Unit)),
                      v = check_clash_tree' colour v1 live flive →
                        ∀ (v0' : spt Unit × spt Unit),
                          v = some v0' →
                            ∀ (v0'' v1 : spt Unit), v0' = (v0'', v1) → check_clash_tree'_pre colour v0 v0'' v1) →
                check_clash_tree'_pre colour v live flive

/- HOL4: ∀xs. get_reads_exp_list xs = FLAT (MAP get_reads_exp xs) -/
def get_reads_exp_list (xs : List wordLang.exp) : List Nat := FLAT (MAP get_reads_exp xs)

/- HOL4: ∀ls. get_live_exps ls = big_union (MAP get_live_exp ls) -/
def get_live_exps (ls : List wordLang.exp) : spt Unit := big_union (MAP get_live_exp ls)

/- HOL4: (∀v. (∀v0. v = Load v0 ⇒ word_alloc_get_live_exp_pre v0) ∧ (∀v0 v1. v = Op v0 v1 ⇒ get_live_exps_pre v1) ∧
       (∀v0 v1 v2. v = Shift v0 v1 v2 ⇒ word_alloc_get_live_exp_pre v1 ∧ word_alloc_get_live_exp_pre v2) ⇒
       word_alloc_get_live_exp_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ word_alloc_get_live_exp_pre v0 ∧ get_live_exps_pre v1) ⇒ get_live_exps_pre v -/
mutual
inductive word_alloc_get_live_exp_pre : wordLang.exp → Prop where
  | rule1 : ∀ (v : wordLang.exp),
        (∀ (v0 : wordLang.exp), v = Load v0 → word_alloc_get_live_exp_pre v0) →
          (∀ (v0 : binop) (v1 : List wordLang.exp), v = wordLang.Op v0 v1 → get_live_exps_pre v1) →
            (∀ (v0 : shift) (v1 v2 : wordLang.exp), v = Shift v0 v1 v2 → word_alloc_get_live_exp_pre v1) →
              (∀ (v0 : shift) (v1 v2 : wordLang.exp), v = Shift v0 v1 v2 → word_alloc_get_live_exp_pre v2) →
                word_alloc_get_live_exp_pre v
inductive get_live_exps_pre : List wordLang.exp → Prop where
  | rule2 : ∀ (v : List wordLang.exp),
        (∀ (v0 : wordLang.exp) (v1 : List wordLang.exp), v = v0 :: v1 → word_alloc_get_live_exp_pre v0) →
          (∀ (v0 : wordLang.exp) (v1 : List wordLang.exp), v = v0 :: v1 → get_live_exps_pre v1) → get_live_exps_pre v
end

/- HOL4: ∀ls. pull_exp_list ls = MAP pull_exp ls -/
def pull_exp_list (ls : List wordLang.exp) : List wordLang.exp := MAP pull_exp ls

/- HOL4: ∀ls. flatten_exp_list ls = MAP flatten_exp ls -/
def flatten_exp_list (ls : List wordLang.exp) : List wordLang.exp := MAP flatten_exp ls

/- HOL4: lookup_listCmp = lookup listCmp -/
def lookup_listCmp {α : Type} : List Nat → balanced_map (List Nat) α → Option α := balanced_map.lookup listCmp

/- HOL4: ∀k v.
    (∀v0 v1 v2 v3 v4.
       v = Bin v0 v1 v2 v3 v4 ⇒
       ∀v. v = listCmp k v1 ⇒ (v = Less ⇒ lookup_listCmp_pre k v3) ∧ (v = Greater ⇒ lookup_listCmp_pre k v4)) ⇒
    lookup_listCmp_pre k v -/
inductive lookup_listCmp_pre : {α : Type} → List Nat → balanced_map (List Nat) α → Prop where
  | rule1 : ∀ (k : List Nat) (v : balanced_map (List Nat) α),
        (∀ (v0 : Nat) (v1 : List Nat) (v2 : α) (v3 v4 : balanced_map (List Nat) α),
            v = Bin v0 v1 v2 v3 v4 → ∀ (v : ordering), v = listCmp k v1 → v = LESS → lookup_listCmp_pre k v3) →
          (∀ (v0 : Nat) (v1 : List Nat) (v2 : α) (v3 v4 : balanced_map (List Nat) α),
              v = Bin v0 v1 v2 v3 v4 → ∀ (v : ordering), v = listCmp k v1 → v = GREATER → lookup_listCmp_pre k v4) →
            lookup_listCmp_pre k v

/- HOL4: insert_listCmp = insert listCmp -/
def insert_listCmp {α : Type} : List Nat → α → balanced_map (List Nat) α → balanced_map (List Nat) α :=
  balanced_map.insert listCmp

/- HOL4: ∀k v v0.
    (∀v0' v1 v2 v3 v4.
       v0 = Bin v0' v1 v2 v3 v4 ⇒
       ∀v'. v' = listCmp k v1 ⇒ (v' = Less ⇒ insert_listCmp_pre k v v3) ∧ (v' = Greater ⇒ insert_listCmp_pre k v v4)) ⇒
    insert_listCmp_pre k v v0 -/
inductive insert_listCmp_pre : {β : Type} → List Nat → β → balanced_map (List Nat) β → Prop where
  | rule1 : ∀ (k : List Nat) (v : β) (v0 : balanced_map (List Nat) β),
        (∀ (v0' : Nat) (v1 : List Nat) (v2 : β) (v3 v4 : balanced_map (List Nat) β),
            v0 = Bin v0' v1 v2 v3 v4 → ∀ (v' : ordering), v' = listCmp k v1 → v' = LESS → insert_listCmp_pre k v v3) →
          (∀ (v0' : Nat) (v1 : List Nat) (v2 : β) (v3 v4 : balanced_map (List Nat) β),
              v0 = Bin v0' v1 v2 v3 v4 → ∀ (v' : ordering), v' = listCmp k v1 → v' = GREATER → insert_listCmp_pre k v v4) →
            insert_listCmp_pre k v v0

/- HOL4: ∀t. ssa_cc_trans_exp_list t = MAP (ssa_cc_trans_exp t) -/
def ssa_cc_trans_exp_list (t : spt Nat) : List wordLang.exp → List wordLang.exp := MAP (ssa_cc_trans_exp t)

/- HOL4: ∀bits ls cs. const_fp_exp_list bits ls cs = MAP (λa. const_fp_exp bits a cs) ls -/
def const_fp_exp_list (bits : Nat) (ls : List wordLang.exp) (cs : spt Int) : List wordLang.exp :=
  MAP (fun a => const_fp_exp bits a cs) ls

/- HOL4: ∀p. (∀v0. p = MustTerminate v0 ⇒ word_simp_push_out_if_aux_pre v0) ∧
      (∀v0 v1.
         p = Seq v0 v1 ⇒
         word_simp_push_out_if_aux_pre v0 ∧
         ∀v. v = push_out_if_aux v0 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ ¬v1' ⇒ word_simp_push_out_if_aux_pre v1) ∧
      (∀v0 v1 v2 v3 v4. p = If v0 v1 v2 v3 v4 ⇒ word_simp_push_out_if_aux_pre v3 ∧ word_simp_push_out_if_aux_pre v4) ∧
      (∀v0 v1 v2. p = Loop v0 v1 v2 ⇒ word_simp_push_out_if_aux_pre v1) ⇒
      word_simp_push_out_if_aux_pre p -/
inductive word_simp_push_out_if_aux_pre : wordLang.prog → Prop where
  | rule1 : ∀ (p : wordLang.prog),
        (∀ (v0 : wordLang.prog), p = MustTerminate v0 → word_simp_push_out_if_aux_pre v0) →
          (∀ (v0 v1 : wordLang.prog), p = wordLang.Seq v0 v1 → word_simp_push_out_if_aux_pre v0) →
            (∀ (v0 v1 : wordLang.prog),
                p = wordLang.Seq v0 v1 →
                  ∀ (v : wordLang.prog × Prop),
                    v = push_out_if_aux v0 →
                      ∀ (v0 : wordLang.prog) (v1' : Prop), v = (v0, v1') → ¬v1' → word_simp_push_out_if_aux_pre v1) →
              (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                  p = wordLang.If v0 v1 v2 v3 v4 → word_simp_push_out_if_aux_pre v3) →
                (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                    p = wordLang.If v0 v1 v2 v3 v4 → word_simp_push_out_if_aux_pre v4) →
                  (∀ (v0 : spt Unit) (v1 : wordLang.prog) (v2 : spt Unit),
                      p = Loop v0 v1 v2 → word_simp_push_out_if_aux_pre v1) →
                    word_simp_push_out_if_aux_pre p

/- HOL4: adjust_vars [] = [] ∧ ∀x xs. adjust_vars (x::xs) = adjust_var x::adjust_vars xs -/
def adjust_vars : List Nat → List Nat
  | [] => []
  | x :: xs => adjust_var x :: adjust_vars xs

/- HOL4: (∀c. map_compile_part c [] = []) ∧ ∀c p ps. map_compile_part c (p::ps) = compile_part c p::map_compile_part c ps -/
def map_compile_part {α : Type} : config → List (Nat × Nat × dataLang.prog × α) → List (Nat × Nat × wordLang.prog × α)
  | c, [] => []
  | c, p :: ps => compile_part c p :: map_compile_part c ps

/- HOL4: ∀ls.
    sort_canonize ls =
    sort (λ(p1,x1,y1) (p2,x2,y2). if x1 = x2 then if y1 = y2 then p1 < p2 else y1 < y2 else x1 < x2) ls -/
def sort_canonize (ls : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  sort (fun (p1, (x1, y1)) => fun (p2, (x2, y2)) => if x1 = x2 then if y1 = y2 then p1 < p2 else y1 < y2 else x1 < x2)
    ls

/- HOL4: ∀b ls accl accr.
    merge_tail_canonize b ls accl accr =
    merge_tail b (λ(p1,x1,y1) (p2,x2,y2). if x1 = x2 then if y1 = y2 then p1 < p2 else y1 < y2 else x1 < x2) ls accl
      accr -/
def merge_tail_canonize (b : Prop) (ls : List (Nat × Nat × Nat)) (accl : List (Nat × Nat × Nat)) (accr : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  merge_tail b
    (fun (p1, (x1, y1)) => fun (p2, (x2, y2)) => if x1 = x2 then if y1 = y2 then p1 < p2 else y1 < y2 else x1 < x2) ls
    accl accr

/- HOL4: ∀negate v0 v acc.
    (∀v'.
       v' = (v0,v) ⇒
       ∀v0 v1.
         v' = (v0,v1) ⇒
         ∀v0' v1'.
           v0 = v0'::v1' ⇒
           ∀v0'' v1''.
             v0' = (v0'',v1'') ⇒
             ∀v0' v1'³'.
               v1'' = (v0',v1'³') ⇒
               ∀v0'³' v1'⁴'.
                 v1 = v0'³'::v1'⁴' ⇒
                 ∀v0'⁴' v1'⁵'.
                   v0'³' = (v0'⁴',v1'⁵') ⇒
                   ∀v0'³' v1'⁶'.
                     v1'⁵' = (v0'³',v1'⁶') ⇒
                     (((if v0' = v0'³' then if v1'³' = v1'⁶' then v0'' < v0'⁴' else v1'³' < v1'⁶' else v0' < v0'³') ⇎
                       negate) ⇒
                      merge_tail_canonize_pre negate v1' ((v0'⁴',v0'³',v1'⁶')::v1'⁴') ((v0'',v0',v1'³')::acc)) ∧
                     (((if v0' = v0'³' then if v1'³' = v1'⁶' then v0'' < v0'⁴' else v1'³' < v1'⁶' else v0' < v0'³') ⇔
                       negate) ⇒
                      merge_tail_canonize_pre negate ((v0'',v0',v1'³')::v1') v1'⁴' ((v0'⁴',v0'³',v1'⁶')::acc))) ⇒
    merge_tail_canonize_pre negate v0 v acc -/
inductive merge_tail_canonize_pre : Prop → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Prop where
  | rule1 : ∀ (negate : Prop) (v0 v acc : List (Nat × Nat × Nat)),
        (∀ (v' : List (Nat × Nat × Nat) × List (Nat × Nat × Nat)),
            v' = (v0, v) →
              ∀ (v0 v1 : List (Nat × Nat × Nat)),
                v' = (v0, v1) →
                  ∀ (v0' : Nat × Nat × Nat) (v1' : List (Nat × Nat × Nat)),
                    v0 = v0' :: v1' →
                      ∀ (v0'' : Nat) (v1'' : Nat × Nat),
                        v0' = (v0'', v1'') →
                          ∀ (v0' v1''' : Nat),
                            v1'' = (v0', v1''') →
                              ∀ (v0''' : Nat × Nat × Nat) (v1'''' : List (Nat × Nat × Nat)),
                                v1 = v0''' :: v1'''' →
                                  ∀ (v0'''' : Nat) (v1''''' : Nat × Nat),
                                    v0''' = (v0'''', v1''''') →
                                      ∀ (v0''' v1'''''' : Nat),
                                        v1''''' = (v0''', v1'''''') →
                                          ¬(if v0' = v0''' then if v1''' = v1'''''' then v0'' < v0'''' else v1''' < v1''''''
                                                else v0' < v0''') =
                                                negate →
                                            merge_tail_canonize_pre negate v1' ((v0'''', v0''', v1'''''') :: v1'''')
                                              ((v0'', v0', v1''') :: acc)) →
          (∀ (v' : List (Nat × Nat × Nat) × List (Nat × Nat × Nat)),
              v' = (v0, v) →
                ∀ (v0 v1 : List (Nat × Nat × Nat)),
                  v' = (v0, v1) →
                    ∀ (v0' : Nat × Nat × Nat) (v1' : List (Nat × Nat × Nat)),
                      v0 = v0' :: v1' →
                        ∀ (v0'' : Nat) (v1'' : Nat × Nat),
                          v0' = (v0'', v1'') →
                            ∀ (v0' v1''' : Nat),
                              v1'' = (v0', v1''') →
                                ∀ (v0''' : Nat × Nat × Nat) (v1'''' : List (Nat × Nat × Nat)),
                                  v1 = v0''' :: v1'''' →
                                    ∀ (v0'''' : Nat) (v1''''' : Nat × Nat),
                                      v0''' = (v0'''', v1''''') →
                                        ∀ (v0''' v1'''''' : Nat),
                                          v1''''' = (v0''', v1'''''') →
                                            (if v0' = v0''' then
                                                  if v1''' = v1'''''' then v0'' < v0'''' else v1''' < v1''''''
                                                else v0' < v0''') =
                                                negate →
                                              merge_tail_canonize_pre negate ((v0'', v0', v1''') :: v1') v1''''
                                                ((v0'''', v0''', v1'''''') :: acc)) →
            merge_tail_canonize_pre negate v0 v acc

/- HOL4: ∀b n ls.
    mergesortN_tail_canonize b n ls =
    mergesortN_tail b (λ(p1,x1,y1) (p2,x2,y2). if x1 = x2 then if y1 = y2 then p1 < p2 else y1 < y2 else x1 < x2) n ls -/
def mergesortN_tail_canonize (b : Prop) (n : Nat) (ls : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  mergesortN_tail b
    (fun (p1, (x1, y1)) => fun (p2, (x2, y2)) => if x1 = x2 then if y1 = y2 then p1 < p2 else y1 < y2 else x1 < x2) n ls

/- HOL4: ∀negate v6 l.
    (v6 ≠ 0 ⇒ v6 ≠ 1 ⇒ v6 ≠ 2 ⇒ v6 ≠ 3 ⇒
     ∀v. v = DIV2 v6 ⇒
         ∀v'.
           (v' ⇔ ¬negate) ⇒
           mergesortN_tail_canonize_pre v' (DIV2 v6) l ∧ mergesortN_tail_canonize_pre v' (v6 − v) (DROP v l)) ⇒
    mergesortN_tail_canonize_pre negate v6 l -/
inductive mergesortN_tail_canonize_pre : Prop → Nat → List (Nat × Nat × Nat) → Prop where
  | rule1 : ∀ (negate : Prop) (v6 : Nat) (l : List (Nat × Nat × Nat)),
        (¬v6 = 0 →
            ¬v6 = 1 →
              ¬v6 = 2 →
                ¬v6 = 3 →
                  ∀ (v : Nat), v = DIV2 v6 → ∀ (v' : Prop), v' = ¬negate → mergesortN_tail_canonize_pre v' (DIV2 v6) l) →
          (¬v6 = 0 →
              ¬v6 = 1 →
                ¬v6 = 2 →
                  ¬v6 = 3 →
                    ∀ (v : Nat),
                      v = DIV2 v6 → ∀ (v' : Prop), v' = ¬negate → mergesortN_tail_canonize_pre v' (v6 - v) (DROP v l)) →
            mergesortN_tail_canonize_pre negate v6 l

/- HOL4: ∀b. mlint_toChar_pre (w2n b DIV 16) ∧ mlint_toChar_pre (w2n b MOD 16) ⇒ export_byte_to_string_pre b -/
inductive export_byte_to_string_pre : word (Fin 8) → Prop where
  | rule1 : ∀ (b : word (Fin 8)),
        mlint_toChar_pre (w2n b / (16 : Nat)) ∧ mlint_toChar_pre (w2n b % (16 : Nat)) → export_byte_to_string_pre b

/- HOL4: ∀xs f.
    chunks16 f xs =
    case xs of
      [] => Nil
    | [x0] => f [x0]
    | [x0; x1] => f [x0; x1]
    | [x0; x1; x2] => f [x0; x1; x2]
    | [x0; x1; x2; x3] => f [x0; x1; x2; x3]
    | [x0; x1; x2; x3; x4] => f [x0; x1; x2; x3; x4]
    | [x0; x1; x2; x3; x4; x5] => f [x0; x1; x2; x3; x4; x5]
    | [x0; x1; x2; x3; x4; x5; x6] => f [x0; x1; x2; x3; x4; x5; x6]
    | [x0; x1; x2; x3; x4; x5; x6; x7] => f [x0; x1; x2; x3; x4; x5; x6; x7]
    | [x0; x1; x2; x3; x4; x5; x6; x7; x8] => f [x0; x1; x2; x3; x4; x5; x6; x7; x8]
    | [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9] => f [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9]
    | [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10] => f [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10]
    | [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11] => f [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11]
    | [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12] =>
      f [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12]
    | [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13] =>
      f [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13]
    | [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13; x14] =>
      f [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13; x14]
    | x0::x1::x2::x3::x4::x5::x6::x7::x8::x9::x10::x11::x12::x13::x14::x15::ys =>
      SmartAppend (f [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13; x14; x15]) (chunks16 f ys) -/
def chunks16 {α β : Type} (f : List β → app_list α) (xs : List β) : app_list α :=
  match xs with
  | [] => app_list.Nil
  | x0 :: v3 =>
    match v3 with
    | [] => f [x0]
    | x1 :: v7 =>
      match v7 with
      | [] => f [x0, x1]
      | x2 :: v11 =>
        match v11 with
        | [] => f [x0, x1, x2]
        | x3 :: v15 =>
          match v15 with
          | [] => f [x0, x1, x2, x3]
          | x4 :: v19 =>
            match v19 with
            | [] => f [x0, x1, x2, x3, x4]
            | x5 :: v23 =>
              match v23 with
              | [] => f [x0, x1, x2, x3, x4, x5]
              | x6 :: v27 =>
                match v27 with
                | [] => f [x0, x1, x2, x3, x4, x5, x6]
                | x7 :: v31 =>
                  match v31 with
                  | [] => f [x0, x1, x2, x3, x4, x5, x6, x7]
                  | x8 :: v35 =>
                    match v35 with
                    | [] => f [x0, x1, x2, x3, x4, x5, x6, x7, x8]
                    | x9 :: v39 =>
                      match v39 with
                      | [] => f [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]
                      | x10 :: v43 =>
                        match v43 with
                        | [] => f [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10]
                        | x11 :: v47 =>
                          match v47 with
                          | [] => f [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11]
                          | x12 :: v51 =>
                            match v51 with
                            | [] => f [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12]
                            | x13 :: v55 =>
                              match v55 with
                              | [] => f [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13]
                              | x14 :: v59 =>
                                match v59 with
                                | [] => f [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14]
                                | x15 :: ys =>
                                  SmartAppend (f [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15])
                                    (chunks16 f ys)

/- HOL4: ∀x. comma_cat_byte_to_string x =
      case x of
        [] => [newl_strlit]
      | [x'] => [byte_to_string x'; newl_strlit]
      | x'::v4::v5 => byte_to_string x'::comm_strlit::comma_cat_byte_to_string (v4::v5) -/
def comma_cat_byte_to_string (x : List (word (Fin 8))) : List mlstring :=
  match x with
  | [] => [«export».newl_strlit]
  | x' :: v1 =>
    match v1 with
    | [] => [«export».byte_to_string x', «export».newl_strlit]
    | v4 :: v5 => «export».byte_to_string x' :: «export».comm_strlit :: comma_cat_byte_to_string (v4 :: v5)

/- HOL4: ∀x. comma_cat_word_to_string x =
      case x of
        [] => [newl_strlit]
      | [x'] => [word_to_string x'; newl_strlit]
      | x'::v4::v5 => word_to_string x'::comm_strlit::comma_cat_word_to_string (v4::v5) -/
def comma_cat_word_to_string (x : List Nat) : List mlstring :=
  match x with
  | [] => [«export».newl_strlit]
  | x' :: v1 =>
    match v1 with
    | [] => [«export».word_to_string x', «export».newl_strlit]
    | v4 :: v5 => «export».word_to_string x' :: «export».comm_strlit :: comma_cat_word_to_string (v4 :: v5)

/- HOL4: ∀word_directive ls. words_line_byte word_directive ls = List (word_directive::comma_cat_byte_to_string ls) -/
def words_line_byte (word_directive : mlstring) (ls : List (word (Fin 8))) : app_list mlstring :=
  app_list.List (word_directive :: comma_cat_byte_to_string ls)

/- HOL4: ∀word_directive ls. words_line_word word_directive ls = List (word_directive::comma_cat_word_to_string ls) -/
def words_line_word (word_directive : mlstring) (ls : List Nat) : app_list mlstring :=
  app_list.List (word_directive :: comma_cat_word_to_string ls)

/- HOL4: ∀v cs.
    (∀v0. v = MustTerminate v0 ⇒ word_copy_copy_prop_prog_pre v0 cs) ∧
    (∀v0 v1.
       v = Seq v0 v1 ⇒
       word_copy_copy_prop_prog_pre v0 cs ∧
       ∀v. v = copy_prop_prog v0 cs ⇒ ∀v0 v1'. v = (v0,v1') ⇒ word_copy_copy_prop_prog_pre v1 v1') ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒
       ∀v. v = lookup_eq cs v1 ⇒
           ∀v. v = lookup_eq_imm cs v2 ⇒
               word_copy_copy_prop_prog_pre v3 cs ∧
               ∀v. v = copy_prop_prog v3 cs ⇒ ∀v0 v1. v = (v0,v1) ⇒ word_copy_copy_prop_prog_pre v4 cs) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ word_copy_copy_prop_prog_pre v1 empty_eq) ⇒
    word_copy_copy_prop_prog_pre v cs -/
inductive word_copy_copy_prop_prog_pre : wordLang.prog → copy_state → Prop where
  | rule1 : ∀ (v : wordLang.prog) (cs : copy_state),
        (∀ (v0 : wordLang.prog), v = MustTerminate v0 → word_copy_copy_prop_prog_pre v0 cs) →
          (∀ (v0 v1 : wordLang.prog), v = wordLang.Seq v0 v1 → word_copy_copy_prop_prog_pre v0 cs) →
            (∀ (v0 v1 : wordLang.prog),
                v = wordLang.Seq v0 v1 →
                  ∀ (v : wordLang.prog × copy_state),
                    v = copy_prop_prog v0 cs →
                      ∀ (v0 : wordLang.prog) (v1' : copy_state), v = (v0, v1') → word_copy_copy_prop_prog_pre v1 v1') →
              (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                  v = wordLang.If v0 v1 v2 v3 v4 →
                    ∀ (v : Nat),
                      v = lookup_eq cs v1 → ∀ (v : reg_imm), v = lookup_eq_imm cs v2 → word_copy_copy_prop_prog_pre v3 cs) →
                (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : wordLang.prog),
                    v = wordLang.If v0 v1 v2 v3 v4 →
                      ∀ (v : Nat),
                        v = lookup_eq cs v1 →
                          ∀ (v : reg_imm),
                            v = lookup_eq_imm cs v2 →
                              ∀ (v : wordLang.prog × copy_state),
                                v = copy_prop_prog v3 cs →
                                  ∀ (v0 : wordLang.prog) (v1 : copy_state),
                                    v = (v0, v1) → word_copy_copy_prop_prog_pre v4 cs) →
                  (∀ (v0 : spt Unit) (v1 : wordLang.prog) (v2 : spt Unit),
                      v = Loop v0 v1 v2 → word_copy_copy_prop_prog_pre v1 empty_eq) →
                    word_copy_copy_prop_prog_pre v cs

end backend_cv

namespace backend_cv
open HOL
open asm (cmp reg_imm)
open backend_common (tra)
open closLang (App Call Fn Handle Let Letrec Op Raise Tick exp op)
open labLang (Asm LabAsm Label asm_or_shmem asm_with_lab line)
open lab_to_target (add_nop pad_bytes)
open mlstring (mlstring)
open wordLang (Loop MustTerminate prog)
open word_cse (empty_data knowledge word_cse)

/- HOL4: ∀n. (n ≠ 0 ⇒
       (30 ≤ n ⇒ n MOD 30 + 32 + 30 < 256 ∧ num_list_enc_dec_num_to_chars_pre (n DIV 30)) ∧ (¬(30 ≤ n) ⇒ n + 32 < 256)) ⇒
      num_list_enc_dec_num_to_chars_pre n -/
inductive num_list_enc_dec_num_to_chars_pre : Nat → Prop where
  | rule1 : ∀ (n : Nat),
        (¬n = 0 → 30 ≤ n → n % (30 : Nat) + (32 : Nat) + (30 : Nat) < 256) →
          (¬n = 0 → 30 ≤ n → num_list_enc_dec_num_to_chars_pre (n / (30 : Nat))) →
            (¬n = 0 → ¬30 ≤ n → n + (32 : Nat) < 256) → num_list_enc_dec_num_to_chars_pre n

/- HOL4: (∀v. (∀v0 v1 v2 v3.
          v = If v0 v1 v2 v3 ⇒ closLang_exp_enc_aux_pre v1 ∧ closLang_exp_enc_aux_pre v2 ∧ closLang_exp_enc_aux_pre v3) ∧
       (∀v0 v1 v2. v = Let v0 v1 v2 ⇒ closLang_exp_enc_aux_list_pre v1 ∧ closLang_exp_enc_aux_pre v2) ∧
       (∀v0 v1. v = Raise v0 v1 ⇒ closLang_exp_enc_aux_pre v1) ∧
       (∀v0 v1 v2. v = Handle v0 v1 v2 ⇒ closLang_exp_enc_aux_pre v1 ∧ closLang_exp_enc_aux_pre v2) ∧
       (∀v0 v1. v = Tick v0 v1 ⇒ closLang_exp_enc_aux_pre v1) ∧
       (∀v0 v1 v2 v3. v = Call v0 v1 v2 v3 ⇒ closLang_exp_enc_aux_list_pre v3) ∧
       (∀v0 v1 v2 v3. v = App v0 v1 v2 v3 ⇒ closLang_exp_enc_aux_pre v2 ∧ closLang_exp_enc_aux_list_pre v3) ∧
       (∀v0 v1 v2 v3 v4. v = Fn v0 v1 v2 v3 v4 ⇒ closLang_exp_enc_aux_pre v4) ∧
       (∀v0 v1 v2 v3 v4. v = Letrec v0 v1 v2 v3 v4 ⇒ closLang_exp_enc_aux_list1_pre v3 ∧ closLang_exp_enc_aux_pre v4) ∧
       (∀v0 v1 v2. v = Op v0 v1 v2 ⇒ closLang_exp_enc_aux_list_pre v2) ⇒
       closLang_exp_enc_aux_pre v) ∧
  (∀v. (∀v0 v1. v = v0::v1 ⇒ closLang_exp_enc_aux_pre v0 ∧ closLang_exp_enc_aux_list_pre v1) ⇒
       closLang_exp_enc_aux_list_pre v) ∧
  ∀v. (∀v0 v1. v = v0::v1 ⇒ ∀v0' v1'. v0 = (v0',v1') ⇒ closLang_exp_enc_aux_pre v1' ∧ closLang_exp_enc_aux_list1_pre v1) ⇒
      closLang_exp_enc_aux_list1_pre v -/
mutual
inductive closLang_exp_enc_aux_pre : exp → Prop where
  | rule1 : ∀ (v : exp),
        (∀ (v0 : tra) (v1 v2 v3 : exp), v = closLang.If v0 v1 v2 v3 → closLang_exp_enc_aux_pre v1) →
          (∀ (v0 : tra) (v1 v2 v3 : exp), v = closLang.If v0 v1 v2 v3 → closLang_exp_enc_aux_pre v2) →
            (∀ (v0 : tra) (v1 v2 v3 : exp), v = closLang.If v0 v1 v2 v3 → closLang_exp_enc_aux_pre v3) →
              (∀ (v0 : tra) (v1 : List exp) (v2 : exp), v = Let v0 v1 v2 → closLang_exp_enc_aux_list_pre v1) →
                (∀ (v0 : tra) (v1 : List exp) (v2 : exp), v = Let v0 v1 v2 → closLang_exp_enc_aux_pre v2) →
                  (∀ (v0 : tra) (v1 : exp), v = Raise v0 v1 → closLang_exp_enc_aux_pre v1) →
                    (∀ (v0 : tra) (v1 v2 : exp), v = Handle v0 v1 v2 → closLang_exp_enc_aux_pre v1) →
                      (∀ (v0 : tra) (v1 v2 : exp), v = Handle v0 v1 v2 → closLang_exp_enc_aux_pre v2) →
                        (∀ (v0 : tra) (v1 : exp), v = Tick v0 v1 → closLang_exp_enc_aux_pre v1) →
                          (∀ (v0 : tra) (v1 v2 : Nat) (v3 : List exp),
                              v = Call v0 v1 v2 v3 → closLang_exp_enc_aux_list_pre v3) →
                            (∀ (v0 : tra) (v1 : Option Nat) (v2 : exp) (v3 : List exp),
                                v = App v0 v1 v2 v3 → closLang_exp_enc_aux_pre v2) →
                              (∀ (v0 : tra) (v1 : Option Nat) (v2 : exp) (v3 : List exp),
                                  v = App v0 v1 v2 v3 → closLang_exp_enc_aux_list_pre v3) →
                                (∀ (v0 : mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : Nat) (v4 : exp),
                                    v = Fn v0 v1 v2 v3 v4 → closLang_exp_enc_aux_pre v4) →
                                  (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat)) (v3 : List (Nat × exp))
                                      (v4 : exp), v = Letrec v0 v1 v2 v3 v4 → closLang_exp_enc_aux_list1_pre v3) →
                                    (∀ (v0 : List mlstring) (v1 : Option Nat) (v2 : Option (List Nat))
                                        (v3 : List (Nat × exp)) (v4 : exp),
                                        v = Letrec v0 v1 v2 v3 v4 → closLang_exp_enc_aux_pre v4) →
                                      (∀ (v0 : tra) (v1 : op) (v2 : List exp),
                                          v = Op v0 v1 v2 → closLang_exp_enc_aux_list_pre v2) →
                                        closLang_exp_enc_aux_pre v
inductive closLang_exp_enc_aux_list_pre : List exp → Prop where
  | rule2 : ∀ (v : List exp),
        (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → closLang_exp_enc_aux_pre v0) →
          (∀ (v0 : exp) (v1 : List exp), v = v0 :: v1 → closLang_exp_enc_aux_list_pre v1) → closLang_exp_enc_aux_list_pre v
inductive closLang_exp_enc_aux_list1_pre : List (Nat × exp) → Prop where
  | rule3 : ∀ (v : List (Nat × exp)),
        (∀ (v0 : Nat × exp) (v1 : List (Nat × exp)),
            v = v0 :: v1 → ∀ (v0' : Nat) (v1' : exp), v0 = (v0', v1') → closLang_exp_enc_aux_pre v1') →
          (∀ (v0 : Nat × exp) (v1 : List (Nat × exp)),
              v = v0 :: v1 → ∀ (v0' : Nat) (v1' : exp), v0 = (v0', v1') → closLang_exp_enc_aux_list1_pre v1) →
            closLang_exp_enc_aux_list1_pre v
end

/- HOL4: ∀nop v aux.
    (∀v0 v1.
       v = v0::v1 ⇒
       (∀v0' v1' v2.
          v0 = Label v0' v1' v2 ⇒
          lab_to_target_pad_section_pre nop v1 (Label v0' v1' 0::if v2 ≠ 0 then add_nop nop aux else aux)) ∧
       (∀v0' v1' v2. v0 = Asm v0' v1' v2 ⇒ lab_to_target_pad_section_pre nop v1 (Asm v0' (pad_bytes v1' v2 nop) v2::aux)) ∧
       ∀v0' v1' v2 v3.
         v0 = LabAsm v0' v1' v2 v3 ⇒ lab_to_target_pad_section_pre nop v1 (LabAsm v0' v1' (pad_bytes v2 v3 nop) v3::aux)) ⇒
    lab_to_target_pad_section_pre nop v aux -/
inductive lab_to_target_pad_section_pre : List (word (Fin 8)) → List line → List line → Prop where
  | rule1 : ∀ (nop : List (word (Fin 8))) (v aux : List line),
        (∀ (v0 : line) (v1 : List line),
            v = v0 :: v1 →
              ∀ (v0' v1' v2 : Nat),
                v0 = Label v0' v1' v2 →
                  lab_to_target_pad_section_pre nop v1 (Label v0' v1' 0 :: if ¬v2 = 0 then add_nop nop aux else aux)) →
          (∀ (v0 : line) (v1 : List line),
              v = v0 :: v1 →
                ∀ (v0' : asm_or_shmem) (v1' : List (word (Fin 8))) (v2 : Nat),
                  v0 = Asm v0' v1' v2 → lab_to_target_pad_section_pre nop v1 (Asm v0' (pad_bytes v1' v2 nop) v2 :: aux)) →
            (∀ (v0 : line) (v1 : List line),
                v = v0 :: v1 →
                  ∀ (v0' : asm_with_lab) (v1' : Int) (v2 : List (word (Fin 8))) (v3 : Nat),
                    v0 = LabAsm v0' v1' v2 v3 →
                      lab_to_target_pad_section_pre nop v1 (LabAsm v0' v1' (pad_bytes v2 v3 nop) v3 :: aux)) →
              lab_to_target_pad_section_pre nop v aux

/- HOL4: ∀data v.
    (∀v0. v = MustTerminate v0 ⇒ word_cse_word_cse_pre data v0) ∧
    (∀v0 v1.
       v = Seq v0 v1 ⇒
       word_cse_word_cse_pre data v0 ∧ ∀v. v = word_cse data v0 ⇒ ∀v0 v1'. v = (v0,v1') ⇒ word_cse_word_cse_pre v0 v1) ∧
    (∀v0 v1 v2 v3 v4.
       v = If v0 v1 v2 v3 v4 ⇒
       word_cse_word_cse_pre data v3 ∧ ∀v. v = word_cse data v3 ⇒ ∀v0 v1. v = (v0,v1) ⇒ word_cse_word_cse_pre data v4) ∧
    (∀v0 v1 v2. v = Loop v0 v1 v2 ⇒ word_cse_word_cse_pre empty_data v1) ⇒
    word_cse_word_cse_pre data v -/
inductive word_cse_word_cse_pre : knowledge → prog → Prop where
  | rule1 : ∀ (data : knowledge) (v : prog),
        (∀ (v0 : prog), v = MustTerminate v0 → word_cse_word_cse_pre data v0) →
          (∀ (v0 v1 : prog), v = wordLang.Seq v0 v1 → word_cse_word_cse_pre data v0) →
            (∀ (v0 v1 : prog),
                v = wordLang.Seq v0 v1 →
                  ∀ (v : knowledge × prog),
                    v = word_cse data v0 → ∀ (v0 : knowledge) (v1' : prog), v = (v0, v1') → word_cse_word_cse_pre v0 v1) →
              (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                  v = wordLang.If v0 v1 v2 v3 v4 → word_cse_word_cse_pre data v3) →
                (∀ (v0 : cmp) (v1 : Nat) (v2 : reg_imm) (v3 v4 : prog),
                    v = wordLang.If v0 v1 v2 v3 v4 →
                      ∀ (v : knowledge × prog),
                        v = word_cse data v3 →
                          ∀ (v0 : knowledge) (v1 : prog), v = (v0, v1) → word_cse_word_cse_pre data v4) →
                  (∀ (v0 : spt Unit) (v1 : prog) (v2 : spt Unit), v = Loop v0 v1 v2 → word_cse_word_cse_pre empty_data v1) →
                    word_cse_word_cse_pre data v

end backend_cv

namespace backend_cv
open HOL
open asm (AddCarry AddOverflow Addr Arith Binop FP FPAbs FPAdd FPDiv FPEqual FPFma FPFromInt FPLess FPLessEqual FPMov FPMovFromReg FPMovToReg FPMul FPNeg FPSqrt FPSub FPToInt IDiv IMul Imm Load16 Load32 Load8 LongDiv LongMul Mem Reg Store16 Store32 Store8 SubOverflow Xor addr arith binop cmp fp inst memop offset_ok reg_imm)
open ast (dec pat shift)
open backend_common (word_shift)
open backend_enc_dec (bvi_exp_enc' bvl_exp_enc' closLang_const_enc' closLang_exp_enc' clos_known_val_approx_enc')
open balanced_map (balanced_map)
open closLang (const)
open clos_known (val_approx)
open data_to_word (adjust_var compile_part config)
open ffi (ffiname)
open labLang (line sec)
open lab_to_target (shmem_info_num)
open misc (app_list)
open mlint (toChar)
open mlstring (implode mlstring)
open num_list_enc_dec (list_enc num_enc prod_enc spt_enc spt_enc'' sum_enc)
open num_tree_enc_dec (num_enc' num_tree pair_enc')
open reg_alloc (Branch Delta clash_tree numset_list_delete)
open semanticPrimitives (check_exp_constructors stamp)
open sptree (difference fromAList insert lookup toAList union wf)
open stackLang (store_name)
open wordLang (Alloc Assign Break Call Continue DataBufferWrite FFI Get If Inst Install LocValue Lookup Loop Move MustTerminate Op OpCurrHeap PtrEq Raise Return ShareInst StoreConsts Tick Var max_var_exp)
open word_alloc (every_even_colour get_live_exp get_reads_exp option_lookup oracle_colour_ok ssa_cc_trans_exp total_colour)
open word_copy (copy_state)
open word_cse (knowledge)
open word_inst (convert_sub flatten_exp op_consts optimize_consts pull_exp pull_ops)
open word_simp (const_fp_exp int_op int_sh strip_const)

/- HOL4: (∀p v. collect_conses_pre p v) ∧ (∀p v. collect_conses_list_pre p v) ∧ (∀p v. collect_conses_list2_pre p v) ∧
  ∀p v. collect_conses_list3_pre p v -/
theorem collect_conses_pre_thm :
    (∀ (p : List con_check) (v : ast.exp), collect_conses_pre p v) ∧
      (∀ (p : List con_check) (v : List ast.exp), collect_conses_list_pre p v) ∧
        (∀ (p : List con_check) (v : List (pat × ast.exp)), collect_conses_list2_pre p v) ∧
          ∀ (p : List con_check) (v : List (mlstring × mlstring × ast.exp)), collect_conses_list3_pre p v := by
  suffices h : (∀ v p, collect_conses_pre p v) ∧ (∀ v p, collect_conses_list_pre p v) ∧
      (∀ v p, collect_conses_list2_pre p v) ∧ ∀ v p, collect_conses_list3_pre p v from
    ⟨fun p v => h.1 v p, fun p v => h.2.1 v p, fun p v => h.2.2.1 v p, fun p v => h.2.2.2 v p⟩
  apply Aux.M16PartI.astInd
    (fun v => ∀ p, collect_conses_pre p v)
    (fun v => ∀ p, collect_conses_list_pre p v)
    (fun v => ∀ p, collect_conses_list2_pre p v)
    (fun v => ∀ p, collect_conses_list3_pre p v)
  all_goals intros; constructor <;> intros <;> (first | contradiction | (simp_all))

/- HOL4: ∀cenv v. do_con_checks_pre cenv v -/
theorem do_con_checks_pre_thm (cenv : «namespace».namespace mlstring mlstring (Nat × stamp)) (v : List con_check) :
    do_con_checks_pre cenv v := by
  induction v using WellFounded.induction (_root_.measure (fun xs : List con_check => sizeOf xs)).wf generalizing cenv with
  | h v ih =>
    constructor <;> intros <;> subst_vars <;> apply ih <;> change sizeOf _ < sizeOf _ <;> simp <;> omega

/- HOL4: do_con_checks cenv (check::checks) ⇔ do_con_checks cenv [check] ∧ do_con_checks cenv checks -/
theorem do_con_checks_cons (cenv : «namespace».namespace mlstring mlstring (Nat × stamp)) (check : con_check) (checks : List con_check) :
    do_con_checks cenv (check :: checks) = (do_con_checks cenv [check] ∧ do_con_checks cenv checks) := by
  cases check <;> simp [do_con_checks]

/- HOL4: (∀p v q p. collect_conses p v = q ⇒ set p ∪ set (collect_conses [] v) = set q) ∧
  (∀p v q p. collect_conses_list p v = q ⇒ set p ∪ set (collect_conses_list [] v) = set q) ∧
  (∀p v q p. collect_conses_list2 p v = q ⇒ set p ∪ set (collect_conses_list2 [] v) = set q) ∧
  ∀p v q p. collect_conses_list3 p v = q ⇒ set p ∪ set (collect_conses_list3 [] v) = set q -/
theorem collect_conses_acc_lemma :
    (∀ (p : List con_check) (v : ast.exp) (q p : List con_check),
        collect_conses p v = q → UNION (LIST_TO_SET p) (LIST_TO_SET (collect_conses [] v)) = LIST_TO_SET q) ∧
      (∀ (p : List con_check) (v : List ast.exp) (q p : List con_check),
          collect_conses_list p v = q → UNION (LIST_TO_SET p) (LIST_TO_SET (collect_conses_list [] v)) = LIST_TO_SET q) ∧
        (∀ (p : List con_check) (v : List (pat × ast.exp)) (q p : List con_check),
            collect_conses_list2 p v = q →
              UNION (LIST_TO_SET p) (LIST_TO_SET (collect_conses_list2 [] v)) = LIST_TO_SET q) ∧
          ∀ (p : List con_check) (v : List (mlstring × mlstring × ast.exp)) (q p : List con_check),
            collect_conses_list3 p v = q → UNION (LIST_TO_SET p) (LIST_TO_SET (collect_conses_list3 [] v)) = LIST_TO_SET q := by
  let Acc (f : List con_check → List con_check) :=
    ∀ p z, z ∈ f p ↔ z ∈ p ∨ z ∈ f []
  have comp {f g} (hf : Acc f) (hg : Acc g) : Acc (fun p => g (f p)) := by
    intro p z
    rw [hg, hf, hg (f []), or_assoc]
  have unit : Acc (fun p => p) := by simp [Acc]
  have push (x : con_check) : Acc (fun p => x :: p) := by
    simp [Acc, or_comm]
  have fresh (x : con_check) : Acc (fun p => if MEM x p then p else x :: p) := by
    intro p z
    by_cases hx : MEM x p
    · simp only [if_pos hx]
      simp [MEM]
      exact fun h => h.symm ▸ hx
    · simp [hx, show ¬MEM x [] by simp [MEM], or_comm]
  have h : (∀ v, Acc (fun p => collect_conses p v)) ∧
      (∀ v, Acc (fun p => collect_conses_list p v)) ∧
      (∀ v, Acc (fun p => collect_conses_list2 p v)) ∧
      (∀ v, Acc (fun p => collect_conses_list3 p v)) := by
    apply Aux.M16PartI.astInd
    all_goals intros
    case hCon c es ih =>
      cases c with
      | none => simpa only [collect_conses] using ih
      | some c => simpa only [collect_conses] using comp (fresh (.ConCheck c (LENGTH es))) ih
    all_goals simp only [collect_conses, collect_conses_list, collect_conses_list2, collect_conses_list3]
    case hIf => rename_i he hf hg; exact comp (comp hg hf) he
    all_goals first | assumption | exact unit | exact push _
                    | (rename_i hf hg; first | exact comp hf hg | exact comp hg hf)
  obtain ⟨e,l,r,s⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro _ v q p he
    subst q
    funext z
    apply propext
    first | exact (e v p z).symm | exact (l v p z).symm | exact (r v p z).symm | exact (s v p z).symm

/- HOL4: (∀v p. set (collect_conses p v) = set p ∪ set (collect_conses [] v)) ∧ (∀v p. set (collect_conses_list p v) = set p ∪ set (collect_conses_list [] v)) ∧
  (∀v p. set (collect_conses_list2 p v) = set p ∪ set (collect_conses_list2 [] v)) ∧
  ∀v p. set (collect_conses_list3 p v) = set p ∪ set (collect_conses_list3 [] v) -/
theorem collect_conses_acc :
    (∀ (v : ast.exp) (p : List con_check),
        LIST_TO_SET (collect_conses p v) = UNION (LIST_TO_SET p) (LIST_TO_SET (collect_conses [] v))) ∧
      (∀ (v : List ast.exp) (p : List con_check),
          LIST_TO_SET (collect_conses_list p v) = UNION (LIST_TO_SET p) (LIST_TO_SET (collect_conses_list [] v))) ∧
        (∀ (v : List (pat × ast.exp)) (p : List con_check),
            LIST_TO_SET (collect_conses_list2 p v) = UNION (LIST_TO_SET p) (LIST_TO_SET (collect_conses_list2 [] v))) ∧
          ∀ (v : List (mlstring × mlstring × ast.exp)) (p : List con_check),
            LIST_TO_SET (collect_conses_list3 p v) = UNION (LIST_TO_SET p) (LIST_TO_SET (collect_conses_list3 [] v)) := by
  obtain ⟨e,l,r,s⟩ := collect_conses_acc_lemma
  exact ⟨fun v p => (e p v _ p rfl).symm, fun v p => (l p v _ p rfl).symm,
    fun v p => (r p v _ p rfl).symm, fun v p => (s p v _ p rfl).symm⟩

/- HOL4: ∀xs. do_con_checks cenv xs ⇔ ∀check. MEM check xs ⇒ do_con_checks cenv [check] -/
theorem do_con_checks_set (cenv : «namespace».namespace mlstring mlstring (Nat × stamp)) (xs : List con_check) :
    do_con_checks cenv xs = ∀ (check : con_check), MEM check xs → do_con_checks cenv [check] := by
  induction xs with
  | nil => simp [do_con_checks, MEM]
  | cons x xs ih =>
    rw [do_con_checks_cons, ih]
    simp [MEM]

/- HOL4: (∀p v env_c. do_con_checks env_c (collect_conses p v) ⇔ do_con_checks env_c p ∧ check_exp_constructors env_c v) ∧
  (∀p v env_c.
     do_con_checks env_c (collect_conses_list p v) ⇔ do_con_checks env_c p ∧ EVERY (check_exp_constructors env_c) v) ∧
  (∀p v env_c.
     do_con_checks env_c (collect_conses_list2 p v) ⇔
     do_con_checks env_c p ∧ EVERY (λ(x,e). check_exp_constructors env_c e) v) ∧
  ∀p v env_c.
    do_con_checks env_c (collect_conses_list3 p v) ⇔
    do_con_checks env_c p ∧ EVERY (λ(x,y,e). check_exp_constructors env_c e) v -/
theorem do_con_checks_collect_conses_thm :
    (∀ (p : List con_check) (v : ast.exp) (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)),
        do_con_checks env_c (collect_conses p v) = (do_con_checks env_c p ∧ check_exp_constructors env_c v)) ∧
      (∀ (p : List con_check) (v : List ast.exp) (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)),
          do_con_checks env_c (collect_conses_list p v) =
            (do_con_checks env_c p ∧ EVERY (check_exp_constructors env_c) v)) ∧
        (∀ (p : List con_check) (v : List (pat × ast.exp))
            (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)),
            do_con_checks env_c (collect_conses_list2 p v) =
              (do_con_checks env_c p ∧ EVERY (fun (_, e) => check_exp_constructors env_c e) v)) ∧
          ∀ (p : List con_check) (v : List (mlstring × mlstring × ast.exp))
            (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)),
            do_con_checks env_c (collect_conses_list3 p v) =
              (do_con_checks env_c p ∧ EVERY (fun (_, (_, e)) => check_exp_constructors env_c e) v) := by
  have fresh (env : «namespace».namespace mlstring mlstring (Nat × stamp)) (p : List con_check) (x : con_check) :
      do_con_checks env (if MEM x p then p else x :: p) = (do_con_checks env p ∧ do_con_checks env [x]) := by
    split
    · next hx => exact propext ⟨fun h => ⟨h, (do_con_checks_set env p ▸ h : ∀ c, MEM c p → do_con_checks env [c]) x hx⟩, And.left⟩
    · rw [do_con_checks_cons, and_comm]
  suffices h :
      (∀ v p env, do_con_checks env (collect_conses p v) = (do_con_checks env p ∧ check_exp_constructors env v)) ∧
      (∀ v p env, do_con_checks env (collect_conses_list p v) = (do_con_checks env p ∧ EVERY (check_exp_constructors env) v)) ∧
      (∀ v p env, do_con_checks env (collect_conses_list2 p v) =
        (do_con_checks env p ∧ EVERY (fun x => check_exp_constructors env x.2) v)) ∧
      (∀ v p env, do_con_checks env (collect_conses_list3 p v) =
        (do_con_checks env p ∧ EVERY (fun x => check_exp_constructors env x.2.2) v)) from
    ⟨fun p v => h.1 v p, fun p v => h.2.1 v p, fun p v => h.2.2.1 v p, fun p v => h.2.2.2 v p⟩
  apply Aux.M16PartI.astInd
  all_goals intros
  case hCon c es ih p env =>
    cases c <;> simp [collect_conses, check_exp_constructors, ih, fresh, do_con_checks,
      semanticPrimitives.do_con_check, and_assoc]
  case hOpen path e ih p env =>
    simp only [collect_conses, check_exp_constructors, do_con_checks]
    cases «namespace».nsOpen path env <;> simp [ih, do_con_checks, and_comm]
  all_goals simp [collect_conses, collect_conses_list, collect_conses_list2, collect_conses_list3,
    check_exp_constructors, EVERY, *, and_assoc, and_left_comm, and_comm]

/- HOL4: EVERY (λ(f,n,e). check_exp_constructors env_c e) funs ⇔ do_con_checks env_c (collect_conses_list3 [] funs) -/
theorem to_do_con_checks_list3 (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (funs : List (mlstring × mlstring × ast.exp)) :
    EVERY (fun (_, (_, e)) => check_exp_constructors env_c e) funs = do_con_checks env_c (collect_conses_list3 [] funs) := by
  rw [do_con_checks_collect_conses_thm.2.2.2]
  simp [do_con_checks]

/- HOL4: check_exp_constructors env_c e ⇔ do_con_checks env_c (collect_conses [] e) -/
theorem to_do_con_checks (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (e : ast.exp) :
    check_exp_constructors env_c e = do_con_checks env_c (collect_conses [] e) := by
  rw [do_con_checks_collect_conses_thm.1]
  simp [do_con_checks]

/- HOL4: (∀env_c v. evaluate_dec_check_cons_dec_list_pre env_c v) ∧ ∀env_c v. evaluate_dec_check_cons_dec_pre env_c v -/
theorem evaluate_dec_check_cons_dec_list_pre_thm :
    (∀ (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (v : List dec),
        evaluate_dec_check_cons_dec_list_pre env_c v) ∧
      ∀ (env_c : «namespace».namespace mlstring mlstring (Nat × stamp)) (v : dec), evaluate_dec_check_cons_dec_pre env_c v := by
  have h (n : Nat) : (∀ (v : List dec), sizeOf v < n → ∀ env, evaluate_dec_check_cons_dec_list_pre env v) ∧
      (∀ (v : dec), sizeOf v < n → ∀ env, evaluate_dec_check_cons_dec_pre env v) := by
    induction n with
    | zero => constructor <;> intros <;> omega
    | succ n ih =>
      constructor <;> intro v hv env <;> constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2
      all_goals simp at hv; omega
  exact ⟨fun env v => (h _).1 v (Nat.lt_succ_self _) env, fun env v => (h _).2 v (Nat.lt_succ_self _) env⟩

/- HOL4: (if n < 30 then x else y) = if n = 0 then x else if 30 ≤ n then y else x -/
theorem make_cv_term_provable {α : Type} (n : Nat) (x : α) (y : α) :
    (if n < 30 then x else y) = if n = 0 then x else if 30 ≤ n then y else x := by
  repeat' first | split | rfl | omega

/- HOL4: ∀n. num_list_enc_dec_num_to_chars_pre n -/
theorem num_list_enc_dec_num_to_chars_pre_thm (n : Nat) : num_list_enc_dec_num_to_chars_pre n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intros; omega
    · intros; apply ih; omega
    · intros; omega

/- HOL4: ∀e. spt_enc e = sum_enc (list_enc (prod_enc num_enc e)) (spt_enc'' e) ∘ (λt. if wf t then INL (toAList t) else INR t) -/
theorem spt_enc_def {α : Type} (e : α → app_list Nat) :
    spt_enc e =
      sum_enc (list_enc (prod_enc num_enc e)) (spt_enc'' e) ∘ fun t => if wf t then Sum.inl (toAList t) else Sum.inr t := by
  rfl

/- HOL4: closLang_const_enc' = const_enc_aux ∧ MAP closLang_const_enc' = const_enc_aux_list -/
theorem const_enc_aux_thm :
    closLang_const_enc' = const_enc_aux ∧ MAP closLang_const_enc' = const_enc_aux_list := by
  have h (e : closLang.const) : closLang_const_enc' e = const_enc_aux e := by
    induction e using closLang.const.rec
      (motive_2 := fun es => MAP closLang_const_enc' es = const_enc_aux_list es)
    all_goals simp [closLang_const_enc', const_enc_aux, const_enc_aux_list,
      num_tree_enc_dec.list_enc', MAP, *]
  rw [funext h]
  refine ⟨rfl, ?_⟩
  funext es
  induction es <;> simp [MAP, const_enc_aux_list, *]

/- HOL4: bvl_exp_enc' = bvl_exp_enc_aux ∧ MAP bvl_exp_enc' = bvl_exp_enc_aux_list -/
theorem bvl_exp_enc_aux_thm : bvl_exp_enc' = bvl_exp_enc_aux ∧ MAP bvl_exp_enc' = bvl_exp_enc_aux_list := by
  have h (e : bvl.exp) : bvl_exp_enc' e = bvl_exp_enc_aux e := by
    induction e using bvl.exp.rec
      (motive_2 := fun es => MAP bvl_exp_enc' es = bvl_exp_enc_aux_list es)
    all_goals simp [bvl_exp_enc', bvl_exp_enc_aux, bvl_exp_enc_aux_list,
      num_tree_enc_dec.list_enc', MAP, *]
  rw [funext h]
  refine ⟨rfl, ?_⟩
  funext es
  induction es <;> simp [MAP, bvl_exp_enc_aux_list, *]

/- HOL4: bvi_exp_enc' = bvi_exp_enc_aux ∧ MAP bvi_exp_enc' = bvi_exp_enc_aux_list -/
theorem bvi_exp_enc_aux_thm : bvi_exp_enc' = bvi_exp_enc_aux ∧ MAP bvi_exp_enc' = bvi_exp_enc_aux_list := by
  have h (e : bvi.exp) : bvi_exp_enc' e = bvi_exp_enc_aux e := by
    induction e using bvi.exp.rec
      (motive_2 := fun es => MAP bvi_exp_enc' es = bvi_exp_enc_aux_list es)
      (motive_3 := fun o => num_tree_enc_dec.option_enc' bvi_exp_enc' o =
        match o with
        | none => num_tree.Tree 0 []
        | some x => num_tree.Tree 1 [bvi_exp_enc_aux x])
    case Call =>
      rename_i n dest args handler ihargs ihhandler
      cases dest <;> cases handler <;>
        simp_all [bvi_exp_enc', bvi_exp_enc_aux, num_tree_enc_dec.list_enc', num_tree_enc_dec.option_enc']
    all_goals simp [bvi_exp_enc', bvi_exp_enc_aux, bvi_exp_enc_aux_list, num_tree_enc_dec.option_enc',
      num_tree_enc_dec.list_enc', MAP, *]
  rw [funext h]
  refine ⟨rfl, ?_⟩
  funext es
  induction es <;> simp [MAP, bvi_exp_enc_aux_list, *]

/- HOL4: (∀v. closLang_exp_enc_aux_pre v) ∧ (∀v. closLang_exp_enc_aux_list_pre v) ∧ ∀v. closLang_exp_enc_aux_list1_pre v -/
theorem closLang_exp_enc_aux_pre_thm :
    (∀ (v : closLang.exp), closLang_exp_enc_aux_pre v) ∧
      (∀ (v : List closLang.exp), closLang_exp_enc_aux_list_pre v) ∧
        ∀ (v : List (Nat × closLang.exp)), closLang_exp_enc_aux_list1_pre v := by
  have h (n : Nat) :
      (∀ v, sizeOf v < n → closLang_exp_enc_aux_pre v) ∧
      (∀ v, sizeOf v < n → closLang_exp_enc_aux_list_pre v) ∧
      (∀ v, sizeOf v < n → closLang_exp_enc_aux_list1_pre v) := by
    induction n with
    | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
    | succ n ih =>
      refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;> constructor <;> intros <;> subst_vars
      all_goals first | apply ih.1 | apply ih.2.1 | apply ih.2.2
      all_goals simp at hv; omega
  exact ⟨fun v => (h _).1 v (Nat.lt_succ_self _), fun v => (h _).2.1 v (Nat.lt_succ_self _),
    fun v => (h _).2.2 v (Nat.lt_succ_self _)⟩

/- HOL4: closLang_exp_enc' = closLang_exp_enc_aux ∧ MAP closLang_exp_enc' = closLang_exp_enc_aux_list ∧
  MAP (pair_enc' num_enc' closLang_exp_enc') = closLang_exp_enc_aux_list1 -/
theorem closLang_exp_enc_aux_thm :
    closLang_exp_enc' = closLang_exp_enc_aux ∧
      MAP closLang_exp_enc' = closLang_exp_enc_aux_list ∧
        MAP (pair_enc' num_enc' closLang_exp_enc') = closLang_exp_enc_aux_list1 := by
  have h (e : closLang.exp) : closLang_exp_enc' e = closLang_exp_enc_aux e := by
    induction e using closLang.exp.rec
      (motive_2 := fun es => MAP closLang_exp_enc' es = closLang_exp_enc_aux_list es)
      (motive_3 := fun es => MAP (pair_enc' num_enc' closLang_exp_enc') es = closLang_exp_enc_aux_list1 es)
      (motive_4 := fun p => closLang_exp_enc' p.2 = closLang_exp_enc_aux p.2)
    all_goals simp [closLang_exp_enc', closLang_exp_enc_aux, closLang_exp_enc_aux_list,
      closLang_exp_enc_aux_list1, pair_enc',
      num_tree_enc_dec.list_enc', MAP, *]
  rw [funext h]
  refine ⟨rfl, ?_, ?_⟩
  · funext es
    induction es <;> simp [MAP, closLang_exp_enc_aux_list, *]
  · funext es
    induction es with
    | nil => rfl
    | cons p es ih => cases p; simp [MAP, pair_enc', closLang_exp_enc_aux_list1, ih]

/- HOL4: clos_known_val_approx_enc' = val_approx_enc_aux ∧ MAP clos_known_val_approx_enc' = val_approx_enc_aux_list -/
theorem val_approx_enc_aux_thm :
    clos_known_val_approx_enc' = val_approx_enc_aux ∧ MAP clos_known_val_approx_enc' = val_approx_enc_aux_list := by
  have h (e : clos_known.val_approx) : clos_known_val_approx_enc' e = val_approx_enc_aux e := by
    induction e using clos_known.val_approx.rec
      (motive_2 := fun es => MAP clos_known_val_approx_enc' es = val_approx_enc_aux_list es)
    all_goals simp [clos_known_val_approx_enc', val_approx_enc_aux, val_approx_enc_aux_list,
      num_tree_enc_dec.list_enc', MAP, *]
  rw [funext h]
  refine ⟨rfl, ?_⟩
  funext es
  induction es <;> simp [MAP, val_approx_enc_aux_list, *]

/- HOL4: ∀a offset i. offset_ok a offset i ⇔ (let (min,max) = offset in min ≤ i ∧ i ≤ max ∧ i % &(2 ** a) = 0) -/
theorem offset_ok_cv_def (a : Nat) (offset : Int × Int) (i : Int) :
    offset_ok a offset i =
      let (min, max) := offset;
      min ≤ i ∧ i ≤ max ∧ int_mod i (int_of_num (2 ^ a)) = int_of_num 0 := by
  rcases offset with ⟨lo, hi⟩
  have hp : 0 < (2 : Nat) ^ a := Nat.pow_pos (by decide)
  have hn : int_of_num (2 ^ a) ≠ 0 := by unfold int_of_num; omega
  rw [offset_ok]
  dsimp only
  rw [int_mod, if_neg hn, Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg _)]
  have hd : int_divides (int_of_num (2 ^ a)) i ↔ int_of_num (2 ^ a) ∣ i := by
    constructor <;> rintro ⟨k,hk⟩ <;> exact ⟨k, hk.trans (Int.mul_comm _ _)⟩
  rw [show int_divides (↑((2 : Nat) ^ a)) i = (int_of_num (2 ^ a) ∣ i) from propext hd,
      Int.dvd_iff_emod_eq_zero]
  rfl

/- HOL4: ∀a offset i. asm_offset_ok_pre a offset i -/
theorem asm_offset_ok_pre_thm (a : Nat) (offset : Int × Int) (i : Int) : asm_offset_ok_pre a offset i := by
  constructor
  intros
  have h : 0 < (2 : Nat) ^ a := Nat.pow_pos (by decide)
  unfold int_of_num
  omega

/- HOL4: ∀pos v. lab_to_target_upd_lab_len_pre pos v -/
theorem lab_to_target_upd_lab_len_pre_thm (pos : Nat) (v : List sec) : lab_to_target_upd_lab_len_pre pos v := by
  induction v generalizing pos with
  | nil => constructor; intros; contradiction
  | cons s ss ih =>
    constructor
    rintro _ _ ⟨⟩
    intros
    apply ih

/- HOL4: ∀nop v aux. lab_to_target_pad_section_pre nop v aux -/
theorem lab_to_target_pad_section_pre_thm (nop : List (word (Fin 8))) (v : List line) (aux : List line) :
    lab_to_target_pad_section_pre nop v aux := by
  induction v generalizing aux with
  | nil => constructor <;> intros <;> contradiction
  | cons l ls ih =>
    constructor <;> rintro _ _ ⟨⟩ <;> intros <;> apply ih

/- HOL4: <|entry_pc := ep; nbytes := nb; addr_reg := ar; addr_off := ao; reg := r; exit_pc := ex|> = shmem_info_num ep nb ar ao r ex -/
theorem to_shmem_info_num (ep : Nat) (nb : word (Fin 8)) (ar : Nat) (ao : Int) (r : Nat) (ex : Nat) :
    { entry_pc := ep, nbytes := nb, addr_reg := ar, addr_off := ao, reg := r, exit_pc := ex : shmem_info_num } =
      { entry_pc := ep, nbytes := nb, addr_reg := ar, addr_off := ao, reg := r, exit_pc := ex } := by
  rfl

/- HOL4: ∀v pos ffi_names shmem_info. lab_to_target_get_shmem_info_pre v pos ffi_names shmem_info -/
theorem lab_to_target_get_shmem_info_pre_thm (v : List sec) (pos : Nat) (ffi_names : List ffiname) (shmem_info : List shmem_info_num) :
    lab_to_target_get_shmem_info_pre v pos ffi_names shmem_info := by
  induction v using WellFounded.induction
      (_root_.measure (fun xs : List sec => sizeOf xs)).wf generalizing pos ffi_names shmem_info with
  | h v ih =>
    constructor <;> intros <;> subst_vars <;> apply ih <;> change sizeOf _ < sizeOf _
    all_goals simp <;> omega

/- HOL4: ∀bits. shift bits = if bits = 32 then 2 else 3 -/
theorem shift_def (bits : Nat) : word_shift bits = if bits = 32 then 2 else 3 := by
  rfl

/- HOL4: splitAtPki p k xs = split_at_pki p k xs 0 [] -/
theorem split_at_pki_thm {α β : Type} (p : Nat → α → Prop) (k : List α → List α → β) (xs : List α) :
    splitAtPki p k xs = split_at_pki p k xs 0 [] := by
  have h (ys : List α) (i : Nat) (acc : List α) :
      splitAtPki (fun j => p (i + j)) (fun a b => k (REVERSE acc ++ a) b) ys =
        split_at_pki p k ys i acc := by
    induction ys generalizing i acc with
    | nil => simp [splitAtPki, split_at_pki]
    | cons y ys ih =>
      rw [splitAtPki, split_at_pki]
      simp only [Nat.add_zero, List.append_nil]
      split
      · rfl
      · rw [← ih]
        simp [Function.comp_def, REVERSE, Nat.add_assoc, Nat.add_comm 1]
  simpa [REVERSE] using h xs 0 []

/- HOL4: MAP (f ## g) = map_pair f g -/
theorem map_pair_thm {α β γ δ : Type} (f : α → γ) (g : β → δ) : MAP (PAIR_MAP f g) = map_pair f g := by
  funext xs
  induction xs with
  | nil => rfl
  | cons xy xs ih => cases xy; rw [map_pair, ← ih]; rfl

/- HOL4: max_var_exp_list [] = 0 ∧ ∀e es. max_var_exp_list (e::es) = MAX (max_var_exp e) (max_var_exp_list es) -/
theorem max_var_exp_list_thm :
    max_var_exp_list [] = 0 ∧
      ∀ (e : wordLang.exp) (es : List wordLang.exp),
        max_var_exp_list (e :: es) = MAX (max_var_exp e) (max_var_exp_list es) := by
  exact ⟨rfl, fun _ _ => rfl⟩

/- HOL4: (∀num. max_var_exp (Var num) = num) ∧ (∀exp. max_var_exp (Load exp) = max_var_exp exp) ∧
  (∀wop ls. max_var_exp (Op wop ls) = max_var_exp_list ls) ∧
  (∀sh exp2 exp1. max_var_exp (Shift sh exp1 exp2) = MAX (max_var_exp exp1) (max_var_exp exp2)) ∧
  (∀v. max_var_exp (Const v) = 0) ∧ (∀v2. max_var_exp (Lookup v2) = 0) ∧ max_var_exp_list [] = 0 ∧
  ∀e es. max_var_exp_list (e::es) = MAX (max_var_exp e) (max_var_exp_list es) -/
theorem max_var_exp_eq :
    (∀ (num : Nat), max_var_exp (Var num) = num) ∧
      (∀ (exp : wordLang.exp), max_var_exp (wordLang.Load exp) = max_var_exp exp) ∧
        (∀ (wop : binop) (ls : List wordLang.exp), max_var_exp (Op wop ls) = max_var_exp_list ls) ∧
          (∀ (sh : shift) (exp2 exp1 : wordLang.exp),
              max_var_exp (wordLang.Shift sh exp1 exp2) = MAX (max_var_exp exp1) (max_var_exp exp2)) ∧
            (∀ (v : Int), max_var_exp (wordLang.Const v) = 0) ∧
              (∀ (v2 : store_name), max_var_exp (Lookup v2) = 0) ∧
                max_var_exp_list [] = 0 ∧
                  ∀ (e : wordLang.exp) (es : List wordLang.exp),
                    max_var_exp_list (e :: es) = MAX (max_var_exp e) (max_var_exp_list es) := by
  have h (es : List wordLang.exp) : wordLang.Aux.max_var_exps es = max_var_exp_list es := by
    induction es with
    | nil => rfl
    | cons e es ih => rw [wordLang.Aux.max_var_exps, max_var_exp_list_thm.2, ih]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, max_var_exp_list_thm⟩ <;> intros <;> simp [max_var_exp, h]

/- HOL4: check_partial_col' colour [] t ft = SOME (t,ft) ∧
  check_partial_col' colour (x::xs) t ft =
  case lookup x t of
    NONE =>
      (case lookup (total_colour colour x) ft of
         NONE => check_partial_col' colour xs (insert x () t) (insert (total_colour colour x) () ft)
       | SOME v => NONE)
  | SOME v1 => check_partial_col' colour xs t ft -/
theorem check_partial_col'_eq (colour : spt Nat) (t : spt Unit) (ft : spt Unit) (x : Nat) (xs : List Nat) :
    check_partial_col' colour [] t ft = some (t, ft) ∧
      check_partial_col' colour (x :: xs) t ft =
        match lookup x t with
        | none =>
          (match lookup (total_colour colour x) ft with
          | none =>
            check_partial_col' colour xs (sptree.insert x () t)
              (sptree.insert (total_colour colour x) () ft)
          | some _ => none)
        | some _ => check_partial_col' colour xs t ft := by
  unfold check_partial_col'
  constructor
  · rw [reg_alloc.check_partial_col]
  · rw [reg_alloc.check_partial_col]
    cases lookup x t <;> rfl

/- HOL4: check_col' colour t =
  (let
     names = MAP (total_colour colour ∘ FST) (toAList t)
   in
     if ALL_DISTINCT names then SOME (t,fromAList (MAP (λx. (x,())) names)) else NONE) -/
theorem check_col'_eq {α : Type} (colour : spt Nat) (t : spt α) :
    check_col' colour t =
      let names := MAP (total_colour colour ∘ Prod.fst) (toAList t);
      if ALL_DISTINCT names then some (t, fromAList (MAP (fun x => (x, ())) names)) else none := by
  rfl

/- HOL4: check_clash_tree' colour (Delta w r) live flive =
  (case check_partial_col' colour w live flive of
     NONE => NONE
   | SOME v =>
     (let
        del_w = numset_list_delete w live;
        fdel_w = numset_list_delete (MAP (total_colour colour) w) flive
      in
        check_partial_col' colour r del_w fdel_w)) ∧ check_clash_tree' colour (Set t) live flive = check_col' colour t ∧
  check_clash_tree' colour (Branch topt t1 t2) live flive =
  (case check_clash_tree' colour t1 live flive of
     NONE => NONE
   | SOME (t1_out,ft1_out) =>
     case check_clash_tree' colour t2 live flive of
       NONE => NONE
     | SOME (t2_out,ft2_out) =>
       case topt of
         NONE => check_partial_col' colour (MAP FST (toAList (difference t2_out t1_out))) t1_out ft1_out
       | SOME t => check_col' colour t) ∧
  check_clash_tree' colour (Seq t1 t2) live flive =
  case check_clash_tree' colour t2 live flive of
    NONE => NONE
  | SOME (t2_out,ft2_out) => check_clash_tree' colour t1 t2_out ft2_out -/
theorem check_clash_tree'_eq (colour : spt Nat) (w : List Nat) (r : List Nat) (live : spt Unit) (flive : spt Unit) (t : spt Unit) (topt : Option (spt Unit)) (t1 : clash_tree) (t2 : clash_tree) :
    (check_clash_tree' colour (Delta w r) live flive =
        match check_partial_col' colour w live flive with
        | none => none
        | some _ =>
          let del_w := numset_list_delete w live;
          let fdel_w := numset_list_delete (MAP (total_colour colour) w) flive;
          check_partial_col' colour r del_w fdel_w) ∧
      check_clash_tree' colour (reg_alloc.Set t) live flive = check_col' colour t ∧
        (check_clash_tree' colour (Branch topt t1 t2) live flive =
            match check_clash_tree' colour t1 live flive with
            | none => none
            | some v1 =>
              match v1 with
              | (t1_out, ft1_out) =>
                match check_clash_tree' colour t2 live flive with
                | none => none
                | some v =>
                  match v with
                  | (t2_out, _) =>
                    match topt with
                    | none => check_partial_col' colour (MAP Prod.fst (toAList (difference t2_out t1_out))) t1_out ft1_out
                    | some t => check_col' colour t) ∧
          check_clash_tree' colour (reg_alloc.Seq t1 t2) live flive =
            match check_clash_tree' colour t2 live flive with
            | none => none
            | some v =>
              match v with
              | (t2_out, ft2_out) => check_clash_tree' colour t1 t2_out ft2_out := by
  unfold check_clash_tree' check_partial_col' check_col'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [reg_alloc.check_clash_tree]
  all_goals
    first
    | (cases reg_alloc.check_partial_col (total_colour colour) w live flive <;> rfl)
    | (rcases ht₁ : reg_alloc.check_clash_tree (total_colour colour) t1 live flive with _ | ⟨a, b⟩ <;>
       rcases ht₂ : reg_alloc.check_clash_tree (total_colour colour) t2 live flive with _ | ⟨c, d⟩ <;>
       cases topt <;> rfl)

/- HOL4: apply_colour' colour Skip = Skip ∧
  apply_colour' colour (Move pri ls) =
  Move pri (ZIP (MAP (total_colour colour ∘ FST) ls,MAP (total_colour colour ∘ SND) ls)) ∧
  apply_colour' colour (Inst i) = Inst (apply_colour_inst' colour i) ∧
  apply_colour' colour (Assign num exp) = Assign (total_colour colour num) (apply_colour_exp' colour exp) ∧
  apply_colour' colour (Get num store) = Get (total_colour colour num) store ∧
  apply_colour' colour (Store exp num) = Store (apply_colour_exp' colour exp) (total_colour colour num) ∧
  apply_colour' colour (Call ret dest args h) =
  (let
     ret' =
       case ret of
         NONE => NONE
       | SOME (vs,cutset,ret_handler,l1,l2) =>
         SOME (MAP (total_colour colour) vs,apply_nummaps_key' colour cutset,apply_colour' colour ret_handler,l1,l2);
     args' = MAP (total_colour colour) args;
     h' = case h of NONE => NONE | SOME (v,prog,l1,l2) => SOME (total_colour colour v,apply_colour' colour prog,l1,l2)
   in
     Call ret' dest args' h') ∧
  apply_colour' colour (Seq s1 s2) = Seq (apply_colour' colour s1) (apply_colour' colour s2) ∧
  apply_colour' colour (MustTerminate s1) = MustTerminate (apply_colour' colour s1) ∧
  apply_colour' colour (If cmp r1 ri e2 e3) =
  If cmp (total_colour colour r1) (apply_colour_imm' colour ri) (apply_colour' colour e2) (apply_colour' colour e3) ∧
  apply_colour' colour (Install r1 r2 r3 r4 r5 numset) =
  Install (total_colour colour r1) (total_colour colour r2) (total_colour colour r3) (total_colour colour r4)
    (total_colour colour r5) (apply_nummaps_key' colour numset) ∧
  apply_colour' colour (DataBufferWrite r1 r2) = DataBufferWrite (total_colour colour r1) (total_colour colour r2) ∧
  apply_colour' colour (FFI ffi_index ptr1 len1 ptr2 len2 numset) =
  FFI ffi_index (total_colour colour ptr1) (total_colour colour len1) (total_colour colour ptr2)
    (total_colour colour len2) (apply_nummaps_key' colour numset) ∧
  apply_colour' colour (LocValue r l1) = LocValue (total_colour colour r) l1 ∧
  apply_colour' colour (Alloc num numset) = Alloc (total_colour colour num) (apply_nummaps_key' colour numset) ∧
  apply_colour' colour (StoreConsts a b c d ws) =
  StoreConsts (total_colour colour a) (total_colour colour b) (total_colour colour c) (total_colour colour d) ws ∧
  apply_colour' colour (Raise num) = Raise (total_colour colour num) ∧
  apply_colour' colour (Return num1 nums) = Return (total_colour colour num1) (MAP (total_colour colour) nums) ∧
  apply_colour' colour Tick = Tick ∧ apply_colour' colour (Set n exp) = Set n (apply_colour_exp' colour exp) ∧
  apply_colour' colour (OpCurrHeap b n1 n2) = OpCurrHeap b (total_colour colour n1) (total_colour colour n2) ∧
  apply_colour' colour (ShareInst op v exp) = ShareInst op (total_colour colour v) (apply_colour_exp' colour exp) ∧
  apply_colour' colour (Loop names body exit_names) =
  Loop (apply_nummap_key' colour names) (apply_colour' colour body) (apply_nummap_key' colour exit_names) ∧
  apply_colour' colour (PtrEq dst v1 v2 tw fw) =
  PtrEq (total_colour colour dst) (total_colour colour v1) (total_colour colour v2) tw fw ∧
  apply_colour' colour (Break v45) = Break v45 ∧ apply_colour' colour (Continue v46) = Continue v46 -/
theorem apply_colour'_eq (colour : spt Nat) (pri : Nat) (ls : List (Nat × Nat)) (i : inst) (num : Nat) (exp : wordLang.exp) (store : store_name) (ret : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (dest : Option Nat) (args : List Nat) (h : Option (Nat × wordLang.prog × Nat × Nat)) (s1 : wordLang.prog) (s2 : wordLang.prog) (cmp : asm.cmp) (r1 : Nat) (ri : reg_imm) (e2 : wordLang.prog) (e3 : wordLang.prog) (r2 : Nat) (r3 : Nat) (r4 : Nat) (r5 : Nat) (numset : spt Unit × spt Unit) (ffi_index : mlstring) (ptr1 : Nat) (len1 : Nat) (ptr2 : Nat) (len2 : Nat) (r : Nat) (l1 : Nat) (a : Nat) (b : Nat) (c : Nat) (d : Nat) (ws : List (Prop × Int)) (num1 : Nat) (nums : List Nat) (n : store_name) :
    ∀ (b_1 : binop) (n1 n2 : Nat) (op : memop) (v : Nat) (names : spt Unit) (body : wordLang.prog) (exit_names : spt Unit)
      (dst v1 v2 : Nat) (tw fw : Int) (v45 v46 : Nat),
      apply_colour' colour wordLang.Skip = wordLang.Skip ∧
        apply_colour' colour (Move pri ls) =
            Move pri (ZIP (MAP (total_colour colour ∘ Prod.fst) ls, MAP (total_colour colour ∘ Prod.snd) ls)) ∧
          apply_colour' colour (Inst i) = Inst (apply_colour_inst' colour i) ∧
            apply_colour' colour (Assign num exp) = Assign (total_colour colour num) (apply_colour_exp' colour exp) ∧
              apply_colour' colour (Get num store) = Get (total_colour colour num) store ∧
                apply_colour' colour (wordLang.Store exp num) =
                    wordLang.Store (apply_colour_exp' colour exp) (total_colour colour num) ∧
                  (apply_colour' colour (Call ret dest args h) =
                      let ret' :=
                        match ret with
                        | none => none
                        | some v =>
                          match v with
                          | (vs, v2) =>
                            match v2 with
                            | (cutset, v4) =>
                              match v4 with
                              | (ret_handler, v6) =>
                                match v6 with
                                | (l1, l2) =>
                                  some
                                    (MAP (total_colour colour) vs, apply_nummaps_key' colour cutset,
                                      apply_colour' colour ret_handler, l1, l2);
                      let args' := MAP (total_colour colour) args;
                      let h' :=
                        match h with
                        | none => none
                        | some v1 =>
                          match v1 with
                          | (v, v3) =>
                            match v3 with
                            | (prog, v5) =>
                              match v5 with
                              | (l1, l2) => some (total_colour colour v, apply_colour' colour prog, l1, l2);
                      Call ret' dest args' h') ∧
                    apply_colour' colour (wordLang.Seq s1 s2) =
                        wordLang.Seq (apply_colour' colour s1) (apply_colour' colour s2) ∧
                      apply_colour' colour (MustTerminate s1) = MustTerminate (apply_colour' colour s1) ∧
                        apply_colour' colour (If cmp r1 ri e2 e3) =
                            If cmp (total_colour colour r1) (apply_colour_imm' colour ri) (apply_colour' colour e2)
                              (apply_colour' colour e3) ∧
                          apply_colour' colour (Install r1 r2 r3 r4 r5 numset) =
                              Install (total_colour colour r1) (total_colour colour r2) (total_colour colour r3)
                                (total_colour colour r4) (total_colour colour r5) (apply_nummaps_key' colour numset) ∧
                            apply_colour' colour (DataBufferWrite r1 r2) =
                                DataBufferWrite (total_colour colour r1) (total_colour colour r2) ∧
                              apply_colour' colour (FFI ffi_index ptr1 len1 ptr2 len2 numset) =
                                  FFI ffi_index (total_colour colour ptr1) (total_colour colour len1)
                                    (total_colour colour ptr2) (total_colour colour len2)
                                    (apply_nummaps_key' colour numset) ∧
                                apply_colour' colour (LocValue r l1) = LocValue (total_colour colour r) l1 ∧
                                  apply_colour' colour (Alloc num numset) =
                                      Alloc (total_colour colour num) (apply_nummaps_key' colour numset) ∧
                                    apply_colour' colour (StoreConsts a b c d ws) =
                                        StoreConsts (total_colour colour a) (total_colour colour b)
                                          (total_colour colour c) (total_colour colour d) ws ∧
                                      apply_colour' colour (Raise num) = Raise (total_colour colour num) ∧
                                        apply_colour' colour (Return num1 nums) =
                                            Return (total_colour colour num1) (MAP (total_colour colour) nums) ∧
                                          apply_colour' colour Tick = Tick ∧
                                            apply_colour' colour (wordLang.Set n exp) =
                                                wordLang.Set n (apply_colour_exp' colour exp) ∧
                                              apply_colour' colour (OpCurrHeap b_1 n1 n2) =
                                                  OpCurrHeap b_1 (total_colour colour n1) (total_colour colour n2) ∧
                                                apply_colour' colour (ShareInst op v exp) =
                                                    ShareInst op (total_colour colour v) (apply_colour_exp' colour exp) ∧
                                                  apply_colour' colour (Loop names body exit_names) =
                                                      Loop (apply_nummap_key' colour names) (apply_colour' colour body)
                                                        (apply_nummap_key' colour exit_names) ∧
                                                    apply_colour' colour (PtrEq dst v1 v2 tw fw) =
                                                        PtrEq (total_colour colour dst) (total_colour colour v1)
                                                          (total_colour colour v2) tw fw ∧
                                                      apply_colour' colour (Break v45) = Break v45 ∧
                                                        apply_colour' colour (Continue v46) = Continue v46 := by
  intros
  unfold apply_colour'
  repeat' apply And.intro
  all_goals
    first
    | exact Aux.M16PartI.colour_move _ _ _
    | exact Aux.M12PartA.apply_colour_Seq _ _ _
    | exact Aux.M12PartA.apply_colour_MustTerminate _ _
    | exact Aux.M12PartA.apply_colour_If _ _ _ _ _ _
    | exact Aux.M12PartA.apply_colour_Loop _ _ _ _
    | (rw [Aux.M12PartA.apply_colour_Call]
       rcases ret with _ | ⟨vs, cuts, rh, l, l'⟩ <;> rcases h with _ | ⟨v, hp, l₁, l₂⟩ <;> rfl)
    | (rw [Aux.M16PartI.colour_step]; rfl)

/- HOL4: apply_colour_inst' colour Skip = Skip ∧ apply_colour_inst' colour (Const reg w) = Const (total_colour colour reg) w ∧
  apply_colour_inst' colour (Arith (Binop bop r1 r2 ri)) =
  Arith (Binop bop (total_colour colour r1) (total_colour colour r2) (apply_colour_imm' colour ri)) ∧
  apply_colour_inst' colour (Arith (Shift shift r1 r2 ri)) =
  Arith (Shift shift (total_colour colour r1) (total_colour colour r2) (apply_colour_imm' colour ri)) ∧
  apply_colour_inst' colour (Arith (Div r1 r2 r3)) =
  Arith (Div (total_colour colour r1) (total_colour colour r2) (total_colour colour r3)) ∧
  apply_colour_inst' colour (Arith (AddCarry r1 r2 r3 r4)) =
  Arith (AddCarry (total_colour colour r1) (total_colour colour r2) (total_colour colour r3) (total_colour colour r4)) ∧
  apply_colour_inst' colour (Arith (AddOverflow r1 r2 r3 r4)) =
  Arith
    (AddOverflow (total_colour colour r1) (total_colour colour r2) (total_colour colour r3) (total_colour colour r4)) ∧
  apply_colour_inst' colour (Arith (SubOverflow r1 r2 r3 r4)) =
  Arith
    (SubOverflow (total_colour colour r1) (total_colour colour r2) (total_colour colour r3) (total_colour colour r4)) ∧
  apply_colour_inst' colour (Arith (IMul rd ra rb ro)) =
  Arith (IMul (total_colour colour rd) (total_colour colour ra) (total_colour colour rb) (total_colour colour ro)) ∧
  apply_colour_inst' colour (Arith (IDiv rq rr ra rb)) =
  Arith (IDiv (total_colour colour rq) (total_colour colour rr) (total_colour colour ra) (total_colour colour rb)) ∧
  apply_colour_inst' colour (Arith (LongMul r1 r2 r3 r4)) =
  Arith (LongMul (total_colour colour r1) (total_colour colour r2) (total_colour colour r3) (total_colour colour r4)) ∧
  apply_colour_inst' colour (Arith (LongDiv r1 r2 r3 r4 r5)) =
  Arith
    (LongDiv (total_colour colour r1) (total_colour colour r2) (total_colour colour r3) (total_colour colour r4)
       (total_colour colour r5)) ∧
  apply_colour_inst' colour (Mem Load r (Addr a w)) = Mem Load (total_colour colour r) (Addr (total_colour colour a) w) ∧
  apply_colour_inst' colour (Mem Store r (Addr a w)) =
  Mem Store (total_colour colour r) (Addr (total_colour colour a) w) ∧
  apply_colour_inst' colour (Mem Load32 r (Addr a w)) =
  Mem Load32 (total_colour colour r) (Addr (total_colour colour a) w) ∧
  apply_colour_inst' colour (Mem Store32 r (Addr a w)) =
  Mem Store32 (total_colour colour r) (Addr (total_colour colour a) w) ∧
  apply_colour_inst' colour (Mem Load8 r (Addr a w)) =
  Mem Load8 (total_colour colour r) (Addr (total_colour colour a) w) ∧
  apply_colour_inst' colour (Mem Store8 r (Addr a w)) =
  Mem Store8 (total_colour colour r) (Addr (total_colour colour a) w) ∧
  apply_colour_inst' colour (FP (FPLess r f1 f2)) = FP (FPLess (total_colour colour r) f1 f2) ∧
  apply_colour_inst' colour (FP (FPLessEqual r f1 f2)) = FP (FPLessEqual (total_colour colour r) f1 f2) ∧
  apply_colour_inst' colour (FP (FPEqual r f1 f2)) = FP (FPEqual (total_colour colour r) f1 f2) ∧
  apply_colour_inst' colour (FP (FPMovToReg r1 r2 d)) =
  FP (FPMovToReg (total_colour colour r1) (total_colour colour r2) d) ∧
  apply_colour_inst' colour (FP (FPMovFromReg d r1 r2)) =
  FP (FPMovFromReg d (total_colour colour r1) (total_colour colour r2)) ∧
  apply_colour_inst' colour (Mem Load16 v6 (Addr v96 v97)) = Mem Load16 v6 (Addr v96 v97) ∧
  apply_colour_inst' colour (Mem Store16 v6 (Addr v96 v97)) = Mem Store16 v6 (Addr v96 v97) ∧
  apply_colour_inst' colour (FP (FPAbs v109 v110)) = FP (FPAbs v109 v110) ∧
  apply_colour_inst' colour (FP (FPNeg v111 v112)) = FP (FPNeg v111 v112) ∧
  apply_colour_inst' colour (FP (FPSqrt v113 v114)) = FP (FPSqrt v113 v114) ∧
  apply_colour_inst' colour (FP (FPAdd v115 v116 v117)) = FP (FPAdd v115 v116 v117) ∧
  apply_colour_inst' colour (FP (FPSub v118 v119 v120)) = FP (FPSub v118 v119 v120) ∧
  apply_colour_inst' colour (FP (FPMul v121 v122 v123)) = FP (FPMul v121 v122 v123) ∧
  apply_colour_inst' colour (FP (FPDiv v124 v125 v126)) = FP (FPDiv v124 v125 v126) ∧
  apply_colour_inst' colour (FP (FPFma v127 v128 v129)) = FP (FPFma v127 v128 v129) ∧
  apply_colour_inst' colour (FP (FPMov v130 v131)) = FP (FPMov v130 v131) ∧
  apply_colour_inst' colour (FP (FPToInt v138 v139)) = FP (FPToInt v138 v139) ∧
  apply_colour_inst' colour (FP (FPFromInt v140 v141)) = FP (FPFromInt v140 v141) -/
theorem apply_colour_inst'_eq (colour : spt Nat) (reg : Nat) (w : Int) (bop : binop) (r1 : Nat) (r2 : Nat) (ri : reg_imm) (shift : ast.shift) (r3 : Nat) (r4 : Nat) (rd : Nat) (ra : Nat) (rb : Nat) (ro : Nat) (rq : Nat) (rr : Nat) (r5 : Nat) (r : Nat) (a : Nat) (f1 : Nat) (f2 : Nat) (d : Nat) (v6 : Nat) (v96 : Nat) (v97 : Int) (v109 : Nat) (v110 : Nat) (v111 : Nat) (v112 : Nat) (v113 : Nat) (v114 : Nat) (v115 : Nat) (v116 : Nat) (v117 : Nat) (v118 : Nat) (v119 : Nat) (v120 : Nat) (v121 : Nat) (v122 : Nat) (v123 : Nat) (v124 : Nat) (v125 : Nat) (v126 : Nat) (v127 : Nat) (v128 : Nat) (v129 : Nat) (v130 : Nat) (v131 : Nat) (v138 : Nat) (v139 : Nat) (v140 : Nat) (v141 : Nat) :
    apply_colour_inst' colour asm.Skip = asm.Skip ∧
      apply_colour_inst' colour (asm.Const reg w) = asm.Const (total_colour colour reg) w ∧
        apply_colour_inst' colour (Arith (Binop bop r1 r2 ri)) =
            Arith (Binop bop (total_colour colour r1) (total_colour colour r2) (apply_colour_imm' colour ri)) ∧
          apply_colour_inst' colour (Arith (asm.Shift shift r1 r2 ri)) =
              Arith (asm.Shift shift (total_colour colour r1) (total_colour colour r2) (apply_colour_imm' colour ri)) ∧
            apply_colour_inst' colour (Arith (asm.Div r1 r2 r3)) =
                Arith (asm.Div (total_colour colour r1) (total_colour colour r2) (total_colour colour r3)) ∧
              apply_colour_inst' colour (Arith (AddCarry r1 r2 r3 r4)) =
                  Arith
                    (AddCarry (total_colour colour r1) (total_colour colour r2) (total_colour colour r3)
                      (total_colour colour r4)) ∧
                apply_colour_inst' colour (Arith (AddOverflow r1 r2 r3 r4)) =
                    Arith
                      (AddOverflow (total_colour colour r1) (total_colour colour r2) (total_colour colour r3)
                        (total_colour colour r4)) ∧
                  apply_colour_inst' colour (Arith (SubOverflow r1 r2 r3 r4)) =
                      Arith
                        (SubOverflow (total_colour colour r1) (total_colour colour r2) (total_colour colour r3)
                          (total_colour colour r4)) ∧
                    apply_colour_inst' colour (Arith (IMul rd ra rb ro)) =
                        Arith
                          (IMul (total_colour colour rd) (total_colour colour ra) (total_colour colour rb)
                            (total_colour colour ro)) ∧
                      apply_colour_inst' colour (Arith (IDiv rq rr ra rb)) =
                          Arith
                            (IDiv (total_colour colour rq) (total_colour colour rr) (total_colour colour ra)
                              (total_colour colour rb)) ∧
                        apply_colour_inst' colour (Arith (LongMul r1 r2 r3 r4)) =
                            Arith
                              (LongMul (total_colour colour r1) (total_colour colour r2) (total_colour colour r3)
                                (total_colour colour r4)) ∧
                          apply_colour_inst' colour (Arith (LongDiv r1 r2 r3 r4 r5)) =
                              Arith
                                (LongDiv (total_colour colour r1) (total_colour colour r2) (total_colour colour r3)
                                  (total_colour colour r4) (total_colour colour r5)) ∧
                            apply_colour_inst' colour (Mem asm.Load r (Addr a w)) =
                                Mem asm.Load (total_colour colour r) (Addr (total_colour colour a) w) ∧
                              apply_colour_inst' colour (Mem asm.Store r (Addr a w)) =
                                  Mem asm.Store (total_colour colour r) (Addr (total_colour colour a) w) ∧
                                apply_colour_inst' colour (Mem Load32 r (Addr a w)) =
                                    Mem Load32 (total_colour colour r) (Addr (total_colour colour a) w) ∧
                                  apply_colour_inst' colour (Mem Store32 r (Addr a w)) =
                                      Mem Store32 (total_colour colour r) (Addr (total_colour colour a) w) ∧
                                    apply_colour_inst' colour (Mem Load8 r (Addr a w)) =
                                        Mem Load8 (total_colour colour r) (Addr (total_colour colour a) w) ∧
                                      apply_colour_inst' colour (Mem Store8 r (Addr a w)) =
                                          Mem Store8 (total_colour colour r) (Addr (total_colour colour a) w) ∧
                                        apply_colour_inst' colour (FP (FPLess r f1 f2)) =
                                            FP (FPLess (total_colour colour r) f1 f2) ∧
                                          apply_colour_inst' colour (FP (FPLessEqual r f1 f2)) =
                                              FP (FPLessEqual (total_colour colour r) f1 f2) ∧
                                            apply_colour_inst' colour (FP (FPEqual r f1 f2)) =
                                                FP (FPEqual (total_colour colour r) f1 f2) ∧
                                              apply_colour_inst' colour (FP (FPMovToReg r1 r2 d)) =
                                                  FP (FPMovToReg (total_colour colour r1) (total_colour colour r2) d) ∧
                                                apply_colour_inst' colour (FP (FPMovFromReg d r1 r2)) =
                                                    FP
                                                      (FPMovFromReg d (total_colour colour r1) (total_colour colour r2)) ∧
                                                  apply_colour_inst' colour (Mem Load16 v6 (Addr v96 v97)) =
                                                      Mem Load16 v6 (Addr v96 v97) ∧
                                                    apply_colour_inst' colour (Mem Store16 v6 (Addr v96 v97)) =
                                                        Mem Store16 v6 (Addr v96 v97) ∧
                                                      apply_colour_inst' colour (FP (FPAbs v109 v110)) =
                                                          FP (FPAbs v109 v110) ∧
                                                        apply_colour_inst' colour (FP (FPNeg v111 v112)) =
                                                            FP (FPNeg v111 v112) ∧
                                                          apply_colour_inst' colour (FP (FPSqrt v113 v114)) =
                                                              FP (FPSqrt v113 v114) ∧
                                                            apply_colour_inst' colour (FP (FPAdd v115 v116 v117)) =
                                                                FP (FPAdd v115 v116 v117) ∧
                                                              apply_colour_inst' colour (FP (FPSub v118 v119 v120)) =
                                                                  FP (FPSub v118 v119 v120) ∧
                                                                apply_colour_inst' colour (FP (FPMul v121 v122 v123)) =
                                                                    FP (FPMul v121 v122 v123) ∧
                                                                  apply_colour_inst' colour (FP (FPDiv v124 v125 v126)) =
                                                                      FP (FPDiv v124 v125 v126) ∧
                                                                    apply_colour_inst' colour
                                                                          (FP (FPFma v127 v128 v129)) =
                                                                        FP (FPFma v127 v128 v129) ∧
                                                                      apply_colour_inst' colour (FP (FPMov v130 v131)) =
                                                                          FP (FPMov v130 v131) ∧
                                                                        apply_colour_inst' colour
                                                                              (FP (FPToInt v138 v139)) =
                                                                            FP (FPToInt v138 v139) ∧
                                                                          apply_colour_inst' colour
                                                                              (FP (FPFromInt v140 v141)) =
                                                                            FP (FPFromInt v140 v141) := by
  repeat' apply And.intro
  all_goals rfl

/- HOL4: apply_colour_imm' colour (Reg n) = Reg (total_colour colour n) ∧ apply_colour_imm' colour (Imm v3) = Imm v3 -/
theorem apply_colour_imm'_eq (colour : spt Nat) (n : Nat) (v3 : Int) :
    apply_colour_imm' colour (Reg n) = Reg (total_colour colour n) ∧ apply_colour_imm' colour (Imm v3) = Imm v3 := by
  exact ⟨rfl, rfl⟩

/- HOL4: apply_nummap_key' colour names = fromAList (MAP (λ(x,y). (total_colour colour x,y)) (toAList names)) -/
theorem apply_colour_nummap_key'_eq {α : Type} (colour : spt Nat) (names : spt α) :
    apply_nummap_key' colour names = fromAList (MAP (fun (x, y) => (total_colour colour x, y)) (toAList names)) := by
  rfl

/- HOL4: apply_nummaps_key' colour names =
  (fromAList (MAP (λ(x,y). (total_colour colour x,y)) (toAList (FST names))),
   fromAList (MAP (λ(x,y). (total_colour colour x,y)) (toAList (SND names)))) -/
theorem apply_colour_nummaps_key'_eq {α β : Type} (colour : spt Nat) (names : spt α × spt β) :
    apply_nummaps_key' colour names =
      (fromAList (MAP (fun (x, y) => (total_colour colour x, y)) (toAList (Prod.fst names))),
        fromAList (MAP (fun (x, y) => (total_colour colour x, y)) (toAList (Prod.snd names)))) := by
  rfl

/- HOL4: apply_colour_exp' colour (Var num) = Var (total_colour colour num) ∧
  apply_colour_exp' colour (Load exp) = Load (apply_colour_exp' colour exp) ∧
  apply_colour_exp' colour (Op wop ls) = Op wop (apply_colour_exp'_list colour ls) ∧
  apply_colour_exp' colour (Shift sh exp nexp) = Shift sh (apply_colour_exp' colour exp) (apply_colour_exp' colour nexp) ∧
  apply_colour_exp' colour (Const v2) = Const v2 ∧ apply_colour_exp' colour (Lookup v4) = Lookup v4 ∧
  apply_colour_exp'_list f [] = [] ∧ apply_colour_exp'_list f (h::t) = apply_colour_exp' f h::apply_colour_exp'_list f t -/
theorem apply_colour_exp'_eq (colour : spt Nat) (num : Nat) (exp : wordLang.exp) (wop : binop) (ls : List wordLang.exp) (sh : shift) (nexp : wordLang.exp) (v2 : Int) (v4 : store_name) (f : spt Nat) (h : wordLang.exp) (t : List wordLang.exp) :
    apply_colour_exp' colour (Var num) = Var (total_colour colour num) ∧
      apply_colour_exp' colour (wordLang.Load exp) = wordLang.Load (apply_colour_exp' colour exp) ∧
        apply_colour_exp' colour (Op wop ls) = Op wop (apply_colour_exp'_list colour ls) ∧
          apply_colour_exp' colour (wordLang.Shift sh exp nexp) =
              wordLang.Shift sh (apply_colour_exp' colour exp) (apply_colour_exp' colour nexp) ∧
            apply_colour_exp' colour (wordLang.Const v2) = wordLang.Const v2 ∧
              apply_colour_exp' colour (Lookup v4) = Lookup v4 ∧
                apply_colour_exp'_list f [] = [] ∧
                  apply_colour_exp'_list f (h :: t) = apply_colour_exp' f h :: apply_colour_exp'_list f t := by
  simp [apply_colour_exp', apply_colour_exp'_list, word_alloc.apply_colour_exp, MAP]

/- HOL4: (every_stack_var' m (FFI ffi_index cptr clen ptr len names) ⇔ every_name' m names) ∧
  (every_stack_var' m (Install v0 v1 v2 v3 v4 names) ⇔ every_name' m names) ∧
  (every_stack_var' m (Call ret dest args h) ⇔
   case ret of
     NONE => T
   | SOME (v7,v9,v11,v12) =>
     every_name' m v9 ∧ every_stack_var' m v11 ∧ case h of NONE => T | SOME (v2,v4,v5) => every_stack_var' m v4) ∧
  (every_stack_var' m (Alloc num numset) ⇔ every_name' m numset) ∧
  (every_stack_var' m (MustTerminate s1) ⇔ every_stack_var' m s1) ∧
  (every_stack_var' m (Seq s1 s2) ⇔ every_stack_var' m s1 ∧ every_stack_var' m s2) ∧
  (every_stack_var' m (If cmp r1 ri e2 e3) ⇔ every_stack_var' m e2 ∧ every_stack_var' m e3) ∧
  (every_stack_var' m (Loop names body exit_names) ⇔ every_stack_var' m body) ∧ (every_stack_var' m Skip ⇔ T) ∧
  (every_stack_var' m (Move v14 v15) ⇔ T) ∧ (every_stack_var' m (Inst v16) ⇔ T) ∧
  (every_stack_var' m (Assign v17 v18) ⇔ T) ∧ (every_stack_var' m (Get v19 v20) ⇔ T) ∧
  (every_stack_var' m (Set v21 v22) ⇔ T) ∧ (every_stack_var' m (Store v23 v24) ⇔ T) ∧
  (every_stack_var' m (StoreConsts v42 v43 v44 v45 v46) ⇔ T) ∧ (every_stack_var' m (Raise v47) ⇔ T) ∧
  (every_stack_var' m (Return v48 v49) ⇔ T) ∧ (every_stack_var' m (Break v50) ⇔ T) ∧
  (every_stack_var' m (Continue v51) ⇔ T) ∧ (every_stack_var' m Tick ⇔ T) ∧
  (every_stack_var' m (OpCurrHeap v52 v53 v54) ⇔ T) ∧ (every_stack_var' m (LocValue v55 v56) ⇔ T) ∧
  (every_stack_var' m (DataBufferWrite v63 v64) ⇔ T) ∧ (every_stack_var' m (ShareInst v71 v72 v73) ⇔ T) ∧
  (every_stack_var' m (PtrEq v74 v75 v76 v77 v78) ⇔ T) -/
theorem every_stack_var'_eq (m : Nat) (ffi_index : mlstring) (cptr : Nat) (clen : Nat) (ptr : Nat) (len : Nat) (names : spt Unit × spt Unit) (v0 : Nat) (v1 : Nat) (v2 : Nat) (v3 : Nat) (v4 : Nat) (ret : Option (List Nat × (spt Unit × spt Unit) × wordLang.prog × Nat × Nat)) (dest : Option Nat) (args : List Nat) (h : Option (Nat × wordLang.prog × Nat × Nat)) (num : Nat) (numset : spt Unit × spt Unit) (s1 : wordLang.prog) (s2 : wordLang.prog) (cmp : asm.cmp) (r1 : Nat) (ri : reg_imm) (e2 : wordLang.prog) (e3 : wordLang.prog) :
    ∀ (names_1 : spt Unit) (body : wordLang.prog) (exit_names : spt Unit) (v14 : Nat) (v15 : List (Nat × Nat))
      (v16 : inst) (v17 : Nat) (v18 : wordLang.exp) (v19 : Nat) (v20 v21 : store_name) (v22 v23 : wordLang.exp)
      (v24 v42 v43 v44 v45 : Nat) (v46 : List (Prop × Int)) (v47 v48 : Nat) (v49 : List Nat) (v50 v51 : Nat) (v52 : binop)
      (v53 v54 v55 v56 v63 v64 : Nat) (v71 : memop) (v72 : Nat) (v73 : wordLang.exp) (v74 v75 v76 : Nat) (v77 v78 : Int),
      every_stack_var' m (FFI ffi_index cptr clen ptr len names) = every_name' m names ∧
        every_stack_var' m (Install v0 v1 v2 v3 v4 names) = every_name' m names ∧
          (every_stack_var' m (Call ret dest args h) =
              match ret with
              | none => True
              | some v6 =>
                match v6 with
                | (_, v8) =>
                  match v8 with
                  | (v9, v10) =>
                    match v10 with
                    | (v11, _) =>
                      every_name' m v9 ∧
                        every_stack_var' m v11 ∧
                          match h with
                          | none => True
                          | some v1 =>
                            match v1 with
                            | (_, v3) =>
                              match v3 with
                              | (v4, _) => every_stack_var' m v4) ∧
            every_stack_var' m (Alloc num numset) = every_name' m numset ∧
              every_stack_var' m (MustTerminate s1) = every_stack_var' m s1 ∧
                every_stack_var' m (wordLang.Seq s1 s2) = (every_stack_var' m s1 ∧ every_stack_var' m s2) ∧
                  every_stack_var' m (If cmp r1 ri e2 e3) = (every_stack_var' m e2 ∧ every_stack_var' m e3) ∧
                    every_stack_var' m (Loop names_1 body exit_names) = every_stack_var' m body ∧
                      every_stack_var' m wordLang.Skip = True ∧
                        every_stack_var' m (Move v14 v15) = True ∧
                          every_stack_var' m (Inst v16) = True ∧
                            every_stack_var' m (Assign v17 v18) = True ∧
                              every_stack_var' m (Get v19 v20) = True ∧
                                every_stack_var' m (wordLang.Set v21 v22) = True ∧
                                  every_stack_var' m (wordLang.Store v23 v24) = True ∧
                                    every_stack_var' m (StoreConsts v42 v43 v44 v45 v46) = True ∧
                                      every_stack_var' m (Raise v47) = True ∧
                                        every_stack_var' m (Return v48 v49) = True ∧
                                          every_stack_var' m (Break v50) = True ∧
                                            every_stack_var' m (Continue v51) = True ∧
                                              every_stack_var' m Tick = True ∧
                                                every_stack_var' m (OpCurrHeap v52 v53 v54) = True ∧
                                                  every_stack_var' m (LocValue v55 v56) = True ∧
                                                    every_stack_var' m (DataBufferWrite v63 v64) = True ∧
                                                      every_stack_var' m (ShareInst v71 v72 v73) = True ∧
                                                        every_stack_var' m (PtrEq v74 v75 v76 v77 v78) = True := by
  intros
  simp [every_stack_var', every_name', wordLang.every_stack_var]
  cases ret <;> cases h <;> rfl

/- HOL4: every_name' m t ⇔ EVERY (λn. m ≤ n) (MAP FST (toAList (FST t))) ∧ EVERY (λn. m ≤ n) (MAP FST (toAList (SND t))) -/
theorem every_name'_eq (m : Nat) (t : spt Unit × spt Unit) :
    every_name' m t =
      (EVERY (fun n => m ≤ n) (MAP Prod.fst (toAList (Prod.fst t))) ∧
        EVERY (fun n => m ≤ n) (MAP Prod.fst (toAList (Prod.snd t)))) := by
  rfl

/- HOL4: ∀k col_opt tree prog ls.
    oracle_colour_ok k col_opt tree prog ls =
    case col_opt of
      NONE => NONE
    | SOME col =>
      if every_even_colour col ∧ check_clash_tree' col tree LN LN ≠ NONE then
        (let
           prog = apply_colour' col prog
         in
           if every_stack_var' (2 * k) prog ∧ EVERY (λ(x,y). total_colour col x ≠ total_colour col y) ls then SOME prog
           else NONE)
      else NONE -/
theorem oracle_colour_ok_eq (k : Nat) (col_opt : Option (spt Nat)) (tree : clash_tree) (prog : wordLang.prog) (ls : List (Nat × Nat)) :
    oracle_colour_ok k col_opt tree prog ls =
      match col_opt with
      | none => none
      | some col =>
        if every_even_colour col ∧ ¬check_clash_tree' col tree LN LN = none then
          let prog := apply_colour' col prog;
          if every_stack_var' (2 * k) prog ∧ EVERY (fun (x, y) => ¬total_colour col x = total_colour col y) ls then
            some prog
          else none
        else none := by
  cases col_opt with
  | none => rfl
  | some col =>
    unfold oracle_colour_ok check_clash_tree' apply_colour' every_stack_var'
    cases e : reg_alloc.check_clash_tree (total_colour col) tree LN LN <;>
      by_cases h : every_even_colour col <;> simp [e, h]

/- HOL4: ∀colour v t ft. check_partial_col'_pre colour v t ft -/
theorem check_partial_col'_pre_thm (colour : spt Nat) (v : List Nat) (t : spt Unit) (ft : spt Unit) :
    check_partial_col'_pre colour v t ft := by
  induction v generalizing t ft <;> constructor <;>
    intro a b e <;> cases e <;> intros <;> solve_by_elim

/- HOL4: ∀colour v live flive. check_clash_tree'_pre colour v live flive -/
theorem check_clash_tree'_pre_thm (colour : spt Nat) (v : clash_tree) (live : spt Unit) (flive : spt Unit) :
    check_clash_tree'_pre colour v live flive := by
  induction v generalizing live flive <;> constructor <;>
    (first | (intro a b c e; cases e <;> intros <;> solve_by_elim)
           | (intro a b e; cases e <;> intros <;> solve_by_elim))

/- HOL4: get_reads_exp_list [] = [] ∧ ∀x xs. get_reads_exp_list (x::xs) = get_reads_exp x ++ get_reads_exp_list xs -/
theorem get_reads_exp_list_thm :
    get_reads_exp_list [] = [] ∧
      ∀ (x : wordLang.exp) (xs : List wordLang.exp),
        get_reads_exp_list (x :: xs) = APPEND (get_reads_exp x) (get_reads_exp_list xs) := by
  exact ⟨by intros; rfl, by intros; rfl⟩

/- HOL4: (∀num. get_reads_exp (Var num) = [num]) ∧ (∀exp. get_reads_exp (Load exp) = get_reads_exp exp) ∧
  (∀wop ls. get_reads_exp (Op wop ls) = get_reads_exp_list ls) ∧
  (∀sh nexp exp. get_reads_exp (Shift sh exp nexp) = get_reads_exp exp ++ get_reads_exp nexp) ∧
  (∀v. get_reads_exp (Const v) = []) ∧ (∀v2. get_reads_exp (Lookup v2) = []) ∧ get_reads_exp_list [] = [] ∧
  ∀x xs. get_reads_exp_list (x::xs) = get_reads_exp x ++ get_reads_exp_list xs -/
theorem get_reads_exp_eq :
    (∀ (num : Nat), get_reads_exp (Var num) = [num]) ∧
      (∀ (exp : wordLang.exp), get_reads_exp (wordLang.Load exp) = get_reads_exp exp) ∧
        (∀ (wop : binop) (ls : List wordLang.exp), get_reads_exp (Op wop ls) = get_reads_exp_list ls) ∧
          (∀ (sh : shift) (nexp exp : wordLang.exp),
              get_reads_exp (wordLang.Shift sh exp nexp) = APPEND (get_reads_exp exp) (get_reads_exp nexp)) ∧
            (∀ (v : Int), get_reads_exp (wordLang.Const v) = []) ∧
              (∀ (v2 : store_name), get_reads_exp (Lookup v2) = []) ∧
                get_reads_exp_list [] = [] ∧
                  ∀ (x : wordLang.exp) (xs : List wordLang.exp),
                    get_reads_exp_list (x :: xs) = APPEND (get_reads_exp x) (get_reads_exp_list xs) := by
  simp [get_reads_exp, get_reads_exp_list, MAP, FLAT, APPEND]
  intro ls
  induction ls <;> simp_all [FLAT]

/- HOL4: isEmpty (get_live_exps []) ∧ get_live_exps (x::xs) = union (get_live_exp x) (get_live_exps xs) -/
theorem get_live_exps_thm (x : wordLang.exp) (xs : List wordLang.exp) :
    get_live_exps [] = LN ∧ get_live_exps (x :: xs) = union (get_live_exp x) (get_live_exps xs) := by
  exact ⟨by intros; rfl, by intros; rfl⟩

/- HOL4: (∀num. get_live_exp (Var num) = insert num () LN) ∧ (∀exp. get_live_exp (Load exp) = get_live_exp exp) ∧
  (∀wop ls. get_live_exp (Op wop ls) = get_live_exps ls) ∧ (∀sh nexp exp. get_live_exp (Shift sh exp nexp) = union (get_live_exp exp) (get_live_exp nexp)) ∧
  (∀v. isEmpty (get_live_exp (Const v))) ∧ (∀v2. isEmpty (get_live_exp (Lookup v2))) ∧ isEmpty (get_live_exps []) ∧
  ∀xs x. get_live_exps (x::xs) = union (get_live_exp x) (get_live_exps xs) -/
theorem get_live_exp_eq :
    (∀ (num : Nat), get_live_exp (Var num) = sptree.insert num () LN) ∧
      (∀ (exp : wordLang.exp), get_live_exp (wordLang.Load exp) = get_live_exp exp) ∧
        (∀ (wop : binop) (ls : List wordLang.exp), get_live_exp (Op wop ls) = get_live_exps ls) ∧
          (∀ (sh : shift) (nexp exp : wordLang.exp),
              get_live_exp (wordLang.Shift sh exp nexp) = union (get_live_exp exp) (get_live_exp nexp)) ∧
            (∀ (v : Int), get_live_exp (wordLang.Const v) = LN) ∧
              (∀ (v2 : store_name), get_live_exp (Lookup v2) = LN) ∧
                get_live_exps [] = LN ∧
                  ∀ (xs : List wordLang.exp) (x : wordLang.exp),
                    get_live_exps (x :: xs) = union (get_live_exp x) (get_live_exps xs) := by
  simp [get_live_exp, get_live_exps, word_alloc.big_union, MAP, FOLDR]

/- HOL4: (∀v. word_alloc_get_live_exp_pre v) ∧ ∀v. get_live_exps_pre v -/
theorem word_alloc_get_live_exp_pre_thm :
    (∀ (v : wordLang.exp), word_alloc_get_live_exp_pre v) ∧ ∀ (v : List wordLang.exp), get_live_exps_pre v := by
  suffices both : ∀ n : Nat,
      (∀ e : wordLang.exp, sizeOf e < n → word_alloc_get_live_exp_pre e) ∧
      (∀ es : List wordLang.exp, sizeOf es < n → get_live_exps_pre es) from
    ⟨fun e => (both _).1 e (Nat.lt_succ_self _), fun es => (both _).2 es (Nat.lt_succ_self _)⟩
  intro n
  induction n with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    constructor <;> intro v hv <;> constructor <;> intros <;> subst v <;>
      first | (apply ih.1; simp at hv; omega)
            | (apply ih.2; simp at hv; omega)

/- HOL4: pull_exp_list [] = [] ∧ ∀x xs. pull_exp_list (x::xs) = pull_exp x::pull_exp_list xs -/
theorem pull_exp_list_thm :
    pull_exp_list [] = [] ∧
      ∀ (x : wordLang.exp) (xs : List wordLang.exp), pull_exp_list (x :: xs) = pull_exp x :: pull_exp_list xs := by
  exact ⟨by intros; rfl, by intros; rfl⟩

/- HOL4: (∀ls. pull_exp (Op Sub ls) = (let new_ls = pull_exp_list ls in convert_sub new_ls)) ∧
  pull_exp (Op Add []) = op_consts Add ∧ pull_exp (Op And []) = op_consts And ∧ pull_exp (Op Or []) = op_consts Or ∧
  pull_exp (Op Xor []) = op_consts Xor ∧ (∀x. pull_exp (Op Add [x]) = pull_exp x) ∧
  (∀x. pull_exp (Op And [x]) = pull_exp x) ∧ (∀x. pull_exp (Op Or [x]) = pull_exp x) ∧
  (∀x. pull_exp (Op Xor [x]) = pull_exp x) ∧
  (∀v25 v24 v18.
     pull_exp (Op Add (v18::v24::v25)) =
     (let new_ls = pull_exp_list (v18::v24::v25); pull_ls = pull_ops Add new_ls [] in optimize_consts Add pull_ls)) ∧
  (∀v37 v36 v30.
     pull_exp (Op And (v30::v36::v37)) =
     (let new_ls = pull_exp_list (v30::v36::v37); pull_ls = pull_ops And new_ls [] in optimize_consts And pull_ls)) ∧
  (∀v49 v48 v42.
     pull_exp (Op Or (v42::v48::v49)) =
     (let new_ls = pull_exp_list (v42::v48::v49); pull_ls = pull_ops Or new_ls [] in optimize_consts Or pull_ls)) ∧
  (∀v61 v60 v54.
     pull_exp (Op Xor (v54::v60::v61)) =
     (let new_ls = pull_exp_list (v54::v60::v61); pull_ls = pull_ops Xor new_ls [] in optimize_consts Xor pull_ls)) ∧
  (∀exp. pull_exp (Load exp) = Load (pull_exp exp)) ∧
  (∀shift nexp exp. pull_exp (Shift shift exp nexp) = Shift shift (pull_exp exp) (pull_exp nexp)) ∧
  (∀v. pull_exp (Const v) = Const v) ∧ (∀v1. pull_exp (Var v1) = Var v1) ∧ (∀v2. pull_exp (Lookup v2) = Lookup v2) ∧
  pull_exp_list [] = [] ∧ ∀x xs. pull_exp_list (x::xs) = pull_exp x::pull_exp_list xs -/
theorem pull_exp_eq :
    (∀ (ls : List wordLang.exp),
        pull_exp (Op asm.Sub ls) =
          let new_ls := pull_exp_list ls;
          convert_sub new_ls) ∧
      pull_exp (Op asm.Add []) = op_consts asm.Add ∧
        pull_exp (Op asm.And []) = op_consts asm.And ∧
          pull_exp (Op asm.Or []) = op_consts asm.Or ∧
            pull_exp (Op Xor []) = op_consts Xor ∧
              (∀ (x : wordLang.exp), pull_exp (Op asm.Add [x]) = pull_exp x) ∧
                (∀ (x : wordLang.exp), pull_exp (Op asm.And [x]) = pull_exp x) ∧
                  (∀ (x : wordLang.exp), pull_exp (Op asm.Or [x]) = pull_exp x) ∧
                    (∀ (x : wordLang.exp), pull_exp (Op Xor [x]) = pull_exp x) ∧
                      (∀ (v25 : List wordLang.exp) (v24 v18 : wordLang.exp),
                          pull_exp (Op asm.Add (v18 :: v24 :: v25)) =
                            let new_ls := pull_exp_list (v18 :: v24 :: v25);
                            let pull_ls := pull_ops asm.Add new_ls [];
                            optimize_consts asm.Add pull_ls) ∧
                        (∀ (v37 : List wordLang.exp) (v36 v30 : wordLang.exp),
                            pull_exp (Op asm.And (v30 :: v36 :: v37)) =
                              let new_ls := pull_exp_list (v30 :: v36 :: v37);
                              let pull_ls := pull_ops asm.And new_ls [];
                              optimize_consts asm.And pull_ls) ∧
                          (∀ (v49 : List wordLang.exp) (v48 v42 : wordLang.exp),
                              pull_exp (Op asm.Or (v42 :: v48 :: v49)) =
                                let new_ls := pull_exp_list (v42 :: v48 :: v49);
                                let pull_ls := pull_ops asm.Or new_ls [];
                                optimize_consts asm.Or pull_ls) ∧
                            (∀ (v61 : List wordLang.exp) (v60 v54 : wordLang.exp),
                                pull_exp (Op Xor (v54 :: v60 :: v61)) =
                                  let new_ls := pull_exp_list (v54 :: v60 :: v61);
                                  let pull_ls := pull_ops Xor new_ls [];
                                  optimize_consts Xor pull_ls) ∧
                              (∀ (exp : wordLang.exp), pull_exp (wordLang.Load exp) = wordLang.Load (pull_exp exp)) ∧
                                (∀ (shift : shift) (nexp exp : wordLang.exp),
                                    pull_exp (wordLang.Shift shift exp nexp) =
                                      wordLang.Shift shift (pull_exp exp) (pull_exp nexp)) ∧
                                  (∀ (v : Int), pull_exp (wordLang.Const v) = wordLang.Const v) ∧
                                    (∀ (v1 : Nat), pull_exp (Var v1) = Var v1) ∧
                                      (∀ (v2 : store_name), pull_exp (Lookup v2) = Lookup v2) ∧
                                        pull_exp_list [] = [] ∧
                                          ∀ (x : wordLang.exp) (xs : List wordLang.exp),
                                            pull_exp_list (x :: xs) = pull_exp x :: pull_exp_list xs := by
  simp [pull_exp_list, MAP, pull_exp]

/- HOL4: flatten_exp_list [] = [] ∧ ∀x xs. flatten_exp_list (x::xs) = flatten_exp x::flatten_exp_list xs -/
theorem flatten_exp_list_thm :
    flatten_exp_list [] = [] ∧
      ∀ (x : wordLang.exp) (xs : List wordLang.exp), flatten_exp_list (x :: xs) = flatten_exp x :: flatten_exp_list xs := by
  exact ⟨by intros; rfl, by intros; rfl⟩

/- HOL4: (∀exps. flatten_exp (Op Sub exps) = Op Sub (flatten_exp_list exps)) ∧ flatten_exp (Op Add []) = op_consts Add ∧
  flatten_exp (Op And []) = op_consts And ∧ flatten_exp (Op Or []) = op_consts Or ∧
  flatten_exp (Op Xor []) = op_consts Xor ∧ (∀x. flatten_exp (Op Add [x]) = flatten_exp x) ∧
  (∀x. flatten_exp (Op And [x]) = flatten_exp x) ∧ (∀x. flatten_exp (Op Or [x]) = flatten_exp x) ∧
  (∀x. flatten_exp (Op Xor [x]) = flatten_exp x) ∧
  (∀x v23 v22. flatten_exp (Op Add (x::v22::v23)) = Op Add [flatten_exp (Op Add (v22::v23)); flatten_exp x]) ∧
  (∀x v33 v32. flatten_exp (Op And (x::v32::v33)) = Op And [flatten_exp (Op And (v32::v33)); flatten_exp x]) ∧
  (∀x v43 v42. flatten_exp (Op Or (x::v42::v43)) = Op Or [flatten_exp (Op Or (v42::v43)); flatten_exp x]) ∧
  (∀x v53 v52. flatten_exp (Op Xor (x::v52::v53)) = Op Xor [flatten_exp (Op Xor (v52::v53)); flatten_exp x]) ∧
  (∀exp. flatten_exp (Load exp) = Load (flatten_exp exp)) ∧
  (∀shift nexp exp. flatten_exp (Shift shift exp nexp) = Shift shift (flatten_exp exp) (flatten_exp nexp)) ∧
  (∀v. flatten_exp (Const v) = Const v) ∧ (∀v1. flatten_exp (Var v1) = Var v1) ∧
  (∀v2. flatten_exp (Lookup v2) = Lookup v2) ∧ flatten_exp_list [] = [] ∧
  ∀x xs. flatten_exp_list (x::xs) = flatten_exp x::flatten_exp_list xs -/
theorem flatten_exp_eq :
    (∀ (exps : List wordLang.exp), flatten_exp (Op asm.Sub exps) = Op asm.Sub (flatten_exp_list exps)) ∧
      flatten_exp (Op asm.Add []) = op_consts asm.Add ∧
        flatten_exp (Op asm.And []) = op_consts asm.And ∧
          flatten_exp (Op asm.Or []) = op_consts asm.Or ∧
            flatten_exp (Op Xor []) = op_consts Xor ∧
              (∀ (x : wordLang.exp), flatten_exp (Op asm.Add [x]) = flatten_exp x) ∧
                (∀ (x : wordLang.exp), flatten_exp (Op asm.And [x]) = flatten_exp x) ∧
                  (∀ (x : wordLang.exp), flatten_exp (Op asm.Or [x]) = flatten_exp x) ∧
                    (∀ (x : wordLang.exp), flatten_exp (Op Xor [x]) = flatten_exp x) ∧
                      (∀ (x : wordLang.exp) (v23 : List wordLang.exp) (v22 : wordLang.exp),
                          flatten_exp (Op asm.Add (x :: v22 :: v23)) =
                            Op asm.Add [flatten_exp (Op asm.Add (v22 :: v23)), flatten_exp x]) ∧
                        (∀ (x : wordLang.exp) (v33 : List wordLang.exp) (v32 : wordLang.exp),
                            flatten_exp (Op asm.And (x :: v32 :: v33)) =
                              Op asm.And [flatten_exp (Op asm.And (v32 :: v33)), flatten_exp x]) ∧
                          (∀ (x : wordLang.exp) (v43 : List wordLang.exp) (v42 : wordLang.exp),
                              flatten_exp (Op asm.Or (x :: v42 :: v43)) =
                                Op asm.Or [flatten_exp (Op asm.Or (v42 :: v43)), flatten_exp x]) ∧
                            (∀ (x : wordLang.exp) (v53 : List wordLang.exp) (v52 : wordLang.exp),
                                flatten_exp (Op Xor (x :: v52 :: v53)) =
                                  Op Xor [flatten_exp (Op Xor (v52 :: v53)), flatten_exp x]) ∧
                              (∀ (exp : wordLang.exp),
                                  flatten_exp (wordLang.Load exp) = wordLang.Load (flatten_exp exp)) ∧
                                (∀ (shift : shift) (nexp exp : wordLang.exp),
                                    flatten_exp (wordLang.Shift shift exp nexp) =
                                      wordLang.Shift shift (flatten_exp exp) (flatten_exp nexp)) ∧
                                  (∀ (v : Int), flatten_exp (wordLang.Const v) = wordLang.Const v) ∧
                                    (∀ (v1 : Nat), flatten_exp (Var v1) = Var v1) ∧
                                      (∀ (v2 : store_name), flatten_exp (Lookup v2) = Lookup v2) ∧
                                        flatten_exp_list [] = [] ∧
                                          ∀ (x : wordLang.exp) (xs : List wordLang.exp),
                                            flatten_exp_list (x :: xs) = flatten_exp x :: flatten_exp_list xs := by
  simp [flatten_exp_list, MAP, flatten_exp]

/- HOL4: ∀k v. lookup_listCmp_pre k v -/
theorem lookup_listCmp_pre_thm {α : Type} (k : List Nat) (v : balanced_map (List Nat) α) :
    lookup_listCmp_pre k v := by
  induction v <;> constructor <;> intro a b c l r e <;> cases e <;> intros <;> assumption

/- HOL4: ∀k v t. insert_listCmp_pre k v t -/
theorem insert_listCmp_pre_thm {α : Type} (k : List Nat) (v : α) (t : balanced_map (List Nat) α) :
    insert_listCmp_pre k v t := by
  induction t <;> constructor <;> intro a b c l r e <;> cases e <;> intros <;> assumption

/- HOL4: ∀data v. word_cse_word_cse_pre data v -/
theorem word_cse_word_cse_pre_thm (data : knowledge) (v : wordLang.prog) : word_cse_word_cse_pre data v := by
  generalize hn : sizeOf v = n
  induction n using Nat.strongRecOn generalizing v data with
  | ind n ih =>
    constructor <;> intros <;> subst v <;>
      refine ih _ ?_ _ _ rfl <;> simp at hn <;> omega

/- HOL4: (∀t. ssa_cc_trans_exp_list t [] = []) ∧ ∀x xs t. ssa_cc_trans_exp_list t (x::xs) = ssa_cc_trans_exp t x::ssa_cc_trans_exp_list t xs -/
theorem list_thm :
    (∀ (t : spt Nat), ssa_cc_trans_exp_list t [] = []) ∧
      ∀ (x : wordLang.exp) (xs : List wordLang.exp) (t : spt Nat),
        ssa_cc_trans_exp_list t (x :: xs) = ssa_cc_trans_exp t x :: ssa_cc_trans_exp_list t xs := by
  exact ⟨by intros; rfl, by intros; rfl⟩

/- HOL4: (∀t num. ssa_cc_trans_exp t (Var num) = Var (option_lookup t num)) ∧
  (∀t exp. ssa_cc_trans_exp t (Load exp) = Load (ssa_cc_trans_exp t exp)) ∧
  (∀wop t ls. ssa_cc_trans_exp t (Op wop ls) = Op wop (ssa_cc_trans_exp_list t ls)) ∧
  (∀t sh nexp exp. ssa_cc_trans_exp t (Shift sh exp nexp) = Shift sh (ssa_cc_trans_exp t exp) (ssa_cc_trans_exp t nexp)) ∧
  (∀v2 t. ssa_cc_trans_exp t (Const v2) = Const v2) ∧ (∀v4 t. ssa_cc_trans_exp t (Lookup v4) = Lookup v4) ∧
  (∀t. ssa_cc_trans_exp_list t [] = []) ∧
  ∀x xs t. ssa_cc_trans_exp_list t (x::xs) = ssa_cc_trans_exp t x::ssa_cc_trans_exp_list t xs -/
theorem ssa_cc_trans_exp_eq :
    (∀ (t : spt Nat) (num : Nat), ssa_cc_trans_exp t (Var num) = Var (option_lookup t num)) ∧
      (∀ (t : spt Nat) (exp : wordLang.exp),
          ssa_cc_trans_exp t (wordLang.Load exp) = wordLang.Load (ssa_cc_trans_exp t exp)) ∧
        (∀ (wop : binop) (t : spt Nat) (ls : List wordLang.exp),
            ssa_cc_trans_exp t (Op wop ls) = Op wop (ssa_cc_trans_exp_list t ls)) ∧
          (∀ (t : spt Nat) (sh : shift) (nexp exp : wordLang.exp),
              ssa_cc_trans_exp t (wordLang.Shift sh exp nexp) =
                wordLang.Shift sh (ssa_cc_trans_exp t exp) (ssa_cc_trans_exp t nexp)) ∧
            (∀ (v2 : Int) (t : spt Nat), ssa_cc_trans_exp t (wordLang.Const v2) = wordLang.Const v2) ∧
              (∀ (v4 : store_name) (t : spt Nat), ssa_cc_trans_exp t (Lookup v4) = Lookup v4) ∧
                (∀ (t : spt Nat), ssa_cc_trans_exp_list t [] = []) ∧
                  ∀ (x : wordLang.exp) (xs : List wordLang.exp) (t : spt Nat),
                    ssa_cc_trans_exp_list t (x :: xs) = ssa_cc_trans_exp t x :: ssa_cc_trans_exp_list t xs := by
  simp [ssa_cc_trans_exp, ssa_cc_trans_exp_list, MAP]

/- HOL4: (∀bits cs. const_fp_exp_list bits [] cs = []) ∧ ∀x xs bits cs. const_fp_exp_list bits (x::xs) cs = const_fp_exp bits x cs::const_fp_exp_list bits xs cs -/
theorem list_thm_2 :
    (∀ (bits : Nat) (cs : spt Int), const_fp_exp_list bits [] cs = []) ∧
      ∀ (x : wordLang.exp) (xs : List wordLang.exp) (bits : Nat) (cs : spt Int),
        const_fp_exp_list bits (x :: xs) cs = const_fp_exp bits x cs :: const_fp_exp_list bits xs cs := by
  exact ⟨by intros; rfl, by intros; rfl⟩

/- HOL4: (∀v cs bits. const_fp_exp bits (Var v) cs = case lookup v cs of NONE => Var v | SOME x => Const x) ∧
  (∀op cs bits args.
     const_fp_exp bits (Op op args) cs =
     (let
        const_fp_args = const_fp_exp_list bits args cs
      in
        case strip_const const_fp_args of
          NONE => Op op const_fp_args
        | SOME ws => case int_op op ws of NONE => Op op (MAP Const ws) | SOME w => Const w)) ∧
  (∀sh e1 e cs bits.
     const_fp_exp bits (Shift sh e e1) cs =
     (let
        e' = const_fp_exp bits e cs;
        e1' = const_fp_exp bits e1 cs
      in
        case e' of
          Const i =>
            (case e1' of
               Const j => (case int_sh bits sh i j of NONE => Shift sh e' e1' | SOME k => Const k)
             | Var v32 => Shift sh e' e1'
             | Lookup v33 => Shift sh e' e1'
             | Load v34 => Shift sh e' e1'
             | Op v35 v36 => Shift sh e' e1'
             | Shift v37 v38 v39 => Shift sh e' e1')
        | Var v14 => Shift sh e' e1'
        | Lookup v15 => Shift sh e' e1'
        | Load v16 => Shift sh e' e1'
        | Op v17 v18 => Shift sh e' e1'
        | Shift v19 v20 v21 => Shift sh e' e1')) ∧ (∀v7 v0 bits. const_fp_exp bits (Const v7) v0 = Const v7) ∧
  (∀v9 v0 bits. const_fp_exp bits (Lookup v9) v0 = Lookup v9) ∧
  (∀v10 v0 bits. const_fp_exp bits (Load v10) v0 = Load v10) ∧ (∀bits cs. const_fp_exp_list bits [] cs = []) ∧
  ∀x xs bits cs. const_fp_exp_list bits (x::xs) cs = const_fp_exp bits x cs::const_fp_exp_list bits xs cs -/
theorem const_fp_exp_eq :
    (∀ (v : Nat) (cs : spt Int) (bits : Nat),
        const_fp_exp bits (Var v) cs =
          match lookup v cs with
          | none => Var v
          | some x => wordLang.Const x) ∧
      (∀ (op : binop) (cs : spt Int) (bits : Nat) (args : List wordLang.exp),
          const_fp_exp bits (Op op args) cs =
            let const_fp_args := const_fp_exp_list bits args cs;
            match strip_const const_fp_args with
            | none => Op op const_fp_args
            | some ws =>
              match int_op op ws with
              | none => Op op (MAP wordLang.Const ws)
              | some w => wordLang.Const w) ∧
        (∀ (sh : shift) (e1 e : wordLang.exp) (cs : spt Int) (bits : Nat),
            const_fp_exp bits (wordLang.Shift sh e e1) cs =
              let e' := const_fp_exp bits e cs;
              let e1' := const_fp_exp bits e1 cs;
              match e' with
              | .Const i =>
                (match e1' with
                | .Const j =>
                  (match int_sh bits sh i j with
                  | none => wordLang.Shift sh e' e1'
                  | some k => wordLang.Const k)
                | _ => wordLang.Shift sh e' e1')
              | _ => wordLang.Shift sh e' e1') ∧
          (∀ (v7 : Int) (v0 : spt Int) (bits : Nat), const_fp_exp bits (wordLang.Const v7) v0 = wordLang.Const v7) ∧
            (∀ (v9 : store_name) (v0 : spt Int) (bits : Nat), const_fp_exp bits (Lookup v9) v0 = Lookup v9) ∧
              (∀ (v10 : wordLang.exp) (v0 : spt Int) (bits : Nat),
                  const_fp_exp bits (wordLang.Load v10) v0 = wordLang.Load v10) ∧
                (∀ (bits : Nat) (cs : spt Int), const_fp_exp_list bits [] cs = []) ∧
                  ∀ (x : wordLang.exp) (xs : List wordLang.exp) (bits : Nat) (cs : spt Int),
                    const_fp_exp_list bits (x :: xs) cs = const_fp_exp bits x cs :: const_fp_exp_list bits xs cs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v cs bits
    rw [const_fp_exp]
    cases lookup v cs <;> rfl
  · intro op cs bits args
    rw [const_fp_exp]
    unfold const_fp_exp_list MAP
    dsimp only
    split <;> simp_all
    split <;> simp_all
  · intro sh e1 e cs bits
    rw [const_fp_exp]
    dsimp only
    cases const_fp_exp bits e cs <;> try rfl
    cases const_fp_exp bits e1 cs <;> try rfl
    rename_i i j
    cases h : int_sh bits sh i j <;> simp [h]
  · simp [const_fp_exp, const_fp_exp_list, MAP]

/- HOL4: ∀p. word_simp_push_out_if_aux_pre p -/
theorem word_simp_push_out_if_aux_pre_thm (p : wordLang.prog) : word_simp_push_out_if_aux_pre p := by
  generalize hn : sizeOf p = n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    constructor <;> intros <;> subst p <;>
      refine ih _ ?_ _ rfl <;> simp at hn <;> omega

/- HOL4: MAP adjust_var = adjust_vars -/
theorem to_adjust_vars : MAP adjust_var = adjust_vars := by
  funext xs
  induction xs <;> simp_all [adjust_vars, MAP]

/- HOL4: ∀ps. MAP (compile_part c) ps = map_compile_part c ps -/
theorem to_map_compile_part {α : Type} (c : config) (ps : List (Nat × Nat × dataLang.prog × α)) :
    MAP (fun x => compile_part c x) ps = map_compile_part c ps := by
  induction ps <;> simp_all [map_compile_part, MAP]

/- HOL4: ∀negate v0 v acc. merge_tail_canonize_pre negate v0 v acc -/
theorem merge_tail_canonize_pre_thm (negate : Prop) (v0 : List (Nat × Nat × Nat)) (v : List (Nat × Nat × Nat)) (acc : List (Nat × Nat × Nat)) :
    merge_tail_canonize_pre negate v0 v acc := by
  generalize hn : v0.length + v.length = n
  induction n using Nat.strongRecOn generalizing v0 v acc with
  | ind n ih =>
    constructor <;> intro z hz xs ys h x xs' e i p hp j k hk y ys' ey m q hq u l hl _ <;>
      subst z <;> cases h <;> subst_vars <;>
      refine ih _ ?_ _ _ _ rfl <;> simp_all only [List.length_cons] <;> omega

/- HOL4: cv$c2b (b2c b) ⇔ b -/
theorem c2b_b2c (b : Prop) : c2b (b2c b) = b := by
  by_cases h : b <;> simp [c2b, b2c, h]

/- HOL4: ∀negate n l. mergesortN_tail_canonize_pre negate n l -/
theorem mergesortN_tail_canonize_pre_thm (negate : Prop) (n : Nat) (l : List (Nat × Nat × Nat)) :
    mergesortN_tail_canonize_pre negate n l := by
  induction n using Nat.strongRecOn generalizing negate l with
  | ind n ih =>
    constructor <;> intro h0 h1 h2 h3 v e b hb <;> subst v <;>
      apply ih <;> unfold DIV2 <;> omega

/- HOL4: ∀n. n < 16 ⇒ "0123456789ABCDEF"❲n❳ = toChar n -/
theorem eq_toChar (n : Nat) : n < 16 → EL n (lit "0123456789ABCDEF") = toChar n := by
  intro h
  iterate 16
    cases n
    · rfl
    rename_i n
  omega

/- HOL4: byte_to_string b =
  implode (STRING #"0" (STRING #"x" (STRING (toChar (w2n b DIV 16)) (STRING (toChar (w2n b MOD 16)) "")))) -/
theorem byte_to_string_eq_toChar_toChar (b : word (Fin 8)) :
    «export».byte_to_string b = implode [CHR 48, CHR 120, toChar (w2n b / 16), toChar (w2n b % 16)] := by
  have hb := misc.w2n_lt_256 b
  unfold «export».byte_to_string
  rw [eq_toChar _ (by omega), eq_toChar _ (by omega)]
  rfl

/- HOL4: ∀b. export_byte_to_string_pre b -/
theorem export_byte_to_string_pre_thm (b : word (Fin 8)) : export_byte_to_string_pre b := by
  have hb := misc.w2n_lt_256 b
  have digit : ∀ d : Nat, d < 16 → basis_cv.mlint_toChar_pre d := by
    intro d hd
    constructor
    change (d < 10 → 48 + d < 256) ∧ (¬d < 10 → 65 + d < 266)
    omega
  exact .rule1 b ⟨digit _ (by omega), digit _ (by omega)⟩

/- HOL4: ∀f xs. split16 f xs = chunks16 f xs -/
theorem split16_eq_chunks16 {α β : Type} (f : List α → app_list β) (xs : List α) :
    «export».split16 f xs = chunks16 f xs := by
  have right_nil (a : app_list β) : misc.SmartAppend a app_list.Nil = a := by
    cases a <;> rfl
  generalize hn : xs.length = n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => rw [«export».split16, chunks16.eq_def]
    | cons a xs =>
      rw [«export».split16, chunks16.eq_def]
      iterate 15
        cases xs
        · simp only [TAKE, DROP, List.take_succ_cons, List.drop_succ_cons,
            List.take_nil, List.drop_nil, «export».split16, right_nil]
        rename_i b xs
      simp only [TAKE, DROP, List.take_succ_cons, List.drop_succ_cons, List.take_zero,
        List.drop_zero]
      rw [ih xs.length (by simp at hn; omega) xs rfl]

/- HOL4: ∀xs. comma_cat byte_to_string xs = comma_cat_byte_to_string xs -/
theorem to_comma_cat_byte_to_string (xs : List (word (Fin 8))) :
    «export».comma_cat «export».byte_to_string xs = comma_cat_byte_to_string xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [«export».comma_cat, comma_cat_byte_to_string]
      exact congrArg (fun t => «export».byte_to_string x :: «export».comm_strlit :: t) ih

/- HOL4: ∀xs. comma_cat word_to_string xs = comma_cat_word_to_string xs -/
theorem to_comma_cat_word_to_string (xs : List Nat) :
    «export».comma_cat «export».word_to_string xs = comma_cat_word_to_string xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [«export».comma_cat, comma_cat_word_to_string]
      exact congrArg (fun t => «export».word_to_string x :: «export».comm_strlit :: t) ih

/- HOL4: words_line wd byte_to_string = words_line_byte wd -/
theorem to_words_line_byte (wd : mlstring) :
    «export».words_line wd «export».byte_to_string = words_line_byte wd := by
  funext xs
  unfold «export».words_line words_line_byte
  rw [to_comma_cat_byte_to_string]

/- HOL4: words_line wd word_to_string = words_line_word wd -/
theorem to_words_line_word (wd : mlstring) :
    «export».words_line wd «export».word_to_string = words_line_word wd := by
  funext xs
  unfold «export».words_line words_line_word
  rw [to_comma_cat_word_to_string]

/- HOL4: ∀v cs. word_copy_copy_prop_prog_pre v cs -/
theorem word_copy_copy_prop_prog_pre_thm (v : wordLang.prog) (cs : copy_state) :
    word_copy_copy_prop_prog_pre v cs := by
  generalize hn : sizeOf v = n
  induction n using Nat.strongRecOn generalizing v cs with
  | ind n ih =>
    constructor <;> intros <;> subst v <;>
      refine ih _ ?_ _ _ rfl <;> simp at hn <;> omega

end backend_cv
