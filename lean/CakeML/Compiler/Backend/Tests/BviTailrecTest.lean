import CakeML.Compiler.Backend.BviTailrec

open Classical
noncomputable section
namespace bvi_tailrec_test
open HOL bvi closLang bvi_tailrec

/- HOL4: has_rec1 0 ^test1_tm <=> F -/
theorem has_rec_test1 : has_rec1 0 (.Let [] (.Call 0 (some 0) [] none)) ↔ False := by
  simp [has_rec1, has_rec, is_rec]
/- HOL4: has_rec1 0 ^test2_tm <=> T -/
theorem has_rec_test2 : has_rec1 0 (.Op (.IntOp .Add) [.Call 0 (some 0) [] none,.Var 0]) ↔ True := by
  simp [has_rec1, has_rec, is_rec]
/- HOL4: check_exp 0 1 ^fac_tm = SOME Times -/
theorem fac_check_exp :
    check_exp 0 1
      (.Let [.Op (.IntOp .LessEq) [.Var 0,.Op (.IntOp (.Const 1)) []]]
        (.If (.Var 0) (.Op (.IntOp (.Const 1)) [])
          (.Let [.Op (.IntOp .Sub) [.Op (.IntOp (.Const 1)) [],.Var 1]]
    (.Op (.IntOp .Mult) [.Var 2,.Call 0 (some 0) [.Var 0] none])))) = some assoc_op.Times := by
  simp [check_exp, has_rec1, has_rec, is_rec, scan_expr, scan_expr_sing, scan_expr_list, check_op,
    try_swap, opbinargs, op_eq, get_bin_args, from_op, op_type, arg_ty, is_const, update_context,
    index_of, try_update, LAST1, decide_ty, term_ok, term_ok_int, term_ok_any, apply_op, to_op,
    MAP2, backend_common.small_enough_int, backend_common.nil_tag]
/- HOL4: compile_exp 0 1 1 ^fac_tm = SOME (^aux_tm, ^opt_tm) -/
theorem fac_compile_exp :
    let opt : bvi.exp :=
      .Let [.Op (.IntOp .LessEq) [.Var 0,.Op (.IntOp (.Const 1)) []]]
        (.If (.Var 0) (.Op (.IntOp .Mult) [.Var 2,.Op (.IntOp (.Const 1)) []])
          (.Let [.Op (.IntOp .Sub) [.Op (.IntOp (.Const 1)) [],.Var 1]]
            (.Call 0 (some 1) [.Var 0,.Op (.IntOp .Mult) [.Var 3,.Var 2]] none)))
    compile_exp 0 1 1
      (.Let [.Op (.IntOp .LessEq) [.Var 0,.Op (.IntOp (.Const 1)) []]]
        (.If (.Var 0) (.Op (.IntOp (.Const 1)) [])
          (.Let [.Op (.IntOp .Sub) [.Op (.IntOp (.Const 1)) [],.Var 1]]
            (.Op (.IntOp .Mult) [.Var 2,.Call 0 (some 0) [.Var 0] none])))) =
      some (.Let [.Var 0,.Op (.IntOp (.Const 1)) []] opt,opt) := by
  intro opt
  rw [compile_exp, fac_check_exp]
  simp [opt, rewrite, scan_expr, scan_expr_sing, scan_expr_list, check_op, is_rec,
    try_swap, opbinargs, op_eq, get_bin_args, from_op, op_type, arg_ty, is_const, update_context,
    index_of, try_update, LAST1, decide_ty, term_ok, term_ok_int, term_ok_any, apply_op, to_op,
    MAP2, backend_common.small_enough_int, backend_common.nil_tag, let_wrap, id_from_op, push_call, args_from]
/- HOL4: check_exp 444 1 ^rev_tm = SOME Append -/
theorem rev_check_exp :
    check_exp 444 1
      (.Let [.Op (.IntOp (.Const 0)) []]
        (.If (.Op (.BlockOp (.TagLenEq 0 0)) [.Var 1]) (.Op (.BlockOp (.Cons 0)) [])
          (.Let [.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var 1]]
            (.Let [.Op (.MemOp .El) [.Op (.IntOp (.Const 1)) [],.Var 2]]
              (.Op (.BlockOp .ListAppend)
                [.Op (.BlockOp (.Cons 0)) [.Op (.BlockOp (.Cons 0)) [],.Var 1],
                 .Call 0 (some 444) [.Var 0] none]))))) = some assoc_op.Append := by
  simp [check_exp, has_rec1, has_rec, is_rec, scan_expr, scan_expr_sing, scan_expr_list, check_op,
    try_swap, opbinargs, op_eq, get_bin_args, from_op, op_type, arg_ty, is_const, update_context,
    index_of, try_update, LAST1, decide_ty, term_ok, term_ok_int, term_ok_any, apply_op, to_op,
    MAP2, backend_common.small_enough_int, backend_common.nil_tag, is_arith, is_rel]
/- HOL4: compile_exp 444 445 1 ^rev_tm = SOME (^aux_tm, ^opt_tm) -/
theorem rev_compile_exp :
    let opt : bvi.exp :=
      .Let [.Op (.IntOp (.Const 0)) []]
        (.If (.Op (.BlockOp (.TagLenEq 0 0)) [.Var 1])
          (.Op (.BlockOp .ListAppend) [.Var 2,.Op (.BlockOp (.Cons 0)) []])
          (.Let [.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var 1]]
            (.Let [.Op (.MemOp .El) [.Op (.IntOp (.Const 1)) [],.Var 2]]
              (.Call 0 (some 445)
                [.Var 0,.Op (.BlockOp .ListAppend) [.Var 4,.Op (.BlockOp (.Cons 0)) [.Op (.BlockOp (.Cons 0)) [],.Var 1]]] none))))
    compile_exp 444 445 1
      (.Let [.Op (.IntOp (.Const 0)) []]
        (.If (.Op (.BlockOp (.TagLenEq 0 0)) [.Var 1]) (.Op (.BlockOp (.Cons 0)) [])
          (.Let [.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var 1]]
            (.Let [.Op (.MemOp .El) [.Op (.IntOp (.Const 1)) [],.Var 2]]
              (.Op (.BlockOp .ListAppend)
                [.Op (.BlockOp (.Cons 0)) [.Op (.BlockOp (.Cons 0)) [],.Var 1],
                 .Call 0 (some 444) [.Var 0] none]))))) =
      some (.Let [.Var 0,.Op (.BlockOp (.Cons 0)) []] opt,opt) := by
  intro opt
  rw [compile_exp, rev_check_exp]
  simp [opt, rewrite, scan_expr, scan_expr_sing, scan_expr_list, check_op, is_rec,
    try_swap, opbinargs, op_eq, get_bin_args, from_op, op_type, arg_ty, is_const, update_context,
    index_of, try_update, LAST1, decide_ty, term_ok, term_ok_int, term_ok_any, apply_op, to_op,
    MAP2, backend_common.small_enough_int, backend_common.nil_tag, is_arith, is_rel, let_wrap, id_from_op, push_call, args_from]

end bvi_tailrec_test
