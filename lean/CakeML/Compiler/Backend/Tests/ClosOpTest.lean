import CakeML.Compiler.Backend.ClosOp

open Classical
noncomputable section
namespace clos_op_test
open HOL closLang clos_op misc
set_option maxHeartbeats 4000000



/- HOL4: append
       (eq_pure_list
          [(Var None 5,
            Op None (BlockOp (Cons 70)) [Op None (IntOp (Const 2)) []; Op None (BlockOp (Cons 4)) []])]) =
     [Op None (BlockOp (TagLenEq 70 2)) [Var None 5];
      Op None (BlockOp (TagLenEq 4 0)) [Op None (BlockOp (ElemAt 0)) [Var None 5]];
      Op None (BlockOp (EqualConst (Int 2))) [Op None (BlockOp (ElemAt 1)) [Var None 5]]] -/
theorem eq_pure_list_test :
    misc.append
       (eq_pure_list
          [(Var .None 5,
            Op .None (BlockOp (Cons 70)) [Op .None (IntOp (Const 2)) [], Op .None (BlockOp (Cons 4)) []])]) =
     [Op .None (BlockOp (TagLenEq 70 2)) [Var .None 5],
      Op .None (BlockOp (TagLenEq 4 0)) [Op .None (BlockOp (ElemAt 0)) [Var .None 5]],
      Op .None (BlockOp (EqualConst (.Int 2))) [Op .None (BlockOp (ElemAt 1)) [Var .None 5]]] := by
  simp only [eq_pure_list, List.map_cons, List.map_nil, Aux.joinTests]
  rw [Aux.comparePair]
  simp [eq_direct, eq_direct_const,
    eq_direct_constant, eq_direct_nil, dest_Op_Cons, dest_Op_Const, dest_Op_Constant,
    dest_Op_Nil, dest_Op, dest_Const, dest_Constant, dest_Cons, misc.append, misc.append_aux]
  rw [Aux.comparePair]
  simp [eq_direct, eq_direct_const, eq_direct_constant, eq_direct_nil,
    dest_Op_Cons, dest_Op_Const, dest_Op_Constant, dest_Op_Nil, dest_Op,
    dest_Const, dest_Constant, dest_Cons, Aux.joinTests, misc.append_aux]
  change misc.append_aux
    (.Append
      (Aux.comparePair (Op .None (BlockOp (Cons 4)) [])
        (Op .None (BlockOp (ElemAt 0)) [Var .None 5]))
      (Aux.comparePair (Op .None (IntOp (Const 2)) [])
        (Op .None (BlockOp (ElemAt 1)) [Var .None 5]))) [] = _
  rw [Aux.comparePair]
  simp [eq_direct, eq_direct_const, eq_direct_constant, eq_direct_nil,
    dest_Op_Cons, dest_Op_Const, dest_Op_Constant, dest_Op_Nil, dest_Op,
    dest_Const, dest_Constant, dest_Cons, misc.append_aux]
  rw [Aux.comparePair]
  simp [eq_direct, eq_direct_const, eq_direct_constant, eq_direct_nil,
    dest_Op_Cons, dest_Op_Const, dest_Op_Constant, dest_Op_Nil, dest_Op,
    dest_Const, dest_Constant, dest_Cons, misc.append_aux]

end clos_op_test
