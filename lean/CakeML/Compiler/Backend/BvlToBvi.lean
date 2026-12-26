import CakeML.Compiler.Backend.BvlInline
import CakeML.Compiler.Backend.BviLet
import CakeML.Compiler.Backend.BviTailrec
import CakeML.Compiler.Backend.BviInline
import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Prelude.WordLangSizes

open Classical
noncomputable section
namespace bvl_to_bvi
open HOL bvl bvi backend_common mlstring misc

/- HOL4: (destLet ((Let xs b):bvl$exp) = (xs,b)) /\ (destLet _ = ([],Var 0)) -/
def destLet : bvl.exp → List bvl.exp × bvl.exp | .Let xs b => (xs,b) | _ => ([],.Var 0)
/- HOL4: large_int = 268435457:int -/
def large_int : Int := 268435457
/- HOL4: compile_int i = Op (if -268435457 ≤ i ∧ i ≤ 268435457 then IntOp (Const i) else BlockOp (Build [Int i])) [] -/
def compile_int (i : Int) : bvi.exp := if -large_int ≤ i ∧ i ≤ large_int then .Op (.IntOp (.Const i)) [] else .Op (.BlockOp (.Build [.Int i])) []
/- HOL4:
  (global_count_sing ((Var _):bvl$exp) = 0) /\
  (global_count_sing (If x y z) = global_count_sing x + global_count_sing y + global_count_sing z) /\
  (global_count_sing (Handle x y) = global_count_sing x + global_count_sing y) /\
  (global_count_sing (Force loc v) = 0) /\
  (global_count_sing (Tick x) = global_count_sing x) /\
  (global_count_sing (Raise x) = global_count_sing x) /\
  (global_count_sing (Let xs x) = global_count_sing x + global_count_list xs) /\
  (global_count_sing (Call _ _ xs) = global_count_list xs) /\
  (global_count_sing (Op op xs) = if op = GlobOp AllocGlobal then 1 + global_count_list xs else global_count_list xs) /\
  (global_count_list [] = 0:num) /\
  (global_count_list (x::xs) = global_count_sing x + global_count_list xs) -/
mutual
def global_count_sing : bvl.exp → Nat
  | .Var _ => 0
  | .If a b c => global_count_sing a + global_count_sing b + global_count_sing c
  | .Handle a b => global_count_sing a + global_count_sing b
  | .Force _ _ => 0
  | .Tick a | .Raise a => global_count_sing a
  | .Let xs a => global_count_sing a + global_count_list xs
  | .Call _ _ xs => global_count_list xs
  | .Op op xs => (if op = .GlobOp .AllocGlobal then 1 else 0) + global_count_list xs
/- HOL4:
  (global_count_list [] = 0:num) /\
  (global_count_list (x::xs) = global_count_sing x + global_count_list xs) -/
def global_count_list : List bvl.exp → Nat
  | [] => 0
  | x::xs => global_count_sing x + global_count_list xs
end
/- HOL4: alloc_glob_count is recursively defined over expression lists and counts each GlobOp AllocGlobal plus its arguments. -/
def alloc_glob_count (xs : List bvl.exp) : Nat := global_count_list xs
def AllocGlobal_location := data_num_stubs
def InitGlobals_location := AllocGlobal_location + 1
def ListLength_location := InitGlobals_location + 1
def FromListByte_location := ListLength_location + 1
def ToListByte_location := FromListByte_location + 1
def SumListLength_location := ToListByte_location + 1
def ConcatByte_location := SumListLength_location + 1
def AllocGlobal_code : Nat × bvi.exp :=
  (1, .Let [.Op (.GlobOp .GlobalsPtr) []]
    (.Let [.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [], .Var 0]]
    (.Let [.Op (.IntOp .Add) [.Var 0,.Var 2]]
    (.Let [.Op (.MemOp .Length) [.Var 2]]
    (.Let [.Op (.MemOp .Update) [.Var 1,.Op (.IntOp (.Const 0)) [],.Var 3]]
      (.If (.Op (.IntOp .Less) [.Var 1,.Var 2]) (.Var 0)
        (.Let [.Op (.MemOp .RefArray) [.Op (.IntOp (.Const 0)) [],.Op (.IntOp .Add) [.Var 2,.Var 2]]]
          (.Let [.Op (.GlobOp .SetGlobalsPtr) [.Var 0]]
            (.Op (.MemOp (.CopyWord False)) [.Op (.IntOp (.Const 0)) [],.Var 1,.Var 3,.Op (.IntOp (.Const 0)) [],.Var 6])))))))))
def InitGlobals_max : Nat := 10000
def InitGlobals_code (start n : Nat) : Nat × bvi.exp :=
  (0, let n := min (max n 1) InitGlobals_max
      .Let [.Op (.MemOp .RefArray) [.Op (.IntOp (.Const 0)) [],.Op (.IntOp (.Const n)) []]]
      (.Let [.Op (.MemOp .Update) [.Op (.IntOp (.Const 1)) [],.Op (.IntOp (.Const 0)) [],.Var 0]]
      (.Let [.Op (.GlobOp .SetGlobalsPtr) [.Var 1]]
        (.Call 0 (some start) [] (some (.Var 0))))))
def ListLength_code : Nat × bvi.exp :=
  (3, .If (.Op (.BlockOp (.TagLenEq nil_tag 0)) [.Var 0]) (.Var 1)
    (.Call 0 (some ListLength_location)
      [.Op (.MemOp .El) [.Op (.IntOp (.Const 1)) [],.Var 0], .Op (.IntOp (.Smallnum .SmallAdd)) [.Var 2,.Var 1,.Op (.IntOp (.Const 1)) []], .Var 2] none))
def FromListByte_code : Nat × bvi.exp :=
  (3, .If (.Op (.BlockOp (.TagLenEq nil_tag 0)) [.Var 0]) (.Var 2)
    (.Let [.Op (.MemOp .UpdateByte) [.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var 0],.Var 1,.Var 2]]
      (.Call 0 (some FromListByte_location)
        [.Op (.MemOp .El) [.Op (.IntOp (.Const 1)) [],.Var 1], .Op (.IntOp (.Smallnum .SmallAdd)) [.Var 3,.Var 2,.Op (.IntOp (.Const 1)) []], .Var 3] none)))
def ToListByte_code : Nat × bvi.exp :=
  (3, .If (.Op (.BlockOp (.EqualConst (.Int 0))) [.Var 1]) (.Var 0)
    (.Let [.Op (.IntOp (.Smallnum .SmallSub)) [.Var 2,.Op (.IntOp (.Const 1)) [],.Var 1]]
      (.Let [.Op (.MemOp .DerefByte) [.Var 0,.Var 3]]
        (.Call 0 (some ToListByte_location) [.Op (.BlockOp (.Cons 0)) [.Var 2,.Var 0],.Var 1,.Var 4] none))))
def SumListLength_code : Nat × bvi.exp :=
  (2, .If (.Op (.BlockOp (.TagLenEq nil_tag 0)) [.Var 0]) (.Var 1)
    (.Call 0 (some SumListLength_location)
      [.Op (.MemOp .El) [.Op (.IntOp (.Const 1)) [],.Var 0], .Op (.IntOp .Add) [.Var 1,.Op (.MemOp .LengthByte) [.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var 0]]] ] none))
def ConcatByte_code : Nat × bvi.exp :=
  (3, .If (.Op (.BlockOp (.TagLenEq nil_tag 0)) [.Var 0]) (.Var 2)
    (.Let [.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var 0]]
      (.Let [.Op (.MemOp .LengthByte) [.Var 0]]
        (.Let [.Op (.MemOp (.CopyByte False)) [.Var 3,.Var 4,.Var 0,.Op (.IntOp (.Const 0)) [],.Var 1]]
          (.Call 0 (some ConcatByte_location)
            [.Op (.MemOp .El) [.Op (.IntOp (.Const 1)) [],.Var 3], .Op (.IntOp (.Smallnum .SmallAdd)) [.Var 5,.Var 4,.Var 1], .Var 5] none)))))
def stubs (start n : Nat) : List (Nat × Nat × bvi.exp × metadata) :=
  [(AllocGlobal_location, AllocGlobal_code.1, AllocGlobal_code.2, Metadata (mlit "AllocGlobal") [Stub]),
   (InitGlobals_location, (InitGlobals_code start n).1, (InitGlobals_code start n).2, Metadata (mlit "start") [Stub]),
   (ListLength_location, ListLength_code.1, ListLength_code.2, Metadata (mlit "ListLength") [Stub]),
   (FromListByte_location, FromListByte_code.1, FromListByte_code.2, Metadata (mlit "FromListByte") [Stub]),
   (ToListByte_location, ToListByte_code.1, ToListByte_code.2, Metadata (mlit "ToListByte") [Stub]),
   (SumListLength_location, SumListLength_code.1, SumListLength_code.2, Metadata (mlit "SumListLength") [Stub]),
   (ConcatByte_location, ConcatByte_code.1, ConcatByte_code.2, Metadata (mlit "ConcatByte") [Stub])]
def compile_op (op : closLang.op) (c1 : List bvi.exp) : bvi.exp :=
  match op with
  | .IntOp (.Const i) => if c1.isEmpty then compile_int i else .Let [.Op (.IntOp (.Const 0)) c1] (compile_int i)
  | .GlobOp (.Global n) => if c1.isEmpty then .Op (.GlobOp (.Global (n+1))) [] else
      .Let c1 (.Op (.MemOp .El) [.Op (.IntOp (.Smallnum .SmallAdd)) [.Op (.GlobOp .GlobalsPtr) [],.Op (.IntOp (.Const 2)) [],.Var 0],.Op (.GlobOp .GlobalsPtr) []])
  | .GlobOp (.SetGlobal n) => .Op (.GlobOp (.SetGlobal (n+1))) c1
  | .GlobOp .AllocGlobal => .Call 0 (some AllocGlobal_location) c1 none
  | .BlockOp (.FromList n) => .Let (if c1.isEmpty then [.Op (.IntOp (.Const 0)) []] else c1)
      (.Op (.BlockOp (.FromList n)) [.Var 0,.Call 0 (some ListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Var 0] none])
  | .Install => .Let (if c1.length ≠ 2 then [.Let c1 (.Op (.IntOp (.Const 0)) []),.Op (.IntOp (.Const 0)) []] else c1)
      (.Op .Install [.Call 0 (some ListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Var 0] none,.Var 0,.Var 1])
  | .MemOp .FromListByte => .Let (if c1.isEmpty then [.Op (.IntOp (.Const 0)) []] else c1)
      (.Call 0 (some FromListByte_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Op (.MemOp (.RefByte True)) [.Op (.IntOp (.Const 0)) [],.Call 0 (some ListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Var 0] none]] none)
  | .MemOp .ToListByte => .Let (if c1.isEmpty then [.Op (.IntOp (.Const 0)) []] else c1)
      (.Call 0 (some ToListByte_location) [.Op (.BlockOp (.Cons 0)) [],.Op (.MemOp .LengthByte) [.Var 0],.Var 0] none)
  | .MemOp .ConcatByteVec => .Let (if c1.isEmpty then [.Op (.IntOp (.Const 0)) []] else c1)
      (.Call 0 (some ConcatByte_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Op (.MemOp (.RefByte True)) [.Op (.IntOp (.Const 0)) [],.Call 0 (some SumListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) []] none]] none)
  | .Label l => .Op (.Label (bvl_num_stubs + bvl_to_bvi_namespaces*l)) c1
  | .BlockOp (.Build ps) => .Op (.BlockOp (.Build ps)) c1
  | .BlockOp (.EqualConst p) => .Op (.BlockOp (.EqualConst p)) c1
  | .MemOp (.MutCons _ _) | .MemOp .UpdateCons | .MemOp .FinaliseCons => .Let c1 (.Op (.IntOp (.Const 0)) [])
  | _ => .Op op c1
/- HOL4: compile_aux (k,args,p) = List[(num_stubs + nss * k + 1, args, bvi_let$compile_exp p)] -/
def compile_aux {α : Type} (p : Nat × α × bvi.exp) : app_list (Nat × α × bvi.exp) :=
  let (k,args,e) := p
  .List [(bvl_num_stubs + bvl_to_bvi_namespaces*k + 1, args, bvi_let.compile_exp e)]

/- HOL4: compile_exps and compile_exps_sing/list recursively compile BVL expressions, allocate auxiliary names for marker Lets and Handles, and return compiled code, auxiliary code, and next fresh name. -/
mutual
def compileE : Nat → Nat → bvl.exp → (bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat)
  | 0, n, _ => (.Var 0, .Nil, n)
  | fuel+1, n, .Var v => (.Var v, .Nil, n)
  | fuel+1, n, .If a b c =>
    let (a',aa,n1):=compileE fuel n a; let (b',ab,n2):=compileE fuel n1 b; let (c',ac,n3):=compileE fuel n2 c
    (.If a' b' c', SmartAppend (SmartAppend aa ab) ac, n3)
  | fuel+1, n, .Let xs e =>
    if xs.isEmpty then let (args,x0):=destLet e; let (c1,a1,n1):=compileL fuel n args; let (c2,a2,n2):=compileE fuel n1 x0
      (.Call 0 (some (bvl_num_stubs+bvl_to_bvi_namespaces*n2+1)) c1 none, SmartAppend (SmartAppend a1 a2) (compile_aux (n2,args.length,c2)), n2+1)
    else let (c1,a1,n1):=compileL fuel n xs; let (c2,a2,n2):=compileE fuel n1 e; (.Let c1 c2, SmartAppend a1 a2, n2)
  | fuel+1, n, .Raise e => let (c,a,n1):=compileE fuel n e; (.Raise c,a,n1)
  | fuel+1, n, .Tick e => let (c,a,n1):=compileE fuel n e; (.Tick c,a,n1)
  | fuel+1, n, .Force loc v => (.Force (bvl_num_stubs+bvl_to_bvi_namespaces*loc) v, .Nil, n)
  | fuel+1, n, .Op op xs => let (c,a,n1):=compileL fuel n xs; (compile_op op c,a,n1)
  | fuel+1, n, .Handle x1 x2 =>
    let (args,x0):=destLet x1; let (c1,a1,n1):=compileL fuel n args; let (c2,a2,n2):=compileE fuel n1 x0; let (c3,a3,n3):=compileE fuel n2 x2
    (.Call 0 (some (bvl_num_stubs+bvl_to_bvi_namespaces*n3+1)) c1 (some c3), SmartAppend (SmartAppend (SmartAppend a1 a2) a3) (compile_aux (n3,args.length,c2)), n3+1)
  | fuel+1, n, .Call ticks dest xs => let (c,a,n1):=compileL fuel n xs; (.Call ticks (dest.map (fun k => bvl_num_stubs+bvl_to_bvi_namespaces*k)) c none,a,n1)
def compileL : Nat → Nat → List bvl.exp → (List bvi.exp × app_list (Nat × Nat × bvi.exp) × Nat)
  | 0, n, [] => ([],.Nil,n)
  | 0, n, _ => ([],.Nil,n)
  | fuel+1, n, [] => ([],.Nil,n)
  | fuel+1, n, x::xs => let (c1,a1,n1):=compileE fuel n x; let (c2,a2,n2):=compileL fuel n1 xs; (c1::c2,SmartAppend a1 a2,n2)
end
/- HOL4: compile_exps_sing n (Var v) = ((Var v), Nil, n), with the remaining cases given by compile_exps_sing_def. -/
def compile_exps_sing (n : Nat) (e : bvl.exp) := compileE (bvl.exp_size e + 1) n e
/- HOL4: compile_exps_list n [] = ([],Nil,n), and the cons case compiles the head then the tail using its resulting name counter. -/
def compile_exps_list (n : Nat) (xs : List bvl.exp) := compileL ((xs.map bvl.exp_size).foldl (· + ·) 0 + 1) n xs
/- HOL4: compile_exps is the list compiler defined by the equations for empty, multiple and singleton expressions. -/
def compile_exps (n : Nat) (xs : List bvl.exp) := compile_exps_list n xs

/- HOL4: compile_single n (name,arg_count,exp,md) =
    let (c,aux,n1) = compile_exps n [exp] in
      (SmartAppend
        (List [(num_stubs + nss * name,arg_count,bvi_let$compile_exp (HD c),md)])
        (List (add_metadata md (append aux))), n1) -/
def compile_single {α : Type} (n : Nat) (p : Nat × Nat × bvl.exp × α) :
    (app_list (Nat × Nat × bvi.exp × α) × Nat) :=
  let (name,arity,e,md):=p; let (c,aux,n1):=compile_exps n [e]
  (SmartAppend (.List [(bvl_num_stubs+bvl_to_bvi_namespaces*name,arity,
      bvi_let.compile_exp (c.headD (.Var 0)),md)])
    (.List (add_metadata md (append aux))), n1)
/- HOL4: (compile_list n [] = (List [],n)) /\
  (compile_list n (p::progs) =
     let (code1,n1) = compile_single n p in
     let (code2,n2) = compile_list n1 progs in (SmartAppend code1 code2,n2)) -/
def compile_list {α : Type} (n : Nat) : List (Nat × Nat × bvl.exp × α) →
    (app_list (Nat × Nat × bvi.exp × α) × Nat)
  | [] => (.List [],n)
  | p::ps => let (c,n1):=compile_single n p; let (d,n2):=compile_list n1 ps;
      (SmartAppend c d,n2)
/- HOL4: compile_inc n prog = let (p1,n1) = compile_list n prog in (n1,append p1) -/
def compile_inc {α : Type} (n : Nat) (prog : List (Nat × Nat × bvl.exp × α)) :=
  let (p1,n1):=compile_list n prog; (n1,append p1)
/- HOL4: compile_prog start n prog =
    let k = alloc_glob_count (MAP (λ(_,_,p,_). p) prog) in
    let (code,n1) = compile_list n prog in
      (InitGlobals_location, stubs (num_stubs + nss * start) k ++ append code, n1) -/
def compile_prog (start n : Nat) (prog : List (Nat × Nat × bvl.exp × metadata)) :=
  let (code,n1):=compile_list n prog
  (InitGlobals_location, stubs (bvl_num_stubs+bvl_to_bvi_namespaces*start)
    (alloc_glob_count (prog.map (fun (p : Nat × Nat × bvl.exp × metadata) => let (_,_,e,_) := p; e))) ++ append code, n1)
/- HOL4: config = <| inline_size_limit : num; exp_cut : num; split_main_at_seq : bool;
  next_name1 : num; next_name2 : num; next_name3 : num; do_tailrec : bool; do_tmc : bool;
  inlines : (num # bvl$exp) spt; bvi_inlines : (num # bvi$exp) spt |> -/
structure config where
  inline_size_limit : Nat
  exp_cut : Nat
  split_main_at_seq : Prop
  do_tailrec : Prop
  do_tmc : Prop
  next_name1 : Nat
  next_name2 : Nat
  next_name3 : Nat
  inlines : HOL.num_map (Nat × bvl.exp)
  bvi_inlines : HOL.num_map (Nat × bvi.exp)

/- HOL4: config_CASE (config a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) f =
  f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 -/
def config_CASE {α : Type} (c : config)
    (f : Nat → Nat → Prop → Nat → Nat → Nat → Prop → Prop →
      HOL.num_map (Nat × bvl.exp) → HOL.num_map (Nat × bvi.exp) → α) : α :=
  f c.inline_size_limit c.exp_cut c.split_main_at_seq c.next_name1 c.next_name2
    c.next_name3 c.do_tailrec c.do_tmc c.inlines c.bvi_inlines

/- HOL4: config_size (config a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) =
  1 + (a0 + (a1 + (bool_size a2 + (a3 + (a4 + (a5 +
    (bool_size a6 + (bool_size a7 +
      (spt_size (pair_size (λx. x) exp_size) a8 +
       spt_size (pair_size (λx. x) exp_size) a9))))))))) -/
def config_size (c : config) : Nat :=
  1 + (c.inline_size_limit +
    (c.exp_cut +
      (HOL.bool_size c.split_main_at_seq +
        (c.next_name1 +
          (c.next_name2 +
            (c.next_name3 +
              (HOL.bool_size c.do_tailrec +
                (HOL.bool_size c.do_tmc +
                  (sptree.spt_size (HOL.pair_size id bvl.exp_size) c.inlines +
                    sptree.spt_size (HOL.pair_size id bvi.exp_size) c.bvi_inlines)))))))))

private abbrev config_repr :=
  Nat × Nat × Prop × Nat × Nat × Nat × Prop × Prop ×
    HOL.num_map (Nat × bvl.exp) × HOL.num_map (Nat × bvi.exp)

/- HOL4: (∀a. config_ABS (config_REP a) = a) /\
  ∀r. (λx. T) r ⇔ config_REP (config_ABS r) = r -/
opaque config_bij : HOL.Aux.DatatypeBijection config_repr config := {
  abs := fun (n,n0,b,n1,n2,n3,b0,b1,s,s0) =>
    { inline_size_limit := n, exp_cut := n0, split_main_at_seq := b,
      next_name1 := n1, next_name2 := n2, next_name3 := n3,
      do_tailrec := b0, do_tmc := b1, inlines := s, bvi_inlines := s0 }
  rep := fun c =>
    (c.inline_size_limit, c.exp_cut, c.split_main_at_seq,
      c.next_name1, c.next_name2, c.next_name3, c.do_tailrec, c.do_tmc,
      c.inlines, c.bvi_inlines)
  abs_rep := by intro c; cases c; rfl
  rep_abs := by intro r; rcases r with ⟨n,n0,b,n1,n2,n3,b0,b1,s,s0⟩; rfl
}

/- HOL4: bvl_to_bvi$config_ABS -/
def config_ABS := config_bij.abs
/- HOL4: bvl_to_bvi$config_REP -/
def config_REP := config_bij.rep
/- HOL4: config_CONS = config_ABS -/
abbrev config_CONS := config_ABS

/- HOL4: bvl_to_bvi$recordtype.config -/
abbrev recordtype.config (n n0 : Nat) (b : Prop) (n1 n2 n3 : Nat) (b0 b1 : Prop)
    (s : HOL.num_map (Nat × bvl.exp)) (s0 : HOL.num_map (Nat × bvi.exp)) : config :=
  {inline_size_limit := n, exp_cut := n0, split_main_at_seq := b,
   next_name1 := n1, next_name2 := n2, next_name3 := n3,
   do_tailrec := b0, do_tmc := b1, inlines := s, bvi_inlines := s0}
namespace recordtype.config.seldef
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).inline_size_limit = n -/
abbrev inline_size_limit := bvl_to_bvi.config.inline_size_limit
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).exp_cut = n0 -/
abbrev exp_cut := bvl_to_bvi.config.exp_cut
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).split_main_at_seq ⇔ b -/
abbrev split_main_at_seq := bvl_to_bvi.config.split_main_at_seq
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).next_name1 = n1 -/
abbrev next_name1 := bvl_to_bvi.config.next_name1
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).next_name2 = n2 -/
abbrev next_name2 := bvl_to_bvi.config.next_name2
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).next_name3 = n3 -/
abbrev next_name3 := bvl_to_bvi.config.next_name3
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).do_tailrec ⇔ b0 -/
abbrev do_tailrec := bvl_to_bvi.config.do_tailrec
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).do_tmc ⇔ b1 -/
abbrev do_tmc := bvl_to_bvi.config.do_tmc
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).inlines = s -/
abbrev inlines := bvl_to_bvi.config.inlines
/- HOL4: (config n n0 b n1 n2 n3 b0 b1 s s0).bvi_inlines = s0 -/
abbrev bvi_inlines := bvl_to_bvi.config.bvi_inlines
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with inline_size_limit updated_by f =
  config (f n) n0 b n1 n2 n3 b0 b1 s s0 -/
def inline_size_limit_fupd (f : Nat → Nat) (c : bvl_to_bvi.config) :=
  {c with inline_size_limit := f c.inline_size_limit}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with exp_cut updated_by f =
  config n (f n0) b n1 n2 n3 b0 b1 s s0 -/
def exp_cut_fupd (f : Nat → Nat) (c : bvl_to_bvi.config) :=
  {c with exp_cut := f c.exp_cut}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with split_main_at_seq updated_by f =
  config n n0 (f b) n1 n2 n3 b0 b1 s s0 -/
def split_main_at_seq_fupd (f : Prop → Prop) (c : bvl_to_bvi.config) :=
  {c with split_main_at_seq := f c.split_main_at_seq}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with next_name1 updated_by f =
  config n n0 b (f n1) n2 n3 b0 b1 s s0 -/
def next_name1_fupd (f : Nat → Nat) (c : bvl_to_bvi.config) :=
  {c with next_name1 := f c.next_name1}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with next_name2 updated_by f =
  config n n0 b n1 (f n2) n3 b0 b1 s s0 -/
def next_name2_fupd (f : Nat → Nat) (c : bvl_to_bvi.config) :=
  {c with next_name2 := f c.next_name2}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with next_name3 updated_by f =
  config n n0 b n1 n2 (f n3) b0 b1 s s0 -/
def next_name3_fupd (f : Nat → Nat) (c : bvl_to_bvi.config) :=
  {c with next_name3 := f c.next_name3}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with do_tailrec updated_by f =
  config n n0 b n1 n2 n3 (f b0) b1 s s0 -/
def do_tailrec_fupd (f : Prop → Prop) (c : bvl_to_bvi.config) :=
  {c with do_tailrec := f c.do_tailrec}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with do_tmc updated_by f =
  config n n0 b n1 n2 n3 b0 (f b1) s s0 -/
def do_tmc_fupd (f : Prop → Prop) (c : bvl_to_bvi.config) :=
  {c with do_tmc := f c.do_tmc}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with inlines updated_by f =
  config n n0 b n1 n2 n3 b0 b1 (f s) s0 -/
def inlines_fupd (f : HOL.num_map (Nat × bvl.exp) → HOL.num_map (Nat × bvl.exp))
    (c : bvl_to_bvi.config) := {c with inlines := f c.inlines}
/- HOL4: config n n0 b n1 n2 n3 b0 b1 s s0 with bvi_inlines updated_by f =
  config n n0 b n1 n2 n3 b0 b1 s (f s0) -/
def bvi_inlines_fupd (f : HOL.num_map (Nat × bvi.exp) → HOL.num_map (Nat × bvi.exp))
    (c : bvl_to_bvi.config) := {c with bvi_inlines := f c.bvi_inlines}
end recordtype.config.seldef
/- HOL4: default_config = <| inline_size_limit := 10; exp_cut := 1000; split_main_at_seq := T;
  next_name1 := num_stubs + 1; next_name2 := num_stubs + 2; next_name3 := num_stubs + 3;
  do_tailrec := T; do_tmc := T; inlines := LN; bvi_inlines := LN |> -/
def default_config : config := {inline_size_limit := 10, exp_cut := 1000, split_main_at_seq := True, do_tailrec := True, do_tmc := True, next_name1 := bvl_num_stubs+1, next_name2 := bvl_num_stubs+2, next_name3 := bvl_num_stubs+3, inlines := LN, bvi_inlines := LN}
instance : Nonempty config := ⟨default_config⟩
/- HOL4: compile start c prog applies BVL inlining, BVL-to-BVI compilation, tail-recursion, TMC and BVI inlining in sequence and returns their updated names and inline maps. -/
def compile (start : Nat) (c : config) (prog : List (Nat × Nat × bvl.exp × metadata)) :=
  let (inlines,prog1) := bvl_inline.compile_prog c.inline_size_limit c.split_main_at_seq c.exp_cut prog
  let (loc,code,n1) := compile_prog start 0 prog1
  let (n2,code2) := bvi_tailrec.compile_prog c.do_tailrec (bvl_num_stubs+2) code
  let (n3,code3) := bvi_tmc.compile_prog c.do_tmc (bvl_num_stubs+3) code2
  let (bvi_inlines,code4) := bvi_inline.compile_prog code3
  (loc,code4,inlines,bvi_inlines,n1,n2,n3)
/- HOL4: bvl_to_bvi_compile_inc_all updates the configuration and program through each incremental compilation pass. -/
def bvl_to_bvi_compile_inc_all (c : config) (p : List (Nat × Nat × bvl.exp × metadata)) : config × List (Nat × Nat × bvi.exp × metadata) :=
  let (inl, p1) := bvl_inline.compile_inc c.inline_size_limit c.split_main_at_seq c.exp_cut c.inlines p
  let c := { c with inlines := inl }
  let (nn1, p2) := compile_inc c.next_name1 p1
  let c := { c with next_name1 := nn1 }
  let (nn2, p3) := bvi_tailrec.compile_prog c.do_tailrec c.next_name2 p2
  let c := { c with next_name2 := nn2 }
  let (nn3, p4) := bvi_tmc.compile_prog c.do_tmc c.next_name3 p3
  let c := { c with next_name3 := nn3 }
  let (bvi_inlines, p5) := bvi_inline.compile_inc c.bvi_inlines p4
  ({ c with bvi_inlines := bvi_inlines }, p5)

/- HOL4: ∀exp. destLet exp = pmatch exp of Let xs b => (xs,b) | _ => ([],Var 0) -/
theorem destLet_pmatch : ∀ exp, destLet exp =
    (match exp with | .Let xs b => (xs,b) | _ => ([],.Var 0)) := by
  intro exp
  cases exp <;> rfl
/- HOL4: (∀e. global_count_sing e = alloc_glob_count [e]) ∧
  (∀es. global_count_list es = alloc_glob_count es) -/
theorem alloc_glob_count_eq_global_count_list :
    (∀ e, global_count_sing e = alloc_glob_count [e]) ∧
    (∀ es, global_count_list es = alloc_glob_count es) := by
  constructor
  · intro e
    rfl
  · intro es
    rfl
/- HOL4: AllocGlobal_location = 68 -/
theorem AllocGlobal_location_eq : AllocGlobal_location = 68 := by
  rfl
/- HOL4: InitGlobals_location = 69 -/
theorem InitGlobals_location_eq : InitGlobals_location = 69 := by
  rfl
/- HOL4: ListLength_location = 70 -/
theorem ListLength_location_eq : ListLength_location = 70 := by
  rfl
/- HOL4: FromListByte_location = 71 -/
theorem FromListByte_location_eq : FromListByte_location = 71 := by
  rfl
/- HOL4: ToListByte_location = 72 -/
theorem ToListByte_location_eq : ToListByte_location = 72 := by
  rfl
/- HOL4: SumListLength_location = 73 -/
theorem SumListLength_location_eq : SumListLength_location = 73 := by
  rfl
/- HOL4: ConcatByte_location = 74 -/
theorem ConcatByte_location_eq : ConcatByte_location = 74 := by
  rfl
/- HOL4: ∀op c1. compile_op op c1 = pmatch op of
    | IntOp (Const i) => (case c1 of [] => compile_int i | _ => Let [Op (IntOp (Const 0)) c1] (compile_int i))
    | GlobOp (Global n) => (if NULL c1 then Op (GlobOp (Global (n+1))) []
      else Let c1 (Op (MemOp El) [Op (IntOp (Smallnum SmallAdd))
          [Op (GlobOp GlobalsPtr) []; Op (IntOp (Const 2)) []; Var 0]; Op (GlobOp GlobalsPtr) []]))
    | GlobOp (SetGlobal n) => Op (GlobOp (SetGlobal (n+1))) c1
    | GlobOp AllocGlobal => Call 0 (SOME AllocGlobal_location) c1 NONE
    | BlockOp (FromList n) => Let (if NULL c1 then [Op (IntOp (Const 0)) []] else c1)
        (Op (BlockOp (FromList n)) [Var 0; Call 0 (SOME ListLength_location) [Var 0; Op (IntOp (Const 0)) []; Var 0] NONE])
    | Install => Let (if LENGTH c1 <> 2 then [Let c1 (Op (IntOp (Const 0)) []); Op (IntOp (Const 0)) []] else c1)
      (Op Install [Call 0 (SOME ListLength_location) [Var 0; Op (IntOp (Const 0)) []; Var 0] NONE; Var 0; Var 1])
    | MemOp FromListByte => Let (if NULL c1 then [Op (IntOp (Const 0)) []] else c1)
          (Call 0 (SOME FromListByte_location) [Var 0; Op (IntOp (Const 0)) [];
              Op (MemOp (RefByte T)) [Op (IntOp (Const 0)) [];
                 Call 0 (SOME ListLength_location) [Var 0; Op (IntOp (Const 0)) []; Var 0] NONE]] NONE)
    | MemOp ToListByte => Let (if NULL c1 then [Op (IntOp (Const 0)) []] else c1)
          (Call 0 (SOME ToListByte_location) [Op (BlockOp (Cons 0)) []; Op (MemOp LengthByte) [Var 0]; Var 0] NONE)
    | MemOp ConcatByteVec => Let (if NULL c1 then [Op (IntOp (Const 0)) []] else c1)
          (Call 0 (SOME ConcatByte_location) [Var 0; Op (IntOp (Const 0)) [];
             Op (MemOp (RefByte T)) [Op (IntOp (Const 0)) [];
                Call 0 (SOME SumListLength_location) [Var 0; Op (IntOp (Const 0)) []] NONE]] NONE)
    | Label l => Op (Label (bvl_num_stubs + bvl_to_bvi_namespaces * l)) c1
    | BlockOp (Build ps) => Op (BlockOp (Build ps)) c1
    | BlockOp (EqualConst p) => Op (BlockOp (EqualConst p)) c1
    | MemOp (MutCons tag i) => Let c1 (Op (IntOp (Const 0)) [])
    | MemOp UpdateCons => Let c1 (Op (IntOp (Const 0)) [])
    | MemOp FinaliseCons => Let c1 (Op (IntOp (Const 0)) []) | _ => Op op c1 -/
theorem compile_op_pmatch : ∀ op c1, compile_op op c1 =
    (match op with
     | .IntOp (.Const i) => match c1 with | [] => compile_int i | _ => .Let [.Op (.IntOp (.Const 0)) c1] (compile_int i)
     | .GlobOp (.Global n) => if c1 = [] then .Op (.GlobOp (.Global (n+1))) [] else
       .Let c1 (.Op (.MemOp .El) [.Op (.IntOp (.Smallnum .SmallAdd)) [.Op (.GlobOp .GlobalsPtr) [],.Op (.IntOp (.Const 2)) [],.Var 0],.Op (.GlobOp .GlobalsPtr) []])
     | .GlobOp (.SetGlobal n) => .Op (.GlobOp (.SetGlobal (n+1))) c1
     | .GlobOp .AllocGlobal => .Call 0 (some AllocGlobal_location) c1 none
     | .BlockOp (.FromList n) => .Let (if c1 = [] then [.Op (.IntOp (.Const 0)) []] else c1)
       (.Op (.BlockOp (.FromList n)) [.Var 0,.Call 0 (some ListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Var 0] none])
     | .Install => .Let (if c1.length ≠ 2 then [.Let c1 (.Op (.IntOp (.Const 0)) []),.Op (.IntOp (.Const 0)) []] else c1)
       (.Op .Install [.Call 0 (some ListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Var 0] none,.Var 0,.Var 1])
     | .MemOp .FromListByte => .Let (if c1 = [] then [.Op (.IntOp (.Const 0)) []] else c1)
       (.Call 0 (some FromListByte_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Op (.MemOp (.RefByte True)) [.Op (.IntOp (.Const 0)) [],.Call 0 (some ListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Var 0] none]] none)
     | .MemOp .ToListByte => .Let (if c1 = [] then [.Op (.IntOp (.Const 0)) []] else c1)
       (.Call 0 (some ToListByte_location) [.Op (.BlockOp (.Cons 0)) [],.Op (.MemOp .LengthByte) [.Var 0],.Var 0] none)
     | .MemOp .ConcatByteVec => .Let (if c1 = [] then [.Op (.IntOp (.Const 0)) []] else c1)
       (.Call 0 (some ConcatByte_location) [.Var 0,.Op (.IntOp (.Const 0)) [],.Op (.MemOp (.RefByte True)) [.Op (.IntOp (.Const 0)) [],.Call 0 (some SumListLength_location) [.Var 0,.Op (.IntOp (.Const 0)) []] none]] none)
     | .Label l => .Op (.Label (bvl_num_stubs + bvl_to_bvi_namespaces*l)) c1
     | .BlockOp (.Build ps) => .Op (.BlockOp (.Build ps)) c1
     | .BlockOp (.EqualConst p) => .Op (.BlockOp (.EqualConst p)) c1
     | .MemOp (.MutCons _ _) | .MemOp .UpdateCons | .MemOp .FinaliseCons => .Let c1 (.Op (.IntOp (.Const 0)) [])
     | _ => .Op op c1) := by
  intro op c1
  cases op with
  | IntOp i =>
      cases i with
      | Const i => cases c1 <;> rfl
      | _ => simp [compile_op]
  | GlobOp g => cases g <;> simp [compile_op]
  | BlockOp b => cases b <;> simp [compile_op]
  | MemOp m => cases m <;> simp [compile_op]
  | _ => simp [compile_op]

end bvl_to_bvi

namespace Aux.M11PartD

theorem foldl_add_init (xs : List Nat) (n : Nat) :
    xs.foldl (fun a b => a + b) n = n + xs.foldl (fun a b => a + b) 0 := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      simp only [Nat.zero_add]
      calc
        xs.foldl (fun a b => a + b) (n + x) =
            (n + x) + xs.foldl (fun a b => a + b) 0 := ih (n + x)
        _ = n + (x + xs.foldl (fun a b => a + b) 0) := by omega
        _ = n + xs.foldl (fun a b => a + b) x := by rw [ih x]

theorem compileL_length_of_bound (fuel n : Nat) (xs : List bvl.exp)
    (h : xs.length ≤ fuel) : (bvl_to_bvi.compileL fuel n xs).1.length = xs.length := by
  induction xs generalizing fuel n with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
      cases fuel with
      | zero => simp at h
      | succ fuel =>
          have htail : xs.length ≤ fuel := by simp at h; omega
          simp only [bvl_to_bvi.compileL, List.length_cons]
          rw [ih fuel _ htail]

theorem compile_exps_fuel_bound (xs : List bvl.exp) :
    xs.length ≤ (xs.map bvl.exp_size).foldl (fun a b => a + b) 0 + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : 1 ≤ bvl.exp_size x := by
        cases x <;> simp [bvl.exp_size, bvl.Aux.exps_size] <;> omega
      simp only [List.length_cons, List.map_cons, List.foldl_cons]
      simp only [Nat.zero_add]
      have hf := foldl_add_init (xs.map bvl.exp_size) (bvl.exp_size x)
      rw [hf]
      omega

theorem expPos (e : bvl.exp) : 1 ≤ bvl.exp_size e := by
  cases e <;> simp [bvl.exp_size] <;> omega

theorem destLetSize (e : bvl.exp) :
    bvl.Aux.exps_size (bvl_to_bvi.destLet e).1 ≤ bvl.exp_size e ∧
    bvl.exp_size (bvl_to_bvi.destLet e).2 ≤ bvl.exp_size e := by
  have h := expPos e
  cases e with
  | Let xs b => simp only [bvl_to_bvi.destLet, bvl.exp_size]; omega
  | _ => exact ⟨Nat.zero_le _, h⟩

/-- Once the fuel covers the size of the input, more fuel changes nothing. -/
theorem compileFuel : ∀ fuel,
    (∀ e n m, bvl.exp_size e ≤ fuel → fuel ≤ m →
      bvl_to_bvi.compileE m n e = bvl_to_bvi.compileE fuel n e) ∧
    (∀ xs n m, bvl.Aux.exps_size xs ≤ fuel → fuel ≤ m →
      bvl_to_bvi.compileL m n xs = bvl_to_bvi.compileL fuel n xs) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro e n m h _
        have := expPos e
        omega
      · intro xs n m h _
        cases xs with
        | nil => cases m <;> rfl
        | cons x xs => simp only [bvl.Aux.exps_size] at h; omega
  | succ f ih =>
      obtain ⟨ihE, ihL⟩ := ih
      constructor
      · intro e n m h hm
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hm' : f ≤ m := by omega
        cases e with
        | Var v => rfl
        | Force a b => rfl
        | If a b c =>
            simp only [bvl.exp_size] at h
            simp only [bvl_to_bvi.compileE, ihE a _ m (by omega) hm', ihE b _ m (by omega) hm',
              ihE c _ m (by omega) hm']
        | Raise a =>
            simp only [bvl.exp_size] at h
            simp only [bvl_to_bvi.compileE, ihE a _ m (by omega) hm']
        | Tick a =>
            simp only [bvl.exp_size] at h
            simp only [bvl_to_bvi.compileE, ihE a _ m (by omega) hm']
        | Op op xs =>
            simp only [bvl.exp_size] at h
            simp only [bvl_to_bvi.compileE, ihL xs _ m (by omega) hm']
        | Call t d xs =>
            simp only [bvl.exp_size] at h
            simp only [bvl_to_bvi.compileE, ihL xs _ m (by omega) hm']
        | Handle a b =>
            simp only [bvl.exp_size] at h
            have hd := destLetSize a
            simp only [bvl_to_bvi.compileE, ihL _ _ m (Nat.le_trans hd.1 (by omega)) hm',
              ihE _ _ m (Nat.le_trans hd.2 (by omega)) hm', ihE b _ m (by omega) hm']
        | Let xs a =>
            simp only [bvl.exp_size] at h
            have hd := destLetSize a
            simp only [bvl_to_bvi.compileE, ihL _ _ m (Nat.le_trans hd.1 (by omega)) hm',
              ihE _ _ m (Nat.le_trans hd.2 (by omega)) hm', ihE a _ m (by omega) hm',
              ihL xs _ m (by omega) hm']
      · intro xs n m h hm
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        cases xs with
        | nil => rfl
        | cons x xs =>
            simp only [bvl.Aux.exps_size] at h
            simp only [bvl_to_bvi.compileL, ihE x _ m (by omega) (by omega),
              ihL xs _ m (by omega) (by omega)]

theorem compileLNil (m n : Nat) : bvl_to_bvi.compileL m n [] = ([],.Nil,n) := by
  cases m <;> rfl

theorem smartNil {α : Type} (a : misc.app_list α) : misc.SmartAppend a .Nil = a := by
  cases a <;> rfl

end Aux.M11PartD

namespace bvl_to_bvi
open HOL bvl bvi backend_common mlstring misc

/- HOL4: (∀n e. compile_exps n [e] = (let (x,y,z) = compile_exps_sing n e in ([x],y,z))) ∧
  (∀n es. compile_exps_list n es = compile_exps n es) -/
theorem compile_exps_sing_thm :
    (∀ n e, compile_exps n [e] = (let (x,y,z) := compile_exps_sing n e; ([x],y,z))) ∧
    (∀ n es, compile_exps_list n es = compile_exps n es) := by
  refine ⟨fun n e => ?_, fun _ _ => rfl⟩
  unfold compile_exps compile_exps_list compile_exps_sing
  rw [(Aux.M11PartD.compileFuel (bvl.exp_size e)).1 e n _ (Nat.le_refl _) (Nat.le_succ _)]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add,
    compileL, Aux.M11PartD.compileLNil, Aux.M11PartD.smartNil]

/- HOL4: !n xs. (LENGTH (FST (compile_exps n xs)) = LENGTH xs) -/
theorem compile_exps_LENGTH_lemma : ∀ n xs, (compile_exps n xs).1.length = xs.length := by
  intro n xs
  unfold compile_exps compile_exps_list
  exact Aux.M11PartD.compileL_length_of_bound _ _ _ (Aux.M11PartD.compile_exps_fuel_bound xs)
/- HOL4: (compile_exps n xs = (ys,aux,n1)) ==> (LENGTH ys = LENGTH xs) -/
theorem compile_exps_LENGTH (n xs ys aux n1) : compile_exps n xs = (ys,aux,n1) → ys.length = xs.length := by
  intro h
  have hp : (compile_exps n xs).1 = ys := by
    simpa only [Prod.fst] using congrArg Prod.fst h
  rw [← hp]
  exact compile_exps_LENGTH_lemma n xs
/- HOL4: (compile_exps n [x] = (c,aux,n1)) ==> ?y. c = [y] -/
theorem compile_exps_SING (n x c aux n1) : compile_exps n [x] = (c,aux,n1) → ∃ y, c = [y] := by
  intro h
  have hl := compile_exps_LENGTH n [x] c aux n1 h
  cases c with
  | nil => simp at hl
  | cons y ys =>
      cases ys with
      | nil => exact ⟨y,rfl⟩
      | cons z zs => simp at hl
/- HOL4: compile_single n (name,arg_count,exp,md) =
    let (c,aux,n1) = compile_exps_sing n exp in
      (List [(num_stubs + nss * name,arg_count,bvi_let$compile_exp c,md)] ++
       List (add_metadata md (append aux)), n1) -/
theorem compile_single_eq {α : Type} (n name arg_count exp) (md : α) :
    compile_single n (name,arg_count,exp,md) =
    (let (c,aux,n1) := compile_exps_sing n exp
     (misc.SmartAppend (misc.app_list.List [(bvl_num_stubs + bvl_to_bvi_namespaces * name,arg_count,bvi_let.compile_exp c,md)])
       (misc.app_list.List (add_metadata md (misc.append aux))),n1)) := by
  simp only [compile_single, compile_exps_sing_thm.1, List.headD_cons]
/- HOL4: ∀start n prog. compile_prog start n prog =
    (let k = global_count_list (MAP (λ(_,_,p,_). p) prog); (code,n1) = compile_list n prog in
       (InitGlobals_location,stubs (bvl_num_stubs + bvl_to_bvi_namespaces * start) k ++ append code,n1)) -/
theorem compile_prog_eq : ∀ start n prog, compile_prog start n prog =
    (let k := global_count_list (prog.map (fun q => q.2.2.1))
     let (code,n1) := compile_list n prog
     (InitGlobals_location,stubs (bvl_num_stubs + bvl_to_bvi_namespaces * start) k ++ misc.append code,n1)) := by
  intro start n prog
  simp only [compile_prog]
  rw [← alloc_glob_count_eq_global_count_list.2 (prog.map (fun q => q.2.2.1))]

end bvl_to_bvi
