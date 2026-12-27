import CakeML.Compiler.Backend.Bvi
import CakeML.Compiler.Backend.DataLang
import CakeML.Compiler.Backend.DataSimp
import CakeML.Compiler.Backend.DataLive
import CakeML.Compiler.Backend.DataSpace
import CakeML.Prelude.PatternMatches
import CakeML.Aux.M16PartZD.Pattern

open Classical
noncomputable section
namespace bvi_to_data
open HOL dataLang

/- HOL4:
  iAssign n1 op vs live env =
    if op_requires_names op then
      let xs = SOME (list_to_num_set (vs++live++env)) in
        if op = IntOp Greater then
          Assign n1 (IntOp Less) (REVERSE vs) xs
        else if op = IntOp GreaterEq then
          Assign n1 (IntOp LessEq) (REVERSE vs) xs
        else
          Assign n1 op vs xs
    else
      let k = op_space_req op (LENGTH vs) in
        if k = 0 then
          (if op = WordOp $ WordTest W8 (Compare Gt) then
             Assign n1 (WordOp $ WordTest W8 (Compare Lt)) (REVERSE vs) NONE
           else if op = WordOp $ WordTest W8 (Compare Geq) then
             Assign n1 (WordOp $ WordTest W8 (Compare Leq)) (REVERSE vs) NONE
           else
             Assign n1 op vs NONE)
        else Seq (MakeSpace k (list_to_num_set (vs++live++env)))
                 (Assign n1 op vs NONE)
-/
def iAssign (n1 : Nat) (op : closLang.op) (vs live env : List Nat) : prog :=
  if op_requires_names op then
    let xs := some (sptree.list_to_num_set (vs ++ live ++ env))
    if op = .IntOp .Greater then
      Assign n1 (.IntOp .Less) (REVERSE vs) xs
    else if op = .IntOp .GreaterEq then
      Assign n1 (.IntOp .LessEq) (REVERSE vs) xs
    else
      Assign n1 op vs xs
  else
    let k := data_space.op_space_req op (LENGTH vs)
    if k = 0 then
      if op = .WordOp (.WordTest .W8 (.Compare .Gt)) then
        Assign n1 (.WordOp (.WordTest .W8 (.Compare .Lt))) (REVERSE vs) none
      else if op = .WordOp (.WordTest .W8 (.Compare .Geq)) then
        Assign n1 (.WordOp (.WordTest .W8 (.Compare .Leq))) (REVERSE vs) none
      else
        Assign n1 op vs none
    else
      Seq (MakeSpace k (sptree.list_to_num_set (vs ++ live ++ env))) (Assign n1 op vs none)

/- HOL4:
  (compile (n:num) (env:num list) tail live [] =
    (Skip,[]:num list,n)) /\
  (compile n env tail live (x::y::xs) =
     let (c1,v1,n1) = compile n env F live [x] in
     let (c2,vs,n2) = compile n1 env F (HD v1::live) (y::xs) in
       (Seq c1 c2, HD v1 :: vs, n2)) /\
  (compile n env tail live [(Var v):bvi$exp] =
     let var = any_el v env 0n in
     if tail
     then (Return [var], [n], n+1)
     else (Skip, [var], MAX n (var+1))) /\
  (compile n env tail live [If x1 x2 x3] =
     let (c1,v1,n1) = compile n env F live [x1] in
     let (c2,v2,n2) = compile n1 env tail live [x2] in
     let (c3,v3,n3) = compile n2 env tail live [x3] in
       if tail then
         (Seq c1 (If (HD v1) c2 c3),[n3],n3+1)
       else
         (Seq c1 (If (HD v1) (Seq c2 (Move n3 (HD v2)))
                             (Seq c3 (Move n3 (HD v3)))),[n3],n3+1)) /\
  (compile n env tail live [Let xs x2] =
     let (c1,vs,n1) = compile n env F live xs in
     let (c2,v2,n2) = compile n1 (vs ++ env) tail live [x2] in
       (Seq c1 c2, v2, n2)) /\
  (compile n env tail live [Raise x1] =
     let (c1,v1,n1) = compile n env F live [x1] in
       (Seq c1 (Raise (HD v1)), v1, n1)) /\
  (compile n env tail live [Return xs] =
     let (c1,vs,n1) = compile n env F live xs in
       (Seq c1 (Return vs), [n1], n1+1)) /\
  (compile n env tail live [Op op xs] =
     let (c1,vs,n1) = compile n env F live xs in
     let c2 = Seq c1 (iAssign n1 op (REVERSE vs) live env) in
       (if tail then Seq c2 (Return [n1]) else c2, [n1], n1+1)) /\
  (compile n env tail live [Tick x1] =
     let (c1,v1,n1) = compile n env tail live [x1] in
       (Seq Tick c1, v1, n1)) /\
  (compile n env tail live [Force loc v] =
     let var = any_el v env 0n in
     let ret = (if tail then NONE
                else SOME (n, list_to_num_set (live ++ env))) in
       (Force ret loc var, [n], MAX (n+1) (var+1))) ∧
  (compile n env tail live [Call ticks dest xs NONE] =
     let (c1,vs,n1) = compile n env F live xs in
     let ret = (if tail then NONE
                else SOME ([n1], list_to_num_set (live ++ env))) in
       (Seq c1 (mk_ticks ticks (Call ret dest vs NONE)), [n1], n1+1)) /\
  (compile n env tail live [Call ticks dest xs (SOME handler)] =
     let (c1,vs,n1) = compile n env F live xs in
     let (c2,v,n2) = compile (n1+1) (n1::env) F live [handler] in
     let ret = SOME ([n2], list_to_num_set (live ++ env)) in
     let c3 = (if tail then Return [n2] else Skip) in
       (Seq c1 (mk_ticks ticks (Seq (Call ret dest vs (SOME (n1,Seq c2 (Move n2 (HD v))))) c3)), [n2], n2+1)) /\
  (compile n env tail live [LetCall rets ticks dest xs y] =
     let (c1,vs,n1) = compile n env F live xs in
       if y = Return (GENLIST Var rets) then
         [HOL4 proof text removed]
         (Seq c1 (mk_ticks ticks (Call NONE (SOME dest) vs NONE)), [n1], n1+1)
       else
         (* non-tailcall *)
         let rs = GENLIST (\i. n1+i) rets in
         let (c2,v,n2) = compile (n1+rets) (rs ++ env) tail live [y] in
         let ret = (SOME (rs, list_to_num_set (live ++ env))) in
           (Seq (Seq c1 (mk_ticks ticks (Call ret (SOME dest) vs NONE))) c2, v, n2))
-/
def compile (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) :
    List bvi.exp → prog × List Nat × Nat
  | [] => (Skip, [], n)
  | x :: y :: xs =>
      let (c1, v1, n1) := compile n env False live [x]
      let (c2, vs, n2) := compile n1 env False (HD v1 :: live) (y :: xs)
      (Seq c1 c2, HD v1 :: vs, n2)
  | [.Var v] =>
      let var := misc.any_el v env 0
      if tail then (Return [var], [n], n + 1)
      else (Skip, [var], MAX n (var + 1))
  | [.If x1 x2 x3] =>
      let (c1, v1, n1) := compile n env False live [x1]
      let (c2, v2, n2) := compile n1 env tail live [x2]
      let (c3, v3, n3) := compile n2 env tail live [x3]
      if tail then
        (Seq c1 (If (HD v1) c2 c3), [n3], n3 + 1)
      else
        (Seq c1 (If (HD v1) (Seq c2 (Move n3 (HD v2)))
                             (Seq c3 (Move n3 (HD v3)))), [n3], n3 + 1)
  | [.Let xs x2] =>
      let (c1, vs, n1) := compile n env False live xs
      let (c2, v2, n2) := compile n1 (vs ++ env) tail live [x2]
      (Seq c1 c2, v2, n2)
  | [.Raise x1] =>
      let (c1, v1, n1) := compile n env False live [x1]
      (Seq c1 (Raise (HD v1)), v1, n1)
  | [.Return xs] =>
      let (c1, vs, n1) := compile n env False live xs
      (Seq c1 (Return vs), [n1], n1 + 1)
  | [.Op op xs] =>
      let (c1, vs, n1) := compile n env False live xs
      let c2 := Seq c1 (iAssign n1 op (REVERSE vs) live env)
      (if tail then Seq c2 (Return [n1]) else c2, [n1], n1 + 1)
  | [.Tick x1] =>
      let (c1, v1, n1) := compile n env tail live [x1]
      (Seq Tick c1, v1, n1)
  | [.Force loc v] =>
      let var := misc.any_el v env 0
      let ret := if tail then none else some (n, sptree.list_to_num_set (live ++ env))
      (Force ret loc var, [n], MAX (n + 1) (var + 1))
  | [.Call ticks dest xs none] =>
      let (c1, vs, n1) := compile n env False live xs
      let ret := if tail then none else some ([n1], sptree.list_to_num_set (live ++ env))
      (Seq c1 (mk_ticks ticks (Call ret dest vs none)), [n1], n1 + 1)
  | [.Call ticks dest xs (some handler)] =>
      let (c1, vs, n1) := compile n env False live xs
      let (c2, v, n2) := compile (n1 + 1) (n1 :: env) False live [handler]
      let ret := some ([n2], sptree.list_to_num_set (live ++ env))
      let c3 := if tail then Return [n2] else Skip
      (Seq c1 (mk_ticks ticks
        (Seq (Call ret dest vs (some (n1, Seq c2 (Move n2 (HD v))))) c3)), [n2], n2 + 1)
  | [.LetCall rets ticks dest xs y] =>
      let (c1, vs, n1) := compile n env False live xs
      if y = bvi.Return (GENLIST bvi.Var rets) then
        (Seq c1 (mk_ticks ticks (Call none (some dest) vs none)), [n1], n1 + 1)
      else
        let rs := GENLIST (fun i => n1 + i) rets
        let (c2, v, n2) := compile (n1 + rets) (rs ++ env) tail live [y]
        let ret := some (rs, sptree.list_to_num_set (live ++ env))
        (Seq (Seq c1 (mk_ticks ticks (Call ret (some dest) vs none))) c2, v, n2)
termination_by es => sizeOf es
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have hy : 0 < sizeOf y := by cases y <;> simp <;> omega
      omega

mutual
/- HOL4:
  (compile_sing n env tail live ((Var v):bvi$exp) =
     let var = any_el v env 0n in
     if tail
     then (Return [var], n, n+1)
     else (Skip, var, MAX n (var+1))) /\
  (compile_sing n env tail live (If x1 x2 x3) =
     let (c1,v1,n1) = compile_sing n env F live x1 in
     let (c2,v2,n2) = compile_sing n1 env tail live x2 in
     let (c3,v3,n3) = compile_sing n2 env tail live x3 in
       if tail then
         (Seq c1 (If v1 c2 c3),n3,n3+1)
       else
         (Seq c1 (If v1 (Seq c2 (Move n3 v2))
                           (Seq c3 (Move n3 v3))),n3,n3+1)) /\
  (compile_sing n env tail live (Let xs x2) =
     let (c1,vs,n1) = compile_list n env live xs in
     let (c2,v2,n2) = compile_sing n1 (vs ++ env) tail live x2 in
       (Seq c1 c2, v2, n2)) /\
  (compile_sing n env tail live (Raise x1) =
     let (c1,v1,n1) = compile_sing n env F live x1 in
       (Seq c1 (Raise v1), v1, n1)) /\
  (compile_sing n env tail live (Return xs) =
     let (c1,vs,n1) = compile_list n env live xs in
       (Seq c1 (Return vs), n1, n1+1)) /\
  (compile_sing n env tail live (Op op xs) =
     let (c1,vs,n1) = compile_list n env live xs in
     let c2 = Seq c1 (iAssign n1 op (REVERSE vs) live env) in
       (if tail then Seq c2 (Return [n1]) else c2, n1, n1+1)) /\
  (compile_sing n env tail live (Tick x1) =
     let (c1,v1,n1) = compile_sing n env tail live x1 in
       (Seq Tick c1, v1, n1)) /\
  (compile_sing n env tail live (Force loc v) =
     let var = any_el v env 0n in
     let ret = (if tail then NONE
                else SOME (n, list_to_num_set (live ++ env))) in
       (Force ret loc var, n, MAX (n+1) (var+1))) ∧
  (compile_sing n env tail live (Call ticks dest xs NONE) =
     let (c1,vs,n1) = compile_list n env live xs in
     let ret = (if tail then NONE
                else SOME ([n1], list_to_num_set (live ++ env))) in
       (Seq c1 (mk_ticks ticks (Call ret dest vs NONE)), n1, n1+1)) /\
  (compile_sing n env tail live (Call ticks dest xs (SOME handler)) =
     let (c1,vs,n1) = compile_list n env live xs in
     let (c2,v,n2) = compile_sing (n1+1) (n1::env) F live handler in
     let ret = SOME ([n2], list_to_num_set (live ++ env)) in
     let c3 = (if tail then Return [n2] else Skip) in
       (Seq c1 (mk_ticks ticks
          (Seq (Call ret dest vs (SOME (n1,Seq c2 (Move n2 v)))) c3)),
        n2, n2+1)) /\
  (compile_sing n env tail live (LetCall rets ticks dest xs y) =
     let (c1,vs,n1) = compile_list n env live xs in
       if y = Return (GENLIST Var rets) then
         [HOL4 proof text removed]
         (Seq c1 (mk_ticks ticks (Call NONE (SOME dest) vs NONE)), n1, n1+1)
       else
         (* non-tailcall *)
         let rs = GENLIST (\i. n1+i) rets in
         let (c2,v,n2) = compile_sing (n1+rets) (rs ++ env) tail live y in
         let ret = (SOME (rs, list_to_num_set (live ++ env))) in
           (Seq (Seq c1 (mk_ticks ticks (Call ret (SOME dest) vs NONE))) c2, v, n2))
-/
def compile_sing (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) :
    bvi.exp → prog × Nat × Nat
  | .Var v =>
      let var := misc.any_el v env 0
      if tail then (Return [var], n, n + 1)
      else (Skip, var, MAX n (var + 1))
  | .If x1 x2 x3 =>
      let (c1, v1, n1) := compile_sing n env False live x1
      let (c2, v2, n2) := compile_sing n1 env tail live x2
      let (c3, v3, n3) := compile_sing n2 env tail live x3
      if tail then
        (Seq c1 (If v1 c2 c3), n3, n3 + 1)
      else
        (Seq c1 (If v1 (Seq c2 (Move n3 v2)) (Seq c3 (Move n3 v3))), n3, n3 + 1)
  | .Let xs x2 =>
      let (c1, vs, n1) := compile_list n env live xs
      let (c2, v2, n2) := compile_sing n1 (vs ++ env) tail live x2
      (Seq c1 c2, v2, n2)
  | .Raise x1 =>
      let (c1, v1, n1) := compile_sing n env False live x1
      (Seq c1 (Raise v1), v1, n1)
  | .Return xs =>
      let (c1, vs, n1) := compile_list n env live xs
      (Seq c1 (Return vs), n1, n1 + 1)
  | .Op op xs =>
      let (c1, vs, n1) := compile_list n env live xs
      let c2 := Seq c1 (iAssign n1 op (REVERSE vs) live env)
      (if tail then Seq c2 (Return [n1]) else c2, n1, n1 + 1)
  | .Tick x1 =>
      let (c1, v1, n1) := compile_sing n env tail live x1
      (Seq Tick c1, v1, n1)
  | .Force loc v =>
      let var := misc.any_el v env 0
      let ret := if tail then none else some (n, sptree.list_to_num_set (live ++ env))
      (Force ret loc var, n, MAX (n + 1) (var + 1))
  | .Call ticks dest xs none =>
      let (c1, vs, n1) := compile_list n env live xs
      let ret := if tail then none else some ([n1], sptree.list_to_num_set (live ++ env))
      (Seq c1 (mk_ticks ticks (Call ret dest vs none)), n1, n1 + 1)
  | .Call ticks dest xs (some handler) =>
      let (c1, vs, n1) := compile_list n env live xs
      let (c2, v, n2) := compile_sing (n1 + 1) (n1 :: env) False live handler
      let ret := some ([n2], sptree.list_to_num_set (live ++ env))
      let c3 := if tail then Return [n2] else Skip
      (Seq c1 (mk_ticks ticks
        (Seq (Call ret dest vs (some (n1, Seq c2 (Move n2 v)))) c3)), n2, n2 + 1)
  | .LetCall rets ticks dest xs y =>
      let (c1, vs, n1) := compile_list n env live xs
      if y = bvi.Return (GENLIST bvi.Var rets) then
        (Seq c1 (mk_ticks ticks (Call none (some dest) vs none)), n1, n1 + 1)
      else
        let rs := GENLIST (fun i => n1 + i) rets
        let (c2, v, n2) := compile_sing (n1 + rets) (rs ++ env) tail live y
        let ret := some (rs, sptree.list_to_num_set (live ++ env))
        (Seq (Seq c1 (mk_ticks ticks (Call ret (some dest) vs none))) c2, v, n2)
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega

/- HOL4:
  (compile_list (n:num) (env:num list) live [] =
    (Skip,[]:num list,n)) /\
  (compile_list n env live (x::xs) =
     let (c1,v1,n1) = compile_sing n env F live x in
       if NULL xs then (c1,[v1],n1) else
         let (c2,vs,n2) = compile_list n1 env (v1::live) xs in
           (Seq c1 c2, v1 :: vs, n2))
-/
def compile_list (n : Nat) (env live : List Nat) : List bvi.exp → prog × List Nat × Nat
  | [] => (Skip, [], n)
  | x :: xs =>
      let (c1, v1, n1) := compile_sing n env False live x
      if NULL xs then (c1, [v1], n1)
      else
        let (c2, vs, n2) := compile_list n1 env (v1 :: live) xs
        (Seq c1 c2, v1 :: vs, n2)
termination_by es => sizeOf es
decreasing_by all_goals simp_wf <;> omega
end

/- HOL4:
  optimise prog = data_space$compile (simp (FST (data_live$compile prog LN)) Skip)
-/
def optimise (p : prog) : prog :=
  data_space.compile (data_simp.simp (data_live.compile p LN).1 Skip)

/- HOL4:
  compile_exp arg_count exp =
    optimise (FST (compile arg_count (COUNT_LIST arg_count) T [] [exp]))
-/
def compile_exp (arg_count : Nat) (exp : bvi.exp) : prog :=
  optimise (compile arg_count (COUNT_LIST arg_count) True [] [exp]).1

/- HOL4:
  compile_part (name:num, arg_count, exp, md) =
    (name, arg_count, compile_exp arg_count exp, md)
-/
def compile_part {α : Type} : Nat × Nat × bvi.exp × α → Nat × Nat × prog × α
  | (name, arg_count, exp, md) => (name, arg_count, compile_exp arg_count exp, md)

/- HOL4:
  compile_prog prog = MAP compile_part prog
-/
def compile_prog {α : Type} (parts : List (Nat × Nat × bvi.exp × α)) :
    List (Nat × Nat × prog × α) :=
  MAP compile_part parts

/- HOL4:
  !n env tail live xs.
      n <= SND (SND (compile n env tail live xs))
-/
theorem compile_LESS_EQ_lemma :
    ∀ (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (xs : List bvi.exp),
      n ≤ (compile n env tail live xs).2.2 := by
  intro n env tail live xs
  fun_induction compile n env tail live xs
  all_goals try simp only [MAX]
  all_goals repeat' split
  all_goals try simp_all only
  all_goals omega

/- HOL4:
   !n env tail live xs c vs new_var.
      (compile n env tail live xs = (c,vs,new_var)) ==> n <= new_var
-/
theorem compile_LESS_EQ :
    ∀ (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (xs : List bvi.exp)
      (c : dataLang.prog) (vs : List Nat) (new_var : Nat),
      compile n env tail live xs = (c, vs, new_var) → n ≤ new_var := by
  intro n env tail live xs c vs new_var h
  simpa only [h] using compile_LESS_EQ_lemma n env tail live xs

/- HOL4:
  !n env tail live xs.
      (LENGTH (FST (SND (compile n env tail live xs))) = LENGTH xs)
-/
theorem compile_LENGTH_lemma :
    ∀ (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (xs : List bvi.exp),
      LENGTH (compile n env tail live xs).2.1 = LENGTH xs := by
  intro n env tail live xs
  fun_induction compile n env tail live xs
  all_goals repeat' split
  all_goals simp_all only [LENGTH, List.length_cons, List.length_nil]

/- HOL4:
   !n env tail live xs c vs new_var.
      (compile n env tail live xs = (c,vs,new_var)) ==> (LENGTH vs = LENGTH xs)
-/
theorem compile_LENGTH :
    ∀ (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat) (xs : List bvi.exp)
      (c : dataLang.prog) (vs : List Nat) (new_var : Nat),
      compile n env tail live xs = (c, vs, new_var) → LENGTH vs = LENGTH xs := by
  intro n env tail live xs c vs new_var h
  simpa only [h] using compile_LENGTH_lemma n env tail live xs

/- HOL4:
   (compile n env tail live [x] = (c,vs,new_var)) ==> ?t. vs = [t]
-/
theorem compile_SING_IMP (n : Nat) (env : List Nat) (tail : Prop) (live : List Nat)
    (x : bvi.exp) (c : dataLang.prog) (vs : List Nat) (new_var : Nat) :
    compile n env tail live [x] = (c, vs, new_var) → ∃ t, vs = [t] := by
  intro h
  exact List.length_eq_one_iff.mp (compile_LENGTH n env tail live [x] c vs new_var h)

end bvi_to_data

/-! ## More theorems of the script -/

namespace bvi_to_data
open Classical
open HOL
open ast (opb thunk_op)
open backend_common (SmallDiv SmallMod smallnum_op)
open bvi (exp)
open closLang (BlockOp ConfigGC ConsExtend CopyByte CopyWord FFI FromList GreaterEq Install IntOp LessEq ListAppend MemOp Mult PolyCompare RefArray RefByte ScanByte Smallnum StringCmp XorByte block_op glob_op int_op mem_op op word_op)
open dataLang (op_requires_names op_space_reset prog)
open mlstring (mlstring)

/- HOL4: ∀op.
    op_space_reset op ⇔
    PMATCH op
      [PMATCH_ROW (λ_. IntOp Add) (λ_. T) (λ_. T); PMATCH_ROW (λ_. IntOp Sub) (λ_. T) (λ_. T);
       PMATCH_ROW (λ_. IntOp Mult) (λ_. T) (λ_. T); PMATCH_ROW (λ_. IntOp Div) (λ_. T) (λ_. T);
       PMATCH_ROW (λ_. IntOp Mod) (λ_. T) (λ_. T); PMATCH_ROW (λ_. IntOp Less) (λ_. T) (λ_. T);
       PMATCH_ROW (λ_. IntOp LessEq) (λ_. T) (λ_. T); PMATCH_ROW (λ_. IntOp Greater) (λ_. T) (λ_. T);
       PMATCH_ROW (λ_. IntOp GreaterEq) (λ_. T) (λ_. T); PMATCH_ROW (λ_. BlockOp Equal) (λ_. T) (λ_. T);
       PMATCH_ROW (λ_. BlockOp PolyCompare) (λ_. T) (λ_. T); PMATCH_ROW (λ_. BlockOp ListAppend) (λ_. T) (λ_. T);
       PMATCH_ROW (λ_0. BlockOp (FromList _0)) (λ_0. T) (λ_0. T);
       PMATCH_ROW (λ_0. BlockOp (ConsExtend _0)) (λ_0. T) (λ_0. T); PMATCH_ROW (λ_. MemOp RefArray) (λ_. T) (λ_. T);
       PMATCH_ROW (λ_0. MemOp (RefByte _0)) (λ_0. T) (λ_0. T);
       PMATCH_ROW (λnew_flag. MemOp (CopyWord new_flag)) (λnew_flag. T) (λnew_flag. new_flag);
       PMATCH_ROW (λnew_flag. MemOp (CopyByte new_flag)) (λnew_flag. T) (λnew_flag. new_flag);
       PMATCH_ROW (λ_. MemOp ConfigGC) (λ_. T) (λ_. T); PMATCH_ROW (λ_0. FFI _0) (λ_0. T) (λ_0. T);
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. F)] -/
theorem op_space_reset_pmatch (op : closLang.op) :
    op_space_reset op =
      PMATCH op
        [PMATCH_ROW (fun (_ : Unit) => IntOp int_op.Add) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => IntOp int_op.Sub) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => IntOp Mult) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => IntOp int_op.Div) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => IntOp int_op.Mod) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => IntOp closLang.Less) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => IntOp LessEq) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => IntOp closLang.Greater) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => IntOp GreaterEq) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => BlockOp closLang.Equal) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => BlockOp PolyCompare) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_ : Unit) => BlockOp ListAppend) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_0 : Nat) => BlockOp (FromList _0)) (fun (_0 : Nat) => True) fun (_0 : Nat) => True,
          PMATCH_ROW (fun (_0 : Nat) => BlockOp (ConsExtend _0)) (fun (_0 : Nat) => True) fun (_0 : Nat) => True,
          PMATCH_ROW (fun (_ : Unit) => MemOp RefArray) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_0 : Prop) => MemOp (RefByte _0)) (fun (_0 : Prop) => True) fun (_0 : Prop) => True,
          PMATCH_ROW (fun (new_flag : Prop) => MemOp (CopyWord new_flag)) (fun (new_flag : Prop) => True)
            fun (new_flag : Prop) => new_flag,
          PMATCH_ROW (fun (new_flag : Prop) => MemOp (CopyByte new_flag)) (fun (new_flag : Prop) => True)
            fun (new_flag : Prop) => new_flag,
          PMATCH_ROW (fun (_ : Unit) => MemOp ConfigGC) (fun (_ : Unit) => True) fun (_ : Unit) => True,
          PMATCH_ROW (fun (_0 : mlstring) => FFI _0) (fun (_0 : mlstring) => True) fun (_0 : mlstring) => True,
          PMATCH_ROW (fun (_0 : closLang.op) => _0) (fun (_0 : closLang.op) => True) fun (_0 : closLang.op) => False] := by
  cases op
  case' IntOp i => cases i
  case' BlockOp b => cases b
  case' MemOp m => cases m
  open Aux.M16PartZD in
    all_goals simp [op_space_reset, PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, unitChoice, -eq_iff_iff]

/- HOL4: ∀op.
    op_requires_names op ⇔
    op_space_reset op ∨
    case op of
      Label v8 => F
    | FFI n => T
    | IntOp (Const v19) => F
    | IntOp Add => F
    | IntOp Sub => F
    | IntOp Mult => F
    | IntOp Div => F
    | IntOp Mod => F
    | IntOp Less => F
    | IntOp LessEq => F
    | IntOp Greater => F
    | IntOp GreaterEq => F
    | IntOp (IsSmallnum v20) => F
    | IntOp (Smallnum SmallAdd) => F
    | IntOp (Smallnum SmallSub) => F
    | IntOp (Smallnum SmallMult) => F
    | IntOp (Smallnum SmallDiv) => T
    | IntOp (Smallnum SmallMod) => T
    | IntOp (Smallnum SmallLess) => F
    | IntOp (Smallnum SmallLessEq) => F
    | IntOp (Smallnum SmallGreater) => F
    | IntOp (Smallnum SmallGreaterEq) => F
    | IntOp (Smallnum SmallEqual) => F
    | WordOp v11 => F
    | BlockOp v12 => F
    | GlobOp v13 => F
    | MemOp Ref => F
    | MemOp Update => F
    | MemOp El => F
    | MemOp Length => F
    | MemOp LengthByte => F
    | MemOp (RefByte v31) => F
    | MemOp RefArray => F
    | MemOp (ScanByte neq) => T
    | MemOp DerefByte => F
    | MemOp UpdateByte => F
    | MemOp DerefBit => F
    | MemOp UpdateBit => F
    | MemOp ConcatByteVec => F
    | MemOp (CopyWord new_flag) => T
    | MemOp (CopyByte new_flag') => T
    | MemOp FromListByte => F
    | MemOp ToListByte => F
    | MemOp LengthByteVec => F
    | MemOp DerefByteVec => F
    | MemOp (StringCmp b cmp) => T
    | MemOp XorByte => T
    | MemOp BoundsCheckArray => F
    | MemOp BoundsCheckBit => F
    | MemOp (BoundsCheckByte v37) => F
    | MemOp (MutCons v38 v39) => F
    | MemOp UpdateCons => F
    | MemOp FinaliseCons => F
    | MemOp ConfigGC => F
    | Install => T
    | ThunkOp v15 => F -/
theorem op_requires_names_eqn (op : closLang.op) :
    op_requires_names op =
      (op_space_reset op ∨
        match op with
        | .FFI _ => True
        | .IntOp v10 =>
          (match v10 with
          | .Smallnum v21 =>
            (match v21 with
            | .SmallDiv => True
            | .SmallMod => True
            | _ => False)
          | _ => False)
        | .MemOp v14 =>
          (match v14 with
          | .ScanByte _ => True
          | .CopyWord _ => True
          | .CopyByte _ => True
          | .StringCmp _ _ => True
          | .XorByte => True
          | _ => False)
        | .Install => True
        | _ => False) := by
  cases op
  case' IntOp i =>
    cases i
    case' Smallnum s => cases s
  case' MemOp m => cases m
  all_goals simp [op_requires_names, -eq_iff_iff]

/- HOL4: ∀op.
    op_requires_names op ⇔
    op_space_reset op ∨
    PMATCH op
      [PMATCH_ROW (λn. FFI n) (λn. T) (λn. T); PMATCH_ROW (λ_. Install) (λ_. T) (λ_. T);
       PMATCH_ROW (λnew_flag. MemOp (CopyWord new_flag)) (λnew_flag. T) (λnew_flag. T);
       PMATCH_ROW (λnew_flag. MemOp (CopyByte new_flag)) (λnew_flag. T) (λnew_flag. T);
       PMATCH_ROW (λ_. IntOp (Smallnum SmallDiv)) (λ_. T) (λ_. T);
       PMATCH_ROW (λ_. IntOp (Smallnum SmallMod)) (λ_. T) (λ_. T);
       PMATCH_ROW (λneq. MemOp (ScanByte neq)) (λneq. T) (λneq. T); PMATCH_ROW (λ_. MemOp XorByte) (λ_. T) (λ_. T);
       PMATCH_ROW (λ(b,cmp). MemOp (StringCmp b cmp)) (λ(b,cmp). T) (λ(b,cmp). T);
       PMATCH_ROW (λ_0. _0) (λ_0. T) (λ_0. F)] -/
theorem op_requires_names_pmatch (op : closLang.op) :
    op_requires_names op =
      (op_space_reset op ∨
        PMATCH op
          [PMATCH_ROW (fun (n : mlstring) => FFI n) (fun (n : mlstring) => True) fun (n : mlstring) => True,
            PMATCH_ROW (fun (_ : Unit) => Install) (fun (_ : Unit) => True) fun (_ : Unit) => True,
            PMATCH_ROW (fun (new_flag : Prop) => MemOp (CopyWord new_flag)) (fun (new_flag : Prop) => True)
              fun (new_flag : Prop) => True,
            PMATCH_ROW (fun (new_flag : Prop) => MemOp (CopyByte new_flag)) (fun (new_flag : Prop) => True)
              fun (new_flag : Prop) => True,
            PMATCH_ROW (fun (_ : Unit) => IntOp (Smallnum SmallDiv)) (fun (_ : Unit) => True) fun (_ : Unit) => True,
            PMATCH_ROW (fun (_ : Unit) => IntOp (Smallnum SmallMod)) (fun (_ : Unit) => True) fun (_ : Unit) => True,
            PMATCH_ROW (fun (neq : Prop) => MemOp (ScanByte neq)) (fun (neq : Prop) => True) fun (neq : Prop) => True,
            PMATCH_ROW (fun (_ : Unit) => MemOp XorByte) (fun (_ : Unit) => True) fun (_ : Unit) => True,
            PMATCH_ROW (fun (b, cmp) => MemOp (StringCmp b cmp) : Prop × opb → closLang.op) (fun (_, _) => True)
              fun (_, _) => True,
            PMATCH_ROW (fun (_0 : closLang.op) => _0) (fun (_0 : closLang.op) => True) fun (_0 : closLang.op) => False]) := by
  rw [op_requires_names_eqn]
  cases op
  case' IntOp i =>
    cases i
    case' Smallnum s => cases s
  case' MemOp m => cases m
  open Aux.M16PartZD in
    all_goals simp [PMATCH, PMATCH_ROW, rowCond, noChoice, eqChoice, unitChoice, pairEq, -eq_iff_iff]

/- HOL4: (∀n env t l x c1 v1 n1. compile_sing n env t l x = (c1,v1,n1) ⇒ compile n env t l [x] = (c1,[v1],n1)) ∧
  ∀n env l xs. compile_list n env l xs = compile n env F l xs -/
theorem compile_sing_eq :
    (∀ (n : Nat) (env : List Nat) (t : Prop) (l : List Nat) (x : exp) (c1 : prog) (v1 n1 : Nat),
        compile_sing n env t l x = (c1, v1, n1) → compile n env t l [x] = (c1, [v1], n1)) ∧
      ∀ (n : Nat) (env l : List Nat) (xs : List exp), compile_list n env l xs = compile n env False l xs := by
  have both :
      (∀ n env t l x, compile n env t l [x] =
        let r := compile_sing n env t l x
        (r.1, [r.2.1], r.2.2)) ∧
      (∀ n env l xs, compile n env False l xs = compile_list n env l xs) := by
    apply compile_sing.mutual_induct
    all_goals intros
    all_goals first
      | rw [compile_sing, compile]
      | rw [compile_list]; try rw [compile]
    case' case16 => cases ‹List exp›
    case' case17 => cases ‹List exp›
    case' case17.cons => rw [compile]
    all_goals simp_all +zetaDelta [HD, NULL]
  constructor
  · intro n env t l x c v k h
    rw [both.1, h]
  · intro n env l xs
    exact (both.2 n env l xs).symm

/- HOL4: compile_exp arg_count exp = optimise (FST (compile_sing arg_count (COUNT_LIST arg_count) T [] exp)) -/
theorem compile_exp_eq (arg_count : Nat) (exp : bvi.exp) :
    compile_exp arg_count exp = optimise (Prod.fst (compile_sing arg_count (COUNT_LIST arg_count) True [] exp)) := by
  unfold compile_exp
  obtain ⟨c, v, n, h⟩ : ∃ c v n, compile_sing arg_count (COUNT_LIST arg_count) True [] exp = (c, v, n) :=
    ⟨_, _, _, rfl⟩
  rw [compile_sing_eq.1 _ _ _ _ _ _ _ _ h, h]

end bvi_to_data
