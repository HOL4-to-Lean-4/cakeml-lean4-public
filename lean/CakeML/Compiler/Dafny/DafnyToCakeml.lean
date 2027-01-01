import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_to_cakeml
open HOL
open ast (Aalloc Andalso App Apps Arith Asub Aupdate Aw8alloc CharT Compare Con Dexn Dlet Dletrec Equality FFI FromTo Fun Funs Geq Handle Ident Implode IntLit Leq Letrec Log Mat NoLocs Opapp Opassign Opderef Opref Orelse Pany Pcon Pvar Raise RoundDown Seqs StrLit Strcat Test Word8 arith ast_t dec div_round locs lop op opb pat prim_type test)
open dafny_ast (bin_op lhs_exp member_decl program rhs_exp statement type un_op)
open mlint (num_to_str)
open mlstring (implode mlstring strcat)
open result_monad (bind result_mmap result_mmap2)

/- HOL4: cml_list [] = Con (SOME (Short «[]»)) [] ∧ ∀x rest. cml_list (x::rest) = Con (SOME (Short «::»)) [x; cml_list rest] -/
def cml_list : List ast.exp → ast.exp
  | [] => Con (some («namespace».Short (implode (lit "[]")))) []
  | x :: rest => Con (some («namespace».Short (implode (lit "::")))) [x, cml_list rest]

/- HOL4: (∀cml_e. cml_new_refs [] cml_e = cml_e) ∧
  ∀n ns cml_e. cml_new_refs (n::ns) cml_e = Let (SOME n) (App Opref [Lit (IntLit 0)]) (cml_new_refs ns cml_e) -/
def cml_new_refs : List mlstring → ast.exp → ast.exp
  | [], cml_e => cml_e
  | n :: ns, cml_e =>
    ast.Let (some n) (App Opref [ast.Lit (IntLit (int_of_num 0))]) (cml_new_refs ns cml_e)

/- HOL4: ∀ins body. cml_fun ins body = case ins of [] => («»,body) | i::ins => (i,Funs ins body) -/
def cml_fun (ins : List mlstring) (body : ast.exp) : mlstring × ast.exp :=
  match ins with
  | [] => (implode [], body)
  | i :: ins => (i, Funs ins body)

/- HOL4: ∀idx. cml_tup_vname idx = « » ^ toString idx -/
def cml_tup_vname (idx : Nat) : mlstring := strcat (implode (lit " ")) (num_to_str idx)

/- HOL4: Stuple [e] = e ∧ Stuple [] = Unit ∧ Stuple (v::v4::v5) = Tuple (v::v4::v5) -/
def Stuple : List ast.exp → ast.exp
  | [e] => e
  | [] => Con none []
  | v :: v4 :: v5 => Con none (v :: v4 :: v5)

/- HOL4: Pstuple [pvar] = pvar ∧ Pstuple [] = Pcon NONE [] ∧ Pstuple (v::v4::v5) = Pcon NONE (v::v4::v5) -/
def Pstuple : List pat → pat
  | [pvar] => pvar
  | [] => Pcon none []
  | v :: v4 :: v5 => Pcon none (v :: v4 :: v5)

/- HOL4: ∀len cml_te cml_e.
    cml_tup_case len cml_te cml_e =
    (let tup_pvars = GENLIST (λn. Pvar (cml_tup_vname n)) len in Mat cml_te [(Pstuple tup_pvars,cml_e)]) -/
def cml_tup_case (len : Nat) (cml_te : ast.exp) (cml_e : ast.exp) : ast.exp :=
  let tup_pvars := GENLIST (fun n => Pvar (cml_tup_vname n)) len;
  Mat cml_te [(Pstuple tup_pvars, cml_e)]

/- HOL4: ∀len cml_te idx. cml_tup_select len cml_te idx = cml_tup_case len cml_te (Var (Short (cml_tup_vname idx))) -/
def cml_tup_select (len : Nat) (cml_te : ast.exp) (idx : Nat) : ast.exp :=
  cml_tup_case len cml_te (Ident («namespace».Short (cml_tup_vname idx)))

/- HOL4: ∀len init.
    cml_alloc_arr len init =
    (let len_n = « len» in Let (SOME len_n) len (Tuple [Var (Short len_n); App Aalloc [Var (Short len_n); init]])) -/
def cml_alloc_arr (len : ast.exp) (init : ast.exp) : ast.exp :=
  let len_n := implode (lit " len");
  ast.Let (some len_n) len
    (Con none [Ident («namespace».Short len_n), App Aalloc [Ident («namespace».Short len_n), init]])

/- HOL4: ∀cml_e. cml_get_arr_dim cml_e = cml_tup_select 2 cml_e 0 -/
def cml_get_arr_dim (cml_e : ast.exp) : ast.exp := cml_tup_select 2 cml_e 0

/- HOL4: ∀cml_e. cml_get_arr_data cml_e = cml_tup_select 2 cml_e 1 -/
def cml_get_arr_data (cml_e : ast.exp) : ast.exp := cml_tup_select 2 cml_e 1

/- HOL4: cml_apps id [] = App Opapp [id; Unit] ∧ cml_apps id (v2::v3) = Apps id (v2::v3) -/
def cml_apps : ast.exp → List ast.exp → ast.exp
  | id, [] => App Opapp [id, Con none []]
  | id, v2 :: v3 => Apps id (v2 :: v3)

/- HOL4: (∀lhss lhs cml_rhss cml_rhs cml_e.
     cml_lets (lhs::lhss) (cml_rhs::cml_rhss) cml_e =
     do rest <- cml_lets lhss cml_rhss cml_e; INR (Let (SOME lhs) cml_rhs rest) od) ∧
  (∀cml_e. cml_lets [] [] cml_e = INR cml_e) ∧
  (∀v2 v11 v10. cml_lets (v10::v11) [] v2 = INL «cml_lets: Length mismatch») ∧
  ∀v7 v6 v2. cml_lets [] (v6::v7) v2 = INL «cml_lets: Length mismatch» -/
def cml_lets : List mlstring → List ast.exp → ast.exp → mlstring ⊕ ast.exp
  | lhs :: lhss, cml_rhs :: cml_rhss, cml_e =>
    result_monad.bind (cml_lets lhss cml_rhss cml_e) fun rest => Sum.inr (ast.Let (some lhs) cml_rhs rest)
  | [], [], cml_e => Sum.inr cml_e
  | v10 :: v11, [], v2 => Sum.inl (implode (lit "cml_lets: Length mismatch"))
  | [], v6 :: v7, v2 => Sum.inl (implode (lit "cml_lets: Length mismatch"))

/- HOL4: ∀mns n cml_es. cml_fapp mns n cml_es = cml_apps (Var (mk_id mns n)) cml_es -/
def cml_fapp (mns : List mlstring) (n : mlstring) (cml_es : List ast.exp) : ast.exp :=
  cml_apps (Ident («namespace».mk_id mns n)) cml_es

/- HOL4: ∀v. cml_read_var v = App Opderef [Var (Short v)] -/
def cml_read_var (v : mlstring) : ast.exp := App Opderef [Ident («namespace».Short v)]

/- HOL4: ∀cml_e. from_un_op Not cml_e = App (Arith Not BoolT) [cml_e] -/
def from_un_op : un_op → ast.exp → ast.exp
  | un_op.Not, cml_e => App (Arith ast.Not ast.BoolT) [cml_e]

/- HOL4: (∀cml_e₀ cml_e₁. from_bin_op Lt cml_e₀ cml_e₁ = App (Test (Compare Lt) IntT) [cml_e₀; cml_e₁]) ∧
  (∀cml_e₀ cml_e₁. from_bin_op Le cml_e₀ cml_e₁ = App (Test (Compare Leq) IntT) [cml_e₀; cml_e₁]) ∧
  (∀cml_e₀ cml_e₁. from_bin_op Ge cml_e₀ cml_e₁ = App (Test (Compare Geq) IntT) [cml_e₀; cml_e₁]) ∧
  (∀cml_e₀ cml_e₁. from_bin_op Eq cml_e₀ cml_e₁ = App Equality [cml_e₀; cml_e₁]) ∧
  (∀cml_e₀ cml_e₁.
     from_bin_op Neq cml_e₀ cml_e₁ =
     (let n_e₁ = « r» in Let (SOME n_e₁) cml_e₁ (If (App Equality [cml_e₀; Var (Short n_e₁)]) False True))) ∧
  (∀cml_e₀ cml_e₁. from_bin_op Sub cml_e₀ cml_e₁ = App (Arith Sub IntT) [cml_e₀; cml_e₁]) ∧
  (∀cml_e₀ cml_e₁. from_bin_op Add cml_e₀ cml_e₁ = App (Arith Add IntT) [cml_e₀; cml_e₁]) ∧
  (∀cml_e₀ cml_e₁. from_bin_op Mul cml_e₀ cml_e₁ = App (Arith Mul IntT) [cml_e₀; cml_e₁]) ∧
  (∀cml_e₀ cml_e₁. from_bin_op And cml_e₀ cml_e₁ = Log Andalso cml_e₀ cml_e₁) ∧
  (∀cml_e₀ cml_e₁. from_bin_op Or cml_e₀ cml_e₁ = Log Orelse cml_e₀ cml_e₁) ∧
  (∀cml_e₀ cml_e₁. from_bin_op Imp cml_e₀ cml_e₁ = If cml_e₀ cml_e₁ True) ∧
  (∀cml_e₀ cml_e₁.
     from_bin_op Mod cml_e₀ cml_e₁ =
     (let
        n_e₁ = « r»;
        neg_cml_e₁ = App (Arith Sub IntT) [Lit (IntLit 0); Var (Short n_e₁)];
        cml_e₁_abs = If (App (Test (Compare Lt) IntT) [Var (Short n_e₁); Lit (IntLit 0)]) neg_cml_e₁ (Var (Short n_e₁))
      in
        Let (SOME n_e₁) cml_e₁ (App (Arith (Mod RoundDown) IntT) [cml_e₀; cml_e₁_abs]))) ∧
  ∀cml_e₀ cml_e₁.
    from_bin_op Div cml_e₀ cml_e₁ =
    (let
       n_e₁ = « r»;
       neg_cml_e₁ = App (Arith Sub IntT) [Lit (IntLit 0); Var (Short n_e₁)]
     in
       Let (SOME n_e₁) cml_e₁
         (If (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Var (Short n_e₁)])
            (App (Arith (Div RoundDown) IntT) [cml_e₀; Var (Short n_e₁)])
            (App (Arith Sub IntT) [Lit (IntLit 0); App (Arith (Div RoundDown) IntT) [cml_e₀; neg_cml_e₁]]))) -/
def from_bin_op : bin_op → ast.exp → ast.exp → ast.exp
  | bin_op.Lt, cml_e₀, cml_e₁ => App (Test (Compare ast.Lt) ast.IntT) [cml_e₀, cml_e₁]
  | bin_op.Le, cml_e₀, cml_e₁ => App (Test (Compare Leq) ast.IntT) [cml_e₀, cml_e₁]
  | bin_op.Ge, cml_e₀, cml_e₁ => App (Test (Compare Geq) ast.IntT) [cml_e₀, cml_e₁]
  | bin_op.Eq, cml_e₀, cml_e₁ => App Equality [cml_e₀, cml_e₁]
  | bin_op.Neq, cml_e₀, cml_e₁ =>
    let n_e₁ := implode (lit " r");
    ast.Let (some n_e₁) cml_e₁
      (ast.If (App Equality [cml_e₀, Ident («namespace».Short n_e₁)])
        (Con (some («namespace».Short (implode (lit "False")))) [])
        (Con (some («namespace».Short (implode (lit "True")))) []))
  | bin_op.Sub, cml_e₀, cml_e₁ => App (Arith ast.Sub ast.IntT) [cml_e₀, cml_e₁]
  | bin_op.Add, cml_e₀, cml_e₁ => App (Arith ast.Add ast.IntT) [cml_e₀, cml_e₁]
  | bin_op.Mul, cml_e₀, cml_e₁ => App (Arith ast.Mul ast.IntT) [cml_e₀, cml_e₁]
  | bin_op.And, cml_e₀, cml_e₁ => Log Andalso cml_e₀ cml_e₁
  | bin_op.Or, cml_e₀, cml_e₁ => Log Orelse cml_e₀ cml_e₁
  | bin_op.Imp, cml_e₀, cml_e₁ =>
    ast.If cml_e₀ cml_e₁ (Con (some («namespace».Short (implode (lit "True")))) [])
  | bin_op.Mod, cml_e₀, cml_e₁ =>
    let n_e₁ := implode (lit " r");
    let neg_cml_e₁ := App (Arith ast.Sub ast.IntT) [ast.Lit (IntLit (int_of_num 0)), Ident («namespace».Short n_e₁)];
    let cml_e₁_abs :=
      ast.If (App (Test (Compare ast.Lt) ast.IntT) [Ident («namespace».Short n_e₁), ast.Lit (IntLit (int_of_num 0))])
        neg_cml_e₁ (Ident («namespace».Short n_e₁));
    ast.Let (some n_e₁) cml_e₁ (App (Arith (ast.Mod RoundDown) ast.IntT) [cml_e₀, cml_e₁_abs])
  | bin_op.Div, cml_e₀, cml_e₁ =>
    let n_e₁ := implode (lit " r");
    let neg_cml_e₁ := App (Arith ast.Sub ast.IntT) [ast.Lit (IntLit (int_of_num 0)), Ident («namespace».Short n_e₁)];
    ast.Let (some n_e₁) cml_e₁
      (ast.If (App (Test (Compare ast.Lt) ast.IntT) [ast.Lit (IntLit (int_of_num 0)), Ident («namespace».Short n_e₁)])
        (App (Arith (ast.Div RoundDown) ast.IntT) [cml_e₀, Ident («namespace».Short n_e₁)])
        (App (Arith ast.Sub ast.IntT)
          [ast.Lit (IntLit (int_of_num 0)), App (Arith (ast.Div RoundDown) ast.IntT) [cml_e₀, neg_cml_e₁]]))

/- HOL4: (∀b. from_lit (BoolL b) = if b then True else False) ∧ (∀i. from_lit (IntL i) = Lit (IntLit i)) ∧
  ∀s. from_lit (StrL s) = Lit (StrLit s) -/
def from_lit : dafny_ast.lit → ast.exp
  | dafny_ast.lit.BoolL b =>
    if b then Con (some («namespace».Short (implode (lit "True")))) []
    else Con (some («namespace».Short (implode (lit "False")))) []
  | dafny_ast.lit.IntL i => ast.Lit (IntLit i)
  | dafny_ast.lit.StrL s => ast.Lit (StrLit s)

/- HOL4: ∀args. gen_arg_names args = GENLIST (λn. «a» ^ toString n) (LENGTH args) -/
def gen_arg_names {α : Type} (args : List α) : List mlstring :=
  GENLIST (fun n => strcat (implode (lit "a")) (num_to_str n)) (LENGTH args)

/- HOL4: (∀l. from_exp (Lit l) = INR (from_lit l)) ∧ (∀v. from_exp (Var v) = INR (cml_read_var v)) ∧
  (∀tst thn els.
     from_exp (If tst thn els) =
     do cml_tst <- from_exp tst; cml_thn <- from_exp thn; cml_els <- from_exp els; INR (If cml_tst cml_thn cml_els) od) ∧
  (∀uop e. from_exp (UnOp uop e) = do cml_e <- from_exp e; INR (from_un_op uop cml_e) od) ∧
  (∀e₁ e₀ bop.
     from_exp (BinOp bop e₀ e₁) =
     do
       cml_e₀ <- from_exp e₀;
       cml_e₁ <- from_exp e₁;
       n_e₀ <<- « l»;
       INR (Let (SOME n_e₀) cml_e₀ (from_bin_op bop (Var (Short n_e₀)) cml_e₁))
     od) ∧ (∀arr. from_exp (ArrLen arr) = do cml_arr <- from_exp arr; INR (cml_get_arr_dim cml_arr) od) ∧
  (∀idx arr.
     from_exp (ArrSel arr idx) =
     do
       cml_arr <- from_exp arr;
       cml_idx <- from_exp idx;
       n_arr <<- « arr»;
       INR (Let (SOME n_arr) cml_arr (App Asub [cml_get_arr_data (Var (Short n_arr)); cml_idx]))
     od) ∧
  (∀n args.
     from_exp (FunCall n args) = do cml_args <- map_from_exp args; INR (cml_fapp [] («dfy_» ^ n) (REVERSE cml_args)) od) ∧
  (∀v19 v18. from_exp (Forall v18 v19) = INL «from_exp: Unsupported expression») ∧
  (∀v20. from_exp (Old v20) = INL «from_exp: Unsupported expression») ∧
  (∀v21. from_exp (OldHeap v21) = INL «from_exp: Unsupported expression») ∧
  (∀v23 v22. from_exp (Let v22 v23) = INL «from_exp: Unsupported expression») ∧
  (∀v25 v24. from_exp (ForallHeap v24 v25) = INL «from_exp: Unsupported expression») ∧
  (∀v26. from_exp (Prev v26) = INL «from_exp: Unsupported expression») ∧
  (∀v27. from_exp (PrevHeap v27) = INL «from_exp: Unsupported expression») ∧
  (∀v28. from_exp (SetPrev v28) = INL «from_exp: Unsupported expression») ∧ map_from_exp [] = INR [] ∧
  ∀es e. map_from_exp (e::es) = do cml_e <- from_exp e; cml_es <- map_from_exp es; INR (cml_e::cml_es) od -/
mutual
def from_exp : dafny_ast.exp → mlstring ⊕ ast.exp
  | dafny_ast.exp.Lit l => Sum.inr (from_lit l)
  | dafny_ast.exp.Var v => Sum.inr (cml_read_var v)
  | dafny_ast.exp.Exp_If tst thn els =>
    result_monad.bind (from_exp tst) fun cml_tst =>
      result_monad.bind (from_exp thn) fun cml_thn =>
        result_monad.bind (from_exp els) fun cml_els => Sum.inr (ast.If cml_tst cml_thn cml_els)
  | dafny_ast.exp.UnOp uop e => result_monad.bind (from_exp e) fun cml_e => Sum.inr (from_un_op uop cml_e)
  | dafny_ast.exp.BinOp bop e₀ e₁ =>
    result_monad.bind (from_exp e₀) fun cml_e₀ =>
      result_monad.bind (from_exp e₁) fun cml_e₁ =>
        let n_e₀ := implode (lit " l");
        Sum.inr (ast.Let (some n_e₀) cml_e₀ (from_bin_op bop (Ident («namespace».Short n_e₀)) cml_e₁))
  | dafny_ast.exp.ArrLen arr =>
    result_monad.bind (from_exp arr) fun cml_arr => Sum.inr (cml_get_arr_dim cml_arr)
  | dafny_ast.exp.ArrSel arr idx =>
    result_monad.bind (from_exp arr) fun cml_arr =>
      result_monad.bind (from_exp idx) fun cml_idx =>
        let n_arr := implode (lit " arr");
        Sum.inr (ast.Let (some n_arr) cml_arr (App Asub [cml_get_arr_data (Ident («namespace».Short n_arr)), cml_idx]))
  | dafny_ast.exp.FunCall n args =>
    result_monad.bind (map_from_exp args) fun cml_args =>
      Sum.inr (cml_fapp [] (strcat (implode (lit "dfy_")) n) (REVERSE cml_args))
  | dafny_ast.exp.Forall v18 v19 => Sum.inl (implode (lit "from_exp: Unsupported expression"))
  | dafny_ast.exp.Old v20 => Sum.inl (implode (lit "from_exp: Unsupported expression"))
  | dafny_ast.exp.OldHeap v21 => Sum.inl (implode (lit "from_exp: Unsupported expression"))
  | dafny_ast.exp.Let v22 v23 => Sum.inl (implode (lit "from_exp: Unsupported expression"))
  | dafny_ast.exp.ForallHeap v24 v25 => Sum.inl (implode (lit "from_exp: Unsupported expression"))
  | dafny_ast.exp.Prev v26 => Sum.inl (implode (lit "from_exp: Unsupported expression"))
  | dafny_ast.exp.PrevHeap v27 => Sum.inl (implode (lit "from_exp: Unsupported expression"))
  | dafny_ast.exp.SetPrev v28 => Sum.inl (implode (lit "from_exp: Unsupported expression"))
def map_from_exp : List dafny_ast.exp → mlstring ⊕ List ast.exp
  | [] => Sum.inr []
  | e :: es =>
    result_monad.bind (from_exp e) fun cml_e =>
      result_monad.bind (map_from_exp es) fun cml_es => Sum.inr (cml_e :: cml_es)
end

/- HOL4: map_from_exp_tup [] = INR [] ∧
  ∀x rest e.
    map_from_exp_tup ((e,x)::rest) =
    do cml_e <- from_exp e; cml_rest <- map_from_exp_tup rest; INR ((cml_e,x)::cml_rest) od -/
def map_from_exp_tup {α : Type} : List (dafny_ast.exp × α) → mlstring ⊕ List (ast.exp × α)
  | [] => Sum.inr []
  | (e, x) :: rest =>
    result_monad.bind (from_exp e) fun cml_e =>
      result_monad.bind (map_from_exp_tup rest) fun cml_rest => Sum.inr ((cml_e, x) :: cml_rest)

/- HOL4: (∀e. from_rhs_exp (ExpRhs e) = from_exp e) ∧
  ∀len init v0.
    from_rhs_exp (ArrAlloc len init v0) =
    do cml_len <- from_exp len; cml_init <- from_exp init; INR (cml_alloc_arr cml_len cml_init) od -/
def from_rhs_exp : rhs_exp → mlstring ⊕ ast.exp
  | rhs_exp.ExpRhs e => from_exp e
  | rhs_exp.ArrAlloc len init v0 =>
    result_monad.bind (from_exp len) fun cml_len =>
      result_monad.bind (from_exp init) fun cml_init => Sum.inr (cml_alloc_arr cml_len cml_init)

/- HOL4: ∀idx. cml_tmp_vname idx = «_tmp» ^ toString idx -/
def cml_tmp_vname (idx : Nat) : mlstring := strcat (implode (lit "_tmp")) (num_to_str idx)

/- HOL4: (∀v cml_rhs. assign_single (VarLhs v) cml_rhs = INR (App Opassign [Var (Short v); cml_rhs])) ∧
  ∀arr idx cml_rhs.
    assign_single (ArrSelLhs arr idx) cml_rhs =
    do
      cml_arr <- from_exp arr;
      cml_idx <- from_exp idx;
      n_arr <<- « arr»;
      INR (Let (SOME n_arr) cml_arr (App Aupdate [cml_get_arr_data (Var (Short n_arr)); cml_idx; cml_rhs]))
    od -/
def assign_single : lhs_exp → ast.exp → mlstring ⊕ ast.exp
  | lhs_exp.VarLhs v, cml_rhs => Sum.inr (App Opassign [Ident («namespace».Short v), cml_rhs])
  | lhs_exp.ArrSelLhs arr idx, cml_rhs =>
    result_monad.bind (from_exp arr) fun cml_arr =>
      result_monad.bind (from_exp idx) fun cml_idx =>
        let n_arr := implode (lit " arr");
        Sum.inr
          (ast.Let (some n_arr) cml_arr
            (App Aupdate [cml_get_arr_data (Ident («namespace».Short n_arr)), cml_idx, cml_rhs]))

/- HOL4: ∀lhss rhss.
    par_assign lhss rhss =
    (let
       vars = GENLIST (λn. cml_tup_vname n) (LENGTH rhss)
     in
       do
         ass <- if LENGTH lhss = LENGTH rhss then result_mmap2 assign_single lhss (MAP (Var ∘ Short) vars) else INR [];
         INR (Mat (Stuple (REVERSE rhss)) [(Pstuple (MAP Pvar (REVERSE vars)),Seqs ass)])
       od) -/
def par_assign (lhss : List lhs_exp) (rhss : List ast.exp) : mlstring ⊕ ast.exp :=
  let vars := GENLIST (fun n => cml_tup_vname n) (LENGTH rhss);
  result_monad.bind
    (if LENGTH lhss = LENGTH rhss then result_mmap2 assign_single lhss (MAP (Ident ∘ «namespace».Short) vars)
    else Sum.inr [])
    fun ass => Sum.inr (Mat (Stuple (REVERSE rhss)) [(Pstuple (MAP Pvar (REVERSE vars)), Seqs ass)])

/- HOL4: cml_dec_to_string_name = «dec_to_string» -/
def cml_dec_to_string_name : mlstring := implode (lit "dec_to_string")

/- HOL4: cml_dec_to_string_param = «n» -/
def cml_dec_to_string_param : mlstring := implode (lit "n")

/- HOL4: cml_dec_to_string_body =
  (let
     arg = Var (Short cml_dec_to_string_param);
     char = App (FromTo IntT CharT) [App (Arith Add IntT) [Lit (IntLit 48); arg]]
   in
     App Implode [cml_list [char]]) -/
def cml_dec_to_string_body : ast.exp :=
  let arg := Ident («namespace».Short cml_dec_to_string_param);
  let char := App (FromTo ast.IntT CharT) [App (Arith ast.Add ast.IntT) [ast.Lit (IntLit (int_of_num 48)), arg]];
  App Implode [cml_list [char]]

/- HOL4: cml_dec_to_string_dlet =
  Dlet NoLocs (Pvar cml_dec_to_string_name) (Fun cml_dec_to_string_param cml_dec_to_string_body) -/
def cml_dec_to_string_dlet : dec :=
  Dlet NoLocs (Pvar cml_dec_to_string_name) (Fun cml_dec_to_string_param cml_dec_to_string_body)

/- HOL4: cml_nat_to_string_name = «nat_to_string» -/
def cml_nat_to_string_name : mlstring := implode (lit "nat_to_string")

/- HOL4: cml_nat_to_string_param = «n» -/
def cml_nat_to_string_param : mlstring := implode (lit "n")

/- HOL4: cml_nat_to_string_body =
  (let
     arg = Var (Short cml_nat_to_string_param);
     n_lt_10 = App (Test (Compare Lt) IntT) [arg; Lit (IntLit 10)];
     arg_to_string = App Opapp [Var (Short cml_dec_to_string_name); arg];
     n_div_10 = App (Arith (Div RoundDown) IntT) [arg; Lit (IntLit 10)];
     n_div_10_to_string = App Opapp [Var (Short cml_nat_to_string_name); n_div_10];
     n_mod_10 = App (Arith (Mod RoundDown) IntT) [arg; Lit (IntLit 10)];
     n_mod_10_to_string = App Opapp [Var (Short cml_dec_to_string_name); n_mod_10]
   in
     If n_lt_10 arg_to_string (App Strcat [cml_list [n_div_10_to_string; n_mod_10_to_string]])) -/
def cml_nat_to_string_body : ast.exp :=
  let arg := Ident («namespace».Short cml_nat_to_string_param);
  let n_lt_10 := App (Test (Compare ast.Lt) ast.IntT) [arg, ast.Lit (IntLit (int_of_num 10))];
  let arg_to_string := App Opapp [Ident («namespace».Short cml_dec_to_string_name), arg];
  let n_div_10 := App (Arith (ast.Div RoundDown) ast.IntT) [arg, ast.Lit (IntLit (int_of_num 10))];
  let n_div_10_to_string := App Opapp [Ident («namespace».Short cml_nat_to_string_name), n_div_10];
  let n_mod_10 := App (Arith (ast.Mod RoundDown) ast.IntT) [arg, ast.Lit (IntLit (int_of_num 10))];
  let n_mod_10_to_string := App Opapp [Ident («namespace».Short cml_dec_to_string_name), n_mod_10];
  ast.If n_lt_10 arg_to_string (App Strcat [cml_list [n_div_10_to_string, n_mod_10_to_string]])

/- HOL4: cml_nat_to_string_dletrec = Dletrec NoLocs [(cml_nat_to_string_name,cml_nat_to_string_param,cml_nat_to_string_body)] -/
def cml_nat_to_string_dletrec : dec :=
  Dletrec NoLocs [(cml_nat_to_string_name, cml_nat_to_string_param, cml_nat_to_string_body)]

/- HOL4: cml_int_to_string_name = «int_to_string» -/
def cml_int_to_string_name : mlstring := implode (lit "int_to_string")

/- HOL4: cml_int_to_string_param = «i» -/
def cml_int_to_string_param : mlstring := implode (lit "i")

/- HOL4: cml_int_to_string_body =
  (let
     arg = Var (Short cml_int_to_string_param);
     i_lt_0 = App (Test (Compare Lt) IntT) [arg; Lit (IntLit 0)];
     neg_arg = App (Arith Sub IntT) [Lit (IntLit 0); arg];
     neg_arg_to_string = App Opapp [Var (Short cml_nat_to_string_name); neg_arg];
     arg_to_string = App Opapp [Var (Short cml_nat_to_string_name); arg]
   in
     If i_lt_0 (App Strcat [cml_list [Lit (StrLit «-»); neg_arg_to_string]]) arg_to_string) -/
def cml_int_to_string_body : ast.exp :=
  let arg := Ident («namespace».Short cml_int_to_string_param);
  let i_lt_0 := App (Test (Compare ast.Lt) ast.IntT) [arg, ast.Lit (IntLit (int_of_num 0))];
  let neg_arg := App (Arith ast.Sub ast.IntT) [ast.Lit (IntLit (int_of_num 0)), arg];
  let neg_arg_to_string := App Opapp [Ident («namespace».Short cml_nat_to_string_name), neg_arg];
  let arg_to_string := App Opapp [Ident («namespace».Short cml_nat_to_string_name), arg];
  ast.If i_lt_0 (App Strcat [cml_list [ast.Lit (StrLit (implode (lit "-"))), neg_arg_to_string]]) arg_to_string

/- HOL4: cml_int_to_string_dlet =
  Dlet NoLocs (Pvar cml_int_to_string_name) (Fun cml_int_to_string_param cml_int_to_string_body) -/
def cml_int_to_string_dlet : dec :=
  Dlet NoLocs (Pvar cml_int_to_string_name) (Fun cml_int_to_string_param cml_int_to_string_body)

/- HOL4: to_string cml_e BoolT = INR (If cml_e (Lit (StrLit «true»)) (Lit (StrLit «false»))) ∧
  to_string cml_e IntT = INR (cml_fapp [] cml_int_to_string_name [cml_e]) ∧ to_string cml_e StrT = INR cml_e ∧
  to_string cml_e (ArrT v2) = INL «to_string: Unsupported» -/
def to_string : ast.exp → type → mlstring ⊕ ast.exp
  | cml_e, type.BoolT =>
    Sum.inr (ast.If cml_e (ast.Lit (StrLit (implode (lit "true")))) (ast.Lit (StrLit (implode (lit "false")))))
  | cml_e, type.IntT => Sum.inr (cml_fapp [] cml_int_to_string_name [cml_e])
  | cml_e, type.StrT => Sum.inr cml_e
  | cml_e, type.ArrT v2 => Sum.inl (implode (lit "to_string: Unsupported"))

/- HOL4: ∀lvl. loop_name lvl = « w» ^ toString lvl -/
def loop_name (lvl : Nat) : mlstring := strcat (implode (lit " w")) (num_to_str lvl)

/- HOL4: (∀lvl. from_stmt Skip lvl = INR Unit) ∧ (∀v1 v0. from_stmt (Assert v0) v1 = INR Unit) ∧
  (∀stmt₂ stmt₁ lvl.
     from_stmt (Then stmt₁ stmt₂) lvl =
     do cml_stmt₁ <- from_stmt stmt₁ lvl; cml_stmt₂ <- from_stmt stmt₂ lvl; INR (Let NONE cml_stmt₁ cml_stmt₂) od) ∧
  (∀tst thn lvl els.
     from_stmt (If tst thn els) lvl =
     do
       cml_tst <- from_exp tst;
       cml_thn <- from_stmt thn lvl;
       cml_els <- from_stmt els lvl;
       INR (If cml_tst cml_thn cml_els)
     od) ∧
  (∀v2 scope n lvl.
     from_stmt (Dec (n,v2) scope) lvl = do cml_scope <- from_stmt scope lvl; INR (cml_new_refs [n] cml_scope) od) ∧
  (∀v3 ass.
     from_stmt (Assign ass) v3 =
     do cml_rhss <- result_mmap from_rhs_exp (MAP SND ass); par_assign (MAP FST ass) cml_rhss od) ∧
  (∀v6 v5 v4 lvl grd body.
     from_stmt (While grd v4 v5 v6 body) lvl =
     do
       cml_grd <- from_exp grd;
       cml_body <- from_stmt body (lvl + 1);
       run_loop <<- cml_fapp [] (loop_name lvl) [Unit];
       INR (Letrec [(loop_name lvl,«»,If cml_grd (Let NONE cml_body run_loop) Unit)] run_loop)
     od) ∧
  (∀v7 t e.
     from_stmt (Print e t) v7 =
     do
       cml_e <- from_exp e;
       cml_str <- to_string cml_e t;
       n_e <<- « l»;
       pseudo_print <<- App (FFI «») [Var (Short n_e); App Aw8alloc [Lit (IntLit 0); Lit (Word8 0w)]];
       INR (Let (SOME n_e) cml_str pseudo_print)
     od) ∧
  (∀v8 n lhss args.
     from_stmt (MetCall lhss n args) v8 =
     do
       cml_args <- map_from_exp args;
       cml_call <<- cml_fapp [] («dfy_» ^ n) (REVERSE cml_args);
       outs_len <<- LENGTH lhss;
       outs <<- GENLIST (λn. Var (Short (cml_tup_vname n))) outs_len;
       cml_assign <- par_assign lhss outs;
       INR (cml_tup_case outs_len cml_call cml_assign)
     od) ∧ ∀v9. from_stmt Return v9 = INR (Raise (Con (SOME (mk_id [] «Return»)) [])) -/
def from_stmt : statement → Nat → mlstring ⊕ ast.exp
  | statement.Skip, lvl => Sum.inr (Con none [])
  | statement.Assert v0, v1 => Sum.inr (Con none [])
  | statement.Then stmt₁ stmt₂, lvl =>
    result_monad.bind (from_stmt stmt₁ lvl) fun cml_stmt₁ =>
      result_monad.bind (from_stmt stmt₂ lvl) fun cml_stmt₂ => Sum.inr (ast.Let none cml_stmt₁ cml_stmt₂)
  | statement.If tst thn els, lvl =>
    result_monad.bind (from_exp tst) fun cml_tst =>
      result_monad.bind (from_stmt thn lvl) fun cml_thn =>
        result_monad.bind (from_stmt els lvl) fun cml_els => Sum.inr (ast.If cml_tst cml_thn cml_els)
  | statement.Dec (n, v2) scope, lvl =>
    result_monad.bind (from_stmt scope lvl) fun cml_scope => Sum.inr (cml_new_refs [n] cml_scope)
  | statement.Assign ass, v3 =>
    result_monad.bind (result_mmap from_rhs_exp (MAP Prod.snd ass)) fun cml_rhss => par_assign (MAP Prod.fst ass) cml_rhss
  | statement.While grd v4 v5 v6 body, lvl =>
    result_monad.bind (from_exp grd) fun cml_grd =>
      result_monad.bind (from_stmt body (lvl + 1)) fun cml_body =>
        let run_loop := cml_fapp [] (loop_name lvl) [Con none []];
        Sum.inr
          (Letrec [(loop_name lvl, implode [], ast.If cml_grd (ast.Let none cml_body run_loop) (Con none []))] run_loop)
  | statement.Print e t, v7 =>
    result_monad.bind (from_exp e) fun cml_e =>
      result_monad.bind (to_string cml_e t) fun cml_str =>
        let n_e := implode (lit " l");
        let pseudo_print :=
          App (FFI (implode []))
            [Ident («namespace».Short n_e), App Aw8alloc [ast.Lit (IntLit (int_of_num 0)), ast.Lit (Word8 (n2w 0))]];
        Sum.inr (ast.Let (some n_e) cml_str pseudo_print)
  | statement.MetCall lhss n args, v8 =>
    result_monad.bind (map_from_exp args) fun cml_args =>
      let cml_call := cml_fapp [] (strcat (implode (lit "dfy_")) n) (REVERSE cml_args);
      let outs_len := LENGTH lhss;
      let outs := GENLIST (fun n => Ident («namespace».Short (cml_tup_vname n))) outs_len;
      result_monad.bind (par_assign lhss outs) fun cml_assign => Sum.inr (cml_tup_case outs_len cml_call cml_assign)
  | statement.Return, v9 => Sum.inr (Raise (Con (some («namespace».mk_id [] (implode (lit "Return")))) []))

/- HOL4: (∀cml_e. set_up_in_refs [] cml_e = cml_e) ∧
  ∀n ns cml_e. set_up_in_refs (n::ns) cml_e = Let (SOME n) (App Opref [Var (Short n)]) (set_up_in_refs ns cml_e) -/
def set_up_in_refs : List mlstring → ast.exp → ast.exp
  | [], cml_e => cml_e
  | n :: ns, cml_e => ast.Let (some n) (App Opref [Ident («namespace».Short n)]) (set_up_in_refs ns cml_e)

/- HOL4: ∀n ins cml_body.
    set_up_cml_fun n ins cml_body =
    (let
       in_ns = MAP FST ins;
       cml_body = set_up_in_refs in_ns cml_body;
       (cml_param,cml_body) = cml_fun (REVERSE in_ns) cml_body
     in
       («dfy_» ^ n,cml_param,cml_body)) -/
def set_up_cml_fun {α : Type} (n : mlstring) (ins : List (mlstring × α)) (cml_body : ast.exp) : mlstring × mlstring × ast.exp :=
  let in_ns := MAP Prod.fst ins;
  let cml_body := set_up_in_refs in_ns cml_body;
  let (cml_param, cml_body) := cml_fun (REVERSE in_ns) cml_body;
  (strcat (implode (lit "dfy_")) n, cml_param, cml_body)

/- HOL4: ∀mem.
    from_member_decl mem =
    case mem of
      Method n ins v2 v3 v4 v5 outs v7 body =>
        do
          cml_body <- from_stmt body 0;
          out_ns <<- MAP FST outs;
          cml_tup <<- Stuple (MAP cml_read_var out_ns);
          cml_body <<- Handle cml_body [(Pcon (SOME (mk_id [] «Return»)) [],cml_tup)];
          cml_body <<- cml_new_refs out_ns cml_body;
          INR (set_up_cml_fun n ins cml_body)
        od
    | Function n' ins' v11 v12 v13 v14 body' => do cml_body <- from_exp body'; INR (set_up_cml_fun n' ins' cml_body) od -/
def from_member_decl (mem : member_decl) : mlstring ⊕ mlstring × mlstring × ast.exp :=
  match mem with
  | .Method n ins _ _ _ _ outs _ body =>
    result_monad.bind (from_stmt body 0) fun cml_body =>
      let out_ns := MAP Prod.fst outs;
      let cml_tup := Stuple (MAP cml_read_var out_ns);
      let cml_body := Handle cml_body [(Pcon (some («namespace».mk_id [] (implode (lit "Return")))) [], cml_tup)];
      let cml_body := cml_new_refs out_ns cml_body;
      Sum.inr (set_up_cml_fun n ins cml_body)
  | .Function n' ins' _ _ _ _ body' =>
    result_monad.bind (from_exp body') fun cml_body => Sum.inr (set_up_cml_fun n' ins' cml_body)

/- HOL4: ∀mems.
    from_program (Program mems) =
    (let
       return_exn = Dexn NoLocs «Return» []
     in
       do
         cml_funs <- result_mmap from_member_decl mems;
         cml_funs <<- Dletrec NoLocs cml_funs;
         main_call <<- Handle (cml_fapp [] «dfy_Main» [Unit]) [(Pcon (SOME (mk_id [] «Return»)) [],Unit)];
         cml_main <<- Dlet NoLocs Pany main_call;
         INR [return_exn; cml_dec_to_string_dlet; cml_nat_to_string_dletrec; cml_int_to_string_dlet; cml_funs; cml_main]
       od) -/
def from_program : program → mlstring ⊕ List dec
  | program.Program mems =>
    let return_exn := Dexn NoLocs (implode (lit "Return")) [];
    result_monad.bind (result_mmap from_member_decl mems) fun cml_funs =>
      let cml_funs := Dletrec NoLocs cml_funs;
      let main_call :=
        Handle (cml_fapp [] (implode (lit "dfy_Main")) [Con none []])
          [(Pcon (some («namespace».mk_id [] (implode (lit "Return")))) [], Con none [])];
      let cml_main := Dlet NoLocs Pany main_call;
      Sum.inr [return_exn, cml_dec_to_string_dlet, cml_nat_to_string_dletrec, cml_int_to_string_dlet, cml_funs, cml_main]

end dafny_to_cakeml
