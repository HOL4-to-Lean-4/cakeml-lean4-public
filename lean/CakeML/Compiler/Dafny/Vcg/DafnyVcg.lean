import CakeML.Prelude.M23Library
import CakeML.Prelude.M16Library
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.Vcg.DafnyWpCalcDefs
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Dafny.Semantics.DafnyEvalRelDefs
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_vcg
open HOL
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open dafny_eval_rel (CanEval IsBool conj)
open dafny_semanticPrimitives (get_member_aux)
open dafny_wp_calc (Foralls assigned_in dec_assum decreases_check dest_Vars get_type get_types get_vars_exp get_vars_stmt met met_spec no_Old no_Prev no_ticks replace_OldHeap wrap_old)
open misc (list_inter)
open mlint (num_to_str)
open mlstring (implode mlstring strcat)
open result_monad (bind result_mmap)
open topological_sort (top_sort_any)

/- HOL4: dest_VarLhs (VarLhs var) = INR var ∧ dest_VarLhs (ArrSelLhs v1 v2) = INL «dest_VarLhs: Not VarLhs» -/
def dest_VarLhs : lhs_exp → mlstring ⊕ mlstring
  | lhs_exp.VarLhs var => Sum.inr var
  | lhs_exp.ArrSelLhs v1 v2 => Sum.inl (implode (lit "dest_VarLhs: Not VarLhs"))

/- HOL4: dest_ExpRhs (ExpRhs e) = INR e ∧ dest_ExpRhs (ArrAlloc v1 v2 v3) = INL «dest_ExpRhs: Not ExpRhs» -/
def dest_ExpRhs : rhs_exp → mlstring ⊕ exp
  | rhs_exp.ExpRhs e => Sum.inr e
  | rhs_exp.ArrAlloc v1 v2 v3 => Sum.inl (implode (lit "dest_ExpRhs: Not ExpRhs"))

/- HOL4: (∀name. find_met name [] = INL «find_met: Could not find method») ∧
  ∀spec rest name' name body.
    find_met name (Method name' spec body::rest) =
    if name' = name then INR (Method name' spec body) else find_met name rest -/
def find_met : mlstring → List met → mlstring ⊕ met
  | name, [] => Sum.inl (implode (lit "find_met: Could not find method"))
  | name, met.Method name' spec body :: rest =>
    if name' = name then Sum.inr (met.Method name' spec body) else find_met name rest

/- HOL4: ∀name spec body. dest_met (Method name spec body) = (name,spec,body) -/
def dest_met : met → mlstring × met_spec × statement
  | met.Method name spec body => (name, spec, body)

/- HOL4: (∀n. freevars_aux_list (Var n) = ([n],[])) ∧ (∀v2. freevars_aux_list (Lit v2) = ([],[])) ∧
  (∀thn grd els.
     freevars_aux_list (If grd thn els) =
     (let
        (vg,sg) = freevars_aux_list grd;
        (v0,s0) = freevars_aux_list thn;
        (v1,s1) = freevars_aux_list els
      in
        (vg ++ v0 ++ v1,sg ++ s0 ++ s1))) ∧ (∀v3 e. freevars_aux_list (UnOp v3 e) = freevars_aux_list e) ∧
  (∀v4 e1 e0.
     freevars_aux_list (BinOp v4 e0 e1) =
     (let (v0,s0) = freevars_aux_list e0; (v1,s1) = freevars_aux_list e1 in (v0 ++ v1,s0 ++ s1))) ∧
  (∀arr. freevars_aux_list (ArrLen arr) = freevars_aux_list arr) ∧
  (∀e1 e0.
     freevars_aux_list (ArrSel e0 e1) =
     (let (v0,s0) = freevars_aux_list e0; (v1,s1) = freevars_aux_list e1 in (v0 ++ v1,s0 ++ s1))) ∧
  (∀v5 es.
     freevars_aux_list (FunCall v5 es) = (let vs = MAP freevars_aux_list es in (FLAT (MAP FST vs),FLAT (MAP SND vs)))) ∧
  (∀vn v6 e. freevars_aux_list (Forall (vn,v6) e) = (let (v,s) = freevars_aux_list e in (FILTER (λx. x ≠ vn) v,s))) ∧
  (∀e. freevars_aux_list (Old e) = freevars_aux_list e) ∧ (∀e. freevars_aux_list (OldHeap e) = freevars_aux_list e) ∧
  (∀e. freevars_aux_list (Prev e) = (let (v,s) = freevars_aux_list e in ([],v ++ s))) ∧
  (∀e. freevars_aux_list (PrevHeap e) = freevars_aux_list e) ∧
  (∀e. freevars_aux_list (SetPrev e) = (let (v,s) = freevars_aux_list e in (v ++ s,[]))) ∧
  (∀mods e.
     freevars_aux_list (ForallHeap mods e) =
     (let
        vs = MAP freevars_aux_list mods;
        v0 = FLAT (MAP FST vs);
        s0 = FLAT (MAP SND vs);
        (v1,s1) = freevars_aux_list e
      in
        (v0 ++ v1,s0 ++ s1))) ∧
  ∀body binds.
    freevars_aux_list (Let binds body) =
    (let
       vs = MAP freevars_aux_list (MAP SND binds);
       v0 = FLAT (MAP FST vs);
       s0 = FLAT (MAP SND vs);
       (v1,s1) = freevars_aux_list body
     in
       (v0 ++ FILTER (λx. ¬MEM x (MAP FST binds)) v1,s0 ++ s1)) -/
@[wf_preprocess ↓] theorem Aux.map_map_snd {α β γ : Type} (f : β → γ) (l : List (α × β)) :
    MAP f (MAP Prod.snd l) = List.map (fun p => f p.2) l := by simp [MAP]
def freevars_aux_list : exp → List mlstring × List mlstring
  | exp.Var n => ([n], [])
  | exp.Lit v2 => ([], [])
  | exp.Exp_If grd thn els =>
    let (vg, sg) := freevars_aux_list grd;
    let (v0, s0) := freevars_aux_list thn;
    let (v1, s1) := freevars_aux_list els;
    (APPEND (APPEND vg v0) v1, APPEND (APPEND sg s0) s1)
  | exp.UnOp v3 e => freevars_aux_list e
  | exp.BinOp v4 e0 e1 =>
    let (v0, s0) := freevars_aux_list e0;
    let (v1, s1) := freevars_aux_list e1;
    (APPEND v0 v1, APPEND s0 s1)
  | exp.ArrLen arr => freevars_aux_list arr
  | exp.ArrSel e0 e1 =>
    let (v0, s0) := freevars_aux_list e0;
    let (v1, s1) := freevars_aux_list e1;
    (APPEND v0 v1, APPEND s0 s1)
  | exp.FunCall v5 es =>
    let vs := MAP freevars_aux_list es;
    (FLAT (MAP Prod.fst vs), FLAT (MAP Prod.snd vs))
  | exp.Forall (vn, v6) e =>
    let (v, s) := freevars_aux_list e;
    (FILTER (fun x => ¬x = vn) v, s)
  | exp.Old e => freevars_aux_list e
  | exp.OldHeap e => freevars_aux_list e
  | exp.Prev e =>
    let (v, s) := freevars_aux_list e;
    ([], APPEND v s)
  | exp.PrevHeap e => freevars_aux_list e
  | exp.SetPrev e =>
    let (v, s) := freevars_aux_list e;
    (APPEND v s, [])
  | exp.ForallHeap mods e =>
    let vs := MAP freevars_aux_list mods;
    let v0 := (FLAT (MAP Prod.fst vs) : List mlstring);
    let s0 := (FLAT (MAP Prod.snd vs) : List mlstring);
    let (v1, s1) := freevars_aux_list e;
    (APPEND v0 v1, APPEND s0 s1)
  | exp.Let binds body =>
    let vs := MAP freevars_aux_list (MAP Prod.snd binds);
    let v0 := (FLAT (MAP Prod.fst vs) : List mlstring);
    let s0 := (FLAT (MAP Prod.snd vs) : List mlstring);
    let (v1, s1) := freevars_aux_list body;
    (APPEND v0 (FILTER (fun x => ¬MEM x (MAP Prod.fst binds)) v1), APPEND s0 s1)
  termination_by x => sizeOf x
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (have h1 := mem_sizeOf_pair (by assumption); simp_wf; omega)

/- HOL4: ∀e. freevars_list e = FST (freevars_aux_list e) -/
def freevars_list (e : exp) : List mlstring := Prod.fst (freevars_aux_list e)

/- HOL4: ∀xs ys. list_disjoint xs ys ⇔ list_inter xs ys = [] -/
def list_disjoint {α : Type} (xs : List α) (ys : List α) : Prop := list_inter xs ys = []

/- HOL4: ∀xs ys. list_subset xs ys ⇔ EVERY (λx. MEM x ys) xs -/
def list_subset {α : Type} (xs : List α) (ys : List α) : Prop := EVERY (fun x => MEM x ys) xs

/- HOL4: ∀ds. gen_ds_vars ds = GENLIST (λn. «ds» ^ toString n) (LENGTH ds) -/
def gen_ds_vars {α : Type} (ds : List α) : List mlstring :=
  GENLIST (fun n => strcat (implode (lit "ds")) (num_to_str n)) (LENGTH ds)

/- HOL4: get_VarLhss [] = [] ∧
  ∀lhs lhss. get_VarLhss (lhs::lhss) = case lhs of VarLhs v => v::get_VarLhss lhss | ArrSelLhs v5 v6 => get_VarLhss lhss -/
def get_VarLhss : List lhs_exp → List mlstring
  | [] => []
  | lhs :: lhss =>
    match lhs with
    | .VarLhs v => v :: get_VarLhss lhss
    | .ArrSelLhs _ _ => get_VarLhss lhss

/- HOL4: (∀stmt₁ stmt₂. find_assigned_in (Then stmt₁ stmt₂) = find_assigned_in stmt₁ ++ find_assigned_in stmt₂) ∧
  (∀v0 stmt₁ stmt₂. find_assigned_in (If v0 stmt₁ stmt₂) = find_assigned_in stmt₁ ++ find_assigned_in stmt₂) ∧
  (∀n_ty stmt. find_assigned_in (Dec n_ty stmt) = FILTER (λx. x ≠ FST n_ty) (find_assigned_in stmt)) ∧
  (∀ass. find_assigned_in (Assign ass) = get_VarLhss (MAP FST ass)) ∧
  (∀v1 v2 v3 v4 body. find_assigned_in (While v1 v2 v3 v4 body) = find_assigned_in body) ∧
  (∀lhss v5 v6. find_assigned_in (MetCall lhss v5 v6) = get_VarLhss lhss) ∧ find_assigned_in Skip = [] ∧
  (∀v7. find_assigned_in (Assert v7) = []) ∧ (∀v8 v9. find_assigned_in (Print v8 v9) = []) ∧
  find_assigned_in Return = [] -/
def find_assigned_in : statement → List mlstring
  | statement.Then stmt₁ stmt₂ => APPEND (find_assigned_in stmt₁) (find_assigned_in stmt₂)
  | statement.If v0 stmt₁ stmt₂ => APPEND (find_assigned_in stmt₁) (find_assigned_in stmt₂)
  | statement.Dec n_ty stmt => FILTER (fun x => ¬x = Prod.fst n_ty) (find_assigned_in stmt)
  | statement.Assign ass => get_VarLhss (MAP Prod.fst ass)
  | statement.While v1 v2 v3 v4 body => find_assigned_in body
  | statement.MetCall lhss v5 v6 => get_VarLhss lhss
  | statement.Skip => []
  | statement.Assert v7 => []
  | statement.Print v8 v9 => []
  | statement.Return => []

/- HOL4: ∀cond err. assert cond err = if cond then INR () else INL err -/
def assert (cond : Prop) (err : mlstring) : mlstring ⊕ Unit := if cond then Sum.inr () else Sum.inl err

/- HOL4: (is_AssignArray [(ArrSelLhs v0 v1,v2)] ⇔ T) ∧ (is_AssignArray [] ⇔ F) ∧ (is_AssignArray [(VarLhs v15,v12)] ⇔ F) ∧
  (is_AssignArray (v::v7::v8) ⇔ F) -/
def is_AssignArray {α : Type} : List (lhs_exp × α) → Prop
  | [(lhs_exp.ArrSelLhs v0 v1, v2)] => True
  | [] => False
  | [(lhs_exp.VarLhs v15, v12)] => False
  | v :: v7 :: v8 => False

/- HOL4: dest_AssignArray [(ArrSelLhs (Var arr_v) idx_e,ExpRhs rhs_e)] = INR (arr_v,idx_e,rhs_e) ∧
  dest_AssignArray [] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(VarLhs v12,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (Lit v18) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (Var v19) v14,ArrAlloc v71 v72 v73)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (If v20 v21 v22) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (UnOp v23 v24) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (BinOp v25 v26 v27) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (ArrLen v28) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (ArrSel v29 v30) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (FunCall v31 v32) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (Forall v33 v34) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (Old v35) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (OldHeap v36) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (Let v37 v38) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (ForallHeap v39 v40) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (Prev v41) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (PrevHeap v42) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray [(ArrSelLhs (SetPrev v43) v14,v9)] = INL «dest_AssignArray: Does not fit rule» ∧
  dest_AssignArray (v::v4::v5) = INL «dest_AssignArray: Does not fit rule» -/
def dest_AssignArray : List (lhs_exp × rhs_exp) → mlstring ⊕ mlstring × exp × exp
  | [(lhs_exp.ArrSelLhs (exp.Var arr_v) idx_e, rhs_exp.ExpRhs rhs_e)] => Sum.inr (arr_v, idx_e, rhs_e)
  | [] => Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.VarLhs v12, v9)] => Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.Lit v18) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.Var v19) v14, rhs_exp.ArrAlloc v71 v72 v73)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.Exp_If v20 v21 v22) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.UnOp v23 v24) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.BinOp v25 v26 v27) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.ArrLen v28) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.ArrSel v29 v30) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.FunCall v31 v32) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.Forall v33 v34) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.Old v35) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.OldHeap v36) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.Let v37 v38) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.ForallHeap v39 v40) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.Prev v41) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.PrevHeap v42) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | [(lhs_exp.ArrSelLhs (exp.SetPrev v43) v14, v9)] =>
    Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))
  | v :: v4 :: v5 => Sum.inl (implode (lit "dest_AssignArray: Does not fit rule"))

/- HOL4: dest_ArrayAlloc (Assign [(VarLhs arr_v,ArrAlloc len_e el_e el_ty)]) = SOME (arr_v,len_e,el_e,el_ty) ∧
  dest_ArrayAlloc Skip = NONE ∧ dest_ArrayAlloc (Assert v) = NONE ∧ dest_ArrayAlloc (Then v1 v2) = NONE ∧
  dest_ArrayAlloc (If v3 v4 v5) = NONE ∧ dest_ArrayAlloc (Dec v6 v7) = NONE ∧ dest_ArrayAlloc (Assign []) = NONE ∧
  dest_ArrayAlloc (Assign [(v46,ExpRhs v50)]) = NONE ∧
  dest_ArrayAlloc (Assign [(ArrSelLhs v59 v60,ArrAlloc v51 v52 v53)]) = NONE ∧
  dest_ArrayAlloc (Assign (v38::v42::v43)) = NONE ∧ dest_ArrayAlloc (While v9 v10 v11 v12 v13) = NONE ∧
  dest_ArrayAlloc (Print v14 v15) = NONE ∧ dest_ArrayAlloc (MetCall v16 v17 v18) = NONE ∧ dest_ArrayAlloc Return = NONE -/
def dest_ArrayAlloc : statement → Option (mlstring × exp × exp × type)
  | statement.Assign [(lhs_exp.VarLhs arr_v, rhs_exp.ArrAlloc len_e el_e el_ty)] =>
    some (arr_v, len_e, el_e, el_ty)
  | statement.Skip => none
  | statement.Assert v => none
  | statement.Then v1 v2 => none
  | statement.If v3 v4 v5 => none
  | statement.Dec v6 v7 => none
  | statement.Assign [] => none
  | statement.Assign [(v46, rhs_exp.ExpRhs v50)] => none
  | statement.Assign [(lhs_exp.ArrSelLhs v59 v60, rhs_exp.ArrAlloc v51 v52 v53)] => none
  | statement.Assign (v38 :: v42 :: v43) => none
  | statement.While v9 v10 v11 v12 v13 => none
  | statement.Print v14 v15 => none
  | statement.MetCall v16 v17 v18 => none
  | statement.Return => none

/- HOL4: (∀v0 post mods ls ens decs. stmt_vcg v0 Skip post ens decs mods ls = INR post) ∧
  (∀v1 post mods ls ens e decs. stmt_vcg v1 (Assert e) post ens decs mods ls = INR (e::post)) ∧
  (∀v2 t post mods ls ens e decs.
     stmt_vcg v2 (Print e t) post ens decs mods ls =
     do e_t <- get_type ls e; assert (e_t = t) «stmt_vcg:Print: Type mismatch»; INR (CanEval e::post) od) ∧
  (∀v4 v3 mods ls ens decs. stmt_vcg v3 Return v4 ens decs mods ls = INR ens) ∧
  (∀s₂ s₁ post mods m ls ens decs.
     stmt_vcg m (Then s₁ s₂) post ens decs mods ls =
     case dest_ArrayAlloc s₁ of
       NONE => do pre' <- stmt_vcg m s₂ post ens decs mods ls; stmt_vcg m s₁ pre' ens decs mods ls od
     | SOME (arr_v,len_e,el_e,el_ty) =>
       (let
          e = « e»;
          j = « j»
        in
          do
            assert (¬MEM arr_v mods) «stmt_vcg:ArrayAllocThen: name occurs in mods»;
            assert (e ≠ arr_v ∧ j ≠ arr_v) «stmt_vcg:ArrayAllocThen: cannot assign to mods var»;
            pre2 <- stmt_vcg m s₂ post ens decs (arr_v::mods) ls;
            assert (no_Prev F len_e ∧ no_Prev F el_e ∧ no_Prev F (conj pre2))
              «stmt_vcg:ArrayAllocThen: fails no_Prev checks»;
            assert (get_type ls (Var arr_v) = INR (ArrT el_ty)) «stmt_vcg:ArrayAllocThen: array var not of correct type»;
            assert (get_type ls len_e = INR IntT) «stmt_vcg:ArrayAllocThen: length expression must be in typet»;
            assert (get_type ls el_e = INR el_ty) «stmt_vcg:ArrayAllocThen: initial array element not of correct type»;
            same_type <<- MAP FST (FILTER (λ(l,ty). MEM l mods ∧ ty = ArrT el_ty) ls);
            INR
              [int_le (int_lit 0) len_e; CanEval len_e; CanEval el_e;
               SetPrev
                 (ForallHeap []
                    (Forall (arr_v,ArrT el_ty)
                       (imp
                          (conj
                             (MAP (λv. not (dfy_eq (Var arr_v) (Var v))) same_type ++
                              [dfy_eq (ArrLen (Var arr_v)) (Prev len_e);
                               Let [(e,Prev el_e)]
                                 (Forall (j,IntT)
                                    (imp (conj [int_le (int_lit 0) (Var j); int_lt (Var j) (ArrLen (Var arr_v))])
                                       (dfy_eq (ArrSel (Var arr_v) (Var j)) (Var e))))])) (conj pre2))))]
          od)) ∧
  (∀thn post mods m ls grd ens els decs.
     stmt_vcg m (If grd thn els) post ens decs mods ls =
     do
       pre_thn <- stmt_vcg m thn post ens decs mods ls;
       pre_els <- stmt_vcg m els post ens decs mods ls;
       INR [IsBool grd; imp grd (conj pre_thn); imp (not grd) (conj pre_els)]
     od) ∧
  (∀ty stmt post n mods m ls ens decs.
     stmt_vcg m (Dec (n,ty) stmt) post ens decs mods ls =
     do
       wp <- stmt_vcg m stmt post ens decs mods ((n,ty)::ls);
       assert (EVERY (λe. ¬MEM n (freevars_list e)) wp) «stmt_vcg:Dec: Name occurs freely in wp»;
       assert (EVERY (λe. ¬MEM n (freevars_list e)) post) «stmt_vcg:Dec: Name occurs freely in post»;
       assert (EVERY (λe. ¬MEM n (freevars_list e)) ens) «stmt_vcg:Dec: Name occurs freely in ens»;
       assert (¬MEM n (MAP FST ls)) «stmt_vcg:Dec: Shadowing variables disallowed»;
       assert (¬MEM n mods) «stmt_vcg:Dec: Shadowing mod variables disallowed»;
       INR wp
     od) ∧
  (∀v7 v6 v5 post mods ls ass.
     stmt_vcg v5 (Assign ass) post v6 v7 mods ls =
     if is_AssignArray ass then
       do
         (arr_v,index_e,rhs_e) <- dest_AssignArray ass;
         assert (MEM arr_v mods) «stmt_vcg:Assign:Array: Trying to modify array not in mods»;
         index_ty <- get_type ls index_e;
         assert (index_ty = IntT) «stmt_vcg:Assign:Array: Index not an int»;
         el_ty <- get_type ls rhs_e;
         arr_ty <- get_type ls (Var arr_v);
         j <<- « j»;
         j' <<- « j'»;
         assert (j' ≠ arr_v ∧ j ≠ arr_v) «stmt_vcg:Assign:Array: Bad array var name»;
         assert (arr_ty = ArrT el_ty) «stmt_vcg:Assign:Array: Mismatch between lhs and rhs»;
         assert (no_Prev T index_e) «stmt_vcg_Assign:Array: no_Prev T violated in index»;
         assert (no_ticks index_e) «stmt_vcg_Assign:Array: no_ticks violated in index»;
         assert (no_Prev T rhs_e) «stmt_vcg_Assign:Array: no_Prev T violated in rhs»;
         assert (no_Prev T (conj post)) «stmt_vcg_Assign:Array: no_Prev T violated in postcondition»;
         INR
           [int_le (int_lit 0) index_e; int_lt index_e (ArrLen (Var arr_v)); CanEval rhs_e; CanEval (Var arr_v);
            SetPrev
              (ForallHeap [Var arr_v]
                 (imp
                    (conj
                       [dfy_eq (ArrSel (Var arr_v) (Prev index_e)) (Prev rhs_e);
                        Let [(j',Prev index_e)]
                          (Forall (j,IntT)
                             (imp
                                (conj
                                   [not (dfy_eq (Var j) (Var j')); int_le (int_lit 0) (Var j);
                                    int_lt (Var j) (ArrLen (Var arr_v))])
                                (dfy_eq (ArrSel (Var arr_v) (Var j)) (PrevHeap (ArrSel (Var arr_v) (Var j))))))])
                    (conj post)))]
       od
     else
       (let
          (lhss,rhss) = UNZIP ass
        in
          do
            vars <- result_mmap dest_VarLhs lhss;
            es <- result_mmap dest_ExpRhs rhss;
            assert (ALL_DISTINCT vars) «stmt_vcg:Assign: variables not distinct»;
            assert (list_disjoint vars mods) «stmt_vcg:Assign: assigning to mods»;
            assert (list_subset vars (MAP FST ls)) «stmt_vcg:Assign: Trying to assign to undeclared variables»;
            es_tys <- get_types ls es;
            vars_tys <- get_types ls (MAP Var vars);
            assert (es_tys = vars_tys) «stmt_vcg:Assign: lhs and rhs types do not match»;
            INR [Let (ZIP (vars,es)) (conj post)]
          od)) ∧
  (∀post ms mods m ls invs guard ens ds decs body.
     stmt_vcg m (While guard invs ds ms body) post ens decs mods ls =
     (let
        ds_vars = gen_ds_vars ds
      in
        do
          assert
            (list_disjoint ds_vars
               (MAP FST ls ++ FLAT (MAP get_vars_exp ens) ++ get_vars_stmt (While guard invs ds ms body)))
            «stmt_vcg:While: Invented variable not unique»;
          assert (list_disjoint ds_vars mods) «stmt_vcg:While: Invented variable overlaps mods»;
          assigned_in_body <<- find_assigned_in body;
          ms_vars <- dest_Vars ms;
          body_wp <-
            stmt_vcg m body (invs ++ [CanEval guard] ++ MAP CanEval ds ++ decreases_check (0,ds) (0,MAP Var ds_vars))
              ens decs ms_vars (MAP (λv. (v,IntT)) ds_vars ++ ls);
          body_cond <<- imp (conj (guard::invs ++ MAP2 dec_assum ds_vars ds)) (conj body_wp);
          assert (list_subset (freevars_list body_cond) (ds_vars ++ MAP FST ls))
            «stmt_vcg:While: Body condition has illegal free variables»;
          assert (list_subset assigned_in_body (MAP FST ls)) «stmt_vcg:While: Body is assigning to undeclared variables»;
          assert (list_disjoint assigned_in_body mods) «stmt_vcg:While: Body is assigning to mods»;
          guard_ty <- get_type ls guard;
          assert (guard_ty = BoolT) «stmt_vcg:While: Guard is not a boolean»;
          assert (EVERY (λd. get_type ls d = INR IntT) ds) «stmt_vcg:While: Not all decreases are integers»;
          assert (list_subset ms_vars mods) «stmt_vcg:While: annotated mods not subset of mods»;
          assert
            (EVERY (no_Prev T) body_wp ∧ EVERY (no_Prev T) ds ∧ EVERY (no_Prev T) invs ∧ EVERY (no_Prev T) post ∧
             EVERY (no_Prev T) (SND decs) ∧ no_Prev T guard) «stmt_vcg:While: Bad use of Prev»;
          ls1 <<- FILTER (λ(v,ty). assigned_in body v) ls;
          loop_cond <<- ForallHeap (MAP Var ms_vars) (Foralls (MAP (λv. (v,IntT)) ds_vars ++ ls) body_cond);
          INR
            (invs ++ [CanEval guard] ++ MAP CanEval ds ++ MAP (CanEval ∘ Var ∘ FST) ls ++
             [loop_cond; ForallHeap (MAP Var ms_vars) (Foralls ls1 (imp (conj (not guard::invs)) (conj post)))])
        od)) ∧
  ∀post name mods m ls lhss ens decs args.
    stmt_vcg m (MetCall lhss name args) post ens decs mods ls =
    do
      method <- find_met name m;
      (name,spec,body) <<- dest_met method;
      assert (LENGTH spec.ins = LENGTH args) «stmt_vcg:MetCall: Bad number of arguments»;
      assert (LENGTH spec.outs = LENGTH lhss) «stmt_vcg:MetCall: Bad number of left-hand sides»;
      assert (ALL_DISTINCT (MAP FST spec.ins ++ MAP FST spec.outs)) «stmt_vcg:MetCall: Method ins and outs not distinct»;
      vars <- result_mmap dest_VarLhs lhss;
      assert (ALL_DISTINCT vars) «stmt_vcg:MetCall: left-hand side names not distinct»;
      assert (EVERY (no_Prev T) args ∧ EVERY (no_Prev T) post)
        «stmt_vcg:MetCall: Cannot read and assign a variable in one statement»;
      assert (EVERY (λe. list_subset (freevars_list e) (MAP FST spec.ins) ∧ no_Old F e ∧ no_Prev T e) spec.reqs)
        «stmt_vcg:MetCall: Bad requires spec»;
      assert (EVERY (λe. list_subset (freevars_list e) (MAP FST spec.ins) ∧ no_Old F e ∧ no_Prev T e) spec.decreases)
        «stmt_vcg:MetCall: Bad decreases spec»;
      assert
        (EVERY (λe. list_subset (freevars_list e) (MAP FST spec.ins ++ MAP FST spec.outs) ∧ no_Old T e ∧ no_Prev F e)
           spec.ens) «stmt_vcg:MetCall: Bad ensures spec»;
      assert (list_subset vars (MAP FST ls)) «stmt_vcg:MetCall: Trying to assign to undeclared variables»;
      assert (list_disjoint vars mods) «stmt_vcg:MetCall: assigning to mods»;
      arg_tys <- get_types ls args;
      assert (arg_tys = MAP SND spec.ins) «stmt_vcg:MetCall: Argument and parameters types do not match»;
      var_tys <- get_types ls (MAP Var vars);
      assert (var_tys = MAP SND spec.outs) «stmt_vcg:MetCall: lhs variable types do not match»;
      callee_mod_params <- dest_Vars spec.mods;
      assert (list_subset callee_mod_params (MAP FST spec.ins))
        «stmt_vcg:MetCall: callee mod params outside of spec ins»;
      callee_mod_arg_vars <-
        dest_Vars (MAP SND (FILTER (λ(v,a). MEM v callee_mod_params) (ZIP (MAP FST spec.ins,args))));
      assert (list_subset callee_mod_arg_vars mods) «stmt_vcg:MetCall: callee mod args outside of mods»;
      INR
        (Let (ZIP (MAP FST spec.ins,args)) (conj spec.reqs)::MAP CanEval args ++
         decreases_check (spec.rank,MAP (Let (ZIP (MAP FST spec.ins,args))) spec.decreases) (wrap_old decs) ++
         [SetPrev
            (ForallHeap (MAP Var callee_mod_arg_vars)
               (Foralls (ZIP (vars,MAP SND spec.outs))
                  (imp
                     (Let (ZIP (MAP FST spec.ins ++ MAP FST spec.outs,MAP Prev args ++ MAP Var vars))
                        (conj (MAP replace_OldHeap spec.ens))) (conj post))))])
    od -/
def stmt_vcg : List met → statement → List exp → List exp → Nat × List exp → List mlstring → List (mlstring × type) → mlstring ⊕ List exp
  | v0, statement.Skip, post, ens, decs, mods, ls => Sum.inr post
  | v1, statement.Assert e, post, ens, decs, mods, ls => Sum.inr (e :: post)
  | v2, statement.Print e t, post, ens, decs, mods, ls =>
    result_monad.bind (get_type ls e) fun e_t =>
      result_monad.bind (assert (e_t = t) (implode (lit "stmt_vcg:Print: Type mismatch")))
        (K (Sum.inr (CanEval e :: post)))
  | v3, statement.Return, v4, ens, decs, mods, ls => Sum.inr ens
  | m, statement.Then s₁ s₂, post, ens, decs, mods, ls =>
    match dest_ArrayAlloc s₁ with
    | none => result_monad.bind (stmt_vcg m s₂ post ens decs mods ls) fun pre' => stmt_vcg m s₁ pre' ens decs mods ls
    | some v1 =>
      match v1 with
      | (arr_v, v3) =>
        match v3 with
        | (len_e, v5) =>
          match v5 with
          | (el_e, el_ty) =>
            let e := implode (lit " e");
            let j := implode (lit " j");
            result_monad.bind
              (assert (¬MEM arr_v mods) (implode (lit "stmt_vcg:ArrayAllocThen: name occurs in mods")))
              (K
                (result_monad.bind
                  (assert (¬e = arr_v ∧ ¬j = arr_v) (implode (lit "stmt_vcg:ArrayAllocThen: cannot assign to mods var")))
                  (K
                    (result_monad.bind (stmt_vcg m s₂ post ens decs (arr_v :: mods) ls) fun pre2 =>
                      result_monad.bind
                        (assert (no_Prev False len_e ∧ no_Prev False el_e ∧ no_Prev False (conj pre2))
                          (implode (lit "stmt_vcg:ArrayAllocThen: fails no_Prev checks")))
                        (K
                          (result_monad.bind
                            (assert (get_type ls (exp.Var arr_v) = Sum.inr (type.ArrT el_ty))
                              (implode (lit "stmt_vcg:ArrayAllocThen: array var not of correct type")))
                            (K
                              (result_monad.bind
                                (assert (get_type ls len_e = Sum.inr type.IntT)
                                  (implode (lit "stmt_vcg:ArrayAllocThen: length expression must be in typet")))
                                (K
                                  (result_monad.bind
                                    (assert (get_type ls el_e = Sum.inr el_ty)
                                      (implode
                                        (lit "stmt_vcg:ArrayAllocThen: initial array element not of correct type")))
                                    (K
                                      (let same_type :=
                                        MAP Prod.fst
                                          (FILTER (fun (l, ty) => MEM l mods ∧ ty = type.ArrT el_ty) ls);
                                      Sum.inr
                                        [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) len_e,
                                          CanEval len_e, CanEval el_e,
                                          exp.SetPrev
                                            (exp.ForallHeap []
                                              (exp.Forall (arr_v, type.ArrT el_ty)
                                                (exp.BinOp bin_op.Imp
                                                  (conj
                                                    (APPEND
                                                      (MAP
                                                        (fun v =>
                                                          exp.UnOp un_op.Not
                                                            (exp.BinOp bin_op.Eq (exp.Var arr_v) (exp.Var v)))
                                                        same_type)
                                                      [exp.BinOp bin_op.Eq (exp.ArrLen (exp.Var arr_v)) (exp.Prev len_e),
                                                        exp.Let [(e, exp.Prev el_e)]
                                                          (exp.Forall (j, type.IntT)
                                                            (exp.BinOp bin_op.Imp
                                                              (conj
                                                                [exp.BinOp bin_op.Le
                                                                    (exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                                                                    (exp.Var j),
                                                                  exp.BinOp bin_op.Lt (exp.Var j)
                                                                    (exp.ArrLen (exp.Var arr_v))])
                                                              (exp.BinOp bin_op.Eq
                                                                (exp.ArrSel (exp.Var arr_v) (exp.Var j)) (exp.Var e))))]))
                                                  (conj pre2))))]))))))))))))
  | m, statement.If grd thn els, post, ens, decs, mods, ls =>
    result_monad.bind (stmt_vcg m thn post ens decs mods ls) fun pre_thn =>
      result_monad.bind (stmt_vcg m els post ens decs mods ls) fun pre_els =>
        Sum.inr
          [IsBool grd, exp.BinOp bin_op.Imp grd (conj pre_thn),
            exp.BinOp bin_op.Imp (exp.UnOp un_op.Not grd) (conj pre_els)]
  | m, statement.Dec (n, ty) stmt, post, ens, decs, mods, ls =>
    result_monad.bind (stmt_vcg m stmt post ens decs mods ((n, ty) :: ls)) fun wp =>
      result_monad.bind
        (assert (EVERY (fun e => ¬MEM n (freevars_list e)) wp)
          (implode (lit "stmt_vcg:Dec: Name occurs freely in wp")))
        (K
          (result_monad.bind
            (assert (EVERY (fun e => ¬MEM n (freevars_list e)) post)
              (implode (lit "stmt_vcg:Dec: Name occurs freely in post")))
            (K
              (result_monad.bind
                (assert (EVERY (fun e => ¬MEM n (freevars_list e)) ens)
                  (implode (lit "stmt_vcg:Dec: Name occurs freely in ens")))
                (K
                  (result_monad.bind
                    (assert (¬MEM n (MAP Prod.fst ls))
                      (implode (lit "stmt_vcg:Dec: Shadowing variables disallowed")))
                    (K
                      (result_monad.bind
                        (assert (¬MEM n mods)
                          (implode (lit "stmt_vcg:Dec: Shadowing mod variables disallowed")))
                        (K (Sum.inr wp))))))))))
  | v5, statement.Assign ass, post, v6, v7, mods, ls =>
    if is_AssignArray ass then
      result_monad.bind (dest_AssignArray ass) fun (arr_v, (index_e, rhs_e)) =>
        result_monad.bind
          (assert (MEM arr_v mods)
            (implode (lit "stmt_vcg:Assign:Array: Trying to modify array not in mods")))
          (K
            (result_monad.bind (get_type ls index_e) fun index_ty =>
              result_monad.bind (assert (index_ty = type.IntT) (implode (lit "stmt_vcg:Assign:Array: Index not an int")))
                (K
                  (result_monad.bind (get_type ls rhs_e) fun el_ty =>
                    result_monad.bind (get_type ls (exp.Var arr_v)) fun arr_ty =>
                      let j := implode (lit " j");
                      let j' := implode (lit " j'");
                      result_monad.bind
                        (assert (¬j' = arr_v ∧ ¬j = arr_v) (implode (lit "stmt_vcg:Assign:Array: Bad array var name")))
                        (K
                          (result_monad.bind
                            (assert (arr_ty = type.ArrT el_ty)
                              (implode (lit "stmt_vcg:Assign:Array: Mismatch between lhs and rhs")))
                            (K
                              (result_monad.bind
                                (assert (no_Prev True index_e)
                                  (implode (lit "stmt_vcg_Assign:Array: no_Prev T violated in index")))
                                (K
                                  (result_monad.bind
                                    (assert (no_ticks index_e)
                                      (implode (lit "stmt_vcg_Assign:Array: no_ticks violated in index")))
                                    (K
                                      (result_monad.bind
                                        (assert (no_Prev True rhs_e)
                                          (implode (lit "stmt_vcg_Assign:Array: no_Prev T violated in rhs")))
                                        (K
                                          (result_monad.bind
                                            (assert (no_Prev True (conj post))
                                              (implode
                                                (lit "stmt_vcg_Assign:Array: no_Prev T violated in postcondition")))
                                            (K
                                              (Sum.inr
                                                [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                                                    index_e,
                                                  exp.BinOp bin_op.Lt index_e (exp.ArrLen (exp.Var arr_v)), CanEval rhs_e,
                                                  CanEval (exp.Var arr_v),
                                                  exp.SetPrev
                                                    (exp.ForallHeap [exp.Var arr_v]
                                                      (exp.BinOp bin_op.Imp
                                                        (conj
                                                          [exp.BinOp bin_op.Eq
                                                              (exp.ArrSel (exp.Var arr_v) (exp.Prev index_e))
                                                              (exp.Prev rhs_e),
                                                            exp.Let [(j', exp.Prev index_e)]
                                                              (exp.Forall (j, type.IntT)
                                                                (exp.BinOp bin_op.Imp
                                                                  (conj
                                                                    [exp.UnOp un_op.Not
                                                                        (exp.BinOp bin_op.Eq (exp.Var j) (exp.Var j')),
                                                                      exp.BinOp bin_op.Le
                                                                        (exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                                                                        (exp.Var j),
                                                                      exp.BinOp bin_op.Lt (exp.Var j)
                                                                        (exp.ArrLen (exp.Var arr_v))])
                                                                  (exp.BinOp bin_op.Eq
                                                                    (exp.ArrSel (exp.Var arr_v) (exp.Var j))
                                                                    (exp.PrevHeap
                                                                      (exp.ArrSel (exp.Var arr_v) (exp.Var j))))))])
                                                        (conj post)))]))))))))))))))))
    else
      let (lhss, rhss) := UNZIP ass;
      result_monad.bind (result_mmap dest_VarLhs lhss) fun vars =>
        result_monad.bind (result_mmap dest_ExpRhs rhss) fun es =>
          result_monad.bind (assert (ALL_DISTINCT vars) (implode (lit "stmt_vcg:Assign: variables not distinct")))
            (K
              (result_monad.bind (assert (list_disjoint vars mods) (implode (lit "stmt_vcg:Assign: assigning to mods")))
                (K
                  (result_monad.bind
                    (assert (list_subset vars (MAP Prod.fst ls))
                      (implode (lit "stmt_vcg:Assign: Trying to assign to undeclared variables")))
                    (K
                      (result_monad.bind (get_types ls es) fun es_tys =>
                        result_monad.bind (get_types ls (MAP exp.Var vars)) fun vars_tys =>
                          result_monad.bind
                            (assert (es_tys = vars_tys) (implode (lit "stmt_vcg:Assign: lhs and rhs types do not match")))
                            (K (Sum.inr [exp.Let (ZIP (vars, es)) (conj post)]))))))))
  | m, statement.While guard invs ds ms body, post, ens, decs, mods, ls =>
    let ds_vars := gen_ds_vars ds;
    result_monad.bind
      (assert
        (list_disjoint ds_vars
          (APPEND (APPEND (MAP Prod.fst ls) (FLAT (MAP get_vars_exp ens)))
            (get_vars_stmt (statement.While guard invs ds ms body))))
        (implode (lit "stmt_vcg:While: Invented variable not unique")))
      (K
        (result_monad.bind
          (assert (list_disjoint ds_vars mods) (implode (lit "stmt_vcg:While: Invented variable overlaps mods")))
          (K
            (let assigned_in_body := find_assigned_in body;
            result_monad.bind (dest_Vars ms) fun ms_vars =>
              result_monad.bind
                (stmt_vcg m body
                  (APPEND (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds))
                    (decreases_check (0, ds) (0, MAP exp.Var ds_vars)))
                  ens decs ms_vars (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls))
                fun body_wp =>
                let body_cond :=
                  exp.BinOp bin_op.Imp (conj (APPEND (guard :: invs) (MAP2 dec_assum ds_vars ds))) (conj body_wp);
                result_monad.bind
                  (assert (list_subset (freevars_list body_cond) (APPEND ds_vars (MAP Prod.fst ls)))
                    (implode (lit "stmt_vcg:While: Body condition has illegal free variables")))
                  (K
                    (result_monad.bind
                      (assert (list_subset assigned_in_body (MAP Prod.fst ls))
                        (implode (lit "stmt_vcg:While: Body is assigning to undeclared variables")))
                      (K
                        (result_monad.bind
                          (assert (list_disjoint assigned_in_body mods)
                            (implode (lit "stmt_vcg:While: Body is assigning to mods")))
                          (K
                            (result_monad.bind (get_type ls guard) fun guard_ty =>
                              result_monad.bind
                                (assert (guard_ty = type.BoolT) (implode (lit "stmt_vcg:While: Guard is not a boolean")))
                                (K
                                  (result_monad.bind
                                    (assert (EVERY (fun d => get_type ls d = Sum.inr type.IntT) ds)
                                      (implode (lit "stmt_vcg:While: Not all decreases are integers")))
                                    (K
                                      (result_monad.bind
                                        (assert (list_subset ms_vars mods)
                                          (implode (lit "stmt_vcg:While: annotated mods not subset of mods")))
                                        (K
                                          (result_monad.bind
                                            (assert
                                              (EVERY (no_Prev True) body_wp ∧
                                                EVERY (no_Prev True) ds ∧
                                                  EVERY (no_Prev True) invs ∧
                                                    EVERY (no_Prev True) post ∧
                                                      EVERY (no_Prev True) (Prod.snd decs) ∧ no_Prev True guard)
                                              (implode (lit "stmt_vcg:While: Bad use of Prev")))
                                            (K
                                              (let ls1 := FILTER (fun (v, _) => assigned_in body v) ls;
                                              let loop_cond :=
                                                exp.ForallHeap (MAP exp.Var ms_vars)
                                                  (Foralls (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls) body_cond);
                                              Sum.inr
                                                (APPEND
                                                  (APPEND (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds))
                                                    (MAP (CanEval ∘ exp.Var ∘ Prod.fst) ls))
                                                  [loop_cond,
                                                    exp.ForallHeap (MAP exp.Var ms_vars)
                                                      (Foralls ls1
                                                        (exp.BinOp bin_op.Imp (conj (exp.UnOp un_op.Not guard :: invs))
                                                          (conj post)))])))))))))))))))))))
  | m, statement.MetCall lhss name args, post, ens, decs, mods, ls =>
    result_monad.bind (find_met name m) fun method =>
      let (_, (spec, _)) := dest_met method;
      result_monad.bind
        (assert (LENGTH (met_spec.ins spec) = LENGTH args) (implode (lit "stmt_vcg:MetCall: Bad number of arguments")))
        (K
          (result_monad.bind
            (assert (LENGTH (met_spec.outs spec) = LENGTH lhss)
              (implode (lit "stmt_vcg:MetCall: Bad number of left-hand sides")))
            (K
              (result_monad.bind
                (assert (ALL_DISTINCT (APPEND (MAP Prod.fst (met_spec.ins spec)) (MAP Prod.fst (met_spec.outs spec))))
                  (implode (lit "stmt_vcg:MetCall: Method ins and outs not distinct")))
                (K
                  (result_monad.bind (result_mmap dest_VarLhs lhss) fun vars =>
                    result_monad.bind
                      (assert (ALL_DISTINCT vars) (implode (lit "stmt_vcg:MetCall: left-hand side names not distinct")))
                      (K
                        (result_monad.bind
                          (assert (EVERY (no_Prev True) args ∧ EVERY (no_Prev True) post)
                            (implode (lit "stmt_vcg:MetCall: Cannot read and assign a variable in one statement")))
                          (K
                            (result_monad.bind
                              (assert
                                (EVERY
                                  (fun e =>
                                    list_subset (freevars_list e) (MAP Prod.fst (met_spec.ins spec)) ∧
                                      no_Old False e ∧ no_Prev True e)
                                  (met_spec.reqs spec))
                                (implode (lit "stmt_vcg:MetCall: Bad requires spec")))
                              (K
                                (result_monad.bind
                                  (assert
                                    (EVERY
                                      (fun e =>
                                        list_subset (freevars_list e) (MAP Prod.fst (met_spec.ins spec)) ∧
                                          no_Old False e ∧ no_Prev True e)
                                      (met_spec.decreases spec))
                                    (implode (lit "stmt_vcg:MetCall: Bad decreases spec")))
                                  (K
                                    (result_monad.bind
                                      (assert
                                        (EVERY
                                          (fun e =>
                                            list_subset (freevars_list e)
                                                (APPEND (MAP Prod.fst (met_spec.ins spec))
                                                  (MAP Prod.fst (met_spec.outs spec))) ∧
                                              no_Old True e ∧ no_Prev False e)
                                          (met_spec.ens spec))
                                        (implode (lit "stmt_vcg:MetCall: Bad ensures spec")))
                                      (K
                                        (result_monad.bind
                                          (assert (list_subset vars (MAP Prod.fst ls))
                                            (implode (lit "stmt_vcg:MetCall: Trying to assign to undeclared variables")))
                                          (K
                                            (result_monad.bind
                                              (assert (list_disjoint vars mods)
                                                (implode (lit "stmt_vcg:MetCall: assigning to mods")))
                                              (K
                                                (result_monad.bind (get_types ls args) fun arg_tys =>
                                                  result_monad.bind
                                                    (assert (arg_tys = MAP Prod.snd (met_spec.ins spec))
                                                      (implode
                                                        (lit
                                                          "stmt_vcg:MetCall: Argument and parameters types do not match")))
                                                    (K
                                                      (result_monad.bind (get_types ls (MAP exp.Var vars)) fun var_tys =>
                                                        result_monad.bind
                                                          (assert (var_tys = MAP Prod.snd (met_spec.outs spec))
                                                            (implode
                                                              (lit "stmt_vcg:MetCall: lhs variable types do not match")))
                                                          (K
                                                            (result_monad.bind (dest_Vars (met_spec.mods spec))
                                                              fun callee_mod_params =>
                                                              result_monad.bind
                                                                (assert
                                                                  (list_subset callee_mod_params
                                                                    (MAP Prod.fst (met_spec.ins spec)))
                                                                  (implode
                                                                    (lit
                                                                      "stmt_vcg:MetCall: callee mod params outside of spec ins")))
                                                                (K
                                                                  (result_monad.bind
                                                                    (dest_Vars
                                                                      (MAP Prod.snd
                                                                        (FILTER
                                                                          (fun (v, _) =>
                                                                            MEM v callee_mod_params)
                                                                          (ZIP
                                                                            (MAP Prod.fst (met_spec.ins spec), args)))))
                                                                    fun callee_mod_arg_vars =>
                                                                    result_monad.bind
                                                                      (assert (list_subset callee_mod_arg_vars mods)
                                                                        (implode
                                                                          (lit
                                                                            "stmt_vcg:MetCall: callee mod args outside of mods")))
                                                                      (K
                                                                        (Sum.inr
                                                                          (APPEND
                                                                            (APPEND
                                                                              (exp.Let
                                                                                  (ZIP
                                                                                    (MAP Prod.fst (met_spec.ins spec),
                                                                                      args))
                                                                                  (conj (met_spec.reqs spec)) ::
                                                                                MAP CanEval args)
                                                                              (decreases_check
                                                                                (met_spec.rank spec,
                                                                                  MAP
                                                                                    (exp.Let
                                                                                      (ZIP
                                                                                        (MAP Prod.fst (met_spec.ins spec),
                                                                                          args)))
                                                                                    (met_spec.decreases spec))
                                                                                (wrap_old decs)))
                                                                            [exp.SetPrev
                                                                                (exp.ForallHeap
                                                                                  (MAP exp.Var callee_mod_arg_vars)
                                                                                  (Foralls
                                                                                    (ZIP
                                                                                      (vars,
                                                                                        MAP Prod.snd
                                                                                          (met_spec.outs spec)))
                                                                                    (exp.BinOp bin_op.Imp
                                                                                      (exp.Let
                                                                                        (ZIP
                                                                                          (APPEND
                                                                                              (MAP Prod.fst
                                                                                                (met_spec.ins spec))
                                                                                              (MAP Prod.fst
                                                                                                (met_spec.outs spec)),
                                                                                            APPEND (MAP exp.Prev args)
                                                                                              (MAP exp.Var vars)))
                                                                                        (conj
                                                                                          (MAP replace_OldHeap
                                                                                            (met_spec.ens spec))))
                                                                                      (conj
                                                                                        post))))])))))))))))))))))))))))))))))

/- HOL4: (∀vs v. wrap_Old_list vs (Var v) = if MEM v vs then Old (Var v) else Var v) ∧
  (∀v0 l. wrap_Old_list v0 (Lit l) = Lit l) ∧
  (∀vs thn grd els.
     wrap_Old_list vs (If grd thn els) = If (wrap_Old_list vs grd) (wrap_Old_list vs thn) (wrap_Old_list vs els)) ∧
  (∀vs uop e. wrap_Old_list vs (UnOp uop e) = UnOp uop (wrap_Old_list vs e)) ∧
  (∀vs e₁ e₀ bop. wrap_Old_list vs (BinOp bop e₀ e₁) = BinOp bop (wrap_Old_list vs e₀) (wrap_Old_list vs e₁)) ∧
  (∀vs arr. wrap_Old_list vs (ArrLen arr) = ArrLen (wrap_Old_list vs arr)) ∧
  (∀vs idx arr. wrap_Old_list vs (ArrSel arr idx) = ArrSel (wrap_Old_list vs arr) (wrap_Old_list vs idx)) ∧
  (∀vs name args. wrap_Old_list vs (FunCall name args) = FunCall name (MAP (wrap_Old_list vs) args)) ∧
  (∀vt vs vn term. wrap_Old_list vs (Forall (vn,vt) term) = Forall (vn,vt) (wrap_Old_list (FILTER (λx. x ≠ vn) vs) term)) ∧
  (∀vs e. wrap_Old_list vs (Old e) = Old (wrap_Old_list vs e)) ∧
  (∀vs e. wrap_Old_list vs (OldHeap e) = OldHeap (wrap_Old_list vs e)) ∧ (∀vs e. wrap_Old_list vs (Prev e) = Prev e) ∧
  (∀vs e. wrap_Old_list vs (PrevHeap e) = PrevHeap e) ∧ (∀vs e. wrap_Old_list vs (SetPrev e) = SetPrev e) ∧
  (∀vs body binds.
     wrap_Old_list vs (Let binds body) =
     Let (MAP (λ(n,e). (n,wrap_Old_list vs e)) binds) (wrap_Old_list (FILTER (λx. ¬MEM x (MAP FST binds)) vs) body)) ∧
  ∀vs term mods.
    wrap_Old_list vs (ForallHeap mods term) = ForallHeap (MAP (wrap_Old_list vs) mods) (wrap_Old_list vs term) -/
def wrap_Old_list : List mlstring → exp → exp
  | vs, exp.Var v => if MEM v vs then exp.Old (exp.Var v) else exp.Var v
  | v0, exp.Lit l => exp.Lit l
  | vs, exp.Exp_If grd thn els =>
    exp.Exp_If (wrap_Old_list vs grd) (wrap_Old_list vs thn) (wrap_Old_list vs els)
  | vs, exp.UnOp uop e => exp.UnOp uop (wrap_Old_list vs e)
  | vs, exp.BinOp bop e₀ e₁ => exp.BinOp bop (wrap_Old_list vs e₀) (wrap_Old_list vs e₁)
  | vs, exp.ArrLen arr => exp.ArrLen (wrap_Old_list vs arr)
  | vs, exp.ArrSel arr idx => exp.ArrSel (wrap_Old_list vs arr) (wrap_Old_list vs idx)
  | vs, exp.FunCall name args => exp.FunCall name (MAP (wrap_Old_list vs) args)
  | vs, exp.Forall (vn, vt) term => exp.Forall (vn, vt) (wrap_Old_list (FILTER (fun x => ¬x = vn) vs) term)
  | vs, exp.Old e => exp.Old (wrap_Old_list vs e)
  | vs, exp.OldHeap e => exp.OldHeap (wrap_Old_list vs e)
  | vs, exp.Prev e => exp.Prev e
  | vs, exp.PrevHeap e => exp.PrevHeap e
  | vs, exp.SetPrev e => exp.SetPrev e
  | vs, exp.Let binds body =>
    exp.Let
      (MAP
        (fun x =>
          match hx : x with
          | (n, e) => (n, wrap_Old_list vs e))
        binds)
      (wrap_Old_list (FILTER (fun x => ¬MEM x (MAP Prod.fst binds)) vs) body)
  | vs, exp.ForallHeap mods term => exp.ForallHeap (MAP (wrap_Old_list vs) mods) (wrap_Old_list vs term)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀mets name specs body.
    met_vcg mets (Method name specs body) =
    do
      mod_vars <- dest_Vars specs.mods;
      ens <<- MAP (wrap_Old_list (MAP FST specs.ins)) specs.ens ++ MAP (CanEval ∘ Var ∘ FST) specs.outs;
      vcs <- stmt_vcg mets body [False] ens (specs.rank,specs.decreases) mod_vars (specs.ins ++ specs.outs);
      INR (specs.ins,imp (conj specs.reqs) (conj vcs))
    od -/
def met_vcg : List met → met → mlstring ⊕ List (mlstring × type) × exp
  | mets, met.Method name specs body =>
    result_monad.bind (dest_Vars (met_spec.mods specs)) fun mod_vars =>
      let ens :=
        APPEND (MAP (wrap_Old_list (MAP Prod.fst (met_spec.ins specs))) (met_spec.ens specs))
          (MAP (CanEval ∘ exp.Var ∘ Prod.fst) (met_spec.outs specs));
      result_monad.bind
        (stmt_vcg mets body [exp.Lit (dafny_ast.lit.BoolL False)] ens (met_spec.rank specs, met_spec.decreases specs)
          mod_vars (APPEND (met_spec.ins specs) (met_spec.outs specs)))
        fun vcs => Sum.inr (met_spec.ins specs, exp.BinOp bin_op.Imp (conj (met_spec.reqs specs)) (conj vcs))

/- HOL4: ∀mets. mets_vcg mets = result_mmap (met_vcg mets) mets -/
def mets_vcg (mets : List met) : mlstring ⊕ List (List (mlstring × type) × exp) :=
  result_mmap (met_vcg mets) mets

/- HOL4: ∀name members.
    get_method name members =
    case get_member_aux name members of
      NONE => INL «get_method: Method not found»
    | SOME member' =>
      case member' of
        Method v v1 v2 v3 v4 v5 v6 v7 v8 => INR member'
      | Function v9 v10 v11 v12 v13 v14 v15 => INL «get_method: Found function instead» -/
def get_method (name : mlstring) (members : List member_decl) : mlstring ⊕ member_decl :=
  match get_member_aux name members with
  | none => Sum.inl (implode (lit "get_method: Method not found"))
  | some member' =>
    match member' with
    | .Method _ _ _ _ _ _ _ _ _ => Sum.inr member'
    | .Function _ _ _ _ _ _ _ => Sum.inl (implode (lit "get_method: Found function instead"))

/- HOL4: (∀members v0 name v1. met_calls members (MetCall v0 name v1) = do member <- get_method name members; INR [member] od) ∧
  (∀members s₁ s₂.
     met_calls members (Then s₁ s₂) =
     do mcs₁ <- met_calls members s₁; mcs₂ <- met_calls members s₂; INR (mcs₁ ++ mcs₂) od) ∧
  (∀members v2 thn els.
     met_calls members (If v2 thn els) =
     do mcs₁ <- met_calls members thn; mcs₂ <- met_calls members els; INR (mcs₁ ++ mcs₂) od) ∧
  (∀members v3 stmt. met_calls members (Dec v3 stmt) = met_calls members stmt) ∧
  (∀members v4 v5 v6 v7 body. met_calls members (While v4 v5 v6 v7 body) = met_calls members body) ∧
  (∀members. met_calls members Skip = INR []) ∧ (∀members v8. met_calls members (Assert v8) = INR []) ∧
  (∀members v9. met_calls members (Assign v9) = INR []) ∧
  (∀members v10 v11. met_calls members (Print v10 v11) = INR []) ∧ ∀members. met_calls members Return = INR [] -/
def met_calls : List member_decl → statement → mlstring ⊕ List member_decl
  | members, statement.MetCall v0 name v1 =>
    result_monad.bind (get_method name members) fun member => Sum.inr [member]
  | members, statement.Then s₁ s₂ =>
    result_monad.bind (met_calls members s₁) fun mcs₁ =>
      result_monad.bind (met_calls members s₂) fun mcs₂ => Sum.inr (APPEND mcs₁ mcs₂)
  | members, statement.If v2 thn els =>
    result_monad.bind (met_calls members thn) fun mcs₁ =>
      result_monad.bind (met_calls members els) fun mcs₂ => Sum.inr (APPEND mcs₁ mcs₂)
  | members, statement.Dec v3 stmt => met_calls members stmt
  | members, statement.While v4 v5 v6 v7 body => met_calls members body
  | members, statement.Skip => Sum.inr []
  | members, statement.Assert v8 => Sum.inr []
  | members, statement.Assign v9 => Sum.inr []
  | members, statement.Print v10 v11 => Sum.inr []
  | members, statement.Return => Sum.inr []

/- HOL4: ∀members member.
    dependencies members member =
    case member of
      Method v16 v17 v18 v19 v20 v21 v22 v23 body => do deps <- met_calls members body; INR (member,deps) od
    | Function v25 v26 v27 v28 v29 v30 v31 => INL «dependencies: Functions unsupported» -/
def dependencies (members : List member_decl) (member : member_decl) : mlstring ⊕ member_decl × List member_decl :=
  match member with
  | .Method _ _ _ _ _ _ _ _ body => result_monad.bind (met_calls members body) fun deps => Sum.inr (member, deps)
  | .Function _ _ _ _ _ _ _ => Sum.inl (implode (lit "dependencies: Functions unsupported"))

/- HOL4: ∀members. top_sorted_deps members = do deps <- result_mmap (dependencies members) members; INR (top_sort_any deps) od -/
def top_sorted_deps (members : List member_decl) : mlstring ⊕ List (List member_decl) :=
  result_monad.bind (result_mmap (dependencies members) members) fun deps => Sum.inr (top_sort_any deps)

/- HOL4: to_met rank (Method name ins reqs ens reads decreases outs mods body) =
  INR
    (Method name
       <|ins := ins; reqs := reqs; ens := ens; reads := reads; decreases := decreases; outs := outs; mods := mods;
         rank := rank|> body) ∧ to_met v0 (Function v12 v13 v14 v15 v16 v17 v18) = INL «to_met: Not a method» -/
def to_met : Nat → member_decl → mlstring ⊕ met
  | rank, member_decl.Method name ins reqs ens reads decreases outs mods body =>
    Sum.inr
      (met.Method name
        {
          ins := ins, reqs := reqs, ens := ens, reads := reads, decreases := decreases, outs := outs, mods := mods,
          rank := rank : met_spec }
        body)
  | v0, member_decl.Function v12 v13 v14 v15 v16 v17 v18 => Sum.inl (implode (lit "to_met: Not a method"))

/- HOL4: (∀v0. to_mets_aux v0 [] = INR []) ∧
  ∀rank methods rest.
    to_mets_aux rank (methods::rest) =
    do mets <- result_mmap (to_met rank) methods; rest <- to_mets_aux (rank + 1) rest; INR (mets ++ rest) od -/
def to_mets_aux : Nat → List (List member_decl) → mlstring ⊕ List met
  | v0, [] => Sum.inr []
  | rank, methods :: rest =>
    result_monad.bind (result_mmap (to_met rank) methods) fun mets =>
      result_monad.bind (to_mets_aux (rank + 1) rest) fun rest => Sum.inr (APPEND mets rest)

/- HOL4: ∀methods. to_mets methods = to_mets_aux 0 methods -/
def to_mets (methods : List (List member_decl)) : mlstring ⊕ List met := to_mets_aux 0 methods

/- HOL4: ∀members. rank_methods members = do top_sorted_methods <- top_sorted_deps members; to_mets top_sorted_methods od -/
def rank_methods (members : List member_decl) : mlstring ⊕ List met :=
  result_monad.bind (top_sorted_deps members) fun top_sorted_methods => to_mets top_sorted_methods

/- HOL4: ∀members. vcg (Program members) = do mets <- rank_methods members; mets_vcg mets od -/
def vcg : program → mlstring ⊕ List (List (mlstring × type) × exp)
  | program.Program members => result_monad.bind (rank_methods members) fun mets => mets_vcg mets

end dafny_vcg
