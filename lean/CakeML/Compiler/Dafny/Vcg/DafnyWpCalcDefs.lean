import CakeML.Prelude.M23Library
import CakeML.Prelude.M16Library
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateDefs
import CakeML.Compiler.Dafny.Semantics.DafnyEvalRelDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_wp_calc
open HOL
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open dafny_eval_rel (CanEval IsBool conj eval_exp eval_true)
open dafny_evaluate (assign_value)
open dafny_semanticPrimitives (all_values get_member heap_inv heap_value sem_env state stmt_result value value_inv)
open mlstring (implode mlstring)
open result_monad (bind result_mmap)

/- HOL4: (is_ArrT (ArrT v0) ⇔ T) ∧ (is_ArrT BoolT ⇔ F) ∧ (is_ArrT IntT ⇔ F) ∧ (is_ArrT StrT ⇔ F) -/
def is_ArrT : type → Prop
  | type.ArrT v0 => True
  | type.BoolT => False
  | type.IntT => False
  | type.StrT => False

/- HOL4: dest_ArrT (ArrT t) = INR t ∧ dest_ArrT BoolT = INL «dest_ArrT: Not ArrT» ∧
  dest_ArrT IntT = INL «dest_ArrT: Not ArrT» ∧ dest_ArrT StrT = INL «dest_ArrT: Not ArrT» -/
def dest_ArrT : type → mlstring ⊕ type
  | type.ArrT t => Sum.inr t
  | type.BoolT => Sum.inl (implode (lit "dest_ArrT: Not ArrT"))
  | type.IntT => Sum.inl (implode (lit "dest_ArrT: Not ArrT"))
  | type.StrT => Sum.inl (implode (lit "dest_ArrT: Not ArrT"))

/- HOL4: ∀heap locals. locals_inv heap locals ⇔ EVERY (λl. ∀val. SND l = SOME val ⇒ value_inv heap val) locals -/
def locals_inv {α : Type} (heap : List heap_value) (locals : List (α × Option value)) : Prop :=
  EVERY (fun l => ∀ (val : value), Prod.snd l = some val → value_inv heap val) locals

/- HOL4: ∀st. state_inv st ⇔ locals_inv st.heap st.locals ∧ heap_inv st.heap -/
def state_inv (st : state) : Prop := locals_inv (state.heap st) (state.locals st) ∧ heap_inv (state.heap st)

/- HOL4: (∀v0 l. get_type v0 (Lit l) = case l of BoolL v => INR BoolT | IntL v1 => INR IntT | StrL v2 => INR StrT) ∧
  (∀v ls.
     get_type ls (Var v) =
     case ALOOKUP ls v of NONE => INL «get_type:Var: Could not find variable in type context» | SOME ty => INR ty) ∧
  (∀thn ls grd els.
     get_type ls (If grd thn els) =
     do
       grd_ty <- get_type ls grd;
       () <- if grd_ty = BoolT then INR () else INL «get_type:If: Guard is not of type bool»;
       thn_ty <- get_type ls thn;
       els_ty <- get_type ls els;
       () <- if thn_ty = els_ty then INR () else INL «get_type:If: Arms have different types»;
       INR thn_ty
     od) ∧
  (∀uop ls e.
     get_type ls (UnOp uop e) =
     do e_ty <- get_type ls e; if e_ty = BoolT then INR e_ty else INL «get_type:UnOp:Not: Expected bool type» od) ∧
  (∀ls e₁ e₀ bop.
     get_type ls (BinOp bop e₀ e₁) =
     do
       e₀_ty <- get_type ls e₀;
       e₁_ty <- get_type ls e₁;
       case bop of
         Lt => if e₀_ty = IntT ∧ e₁_ty = IntT then INR BoolT else INL «get_type:BinOp:Lt: Expected int types»
       | Le => if e₀_ty = IntT ∧ e₁_ty = IntT then INR BoolT else INL «get_type:BinOp:Le: Expected int types»
       | Ge => if e₀_ty = IntT ∧ e₁_ty = IntT then INR BoolT else INL «get_type:BinOp:Ge: Expected int types»
       | Eq => if e₁_ty = e₀_ty then INR BoolT else INL «get_type:BinOp:Eq: Expected same types»
       | Neq => if e₁_ty = e₀_ty then INR BoolT else INL «get_type:BinOp:Neq: Expected same types»
       | Sub => if e₀_ty = IntT ∧ e₁_ty = IntT then INR IntT else INL «get_type:BinOp:Sub: Expected int types»
       | Add => if e₀_ty = IntT ∧ e₁_ty = IntT then INR IntT else INL «get_type:BinOp:Add: Expected int types»
       | Mul => if e₀_ty = IntT ∧ e₁_ty = IntT then INR IntT else INL «get_type:BinOp:Mul: Expected int types»
       | And => if e₀_ty = BoolT ∧ e₁_ty = BoolT then INR BoolT else INL «get_type:BinOp:And: Expected bool types»
       | Or => if e₀_ty = BoolT ∧ e₁_ty = BoolT then INR BoolT else INL «get_type:BinOp:Or: Expected bool types»
       | Imp => if e₀_ty = BoolT ∧ e₁_ty = BoolT then INR BoolT else INL «get_type:BinOp:Imp: Expected bool types»
       | Div => if e₀_ty = IntT ∧ e₁_ty = IntT then INR IntT else INL «get_type:BinOp:Div: Expected int types»
       | Mod => if e₀_ty = IntT ∧ e₁_ty = IntT then INR IntT else INL «get_type:BinOp:Mod: Expected int types»
     od) ∧
  (∀ls arr.
     get_type ls (ArrLen arr) =
     do
       arr_ty <- get_type ls arr;
       () <- if is_ArrT arr_ty then INR () else INL «get_type:ArrLen: Expected array type»;
       INR IntT
     od) ∧
  (∀ls idx arr.
     get_type ls (ArrSel arr idx) =
     do
       idx_ty <- get_type ls idx;
       () <- if idx_ty = IntT then INR () else INL «get_type:ArrSel: Expected int index»;
       arr_ty <- get_type ls arr;
       dest_ArrT arr_ty
     od) ∧ (∀v19 v18 v1. get_type v1 (FunCall v18 v19) = INL «get_type: Unsupported expression») ∧
  (∀v21 v20 v1. get_type v1 (Forall v20 v21) = INL «get_type: Unsupported expression») ∧
  (∀v22 v1. get_type v1 (Old v22) = INL «get_type: Unsupported expression») ∧
  (∀v23 v1. get_type v1 (OldHeap v23) = INL «get_type: Unsupported expression») ∧
  (∀v25 v24 v1. get_type v1 (Let v24 v25) = INL «get_type: Unsupported expression») ∧
  (∀v27 v26 v1. get_type v1 (ForallHeap v26 v27) = INL «get_type: Unsupported expression») ∧
  (∀v28 v1. get_type v1 (Prev v28) = INL «get_type: Unsupported expression») ∧
  (∀v29 v1. get_type v1 (PrevHeap v29) = INL «get_type: Unsupported expression») ∧
  ∀v30 v1. get_type v1 (SetPrev v30) = INL «get_type: Unsupported expression» -/
def get_type : List (mlstring × type) → exp → mlstring ⊕ type
  | v0, exp.Lit l =>
    match l with
    | .BoolL _ => Sum.inr type.BoolT
    | .IntL _ => Sum.inr type.IntT
    | .StrL _ => Sum.inr type.StrT
  | ls, exp.Var v =>
    match ALOOKUP ls v with
    | none => Sum.inl (implode (lit "get_type:Var: Could not find variable in type context"))
    | some ty => Sum.inr ty
  | ls, exp.Exp_If grd thn els =>
    result_monad.bind (get_type ls grd) fun grd_ty =>
      result_monad.bind
        (if grd_ty = type.BoolT then Sum.inr ()
        else Sum.inl (implode (lit "get_type:If: Guard is not of type bool")))
        fun «()» =>
        result_monad.bind (get_type ls thn) fun thn_ty =>
          result_monad.bind (get_type ls els) fun els_ty =>
            result_monad.bind
              (if thn_ty = els_ty then Sum.inr «()» else Sum.inl (implode (lit "get_type:If: Arms have different types")))
              fun «()» => Sum.inr thn_ty
  | ls, exp.UnOp uop e =>
    result_monad.bind (get_type ls e) fun e_ty =>
      if e_ty = type.BoolT then Sum.inr e_ty else Sum.inl (implode (lit "get_type:UnOp:Not: Expected bool type"))
  | ls, exp.BinOp bop e₀ e₁ =>
    result_monad.bind (get_type ls e₀) fun e₀_ty =>
      result_monad.bind (get_type ls e₁) fun e₁_ty =>
        match bop with
        | .Lt =>
          if e₀_ty = type.IntT ∧ e₁_ty = type.IntT then Sum.inr type.BoolT
          else Sum.inl (implode (lit "get_type:BinOp:Lt: Expected int types"))
        | .Le =>
          if e₀_ty = type.IntT ∧ e₁_ty = type.IntT then Sum.inr type.BoolT
          else Sum.inl (implode (lit "get_type:BinOp:Le: Expected int types"))
        | .Ge =>
          if e₀_ty = type.IntT ∧ e₁_ty = type.IntT then Sum.inr type.BoolT
          else Sum.inl (implode (lit "get_type:BinOp:Ge: Expected int types"))
        | .Eq =>
          if e₁_ty = e₀_ty then Sum.inr type.BoolT else Sum.inl (implode (lit "get_type:BinOp:Eq: Expected same types"))
        | .Neq =>
          if e₁_ty = e₀_ty then Sum.inr type.BoolT else Sum.inl (implode (lit "get_type:BinOp:Neq: Expected same types"))
        | .Sub =>
          if e₀_ty = type.IntT ∧ e₁_ty = type.IntT then Sum.inr type.IntT
          else Sum.inl (implode (lit "get_type:BinOp:Sub: Expected int types"))
        | .Add =>
          if e₀_ty = type.IntT ∧ e₁_ty = type.IntT then Sum.inr type.IntT
          else Sum.inl (implode (lit "get_type:BinOp:Add: Expected int types"))
        | .Mul =>
          if e₀_ty = type.IntT ∧ e₁_ty = type.IntT then Sum.inr type.IntT
          else Sum.inl (implode (lit "get_type:BinOp:Mul: Expected int types"))
        | .And =>
          if e₀_ty = type.BoolT ∧ e₁_ty = type.BoolT then Sum.inr type.BoolT
          else Sum.inl (implode (lit "get_type:BinOp:And: Expected bool types"))
        | .Or =>
          if e₀_ty = type.BoolT ∧ e₁_ty = type.BoolT then Sum.inr type.BoolT
          else Sum.inl (implode (lit "get_type:BinOp:Or: Expected bool types"))
        | .Imp =>
          if e₀_ty = type.BoolT ∧ e₁_ty = type.BoolT then Sum.inr type.BoolT
          else Sum.inl (implode (lit "get_type:BinOp:Imp: Expected bool types"))
        | .Div =>
          if e₀_ty = type.IntT ∧ e₁_ty = type.IntT then Sum.inr type.IntT
          else Sum.inl (implode (lit "get_type:BinOp:Div: Expected int types"))
        | .Mod =>
          if e₀_ty = type.IntT ∧ e₁_ty = type.IntT then Sum.inr type.IntT
          else Sum.inl (implode (lit "get_type:BinOp:Mod: Expected int types"))
  | ls, exp.ArrLen arr =>
    result_monad.bind (get_type ls arr) fun arr_ty =>
      result_monad.bind
        (if is_ArrT arr_ty then Sum.inr () else Sum.inl (implode (lit "get_type:ArrLen: Expected array type")))
        fun «()» => Sum.inr type.IntT
  | ls, exp.ArrSel arr idx =>
    result_monad.bind (get_type ls idx) fun idx_ty =>
      result_monad.bind
        (if idx_ty = type.IntT then Sum.inr () else Sum.inl (implode (lit "get_type:ArrSel: Expected int index")))
        fun «()» => result_monad.bind (get_type ls arr) fun arr_ty => dest_ArrT arr_ty
  | v1, exp.FunCall v18 v19 => Sum.inl (implode (lit "get_type: Unsupported expression"))
  | v1, exp.Forall v20 v21 => Sum.inl (implode (lit "get_type: Unsupported expression"))
  | v1, exp.Old v22 => Sum.inl (implode (lit "get_type: Unsupported expression"))
  | v1, exp.OldHeap v23 => Sum.inl (implode (lit "get_type: Unsupported expression"))
  | v1, exp.Let v24 v25 => Sum.inl (implode (lit "get_type: Unsupported expression"))
  | v1, exp.ForallHeap v26 v27 => Sum.inl (implode (lit "get_type: Unsupported expression"))
  | v1, exp.Prev v28 => Sum.inl (implode (lit "get_type: Unsupported expression"))
  | v1, exp.PrevHeap v29 => Sum.inl (implode (lit "get_type: Unsupported expression"))
  | v1, exp.SetPrev v30 => Sum.inl (implode (lit "get_type: Unsupported expression"))

/- HOL4: (∀v0. can_get_type (Old v0) ⇔ F) ∧ (∀v1. can_get_type (OldHeap v1) ⇔ F) ∧ (∀v2. can_get_type (Prev v2) ⇔ F) ∧
  (∀v3. can_get_type (PrevHeap v3) ⇔ F) ∧ (∀v4. can_get_type (SetPrev v4) ⇔ F) ∧
  (∀v5 v6. can_get_type (FunCall v5 v6) ⇔ F) ∧ (∀v7 v8. can_get_type (Forall v7 v8) ⇔ F) ∧
  (∀v9 v10. can_get_type (Let v9 v10) ⇔ F) ∧ (∀v11 v12. can_get_type (ForallHeap v11 v12) ⇔ F) ∧
  (∀v13. can_get_type (Lit v13) ⇔ T) ∧ (∀v14. can_get_type (Var v14) ⇔ T) ∧
  (∀tst thn els. can_get_type (If tst thn els) ⇔ can_get_type tst ∧ can_get_type thn ∧ can_get_type els) ∧
  (∀v15 e. can_get_type (UnOp v15 e) ⇔ can_get_type e) ∧
  (∀v16 e₀ e₁. can_get_type (BinOp v16 e₀ e₁) ⇔ can_get_type e₀ ∧ can_get_type e₁) ∧
  (∀arr. can_get_type (ArrLen arr) ⇔ can_get_type arr) ∧
  ∀arr idx. can_get_type (ArrSel arr idx) ⇔ can_get_type arr ∧ can_get_type idx -/
def can_get_type : exp → Prop
  | exp.Old v0 => False
  | exp.OldHeap v1 => False
  | exp.Prev v2 => False
  | exp.PrevHeap v3 => False
  | exp.SetPrev v4 => False
  | exp.FunCall v5 v6 => False
  | exp.Forall v7 v8 => False
  | exp.Let v9 v10 => False
  | exp.ForallHeap v11 v12 => False
  | exp.Lit v13 => True
  | exp.Var v14 => True
  | exp.Exp_If tst thn els => can_get_type tst ∧ can_get_type thn ∧ can_get_type els
  | exp.UnOp v15 e => can_get_type e
  | exp.BinOp v16 e₀ e₁ => can_get_type e₀ ∧ can_get_type e₁
  | exp.ArrLen arr => can_get_type arr
  | exp.ArrSel arr idx => can_get_type arr ∧ can_get_type idx

/- HOL4: ∀ls es. get_types ls es = result_mmap (get_type ls) es -/
def get_types (ls : List (mlstring × type)) (es : List exp) : mlstring ⊕ List type :=
  result_mmap (get_type ls) es

/- HOL4: (∀v0. get_vars_exp (Lit v0) = []) ∧ (∀v. get_vars_exp (Var v) = [v]) ∧
  (∀thn grd els. get_vars_exp (If grd thn els) = get_vars_exp grd ++ get_vars_exp thn ++ get_vars_exp els) ∧
  (∀v1 e. get_vars_exp (UnOp v1 e) = get_vars_exp e) ∧
  (∀v2 e₁ e₀. get_vars_exp (BinOp v2 e₀ e₁) = get_vars_exp e₀ ++ get_vars_exp e₁) ∧
  (∀arr. get_vars_exp (ArrLen arr) = get_vars_exp arr) ∧
  (∀idx arr. get_vars_exp (ArrSel arr idx) = get_vars_exp arr ++ get_vars_exp idx) ∧
  (∀v3 args. get_vars_exp (FunCall v3 args) = FLAT (MAP get_vars_exp args)) ∧
  (∀v4 e. get_vars_exp (Forall v4 e) = get_vars_exp e) ∧ (∀e. get_vars_exp (Old e) = get_vars_exp e) ∧
  (∀e. get_vars_exp (OldHeap e) = get_vars_exp e) ∧ (∀e. get_vars_exp (Prev e) = get_vars_exp e) ∧
  (∀e. get_vars_exp (PrevHeap e) = get_vars_exp e) ∧ (∀e. get_vars_exp (SetPrev e) = get_vars_exp e) ∧
  (∀body binds. get_vars_exp (Let binds body) = FLAT (MAP get_vars_exp (MAP SND binds)) ++ get_vars_exp body) ∧
  ∀term mods. get_vars_exp (ForallHeap mods term) = FLAT (MAP get_vars_exp mods) ++ get_vars_exp term -/
@[wf_preprocess ↓] theorem Aux.map_map_snd {α β γ : Type} (f : β → γ) (l : List (α × β)) :
    MAP f (MAP Prod.snd l) = List.map (fun p => f p.2) l := by simp [MAP]
def get_vars_exp : exp → List mlstring
  | exp.Lit v0 => []
  | exp.Var v => [v]
  | exp.Exp_If grd thn els => APPEND (APPEND (get_vars_exp grd) (get_vars_exp thn)) (get_vars_exp els)
  | exp.UnOp v1 e => get_vars_exp e
  | exp.BinOp v2 e₀ e₁ => APPEND (get_vars_exp e₀) (get_vars_exp e₁)
  | exp.ArrLen arr => get_vars_exp arr
  | exp.ArrSel arr idx => APPEND (get_vars_exp arr) (get_vars_exp idx)
  | exp.FunCall v3 args => FLAT (MAP get_vars_exp args)
  | exp.Forall v4 e => get_vars_exp e
  | exp.Old e => get_vars_exp e
  | exp.OldHeap e => get_vars_exp e
  | exp.Prev e => get_vars_exp e
  | exp.PrevHeap e => get_vars_exp e
  | exp.SetPrev e => get_vars_exp e
  | exp.Let binds body => APPEND (FLAT (MAP get_vars_exp (MAP Prod.snd binds))) (get_vars_exp body)
  | exp.ForallHeap mods term => APPEND (FLAT (MAP get_vars_exp mods)) (get_vars_exp term)
  termination_by x => sizeOf x
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (have h1 := mem_sizeOf_pair (by assumption); simp_wf; omega)

/- HOL4: (∀v. get_vars_lhs_exp (VarLhs v) = [v]) ∧
  ∀arr idx. get_vars_lhs_exp (ArrSelLhs arr idx) = get_vars_exp arr ++ get_vars_exp idx -/
def get_vars_lhs_exp : lhs_exp → List mlstring
  | lhs_exp.VarLhs v => [v]
  | lhs_exp.ArrSelLhs arr idx => APPEND (get_vars_exp arr) (get_vars_exp idx)

/- HOL4: (∀e. get_vars_rhs_exp (ExpRhs e) = get_vars_exp e) ∧
  ∀len init v0. get_vars_rhs_exp (ArrAlloc len init v0) = get_vars_exp len ++ get_vars_exp init -/
def get_vars_rhs_exp : rhs_exp → List mlstring
  | rhs_exp.ExpRhs e => get_vars_exp e
  | rhs_exp.ArrAlloc len init v0 => APPEND (get_vars_exp len) (get_vars_exp init)

/- HOL4: get_vars_stmt Skip = [] ∧ (∀e. get_vars_stmt (Assert e) = get_vars_exp e) ∧
  (∀stmt₁ stmt₂. get_vars_stmt (Then stmt₁ stmt₂) = get_vars_stmt stmt₁ ++ get_vars_stmt stmt₂) ∧
  (∀grd thn els. get_vars_stmt (If grd thn els) = get_vars_exp grd ++ get_vars_stmt thn ++ get_vars_stmt els) ∧
  (∀v0 scope. get_vars_stmt (Dec v0 scope) = get_vars_stmt scope) ∧
  (∀ass.
     get_vars_stmt (Assign ass) = FLAT (MAP get_vars_lhs_exp (MAP FST ass)) ++ FLAT (MAP get_vars_rhs_exp (MAP SND ass))) ∧
  (∀grd invs decrs mods body.
     get_vars_stmt (While grd invs decrs mods body) =
     get_vars_exp grd ++ FLAT (MAP get_vars_exp invs) ++ FLAT (MAP get_vars_exp decrs) ++
     FLAT (MAP get_vars_exp mods) ++ get_vars_stmt body) ∧ (∀e v1. get_vars_stmt (Print e v1) = get_vars_exp e) ∧
  (∀lhss v2 args.
     get_vars_stmt (MetCall lhss v2 args) = FLAT (MAP get_vars_lhs_exp lhss) ++ FLAT (MAP get_vars_exp args)) ∧
  get_vars_stmt Return = [] -/
def get_vars_stmt : statement → List mlstring
  | statement.Skip => []
  | statement.Assert e => get_vars_exp e
  | statement.Then stmt₁ stmt₂ => APPEND (get_vars_stmt stmt₁) (get_vars_stmt stmt₂)
  | statement.If grd thn els => APPEND (APPEND (get_vars_exp grd) (get_vars_stmt thn)) (get_vars_stmt els)
  | statement.Dec v0 scope => get_vars_stmt scope
  | statement.Assign ass =>
    APPEND (FLAT (MAP get_vars_lhs_exp (MAP Prod.fst ass))) (FLAT (MAP get_vars_rhs_exp (MAP Prod.snd ass)))
  | statement.While grd invs decrs mods body =>
    APPEND
      (APPEND (APPEND (APPEND (get_vars_exp grd) (FLAT (MAP get_vars_exp invs))) (FLAT (MAP get_vars_exp decrs)))
        (FLAT (MAP get_vars_exp mods)))
      (get_vars_stmt body)
  | statement.Print e v1 => get_vars_exp e
  | statement.MetCall lhss v2 args =>
    APPEND (FLAT (MAP get_vars_lhs_exp lhss)) (FLAT (MAP get_vars_exp args))
  | statement.Return => []

/- HOL4: (∀v stmt₂ stmt₁. assigned_in (Then stmt₁ stmt₂) v ⇔ assigned_in stmt₁ v ∨ assigned_in stmt₂ v) ∧
  (∀v0 v stmt₂ stmt₁. assigned_in (If v0 stmt₁ stmt₂) v ⇔ assigned_in stmt₁ v ∨ assigned_in stmt₂ v) ∧
  (∀v stmt n_ty. assigned_in (Dec n_ty stmt) v ⇔ if v = FST n_ty then F else assigned_in stmt v) ∧
  (∀v ass. assigned_in (Assign ass) v ⇔ MEM (VarLhs v) (MAP FST ass)) ∧
  (∀v mods invs grd decrs body. assigned_in (While grd invs decrs mods body) v ⇔ assigned_in body v) ∧
  (∀v2 v1 v lhss. assigned_in (MetCall lhss v1 v2) v ⇔ MEM (VarLhs v) lhss) ∧ (∀v. assigned_in Skip v ⇔ F) ∧
  (∀v6 v. assigned_in (Assert v6) v ⇔ F) ∧ (∀v21 v20 v. assigned_in (Print v20 v21) v ⇔ F) ∧
  ∀v. assigned_in Return v ⇔ F -/
def assigned_in : statement → mlstring → Prop
  | statement.Then stmt₁ stmt₂, v => assigned_in stmt₁ v ∨ assigned_in stmt₂ v
  | statement.If v0 stmt₁ stmt₂, v => assigned_in stmt₁ v ∨ assigned_in stmt₂ v
  | statement.Dec n_ty stmt, v => if v = Prod.fst n_ty then False else assigned_in stmt v
  | statement.Assign ass, v => MEM (lhs_exp.VarLhs v) (MAP Prod.fst ass)
  | statement.While grd invs decrs mods body, v => assigned_in body v
  | statement.MetCall lhss v1 v2, v => MEM (lhs_exp.VarLhs v) lhss
  | statement.Skip, v => False
  | statement.Assert v6, v => False
  | statement.Print v20 v21, v => False
  | statement.Return, v => False

/- HOL4: (∀e. Foralls [] e = e) ∧ ∀v vs e. Foralls (v::vs) e = Forall v (Foralls vs e) -/
def Foralls : List (mlstring × type) → exp → exp
  | [], e => e
  | v :: vs, e => exp.Forall v (Foralls vs e)

/- HOL4: lex_lt [] = False ∧
  ∀y x rest.
    lex_lt ((x,y)::rest) = conj [int_le (int_lit 0) x; int_le (int_lit 0) y; If (dfy_eq x y) (lex_lt rest) (int_lt x y)] -/
def lex_lt : List (exp × exp) → exp
  | [] => exp.Lit (dafny_ast.lit.BoolL False)
  | (x, y) :: rest =>
    conj
      [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) x,
        exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) y,
        exp.Exp_If (exp.BinOp bin_op.Eq x y) (lex_lt rest) (exp.BinOp bin_op.Lt x y)]

/- HOL4: ∀xs ys.
    decrease_lt xs ys =
    if LENGTH xs = LENGTH ys then lex_lt (ZIP (xs,ys)) else if LENGTH xs < LENGTH ys then True else False -/
def decrease_lt (xs : List exp) (ys : List exp) : exp :=
  if LENGTH xs = LENGTH ys then lex_lt (ZIP (xs, ys))
  else if LENGTH xs < LENGTH ys then exp.Lit (dafny_ast.lit.BoolL True) else exp.Lit (dafny_ast.lit.BoolL False)

/- HOL4: ∀now_r now old_r old.
    decreases_check (now_r,now) (old_r,old) =
    if now_r ≠ old_r then if now_r < old_r then [] else [False] else [decrease_lt now old] -/
def decreases_check : Nat × List exp → Nat × List exp → List exp
  | (now_r, now), (old_r, old) =>
    if ¬now_r = old_r then if now_r < old_r then [] else [exp.Lit (dafny_ast.lit.BoolL False)] else [decrease_lt now old]

/- HOL4: ∀x es. wrap_old (x,es) = (x,MAP Old es) -/
def wrap_old {α : Type} : α × List exp → α × List exp
  | (x, es) => (x, MAP exp.Old es)

/- HOL4: (∀n. freevars_aux (Var n) = ({n},∅)) ∧ (∀v0. freevars_aux (Lit v0) = (∅,∅)) ∧
  (∀v1 e. freevars_aux (UnOp v1 e) = freevars_aux e) ∧
  (∀v2 e₁ e₀.
     freevars_aux (BinOp v2 e₀ e₁) = (let (v₀,s₀) = freevars_aux e₀; (v₁,s₁) = freevars_aux e₁ in (v₀ ∪ v₁,s₀ ∪ s₁))) ∧
  (∀e. freevars_aux (Prev e) = (let (v,s) = freevars_aux e in (∅,v ∪ s))) ∧
  (∀e. freevars_aux (PrevHeap e) = freevars_aux e) ∧
  (∀e. freevars_aux (SetPrev e) = (let (v,s) = freevars_aux e in (v ∪ s,∅))) ∧
  (∀e. freevars_aux (Old e) = freevars_aux e) ∧ (∀e. freevars_aux (OldHeap e) = freevars_aux e) ∧
  (∀grd e₁ e₀.
     freevars_aux (If grd e₀ e₁) =
     (let
        (vg,sg) = freevars_aux grd;
        (v₀,s₀) = freevars_aux e₀;
        (v₁,s₁) = freevars_aux e₁
      in
        (vg ∪ v₀ ∪ v₁,sg ∪ s₀ ∪ s₁))) ∧ (∀e. freevars_aux (ArrLen e) = freevars_aux e) ∧
  (∀e₁ e₀. freevars_aux (ArrSel e₀ e₁) = (let (v₀,s₀) = freevars_aux e₀; (v₁,s₁) = freevars_aux e₁ in (v₀ ∪ v₁,s₀ ∪ s₁))) ∧
  (∀v3 es.
     freevars_aux (FunCall v3 es) =
     (let vs = MAP freevars_aux es in (BIGUNION (set (MAP FST vs)),BIGUNION (set (MAP SND vs))))) ∧
  (∀vn v4 e. freevars_aux (Forall (vn,v4) e) = (let (v,s) = freevars_aux e in (v DELETE vn,s))) ∧
  (∀body binds.
     freevars_aux (Let binds body) =
     (let
        vs = MAP freevars_aux (MAP SND binds);
        v₀ = BIGUNION (set (MAP FST vs));
        s₀ = BIGUNION (set (MAP SND vs));
        (v₁,s₁) = freevars_aux body
      in
        (v₀ ∪ (v₁ DIFF set (MAP FST binds)),s₀ ∪ s₁))) ∧
  ∀mods e.
    freevars_aux (ForallHeap mods e) =
    (let
       vs = MAP freevars_aux mods;
       v₀ = BIGUNION (set (MAP FST vs));
       s₀ = BIGUNION (set (MAP SND vs));
       (v₁,s₁) = freevars_aux e
     in
       (v₀ ∪ v₁,s₀ ∪ s₁)) -/
def freevars_aux : exp → (mlstring → Prop) × (mlstring → Prop)
  | exp.Var n => (INSERT n EMPTY, EMPTY)
  | exp.Lit v0 => (EMPTY, EMPTY)
  | exp.UnOp v1 e => freevars_aux e
  | exp.BinOp v2 e₀ e₁ =>
    let (v₀, s₀) := freevars_aux e₀;
    let (v₁, s₁) := freevars_aux e₁;
    (UNION v₀ v₁, UNION s₀ s₁)
  | exp.Prev e =>
    let (v, s) := freevars_aux e;
    (EMPTY, UNION v s)
  | exp.PrevHeap e => freevars_aux e
  | exp.SetPrev e =>
    let (v, s) := freevars_aux e;
    (UNION v s, EMPTY)
  | exp.Old e => freevars_aux e
  | exp.OldHeap e => freevars_aux e
  | exp.Exp_If grd e₀ e₁ =>
    let (vg, sg) := freevars_aux grd;
    let (v₀, s₀) := freevars_aux e₀;
    let (v₁, s₁) := freevars_aux e₁;
    (UNION (UNION vg v₀) v₁, UNION (UNION sg s₀) s₁)
  | exp.ArrLen e => freevars_aux e
  | exp.ArrSel e₀ e₁ =>
    let (v₀, s₀) := freevars_aux e₀;
    let (v₁, s₁) := freevars_aux e₁;
    (UNION v₀ v₁, UNION s₀ s₁)
  | exp.FunCall v3 es =>
    let vs := MAP freevars_aux es;
    (BIGUNION (LIST_TO_SET (MAP Prod.fst vs)), BIGUNION (LIST_TO_SET (MAP Prod.snd vs)))
  | exp.Forall (vn, v4) e =>
    let (v, s) := freevars_aux e;
    (DELETE v vn, s)
  | exp.Let binds body =>
    let vs := MAP freevars_aux (MAP Prod.snd binds);
    let v₀ := (BIGUNION (LIST_TO_SET (MAP Prod.fst vs)) : HOL.set mlstring);
    let s₀ := (BIGUNION (LIST_TO_SET (MAP Prod.snd vs)) : HOL.set mlstring);
    let (v₁, s₁) := freevars_aux body;
    (UNION v₀ (DIFF v₁ (LIST_TO_SET (MAP Prod.fst binds))), UNION s₀ s₁)
  | exp.ForallHeap mods e =>
    let vs := MAP freevars_aux mods;
    let v₀ := (BIGUNION (LIST_TO_SET (MAP Prod.fst vs)) : HOL.set mlstring);
    let s₀ := (BIGUNION (LIST_TO_SET (MAP Prod.snd vs)) : HOL.set mlstring);
    let (v₁, s₁) := freevars_aux e;
    (UNION v₀ v₁, UNION s₀ s₁)
  termination_by x => sizeOf x
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (have h1 := mem_sizeOf_pair (by assumption); simp_wf; omega)

/- HOL4: ∀e. freevars e = FST (freevars_aux e) -/
def freevars (e : exp) : mlstring → Prop := Prod.fst (freevars_aux e)

/- HOL4: (∀v0 b. no_Old b (Old v0) ⇔ F) ∧ (∀e b. no_Old b (OldHeap e) ⇔ if b then no_Old b e else F) ∧
  (∀v1 b. no_Old b (Lit v1) ⇔ T) ∧ (∀v2 b. no_Old b (Var v2) ⇔ T) ∧ (∀e b. no_Old b (Prev e) ⇔ no_Old b e) ∧
  (∀e b. no_Old b (PrevHeap e) ⇔ no_Old b e) ∧ (∀e b. no_Old b (SetPrev e) ⇔ no_Old b e) ∧
  (∀tst thn els b. no_Old b (If tst thn els) ⇔ no_Old b tst ∧ no_Old b thn ∧ no_Old b els) ∧
  (∀v3 e b. no_Old b (UnOp v3 e) ⇔ no_Old b e) ∧ (∀v4 e₁ e₀ b. no_Old b (BinOp v4 e₀ e₁) ⇔ no_Old b e₀ ∧ no_Old b e₁) ∧
  (∀b arr. no_Old b (ArrLen arr) ⇔ no_Old b arr) ∧
  (∀idx b arr. no_Old b (ArrSel arr idx) ⇔ no_Old b arr ∧ no_Old b idx) ∧
  (∀v5 b args. no_Old b (FunCall v5 args) ⇔ EVERY (λe. no_Old b e) args) ∧
  (∀v6 term b. no_Old b (Forall v6 term) ⇔ no_Old b term) ∧
  (∀body binds b. no_Old b (Let binds body) ⇔ EVERY (λe. no_Old b e) (MAP SND binds) ∧ no_Old b body) ∧
  ∀mods e b. no_Old b (ForallHeap mods e) ⇔ EVERY (λe'. no_Old b e') mods ∧ no_Old b e -/
def no_Old : Prop → exp → Prop
  | b, exp.Old v0 => False
  | b, exp.OldHeap e => if b then no_Old b e else False
  | b, exp.Lit v1 => True
  | b, exp.Var v2 => True
  | b, exp.Prev e => no_Old b e
  | b, exp.PrevHeap e => no_Old b e
  | b, exp.SetPrev e => no_Old b e
  | b, exp.Exp_If tst thn els => no_Old b tst ∧ no_Old b thn ∧ no_Old b els
  | b, exp.UnOp v3 e => no_Old b e
  | b, exp.BinOp v4 e₀ e₁ => no_Old b e₀ ∧ no_Old b e₁
  | b, exp.ArrLen arr => no_Old b arr
  | b, exp.ArrSel arr idx => no_Old b arr ∧ no_Old b idx
  | b, exp.FunCall v5 args => EVERY (fun e => no_Old b e) args
  | b, exp.Forall v6 term => no_Old b term
  | b, exp.Let binds body => EVERY (fun e => no_Old b e) (MAP Prod.snd binds) ∧ no_Old b body
  | b, exp.ForallHeap mods e => EVERY (fun e' => no_Old b e') mods ∧ no_Old b e
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀v0 b. no_Prev b (Lit v0) ⇔ T) ∧ (∀v1 b. no_Prev b (Var v1) ⇔ T) ∧ (∀e b. no_Prev b (Prev e) ⇔ F) ∧
  (∀e b. no_Prev b (PrevHeap e) ⇔ F) ∧ (∀e b. no_Prev b (SetPrev e) ⇔ b) ∧ (∀e b. no_Prev b (Old e) ⇔ no_Prev b e) ∧
  (∀e b. no_Prev b (OldHeap e) ⇔ no_Prev b e) ∧
  (∀tst thn els b. no_Prev b (If tst thn els) ⇔ no_Prev b tst ∧ no_Prev b thn ∧ no_Prev b els) ∧
  (∀v2 e b. no_Prev b (UnOp v2 e) ⇔ no_Prev b e) ∧
  (∀v3 e₁ e₀ b. no_Prev b (BinOp v3 e₀ e₁) ⇔ no_Prev b e₀ ∧ no_Prev b e₁) ∧
  (∀b arr. no_Prev b (ArrLen arr) ⇔ no_Prev b arr) ∧
  (∀idx b arr. no_Prev b (ArrSel arr idx) ⇔ no_Prev b arr ∧ no_Prev b idx) ∧
  (∀v4 b args. no_Prev b (FunCall v4 args) ⇔ EVERY (λe. no_Prev b e) args) ∧
  (∀v5 term b. no_Prev b (Forall v5 term) ⇔ no_Prev b term) ∧
  (∀body binds b. no_Prev b (Let binds body) ⇔ EVERY (λe. no_Prev b e) (MAP SND binds) ∧ no_Prev b body) ∧
  ∀mods e b. no_Prev b (ForallHeap mods e) ⇔ EVERY (λe'. no_Prev b e') mods ∧ no_Prev b e -/
def no_Prev : Prop → exp → Prop
  | b, exp.Lit v0 => True
  | b, exp.Var v1 => True
  | b, exp.Prev e => False
  | b, exp.PrevHeap e => False
  | b, exp.SetPrev e => b
  | b, exp.Old e => no_Prev b e
  | b, exp.OldHeap e => no_Prev b e
  | b, exp.Exp_If tst thn els => no_Prev b tst ∧ no_Prev b thn ∧ no_Prev b els
  | b, exp.UnOp v2 e => no_Prev b e
  | b, exp.BinOp v3 e₀ e₁ => no_Prev b e₀ ∧ no_Prev b e₁
  | b, exp.ArrLen arr => no_Prev b arr
  | b, exp.ArrSel arr idx => no_Prev b arr ∧ no_Prev b idx
  | b, exp.FunCall v4 args => EVERY (fun e => no_Prev b e) args
  | b, exp.Forall v5 term => no_Prev b term
  | b, exp.Let binds body => EVERY (fun e => no_Prev b e) (MAP Prod.snd binds) ∧ no_Prev b body
  | b, exp.ForallHeap mods e => EVERY (fun e' => no_Prev b e') mods ∧ no_Prev b e
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀e. replace_OldHeap (OldHeap e) = PrevHeap (replace_OldHeap e)) ∧
  (∀e. replace_OldHeap (Old e) = Old (replace_OldHeap e)) ∧ (∀l. replace_OldHeap (Lit l) = Lit l) ∧
  (∀v. replace_OldHeap (Var v) = Var v) ∧ (∀e. replace_OldHeap (Prev e) = replace_OldHeap e) ∧
  (∀e. replace_OldHeap (PrevHeap e) = replace_OldHeap e) ∧ (∀e. replace_OldHeap (SetPrev e) = replace_OldHeap e) ∧
  (∀tst thn els. replace_OldHeap (If tst thn els) = If (replace_OldHeap tst) (replace_OldHeap thn) (replace_OldHeap els)) ∧
  (∀u e. replace_OldHeap (UnOp u e) = UnOp u (replace_OldHeap e)) ∧
  (∀e₁ e₀ b. replace_OldHeap (BinOp b e₀ e₁) = BinOp b (replace_OldHeap e₀) (replace_OldHeap e₁)) ∧
  (∀arr. replace_OldHeap (ArrLen arr) = ArrLen (replace_OldHeap arr)) ∧
  (∀idx arr. replace_OldHeap (ArrSel arr idx) = ArrSel (replace_OldHeap arr) (replace_OldHeap idx)) ∧
  (∀f args. replace_OldHeap (FunCall f args) = FunCall f (MAP replace_OldHeap args)) ∧
  (∀v term. replace_OldHeap (Forall v term) = Forall v (replace_OldHeap term)) ∧
  (∀body binds.
     replace_OldHeap (Let binds body) = Let (MAP (λ(v,e). (v,replace_OldHeap e)) binds) (replace_OldHeap body)) ∧
  ∀mods e. replace_OldHeap (ForallHeap mods e) = ForallHeap (MAP replace_OldHeap mods) (replace_OldHeap e) -/
def replace_OldHeap : exp → exp
  | exp.OldHeap e => exp.PrevHeap (replace_OldHeap e)
  | exp.Old e => exp.Old (replace_OldHeap e)
  | exp.Lit l => exp.Lit l
  | exp.Var v => exp.Var v
  | exp.Prev e => replace_OldHeap e
  | exp.PrevHeap e => replace_OldHeap e
  | exp.SetPrev e => replace_OldHeap e
  | exp.Exp_If tst thn els => exp.Exp_If (replace_OldHeap tst) (replace_OldHeap thn) (replace_OldHeap els)
  | exp.UnOp u e => exp.UnOp u (replace_OldHeap e)
  | exp.BinOp b e₀ e₁ => exp.BinOp b (replace_OldHeap e₀) (replace_OldHeap e₁)
  | exp.ArrLen arr => exp.ArrLen (replace_OldHeap arr)
  | exp.ArrSel arr idx => exp.ArrSel (replace_OldHeap arr) (replace_OldHeap idx)
  | exp.FunCall f args => exp.FunCall f (MAP replace_OldHeap args)
  | exp.Forall v term => exp.Forall v (replace_OldHeap term)
  | exp.Let binds body =>
    exp.Let
      (MAP
        (fun x =>
          match hx : x with
          | (v, e) => (v, replace_OldHeap e))
        binds)
      (replace_OldHeap body)
  | exp.ForallHeap mods e => exp.ForallHeap (MAP replace_OldHeap mods) (replace_OldHeap e)
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀v e. dec_assum v e = dfy_eq (Var v) e -/
def dec_assum (v : mlstring) (e : exp) : exp := exp.BinOp bin_op.Eq (exp.Var v) e

/- HOL4: dest_Var (Var var) = INR var ∧ dest_Var (Lit v) = INL «dest_Var: Not Var» ∧
  dest_Var (If v2 v3 v4) = INL «dest_Var: Not Var» ∧ dest_Var (UnOp v5 v6) = INL «dest_Var: Not Var» ∧
  dest_Var (BinOp v7 v8 v9) = INL «dest_Var: Not Var» ∧ dest_Var (ArrLen v10) = INL «dest_Var: Not Var» ∧
  dest_Var (ArrSel v11 v12) = INL «dest_Var: Not Var» ∧ dest_Var (FunCall v13 v14) = INL «dest_Var: Not Var» ∧
  dest_Var (Forall v15 v16) = INL «dest_Var: Not Var» ∧ dest_Var (Old v17) = INL «dest_Var: Not Var» ∧
  dest_Var (OldHeap v18) = INL «dest_Var: Not Var» ∧ dest_Var (Let v19 v20) = INL «dest_Var: Not Var» ∧
  dest_Var (ForallHeap v21 v22) = INL «dest_Var: Not Var» ∧ dest_Var (Prev v23) = INL «dest_Var: Not Var» ∧
  dest_Var (PrevHeap v24) = INL «dest_Var: Not Var» ∧ dest_Var (SetPrev v25) = INL «dest_Var: Not Var» -/
def dest_Var : exp → mlstring ⊕ mlstring
  | exp.Var var => Sum.inr var
  | exp.Lit v => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.Exp_If v2 v3 v4 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.UnOp v5 v6 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.BinOp v7 v8 v9 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.ArrLen v10 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.ArrSel v11 v12 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.FunCall v13 v14 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.Forall v15 v16 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.Old v17 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.OldHeap v18 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.Let v19 v20 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.ForallHeap v21 v22 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.Prev v23 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.PrevHeap v24 => Sum.inl (implode (lit "dest_Var: Not Var"))
  | exp.SetPrev v25 => Sum.inl (implode (lit "dest_Var: Not Var"))

/- HOL4: ∀ls. dest_Vars ls = result_mmap dest_Var ls -/
def dest_Vars (ls : List exp) : mlstring ⊕ List mlstring := result_mmap dest_Var ls

/- HOL4: (∀e. no_ticks (Old e) ⇔ no_ticks e) ∧ (∀e. no_ticks (OldHeap e) ⇔ no_ticks e) ∧ (∀v0. no_ticks (Lit v0) ⇔ T) ∧
  (∀v1. no_ticks (Var v1) ⇔ T) ∧ (∀e. no_ticks (Prev e) ⇔ no_ticks e) ∧ (∀e. no_ticks (PrevHeap e) ⇔ no_ticks e) ∧
  (∀e. no_ticks (SetPrev e) ⇔ no_ticks e) ∧
  (∀tst thn els. no_ticks (If tst thn els) ⇔ no_ticks tst ∧ no_ticks thn ∧ no_ticks els) ∧
  (∀v2 e. no_ticks (UnOp v2 e) ⇔ no_ticks e) ∧ (∀v3 e₁ e₀. no_ticks (BinOp v3 e₀ e₁) ⇔ no_ticks e₀ ∧ no_ticks e₁) ∧
  (∀arr. no_ticks (ArrLen arr) ⇔ no_ticks arr) ∧ (∀idx arr. no_ticks (ArrSel arr idx) ⇔ no_ticks arr ∧ no_ticks idx) ∧
  (∀v4 args. no_ticks (FunCall v4 args) ⇔ F) ∧ (∀v5 term. no_ticks (Forall v5 term) ⇔ no_ticks term) ∧
  (∀body binds. no_ticks (Let binds body) ⇔ F) ∧
  ∀mods e. no_ticks (ForallHeap mods e) ⇔ EVERY (λe'. no_ticks e') mods ∧ no_ticks e -/
def no_ticks : exp → Prop
  | exp.Old e => no_ticks e
  | exp.OldHeap e => no_ticks e
  | exp.Lit v0 => True
  | exp.Var v1 => True
  | exp.Prev e => no_ticks e
  | exp.PrevHeap e => no_ticks e
  | exp.SetPrev e => no_ticks e
  | exp.Exp_If tst thn els => no_ticks tst ∧ no_ticks thn ∧ no_ticks els
  | exp.UnOp v2 e => no_ticks e
  | exp.BinOp v3 e₀ e₁ => no_ticks e₀ ∧ no_ticks e₁
  | exp.ArrLen arr => no_ticks arr
  | exp.ArrSel arr idx => no_ticks arr ∧ no_ticks idx
  | exp.FunCall v4 args => False
  | exp.Forall v5 term => no_ticks term
  | exp.Let binds body => False
  | exp.ForallHeap mods e => EVERY (fun e' => no_ticks e') mods ∧ no_ticks e

/- HOL4: (∀vs v. wrap_Old vs (Var v) = if v ∈ vs then Old (Var v) else Var v) ∧ (∀v0 l. wrap_Old v0 (Lit l) = Lit l) ∧
  (∀vs thn grd els. wrap_Old vs (If grd thn els) = If (wrap_Old vs grd) (wrap_Old vs thn) (wrap_Old vs els)) ∧
  (∀vs uop e. wrap_Old vs (UnOp uop e) = UnOp uop (wrap_Old vs e)) ∧
  (∀vs e₁ e₀ bop. wrap_Old vs (BinOp bop e₀ e₁) = BinOp bop (wrap_Old vs e₀) (wrap_Old vs e₁)) ∧
  (∀vs arr. wrap_Old vs (ArrLen arr) = ArrLen (wrap_Old vs arr)) ∧
  (∀vs idx arr. wrap_Old vs (ArrSel arr idx) = ArrSel (wrap_Old vs arr) (wrap_Old vs idx)) ∧
  (∀vs name args. wrap_Old vs (FunCall name args) = FunCall name (MAP (wrap_Old vs) args)) ∧
  (∀vt vs vn term. wrap_Old vs (Forall (vn,vt) term) = Forall (vn,vt) (wrap_Old (vs DELETE vn) term)) ∧
  (∀vs e. wrap_Old vs (Old e) = Old (wrap_Old vs e)) ∧ (∀vs e. wrap_Old vs (OldHeap e) = OldHeap (wrap_Old vs e)) ∧
  (∀vs e. wrap_Old vs (Prev e) = Prev e) ∧ (∀vs e. wrap_Old vs (PrevHeap e) = PrevHeap e) ∧
  (∀vs e. wrap_Old vs (SetPrev e) = SetPrev e) ∧
  (∀vs body binds.
     wrap_Old vs (Let binds body) =
     Let (MAP (λ(n,e). (n,wrap_Old vs e)) binds) (wrap_Old (vs DIFF set (MAP FST binds)) body)) ∧
  ∀vs term mods. wrap_Old vs (ForallHeap mods term) = ForallHeap (MAP (wrap_Old vs) mods) (wrap_Old vs term) -/
def wrap_Old : (mlstring → Prop) → exp → exp
  | vs, exp.Var v => if IN v vs then exp.Old (exp.Var v) else exp.Var v
  | v0, exp.Lit l => exp.Lit l
  | vs, exp.Exp_If grd thn els => exp.Exp_If (wrap_Old vs grd) (wrap_Old vs thn) (wrap_Old vs els)
  | vs, exp.UnOp uop e => exp.UnOp uop (wrap_Old vs e)
  | vs, exp.BinOp bop e₀ e₁ => exp.BinOp bop (wrap_Old vs e₀) (wrap_Old vs e₁)
  | vs, exp.ArrLen arr => exp.ArrLen (wrap_Old vs arr)
  | vs, exp.ArrSel arr idx => exp.ArrSel (wrap_Old vs arr) (wrap_Old vs idx)
  | vs, exp.FunCall name args => exp.FunCall name (MAP (wrap_Old vs) args)
  | vs, exp.Forall (vn, vt) term => exp.Forall (vn, vt) (wrap_Old (DELETE vs vn) term)
  | vs, exp.Old e => exp.Old (wrap_Old vs e)
  | vs, exp.OldHeap e => exp.OldHeap (wrap_Old vs e)
  | vs, exp.Prev e => exp.Prev e
  | vs, exp.PrevHeap e => exp.PrevHeap e
  | vs, exp.SetPrev e => exp.SetPrev e
  | vs, exp.Let binds body =>
    exp.Let
      (MAP
        (fun x =>
          match hx : x with
          | (n, e) => (n, wrap_Old vs e))
        binds)
      (wrap_Old (DIFF vs (LIST_TO_SET (MAP Prod.fst binds))) body)
  | vs, exp.ForallHeap mods term => exp.ForallHeap (MAP (wrap_Old vs) mods) (wrap_Old vs term)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: ∀locals s_locals.
    locals_ok locals s_locals ⇔
    (∀n ty. MEM (n,ty) locals ⇒ ∃oval. ALOOKUP s_locals n = SOME oval ∧ ∀val. oval = SOME val ⇒ val ∈ all_values ty) ∧
    ALL_DISTINCT (MAP FST locals) -/
def locals_ok (locals : List (mlstring × type)) (s_locals : List (mlstring × Option value)) : Prop :=
  (∀ (n : mlstring) (ty : type),
      MEM (n, ty) locals →
        ∃ oval, ALOOKUP s_locals n = some oval ∧ ∀ (val : value), oval = some val → IN val (all_values ty)) ∧
    ALL_DISTINCT (MAP Prod.fst locals)

/- HOL4: ∀locals s_locals.
    strict_locals_ok locals s_locals ⇔
    (∀n ty. MEM (n,ty) locals ⇒ ∃val. ALOOKUP s_locals n = SOME (SOME val) ∧ val ∈ all_values ty) ∧
    ALL_DISTINCT (MAP FST locals) -/
def strict_locals_ok (locals : List (mlstring × type)) (s_locals : List (mlstring × Option value)) : Prop :=
  (∀ (n : mlstring) (ty : type),
      MEM (n, ty) locals → ∃ val, ALOOKUP s_locals n = some (some val) ∧ IN val (all_values ty)) ∧
    ALL_DISTINCT (MAP Prod.fst locals)

/- HOL4: ∀vars prop.
    forall vars prop ⇔
    ∀st env.
      strict_locals_ok vars st.locals ∧ st.heap = st.heap_old ∧ st.locals = st.locals_old ∧ state_inv st ⇒
      eval_true st env prop -/
def «forall» (vars : List (mlstring × type)) (prop : exp) : Prop :=
  ∀ (st : state) (env : sem_env),
    strict_locals_ok vars (state.locals st) ∧
        state.heap st = state.heap_old st ∧ state.locals st = state.locals_old st ∧ state_inv st →
      eval_true st env prop

structure met_spec where
  ins : List (mlstring × type)
  reqs : List exp
  ens : List exp
  reads : List exp
  decreases : List exp
  outs : List (mlstring × type)
  mods : List exp
  rank : Nat
  deriving Inhabited

inductive met where
  | Method (_ : mlstring) (_ : met_spec) (_ : statement)
  deriving Inhabited

/- HOL4: (∀decs ls m ens post mods. stmt_wp m post Skip post ens decs mods ls) ∧
  (∀decs ls m ens post e mods. stmt_wp m (e::post) (Assert e) post ens decs mods ls) ∧
  (∀decs ls m ens post e t mods. get_type ls e = INR t ⇒ stmt_wp m (CanEval e::post) (Print e t) post ens decs mods ls) ∧
  (∀decs ls m ens post mods. stmt_wp m ens Return post ens decs mods ls) ∧
  (∀decs ls m s1 s2 pre1 pre2 post ens mods.
     stmt_wp m pre1 s1 pre2 ens decs mods ls ∧ stmt_wp m pre2 s2 post ens decs mods ls ⇒
     stmt_wp m pre1 (Then s1 s2) post ens decs mods ls) ∧
  (∀decs ls m s1 s2 pre1 pre2 post ens g mods.
     stmt_wp m pre1 s1 post ens decs mods ls ∧ stmt_wp m pre2 s2 post ens decs mods ls ⇒
     stmt_wp m [IsBool g; imp g (conj pre1); imp (not g) (conj pre2)] (If g s1 s2) post ens decs mods ls) ∧
  (∀m wp stmt post ens decs n ty ls mods.
     stmt_wp m wp stmt post ens decs mods ((n,ty)::ls) ∧ EVERY (λe. n ∉ freevars e) wp ∧
     EVERY (λe. n ∉ freevars e) post ∧ EVERY (λe. n ∉ freevars e) ens ∧ ¬MEM n (MAP FST ls) ∧ ¬MEM n mods ⇒
     stmt_wp m wp (Dec (n,ty) stmt) post ens decs mods ls) ∧
  (∀decs lhs_tys ls m ret_names exps l post ens rhs_tys mods.
     MAP FST l = MAP VarLhs ret_names ∧ MAP SND l = MAP ExpRhs exps ∧ ALL_DISTINCT ret_names ∧
     EVERY (λv. ¬MEM v mods) ret_names ∧ LENGTH exps = LENGTH ret_names ∧ set ret_names ⊆ set (MAP FST ls) ∧
     get_types ls exps = INR rhs_tys ∧ get_types ls (MAP Var ret_names) = INR lhs_tys ∧ lhs_tys = rhs_tys ⇒
     stmt_wp m [Let (ZIP (ret_names,exps)) (conj post)] (Assign l) post ens decs mods ls) ∧
  (∀b j j' m arr_v index_e rhs_e el_ty post ens decs mods ls.
     MEM arr_v mods ∧ j ≠ arr_v ∧ j' ≠ j ∧ j' ≠ arr_v ∧ get_type ls index_e = INR IntT ∧
     get_type ls (Var arr_v) = INR (ArrT el_ty) ∧ get_type ls rhs_e = INR el_ty ∧ no_Prev b index_e ∧ no_Prev b rhs_e ∧
     no_Prev b (conj post) ⇒
     stmt_wp m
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
                (conj post)))] (Assign [(ArrSelLhs (Var arr_v) index_e,ExpRhs rhs_e)]) post ens decs mods ls) ∧
  (∀b e j pre2 s2 same_type m arr_v len_e el_e el_ty post ens decs mods ls.
     ¬MEM arr_v mods ∧ e ≠ arr_v ∧ j ≠ e ∧ j ≠ arr_v ∧ get_type ls (Var arr_v) = INR (ArrT el_ty) ∧
     get_type ls len_e = INR IntT ∧ get_type ls el_e = INR el_ty ∧ no_Prev b len_e ∧ no_Prev b el_e ∧
     no_Prev b (conj pre2) ∧ same_type = MAP FST (FILTER (λ(l,ty). MEM l mods ∧ ty = ArrT el_ty) ls) ∧
     stmt_wp m pre2 s2 post ens decs (arr_v::mods) ls ⇒
     stmt_wp m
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
       (Then (Assign [(VarLhs arr_v,ArrAlloc len_e el_e el_ty)]) s2) post ens decs mods ls) ∧
  (∀b body_wp m guard invs ds ms body post ens decs ls ds_vars ls1 loop_cond body_cond mods ms_vars.
     DISJOINT (set ds_vars)
       (set (MAP FST ls ++ FLAT (MAP get_vars_exp ens) ++ get_vars_stmt (While guard invs ds ms body))) ∧
     freevars body_cond ⊆ set (ds_vars ++ MAP FST ls) ∧ assigned_in body ⊆ set (MAP FST ls) ∧
     assigned_in body ∩ set mods = ∅ ∧ set ds_vars ∩ set mods = ∅ ∧ LENGTH ds_vars = LENGTH ds ∧ ALL_DISTINCT ds_vars ∧
     get_type ls guard = INR BoolT ∧ EVERY (λd. get_type ls d = INR IntT) ds ∧ no_Prev b guard ∧
     EVERY (no_Prev b) post ∧ EVERY (no_Prev b) invs ∧ EVERY (no_Prev b) ds ∧ EVERY (no_Prev b) body_wp ∧
     EVERY (no_Prev b) (SND decs) ∧ dest_Vars ms = INR ms_vars ∧ set ms_vars ⊆ set mods ∧
     ls1 = FILTER (λ(v,ty). assigned_in body v) ls ∧
     body_cond = imp (conj (guard::invs ++ MAP2 dec_assum ds_vars ds)) (conj body_wp) ∧
     loop_cond = ForallHeap (MAP Var ms_vars) (Foralls (MAP (λv. (v,IntT)) ds_vars ++ ls) body_cond) ∧
     stmt_wp m body_wp body (invs ++ [CanEval guard] ++ MAP CanEval ds ++ decreases_check (0,ds) (0,MAP Var ds_vars))
       ens decs ms_vars (MAP (λv. (v,IntT)) ds_vars ++ ls) ⇒
     stmt_wp m
       (invs ++ [CanEval guard] ++ MAP CanEval ds ++ MAP (CanEval ∘ Var ∘ FST) ls ++
        [loop_cond; ForallHeap (MAP Var ms_vars) (Foralls ls1 (imp (conj (not guard::invs)) (conj post)))])
       (While guard invs ds ms body) post ens decs mods ls) ∧
  ∀b callee_mod_arg_vars callee_mod_params decs ls m mname mspec mbody args ret_names rets post ens mods.
    Method mname mspec mbody ∈ m ∧ LENGTH mspec.ins = LENGTH args ∧ LENGTH mspec.outs = LENGTH rets ∧
    ALL_DISTINCT (MAP FST mspec.ins ++ MAP FST mspec.outs) ∧ ALL_DISTINCT ret_names ∧
    EVERY (λv. ¬MEM v ret_names) mods ∧ rets = MAP VarLhs ret_names ∧ EVERY (no_Prev b) args ∧
    EVERY (λe. freevars e ⊆ set (MAP FST mspec.ins) ∧ no_Old F e ∧ no_Prev b e) mspec.reqs ∧
    EVERY (λe. freevars e ⊆ set (MAP FST mspec.ins) ∧ no_Old F e ∧ no_Prev b e) mspec.decreases ∧
    EVERY (λe. freevars e ⊆ set (MAP FST mspec.ins ++ MAP FST mspec.outs) ∧ no_Old T e ∧ no_Prev F e) mspec.ens ∧
    EVERY (no_Prev b) post ∧ dest_Vars mspec.mods = INR callee_mod_params ∧
    dest_Vars (MAP SND (FILTER (λ(v,a). MEM v callee_mod_params) (ZIP (MAP FST mspec.ins,args)))) =
    INR callee_mod_arg_vars ∧ set callee_mod_arg_vars ⊆ set mods ∧ set callee_mod_params ⊆ set (MAP FST mspec.ins) ∧
    set ret_names ⊆ set (MAP FST ls) ∧ get_types ls args = INR (MAP SND mspec.ins) ∧
    get_types ls (MAP Var ret_names) = INR (MAP SND mspec.outs) ⇒
    stmt_wp m
      (Let (ZIP (MAP FST mspec.ins,args)) (conj mspec.reqs)::MAP CanEval args ++
       decreases_check (mspec.rank,MAP (Let (ZIP (MAP FST mspec.ins,args))) mspec.decreases) (wrap_old decs) ++
       [SetPrev
          (ForallHeap (MAP Var callee_mod_arg_vars)
             (Foralls (ZIP (ret_names,MAP SND mspec.outs))
                (imp
                   (Let (ZIP (MAP FST mspec.ins ++ MAP FST mspec.outs,MAP Prev args ++ MAP Var ret_names))
                      (conj (MAP replace_OldHeap mspec.ens))) (conj post))))]) (MetCall rets mname args) post ens decs
      mods ls -/
inductive stmt_wp : (met → Prop) →
  List exp → statement → List exp → List exp → Nat × List exp → List mlstring → List (mlstring × type) → Prop where
  | rule1 : ∀ (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (ens post : List exp) (mods : List mlstring),
        stmt_wp m post statement.Skip post ens decs mods ls
  | rule2 : ∀ (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (ens post : List exp) (e : exp)
        (mods : List mlstring), stmt_wp m (e :: post) (statement.Assert e) post ens decs mods ls
  | rule3 : ∀ (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (ens post : List exp) (e : exp) (t : type)
        (mods : List mlstring),
        get_type ls e = Sum.inr t → stmt_wp m (CanEval e :: post) (statement.Print e t) post ens decs mods ls
  | rule4 : ∀ (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (ens post : List exp) (mods : List mlstring),
        stmt_wp m ens statement.Return post ens decs mods ls
  | rule5 : ∀ (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (s1 s2 : statement)
        (pre1 pre2 post ens : List exp) (mods : List mlstring),
        stmt_wp m pre1 s1 pre2 ens decs mods ls →
          stmt_wp m pre2 s2 post ens decs mods ls → stmt_wp m pre1 (statement.Then s1 s2) post ens decs mods ls
  | rule6 : ∀ (decs : Nat × List exp) (ls : List (mlstring × type)) (m : met → Prop) (s1 s2 : statement)
        (pre1 pre2 post ens : List exp) (g : exp) (mods : List mlstring),
        stmt_wp m pre1 s1 post ens decs mods ls →
          stmt_wp m pre2 s2 post ens decs mods ls →
            stmt_wp m
              [IsBool g, exp.BinOp bin_op.Imp g (conj pre1), exp.BinOp bin_op.Imp (exp.UnOp un_op.Not g) (conj pre2)]
              (statement.If g s1 s2) post ens decs mods ls
  | rule7 : ∀ (m : met → Prop) (wp : List exp) (stmt : statement) (post ens : List exp) (decs : Nat × List exp) (n : mlstring)
        (ty : type) (ls : List (mlstring × type)) (mods : List mlstring),
        stmt_wp m wp stmt post ens decs mods ((n, ty) :: ls) →
          EVERY (fun e => ¬IN n (freevars e)) wp →
            EVERY (fun e => ¬IN n (freevars e)) post →
              EVERY (fun e => ¬IN n (freevars e)) ens →
                ¬MEM n (MAP Prod.fst ls) →
                  ¬MEM n mods → stmt_wp m wp (statement.Dec (n, ty) stmt) post ens decs mods ls
  | rule8 : ∀ (decs : Nat × List exp) (lhs_tys : List type) (ls : List (mlstring × type)) (m : met → Prop)
        (ret_names : List mlstring) (exps : List exp) (l : List (lhs_exp × rhs_exp)) (post ens : List exp)
        (rhs_tys : List type) (mods : List mlstring),
        MAP Prod.fst l = MAP lhs_exp.VarLhs ret_names ∧
            MAP Prod.snd l = MAP rhs_exp.ExpRhs exps ∧
              ALL_DISTINCT ret_names ∧
                EVERY (fun v => ¬MEM v mods) ret_names ∧
                  LENGTH exps = LENGTH ret_names ∧
                    SUBSET (LIST_TO_SET ret_names) (LIST_TO_SET (MAP Prod.fst ls)) ∧
                      get_types ls exps = Sum.inr rhs_tys ∧
                        get_types ls (MAP exp.Var ret_names) = Sum.inr lhs_tys ∧ lhs_tys = rhs_tys →
          stmt_wp m [exp.Let (ZIP (ret_names, exps)) (conj post)] (statement.Assign l) post ens decs mods ls
  | rule9 : ∀ (b : Prop) (j j' : mlstring) (m : met → Prop) (arr_v : mlstring) (index_e rhs_e : exp) (el_ty : type)
        (post ens : List exp) (decs : Nat × List exp) (mods : List mlstring) (ls : List (mlstring × type)),
        MEM arr_v mods ∧
            ¬j = arr_v ∧
              ¬j' = j ∧
                ¬j' = arr_v ∧
                  get_type ls index_e = Sum.inr type.IntT ∧
                    get_type ls (exp.Var arr_v) = Sum.inr (type.ArrT el_ty) ∧
                      get_type ls rhs_e = Sum.inr el_ty ∧ no_Prev b index_e ∧ no_Prev b rhs_e ∧ no_Prev b (conj post) →
          stmt_wp m
            [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) index_e,
              exp.BinOp bin_op.Lt index_e (exp.ArrLen (exp.Var arr_v)), CanEval rhs_e, CanEval (exp.Var arr_v),
              exp.SetPrev
                (exp.ForallHeap [exp.Var arr_v]
                  (exp.BinOp bin_op.Imp
                    (conj
                      [exp.BinOp bin_op.Eq (exp.ArrSel (exp.Var arr_v) (exp.Prev index_e)) (exp.Prev rhs_e),
                        exp.Let [(j', exp.Prev index_e)]
                          (exp.Forall (j, type.IntT)
                            (exp.BinOp bin_op.Imp
                              (conj
                                [exp.UnOp un_op.Not (exp.BinOp bin_op.Eq (exp.Var j) (exp.Var j')),
                                  exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) (exp.Var j),
                                  exp.BinOp bin_op.Lt (exp.Var j) (exp.ArrLen (exp.Var arr_v))])
                              (exp.BinOp bin_op.Eq (exp.ArrSel (exp.Var arr_v) (exp.Var j))
                                (exp.PrevHeap (exp.ArrSel (exp.Var arr_v) (exp.Var j))))))])
                    (conj post)))]
            (statement.Assign [(lhs_exp.ArrSelLhs (exp.Var arr_v) index_e, rhs_exp.ExpRhs rhs_e)]) post ens decs mods ls
  | rule10 : ∀ (b : Prop) (e j : mlstring) (pre2 : List exp) (s2 : statement) (same_type : List mlstring) (m : met → Prop)
        (arr_v : mlstring) (len_e el_e : exp) (el_ty : type) (post ens : List exp) (decs : Nat × List exp)
        (mods : List mlstring) (ls : List (mlstring × type)),
        ¬MEM arr_v mods →
          ¬e = arr_v →
            ¬j = e →
              ¬j = arr_v →
                get_type ls (exp.Var arr_v) = Sum.inr (type.ArrT el_ty) →
                  get_type ls len_e = Sum.inr type.IntT →
                    get_type ls el_e = Sum.inr el_ty →
                      no_Prev b len_e →
                        no_Prev b el_e →
                          no_Prev b (conj pre2) →
                            same_type =
                                MAP Prod.fst (FILTER (fun (l, ty) => MEM l mods ∧ ty = type.ArrT el_ty) ls) →
                              stmt_wp m pre2 s2 post ens decs (arr_v :: mods) ls →
                                stmt_wp m
                                  [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0))) len_e, CanEval len_e,
                                    CanEval el_e,
                                    exp.SetPrev
                                      (exp.ForallHeap []
                                        (exp.Forall (arr_v, type.ArrT el_ty)
                                          (exp.BinOp bin_op.Imp
                                            (conj
                                              (APPEND
                                                (MAP
                                                  (fun v =>
                                                    exp.UnOp un_op.Not (exp.BinOp bin_op.Eq (exp.Var arr_v) (exp.Var v)))
                                                  same_type)
                                                [exp.BinOp bin_op.Eq (exp.ArrLen (exp.Var arr_v)) (exp.Prev len_e),
                                                  exp.Let [(e, exp.Prev el_e)]
                                                    (exp.Forall (j, type.IntT)
                                                      (exp.BinOp bin_op.Imp
                                                        (conj
                                                          [exp.BinOp bin_op.Le (exp.Lit (dafny_ast.lit.IntL (int_of_num 0)))
                                                              (exp.Var j),
                                                            exp.BinOp bin_op.Lt (exp.Var j) (exp.ArrLen (exp.Var arr_v))])
                                                        (exp.BinOp bin_op.Eq (exp.ArrSel (exp.Var arr_v) (exp.Var j))
                                                          (exp.Var e))))]))
                                            (conj pre2))))]
                                  (statement.Then
                                    (statement.Assign [(lhs_exp.VarLhs arr_v, rhs_exp.ArrAlloc len_e el_e el_ty)]) s2)
                                  post ens decs mods ls
  | rule11 : ∀ (b : Prop) (body_wp : List exp) (m : met → Prop) (guard : exp) (invs ds ms : List exp) (body : statement)
        (post ens : List exp) (decs : Nat × List exp) (ls : List (mlstring × type)) (ds_vars : List mlstring)
        (ls1 : List (mlstring × type)) (loop_cond body_cond : exp) (mods ms_vars : List mlstring),
        DISJOINT (LIST_TO_SET ds_vars)
            (LIST_TO_SET
              (APPEND (APPEND (MAP Prod.fst ls) (FLAT (MAP get_vars_exp ens)))
                (get_vars_stmt (statement.While guard invs ds ms body)))) →
          SUBSET (freevars body_cond) (LIST_TO_SET (APPEND ds_vars (MAP Prod.fst ls))) →
            SUBSET (assigned_in body) (LIST_TO_SET (MAP Prod.fst ls)) →
              INTER (assigned_in body) (LIST_TO_SET mods) = EMPTY →
                INTER (LIST_TO_SET ds_vars) (LIST_TO_SET mods) = EMPTY →
                  LENGTH ds_vars = LENGTH ds →
                    ALL_DISTINCT ds_vars →
                      get_type ls guard = Sum.inr type.BoolT →
                        EVERY (fun d => get_type ls d = Sum.inr type.IntT) ds →
                          no_Prev b guard →
                            EVERY (no_Prev b) post →
                              EVERY (no_Prev b) invs →
                                EVERY (no_Prev b) ds →
                                  EVERY (no_Prev b) body_wp →
                                    EVERY (no_Prev b) (Prod.snd decs) →
                                      dest_Vars ms = Sum.inr ms_vars →
                                        SUBSET (LIST_TO_SET ms_vars) (LIST_TO_SET mods) →
                                          ls1 = FILTER (fun (v, _) => assigned_in body v) ls →
                                            body_cond =
                                                exp.BinOp bin_op.Imp
                                                  (conj (APPEND (guard :: invs) (MAP2 dec_assum ds_vars ds)))
                                                  (conj body_wp) →
                                              loop_cond =
                                                  exp.ForallHeap (MAP exp.Var ms_vars)
                                                    (Foralls (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls)
                                                      body_cond) →
                                                stmt_wp m body_wp body
                                                    (APPEND (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds))
                                                      (decreases_check (0, ds) (0, MAP exp.Var ds_vars)))
                                                    ens decs ms_vars (APPEND (MAP (fun v => (v, type.IntT)) ds_vars) ls) →
                                                  stmt_wp m
                                                    (APPEND
                                                      (APPEND (APPEND (APPEND invs [CanEval guard]) (MAP CanEval ds))
                                                        (MAP (CanEval ∘ exp.Var ∘ Prod.fst) ls))
                                                      [loop_cond,
                                                        exp.ForallHeap (MAP exp.Var ms_vars)
                                                          (Foralls ls1
                                                            (exp.BinOp bin_op.Imp (conj (exp.UnOp un_op.Not guard :: invs))
                                                              (conj post)))])
                                                    (statement.While guard invs ds ms body) post ens decs mods ls
  | rule12 : ∀ (b : Prop) (callee_mod_arg_vars callee_mod_params : List mlstring) (decs : Nat × List exp)
        (ls : List (mlstring × type)) (m : met → Prop) (mname : mlstring) (mspec : met_spec) (mbody : statement)
        (args : List exp) (ret_names : List mlstring) (rets : List lhs_exp) (post ens : List exp) (mods : List mlstring),
        IN (met.Method mname mspec mbody) m ∧
            LENGTH (met_spec.ins mspec) = LENGTH args ∧
              LENGTH (met_spec.outs mspec) = LENGTH rets ∧
                ALL_DISTINCT
                    (APPEND (MAP Prod.fst (met_spec.ins mspec)) (MAP Prod.fst (met_spec.outs mspec)) : List mlstring) ∧
                  ALL_DISTINCT ret_names ∧
                    EVERY (fun v => ¬MEM v ret_names) mods ∧
                      rets = MAP lhs_exp.VarLhs ret_names ∧
                        EVERY (no_Prev b) args ∧
                          EVERY
                              (fun e =>
                                SUBSET (freevars e) (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec))) ∧
                                  no_Old False e ∧ no_Prev b e)
                              (met_spec.reqs mspec) ∧
                            EVERY
                                (fun e =>
                                  SUBSET (freevars e) (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec))) ∧
                                    no_Old False e ∧ no_Prev b e)
                                (met_spec.decreases mspec) ∧
                              EVERY
                                  (fun e =>
                                    SUBSET (freevars e)
                                        (LIST_TO_SET
                                          (APPEND (MAP Prod.fst (met_spec.ins mspec))
                                            (MAP Prod.fst (met_spec.outs mspec)))) ∧
                                      no_Old True e ∧ no_Prev False e)
                                  (met_spec.ens mspec) ∧
                                EVERY (no_Prev b) post ∧
                                  dest_Vars (met_spec.mods mspec) = Sum.inr callee_mod_params ∧
                                    dest_Vars
                                          (MAP (Prod.snd : mlstring × exp → exp)
                                            (FILTER (fun (v, _) => MEM v callee_mod_params)
                                              (ZIP (MAP Prod.fst (met_spec.ins mspec), args)))) =
                                        Sum.inr callee_mod_arg_vars ∧
                                      SUBSET (LIST_TO_SET callee_mod_arg_vars) (LIST_TO_SET mods) ∧
                                        SUBSET (LIST_TO_SET callee_mod_params)
                                            (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec))) ∧
                                          SUBSET (LIST_TO_SET ret_names) (LIST_TO_SET (MAP Prod.fst ls)) ∧
                                            get_types ls args = Sum.inr (MAP Prod.snd (met_spec.ins mspec)) ∧
                                              get_types ls (MAP exp.Var ret_names) =
                                                Sum.inr (MAP Prod.snd (met_spec.outs mspec)) →
          stmt_wp m
            (APPEND
              (APPEND
                (exp.Let (ZIP (MAP Prod.fst (met_spec.ins mspec), args)) (conj (met_spec.reqs mspec)) :: MAP CanEval args)
                (decreases_check
                  (met_spec.rank mspec,
                    MAP (exp.Let (ZIP (MAP Prod.fst (met_spec.ins mspec), args))) (met_spec.decreases mspec))
                  (wrap_old decs)))
              [exp.SetPrev
                  (exp.ForallHeap (MAP exp.Var callee_mod_arg_vars)
                    (Foralls (ZIP (ret_names, MAP Prod.snd (met_spec.outs mspec)))
                      (exp.BinOp bin_op.Imp
                        (exp.Let
                          (ZIP
                            (APPEND (MAP Prod.fst (met_spec.ins mspec)) (MAP Prod.fst (met_spec.outs mspec)),
                              APPEND (MAP exp.Prev args) (MAP exp.Var ret_names)))
                          (conj (MAP replace_OldHeap (met_spec.ens mspec))))
                        (conj post))))])
            (statement.MetCall rets mname args) post ens decs mods ls

/- HOL4: ∀m. proved_methods m ⇔
      ∀name mspec body.
        Method name mspec body ∈ m ⇒
        ∃wp_pre mod_vars.
          stmt_wp m wp_pre body [False]
            (MAP (wrap_Old (set (MAP FST mspec.ins))) mspec.ens ++ MAP (CanEval ∘ Var ∘ FST) mspec.outs)
            (mspec.rank,mspec.decreases) mod_vars (mspec.ins ++ mspec.outs) ∧ dest_Vars mspec.mods = INR mod_vars ∧
          forall mspec.ins (imp (conj mspec.reqs) (conj wp_pre)) -/
def proved_methods (m : met → Prop) : Prop :=
  ∀ (name : mlstring) (mspec : met_spec) (body : statement),
    IN (met.Method name mspec body) m →
      ∃ wp_pre mod_vars,
        stmt_wp m wp_pre body [exp.Lit (dafny_ast.lit.BoolL False)]
            (APPEND (MAP (wrap_Old (LIST_TO_SET (MAP Prod.fst (met_spec.ins mspec)))) (met_spec.ens mspec))
              (MAP (CanEval ∘ exp.Var ∘ Prod.fst) (met_spec.outs mspec)))
            (met_spec.rank mspec, met_spec.decreases mspec) mod_vars
            (APPEND (met_spec.ins mspec) (met_spec.outs mspec)) ∧
          dest_Vars (met_spec.mods mspec) = Sum.inr mod_vars ∧
            «forall» (met_spec.ins mspec) (exp.BinOp bin_op.Imp (conj (met_spec.reqs mspec)) (conj wp_pre))

/- HOL4: ∀st env. conditions_hold st env = EVERY (eval_true st env) -/
def conditions_hold (st : state) (env : sem_env) : List exp → Prop := EVERY (eval_true st env)

/- HOL4: ∀env m.
    compatible_env env m ⇔
    ∀name mspec body.
      Method name mspec body ∈ m ⇒
      get_member name env.prog =
      SOME (Method name mspec.ins mspec.reqs mspec.ens mspec.reads mspec.decreases mspec.outs mspec.mods body) -/
def compatible_env (env : sem_env) (m : met → Prop) : Prop :=
  ∀ (name : mlstring) (mspec : met_spec) (body : statement),
    IN (met.Method name mspec body) m →
      get_member name (sem_env.prog env) =
        some
          (member_decl.Method name (met_spec.ins mspec) (met_spec.reqs mspec) (met_spec.ens mspec)
            (met_spec.reads mspec) (met_spec.decreases mspec) (met_spec.outs mspec) (met_spec.mods mspec) body)

/- HOL4: (opt_lt (SOME m) (SOME n) ⇔ m < n) ∧ (opt_lt NONE v1 ⇔ F) ∧ (opt_lt (SOME v3) NONE ⇔ F) -/
def opt_lt : Option Nat → Option Nat → Prop
  | some m, some n => m < n
  | none, v1 => False
  | some v3, none => False

/- HOL4: ∀st env e. evaluate_exp_total st env e = some v. eval_exp st env e v -/
def evaluate_exp_total (st : state) (env : sem_env) (e : exp) : Option value :=
  option_some fun v => eval_exp st env e v

/- HOL4: ∀st env e.
    evaluate_exp_num st env e =
    case evaluate_exp_total st env e of
      NONE => NONE
    | SOME (IntV i) => if i < 0 then NONE else SOME (Num i)
    | SOME (BoolV v9) => NONE
    | SOME (StrV v10) => NONE
    | SOME (ArrV v11 v12 v13) => NONE -/
def evaluate_exp_num (st : state) (env : sem_env) (e : exp) : Option Nat :=
  match evaluate_exp_total st env e with
  | none => none
  | some v1 =>
    match v1 with
    | .IntV i => if i < int_of_num 0 then none else some (Num i)
    | _ => none

/- HOL4: ∀st env es. eval_decreases st env es = MAP (evaluate_exp_num st env) es -/
def eval_decreases (st : state) (env : sem_env) (es : List exp) : List (Option Nat) :=
  MAP (evaluate_exp_num st env) es

/- HOL4: ∀st env rank es. eval_measure st env (rank,es) = (rank,eval_decreases st env es) -/
def eval_measure : state → sem_env → Nat × List exp → Nat × List (Option Nat)
  | st, env, (rank, es) => (rank, eval_decreases st env es)

/- HOL4: ∀st env lhs rhs st'.
    assi_value st env lhs rhs st' ⇔
    ∃ck1 ck2. assign_value (st with clock := ck1) env lhs rhs = (st' with clock := ck2,Rcont) -/
def assi_value (st : state) (env : sem_env) (lhs : lhs_exp) (rhs : value) (st' : state) : Prop :=
  ∃ ck1 ck2, assign_value { st with clock := ck1 } env lhs rhs = ({ st' with clock := ck2 }, stmt_result.Rcont)

/- HOL4: ∀locals var. is_initialized locals var ⇔ ∃val. ALOOKUP locals var = SOME (SOME val) -/
def is_initialized {α β : Type} (locals : List (α × Option β)) (var : α) : Prop :=
  ∃ val, ALOOKUP locals var = some (some val)

/- HOL4: (∀seen. locals_rel seen [] [] ⇔ T) ∧
  (∀v₂ v₁ seen rest₂ rest₁ n₂ n₁.
     locals_rel seen ((n₁,v₁)::rest₁) ((n₂,v₂)::rest₂) ⇔
     n₁ = n₂ ∧ locals_rel (n₁ INSERT seen) rest₁ rest₂ ∧ (n₁ ∈ seen ⇒ v₁ = v₂)) ∧
  (∀v11 v10 v0. locals_rel v0 [] (v10::v11) ⇔ F) ∧ ∀v7 v6 v0. locals_rel v0 (v6::v7) [] ⇔ F -/
def locals_rel {α β : Type} : (α → Prop) → List (α × β) → List (α × β) → Prop
  | seen, [], [] => True
  | seen, (n₁, v₁) :: rest₁, (n₂, v₂) :: rest₂ =>
    n₁ = n₂ ∧ locals_rel (INSERT n₁ seen) rest₁ rest₂ ∧ (IN n₁ seen → v₁ = v₂)
  | v0, [], v10 :: v11 => False
  | v0, v6 :: v7, [] => False

/- HOL4: ∀x. IS_SOME_SOME x ⇔ ∃y. x = SOME (SOME y) -/
def IS_SOME_SOME {α : Type} (x : Option (Option α)) : Prop := ∃ y, x = some (some y)

/- HOL4: ∀len loc ty. get_loc (len,loc,ty) = loc -/
def get_loc {α β γ : Type} : β × α × γ → α
  | (len, loc, ty) => loc

/- HOL4: ∀locals var_name len loc ty.
    mod_loc locals var_name (len,loc,ty) ⇔ ALOOKUP locals var_name = SOME (SOME (ArrV len loc ty)) -/
def mod_loc {α : Type} : List (α × Option value) → α → Nat × Nat × type → Prop
  | locals, var_name, (len, loc, ty) => ALOOKUP locals var_name = some (some (value.ArrV len loc ty))

end dafny_wp_calc
