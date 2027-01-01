import CakeML.Prelude.M23Library
import CakeML.Prelude.M16Library
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateDefs
import CakeML.Compiler.Dafny.DafnyFreshen

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_freshenProof
open HOL
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open dafny_freshen (freshen_program)
open dafny_semanticPrimitives (heap_value sem_env state value)
open mlint (num_to_str)
open mlstring (implode isPrefix mlstring strcat)

/- HOL4: (locals_rel [] [] [] ⇔ T) ∧
  (∀tval ts tnum tnam sval ss snam' snam ms.
     locals_rel ((snam,sval)::ss) ((snam',tnum)::ms) ((tnam,tval)::ts) ⇔
     snam = snam' ∧ tnam = «v» ^ toString tnum ∧ sval = tval ∧ locals_rel ss ms ts) ∧
  (∀v15 v14. locals_rel [] (v14::v15) [] ⇔ F) ∧ (∀v11 v10 v1. locals_rel [] v1 (v10::v11) ⇔ F) ∧
  (∀v7 v6 v1. locals_rel (v6::v7) v1 [] ⇔ F) ∧ ∀v7 v6 v19 v18. locals_rel (v6::v7) [] (v18::v19) ⇔ F -/
def locals_rel {α β : Type} : List (α × β) → List (α × Nat) → List (mlstring × β) → Prop
  | [], [], [] => True
  | (snam, sval) :: ss, (snam', tnum) :: ms, (tnam, tval) :: ts =>
    snam = snam' ∧ tnam = strcat (implode (lit "v")) (num_to_str tnum) ∧ sval = tval ∧ locals_rel ss ms ts
  | [], v14 :: v15, [] => False
  | [], v1, v10 :: v11 => False
  | v6 :: v7, v1, [] => False
  | v6 :: v7, [], v18 :: v19 => False

/- HOL4: ∀m cnt. map_inv m cnt ⇔ SORTED $> (MAP SND m) ∧ EVERY (λi. i < cnt) (MAP SND m) -/
def map_inv (m : List (mlstring × Nat)) (cnt : Nat) : Prop :=
  SORTED GT.gt (MAP Prod.snd m) ∧ EVERY (fun i => i < cnt) (MAP Prod.snd m)

/- HOL4: ∀s t m m_old m_prev cnt.
    state_rel s t m m_old m_prev cnt ⇔
    s.clock = t.clock ∧ s.heap = t.heap ∧ s.heap_old = t.heap_old ∧ s.heap_prev = t.heap_prev ∧
    locals_rel s.locals m t.locals ∧ map_inv m cnt ∧ locals_rel s.locals_old m_old t.locals_old ∧ map_inv m_old cnt ∧
    locals_rel s.locals_prev m_prev t.locals_prev ∧ map_inv m_prev cnt -/
def state_rel (s : state) (t : state) (m : List (mlstring × Nat)) (m_old : List (mlstring × Nat)) (m_prev : List (mlstring × Nat)) (cnt : Nat) : Prop :=
  state.clock s = state.clock t ∧
    state.heap s = state.heap t ∧
      state.heap_old s = state.heap_old t ∧
        state.heap_prev s = state.heap_prev t ∧
          locals_rel (state.locals s) m (state.locals t) ∧
            map_inv m cnt ∧
              locals_rel (state.locals_old s) m_old (state.locals_old t) ∧
                map_inv m_old cnt ∧ locals_rel (state.locals_prev s) m_prev (state.locals_prev t) ∧ map_inv m_prev cnt

/- HOL4: ∀env env'. env_rel env env' ⇔ env'.prog = freshen_program env.prog -/
def env_rel (env : sem_env) (env' : sem_env) : Prop := sem_env.prog env' = freshen_program (sem_env.prog env)

/- HOL4: ∀name. is_fresh name ⇔ isPrefix «v» name -/
def is_fresh (name : mlstring) : Prop := isPrefix (implode (lit "v")) name

/- HOL4: (∀v0. is_fresh_exp (Lit v0) ⇔ T) ∧ (∀name. is_fresh_exp (Var name) ⇔ is_fresh name) ∧
  (∀tst thn els. is_fresh_exp (If tst thn els) ⇔ is_fresh_exp tst ∧ is_fresh_exp thn ∧ is_fresh_exp els) ∧
  (∀v1 e. is_fresh_exp (UnOp v1 e) ⇔ is_fresh_exp e) ∧
  (∀v2 e₁ e₀. is_fresh_exp (BinOp v2 e₀ e₁) ⇔ is_fresh_exp e₀ ∧ is_fresh_exp e₁) ∧
  (∀arr. is_fresh_exp (ArrLen arr) ⇔ is_fresh_exp arr) ∧
  (∀idx arr. is_fresh_exp (ArrSel arr idx) ⇔ is_fresh_exp arr ∧ is_fresh_exp idx) ∧
  (∀name es. is_fresh_exp (FunCall name es) ⇔ EVERY (λe. is_fresh_exp e) es) ∧
  (∀v3 term name. is_fresh_exp (Forall (name,v3) term) ⇔ is_fresh name ∧ is_fresh_exp term) ∧
  (∀e. is_fresh_exp (Old e) ⇔ is_fresh_exp e) ∧ (∀e. is_fresh_exp (OldHeap e) ⇔ is_fresh_exp e) ∧
  (∀vars body.
     is_fresh_exp (Let vars body) ⇔
     EVERY (λn. is_fresh n) (MAP FST vars) ∧ EVERY (λe. is_fresh_exp e) (MAP SND vars) ∧ is_fresh_exp body) ∧
  (∀term mods. is_fresh_exp (ForallHeap mods term) ⇔ EVERY (λe. is_fresh_exp e) mods ∧ is_fresh_exp term) ∧
  (∀e. is_fresh_exp (Prev e) ⇔ is_fresh_exp e) ∧ (∀e. is_fresh_exp (PrevHeap e) ⇔ is_fresh_exp e) ∧
  ∀e. is_fresh_exp (SetPrev e) ⇔ is_fresh_exp e -/
def is_fresh_exp : exp → Prop
  | exp.Lit v0 => True
  | exp.Var name => is_fresh name
  | exp.Exp_If tst thn els => is_fresh_exp tst ∧ is_fresh_exp thn ∧ is_fresh_exp els
  | exp.UnOp v1 e => is_fresh_exp e
  | exp.BinOp v2 e₀ e₁ => is_fresh_exp e₀ ∧ is_fresh_exp e₁
  | exp.ArrLen arr => is_fresh_exp arr
  | exp.ArrSel arr idx => is_fresh_exp arr ∧ is_fresh_exp idx
  | exp.FunCall name es => EVERY (fun e => is_fresh_exp e) es
  | exp.Forall (name, v3) term => is_fresh name ∧ is_fresh_exp term
  | exp.Old e => is_fresh_exp e
  | exp.OldHeap e => is_fresh_exp e
  | exp.Let vars body =>
    EVERY (fun n => is_fresh n) (MAP Prod.fst vars) ∧
      EVERY (fun e => is_fresh_exp e) (MAP Prod.snd vars) ∧ is_fresh_exp body
  | exp.ForallHeap mods term => EVERY (fun e => is_fresh_exp e) mods ∧ is_fresh_exp term
  | exp.Prev e => is_fresh_exp e
  | exp.PrevHeap e => is_fresh_exp e
  | exp.SetPrev e => is_fresh_exp e
  termination_by x => sizeOf x
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀name. is_fresh_lhs_exp (VarLhs name) ⇔ is_fresh name) ∧
  ∀arr idx. is_fresh_lhs_exp (ArrSelLhs arr idx) ⇔ is_fresh_exp arr ∧ is_fresh_exp idx -/
def is_fresh_lhs_exp : lhs_exp → Prop
  | lhs_exp.VarLhs name => is_fresh name
  | lhs_exp.ArrSelLhs arr idx => is_fresh_exp arr ∧ is_fresh_exp idx

/- HOL4: (∀e. is_fresh_rhs_exp (ExpRhs e) ⇔ is_fresh_exp e) ∧
  ∀len init_e v0. is_fresh_rhs_exp (ArrAlloc len init_e v0) ⇔ is_fresh_exp len ∧ is_fresh_exp init_e -/
def is_fresh_rhs_exp : rhs_exp → Prop
  | rhs_exp.ExpRhs e => is_fresh_exp e
  | rhs_exp.ArrAlloc len init_e v0 => is_fresh_exp len ∧ is_fresh_exp init_e

/- HOL4: (is_fresh_stmt Skip ⇔ T) ∧ (∀e. is_fresh_stmt (Assert e) ⇔ is_fresh_exp e) ∧
  (∀stmt₁ stmt₀. is_fresh_stmt (Then stmt₀ stmt₁) ⇔ is_fresh_stmt stmt₀ ∧ is_fresh_stmt stmt₁) ∧
  (∀thn els cnd. is_fresh_stmt (If cnd thn els) ⇔ is_fresh_exp cnd ∧ is_fresh_stmt thn ∧ is_fresh_stmt els) ∧
  (∀v0 scope n. is_fresh_stmt (Dec (n,v0) scope) ⇔ is_fresh n ∧ is_fresh_stmt scope) ∧
  (∀ass.
     is_fresh_stmt (Assign ass) ⇔
     EVERY (λlhs. is_fresh_lhs_exp lhs) (MAP FST ass) ∧ EVERY (λrhs. is_fresh_rhs_exp rhs) (MAP SND ass)) ∧
  (∀mods invs grd decrs body.
     is_fresh_stmt (While grd invs decrs mods body) ⇔
     is_fresh_exp grd ∧ EVERY (λe. is_fresh_exp e) invs ∧ EVERY (λe. is_fresh_exp e) decrs ∧
     EVERY (λe. is_fresh_exp e) mods ∧ is_fresh_stmt body) ∧ (∀v1 e. is_fresh_stmt (Print e v1) ⇔ is_fresh_exp e) ∧
  (∀v2 lhss args.
     is_fresh_stmt (MetCall lhss v2 args) ⇔ EVERY (λlhs. is_fresh_lhs_exp lhs) lhss ∧ EVERY (λe. is_fresh_exp e) args) ∧
  (is_fresh_stmt Return ⇔ T) -/
def is_fresh_stmt : statement → Prop
  | statement.Skip => True
  | statement.Assert e => is_fresh_exp e
  | statement.Then stmt₀ stmt₁ => is_fresh_stmt stmt₀ ∧ is_fresh_stmt stmt₁
  | statement.If cnd thn els => is_fresh_exp cnd ∧ is_fresh_stmt thn ∧ is_fresh_stmt els
  | statement.Dec (n, v0) scope => is_fresh n ∧ is_fresh_stmt scope
  | statement.Assign ass =>
    EVERY (fun lhs => is_fresh_lhs_exp lhs) (MAP Prod.fst ass) ∧
      EVERY (fun rhs => is_fresh_rhs_exp rhs) (MAP Prod.snd ass)
  | statement.While grd invs decrs mods body =>
    is_fresh_exp grd ∧
      EVERY (fun e => is_fresh_exp e) invs ∧
        EVERY (fun e => is_fresh_exp e) decrs ∧ EVERY (fun e => is_fresh_exp e) mods ∧ is_fresh_stmt body
  | statement.Print e v1 => is_fresh_exp e
  | statement.MetCall lhss v2 args =>
    EVERY (fun lhs => is_fresh_lhs_exp lhs) lhss ∧ EVERY (fun e => is_fresh_exp e) args
  | statement.Return => True

/- HOL4: (∀v0 ins reqs ens rds decrs outs mods body.
     is_fresh_member (Method v0 ins reqs ens rds decrs outs mods body) ⇔
     EVERY (λn. is_fresh n) (MAP FST ins) ∧ EVERY (λe. is_fresh_exp e) reqs ∧ EVERY (λe. is_fresh_exp e) ens ∧
     EVERY (λe. is_fresh_exp e) rds ∧ EVERY (λe. is_fresh_exp e) decrs ∧ EVERY (λn. is_fresh n) (MAP FST outs) ∧
     is_fresh_stmt body) ∧
  ∀v1 ins v2 reqs rds decrs body.
    is_fresh_member (Function v1 ins v2 reqs rds decrs body) ⇔
    EVERY (λn. is_fresh n) (MAP FST ins) ∧ EVERY (λe. is_fresh_exp e) reqs ∧ EVERY (λe. is_fresh_exp e) rds ∧
    EVERY (λe. is_fresh_exp e) decrs ∧ is_fresh_exp body -/
def is_fresh_member : member_decl → Prop
  | member_decl.Method v0 ins reqs ens rds decrs outs mods body =>
    EVERY (fun n => is_fresh n) (MAP Prod.fst ins) ∧
      EVERY (fun e => is_fresh_exp e) reqs ∧
        EVERY (fun e => is_fresh_exp e) ens ∧
          EVERY (fun e => is_fresh_exp e) rds ∧
            EVERY (fun e => is_fresh_exp e) decrs ∧ EVERY (fun n => is_fresh n) (MAP Prod.fst outs) ∧ is_fresh_stmt body
  | member_decl.Function v1 ins v2 reqs rds decrs body =>
    EVERY (fun n => is_fresh n) (MAP Prod.fst ins) ∧
      EVERY (fun e => is_fresh_exp e) reqs ∧
        EVERY (fun e => is_fresh_exp e) rds ∧ EVERY (fun e => is_fresh_exp e) decrs ∧ is_fresh_exp body

/- HOL4: (∀v0 t scope n. no_shadow t (Dec (n,v0) scope) ⇔ n ∉ t ∧ no_shadow (n INSERT t) scope) ∧
  (∀t stmt₂ stmt₁. no_shadow t (Then stmt₁ stmt₂) ⇔ no_shadow t stmt₁ ∧ no_shadow t stmt₂) ∧
  (∀v1 thn t els. no_shadow t (If v1 thn els) ⇔ no_shadow t thn ∧ no_shadow t els) ∧
  (∀v5 v4 v3 v2 t body. no_shadow t (While v2 v3 v4 v5 body) ⇔ no_shadow t body) ∧ (∀v6. no_shadow v6 Skip ⇔ T) ∧
  (∀v9 v6. no_shadow v6 (Assert v9) ⇔ T) ∧ (∀v6 v17. no_shadow v6 (Assign v17) ⇔ T) ∧
  (∀v6 v24 v23. no_shadow v6 (Print v23 v24) ⇔ T) ∧ (∀v6 v27 v26 v25. no_shadow v6 (MetCall v25 v26 v27) ⇔ T) ∧
  ∀v6. no_shadow v6 Return ⇔ T -/
def no_shadow : (mlstring → Prop) → statement → Prop
  | t, statement.Dec (n, v0) scope => ¬IN n t ∧ no_shadow (INSERT n t) scope
  | t, statement.Then stmt₁ stmt₂ => no_shadow t stmt₁ ∧ no_shadow t stmt₂
  | t, statement.If v1 thn els => no_shadow t thn ∧ no_shadow t els
  | t, statement.While v2 v3 v4 v5 body => no_shadow t body
  | v6, statement.Skip => True
  | v6, statement.Assert v9 => True
  | v6, statement.Assign v17 => True
  | v6, statement.Print v23 v24 => True
  | v6, statement.MetCall v25 v26 v27 => True
  | v6, statement.Return => True

/- HOL4: (no_shadow_method (Method v0 ins v1 v2 v3 v4 out v5 body) ⇔ no_shadow (set (MAP FST ins ++ MAP FST out)) body) ∧
  (no_shadow_method (Function v15 v16 v17 v18 v19 v20 v21) ⇔ T) -/
def no_shadow_method : member_decl → Prop
  | member_decl.Method v0 ins v1 v2 v3 v4 out v5 body =>
    no_shadow (LIST_TO_SET (APPEND (MAP Prod.fst ins) (MAP Prod.fst out))) body
  | member_decl.Function v15 v16 v17 v18 v19 v20 v21 => True

end dafny_freshenProof
