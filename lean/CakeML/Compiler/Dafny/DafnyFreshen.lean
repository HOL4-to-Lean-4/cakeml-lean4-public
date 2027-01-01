import CakeML.Prelude.M23Library
import CakeML.Prelude.M16Library
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlint

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_freshen
open HOL
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open mlint (num_to_str)
open mlstring (implode mlstring strcat)

/- HOL4: ∀m old. lookup m old = case ALOOKUP m old of NONE => «v» | SOME cnt => «v» ^ toString cnt -/
def lookup {α : Type} (m : List (α × Nat)) (old : α) : mlstring :=
  match ALOOKUP m old with
  | none => implode (lit "v")
  | some cnt => strcat (implode (lit "v")) (num_to_str cnt)

/- HOL4: ∀m cnt old. add_fresh m cnt old = (cnt + 1,(old,cnt)::m) -/
def add_fresh {α : Type} (m : List (α × Nat)) (cnt : Nat) (old : α) : Nat × List (α × Nat) :=
  (cnt + 1, (old, cnt) :: m)

/- HOL4: (∀m cnt. map_add_fresh m cnt [] = (cnt,m)) ∧
  ∀m cnt n ns. map_add_fresh m cnt (n::ns) = (let (cnt,m) = add_fresh m cnt n in map_add_fresh m cnt ns) -/
def map_add_fresh : List (mlstring × Nat) → Nat → List mlstring → Nat × List (mlstring × Nat)
  | m, cnt, [] => (cnt, m)
  | m, cnt, n :: ns =>
    let (cnt, m) := add_fresh m cnt n;
    map_add_fresh m cnt ns

/- HOL4: (∀m_prev m_old m l cnt. freshen_exp m m_old m_prev cnt (Lit l) = (cnt,Lit l)) ∧
  (∀old m_prev m_old m cnt. freshen_exp m m_old m_prev cnt (Var old) = (cnt,Var (lookup m old))) ∧
  (∀tst thn m_prev m_old m els cnt.
     freshen_exp m m_old m_prev cnt (If tst thn els) =
     (let
        (cnt',tst') = freshen_exp m m_old m_prev cnt tst;
        (cnt'',thn') = freshen_exp m m_old m_prev cnt' thn;
        (cnt'³',els') = freshen_exp m m_old m_prev cnt'' els
      in
        (cnt'³',If tst' thn' els'))) ∧
  (∀uop m_prev m_old m e cnt.
     freshen_exp m m_old m_prev cnt (UnOp uop e) =
     (let (cnt',e') = freshen_exp m m_old m_prev cnt e in (cnt',UnOp uop e'))) ∧
  (∀m_prev m_old m e₂ e₁ cnt bop.
     freshen_exp m m_old m_prev cnt (BinOp bop e₁ e₂) =
     (let
        (cnt',e₁') = freshen_exp m m_old m_prev cnt e₁;
        (cnt'',e₂') = freshen_exp m m_old m_prev cnt' e₂
      in
        (cnt'',BinOp bop e₁' e₂'))) ∧
  (∀m_prev m_old m cnt arr.
     freshen_exp m m_old m_prev cnt (ArrLen arr) =
     (let (cnt',arr') = freshen_exp m m_old m_prev cnt arr in (cnt',ArrLen arr'))) ∧
  (∀m_prev m_old m idx cnt arr.
     freshen_exp m m_old m_prev cnt (ArrSel arr idx) =
     (let
        (cnt',arr') = freshen_exp m m_old m_prev cnt arr;
        (cnt'',idx') = freshen_exp m m_old m_prev cnt' idx
      in
        (cnt'',ArrSel arr' idx'))) ∧
  (∀n m_prev m_old m cnt args.
     freshen_exp m m_old m_prev cnt (FunCall n args) =
     (let (cnt',args') = freshen_exps m m_old m_prev cnt args in (cnt',FunCall n args'))) ∧
  (∀vt old m_prev m_old m e cnt.
     freshen_exp m m_old m_prev cnt (Forall (old,vt) e) =
     (let
        (cnt',m') = add_fresh m cnt old;
        (cnt'',e') = freshen_exp m' m_old m_prev cnt' e
      in
        (cnt'',Forall (lookup m' old,vt) e'))) ∧
  (∀m_prev m_old m e cnt.
     freshen_exp m m_old m_prev cnt (Old e) = (let (cnt',e') = freshen_exp m_old m_old m_prev cnt e in (cnt',Old e'))) ∧
  (∀m_prev m_old m e cnt.
     freshen_exp m m_old m_prev cnt (OldHeap e) =
     (let (cnt',e') = freshen_exp m m_old m_prev cnt e in (cnt',OldHeap e'))) ∧
  (∀term mods m_prev m_old m cnt.
     freshen_exp m m_old m_prev cnt (ForallHeap mods term) =
     (let
        (cnt',mods') = freshen_exps m m_old m_prev cnt mods;
        (cnt'',term') = freshen_exp m m_old m_prev cnt' term
      in
        (cnt'',ForallHeap mods' term'))) ∧
  (∀m_prev m_old m e cnt.
     freshen_exp m m_old m_prev cnt (Prev e) = (let (cnt',e') = freshen_exp m_prev m_old m_prev cnt e in (cnt',Prev e'))) ∧
  (∀m_prev m_old m e cnt.
     freshen_exp m m_old m_prev cnt (PrevHeap e) =
     (let (cnt',e') = freshen_exp m m_old m_prev cnt e in (cnt',PrevHeap e'))) ∧
  (∀m_prev m_old m e cnt.
     freshen_exp m m_old m_prev cnt (SetPrev e) = (let (cnt',e') = freshen_exp m m_old m cnt e in (cnt',SetPrev e'))) ∧
  (∀vars m_prev m_old m cnt body.
     freshen_exp m m_old m_prev cnt (Let vars body) =
     (let
        (names,rhss) = UNZIP vars;
        (cnt',rhss') = freshen_exps m m_old m_prev cnt rhss;
        (cnt'',m') = map_add_fresh m cnt' names;
        names' = MAP (lookup m') names;
        (cnt'³',body') = freshen_exp m' m_old m_prev cnt'' body
      in
        (cnt'³',Let (ZIP (names',rhss')) body'))) ∧
  (∀m_prev m_old m cnt. freshen_exps m m_old m_prev cnt [] = (cnt,[])) ∧
  ∀m_prev m_old m es e cnt.
    freshen_exps m m_old m_prev cnt (e::es) =
    (let
       (cnt',e') = freshen_exp m m_old m_prev cnt e;
       (cnt'',es') = freshen_exps m m_old m_prev cnt' es
     in
       (cnt'',e'::es')) -/
@[wf_preprocess] theorem Aux.UNZIP_wf {α β : Type} (l : List (α × β)) : UNZIP l = (List.map Prod.fst l, List.map Prod.snd l) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [UNZIP, ih]
/-- makes the matcher that `let (names, rhss) := UNZIP vars` uses, so that the next lemma can name it -/
def Aux.pairShape (p : List mlstring × List exp) : Nat :=
  let (names, rhss) := p; names.length + rhss.length
universe u in
@[wf_preprocess] theorem Aux.pairShape_mk {motive : List mlstring × List exp → Sort u} (a : List mlstring) (b : List exp)
    (h : (a : List mlstring) → (b : List exp) → motive (a, b)) : Aux.pairShape.match_1 motive (a, b) h = h a b := rfl
mutual
def freshen_exp : List (mlstring × Nat) → List (mlstring × Nat) → List (mlstring × Nat) → Nat → exp → Nat × exp
  | m, m_old, m_prev, cnt, exp.Lit l => (cnt, exp.Lit l)
  | m, m_old, m_prev, cnt, exp.Var old => (cnt, exp.Var (lookup m old))
  | m, m_old, m_prev, cnt, exp.Exp_If tst thn els =>
    let (cnt', tst') := freshen_exp m m_old m_prev cnt tst;
    let (cnt'', thn') := freshen_exp m m_old m_prev cnt' thn;
    let (cnt''', els') := freshen_exp m m_old m_prev cnt'' els;
    (cnt''', exp.Exp_If tst' thn' els')
  | m, m_old, m_prev, cnt, exp.UnOp uop e =>
    let (cnt', e') := freshen_exp m m_old m_prev cnt e;
    (cnt', exp.UnOp uop e')
  | m, m_old, m_prev, cnt, exp.BinOp bop e₁ e₂ =>
    let (cnt', e₁') := freshen_exp m m_old m_prev cnt e₁;
    let (cnt'', e₂') := freshen_exp m m_old m_prev cnt' e₂;
    (cnt'', exp.BinOp bop e₁' e₂')
  | m, m_old, m_prev, cnt, exp.ArrLen arr =>
    let (cnt', arr') := freshen_exp m m_old m_prev cnt arr;
    (cnt', exp.ArrLen arr')
  | m, m_old, m_prev, cnt, exp.ArrSel arr idx =>
    let (cnt', arr') := freshen_exp m m_old m_prev cnt arr;
    let (cnt'', idx') := freshen_exp m m_old m_prev cnt' idx;
    (cnt'', exp.ArrSel arr' idx')
  | m, m_old, m_prev, cnt, exp.FunCall n args =>
    let (cnt', args') := freshen_exps m m_old m_prev cnt args;
    (cnt', exp.FunCall n args')
  | m, m_old, m_prev, cnt, exp.Forall (old, vt) e =>
    let (cnt', m') := add_fresh m cnt old;
    let (cnt'', e') := freshen_exp m' m_old m_prev cnt' e;
    (cnt'', exp.Forall (lookup m' old, vt) e')
  | m, m_old, m_prev, cnt, exp.Old e =>
    let (cnt', e') := freshen_exp m_old m_old m_prev cnt e;
    (cnt', exp.Old e')
  | m, m_old, m_prev, cnt, exp.OldHeap e =>
    let (cnt', e') := freshen_exp m m_old m_prev cnt e;
    (cnt', exp.OldHeap e')
  | m, m_old, m_prev, cnt, exp.ForallHeap mods term =>
    let (cnt', mods') := freshen_exps m m_old m_prev cnt mods;
    let (cnt'', term') := freshen_exp m m_old m_prev cnt' term;
    (cnt'', exp.ForallHeap mods' term')
  | m, m_old, m_prev, cnt, exp.Prev e =>
    let (cnt', e') := freshen_exp m_prev m_old m_prev cnt e;
    (cnt', exp.Prev e')
  | m, m_old, m_prev, cnt, exp.PrevHeap e =>
    let (cnt', e') := freshen_exp m m_old m_prev cnt e;
    (cnt', exp.PrevHeap e')
  | m, m_old, m_prev, cnt, exp.SetPrev e =>
    let (cnt', e') := freshen_exp m m_old m cnt e;
    (cnt', exp.SetPrev e')
  | m, m_old, m_prev, cnt, exp.Let vars body =>
    let (names, rhss) := UNZIP vars;
    let (cnt', rhss') := freshen_exps m m_old m_prev cnt rhss;
    let (cnt'', m') := map_add_fresh m cnt' names;
    let names' := MAP (lookup m') names;
    let (cnt''', body') := freshen_exp m' m_old m_prev cnt'' body;
    (cnt''', exp.Let (ZIP (names', rhss')) body')
  termination_by _ _ _ _ e => sizeOf e
  decreasing_by
    all_goals first
      | decreasing_tactic
      | (simp_wf; omega)
      | (have h1 := map_snd_sizeOf ‹List (mlstring × exp)›; simp only [List.attach_map_val]; simp_wf; omega)
def freshen_exps : List (mlstring × Nat) → List (mlstring × Nat) → List (mlstring × Nat) → Nat → List exp → Nat × List exp
  | m, m_old, m_prev, cnt, [] => (cnt, [])
  | m, m_old, m_prev, cnt, e :: es =>
    let (cnt', e') := freshen_exp m m_old m_prev cnt e;
    let (cnt'', es') := freshen_exps m m_old m_prev cnt' es;
    (cnt'', e' :: es')
  termination_by _ _ _ _ es => sizeOf es
  decreasing_by all_goals decreasing_tactic
end

/- HOL4: (∀m m_old m_prev cnt old. freshen_lhs_exp m m_old m_prev cnt (VarLhs old) = (cnt,VarLhs (lookup m old))) ∧
  ∀m m_old m_prev cnt arr idx.
    freshen_lhs_exp m m_old m_prev cnt (ArrSelLhs arr idx) =
    (let
       (cnt,arr) = freshen_exp m m_old m_prev cnt arr;
       (cnt,idx) = freshen_exp m m_old m_prev cnt idx
     in
       (cnt,ArrSelLhs arr idx)) -/
def freshen_lhs_exp : List (mlstring × Nat) → List (mlstring × Nat) → List (mlstring × Nat) → Nat → lhs_exp → Nat × lhs_exp
  | m, m_old, m_prev, cnt, lhs_exp.VarLhs old => (cnt, lhs_exp.VarLhs (lookup m old))
  | m, m_old, m_prev, cnt, lhs_exp.ArrSelLhs arr idx =>
    let (cnt, arr) := freshen_exp m m_old m_prev cnt arr;
    let (cnt, idx) := freshen_exp m m_old m_prev cnt idx;
    (cnt, lhs_exp.ArrSelLhs arr idx)

/- HOL4: (∀m m_old m_prev cnt. freshen_lhs_exps m m_old m_prev cnt [] = (cnt,[])) ∧
  ∀m m_old m_prev cnt le les.
    freshen_lhs_exps m m_old m_prev cnt (le::les) =
    (let
       (cnt,le) = freshen_lhs_exp m m_old m_prev cnt le;
       (cnt,les) = freshen_lhs_exps m m_old m_prev cnt les
     in
       (cnt,le::les)) -/
def freshen_lhs_exps : List (mlstring × Nat) → List (mlstring × Nat) → List (mlstring × Nat) → Nat → List lhs_exp → Nat × List lhs_exp
  | m, m_old, m_prev, cnt, [] => (cnt, [])
  | m, m_old, m_prev, cnt, le :: les =>
    let (cnt, le) := freshen_lhs_exp m m_old m_prev cnt le;
    let (cnt, les) := freshen_lhs_exps m m_old m_prev cnt les;
    (cnt, le :: les)

/- HOL4: (∀m m_old m_prev cnt e.
     freshen_rhs_exp m m_old m_prev cnt (ExpRhs e) = (let (cnt,e) = freshen_exp m m_old m_prev cnt e in (cnt,ExpRhs e))) ∧
  ∀m m_old m_prev cnt len init_v ty.
    freshen_rhs_exp m m_old m_prev cnt (ArrAlloc len init_v ty) =
    (let
       (cnt,len) = freshen_exp m m_old m_prev cnt len;
       (cnt,init_v) = freshen_exp m m_old m_prev cnt init_v
     in
       (cnt,ArrAlloc len init_v ty)) -/
def freshen_rhs_exp : List (mlstring × Nat) → List (mlstring × Nat) → List (mlstring × Nat) → Nat → rhs_exp → Nat × rhs_exp
  | m, m_old, m_prev, cnt, rhs_exp.ExpRhs e =>
    let (cnt, e) := freshen_exp m m_old m_prev cnt e;
    (cnt, rhs_exp.ExpRhs e)
  | m, m_old, m_prev, cnt, rhs_exp.ArrAlloc len init_v ty =>
    let (cnt, len) := freshen_exp m m_old m_prev cnt len;
    let (cnt, init_v) := freshen_exp m m_old m_prev cnt init_v;
    (cnt, rhs_exp.ArrAlloc len init_v ty)

/- HOL4: (∀m m_old m_prev cnt. freshen_rhs_exps m m_old m_prev cnt [] = (cnt,[])) ∧
  ∀m m_old m_prev cnt re res.
    freshen_rhs_exps m m_old m_prev cnt (re::res) =
    (let
       (cnt,re) = freshen_rhs_exp m m_old m_prev cnt re;
       (cnt,res) = freshen_rhs_exps m m_old m_prev cnt res
     in
       (cnt,re::res)) -/
def freshen_rhs_exps : List (mlstring × Nat) → List (mlstring × Nat) → List (mlstring × Nat) → Nat → List rhs_exp → Nat × List rhs_exp
  | m, m_old, m_prev, cnt, [] => (cnt, [])
  | m, m_old, m_prev, cnt, re :: res =>
    let (cnt, re) := freshen_rhs_exp m m_old m_prev cnt re;
    let (cnt, res) := freshen_rhs_exps m m_old m_prev cnt res;
    (cnt, re :: res)

/- HOL4: (∀m m_old m_prev cnt. freshen_stmt m m_old m_prev cnt Skip = (cnt,Skip)) ∧
  (∀m m_old m_prev cnt tst.
     freshen_stmt m m_old m_prev cnt (Assert tst) =
     (let (cnt,tst) = freshen_exp m m_old m_prev cnt tst in (cnt,Assert tst))) ∧
  (∀m m_old m_prev cnt stmt₀ stmt₁.
     freshen_stmt m m_old m_prev cnt (Then stmt₀ stmt₁) =
     (let
        (cnt,stmt₀) = freshen_stmt m m_old m_prev cnt stmt₀;
        (cnt,stmt₁) = freshen_stmt m m_old m_prev cnt stmt₁
      in
        (cnt,Then stmt₀ stmt₁))) ∧
  (∀m m_old m_prev cnt tst thn els.
     freshen_stmt m m_old m_prev cnt (If tst thn els) =
     (let
        (cnt,tst) = freshen_exp m m_old m_prev cnt tst;
        (cnt,thn) = freshen_stmt m m_old m_prev cnt thn;
        (cnt,els) = freshen_stmt m m_old m_prev cnt els
      in
        (cnt,If tst thn els))) ∧
  (∀m m_old m_prev cnt local scope.
     freshen_stmt m m_old m_prev cnt (Dec local scope) =
     (let
        (old,vt) = local;
        (cnt,m) = add_fresh m cnt old;
        (cnt,scope) = freshen_stmt m m_old m_prev cnt scope
      in
        (cnt,Dec (lookup m old,vt) scope))) ∧
  (∀m m_old m_prev cnt ass.
     freshen_stmt m m_old m_prev cnt (Assign ass) =
     (let
        (cnt,rhss) = freshen_rhs_exps m m_old m_prev cnt (MAP SND ass);
        (cnt,lhss) = freshen_lhs_exps m m_old m_prev cnt (MAP FST ass)
      in
        (cnt,Assign (ZIP (lhss,rhss))))) ∧
  (∀m m_old m_prev cnt grd invs decrs mods body.
     freshen_stmt m m_old m_prev cnt (While grd invs decrs mods body) =
     (let
        (cnt,grd) = freshen_exp m m_old m_prev cnt grd;
        (cnt,invs) = freshen_exps m m_old m_prev cnt invs;
        (cnt,decrs) = freshen_exps m m_old m_prev cnt decrs;
        (cnt,mods) = freshen_exps m m_old m_prev cnt mods;
        (cnt,body) = freshen_stmt m m_old m_prev cnt body
      in
        (cnt,While grd invs decrs mods body))) ∧
  (∀m m_old m_prev cnt e ty.
     freshen_stmt m m_old m_prev cnt (Print e ty) = (let (cnt,e) = freshen_exp m m_old m_prev cnt e in (cnt,Print e ty))) ∧
  (∀m m_old m_prev cnt lhss n args.
     freshen_stmt m m_old m_prev cnt (MetCall lhss n args) =
     (let
        (cnt,args) = freshen_exps m m_old m_prev cnt args;
        (cnt,lhss) = freshen_lhs_exps m m_old m_prev cnt lhss
      in
        (cnt,MetCall lhss n args))) ∧ ∀m m_old m_prev cnt. freshen_stmt m m_old m_prev cnt Return = (cnt,Return) -/
def freshen_stmt : List (mlstring × Nat) → List (mlstring × Nat) → List (mlstring × Nat) → Nat → statement → Nat × statement
  | m, m_old, m_prev, cnt, statement.Skip => (cnt, statement.Skip)
  | m, m_old, m_prev, cnt, statement.Assert tst =>
    let (cnt, tst) := freshen_exp m m_old m_prev cnt tst;
    (cnt, statement.Assert tst)
  | m, m_old, m_prev, cnt, statement.Then stmt₀ stmt₁ =>
    let (cnt, stmt₀) := freshen_stmt m m_old m_prev cnt stmt₀;
    let (cnt, stmt₁) := freshen_stmt m m_old m_prev cnt stmt₁;
    (cnt, statement.Then stmt₀ stmt₁)
  | m, m_old, m_prev, cnt, statement.If tst thn els =>
    let (cnt, tst) := freshen_exp m m_old m_prev cnt tst;
    let (cnt, thn) := freshen_stmt m m_old m_prev cnt thn;
    let (cnt, els) := freshen_stmt m m_old m_prev cnt els;
    (cnt, statement.If tst thn els)
  | m, m_old, m_prev, cnt, statement.Dec «local» scope =>
    let (old, vt) := «local»;
    let (cnt, m) := add_fresh m cnt old;
    let (cnt, scope) := freshen_stmt m m_old m_prev cnt scope;
    (cnt, statement.Dec (lookup m old, vt) scope)
  | m, m_old, m_prev, cnt, statement.Assign ass =>
    let (cnt, rhss) := freshen_rhs_exps m m_old m_prev cnt (MAP Prod.snd ass);
    let (cnt, lhss) := freshen_lhs_exps m m_old m_prev cnt (MAP Prod.fst ass);
    (cnt, statement.Assign (ZIP (lhss, rhss)))
  | m, m_old, m_prev, cnt, statement.While grd invs decrs mods body =>
    let (cnt, grd) := freshen_exp m m_old m_prev cnt grd;
    let (cnt, invs) := freshen_exps m m_old m_prev cnt invs;
    let (cnt, decrs) := freshen_exps m m_old m_prev cnt decrs;
    let (cnt, mods) := freshen_exps m m_old m_prev cnt mods;
    let (cnt, body) := freshen_stmt m m_old m_prev cnt body;
    (cnt, statement.While grd invs decrs mods body)
  | m, m_old, m_prev, cnt, statement.Print e ty =>
    let (cnt, e) := freshen_exp m m_old m_prev cnt e;
    (cnt, statement.Print e ty)
  | m, m_old, m_prev, cnt, statement.MetCall lhss n args =>
    let (cnt, args) := freshen_exps m m_old m_prev cnt args;
    let (cnt, lhss) := freshen_lhs_exps m m_old m_prev cnt lhss;
    (cnt, statement.MetCall lhss n args)
  | m, m_old, m_prev, cnt, statement.Return => (cnt, statement.Return)

/- HOL4: (∀name ins reqs ens reads decrs outs mods body.
     freshen_member (Method name ins reqs ens reads decrs outs mods body) =
     (let
        (in_ns,in_ts) = UNZIP ins;
        (cnt,m) = map_add_fresh [] 0 in_ns;
        in_ns = MAP (lookup m) in_ns;
        (out_ns,out_ts) = UNZIP outs;
        (cnt,m) = map_add_fresh m cnt out_ns;
        out_ns = MAP (lookup m) out_ns;
        (cnt,reqs) = freshen_exps m m m cnt reqs;
        (cnt,ens) = freshen_exps m m m cnt ens;
        (cnt,reads) = freshen_exps m m m cnt reads;
        (cnt,decrs) = freshen_exps m m m cnt decrs;
        (cnt,mods) = freshen_exps m m m cnt mods;
        (cnt,body) = freshen_stmt m m m cnt body
      in
        Method name (ZIP (in_ns,in_ts)) reqs ens reads decrs (ZIP (out_ns,out_ts)) mods body)) ∧
  ∀name ins res_t reqs reads decrs body.
    freshen_member (Function name ins res_t reqs reads decrs body) =
    (let
       (in_ns,in_ts) = UNZIP ins;
       (cnt,m) = map_add_fresh [] 0 in_ns;
       in_ns = MAP (lookup m) in_ns;
       (cnt,reqs) = freshen_exps m m m cnt reqs;
       (cnt,reads) = freshen_exps m m m cnt reads;
       (cnt,decrs) = freshen_exps m m m cnt decrs;
       (cnt,body) = freshen_exp m m m cnt body
     in
       Function name (ZIP (in_ns,in_ts)) res_t reqs reads decrs body) -/
def freshen_member : member_decl → member_decl
  | member_decl.Method name ins reqs ens reads decrs outs mods body =>
    let (in_ns, in_ts) := UNZIP ins;
    let (cnt, m) := map_add_fresh [] 0 in_ns;
    let in_ns := MAP (lookup m) in_ns;
    let (out_ns, out_ts) := UNZIP outs;
    let (cnt, m) := map_add_fresh m cnt out_ns;
    let out_ns := MAP (lookup m) out_ns;
    let (cnt, reqs) := freshen_exps m m m cnt reqs;
    let (cnt, ens) := freshen_exps m m m cnt ens;
    let (cnt, reads) := freshen_exps m m m cnt reads;
    let (cnt, decrs) := freshen_exps m m m cnt decrs;
    let (cnt, mods) := freshen_exps m m m cnt mods;
    let (_, body) := freshen_stmt m m m cnt body;
    member_decl.Method name (ZIP (in_ns, in_ts)) reqs ens reads decrs (ZIP (out_ns, out_ts)) mods body
  | member_decl.Function name ins res_t reqs reads decrs body =>
    let (in_ns, in_ts) := UNZIP ins;
    let (cnt, m) := map_add_fresh [] 0 in_ns;
    let in_ns := MAP (lookup m) in_ns;
    let (cnt, reqs) := freshen_exps m m m cnt reqs;
    let (cnt, reads) := freshen_exps m m m cnt reads;
    let (cnt, decrs) := freshen_exps m m m cnt decrs;
    let (_, body) := freshen_exp m m m cnt body;
    member_decl.Function name (ZIP (in_ns, in_ts)) res_t reqs reads decrs body

/- HOL4: ∀members. freshen_program (Program members) = Program (MAP freshen_member members) -/
def freshen_program : program → program
  | program.Program members => program.Program (MAP freshen_member members)

end dafny_freshen
