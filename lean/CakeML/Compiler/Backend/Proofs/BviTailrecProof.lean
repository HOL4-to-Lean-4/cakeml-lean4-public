import CakeML.Compiler.Backend.BviTailrec
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Aux.M11PartC.BviTailScan
import CakeML.Aux.M11PartC.BviSize
import CakeML.Aux.M11PartC.BviSim

open Classical
noncomputable section
namespace bvi_tailrecProof
open HOL bvi bvi_tailrec bviSem bviProps backend_common

/- HOL4: ty_rel = LIST_REL (λv t. (t = Int ⇒ ∃k. v = Number k) ∧
  (t = List ⇒ ∃ys. v_to_list v = SOME ys)) -/
def ty_rel (env : List bvlSem.v) (ts : List bvi_tailrec.v_ty) : Prop :=
  HOL.LIST_REL (fun v t => (t = .Int → ∃ k, v = .Number k) ∧
    (t = .List → ∃ ys, bvlSem.v_to_list v = some ys)) env ts

/- HOL4: op_id_val Plus = Number 0 ∧ op_id_val Times = Number 1 ∧
  op_id_val Append = Block nil_tag [] ∧ op_id_val Noop = Number 6333 -/
def op_id_val : assoc_op → bvlSem.v
  | .Plus => .Number 0
  | .Times => .Number 1
  | .Append => .Block nil_tag []
  | .Noop => .Number 6333

/- HOL4: env_rel ty opt acc env1 env2 ⇔
  env1 ≼ env2 ∧ (opt ⇒ LENGTH env1 = acc ∧ LENGTH env2 > acc ∧
  case ty of Int => ∃k. EL acc env2 = Number k | List => ∃ys. v_to_list (EL acc env2) = SOME ys | Any => F) -/
def env_rel (ty : v_ty) (opt : Prop) (acc : Nat)
    (env1 env2 : List bvlSem.v) : Prop :=
  HOL.isPREFIX env1 env2 ∧ (opt → env1.length = acc ∧ env2.length > acc ∧
    match ty with
    | .Int => ∃ k, HOL.EL acc env2 = .Number k
    | .List => ∃ ys, bvlSem.v_to_list (HOL.EL acc env2) = some ys
    | .Any => False)

/- HOL4: Overload in_ns_2[local] = ``λn. n MOD bvl_to_bvi_namespaces = 2`` -/
private abbrev in_ns_2 (n : Nat) : Prop := n % bvl_to_bvi_namespaces = 2

/- HOL4: code_rel c1 c2 ⇔ ∀loc arity exp op md. lookup loc c1 = SOME (arity,exp,md) ⇒
  (check_exp loc arity exp = NONE ⇒ lookup loc c2 = SOME (arity,exp,md)) ∧
  (check_exp loc arity exp = SOME op ⇒ ∃n. ∀exp_aux exp_opt.
   compile_exp loc n arity exp = SOME (exp_aux,exp_opt) ⇒
   lookup loc c2 = SOME (arity,exp_aux,md) ∧ lookup n c2 = SOME (arity+1,exp_opt,add_annotation BVI_Worker md)) -/
def code_rel (c1 c2 : HOL.num_map (Nat × bvi.exp × metadata)) : Prop :=
  ∀ loc arity exp op md, sptree.lookup loc c1 = some (arity,exp,md) →
    (bvi_tailrec.check_exp loc arity exp = none → sptree.lookup loc c2 = some (arity,exp,md)) ∧
    (bvi_tailrec.check_exp loc arity exp = some op →
      ∃ n, ∀ exp_aux exp_opt,
        bvi_tailrec.compile_exp loc n arity exp = some (exp_aux,exp_opt) →
          sptree.lookup loc c2 = some (arity,exp_aux,md) ∧
          sptree.lookup n c2 = some (arity+1,exp_opt,add_annotation .BVI_Worker md))

/- HOL4: optimized_code loc arity exp n c op ⇔ ∃exp_aux exp_opt md.
  compile_exp loc n arity exp = SOME (exp_aux,exp_opt) ∧ check_exp loc arity exp = SOME op ∧
  lookup loc c = SOME (arity,exp_aux,md) ∧ lookup n c = SOME (arity+1,exp_opt,add_annotation BVI_Worker md) -/
def optimized_code (loc arity : Nat) (exp : bvi.exp) (n : Nat)
    (c : HOL.num_map (Nat × bvi.exp × metadata)) (op : assoc_op) : Prop :=
  ∃ exp_aux exp_opt md,
    bvi_tailrec.compile_exp loc n arity exp = some (exp_aux,exp_opt) ∧
    bvi_tailrec.check_exp loc arity exp = some op ∧
    sptree.lookup loc c = some (arity,exp_aux,md) ∧
    sptree.lookup n c = some (arity+1,exp_opt,add_annotation .BVI_Worker md)

/- HOL4: free_names n name ⇔ ∀k. n + bvl_to_bvi_namespaces * k ≠ name -/
def free_names (n name : Nat) : Prop := ∀ k, n + bvl_to_bvi_namespaces * k ≠ name

/- HOL4: namespace_rel c1 c2 ⇔
 (∀n. n ∈ domain c2 ∧ bvl_num_stubs ≤ n ⇒ if in_ns_2 n then n ∉ domain c1 else n ∈ domain c1) ∧
 (∀n. n ∈ domain c1 ∧ bvl_num_stubs ≤ n ⇒ ¬in_ns_2 n) ∧
 (∀n. n ∈ domain c2 ∧ n < bvl_num_stubs ⇒ n ∈ domain c1) -/
def namespace_rel {α : Type} (c1 c2 : HOL.num_map α) : Prop :=
  (∀ n, n ∈ sptree.domain c2 ∧ bvl_num_stubs ≤ n →
    if in_ns_2 n then n ∉ sptree.domain c1 else n ∈ sptree.domain c1) ∧
  (∀ n, n ∈ sptree.domain c1 ∧ bvl_num_stubs ≤ n → ¬ in_ns_2 n) ∧
  (∀ n, n ∈ sptree.domain c2 ∧ n < bvl_num_stubs → n ∈ sptree.domain c1)

/- HOL4: input_condition next prog ⇔ EVERY (free_names next ∘ FST) prog ∧
 ALL_DISTINCT (MAP FST prog) ∧ EVERY ($~ ∘ in_ns_2 ∘ FST)
 (FILTER ((<=) bvl_num_stubs ∘ FST) prog) ∧ bvl_num_stubs ≤ next ∧ in_ns_2 next -/
def input_condition {α : Type} (next : Nat) (prog : List (Nat × α)) : Prop :=
  HOL.EVERY (fun q => free_names next q.1) prog ∧
  HOL.ALL_DISTINCT (prog.map (fun q => q.1)) ∧
  HOL.EVERY (fun q => ¬ in_ns_2 q.1) (HOL.FILTER (fun q => bvl_num_stubs ≤ q.1) prog) ∧
  bvl_num_stubs ≤ next ∧ in_ns_2 next

/- HOL4: state_rel s t ⇔ t.refs = s.refs ∧ t.clock = s.clock ∧ t.arch_width = s.arch_width ∧
 t.global = s.global ∧ t.ffi = s.ffi ∧ t.compile_oracle = state_co compile_each s.compile_oracle ∧
 s.compile = state_cc compile_each t.compile ∧ code_rel s.code t.code ∧ namespace_rel s.code t.code ∧
 (∀n. let ((next,cfg),prog) = s.compile_oracle n in input_condition next prog) ∧
 (∀n. n ∈ domain t.code ∧ in_ns_2 n ⇒ n < FST(FST(s.compile_oracle 0))) ∧ t.ptr_eq_oracle = s.ptr_eq_oracle -/
def state_rel {α φ : Type}
    (s : bviSem.state (Nat × α) φ)
    (t : bviSem.state α φ) : Prop :=
  t.refs = s.refs ∧ t.clock = s.clock ∧ t.arch_width = s.arch_width ∧ t.global = s.global ∧
  t.ffi = s.ffi ∧ t.compile_oracle = backendProps.state_co bvi_tailrec.compile_each s.compile_oracle ∧
  s.compile = backendProps.state_cc bvi_tailrec.compile_each t.compile ∧ code_rel s.code t.code ∧
  namespace_rel s.code t.code ∧
  (∀ n, let q := s.compile_oracle n; input_condition q.1.1 q.2) ∧
  (∀ n, n ∈ sptree.domain t.code ∧ in_ns_2 n → n < (s.compile_oracle 0).1.1) ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle

/- HOL4: ∀exp q. get_bin_args exp = SOME q ⇔ ∃e1 e2 op. q = (e1,e2) /\ exp = Op op [e1; e2] -/
theorem get_bin_args_SOME : ∀ exp q, get_bin_args exp = some q ↔ ∃ e1 e2 op, q = (e1,e2) ∧ exp = .Op op [e1,e2] := by
  intro exp q
  cases exp with
  | Var n => simp [get_bin_args]
  | If a b c => simp [get_bin_args]
  | Let xs e => simp [get_bin_args]
  | Raise e => simp [get_bin_args]
  | Tick e => simp [get_bin_args]
  | Force loc v => simp [get_bin_args]
  | Call t dest xs h => simp [get_bin_args]
  | Return xs => simp [get_bin_args]
  | LetCall rets t dest xs y => simp [get_bin_args]
  | Op op xs =>
    cases xs with
    | nil => simp [get_bin_args]
    | cons a xs =>
      cases xs with
      | nil => simp [get_bin_args]
      | cons b xs =>
        cases xs with
        | nil => simp [get_bin_args, eq_comm]
        | cons c xs => simp [get_bin_args]
/- HOL4: !exp opr. opbinargs opr exp = SOME q <=> opr <> Noop /\ ?x y. q = (x,y) /\ exp = Op (to_op opr) [x;y] -/
theorem opbinargs_SOME : ∀ exp opr, opbinargs opr exp = some q ↔ opr ≠ .Noop ∧ ∃ x y, q = (x,y) ∧ exp = .Op (to_op opr) [x,y] := by
  intro exp opr
  cases opr <;> cases exp <;> simp [opbinargs, op_eq, get_bin_args_SOME, to_op]
  all_goals
    constructor
    · rintro ⟨hop, x, y, hq, he⟩
      exact ⟨x, y, hq, hop, he⟩
    · rintro ⟨x, y, hq, hop, he⟩
      exact ⟨hop, x, y, hq, he⟩
/- HOL4: (decide_ty ty1 ty2 = Int <=> ty1 = Int /\ ty2 = Int) /\ (decide_ty ty1 ty2 = List <=> ty1 = List /\ ty2 = List) -/
theorem decide_ty_simp1 : (decide_ty ty1 ty2 = .Int ↔ ty1 = .Int ∧ ty2 = .Int) ∧ (decide_ty ty1 ty2 = .List ↔ ty1 = .List ∧ ty2 = .List) := by
  cases ty1 <;> cases ty2 <;> simp [decide_ty]
/- HOL4: !xs. v_to_list (list_to_v xs) = SOME xs -/
theorem list_to_v_simp : ∀ xs, bvlSem.v_to_list (bvlSem.list_to_v xs) = some xs := by
  intro xs
  induction xs with
  | nil => simp [bvlSem.list_to_v, bvlSem.v_to_list]
  | cons x xs ih => simp [bvlSem.list_to_v, bvlSem.v_to_list, ih]
/- HOL4: to_op op1 = to_op op2 <=> op1 = op2 -/
theorem to_op_11 : to_op op1 = to_op op2 ↔ op1 = op2 := by
  cases op1 <;> cases op2 <;> simp [to_op]
/- HOL4: (to_op x = IntOp Add <=> x = Plus) /\ (to_op x = IntOp Mult <=> x = Times) /\ (to_op x = IntOp Mod <=> x = Noop) /\ (to_op x = BlockOp ListAppend <=> x = Append) /\ (IntOp Add = to_op x <=> x = Plus) /\ (IntOp Mult = to_op x <=> x = Times) /\ (BlockOp ListAppend = to_op x <=> x = Append) /\ (IntOp Mod = to_op x <=> x = Noop) -/
theorem to_op_eq_simp : (to_op x = .IntOp .Add ↔ x = .Plus) ∧ (to_op x = .IntOp .Mult ↔ x = .Times) ∧ (to_op x = .IntOp .Mod ↔ x = .Noop) ∧ (to_op x = .BlockOp .ListAppend ↔ x = .Append) ∧ (.IntOp .Add = to_op x ↔ x = .Plus) ∧ (.IntOp .Mult = to_op x ↔ x = .Times) ∧ (.BlockOp .ListAppend = to_op x ↔ x = .Append) ∧ (.IntOp .Mod = to_op x ↔ x = .Noop) := by
  cases x <;> simp [to_op]
/- HOL4: (op_eq Plus x <=> ?xs. x = Op (IntOp Add) xs) /\ (op_eq Times x <=> ?xs. x = Op (IntOp Mult) xs) /\ (op_eq Append x <=> ?xs. x = Op (BlockOp ListAppend) xs) -/
theorem op_eq_simp : (op_eq .Plus x ↔ ∃ xs, x = .Op (.IntOp .Add) xs) ∧ (op_eq .Times x ↔ ∃ xs, x = .Op (.IntOp .Mult) xs) ∧ (op_eq .Append x ↔ ∃ xs, x = .Op (.BlockOp .ListAppend) xs) := by
  cases x <;> simp [op_eq]
/- HOL4: EVERY P (scan_expr ts loc [x]) <=> P (HD (scan_expr ts loc [x])) -/
theorem scan_expr_EVERY_SING : HOL.EVERY P (scan_expr ts loc [x]) ↔ P (HOL.HD (scan_expr ts loc [x])) := by
  rw [Aux.M11PartC.BviTail.scan_one ts loc x]
  simp [HOL.EVERY, HOL.HD]
/- HOL4: LENGTH (try_update ty idx ts) = LENGTH ts -/
theorem try_update_LENGTH : (try_update ty idx ts).length = ts.length := by
  cases idx with
  | none => rfl
  | some n =>
    simp only [try_update]
    split <;> rename_i h
    · split <;> simp [List.length_take, List.length_drop, h] <;> omega
    · rfl
/- HOL4: LENGTH (update_context ty ts x y) = LENGTH ts -/
theorem update_context_LENGTH : (update_context ty ts x y).length = ts.length := by
  simp [update_context, try_update_LENGTH]
/- HOL4: !xs y. EVERY P xs /\ LAST1 xs = SOME y ==> P y -/
theorem EVERY_LAST1 {α : Type} (P : α → Prop) : ∀ xs y, HOL.EVERY P xs ∧ LAST1 xs = some y → P y := by
  intro xs
  induction xs with
  | nil => simp [LAST1, HOL.EVERY]
  | cons x xs ih =>
    cases xs with
    | nil => simp [LAST1, HOL.EVERY]
    | cons z zs =>
      intro y h
      apply ih y
      exact ⟨h.1.2, h.2⟩
end bvi_tailrecProof
namespace Aux.M11PartC.BviTailP
open HOL bvi bvi_tailrec backend_common bvi_tailrecProof
open Aux.M11PartC.BviTail

theorem ty_iff (env : List bvlSem.v) (ts : List v_ty) : ty_rel env ts ↔ tyR env ts := tyR_iff env ts

theorem el_get {α : Type} [Nonempty α] (n : Nat) (l : List α) (h : n < l.length) :
    l[n]? = some (HOL.EL n l) := by
  rw [_root_.Aux.EL_eq n l h, List.getElem?_eq_getElem h]

theorem try_EL (ty : v_ty) (i : Option Nat) (ts : List v_ty) (n : Nat) (h : n < ts.length) :
    HOL.EL n (try_update ty i ts) = if i = some n ∧ HOL.EL n ts = .Any then ty else HOL.EL n ts := by
  cases i with
  | none => simp [try_update]
  | some m =>
    have h1 := try_get ty m n ts h
    rw [el_get n _ (by rw [try_len]; exact h), el_get n ts h] at h1
    simp only [Option.some.injEq] at h1 ⊢
    split at h1
    · rename_i hc; rw [if_pos ⟨hc.1.symm, hc.2⟩]; exact Option.some.inj h1
    · rename_i hc; rw [if_neg (fun h => hc ⟨h.1.symm, h.2⟩)]; exact Option.some.inj h1

theorem scan_one_eq {ts : List v_ty} {loc : Nat} {x : bvi.exp} {q : scan_result}
    (h : scan_expr ts loc [x] = [q]) : scan_expr_sing ts loc x = q := by
  rw [scan_one] at h; exact (List.cons.inj h).1

theorem scan_Op_some {ts : List v_ty} {loc : Nat} {op : closLang.op} {xs : List bvi.exp} {opr : assoc_op}
    (h : (scan_expr_sing ts loc (.Op op xs)).2.2.2 = some opr) :
    opr = from_op op ∧ opr ≠ .Noop ∧ (check_op ts opr loc (.Op op xs)).isSome := by
  by_cases hc : from_op op ≠ .Noop ∧ (check_op ts (from_op op) loc (.Op op xs)).isSome
  · rw [scan_Op_check ts loc op xs hc.1 hc.2] at h
    cases h; exact ⟨rfl, hc⟩
  · rcases scan_Op_other ts loc op xs hc with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x, y, _, _, _, _, h1⟩ | ⟨x, y, _, _, _, h1⟩ <;>
      rw [h1] at h <;> cases h

theorem compile_none {loc arity : Nat} {e : bvi.exp} (n : Nat) (h : check_exp loc arity e = none) :
    compile_exp loc n arity e = none := by
  rw [compile_exp, h]

theorem compile_some {loc arity : Nat} {e : bvi.exp} {op : assoc_op} (n : Nat) (h : check_exp loc arity e = some op) :
    compile_exp loc n arity e =
      some (let_wrap arity (id_from_op op) (rewrite loc n op arity (List.replicate arity .Any) e).2,
        (rewrite loc n op arity (List.replicate arity .Any) e).2) := by
  rw [compile_exp, h]

theorem check_facts {loc arity : Nat} {e : bvi.exp} {op : assoc_op} (h : check_exp loc arity e = some op) :
    op ≠ .Noop ∧ (scan_expr_sing (List.replicate arity .Any) loc e).2.2.2 = some op ∧
      (scan_expr_sing (List.replicate arity .Any) loc e).2.1 = op_type op := by
  rw [check_exp, scan_one] at h
  split at h
  · cases h
  · rename_i hr
    simp only at h
    split at h
    · cases h
    · rename_i opr ho
      split at h
      · rename_i ht
        cases h
        exact ⟨(((scan_inv loc).1 e _).2 _ ho).1, ho, ht⟩
      · cases h

/-! code tables -/

theorem lk_fa {α : Type} (l : List (Nat × α)) (k : Nat) :
    sptree.lookup k (sptree.fromAList l) = HOL.ALOOKUP l k := _root_.Aux.lookup_fromAList l k

theorem lk_some_mem {α : Type} {l : List (Nat × α)} {k : Nat} {v : α}
    (h : sptree.lookup k (sptree.fromAList l) = some v) : (k,v) ∈ l := by
  rw [lk_fa] at h; exact _root_.Aux.ALOOKUP_some_mem _ _ _ h

theorem dom_fa {α : Type} (l : List (Nat × α)) (k : Nat) :
    k ∈ sptree.domain (sptree.fromAList l) ↔ k ∈ l.map Prod.fst := by
  rw [_root_.Aux.mem_domain, lk_fa]
  have := _root_.Aux.ALOOKUP_none_iff l k
  cases h : HOL.ALOOKUP l k with
  | none => simp only [reduceCtorEq, exists_false, false_iff]; exact this.1 h
  | some v =>
    rw [h] at this
    simp only [Option.some.injEq, exists_eq', true_iff]
    exact Classical.byContradiction fun hn => by cases this.2 hn

theorem lk_union {α : Type} (a b : HOL.num_map α) (k : Nat) :
    sptree.lookup k (sptree.union a b) =
      match sptree.lookup k a with | some v => some v | none => sptree.lookup k b :=
  _root_.Aux.lookup_union a b k

theorem compile_nil (n : Nat) : compile_each n [] = (n,[]) := by rw [compile_each]

theorem compile_cons_none {loc arity : Nat} {e : bvi.exp} (n : Nat) (md : metadata)
    (xs : List (Nat × Nat × bvi.exp × metadata)) (h : check_exp loc arity e = none) :
    compile_each n ((loc,arity,e,md)::xs) =
      ((compile_each n xs).1, (loc,arity,e,md)::(compile_each n xs).2) := by
  rw [compile_each, compile_none n h]

theorem compile_cons_some {loc arity : Nat} {e : bvi.exp} {op : assoc_op} (n : Nat) (md : metadata)
    (xs : List (Nat × Nat × bvi.exp × metadata)) (h : check_exp loc arity e = some op) :
    ∃ ea eo, compile_exp loc n arity e = some (ea,eo) ∧
    compile_each n ((loc,arity,e,md)::xs) =
      ((compile_each (n + 4) xs).1,
        (loc,arity,ea,md)::(n,arity+1,eo,add_annotation .BVI_Worker md)::(compile_each (n + 4) xs).2) := by
  refine ⟨_, _, compile_some n h, ?_⟩
  rw [compile_each, compile_some n h]; rfl

/-- induction over the program and the next free name -/
theorem each_ind (P : Nat → List (Nat × Nat × bvi.exp × metadata) → Nat → List (Nat × Nat × bvi.exp × metadata) → Prop)
    (hn : ∀ n, P n [] n [])
    (h0 : ∀ n loc arity e md xs m ys, check_exp loc arity e = none → compile_each n xs = (m,ys) → P n xs m ys →
      P n ((loc,arity,e,md)::xs) m ((loc,arity,e,md)::ys))
    (h1 : ∀ n loc arity e md xs m ys op ea eo, check_exp loc arity e = some op →
      compile_exp loc n arity e = some (ea,eo) → compile_each (n+4) xs = (m,ys) → P (n+4) xs m ys →
      P n ((loc,arity,e,md)::xs) m ((loc,arity,ea,md)::(n,arity+1,eo,add_annotation .BVI_Worker md)::ys)) :
    ∀ xs n m ys, compile_each n xs = (m,ys) → P n xs m ys := by
  intro xs
  induction xs with
  | nil => intro n m ys h; rw [compile_nil] at h; cases h; exact hn n
  | cons q xs ih =>
    intro n m ys h
    obtain ⟨loc, arity, e, md⟩ := q
    cases hc : check_exp loc arity e with
    | none =>
      rw [compile_cons_none n md xs hc] at h
      cases h
      exact h0 _ _ _ _ _ _ _ _ hc rfl (ih _ _ _ rfl)
    | some op =>
      obtain ⟨ea, eo, h2, h3⟩ := compile_cons_some n md xs hc
      rw [h3] at h
      cases h
      exact h1 _ _ _ _ _ _ _ _ _ _ _ hc h2 rfl (ih _ _ _ rfl)

theorem each_names {xs : List (Nat × Nat × bvi.exp × metadata)} {n m : Nat} {ys : List (Nat × Nat × bvi.exp × metadata)}
    (h : compile_each n xs = (m,ys)) :
    (∃ k, m = n + 4*k) ∧ ∀ e, e ∈ ys.map Prod.fst ↔ e ∈ xs.map Prod.fst ∨ ∃ k, e = n + 4*k ∧ e < m := by
  refine each_ind (fun n xs m ys => (∃ k, m = n + 4*k) ∧
    ∀ e, e ∈ ys.map Prod.fst ↔ e ∈ xs.map Prod.fst ∨ ∃ k, e = n + 4*k ∧ e < m) ?_ ?_ ?_ xs n m ys h
  · intro n
    refine ⟨⟨0, by omega⟩, fun e => ?_⟩
    simp only [List.map_nil, List.not_mem_nil, false_or, false_iff]
    rintro ⟨k, h1, h2⟩; omega
  · intro n loc arity e md xs m ys _ _ ih
    refine ⟨ih.1, fun a => ?_⟩
    simp only [List.map_cons, List.mem_cons, ih.2 a, or_assoc]
  · intro n loc arity e md xs m ys op ea eo _ _ _ ih
    obtain ⟨⟨k, hk⟩, ih⟩ := ih
    refine ⟨⟨k+1, by omega⟩, fun a => ?_⟩
    simp only [List.map_cons, List.mem_cons, ih a]
    constructor
    · rintro (h | h | h | ⟨j, h, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨0, by omega, by omega⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨j+1, by omega, h2⟩
    · rintro ((h | h) | ⟨j, h, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · cases j with
        | zero => exact Or.inr (Or.inl (by omega))
        | succ j => exact Or.inr (Or.inr (Or.inr ⟨j, by omega, h2⟩))

/-- the free names, in terms of the remainder -/
theorem free_iff (n a : Nat) : free_names n a ↔ ¬ ∃ k, a = n + 4*k := by
  unfold free_names
  constructor
  · rintro h ⟨k, hk⟩; exact h k hk.symm
  · intro h k hk; exact h ⟨k, hk.symm⟩

theorem free_mod {n a : Nat} (hn : n % 4 = 2) (h : free_names n a) : a % 4 = 2 → a < n := by
  rw [free_iff] at h
  intro h1
  apply Classical.byContradiction
  intro h2
  exact h ⟨(a - n)/4, by omega⟩

theorem free_add {n a : Nat} (k : Nat) (h : free_names n a) : free_names (n + 4*k) a := by
  rw [free_iff] at h ⊢
  rintro ⟨j, hj⟩; exact h ⟨k+j, by omega⟩

theorem free_all {α : Type} (n : Nat) (xs : List (Nat × α)) :
    HOL.EVERY (fun q => free_names n q.1) xs ↔ ∀ a ∈ xs.map Prod.fst, free_names n a := by
  rw [_root_.Aux.EVERY_iff]
  simp

/-- the code of a compiled function is the code of `compile_each` -/
theorem each_code {xs : List (Nat × Nat × bvi.exp × metadata)} {n m : Nat} {ys : List (Nat × Nat × bvi.exp × metadata)}
    (h : compile_each n xs = (m,ys)) :
    HOL.EVERY (fun q => free_names n q.1) xs →
    ∀ loc arity e md, HOL.ALOOKUP xs loc = some (arity,e,md) →
      (check_exp loc arity e = none → HOL.ALOOKUP ys loc = some (arity,e,md)) ∧
      ∀ op, check_exp loc arity e = some op → ∃ k ea eo, compile_exp loc (n + 4*k) arity e = some (ea,eo) ∧
        HOL.ALOOKUP ys loc = some (arity,ea,md) ∧
        HOL.ALOOKUP ys (n+4*k) = some (arity+1,eo,add_annotation .BVI_Worker md) := by
  refine each_ind (fun n xs m ys => HOL.EVERY (fun q => free_names n q.1) xs →
    ∀ loc arity e md, HOL.ALOOKUP xs loc = some (arity,e,md) →
      (check_exp loc arity e = none → HOL.ALOOKUP ys loc = some (arity,e,md)) ∧
      ∀ op, check_exp loc arity e = some op → ∃ k ea eo, compile_exp loc (n + 4*k) arity e = some (ea,eo) ∧
        HOL.ALOOKUP ys loc = some (arity,ea,md) ∧
        HOL.ALOOKUP ys (n+4*k) = some (arity+1,eo,add_annotation .BVI_Worker md)) ?_ ?_ ?_ xs n m ys h
  · intro n _ loc arity e md h; cases h
  · intro n loc arity e md xs m ys hc hcomp ih hf loc2 arity2 e2 md2 hl
    rw [free_all] at hf
    have hfl := hf loc (by simp)
    have ih := ih ((free_all n xs).2 (fun a ha => hf a (by simp only [List.map_cons, List.mem_cons]; exact Or.inr ha)))
    rw [_root_.Aux.ALOOKUP_cons] at hl
    by_cases hq : loc = loc2
    · rw [if_pos hq] at hl; subst hq; cases hl
      refine ⟨fun _ => by rw [_root_.Aux.ALOOKUP_cons, if_pos rfl], fun op h => ?_⟩
      rw [hc] at h; cases h
    · rw [if_neg hq] at hl
      obtain ⟨h1, h2⟩ := ih loc2 arity2 e2 md2 hl
      refine ⟨fun h => by rw [_root_.Aux.ALOOKUP_cons, if_neg hq]; exact h1 h, fun op h => ?_⟩
      obtain ⟨k, ea, eo, h3, h4, h5⟩ := h2 op h
      refine ⟨k, ea, eo, h3, by rw [_root_.Aux.ALOOKUP_cons, if_neg hq]; exact h4, ?_⟩
      rw [_root_.Aux.ALOOKUP_cons, if_neg (fun h => hfl k h.symm)]; exact h5
  · intro n loc arity e md xs m ys op ea eo hc hcomp heach ih hf loc2 arity2 e2 md2 hl
    rw [free_all] at hf
    have hfl := hf loc (by simp)
    have hf2 : ∀ a ∈ xs.map Prod.fst, free_names n a := fun a ha =>
      hf a (by simp only [List.map_cons, List.mem_cons]; exact Or.inr ha)
    have ih := ih ((free_all (n+4) xs).2 (fun a ha => free_add 1 (hf2 a ha)))
    rw [_root_.Aux.ALOOKUP_cons] at hl
    by_cases hq : loc = loc2
    · rw [if_pos hq] at hl; subst hq; cases hl
      refine ⟨fun h => (by rw [hc] at h; cases h), fun op2 h => ⟨0, ea, eo, hcomp, ?_, ?_⟩⟩
      · rw [_root_.Aux.ALOOKUP_cons, if_pos rfl]
      · rw [_root_.Aux.ALOOKUP_cons, if_neg (fun h => hfl 0 h.symm), _root_.Aux.ALOOKUP_cons, if_pos (by omega)]
    · rw [if_neg hq] at hl
      have hq2 : n ≠ loc2 := by
        intro h
        have := _root_.Aux.ALOOKUP_some_mem _ _ _ hl
        have := hf2 loc2 (List.mem_map.2 ⟨_, this, rfl⟩)
        exact this 0 (by simpa using h)
      obtain ⟨h1, h2⟩ := ih loc2 arity2 e2 md2 hl
      have hsk : ∀ j, loc ≠ j → n ≠ j →
          HOL.ALOOKUP ((loc,arity,ea,md)::(n,arity+1,eo,add_annotation .BVI_Worker md)::ys) j = HOL.ALOOKUP ys j := by
        intro j h1 h2
        rw [_root_.Aux.ALOOKUP_cons, if_neg h1, _root_.Aux.ALOOKUP_cons, if_neg h2]
      refine ⟨fun h => by rw [hsk _ hq hq2]; exact h1 h, fun op h => ?_⟩
      obtain ⟨k, ea, eo, h3, h4, h5⟩ := h2 op h
      have hk : n + 4 * (k+1) = n + 4 + 4*k := by omega
      refine ⟨k+1, ea, eo, by rw [hk]; exact h3, by rw [hsk _ hq hq2]; exact h4, ?_⟩
      rw [hsk (n + 4 * (k+1)) (fun h => hfl (k+1) h.symm) (by omega), hk]; exact h5

theorem each_distinct {xs : List (Nat × Nat × bvi.exp × metadata)} {n m : Nat} {ys : List (Nat × Nat × bvi.exp × metadata)}
    (h : compile_each n xs = (m,ys)) : (xs.map Prod.fst).Nodup → (∀ a ∈ xs.map Prod.fst, free_names n a) →
      (ys.map Prod.fst).Nodup := by
  refine each_ind (fun n xs m ys => (xs.map Prod.fst).Nodup → (∀ a ∈ xs.map Prod.fst, free_names n a) →
      (ys.map Prod.fst).Nodup) ?_ ?_ ?_ xs n m ys h
  · intro n _ _; exact List.nodup_nil
  · intro n loc arity e md xs m ys _ heach ih hd hf
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hd hf ⊢
    refine ⟨?_, ih hd.2 (fun a ha => hf a (Or.inr ha))⟩
    rw [(each_names heach).2]
    rintro (h | ⟨k, h, _⟩)
    · exact hd.1 h
    · exact hf loc (Or.inl rfl) k h.symm
  · intro n loc arity e md xs m ys op ea eo _ _ heach ih hd hf
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hd hf ⊢
    refine ⟨?_, ?_, ih hd.2 (fun a ha => free_add 1 (hf a (Or.inr ha)))⟩
    · rw [(each_names heach).2]
      rintro (h | h | ⟨k, h, _⟩)
      · exact hf loc (Or.inl rfl) 0 (by simpa using h.symm)
      · exact hd.1 h
      · exact hf loc (Or.inl rfl) (k+1) (by rw [h]; show n + 4*(k+1) = _; omega)
    · rw [(each_names heach).2]
      rintro (h | ⟨k, h, _⟩)
      · exact hf n (Or.inr h) 0 (by simp)
      · omega

theorem prog_cases (b : Prop) (n : Nat) (xs : List (Nat × Nat × bvi.exp × metadata)) :
    compile_prog b n xs = compile_each n xs ∨ compile_prog b n xs = (n,xs) := by
  rw [compile_prog]; split <;> simp

theorem each_untouched {xs : List (Nat × Nat × bvi.exp × metadata)} {n m : Nat}
    {ys : List (Nat × Nat × bvi.exp × metadata)} (h : compile_each n xs = (m,ys))
    (loc arity : Nat) (e : bvi.exp) (md : metadata) (hc : check_exp loc arity e = none) :
    free_names n loc → HOL.ALOOKUP xs loc = some (arity,e,md) → HOL.ALOOKUP ys loc = some (arity,e,md) := by
  refine each_ind (fun n xs m ys =>
    free_names n loc → HOL.ALOOKUP xs loc = some (arity,e,md) → HOL.ALOOKUP ys loc = some (arity,e,md))
    ?_ ?_ ?_ xs n m ys h
  · intro n _ h; exact h
  · intro n loc2 arity2 e2 md2 xs m ys _ _ ih hf hl
    rw [_root_.Aux.ALOOKUP_cons] at hl ⊢
    split
    · rename_i hq; rwa [if_pos hq] at hl
    · rename_i hq; rw [if_neg hq] at hl; exact ih hf hl
  · intro n loc2 arity2 e2 md2 xs m ys op ea eo hs _ _ ih hf hl
    rw [_root_.Aux.ALOOKUP_cons] at hl ⊢
    split
    · rename_i hq; rw [if_pos hq] at hl
      cases hl; subst hq; rw [hc] at hs; cases hs
    · rename_i hq; rw [if_neg hq] at hl
      rw [_root_.Aux.ALOOKUP_cons, if_neg (fun h => hf 0 (by simpa using h))]
      exact ih (free_add 1 hf) hl

theorem sub_lookup {α : Type} (s t : HOL.num_map α) (hs : sptree.subspt s t) (k : Nat) (v : α)
    (he : sptree.lookup k s = some v) : sptree.lookup k t = some v := by
  have cen (t : HOL.num_map α) : sptree.lookup 0 t = sptree.spt_center t := by
    cases t <;> simp [sptree.lookup,sptree.spt_center]
  have child (t : HOL.num_map α) (j : Nat) :
      sptree.lookup (2*j+2) t = sptree.lookup j (sptree.spt_left t) ∧
      sptree.lookup (2*j+1) t = sptree.lookup j (sptree.spt_right t) := by
    cases t <;> simp [sptree.spt_left,sptree.spt_right,_root_.Aux.lookup_LN,_root_.Aux.lookup_LS_even,
      _root_.Aux.lookup_LS_odd,_root_.Aux.lookup_BN_even,_root_.Aux.lookup_BN_odd,_root_.Aux.lookup_BS_even,
      _root_.Aux.lookup_BS_odd]
  induction s generalizing t k with
  | LN => simp [_root_.Aux.lookup_LN] at he
  | LS a =>
    rcases _root_.Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [_root_.Aux.lookup_LS_zero] at he
      exact (cen t).trans (he ▸ hs)
    · simp [_root_.Aux.lookup_LS_odd] at he
    · simp [_root_.Aux.lookup_LS_even] at he
  | BN l r il ir =>
    rcases _root_.Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [_root_.Aux.lookup_BN_zero] at he
    · exact (child t j).2.trans (ir _ hs.2 _ ((_root_.Aux.lookup_BN_odd _ _ _).symm.trans he))
    · exact (child t j).1.trans (il _ hs.1 _ ((_root_.Aux.lookup_BN_even _ _ _).symm.trans he))
  | BS l a r il ir =>
    rcases _root_.Aux.key_cases k with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [_root_.Aux.lookup_BS_zero] at he
      exact (cen t).trans (he ▸ hs.1)
    · exact (child t j).2.trans (ir _ hs.2.2 _ ((_root_.Aux.lookup_BS_odd _ _ _ _).symm.trans he))
    · exact (child t j).1.trans (il _ hs.2.1 _ ((_root_.Aux.lookup_BS_even _ _ _ _).symm.trans he))

theorem rel_none {c1 c2 : HOL.num_map (Nat × bvi.exp × metadata)} (h : code_rel c1 c2) {loc arity : Nat}
    {e : bvi.exp} {md : metadata} (hl : sptree.lookup loc c1 = some (arity,e,md))
    (hc : check_exp loc arity e = none) : sptree.lookup loc c2 = some (arity,e,md) :=
  (h loc arity e .Plus md hl).1 hc

theorem rel_some {c1 c2 : HOL.num_map (Nat × bvi.exp × metadata)} (h : code_rel c1 c2) {loc arity : Nat}
    {e : bvi.exp} {md : metadata} {op : assoc_op} (hl : sptree.lookup loc c1 = some (arity,e,md))
    (hc : check_exp loc arity e = some op) : ∃ n eo,
      eo = (rewrite loc n op arity (List.replicate arity .Any) e).2 ∧
      sptree.lookup loc c2 = some (arity,let_wrap arity (id_from_op op) eo,md) ∧
      sptree.lookup n c2 = some (arity+1,eo,add_annotation .BVI_Worker md) := by
  obtain ⟨n, hn⟩ := (h loc arity e op md hl).2 hc
  have := hn _ _ (compile_some n hc)
  exact ⟨n, _, rfl, this.1, this.2⟩

theorem rel_dom {c1 c2 : HOL.num_map (Nat × bvi.exp × metadata)} (h : code_rel c1 c2) {loc arity : Nat}
    {e : bvi.exp} {md : metadata} (hl : sptree.lookup loc c1 = some (arity,e,md)) :
    ∃ e2, sptree.lookup loc c2 = some (arity,e2,md) := by
  cases hc : check_exp loc arity e with
  | none => exact ⟨_, rel_none h hl hc⟩
  | some op => obtain ⟨n, eo, _, h1, _⟩ := rel_some h hl hc; exact ⟨_, h1⟩

theorem ev_vars {κ φ : Type} (env : List bvlSem.v) (s : bviSem.state κ φ) : ∀ (ks : List Nat) (vs : List bvlSem.v),
    ks.map (fun k => env[k]?) = vs.map some →
    bviSem.evaluate (ks.map bvi.exp.Var,env,s) = (.Rval vs,s) := by
  intro ks
  induction ks with
  | nil =>
    intro vs h
    cases vs with
    | nil => exact BviEv.ev_nil _ _
    | cons v vs => simp at h
  | cons k ks ih =>
    intro vs h
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, BviEv.ev_cons, BviEv.ev_Var, h.1]
      simp only
      rw [ih vs h.2]; rfl

theorem ofFn_vars (n : Nat) :
    List.ofFn (n := n) (fun i => bvi.exp.Var i) = (List.range n).map bvi.exp.Var := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem ev_args {κ φ : Type} (vs env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate (List.ofFn (n := vs.length) (fun i => bvi.exp.Var i),vs ++ env,s) = (.Rval vs,s) := by
  rw [ofFn_vars]
  apply ev_vars
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]

theorem ev_id {κ φ : Type} (op : assoc_op) (h : op ≠ .Noop) (env : List bvlSem.v) (s : bviSem.state κ φ) :
    bviSem.evaluate ([id_from_op op],env,s) = (.Rval [op_id_val op],s) := by
  cases op with
  | Plus => exact BviEv.ev_Const 0 (by unfold small_enough_int; decide) env s
  | Times => exact BviEv.ev_Const 1 (by unfold small_enough_int; decide) env s
  | Append => rw [id_from_op, BviEv.ev_Op, BviEv.ev_nil]; simp only [List.reverse_nil, cons_app]; rfl
  | Noop => exact absurd rfl h

theorem ev_wrap {κ φ : Type} (x : bvi.exp) (op : assoc_op) (vs : List bvlSem.v) (s : bviSem.state κ φ)
    (h : op ≠ .Noop) : bviSem.evaluate ([let_wrap vs.length (id_from_op op) x],vs,s) =
      bviSem.evaluate ([x],vs ++ [op_id_val op] ++ vs,s) := by
  have h1 := ev_args vs [] s
  rw [List.append_nil] at h1
  rw [let_wrap, BviEv.ev_Let, BviEv.ev_append, h1]
  simp only
  rw [ev_id op h]

/-! labels -/

open bviProps in
theorem lab_apply (op : assoc_op) (acc : Nat) (x : bvi.exp) (k : Nat) :
    get_code_labels (apply_op op (.Var acc) x) k ↔ get_code_labels x k := by
  rw [apply_op, BviLab.lab_Op]
  have : ¬ closLang.assign_get_code_label (to_op op) k := by
    cases op <;> simp [to_op, closLang.assign_get_code_label, HOL.EMPTY]
  simp [this, BviLab.lab_Var]

open bviProps in
theorem lab_id (op : assoc_op) (k : Nat) : ¬ get_code_labels (id_from_op op) k := by
  cases op <;> simp [id_from_op, dummy, BviLab.lab_Op, BviLab.lab_Var, closLang.assign_get_code_label, HOL.EMPTY]

open bviProps in
theorem lab_wrap (a : Nat) (b c : bvi.exp) (k : Nat) :
    get_code_labels (let_wrap a b c) k ↔ get_code_labels b k ∨ get_code_labels c k := by
  rw [let_wrap, BviLab.lab_Let, ofFn_vars]
  constructor
  · rintro (⟨x, hx, h⟩ | h)
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        exact ((BviLab.lab_Var _ _).1 h).elim
      · rw [List.mem_singleton] at hx; subst hx; exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨b, by simp, h⟩
    · exact Or.inr h

open bviProps in
theorem lab_rewrite (loc n : Nat) (op : assoc_op) (k : Nat) : ∀ x acc ts,
    get_code_labels (rewrite loc n op acc ts x).2 k → k = n ∨ get_code_labels x k := by
  refine (bvi_ind (fun x => ∀ acc ts,
    get_code_labels (rewrite loc n op acc ts x).2 k → k = n ∨ get_code_labels x k)
    (fun _ => True) (fun _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  · intro i acc ts h; rw [rw_Var] at h; exact Or.inr h
  · intro a b c _ hb hc acc ts h
    rw [rw_If] at h
    simp only [BviLab.lab_If] at h ⊢
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · split at h
      · exact (hb _ _ h).imp id (fun h => Or.inr (Or.inl h))
      · rw [lab_apply] at h; exact Or.inr (Or.inr (Or.inl h))
    · split at h
      · exact (hc _ _ h).imp id (fun h => Or.inr (Or.inr h))
      · rw [lab_apply] at h; exact Or.inr (Or.inr (Or.inr h))
  · intro xs x _ hx acc ts h
    rw [rw_Let] at h
    simp only [BviLab.lab_Let] at h ⊢
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · exact (hx _ _ h).imp id Or.inr
  · intro x _ acc ts h
    rw [rw_dflt _ _ _ _ _ _ (Or.inl ⟨x, rfl⟩)] at h; exact Or.inr ((lab_apply _ _ _ _).1 h)
  · intro x hx acc ts h
    rw [rw_Tick] at h
    simp only [BviLab.lab_Tick] at h ⊢; exact hx _ _ h
  · intro t d xs h _ _ acc ts h
    rw [rw_dflt _ _ _ _ _ _ (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))] at h; exact Or.inr ((lab_apply _ _ _ _).1 h)
  · intro l i acc ts h; rw [rw_Force] at h; exact Or.inr h
  · intro o xs _ acc ts h
    by_cases hc : (check_op ts op loc (.Op o xs)).isSome
    · obtain ⟨_, _, t, args, y, _, hxs, hr⟩ := rw_Op_some loc n op acc ts o xs hc
      rw [hr] at h
      simp only [BviLab.lab_Call, BviLab.lab_Op] at h ⊢
      have hm : ∀ z ∈ ([.Call t (some loc) args none,y] : List bvi.exp), z ∈ xs := by
        intro z hz
        rcases hxs with ⟨hxs, _⟩ | hxs <;> subst hxs
        · exact hz
        · simp at hz ⊢; exact hz.symm
      rcases h with h | ⟨e, h, _⟩ | ⟨x, hx, h⟩
      · cases h; exact Or.inl rfl
      · cases h
      · refine Or.inr (Or.inr ?_)
        rcases List.mem_append.1 hx with hx | hx
        · exact ⟨_, hm _ (List.mem_cons_self), (BviLab.lab_Call _ _ _ _ _).2 (Or.inr (Or.inr ⟨x, hx, h⟩))⟩
        · rw [List.mem_singleton] at hx; subst hx
          exact ⟨y, hm y (by simp), (lab_apply _ _ _ _).1 h⟩
    · rw [rw_Op_none _ _ _ _ _ _ _ hc] at h; exact Or.inr ((lab_apply _ _ _ _).1 h)
  · intro r t d xs y _ _ acc ts h
    rw [rw_dflt _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))] at h
    exact Or.inr ((lab_apply _ _ _ _).1 h)
  · intro xs _ acc ts h
    rw [rw_dflt _ _ _ _ _ _ (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))] at h
    exact Or.inr ((lab_apply _ _ _ _).1 h)
  all_goals intros; trivial

open bviProps in
theorem lab_compile {loc n arity : Nat} {e ea eo : bvi.exp} (h : compile_exp loc n arity e = some (ea,eo)) (k : Nat) :
    get_code_labels ea k ∨ get_code_labels eo k → k = n ∨ get_code_labels e k := by
  cases hc : check_exp loc arity e with
  | none => rw [compile_none n hc] at h; cases h
  | some op =>
    rw [compile_some n hc] at h
    cases h
    rw [lab_wrap]
    rintro ((h | h) | h)
    · exact absurd h (lab_id _ _)
    · exact lab_rewrite _ _ _ _ _ _ _ h
    · exact lab_rewrite _ _ _ _ _ _ _ h

open bviProps in
theorem each_good {xs : List (Nat × Nat × bvi.exp × metadata)} {n m : Nat}
    {ys : List (Nat × Nat × bvi.exp × metadata)} (h : compile_each n xs = (m,ys)) (all : HOL.set Nat) :
    (∀ q ∈ xs, ∀ k, get_code_labels q.2.2.1 k → all k) → (∀ j, n + 4*j < m → all (n + 4*j)) →
      ∀ q ∈ ys, ∀ k, get_code_labels q.2.2.1 k → all k := by
  refine each_ind (fun n xs m ys => (∀ q ∈ xs, ∀ k, get_code_labels q.2.2.1 k → all k) →
    (∀ j, n + 4*j < m → all (n + 4*j)) → ∀ q ∈ ys, ∀ k, get_code_labels q.2.2.1 k → all k) ?_ ?_ ?_ xs n m ys h
  · intro n h _; exact h
  · intro n loc arity e md xs m ys _ _ ih h1 h2 q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1 _ (List.mem_cons_self)
    · exact ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) h2 q hq
  · intro n loc arity e md xs m ys op ea eo _ hcomp heach ih h1 h2 q hq
    have hn : all n := by
      have := h2 0
      obtain ⟨⟨j, hj⟩, _⟩ := each_names heach
      exact this (by omega)
    have hl := lab_compile hcomp
    have h0 := h1 _ (List.mem_cons_self)
    rcases List.mem_cons.1 hq with rfl | hq
    · intro k hk
      rcases hl k (Or.inl hk) with rfl | h
      · exact hn
      · exact h0 k h
    rcases List.mem_cons.1 hq with rfl | hq
    · intro k hk
      rcases hl k (Or.inr hk) with rfl | h
      · exact hn
      · exact h0 k h
    · refine ih (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (fun j hj => ?_) q hq
      have := h2 (j+1) (by omega)
      rwa [show n + 4 * (j+1) = n + 4 + 4*j by omega] at this

end Aux.M11PartC.BviTailP
namespace bvi_tailrecProof
open HOL bvi bvi_tailrec bviSem bviProps backend_common

/- HOL4: !ts tt env. (ty_rel env ts \/ ty_rel env tt) /\ LENGTH ts = LENGTH tt ==> ty_rel env (MAP2 decide_ty ts tt) -/
theorem ty_rel_decide_ty : ∀ ts tt env,
    (ty_rel env ts ∨ ty_rel env tt) ∧ ts.length = tt.length →
      ty_rel env (HOL.MAP2 decide_ty ts tt) := by
  intro ts tt env h
  simp only [Aux.M11PartC.BviTailP.ty_iff] at h ⊢
  exact Aux.M11PartC.BviTail.map2_tyR _ _ _ h.2 h.1
/- HOL4: !env ts ws vs. ty_rel env ts /\ ty_rel vs ws ==> ty_rel (vs ++ env) (ws ++ ts) -/
theorem ty_rel_APPEND : ∀ env ts ws vs,
    ty_rel env ts ∧ ty_rel vs ws → ty_rel (vs ++ env) (ws ++ ts) := by
  intro env ts ws vs h
  exact Aux.LIST_REL_append _ _ _ _ _ h.2 h.1
/- HOL4: !xs. LAST1 xs = NONE <=> xs = [] -/
theorem LAST1_thm {α : Type} : ∀ xs : List α, LAST1 xs = none ↔ xs = [] := by
  intro xs
  induction xs with
  | nil => simp [LAST1]
  | cons x xs ih => cases xs with
    | nil => simp [LAST1]
    | cons y ys => simp [LAST1, ih]
/- HOL4: n < LENGTH ts ==> EL n (try_update ty idx ts) = case idx of NONE => EL n ts | SOME m => if n < m then EL n ts else if n > m then EL n ts else if EL n ts = Any \/ EL n ts = ty then ty else EL n ts -/
theorem try_update_EL : n < ts.length →
    HOL.EL n (try_update ty idx ts) =
      match idx with
      | none => HOL.EL n ts
      | some m => if n < m then HOL.EL n ts else if n > m then HOL.EL n ts
          else if HOL.EL n ts = .Any ∨ HOL.EL n ts = ty then ty else HOL.EL n ts := by
  intro h
  rw [Aux.M11PartC.BviTailP.try_EL ty idx ts n h]
  cases idx with
  | none => simp
  | some m =>
    simp only [Option.some.injEq]
    by_cases h1 : n < m
    · rw [if_neg (fun h => by omega), if_pos h1]
    · by_cases h2 : n > m
      · rw [if_neg (fun h => by omega), if_neg h1, if_pos h2]
      · have h3 : m = n := by omega
        rw [if_neg h1, if_neg h2]
        by_cases h4 : HOL.EL n ts = .Any
        · simp [h3, h4]
        · by_cases h5 : HOL.EL n ts = ty <;> simp [h3, h4, h5]
/- HOL4: n < LENGTH ts ==> EL n (try_update ty idx1 (try_update ty idx2 ts)) = case (idx1,idx2) of (NONE,NONE) => EL n ts | (NONE,SOME b) => if n <> b then EL n ts else if EL n ts = Any then ty else EL n ts | (SOME a,NONE) => if n <> a then EL n ts else if EL n ts = Any then ty else EL n ts | (SOME a,SOME b') => if n <> a /\ n <> b' then EL n ts else if EL n ts = Any then ty else EL n ts -/
theorem try_update_twice : n < ts.length →
    HOL.EL n (try_update ty idx1 (try_update ty idx2 ts)) =
      match idx1, idx2 with
      | none, none => HOL.EL n ts
      | none, some b => if n ≠ b then HOL.EL n ts else if HOL.EL n ts = .Any then ty else HOL.EL n ts
      | some a, none => if n ≠ a then HOL.EL n ts else if HOL.EL n ts = .Any then ty else HOL.EL n ts
      | some a, some b => if n ≠ a ∧ n ≠ b then HOL.EL n ts else if HOL.EL n ts = .Any then ty else HOL.EL n ts := by
  intro h
  rw [Aux.M11PartC.BviTailP.try_EL ty idx1 _ n (by rw [Aux.M11PartC.BviTail.try_len]; exact h),
    Aux.M11PartC.BviTailP.try_EL ty idx2 ts n h]
  by_cases h4 : HOL.EL n ts = .Any
  · cases idx1 with
    | none =>
      cases idx2 with
      | none => simp
      | some b => by_cases hb : n = b <;> simp [h4, hb, eq_comm]
    | some a =>
      cases idx2 with
      | none => by_cases hb : n = a <;> simp [h4, hb, eq_comm]
      | some b =>
        have hx : ∀ c : Nat, (c = n) = (n = c) := fun c => propext eq_comm
        simp only [Option.some.injEq, h4, hx]
        by_cases ha : n = a <;> by_cases hb : n = b <;> simp [ha, hb]
        · by_cases ht : ty = .Any <;> simp [ht] <;> intro h1 h2 <;> exact absurd h1 h2
        · by_cases hab : a = b <;> by_cases ht : ty = .Any <;> simp [hab, ht]
  · cases idx1 <;> cases idx2 <;> simp [h4]
/- HOL4: decide_ty ty1 ty2 = ty3 /\ ty3 <> Any <=> ty1 = ty3 /\ ty2 = ty3 /\ ty3 <> Any -/
theorem decide_ty_simp : decide_ty ty1 ty2 = ty3 ∧ ty3 ≠ .Any ↔ ty1 = ty3 ∧ ty2 = ty3 ∧ ty3 ≠ .Any := by
  cases ty1 <;> cases ty2 <;> cases ty3 <;> simp [decide_ty]
/- HOL4: !x xs. v_to_list x = SOME xs ==> list_to_v xs = x -/
theorem list_to_v_imp : ∀ (x : bvlSem.v) (xs : List bvlSem.v), bvlSem.v_to_list x = some xs → bvlSem.list_to_v xs = x :=
  fun x xs h => Aux.M11PartC.BviTail.list_to_v_imp xs x h
/- HOL4: !ts exp env s r t. term_ok_int ts exp /\ ty_rel env ts /\ evaluate ([exp],env,s) = (r,t) ==> s = t /\ ?v. r = Rval [v] /\ (!s. evaluate ([exp],env,s) = (r,s)) /\ ?k. v = Number k -/
theorem term_ok_int_SING : ∀ ts exp env (s : bviSem.state κ φ) r t,
    term_ok_int ts exp ∧ ty_rel env ts ∧ evaluate ([exp], env, s) = (r, t) →
      s = t ∧ ∃ v, r = .Rval [v] ∧ (∀ s0 : bviSem.state κ φ, evaluate ([exp], env, s0) = (r, s0)) ∧ ∃ k, v = .Number k := by
  rintro ts exp env s r t ⟨h1, h2, h3⟩
  obtain ⟨k, hk⟩ := Aux.M11PartC.BviTail.int_val (κ := κ) (φ := φ) exp ts env h1
    ((Aux.M11PartC.BviTailP.ty_iff _ _).1 h2)
  rw [hk] at h3
  cases h3
  exact ⟨rfl, _, rfl, hk, k, rfl⟩
/- HOL4: !ts list exp env s r t. term_ok_any ts list exp /\ ty_rel env ts /\ evaluate ([exp],env,s) = (r,t) ==> s = t /\ ?v. r = Rval [v] /\ (!s. evaluate ([exp],env,s) = (r,s)) /\ (list ==> ?ys. v_to_list v = SOME ys) -/
theorem term_ok_any_SING : ∀ ts (list : Prop) exp env (s : bviSem.state κ φ) r t,
    term_ok_any ts list exp ∧ ty_rel env ts ∧ evaluate ([exp], env, s) = (r, t) →
        s = t ∧ ∃ v, r = .Rval [v] ∧ (∀ s0 : bviSem.state κ φ, evaluate ([exp], env, s0) = (r, s0)) ∧
        (list → ∃ ys, bvlSem.v_to_list v = some ys) := by
  rintro ts list exp env s r t ⟨h1, h2, h3⟩
  obtain ⟨v, hk, hv⟩ := Aux.M11PartC.BviTail.any_val (κ := κ) (φ := φ) exp ts env list h1
    ((Aux.M11PartC.BviTailP.ty_iff _ _).1 h2)
  rw [hk] at h3
  cases h3
  exact ⟨rfl, _, rfl, hk, hv⟩
/- HOL4: !ts ty exp env s r t. term_ok ts ty exp /\ ty_rel env ts /\ evaluate ([exp],env,s) = (r,t) ==> s = t /\ ?v. r = Rval [v] /\ (!s. evaluate ([exp],env,s) = (r,s)) /\ case ty of Int => ?k. v = Number k | List => ?ys. v_to_list v = SOME ys | _ => T -/
theorem term_ok_SING : ∀ ts ty exp env (s : bviSem.state κ φ) r t,
    term_ok ts ty exp ∧ ty_rel env ts ∧ evaluate ([exp], env, s) = (r, t) →
        s = t ∧ ∃ v, r = .Rval [v] ∧ (∀ s0 : bviSem.state κ φ, evaluate ([exp], env, s0) = (r, s0)) ∧
        (match ty with
        | .Int => ∃ k, v = .Number k
        | .List => ∃ ys, bvlSem.v_to_list v = some ys
        | .Any => True) := by
  rintro ts ty exp env s r t ⟨h1, h2, h3⟩
  obtain ⟨v, hk, hv⟩ := Aux.M11PartC.BviTail.ok_val (κ := κ) (φ := φ) exp ts env ty h1
    ((Aux.M11PartC.BviTailP.ty_iff _ _).1 h2)
  rw [hk] at h3
  cases h3
  refine ⟨rfl, _, rfl, hk, ?_⟩
  cases ty with
  | Int => exact hv.1 rfl
  | List => exact hv.2 rfl
  | Any => trivial
/- HOL4: !ts exp extra. term_ok_int ts exp ==> term_ok_int (ts ++ extra) exp -/
theorem term_ok_int_extend : ∀ ts exp extra, term_ok_int ts exp → term_ok_int (ts ++ extra) exp :=
  fun ts exp extra h => Aux.M11PartC.BviTail.int_ext ts extra exp h
/- HOL4: !ts list exp extra. term_ok_any ts list exp ==> term_ok_any (ts ++ extra) list exp -/
theorem term_ok_any_extend : ∀ ts list exp extra, term_ok_any ts list exp → term_ok_any (ts ++ extra) list exp :=
  fun ts list exp extra h => Aux.M11PartC.BviTail.any_ext ts extra exp list h
/- HOL4: !ts ty exp extra. term_ok ts ty exp ==> term_ok (ts ++ extra) ty exp -/
theorem term_ok_extend : ∀ ts ty exp extra, term_ok ts ty exp → term_ok (ts ++ extra) ty exp :=
  fun ts ty exp extra h => Aux.M11PartC.BviTail.ok_ext ts extra ty exp h
/- HOL4: decide_ty ty1 ty2 <> Any ==> ty1 <> Any /\ ty2 <> Any -/
theorem decide_ty_imp : decide_ty ty1 ty2 ≠ .Any → ty1 ≠ .Any ∧ ty2 ≠ .Any := by
  cases ty1 <;> cases ty2 <;> simp [decide_ty]
/- HOL4: (List = op_type op <=> op = Append) /\ (Any = op_type op <=> op = Noop) /\ (Int = op_type op <=> op = Plus \/ op = Times) -/
theorem op_type_simp : (.List = op_type op ↔ op = .Append) ∧ (.Any = op_type op ↔ op = .Noop) ∧ (.Int = op_type op ↔ op = .Plus ∨ op = .Times) := by
  cases op <;> simp [op_type]
/- HOL4: scan_expr ts loc [Op op xs] = [(tt,ty,r,SOME opr)] /\ rewrite loc n op1 acc ts (Op op xs) = (lr,x) ==> op = to_op opr /\ (op1 = opr <=> lr) -/
theorem scan_expr_Op : scan_expr ts loc [.Op op xs] = [(tt,ty,r,some opr)] ∧ rewrite loc n op1 acc ts (.Op op xs) = (lr,x) → op = to_op opr ∧ (op1 = opr ↔ lr) := by
  rintro ⟨h1, h2⟩
  have h1 := Aux.M11PartC.BviTailP.scan_one_eq h1
  obtain ⟨h3, h4, h5⟩ := Aux.M11PartC.BviTailP.scan_Op_some (by rw [h1])
  have h6 := Aux.M11PartC.BviTail.check_from h5
  refine ⟨h6.2.1, ?_⟩
  constructor
  · rintro rfl
    have := (Aux.M11PartC.BviTail.rewrite_scan loc n op1 (.Op op xs) acc ts).2 (by rw [h1])
    rw [h2] at this; exact this
  · intro hl
    by_cases hc : (check_op ts op1 loc (.Op op xs)).isSome
    · rw [← (Aux.M11PartC.BviTail.check_from hc).2.2, h6.2.2]
    · rw [Aux.M11PartC.BviTail.rw_Op_none _ _ _ _ _ _ _ hc] at h2
      cases h2; exact hl.elim
/- HOL4: !exp ts loc ty. (is_rec loc exp ==> ~term_ok ts ty exp) /\ (term_ok ts ty exp ==> ~is_rec loc exp) -/
theorem is_rec_term_ok : ∀ exp ts loc ty, (is_rec loc exp → ¬ term_ok ts ty exp) ∧ (term_ok ts ty exp → ¬ is_rec loc exp) :=
  fun exp ts loc ty => ⟨Aux.M11PartC.BviTail.term_ok_not_rec ts ty loc exp,
    fun h1 h2 => Aux.M11PartC.BviTail.term_ok_not_rec ts ty loc exp h2 h1⟩
/- HOL4: op <> Noop <=> op_type op <> Any -/
theorem op_type_lem : op ≠ .Noop ↔ op_type op ≠ .Any := by
  cases op <;> simp [op_type]
/- HOL4: index_of exp = SOME n <=> exp = Var n -/
theorem index_of_simp : ∀ (exp : bvi.exp) (n : Nat), index_of exp = some n ↔ exp = .Var n := by
  intro exp n
  cases exp <;> simp [index_of]
/- HOL4: !exp ts loc tt ty r ok op. scan_expr ts loc [exp] = [(tt,ty,r,SOME op)] ==> op <> Noop -/
theorem scan_expr_not_Noop {α : Type} : ∀ (exp : bvi.exp) (ts : List v_ty) (loc : Nat)
    (tt : List v_ty) (ty : v_ty) (r : Prop) (ok : α) (op : assoc_op),
    scan_expr ts loc [exp] = [(tt,ty,r,some op)] → op ≠ .Noop := by
  intro exp ts loc tt ty r _ op h
  have h1 := Aux.M11PartC.BviTailP.scan_one_eq h
  exact (((Aux.M11PartC.BviTail.scan_inv loc).1 exp ts).2 op (by rw [h1])).1
/- HOL4: !ts loc xs ys. scan_expr ts loc xs = ys ==> EVERY (λy. LENGTH (FST y) = LENGTH ts) ys -/
theorem scan_expr_LENGTH : ∀ ts loc xs ys, scan_expr ts loc xs = ys → HOL.EVERY (fun y => (y.1).length = ts.length) ys := by
  rintro ts loc xs ys rfl
  rw [_root_.Aux.EVERY_iff]
  intro q hq
  exact (((Aux.M11PartC.BviTail.scan_inv loc).2 xs ts).2 q hq).1
/- HOL4: !ts loc xs ys. scan_expr ts loc xs = ys ==> EVERY (λ(tt,ty,r,opr). case opr of NONE => T | SOME op => ty <> Any ==> op_type op = ty) ys -/
theorem scan_expr_op_type : ∀ ts loc xs ys, scan_expr ts loc xs = ys → HOL.EVERY (fun q => match q.2.2.2 with | none => True | some op => q.2.1 ≠ .Any → op_type op = q.2.1) ys := by
  rintro ts loc xs ys rfl
  rw [_root_.Aux.EVERY_iff]
  intro q hq
  have h := (((Aux.M11PartC.BviTail.scan_inv loc).2 xs ts).2 q hq).2
  split
  · trivial
  · rename_i op hop; exact (h op hop).2
/- HOL4: scan_expr ts loc [Op op xs] = [(tt,ty,r,SOME opr)] ==> op = to_op opr -/
theorem scan_expr_op_same : scan_expr ts loc [.Op op xs] = [(tt,ty,r,some opr)] → op = to_op opr := by
  intro h
  have h1 := Aux.M11PartC.BviTailP.scan_one_eq h
  exact (Aux.M11PartC.BviTail.check_from (Aux.M11PartC.BviTailP.scan_Op_some (by rw [h1])).2.2).2.1
/- HOL4: scan_expr ts loc [Op op xs] = [(tt,ty,r,SOME opr)] ==> IS_SOME (check_op ts opr loc (Op op xs)) -/
theorem scan_expr_check_op : scan_expr ts loc [.Op op xs] = [(tt,ty,r,some opr)] → (check_op ts opr loc (.Op op xs)).isSome := by
  intro h
  have h1 := Aux.M11PartC.BviTailP.scan_one_eq h
  exact (Aux.M11PartC.BviTailP.scan_Op_some (by rw [h1])).2.2
/- HOL4: from_op (to_op opr) = opr -/
theorem from_op_to_op : from_op (to_op opr) = opr := by
  cases opr <;> simp [from_op, to_op]
/- HOL4: !ts loc xs env ys s vs t. ty_rel env ts /\ scan_expr ts loc xs = ys /\ evaluate (xs,env,s) = (Rval vs,t) ==> EVERY (ty_rel env o FST) ys /\ ty_rel vs (MAP (FST o SND) ys) -/
theorem scan_expr_ty_rel {κ φ : Type} : ∀ (ts : List v_ty) (loc : Nat) (xs : List bvi.exp)
    (env : List bvlSem.v) (ys : List scan_result) (s t : bviSem.state κ φ) (vs : List bvlSem.v),
    ty_rel env ts ∧ scan_expr ts loc xs = ys ∧ bviSem.evaluate (xs,env,s) = (.Rval vs,t) →
      HOL.EVERY (fun q => ty_rel env q.1) ys ∧ ty_rel vs (ys.map (fun q => q.2.1)) := by
  rintro ts loc xs env ys s t vs ⟨h1, rfl, h3⟩
  obtain ⟨_, h4, h5⟩ := (Aux.M11PartC.BviTail.scan_ty (κ := κ) (φ := φ) loc).2 xs ts env s t vs
    ((Aux.M11PartC.BviTailP.ty_iff _ _).1 h1) h3
  refine ⟨?_, (Aux.M11PartC.BviTailP.ty_iff _ _).2 h4⟩
  rw [_root_.Aux.EVERY_iff]
  intro q hq
  exact (Aux.M11PartC.BviTailP.ty_iff _ _).2 (h5 q hq)
/- HOL4: check_op ts opr loc exp = SOME expr ==> ?x y. is_rec loc x /\ term_ok ts (op_type opr) y /\ expr = Op (to_op opr) [y;x] /\ (exp = Op (to_op opr) [x;y] \/ exp = Op (to_op opr) [y;x]) -/
theorem check_op_thm : ∀ (ts : List v_ty) (opr : assoc_op) (loc : Nat) (exp expr : bvi.exp),
    check_op ts opr loc exp = some expr → ∃ x y, is_rec loc x ∧ term_ok ts (op_type opr) y ∧ expr = .Op (to_op opr) [y,x] ∧ (exp = .Op (to_op opr) [x,y] ∨ exp = .Op (to_op opr) [y,x]) := by
  intro ts opr loc exp expr h
  obtain ⟨_, x, y, h1, h2, h3, h4⟩ := Aux.M11PartC.BviTail.check_some h
  exact ⟨x, y, h1, h2, h3, h4.imp And.left id⟩
/- HOL4: !loc next op acc ts exp tt ty p exp2 r opr. rewrite loc next op acc ts exp = (p,exp2) /\ op <> Noop /\ scan_expr ts loc [exp] = [(tt,ty,r,opr)] ==> case opr of NONE => ~p | SOME op1 => op = op1 ==> p -/
theorem rewrite_scan_expr : ∀ loc next op acc ts exp tt ty p exp2 r opr, rewrite loc next op acc ts exp = (p,exp2) ∧ op ≠ .Noop ∧ scan_expr ts loc [exp] = [(tt,ty,r,opr)] → (match opr with | none => ¬p | some op1 => op = op1 → p) := by
  rintro loc next op acc ts exp tt ty p exp2 r opr ⟨h1, _, h2⟩
  have h2 := Aux.M11PartC.BviTailP.scan_one_eq h2
  have h3 := Aux.M11PartC.BviTail.rewrite_scan loc next op exp acc ts
  rw [h1, h2] at h3
  cases opr with
  | none => exact h3.1 rfl
  | some op1 => intro h; exact h3.2 (by rw [h])
/- HOL4: optimized_code loc arity exp n c1 op /\ subspt c1 c2 ==> optimized_code loc arity exp n c2 op -/
theorem optimized_code_subspt : ∀ (loc arity n : Nat) (exp : bvi.exp) (c1 c2 : HOL.num_map (Nat × bvi.exp × metadata)) (op : assoc_op),
    optimized_code loc arity exp n c1 op ∧ sptree.subspt c1 c2 → optimized_code loc arity exp n c2 op := by
  rintro loc arity n exp c1 c2 op ⟨⟨ea, eo, md, h1, h2, h3, h4⟩, hs⟩
  exact ⟨ea, eo, md, h1, h2, Aux.M11PartC.BviTailP.sub_lookup _ _ hs _ _ h3,
    Aux.M11PartC.BviTailP.sub_lookup _ _ hs _ _ h4⟩
/- HOL4: code_rel c1 x1 /\ subspt x1 x2 ==> code_rel c1 x2 -/
theorem code_rel_subspt : ∀ (c1 x1 x2 : HOL.num_map (Nat × bvi.exp × metadata)),
    code_rel c1 x1 ∧ sptree.subspt x1 x2 → code_rel c1 x2 := by
  rintro c1 x1 x2 ⟨h, hs⟩ loc arity exp op md hl
  have hs := Aux.M11PartC.BviTailP.sub_lookup _ _ hs
  refine ⟨fun hc => hs _ _ ((h loc arity exp op md hl).1 hc), fun hc => ?_⟩
  obtain ⟨n, hn⟩ := (h loc arity exp op md hl).2 hc
  exact ⟨n, fun ea eo he => ⟨hs _ _ (hn ea eo he).1, hs _ _ (hn ea eo he).2⟩⟩
/- HOL4: !c1 c2. code_rel c1 c2 ==> domain c1 SUBSET domain c2 -/
theorem code_rel_domain : ∀ c1 c2, code_rel c1 c2 → HOL.SUBSET (sptree.domain c1) (sptree.domain c2) := by
  intro c1 c2 h k hk
  obtain ⟨⟨arity, e, md⟩, hl⟩ := (_root_.Aux.domain_iff _ _).1 hk
  obtain ⟨e2, h2⟩ := Aux.M11PartC.BviTailP.rel_dom h hl
  exact (_root_.Aux.domain_iff _ _).2 ⟨_, h2⟩
/- HOL4: !c1 c2 args a exp. code_rel c1 c2 /\ find_code (SOME n) args c1 = SOME (a,exp) ==> find_code (SOME n) args c2 <> NONE -/
theorem code_rel_find_code_SOME : ∀ c1 c2 args a exp,
    code_rel c1 c2 ∧ bvlSem.find_code (some n) args c1 = some (a, exp) →
      bvlSem.find_code (some n) args c2 ≠ none := by
  rintro c1 c2 args a exp ⟨h, hf⟩
  simp only [bvlSem.find_code] at hf ⊢
  split at hf
  · rename_i m x md hl
    split at hf
    · rename_i hm
      obtain ⟨e2, h2⟩ := Aux.M11PartC.BviTailP.rel_dom h hl
      rw [h2]; simp [hm]
    · cases hf
  · cases hf
/- HOL4: !c1 c2 args a exp. code_rel c1 c2 /\ find_code NONE args c1 = SOME (a,exp) ==> find_code NONE args c2 <> NONE -/
theorem code_rel_find_code_NONE : ∀ c1 c2 args a exp,
    code_rel c1 c2 ∧ bvlSem.find_code none args c1 = some (a, exp) →
      bvlSem.find_code none args c2 ≠ none := by
  rintro c1 c2 args a exp ⟨h, hf⟩
  simp only [bvlSem.find_code] at hf ⊢
  split at hf
  · cases hf
  · rename_i hn
    rw [if_neg hn]
    split at hf
    · rename_i l hla
      split at hf
      · rename_i m x md hl
        split at hf
        · rename_i hm
          obtain ⟨e2, h2⟩ := Aux.M11PartC.BviTailP.rel_dom h hl
          rw [h2]; simp [hm]
        · cases hf
      · cases hf
    · cases hf
/- HOL4: !x op vs s r t. op <> Noop ==> evaluate ([let_wrap (LENGTH vs) (id_from_op op) x],vs,s) = evaluate ([x],vs ++ [op_id_val op] ++ vs,s) -/
theorem evaluate_let_wrap {κ φ : Type} : ∀ x op (vs : List bvlSem.v) (s : bviSem.state κ φ),
    op ≠ .Noop →
      evaluate ([let_wrap vs.length (id_from_op op) x], vs, s) =
        evaluate ([x], vs ++ [op_id_val op] ++ vs, s) :=
  fun x op vs s h => Aux.M11PartC.BviTailP.ev_wrap x op vs s h
/- HOL4: !P. (!xs s. (!ys t. list_size exp_size ys < list_size exp_size xs /\ t.clock <= s.clock \/ t.clock < s.clock ==> P ys t) ==> P xs s) ==> !xs s. P xs s -/
theorem evaluate_complete_ind {κ φ : Type} : ∀ P : List bvi.exp → bviSem.state κ φ → Prop,
    (∀ xs s, (∀ ys t,
      (HOL.list_size bvi.exp_size ys < HOL.list_size bvi.exp_size xs ∧ t.clock ≤ s.clock ∨ t.clock < s.clock) → P ys t) → P xs s) →
    ∀ xs s, P xs s := by
  intro P h
  have key : ∀ (c n : Nat) xs (s : bviSem.state κ φ), s.clock = c → HOL.list_size bvi.exp_size xs = n → P xs s := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ihc =>
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
        intro xs s hc hn
        apply h
        intro ys t ht
        by_cases hlt : t.clock < c
        · exact ihc _ hlt _ ys t rfl rfl
        · exact ihn _ (by omega) ys t (by omega) rfl
  exact fun xs s => key _ _ xs s rfl rfl
/- HOL4: !n prog. LENGTH (SND (compile_each n prog)) >= LENGTH prog -/
theorem compile_each_LENGTH : ∀ n prog, (compile_each n prog).2.length ≥ prog.length := by
  intro n prog
  refine Aux.M11PartC.BviTailP.each_ind (fun _ xs _ ys => ys.length ≥ xs.length) ?_ ?_ ?_ prog n _ _ rfl
  · intro n; exact Nat.le_refl _
  · intro _ _ _ _ _ xs _ ys _ _ ih; simp only [List.length_cons]; omega
  · intro _ _ _ _ _ xs _ ys _ _ _ _ _ _ ih; simp only [List.length_cons]; omega
/- HOL4: free_names n name ==> free_names (n + bvl_to_bvi_namespaces) name -/
theorem more_free_names : free_names n name → free_names (n + bvl_to_bvi_namespaces) name := by
  intro h k he
  apply h (k + 1)
  simp [bvl_to_bvi_namespaces] at *
  omega
/- HOL4: free_names n name ==> n <> name -/
theorem is_free_name : free_names n name → n ≠ name := by
  intro h he
  exact h 0 (by simpa using he)
/- HOL4: compile_exp loc next args exp = NONE ==> compile_exp loc (next + bvl_to_bvi_namespaces) args exp = NONE -/
theorem compile_exp_next_addr : ∀ (loc next args : Nat) (exp : bvi.exp), compile_exp loc next args exp = none →
    compile_exp loc (next + bvl_to_bvi_namespaces) args exp = none := by
  intro loc next args exp h
  cases hc : check_exp loc args exp with
  | none => exact Aux.M11PartC.BviTailP.compile_none _ hc
  | some op => rw [Aux.M11PartC.BviTailP.compile_some next hc] at h; cases h
/- HOL4: !xs. EVERY (free_names n o FST) xs ==> EVERY (free_names (n + bvl_to_bvi_namespaces) o FST) xs -/
theorem EVERY_free_names_SUCSUC {α : Type} : ∀ (xs : List (Nat × α)),
    HOL.EVERY (fun q => free_names n q.1) xs →
      HOL.EVERY (fun q => free_names (n + bvl_to_bvi_namespaces) q.1) xs := by
  intro xs h
  induction xs with
  | nil => simp [HOL.EVERY]
  | cons x xs ih =>
    simp only [HOL.EVERY] at h ⊢
    exact ⟨more_free_names h.1, ih h.2⟩
/- HOL4: !n xs n1 ys. compile_each n xs = (n1,ys) ==> ?k. n1 = n + bvl_to_bvi_namespaces * k -/
theorem compile_each_next_mono : ∀ n xs n1 ys, compile_each n xs = (n1,ys) → ∃ k, n1 = n + bvl_to_bvi_namespaces*k :=
  fun _ _ _ _ h => (Aux.M11PartC.BviTailP.each_names h).1
/- HOL4: !next prog prog2 loc exp arity md. free_names next loc /\ lookup loc (fromAList prog) = SOME (arity,exp,md) /\ check_exp loc arity exp = NONE /\ compile_exp loc next arity exp = NONE /\ compile_each next prog = (next1,prog2) ==> lookup loc (fromAList prog2) = SOME (arity,exp,md) -/
theorem compile_each_untouched : ∀ next prog prog2 loc exp arity md,
    free_names next loc ∧ sptree.lookup loc (sptree.fromAList prog) = some (arity,exp,md) ∧
    check_exp loc arity exp = none ∧ compile_exp loc next arity exp = none ∧
    compile_each next prog = (next1,prog2) →
      sptree.lookup loc (sptree.fromAList prog2) = some (arity,exp,md) := by
  rintro next prog prog2 loc exp arity md ⟨h1, h2, h3, _, h5⟩
  rw [_root_.Aux.lookup_fromAList] at h2 ⊢
  exact Aux.M11PartC.BviTailP.each_untouched h5 loc arity exp md h3 h1 h2
/- HOL4: !next prog prog2 loc exp arity. ALL_DISTINCT (MAP FST prog) /\ EVERY (free_names next o FST) prog /\ free_names next loc /\ lookup loc (fromAList prog) = SOME (arity,exp,md) /\ check_exp loc arity exp = SOME op /\ compile_each next prog = (next1,prog2) ==> ?k. !exp_aux exp_opt. compile_exp loc (next + bvl_to_bvi_namespaces * k) arity exp = SOME (exp_aux,exp_opt) ==> lookup loc (fromAList prog2) = SOME (arity,exp_aux,md) /\ lookup (next + bvl_to_bvi_namespaces * k) (fromAList prog2) = SOME (arity + 1,exp_opt,add_annotation BVI_Worker md) -/
theorem compile_each_touched : ∀ next prog prog2 loc exp arity,
    HOL.ALL_DISTINCT (prog.map Prod.fst) ∧ HOL.EVERY (fun q => free_names next q.1) prog ∧ free_names next loc ∧
    sptree.lookup loc (sptree.fromAList prog) = some (arity,exp,md) ∧ check_exp loc arity exp = some op ∧
    compile_each next prog = (next1,prog2) →
      ∃ k, ∀ exp_aux exp_opt,
        compile_exp loc (next + bvl_to_bvi_namespaces * k) arity exp = some (exp_aux,exp_opt) →
          sptree.lookup loc (sptree.fromAList prog2) = some (arity,exp_aux,md) ∧
          sptree.lookup (next + bvl_to_bvi_namespaces * k) (sptree.fromAList prog2) =
            some (arity + 1,exp_opt,add_annotation .BVI_Worker md) := by
  rintro next prog prog2 loc exp arity ⟨_, h2, _, h4, h5, h6⟩
  simp only [_root_.Aux.lookup_fromAList] at h4 ⊢
  obtain ⟨k, ea, eo, h7, h8, h9⟩ := (Aux.M11PartC.BviTailP.each_code h6 h2 loc arity exp md h4).2 _ h5
  refine ⟨k, fun ea2 eo2 h => ?_⟩
  have h := h.symm.trans h7
  cases h
  exact ⟨h8, h9⟩
/- HOL4: !b n xs n1 ys. compile_prog b n xs = (n1,ys) ==> ?k. n1 = n + bvl_to_bvi_namespaces * k -/
theorem compile_prog_next_mono : ∀ b n xs n1 ys, compile_prog b n xs = (n1,ys) → ∃ k, n1 = n + bvl_to_bvi_namespaces*k := by
  intro b n xs n1 ys h
  rcases Aux.M11PartC.BviTailP.prog_cases b n xs with h1 | h1 <;> rw [h1] at h
  · exact (Aux.M11PartC.BviTailP.each_names h).1
  · cases h; exact ⟨0, rfl⟩
/- HOL4: compile_each n xs = (n1,ys) /\ MEM e (MAP FST ys) ==> MEM e (MAP FST xs) \/ n <= e /\ e < n1 /\ (?k. e = n + k * bvl_to_bvi_namespaces) -/
theorem compile_each_MEM : compile_each n xs = (n1,ys) ∧ e ∈ (ys.map Prod.fst) → e ∈ (xs.map Prod.fst) ∨ n ≤ e ∧ e < n1 ∧ ∃ k, e = n + k*bvl_to_bvi_namespaces := by
  rintro ⟨h, he⟩
  refine (((Aux.M11PartC.BviTailP.each_names h).2 e).1 he).imp id ?_
  rintro ⟨k, h1, h2⟩
  exact ⟨by omega, h2, k, by rw [Nat.mul_comm]; exact h1⟩
/- HOL4: compile_prog b n xs = (n1,ys) /\ MEM e (MAP FST ys) ==> MEM e (MAP FST xs) \/ n <= e /\ e < n1 /\ (?k. e = n + k * bvl_to_bvi_namespaces) -/
theorem compile_prog_MEM : compile_prog b n xs = (n1,ys) ∧ e ∈ (ys.map Prod.fst) → e ∈ (xs.map Prod.fst) ∨ n ≤ e ∧ e < n1 ∧ ∃ k, e = n + k*bvl_to_bvi_namespaces := by
  rintro ⟨h, he⟩
  rcases Aux.M11PartC.BviTailP.prog_cases b n xs with h1 | h1 <;> rw [h1] at h
  · exact compile_each_MEM ⟨h, he⟩
  · cases h; exact Or.inl he
/- HOL4: !next xs next' ys. compile_each next xs = (next',ys) /\ MEM x (MAP FST xs) ==> MEM x (MAP FST ys) -/
theorem compile_each_keeps_names : ∀ next xs next' ys, compile_each next xs = (next',ys) ∧ x ∈ xs.map Prod.fst → x ∈ ys.map Prod.fst :=
  fun _ _ _ _ h => ((Aux.M11PartC.BviTailP.each_names h.1).2 _).2 (Or.inl h.2)
/- HOL4: !b next xs next' ys. compile_prog b next xs = (next',ys) /\ MEM x (MAP FST xs) ==> MEM x (MAP FST ys) -/
theorem compile_prog_keeps_names : ∀ b next xs next' ys, compile_prog b next xs = (next',ys) ∧ x ∈ xs.map Prod.fst → x ∈ ys.map Prod.fst := by
  rintro b next xs next' ys ⟨h, he⟩
  rcases Aux.M11PartC.BviTailP.prog_cases b next xs with h1 | h1 <;> rw [h1] at h
  · exact compile_each_keeps_names _ _ _ _ ⟨h, he⟩
  · cases h; exact he
/- HOL4: check_exp loc arity exp = NONE ==> compile_exp loc next arity exp = NONE -/
theorem check_exp_NONE_compile_exp : ∀ (loc arity : Nat) (exp : bvi.exp) (next : Nat), check_exp loc arity exp = none →
    compile_exp loc next arity exp = none :=
  fun _ _ _ next h => Aux.M11PartC.BviTailP.compile_none next h
/- HOL4: check_exp loc arity exp = SOME p ==> ?q. compile_exp loc next arity exp = SOME q -/
theorem check_exp_SOME_compile_exp : ∀ (loc arity : Nat) (exp : bvi.exp) (p : assoc_op) (next : Nat), check_exp loc arity exp = some p →
    ∃ q, compile_exp loc next arity exp = some q :=
  fun _ _ _ _ next h => ⟨_, Aux.M11PartC.BviTailP.compile_some next h⟩
/- HOL4: EVERY (free_names next o FST) prog /\ lookup loc (fromAList prog) = SOME x ==> free_names next loc -/
theorem EVERY_free_names_thm {α : Type} : ∀ (next loc : Nat) (prog : List (Nat × α)) (x : α),
    HOL.EVERY (fun q => free_names next q.1) prog ∧
    sptree.lookup loc (sptree.fromAList prog) = some x → free_names next loc := by
  rintro next loc prog x ⟨h1, h2⟩
  exact (Aux.M11PartC.BviTailP.free_all _ _).1 h1 _
    (List.mem_map.2 ⟨_, Aux.M11PartC.BviTailP.lk_some_mem h2, rfl⟩)
/- HOL4: !xs n ys n1 name. ~MEM name (MAP FST xs) /\ free_names n name /\ compile_each n xs = (n1,ys) ==> ~MEM name (MAP FST ys) /\ free_names n1 name -/
theorem compile_each_intro : ∀ xs n ys n1 name,
    name ∉ xs.map Prod.fst ∧ free_names n name ∧ compile_each n xs = (n1,ys) →
      name ∉ ys.map Prod.fst ∧ free_names n1 name := by
  rintro xs n ys n1 name ⟨h1, h2, h3⟩
  obtain ⟨⟨k, hk⟩, h4⟩ := Aux.M11PartC.BviTailP.each_names h3
  constructor
  · rw [h4]
    rintro (h | ⟨j, h, _⟩)
    · exact h1 h
    · exact h2 j h.symm
  · rw [hk]; exact Aux.M11PartC.BviTailP.free_add k h2
/- HOL4: compile_each n xs = (n1,ys) /\ ALL_DISTINCT (MAP FST xs) /\ EVERY (free_names n o FST) xs ==> ALL_DISTINCT (MAP FST ys) /\ EVERY (free_names n1 o FST) ys -/
theorem compile_each_ALL_DISTINCT : compile_each n xs = (n1,ys) ∧ HOL.ALL_DISTINCT (xs.map Prod.fst) ∧ HOL.EVERY (fun q => free_names n q.1) xs → HOL.ALL_DISTINCT (ys.map Prod.fst) ∧ HOL.EVERY (fun q => free_names n1 q.1) ys := by
  rintro ⟨h1, h2, h3⟩
  rw [_root_.Aux.ALL_DISTINCT_iff] at h2 ⊢
  rw [Aux.M11PartC.BviTailP.free_all] at h3 ⊢
  refine ⟨Aux.M11PartC.BviTailP.each_distinct h1 h2 h3, fun a ha => ?_⟩
  obtain ⟨⟨k, hk⟩, h4⟩ := Aux.M11PartC.BviTailP.each_names h1
  rcases (h4 a).1 ha with h | ⟨j, _, h⟩
  · rw [hk]; exact Aux.M11PartC.BviTailP.free_add k (h3 a h)
  · intro i hi; omega
/- HOL4: compile_prog b n xs = (n1,ys) /\ ALL_DISTINCT (MAP FST xs) /\ EVERY (free_names n o FST) xs ==> ALL_DISTINCT (MAP FST ys) /\ EVERY (free_names n1 o FST) ys -/
theorem compile_prog_ALL_DISTINCT : compile_prog b n xs = (n1,ys) ∧ HOL.ALL_DISTINCT (xs.map Prod.fst) ∧ HOL.EVERY (fun q => free_names n q.1) xs → HOL.ALL_DISTINCT (ys.map Prod.fst) ∧ HOL.EVERY (fun q => free_names n1 q.1) ys := by
  rintro ⟨h, h2⟩
  rcases Aux.M11PartC.BviTailP.prog_cases b n xs with h1 | h1 <;> rw [h1] at h
  · exact compile_each_ALL_DISTINCT ⟨h, h2⟩
  · cases h; exact h2
/- HOL4: state_rel s t ==> t.refs = s.refs /\ t.clock = s.clock /\ t.global = s.global /\ t.ffi = s.ffi -/
theorem state_rel_const {α φ : Type} (s : bviSem.state (Nat × α) φ) (t : bviSem.state α φ) : state_rel s t → t.refs = s.refs ∧ t.clock = s.clock ∧ t.global = s.global ∧ t.ffi = s.ffi := by
  intro h
  rcases h with ⟨hrefs, hclock, harch, hglobal, hffi, hrest⟩
  exact ⟨hrefs, hclock, hglobal, hffi⟩
/- HOL4: state_rel s t ==> state_rel (s with clock := k) (t with clock := k) -/
theorem state_rel_with_clock {α φ : Type} (s : bviSem.state (Nat × α) φ) (t : bviSem.state α φ) (k : Nat) : state_rel s t → state_rel ({s with clock := k}) ({t with clock := k}) := by
  intro h
  rcases h with ⟨hrefs, hclock, harch, hglobal, hffi, hco, hcc, hcode, hns, hinput, hdom, hptr⟩
  simp only [state_rel]
  exact ⟨hrefs, True.intro, harch, hglobal, hffi, hco, hcc, hcode, hns, hinput, hdom, hptr⟩
/- HOL4: state_rel s t ==> code_rel s.code t.code -/
theorem state_rel_code_rel {α φ : Type} (s : bviSem.state (Nat × α) φ) (t : bviSem.state α φ) : state_rel s t → code_rel s.code t.code := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, hcode, _⟩
  exact hcode
/- HOL4: code_rel x y /\ code_rel t s /\ DISJOINT (domain s) (domain y) ==> code_rel (union x t) (union y s) -/
theorem code_rel_union : code_rel x y ∧ code_rel t s ∧ HOL.DISJOINT (sptree.domain s) (sptree.domain y) → code_rel (sptree.union x t) (sptree.union y s) := by
  rintro ⟨h1, h2, h3⟩ loc arity exp op md hl
  rw [_root_.Aux.DISJOINT_iff] at h3
  rw [_root_.Aux.lookup_union] at hl
  have hy : ∀ k v, sptree.lookup k y = some v → sptree.lookup k (sptree.union y s) = some v := by
    intro k v h; rw [_root_.Aux.lookup_union, h]
  have hs : ∀ k v, sptree.lookup k s = some v → sptree.lookup k (sptree.union y s) = some v := by
    intro k v h; rw [_root_.Aux.lookup_union]
    cases hk : sptree.lookup k y with
    | none => exact h
    | some w => exact absurd ⟨(_root_.Aux.domain_iff _ _).2 ⟨_, h⟩, (_root_.Aux.domain_iff _ _).2 ⟨_, hk⟩⟩ (h3 k)
  split at hl
  · rename_i v hv
    cases hl
    refine ⟨fun hc => hy _ _ ((h1 loc arity exp op md hv).1 hc), fun hc => ?_⟩
    obtain ⟨n, hn⟩ := (h1 loc arity exp op md hv).2 hc
    exact ⟨n, fun ea eo he => ⟨hy _ _ (hn ea eo he).1, hy _ _ (hn ea eo he).2⟩⟩
  · refine ⟨fun hc => hs _ _ ((h2 loc arity exp op md hl).1 hc), fun hc => ?_⟩
    obtain ⟨n, hn⟩ := (h2 loc arity exp op md hl).2 hc
    exact ⟨n, fun ea eo he => ⟨hs _ _ (hn ea eo he).1, hs _ _ (hn ea eo he).2⟩⟩
/- HOL4: namespace_rel x y /\ namespace_rel t s /\ DISJOINT (domain s) (domain y) ==> namespace_rel (union x t) (union y s) -/
theorem namespace_rel_union {α : Type} : namespace_rel x y ∧ namespace_rel t s ∧ HOL.DISJOINT (sptree.domain s) (sptree.domain y) → namespace_rel (sptree.union x t) (sptree.union y s) := by
  rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, _⟩
  have hu : ∀ {β : Type} (p q : HOL.num_map β) n, n ∈ sptree.domain (sptree.union p q) ↔
      n ∈ sptree.domain p ∨ n ∈ sptree.domain q := by
    intro _ p q n
    simp only [_root_.Aux.mem_domain, _root_.Aux.lookup_union]
    cases sptree.lookup n p <;> simp
  have c2 : ∀ n, n ∈ sptree.domain (sptree.union x t) ∧ bvl_num_stubs ≤ n → ¬ in_ns_2 n := by
    rintro n ⟨h, hn⟩
    rcases (hu _ _ _).1 h with h | h
    · exact a2 n ⟨h, hn⟩
    · exact b2 n ⟨h, hn⟩
  refine ⟨?_, c2, ?_⟩
  · rintro n ⟨h, hn⟩
    split
    · rename_i hi; exact fun h => c2 n ⟨h, hn⟩ hi
    · rename_i hi
      rcases (hu _ _ _).1 h with h | h
      · have := a1 n ⟨h, hn⟩; rw [if_neg hi] at this; exact (hu _ _ _).2 (Or.inl this)
      · have := b1 n ⟨h, hn⟩; rw [if_neg hi] at this; exact (hu _ _ _).2 (Or.inr this)
  · rintro n ⟨h, hn⟩
    rcases (hu _ _ _).1 h with h | h
    · exact (hu _ _ _).2 (Or.inl (a3 n ⟨h, hn⟩))
    · exact (hu _ _ _).2 (Or.inr (b3 n ⟨h, hn⟩))
/- HOL4: compile_each next prog = (next1,prog2) /\ ALL_DISTINCT (MAP FST prog) /\ EVERY (free_names next o FST) prog ==> code_rel (fromAList prog) (fromAList prog2) -/
theorem compile_each_code_rel : compile_each next prog = (next1,prog2) ∧ HOL.ALL_DISTINCT (prog.map Prod.fst) ∧ HOL.EVERY (fun q => free_names next q.1) prog → code_rel (sptree.fromAList prog) (sptree.fromAList prog2) := by
  rintro ⟨h1, _, h3⟩ loc arity exp op md hl
  simp only [_root_.Aux.lookup_fromAList] at hl ⊢
  have h := Aux.M11PartC.BviTailP.each_code h1 h3 loc arity exp md hl
  refine ⟨h.1, fun hc => ?_⟩
  obtain ⟨k, ea, eo, h7, h8, h9⟩ := h.2 op hc
  refine ⟨next + 4*k, fun ea2 eo2 he => ?_⟩
  have he := he.symm.trans h7
  cases he
  exact ⟨h8, h9⟩
/- HOL4: compile_each next prog = (next1,prog2) /\ next MOD bvl_to_bvi_namespaces = 2 /\ bvl_num_stubs <= next /\ EVERY ($~ o (λn. n MOD bvl_to_bvi_namespaces = 2) o FST) (FILTER ($<= bvl_num_stubs o FST) prog) ==> namespace_rel (fromAList prog) (fromAList prog2) -/
theorem compile_each_namespace_rel : compile_each next prog = (next1,prog2) ∧ next % bvl_to_bvi_namespaces = 2 ∧ bvl_num_stubs ≤ next ∧ HOL.EVERY (fun n => ¬ (n.1 % bvl_to_bvi_namespaces = 2)) (HOL.FILTER (fun q => bvl_num_stubs ≤ q.1) prog) → namespace_rel (sptree.fromAList prog) (sptree.fromAList prog2) := by
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨_, h5⟩ := Aux.M11PartC.BviTailP.each_names h1
  have h2 : next % 4 = 2 := h2
  rw [_root_.Aux.EVERY_iff, _root_.Aux.FILTER_eq] at h4
  have h6 : ∀ n, n ∈ sptree.domain (sptree.fromAList prog) ∧ bvl_num_stubs ≤ n → ¬ in_ns_2 n := by
    rintro n ⟨h, hn⟩
    rw [Aux.M11PartC.BviTailP.dom_fa] at h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact h4 q (List.mem_filter.2 ⟨hq, by simpa using hn⟩)
  refine ⟨?_, h6, ?_⟩
  · rintro n ⟨h, hn⟩
    split
    · rename_i hi; exact fun h => h6 n ⟨h, hn⟩ hi
    · rename_i hi
      rw [Aux.M11PartC.BviTailP.dom_fa] at h ⊢
      rcases (h5 n).1 h with h | ⟨k, h, _⟩
      · exact h
      · exfalso; apply hi; show n % 4 = 2; omega
  · rintro n ⟨h, hn⟩
    rw [Aux.M11PartC.BviTailP.dom_fa] at h ⊢
    rcases (h5 n).1 h with h | ⟨k, h, _⟩
    · exact h
    · omega
end bvi_tailrecProof
namespace Aux.M11PartC.BviTailP
open HOL bvi bvi_tailrec backend_common bvi_tailrecProof
open semanticPrimitives (result error_result Rval Rerr Rabort Rraise Rtype_error Rtimeout_error)
open Aux.M11PartC.BviTail Aux.M11PartC.BviSim

/-! the state relation is a simulation relation -/

theorem rel_tr {α φ : Type} {s : bviSem.state (Nat × α) φ} {t : bviSem.state α φ} (h : state_rel s t) :
    BviTr.tr t s = t := by
  obtain ⟨h1, h2, h3, h4, h5, _, _, _, _, _, _, h12⟩ := h
  cases t
  simp only at h1 h2 h3 h4 h5 h12
  subst h1 h2 h3 h4 h5 h12
  rfl

theorem rel_upd {α φ : Type} {s s2 : bviSem.state (Nat × α) φ} {t : bviSem.state α φ} (h : state_rel s t)
    (h2 : s2 = BviTr.tr s s2) : state_rel s2 (BviTr.tr t s2) := by
  obtain ⟨_, _, _, _, _, h6, h7, h8, h9, h10, h11, _⟩ := h
  have e1 : s2.compile_oracle = s.compile_oracle := congrArg (fun q => q.compile_oracle) h2
  have e2 : s2.compile = s.compile := congrArg (fun q => q.compile) h2
  have e3 : s2.code = s.code := congrArg (fun q => q.code) h2
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [e1]; exact h6
  · rw [e2]; exact h7
  · rw [e3]; exact h8
  · rw [e3]; exact h9
  · rw [e1]; exact h10
  · rw [e1]; exact h11

theorem inst_inv {κ φ : Type} {vs : List bvlSem.v} {s s2 : bviSem.state κ φ} {v : bvlSem.v}
    (h : bviSem.do_install (α := bviSem.exn_or_ret) vs s = Rval (v,s2)) :
    ∃ v1 v2 bytes data cfg k x rest cfg', vs = [v1,v2,.Number (Int.ofNat data.length)] ∧
      bvlSem.v_to_mlstring s.refs v1 = some bytes ∧ bvlSem.v_to_words v2 = some data ∧
      s.compile_oracle 0 = (cfg,(k,x)::rest) ∧ (∀ p ∈ (k,x)::rest, ¬ sptree.domain s.code p.1) ∧
      (((k,x)::rest).map Prod.fst).Nodup ∧ s.compile cfg ((k,x)::rest) = some (bytes,data,cfg') ∧
      (s.compile_oracle 1).1 = cfg' ∧ v = .CodePtr k ∧
      s2 = {s with
              code := sptree.union s.code (sptree.fromAList ((k,x)::rest))
              compile_oracle := fun n => s.compile_oracle (n+1)
              ptr_eq_oracle := fun n => s.ptr_eq_oracle (n+1)} := by
  unfold bviSem.do_install at h
  split at h
  · split at h
    · rename_i v1 v2 vl2 _ _ bytes data hb hd
      split at h
      · cases h
      · rename_i hv
        have hv := Classical.not_not.1 hv
        subst hv
        rcases ho : s.compile_oracle 0 with ⟨cfg,progs⟩
        rw [ho] at h
        simp only at h
        split at h
        · rename_i hdis
          split at h
          · rename_i bytes' data' cfg' k x rest hcomp
            split at h
            · rename_i hq
              obtain ⟨rfl, rfl, hq⟩ := hq
              simp only [semanticPrimitives.result.Rval.injEq, Prod.mk.injEq] at h
              exact ⟨v1, v2, bytes, data, cfg, k, x, rest, cfg', rfl, hb, hd, rfl, hdis.1, hdis.2, hcomp, hq,
                h.1.symm, h.2.symm⟩
            · cases h
          · cases h
        · cases h
    · cases h
  · cases h

theorem inst_err {κ φ : Type} {vs : List bvlSem.v} {s : bviSem.state κ φ} {e}
    (h : bviSem.do_install (α := bviSem.exn_or_ret) vs s = Rerr e) : e = Rabort Rtype_error := by
  unfold bviSem.do_install at h
  dsimp +zetaHave only at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

theorem inst_run {κ φ : Type} {s : bviSem.state κ φ} {v1 v2 : bvlSem.v} {bytes data cfg k x rest cfg'}
    (hb : bvlSem.v_to_mlstring s.refs v1 = some bytes) (hd : bvlSem.v_to_words v2 = some data)
    (ho : s.compile_oracle 0 = (cfg,(k,x)::rest)) (h1 : ∀ p ∈ (k,x)::rest, ¬ sptree.domain s.code p.1)
    (h2 : (((k,x)::rest).map Prod.fst).Nodup) (hc : s.compile cfg ((k,x)::rest) = some (bytes,data,cfg'))
    (h3 : (s.compile_oracle 1).1 = cfg') :
    bviSem.do_install (α := bviSem.exn_or_ret) [v1,v2,.Number (Int.ofNat data.length)] s =
      Rval (.CodePtr k,{s with
              code := sptree.union s.code (sptree.fromAList ((k,x)::rest))
              compile_oracle := fun n => s.compile_oracle (n+1)
              ptr_eq_oracle := fun n => s.ptr_eq_oracle (n+1)}) := by
  unfold bviSem.do_install
  rw [ho]
  simp only [hb, hd]
  rw [if_neg (fun h => h rfl), if_pos ⟨h1, h2⟩, hc]
  simp only
  rw [if_pos (by simp only [true_and]; exact h3)]

theorem co_at {α β γ : Type} (f : Nat → β → Nat × γ) (co : Nat → (Nat × α) × β) (i : Nat) {a b p}
    (h : co i = ((a,b),p)) : backendProps.state_co f co i = (b,(f a p).2) := by
  unfold backendProps.state_co; rw [h]

theorem each_head (n k : Nat) (x : Nat × bvi.exp × metadata) (rest : List (Nat × Nat × bvi.exp × metadata)) :
    ∃ y rest2, (compile_each n ((k,x)::rest)).2 = (k,y)::rest2 := by
  obtain ⟨arity, e, md⟩ := x
  cases hc : check_exp k arity e with
  | none => rw [compile_cons_none n md rest hc]; exact ⟨_, _, rfl⟩
  | some op =>
    obtain ⟨ea, eo, _, h⟩ := compile_cons_some n md rest hc
    rw [h]; exact ⟨_, _, rfl⟩

theorem dom_union {β : Type} (p q : HOL.num_map β) (n : Nat) :
    n ∈ sptree.domain (sptree.union p q) ↔ n ∈ sptree.domain p ∨ n ∈ sptree.domain q := by
  simp only [_root_.Aux.mem_domain, _root_.Aux.lookup_union]
  cases sptree.lookup n p <;> simp

theorem rel_install {α φ : Type} {s s2 : bviSem.state (Nat × α) φ} {t : bviSem.state α φ} {vs v}
    (h : state_rel s t) (hi : bviSem.do_install (α := bviSem.exn_or_ret) vs s = Rval (v,s2)) :
    ∃ t2, bviSem.do_install (α := bviSem.exn_or_ret) vs t = Rval (v,t2) ∧ state_rel s2 t2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  obtain ⟨v1, v2, bytes, data, ⟨next,cfg⟩, k, x, rest, ⟨next1,cfg1⟩, rfl, hb, hd, ho, hdis, hnd, hc, hcfg, rfl, rfl⟩ :=
    inst_inv hi
  -- the compiled program
  obtain ⟨y, rest2, hy⟩ := each_head next k x rest
  have hin := h10 0
  rw [ho] at hin
  simp only at hin
  obtain ⟨i1, i2, i3, i4, i5⟩ := hin
  have i5' : next % 4 = 2 := i5
  have he : compile_each next ((k,x)::rest) = ((compile_each next ((k,x)::rest)).1,(k,y)::rest2) := by rw [← hy]
  -- the compiler
  rw [h7] at hc
  simp only [backendProps.state_cc] at hc
  rw [hy] at hc
  split at hc
  · cases hc
  rename_i bytes' data' cfg' hc2
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl, hn1, rfl⟩ := hc
  rw [hn1] at he
  -- the names of the compiled program
  obtain ⟨⟨j, hj⟩, hnames⟩ := each_names he
  have hfree := (free_all _ _).1 i1
  have i3' : ∀ n, n ∈ ((k,x)::rest).map Prod.fst → bvl_num_stubs ≤ n → ¬ n % 4 = 2 := by
    rw [_root_.Aux.EVERY_iff, _root_.Aux.FILTER_eq] at i3
    intro n hn hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hn
    exact i3 q (List.mem_filter.2 ⟨hq, by simpa using hs⟩)
  have hdis2 : ∀ n, n ∈ ((k,y)::rest2).map Prod.fst → ¬ n ∈ sptree.domain t.code := by
    intro n hn hd2
    rcases (hnames n).1 hn with h | ⟨i, h, _⟩
    · have hs : ¬ n ∈ sptree.domain s.code := by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
        exact hdis q hq
      by_cases hst : bvl_num_stubs ≤ n
      · have := h9.1 n ⟨hd2, hst⟩
        split at this
        · rename_i hq; exact i3' n h hst hq
        · exact hs this
      · exact hs (h9.2.2 n ⟨hd2, by omega⟩)
    · have := h11 n ⟨hd2, by show n % 4 = 2; omega⟩
      rw [ho] at this
      simp only at this
      omega
  have hDIS : HOL.DISJOINT (sptree.domain (sptree.fromAList ((k,y)::rest2))) (sptree.domain t.code) := by
    rw [_root_.Aux.DISJOINT_iff]
    rintro n ⟨ha, hb⟩
    exact hdis2 n ((dom_fa _ _).1 ha) hb
  have hto : t.compile_oracle 0 = (cfg,(k,y)::rest2) := by
    rw [h6, co_at _ _ _ ho, hy]
  refine ⟨_, inst_run (by rw [h1]; exact hb) hd hto ?_ ?_ hc2 ?_, ?_⟩
  · intro p hp
    exact hdis2 p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
  · exact (_root_.Aux.ALL_DISTINCT_iff _).1 (compile_each_ALL_DISTINCT ⟨he, i2, i1⟩).1
  · rw [h6]; exact congrArg Prod.snd hcfg
  · refine ⟨h1, h2, h3, h4, h5, ?_, h7, ?_, ?_, ?_, ?_, ?_⟩
    · simp only; rw [h6]; rfl
    · exact code_rel_union ⟨h8, compile_each_code_rel ⟨he, i2, i1⟩, hDIS⟩
    · exact namespace_rel_union (α := Unit) ⟨h9, compile_each_namespace_rel ⟨he, i5, i4, i3⟩, hDIS⟩
    · intro n; exact h10 (n+1)
    · rintro n ⟨hn, hm⟩
      have hm : n % 4 = 2 := hm
      show n < (s.compile_oracle 1).1.1
      rw [hcfg]
      show n < next1
      rcases (dom_union _ _ _).1 hn with h | h
      · have := h11 n ⟨h, hm⟩
        rw [ho] at this
        simp only at this
        omega
      · rcases (hnames n).1 ((dom_fa _ _).1 h) with h | ⟨_, _, h⟩
        · have := free_mod i5' (hfree n h) hm
          omega
        · exact h
    · simp only; rw [h12]

theorem idv_eq (op : assoc_op) : op_id_val op = idv op := by cases op <;> rfl

theorem rel_sim {α φ : Type} : Sim (κ := Nat × α) (κ' := α) (φ := φ) state_rel where
  clk h := h.2.1
  refs h := h.1
  setclk k h := state_rel_with_clock _ _ k h
  app := by
    intro s t op vs v s2 h hd
    by_cases h1 : op = .Install
    · subst h1
      rw [bviSem.do_app, if_pos rfl] at hd ⊢
      exact rel_install h hd
    · by_cases h2 : ∃ n, op = .Label n
      · obtain ⟨n, rfl⟩ := h2
        rw [BviTr.label_app] at hd ⊢
        split at hd
        · rename_i hc
          cases hd
          rw [if_pos ⟨hc.1, code_rel_domain _ _ (state_rel_code_rel _ _ h) _ hc.2⟩]
          exact ⟨t, rfl, h⟩
        · cases hd
      · have h3 := BviTr.app_tr op h1 (fun n hn => h2 ⟨n, hn⟩) vs t s
        rw [rel_tr h, hd] at h3
        exact ⟨_, h3, rel_upd h (BviTr.app_state op h1 vs s s2 v hd)⟩
  err := by
    intro s t op vs e h hd he
    by_cases h1 : op = .Install
    · subst h1
      rw [bviSem.do_app, if_pos rfl] at hd
      exact absurd (inst_err hd) he
    · by_cases h2 : ∃ n, op = .Label n
      · obtain ⟨n, rfl⟩ := h2
        rw [BviTr.label_app] at hd
        split at hd <;> cases hd
        exact absurd rfl he
      · have h3 := BviTr.app_tr op h1 (fun n hn => h2 ⟨n, hn⟩) vs t s
        rw [rel_tr h, hd] at h3
        exact h3
  code := by
    intro s t loc arity x md h hl
    have h := state_rel_code_rel _ _ h
    cases hc : check_exp loc arity x with
    | none => exact Or.inl (rel_none h hl hc)
    | some op =>
      obtain ⟨n, eo, he, h1, h2⟩ := rel_some h hl hc
      obtain ⟨f1, f2, f3⟩ := check_facts hc
      subst he
      refine Or.inr ⟨op, n, _, md, h1, ⟨f1, f2, f3, _, h2⟩, ?_⟩
      intro vs u hv
      subst hv
      rw [ev_wrap _ _ _ _ f1, idv_eq]

/-! the semantics of two related programs -/

theorem sem_sim {κ κ' φ : Type} {SR : bviSem.state κ φ → bviSem.state κ' φ → Prop} (H : Sim SR)
    (hffi : ∀ s t, SR s t → t.ffi = s.ffi) (io : ffi.ffi_state φ)
    (code code2 : HOL.num_map (Nat × bvi.exp × metadata)) (co co2 cc cc2) (pe : Nat → Nat → Prop)
    (aw : asm.arch_width) (start : Nat)
    (h : ∀ k, SR (bviSem.initial_state io code co cc pe aw k) (bviSem.initial_state io code2 co2 cc2 pe aw k))
    (hF : bviSem.semantics io code co cc pe aw start ≠ .Fail) :
    bviSem.semantics io code co cc pe aw start = bviSem.semantics io code2 co2 cc2 pe aw start := by
  have hn : ¬ ∃ k e, (bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none],[],
      bviSem.initial_state io code co cc pe aw k)).1 = Rerr e ∧ e ≠ Rabort Rtimeout_error ∧
      (∀ f, e ≠ Rabort (.Rffi_error f)) := by
    intro hc
    apply hF
    unfold bviSem.semantics
    exact if_pos hc
  have key : ∀ k,
      (bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none],[],bviSem.initial_state io code2 co2 cc2 pe aw k)).1 =
      (bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none],[],bviSem.initial_state io code co cc pe aw k)).1 ∧
      (bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none],[],bviSem.initial_state io code2 co2 cc2 pe aw k)).2.ffi =
      (bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none],[],bviSem.initial_state io code co cc pe aw k)).2.ffi := by
    intro k
    rcases he : bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none],[],
      bviSem.initial_state io code co cc pe aw k) with ⟨r,t⟩
    have hr : r ≠ TE := by
      rintro rfl
      exact hn ⟨k, _, by rw [he], by simp, by simp⟩
    obtain ⟨t', h1, h2⟩ := sim_list H _ _ [] [] _ r t (h k) (List.prefix_refl _) he hr
    rw [h1]
    exact ⟨rfl, hffi _ _ h2⟩
  have hn2 : ¬ ∃ k e, (bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none],[],
      bviSem.initial_state io code2 co2 cc2 pe aw k)).1 = Rerr e ∧ e ≠ Rabort Rtimeout_error ∧
      (∀ f, e ≠ Rabort (.Rffi_error f)) := by
    rintro ⟨k, e, h1, h2⟩
    rw [(key k).1] at h1
    exact hn ⟨k, e, h1, h2⟩
  unfold bviSem.semantics
  simp only
  rw [if_neg hn, if_neg hn2]
  have g : ∀ (a b : Option ffi.behaviour) (x y : ffi.behaviour), a = b → x = y →
      (match a with | some r => r | none => x) = (match b with | some r => r | none => y) := by
    rintro a _ x _ rfl rfl; rfl
  refine g _ _ _ _ (congrArg option_some (funext fun res => propext ?_)) (by simp only [(key _).2])
  · constructor
    · rintro ⟨k, s, r, o, h1, h2, h3⟩
      have hk := key k
      rw [h1] at hk
      refine ⟨k, _, r, o, Prod.ext hk.1 rfl, h2, ?_⟩
      simp only at hk ⊢
      rw [hk.2]; exact h3
    · rintro ⟨k, s, r, o, h1, h2, h3⟩
      have hk := key k
      rw [h1] at hk
      refine ⟨k, _, r, o, Prod.ext hk.1.symm rfl, h2, ?_⟩
      simp only at hk ⊢
      rw [← hk.2]; exact h3

/-! the compiler with the optimisation switched off -/

/-- same code; the oracle and the compiler carry an unused name -/
def offRel {α φ : Type} (b : Prop) (s : bviSem.state (Nat × α) φ) (t : bviSem.state α φ) : Prop :=
  BviTr.tr t s = t ∧ t.compile_oracle = backendProps.state_co (compile_prog b) s.compile_oracle ∧
  s.compile = backendProps.state_cc (compile_prog b) t.compile ∧ t.code = s.code

theorem off_sim {α φ : Type} (b : Prop) (hb : ¬ b) : Sim (κ := Nat × α) (κ' := α) (φ := φ) (offRel b) where
  clk h := (congrArg (fun q => q.clock) h.1).symm
  refs h := (congrArg (fun q => q.refs) h.1).symm
  setclk := by
    rintro s t k ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, h3, h4⟩
    have := congrArg (fun q : bviSem.state α φ => {q with clock := k}) h1
    exact this
  app := by
    rintro s t op vs v s2 ⟨h1, h2, h3, h4⟩ hd
    by_cases hi : op = .Install
    · subst hi
      rw [bviSem.do_app, if_pos rfl] at hd ⊢
      obtain ⟨v1, v2, bytes, data, ⟨next,cfg⟩, k, x, rest, ⟨next1,cfg1⟩, rfl, hb1, hd1, ho, hdis, hnd, hc, hcfg, rfl, rfl⟩ :=
        inst_inv hd
      have hp : ∀ n xs, compile_prog b n xs = (n,xs) := fun n xs => by rw [compile_prog, if_neg hb]
      rw [h3] at hc
      simp only [backendProps.state_cc, hp] at hc
      split at hc
      · cases hc
      rename_i bytes' data' cfg' hc2
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      have hr : t.refs = s.refs := (congrArg (fun q => q.refs) h1).symm
      have hq : t.ptr_eq_oracle = s.ptr_eq_oracle := (congrArg (fun q => q.ptr_eq_oracle) h1).symm
      refine ⟨_, inst_run (by rw [hr]; exact hb1) hd1 (cfg := cfg) (x := x) (rest := rest) ?_ ?_ hnd hc2 ?_, ?_⟩
      · rw [h2, co_at _ _ _ ho, hp]
      · rw [h4]; exact hdis
      · rw [h2]; exact congrArg Prod.snd hcfg
      · refine ⟨?_, ?_, h3, ?_⟩
        · have := congrArg (fun q : bviSem.state α φ => {q with
              code := sptree.union t.code (sptree.fromAList ((k,x)::rest))
              compile_oracle := fun n => t.compile_oracle (n+1)
              ptr_eq_oracle := fun n => q.ptr_eq_oracle (n+1)}) h1
          exact this
        · simp only; rw [h2]; rfl
        · simp only; rw [h4]
    · by_cases hl : ∃ n, op = .Label n
      · obtain ⟨n, rfl⟩ := hl
        rw [BviTr.label_app] at hd ⊢
        split at hd
        · rename_i hc
          cases hd
          rw [if_pos ⟨hc.1, by rw [h4]; exact hc.2⟩]
          exact ⟨t, rfl, h1, h2, h3, h4⟩
        · cases hd
      · have h5 := BviTr.app_tr op hi (fun n hn => hl ⟨n, hn⟩) vs t s
        rw [h1, hd] at h5
        have h6 := BviTr.app_state op hi vs s s2 v hd
        have e1 : s2.compile_oracle = s.compile_oracle := congrArg (fun q => q.compile_oracle) h6
        have e2 : s2.compile = s.compile := congrArg (fun q => q.compile) h6
        have e3 : s2.code = s.code := congrArg (fun q => q.code) h6
        exact ⟨_, h5, rfl, by rw [e1]; exact h2, by rw [e2]; exact h3, by rw [e3]; exact h4⟩
  err := by
    rintro s t op vs e ⟨h1, _⟩ hd he
    by_cases hi : op = .Install
    · subst hi
      rw [bviSem.do_app, if_pos rfl] at hd
      exact absurd (inst_err hd) he
    · by_cases h2 : ∃ n, op = .Label n
      · obtain ⟨n, rfl⟩ := h2
        rw [BviTr.label_app] at hd
        split at hd <;> cases hd
        exact absurd rfl he
      · have h3 := BviTr.app_tr op hi (fun n hn => h2 ⟨n, hn⟩) vs t s
        rw [h1, hd] at h3
        exact h3
  code := by
    rintro s t loc arity x md ⟨_, _, _, h4⟩ hl
    left; rw [h4]; exact hl

/-- the initial states are related -/
theorem init_rel {α φ : Type} (next : Nat) (prog : List (Nat × Nat × bvi.exp × metadata))
    (co : Nat → ((Nat × α) × List (Nat × Nat × bvi.exp × metadata)))
    (cc : α → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × α))
    (ffi0 : ffi.ffi_state φ) (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k : Nat)
    (h1 : input_condition next prog)
    (h2 : ∀ n next (cfg : α) (prog : List (Nat × Nat × bvi.exp × metadata)), co n = ((next,cfg),prog) →
      input_condition next prog)
    (h3 : ∀ n, n ∈ ((compile_each next prog).2.map Prod.fst) ∧ n % bvl_to_bvi_namespaces = 2 → n < (co 0).1.1) :
    state_rel (bviSem.initial_state ffi0 (sptree.fromAList prog) co (backendProps.state_cc compile_each cc) pe aw k)
      (bviSem.initial_state ffi0 (sptree.fromAList (compile_each next prog).2)
        (backendProps.state_co compile_each co) cc pe aw k) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := h1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, compile_each_code_rel ⟨rfl, i2, i1⟩,
    compile_each_namespace_rel ⟨rfl, i5, i4, i3⟩, ?_, ?_, rfl⟩
  · intro n; exact h2 n _ _ _ rfl
  · rintro n ⟨hn, hm⟩
    exact h3 n ⟨(dom_fa _ _).1 hn, hm⟩

end Aux.M11PartC.BviTailP
namespace bvi_tailrecProof
open HOL bvi bvi_tailrec bviSem bviProps backend_common

/- HOL4: input_condition next prog /\ (!n next cfg prog. co n = ((next,cfg),prog) ==> input_condition next prog) /\ (!n. n IN MAP FST (SND (compile_each next prog)) /\ n MOD bvl_to_bvi_namespaces = 2 ==> n < FST(FST(co 0))) /\ evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi0 (fromAList prog) co (state_cc compile_each cc) pe aw k) = (r,s) /\ r <> Rerr (Rabort Rtype_error) ==> ?s2. evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi0 (fromAList (SND (compile_each next prog))) (state_co compile_each co) cc pe aw k) = (r,s2) /\ state_rel s s2 -/
theorem evaluate_compile_each {α φ : Type}
    (next : Nat) (prog : List (Nat × Nat × bvi.exp × metadata))
    (co : Nat → ((Nat × α) × List (Nat × Nat × bvi.exp × metadata)))
    (cc : α → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × α))
    (ffi0 : ffi.ffi_state φ) (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k start : Nat)
    (r : bvi_result) (s : bviSem.state (Nat × α) φ) :
    input_condition next prog ∧
    (∀ n next (cfg : α) (prog : List (Nat × Nat × bvi.exp × metadata)), co n = ((next,cfg),prog) → input_condition next prog) ∧
    (∀ n, n ∈ ((compile_each next prog).2.map Prod.fst) ∧ n % bvl_to_bvi_namespaces = 2 → n < (co 0).1.1) ∧
    evaluate ([.Call 0 (some start) [] none], [],
      bviSem.initial_state ffi0 (sptree.fromAList prog) co (backendProps.state_cc compile_each cc) pe aw k) = (r,s) ∧
    r ≠ .Rerr (.Rabort .Rtype_error) →
      ∃ s2, evaluate ([.Call 0 (some start) [] none], [],
        bviSem.initial_state ffi0 (sptree.fromAList (compile_each next prog).2)
          (backendProps.state_co compile_each co) cc pe aw k) = (r,s2) ∧ state_rel s s2 := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  exact Aux.M11PartC.BviSim.sim_list Aux.M11PartC.BviTailP.rel_sim _ _ [] [] _ r s
    (Aux.M11PartC.BviTailP.init_rel next prog co cc ffi0 pe aw k h1 h2 h3) (List.prefix_refl _) h4 h5
/- HOL4: input_condition n prog /\ (!k n cfg prog. co k = ((n,cfg),prog) ==> input_condition n prog) /\ (!k. MEM k (MAP FST prog2) /\ k MOD bvl_to_bvi_namespaces = 2 ==> k < FST(FST(co 0))) /\ SND (compile_each n prog) = prog2 /\ semantics ffi (fromAList prog) co (state_cc compile_each cc) pe aw start <> Fail ==> semantics ffi (fromAList prog) co (state_cc compile_each cc) pe aw start = semantics ffi (fromAList prog2) (state_co compile_each co) cc pe aw start -/
theorem compile_each_semantics {α φ : Type}
    (n : Nat) (prog prog2 : List (Nat × Nat × bvi.exp × metadata))
    (co : Nat → ((Nat × α) × List (Nat × Nat × bvi.exp × metadata)))
    (cc : α → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × α))
    (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) :
    input_condition n prog ∧
    (∀ k n (cfg : α) (prog : List (Nat × Nat × bvi.exp × metadata)), co k = ((n,cfg),prog) → input_condition n prog) ∧
    (∀ k, k ∈ prog2.map Prod.fst ∧ k % bvl_to_bvi_namespaces = 2 → k < (co 0).1.1) ∧
    (compile_each n prog).2 = prog2 ∧
    bviSem.semantics ffi (sptree.fromAList prog) co (backendProps.state_cc compile_each cc) pe aw start ≠ .Fail →
      bviSem.semantics ffi (sptree.fromAList prog) co (backendProps.state_cc compile_each cc) pe aw start =
        bviSem.semantics ffi (sptree.fromAList prog2) (backendProps.state_co compile_each co) cc pe aw start := by
  rintro ⟨h1, h2, h3, rfl, h5⟩
  exact Aux.M11PartC.BviTailP.sem_sim Aux.M11PartC.BviTailP.rel_sim (fun s t h => (state_rel_const s t h).2.2.2)
    ffi _ _ _ _ _ _ pe aw start
    (fun k => Aux.M11PartC.BviTailP.init_rel n prog co cc ffi pe aw k h1 h2 h3) h5
/- HOL4: input_condition n prog /\ (!k n cfg prog. co k = ((n,cfg),prog) ==> input_condition n prog) /\ (!k. MEM k (MAP FST prog2) /\ k MOD bvl_to_bvi_namespaces = 2 ==> k < FST(FST(co 0))) /\ SND (compile_prog b n prog) = prog2 /\ semantics ffi (fromAList prog) co (state_cc (compile_prog b) cc) pe aw start <> Fail ==> semantics ffi (fromAList prog) co (state_cc (compile_prog b) cc) pe aw start = semantics ffi (fromAList prog2) (state_co (compile_prog b) co) cc pe aw start -/
theorem compile_prog_semantics {α φ : Type}
    (b : Prop) (n : Nat) (prog prog2 : List (Nat × Nat × bvi.exp × metadata))
    (co : Nat → ((Nat × α) × List (Nat × Nat × bvi.exp × metadata)))
    (cc : α → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List word64 × α))
    (ffi : ffi.ffi_state φ) (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) :
    input_condition n prog ∧
    (∀ k n (cfg : α) (prog : List (Nat × Nat × bvi.exp × metadata)), co k = ((n,cfg),prog) → input_condition n prog) ∧
    (∀ k, k ∈ prog2.map Prod.fst ∧ k % bvl_to_bvi_namespaces = 2 → k < (co 0).1.1) ∧
    (compile_prog b n prog).2 = prog2 ∧
    bviSem.semantics ffi (sptree.fromAList prog) co (backendProps.state_cc (compile_prog b) cc) pe aw start ≠ .Fail →
      bviSem.semantics ffi (sptree.fromAList prog) co (backendProps.state_cc (compile_prog b) cc) pe aw start =
        bviSem.semantics ffi (sptree.fromAList prog2) (backendProps.state_co (compile_prog b) co) cc pe aw start := by
  by_cases hb : b
  · have hp : compile_prog b = compile_each := by funext n xs; rw [compile_prog, if_pos hb]
    rw [hp]
    exact compile_each_semantics n prog prog2 co cc ffi pe aw start
  · rintro ⟨_, _, _, h4, h5⟩
    rw [compile_prog, if_neg hb] at h4
    simp only at h4
    subst h4
    exact Aux.M11PartC.BviTailP.sem_sim (Aux.M11PartC.BviTailP.off_sim b hb)
      (fun s t h => (congrArg (fun q => q.ffi) h.1).symm) ffi _ _ _ _ _ _ pe aw start
      (fun k => ⟨rfl, rfl, rfl, rfl⟩) h5
/- HOL4: !next1 code1 next2 code2. compile_each next1 code1 = (next2,code2) ==> set (MAP FST code1) UNION {next1 + k * bvl_to_bvi_namespaces | k | next1 + k * bvl_to_bvi_namespaces < next2} = set (MAP FST code2) /\ next1 <= next2 -/
theorem compile_each_labels : ∀ next1 code1 next2 code2,
    compile_each next1 code1 = (next2,code2) →
      HOL.UNION (HOL.LIST_TO_SET (code1.map Prod.fst))
          (fun x => ∃ k, x = next1 + k * bvl_to_bvi_namespaces ∧ next1 + k * bvl_to_bvi_namespaces < next2) =
        HOL.LIST_TO_SET (code2.map Prod.fst) ∧ next1 ≤ next2 := by
  intro next1 code1 next2 code2 h
  obtain ⟨⟨k, hk⟩, h2⟩ := Aux.M11PartC.BviTailP.each_names h
  refine ⟨_root_.Aux.set_ext fun x => ?_, by omega⟩
  show (x ∈ _ ∨ ∃ k, x = next1 + k * 4 ∧ next1 + k * 4 < next2) ↔ x ∈ _
  rw [h2]
  refine or_congr Iff.rfl (exists_congr fun j => ?_)
  constructor <;> (rintro ⟨h1, h2⟩; constructor <;> omega)
/- HOL4: !loc next op arity foo exp bar exp_opt. rewrite loc next op arity foo exp = (bar,exp_opt) ==> get_code_labels exp_opt SUBSET next INSERT get_code_labels exp -/
theorem get_code_labels_rewrite : ∀ (loc next arity acc : Nat) (op : assoc_op) (foo : List v_ty)
    (exp exp_opt : bvi.exp) (bar : Prop),
    rewrite loc next op arity foo exp = (bar,exp_opt) →
      HOL.SUBSET (get_code_labels exp_opt) (HOL.INSERT next (get_code_labels exp)) := by
  intro loc next arity _ op foo exp exp_opt bar h k hk
  have := Aux.M11PartC.BviTailP.lab_rewrite loc next op k exp arity foo
  rw [h] at this
  exact this hk
/- HOL4: !a b c. get_code_labels (let_wrap a b c) = get_code_labels b UNION get_code_labels c -/
theorem get_code_labels_let_wrap : ∀ (a : Nat) (b c : bvi.exp),
    get_code_labels (let_wrap a b c) = HOL.UNION (get_code_labels b) (get_code_labels c) :=
  fun a b c => _root_.Aux.set_ext fun k => Aux.M11PartC.BviTailP.lab_wrap a b c k
/- HOL4: !loc next arity exp exp_aux exp_opt. compile_exp loc next arity exp = SOME (exp_aux,exp_opt) ==> get_code_labels exp_aux UNION get_code_labels exp_opt SUBSET next INSERT get_code_labels exp -/
theorem get_code_labels_compile_exp : ∀ (loc next arity : Nat) (exp exp_aux exp_opt : bvi.exp),
    compile_exp loc next arity exp = some (exp_aux,exp_opt) →
      HOL.SUBSET (HOL.UNION (get_code_labels exp_aux) (get_code_labels exp_opt))
        (HOL.INSERT next (get_code_labels exp)) :=
  fun _ _ _ _ _ _ h k hk => Aux.M11PartC.BviTailP.lab_compile h k hk
/- HOL4: !n c n2 c2. compile_each n c = (n2,c2) /\ BIGUNION (set (MAP (get_code_labels o FST o SND o SND) c)) SUBSET all /\ {n + k * bvl_to_bvi_namespaces | k | n + k * bvl_to_bvi_namespaces < n2} SUBSET all ==> BIGUNION (set (MAP (get_code_labels o FST o SND o SND) c2)) SUBSET all -/
theorem compile_each_good_code_labels : ∀ n c n2 c2,
    compile_each n c = (n2,c2) ∧
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (c.map (fun q => get_code_labels q.2.2.1)))) all ∧
    HOL.SUBSET (fun x => ∃ k, x = n + k * bvl_to_bvi_namespaces ∧ x < n2) all →
      HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (c2.map (fun q => get_code_labels q.2.2.1)))) all := by
  rintro n c n2 c2 ⟨h1, h2, h3⟩ k hk
  obtain ⟨q, hq, hk⟩ := (Aux.M11PartC.BviLab.bigunion_iff _ _ _).1 hk
  refine Aux.M11PartC.BviTailP.each_good h1 all ?_ ?_ q hq k hk
  · intro q hq k hk
    exact h2 k ((Aux.M11PartC.BviLab.bigunion_iff _ _ _).2 ⟨q, hq, hk⟩)
  · intro j hj
    exact h3 _ ⟨j, by rw [Nat.mul_comm]; rfl, hj⟩
/- HOL4: !b n c n2 c2. compile_prog b n c = (n2,c2) /\ BIGUNION (set (MAP (get_code_labels o FST o SND o SND) c)) SUBSET all /\ {n + k * bvl_to_bvi_namespaces | k | n + k * bvl_to_bvi_namespaces < n2} SUBSET all ==> BIGUNION (set (MAP (get_code_labels o FST o SND o SND) c2)) SUBSET all -/
theorem compile_prog_good_code_labels : ∀ b n c n2 c2,
    compile_prog b n c = (n2,c2) ∧
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (c.map (fun q => get_code_labels q.2.2.1)))) all ∧
    HOL.SUBSET (fun x => ∃ k, x = n + k * bvl_to_bvi_namespaces ∧ x < n2) all →
      HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (c2.map (fun q => get_code_labels q.2.2.1)))) all := by
  rintro b n c n2 c2 ⟨h, h2⟩
  rcases Aux.M11PartC.BviTailP.prog_cases b n c with h1 | h1 <;> rw [h1] at h
  · exact compile_each_good_code_labels n c n2 c2 ⟨h, h2⟩
  · cases h; exact h2.1
/- HOL4: do_app (to_op op) vs s = Rval (r,t) ==> t = s -/
theorem do_app_to_op_state {κ φ : Type} : ∀ (op : assoc_op) (vs : List bvlSem.v)
    (s t : bviSem.state κ φ) (r : bvlSem.v),
    do_app (to_op op) vs s = .Rval (r,t) → t = s :=
  fun op vs s t r h => (Aux.M11PartC.BviTail.op_inv op vs s t r h).1
/- HOL4: do_app_aux op vs s = res /\ state_rel s t /\ op <> Install /\ (!n. op <> Label n) ==> ?res'. do_app_aux op vs t = res' /\ OPTREL (OPTREL ($= ### state_rel)) res res' -/
theorem state_rel_do_app_aux {α φ : Type} (op : closLang.op) (vs : List bvlSem.v)
    (s : bviSem.state (Nat × α) φ) (t : bviSem.state α φ)
    (res : Option (Option (bvlSem.v × bviSem.state (Nat × α) φ))) :
    do_app_aux op vs s = res ∧ state_rel s t ∧ op ≠ .Install ∧ (∀ n, op ≠ .Label n) →
      ∃ res' : Option (Option (bvlSem.v × bviSem.state α φ)), do_app_aux op vs t = res' ∧
        HOL.OPTREL (HOL.OPTREL
          (fun p : bvlSem.v × bviSem.state (Nat × α) φ =>
            fun q : bvlSem.v × bviSem.state α φ => p.1 = q.1 ∧ state_rel p.2 q.2)) res res' := by
  rintro ⟨rfl, h1, h2, h3⟩
  refine ⟨_, rfl, ?_⟩
  have h4 := Aux.M11PartC.BviTr.aux_app op h3 vs t s
  have h5 := Aux.M11PartC.BviTr.aux_app op h3 vs s s
  rw [Aux.M11PartC.BviTailP.rel_tr h1] at h4
  rw [Aux.M11PartC.BviTr.tr_self] at h5
  rw [h4]
  rcases h : do_app_aux op vs s with _|_|⟨v,s2⟩
  · trivial
  · trivial
  · rw [h] at h5
    simp only [Aux.M11PartC.BviTr.mapA, Option.map, Option.some.injEq, Prod.mk.injEq, true_and] at h5
    exact ⟨rfl, Aux.M11PartC.BviTailP.rel_upd h1 h5⟩
/- HOL4: do_app op vs s = Rval (r,s') /\ state_rel s t /\ op <> Install /\ (!n. op <> Label n) ==> ?t'. do_app op vs t = Rval (r,t') /\ state_rel s' t' -/
theorem state_rel_do_app {α φ : Type} (op : closLang.op) (vs : List bvlSem.v)
    (s : bviSem.state (Nat × α) φ) (t : bviSem.state α φ) (s' : bviSem.state (Nat × α) φ)
    (r : bvlSem.v) :
    do_app op vs s = .Rval (r,s') ∧ state_rel s t ∧ op ≠ .Install ∧ (∀ n, op ≠ .Label n) →
      ∃ t', do_app op vs t = .Rval (r,t') ∧ state_rel s' t' := by
  rintro ⟨h1, h2, _, _⟩
  exact Aux.M11PartC.BviTailP.rel_sim.app h2 h1
/- HOL4: do_app op vs s = Rerr e /\ state_rel s t /\ op <> Install /\ (!n. op <> Label n) /\ (!n. op <> BlockOp (Build n)) ==> do_app op vs t = Rerr e -/
theorem state_rel_do_app_err {α φ : Type} (op : closLang.op) (vs : List bvlSem.v)
    (s : bviSem.state (Nat × α) φ) (t : bviSem.state α φ)
    (e : semanticPrimitives.error_result exn_or_ret) :
    do_app op vs s = .Rerr e ∧ state_rel s t ∧ op ≠ .Install ∧ (∀ n, op ≠ .Label n) ∧
      (∀ n, op ≠ .BlockOp (.Build n)) → do_app op vs t = .Rerr e := by
  rintro ⟨h1, h2, h3, h4, _⟩
  have h5 := Aux.M11PartC.BviTr.app_tr op h3 h4 vs t s
  rw [Aux.M11PartC.BviTailP.rel_tr h2, h1] at h5
  exact h5
/- HOL4: !xs s env1 r t opt s' acc env2 loc ts ty. evaluate (xs,env1,s) = (r,t) /\ env_rel ty opt acc env1 env2 /\ state_rel s s' /\ ty_rel env1 ts /\ (opt ==> LENGTH xs = 1) /\ r <> Rerr (Rabort Rtype_error) ==> ?t'. evaluate (xs,env2,s') = (r,t') /\ state_rel t t' /\ (opt ==> !op n exp arity md. lookup loc s.code = SOME (arity,exp,md) /\ optimized_code loc arity exp n s'.code op /\ (?op1 tt ty r. scan_expr ts loc [HD xs] = [(tt,ty,r,SOME op1)] /\ ty <> Any /\ op1 <> Noop /\ op_type op1 = op_type op) ==> (?rrr t1 t2. evaluate ([SND (rewrite loc n op acc ts (HD xs))],env2,s') = (rrr,t1) /\ evaluate ([apply_op op (Var acc) (HD xs)],env2,s') = (rrr,t2) /\ state_rel t t1 /\ state_rel t t2) -/
theorem evaluate_rewrite_tail : ∀ xs (s : bviSem.state (Nat × α) φ) env1 r (t : bviSem.state (Nat × α) φ)
    opt (s' : bviSem.state α φ) acc env2 loc ts ty,
    evaluate (xs, env1, s) = (r, t) ∧ env_rel ty opt acc env1 env2 ∧ state_rel s s' ∧
    ty_rel env1 ts ∧ (opt → xs.length = 1) ∧ r ≠ .Rerr (.Rabort .Rtype_error) →
      ∃ t', evaluate (xs, env2, s') = (r, t') ∧ state_rel t t' ∧
        (opt → ∀ op n exp arity md,
          sptree.lookup loc s.code = some (arity, exp, md) ∧
          optimized_code loc arity exp n s'.code op ∧
          op_type op = ty ∧
          (∃ op1 tt ty r,
            scan_expr ts loc [HOL.HD xs] = [(tt,ty,r,some op1)] ∧ ty ≠ .Any ∧ op1 ≠ .Noop ∧
              op_type op1 = op_type op) →
            let q := rewrite loc n op acc ts (HOL.HD xs)
            ∃ rrr t1 t2,
              evaluate ([q.2], env2, s') = (rrr, t1) ∧
              evaluate ([apply_op op (.Var acc) (HOL.HD xs)], env2, s') = (rrr, t2) ∧
              state_rel t t1 ∧ state_rel t t2) := by
  rintro xs s env1 r t opt s' acc env2 loc ts ty ⟨h1, ⟨h2, h3⟩, h4, h5, h6, h7⟩
  have h2 := (_root_.Aux.isPREFIX_iff _ _).1 h2
  have h5 := (Aux.M11PartC.BviTailP.ty_iff _ _).1 h5
  have H := Aux.M11PartC.BviTailP.rel_sim (α := α) (φ := φ)
  obtain ⟨t', h8, h9⟩ := Aux.M11PartC.BviSim.sim_list H xs s env1 env2 s' r t h4 h2 h1 h7
  refine ⟨t', h8, h9, ?_⟩
  rintro ho op n exp arity md ⟨h10, ⟨ea, eo, md2, h11, h12, _, h13⟩, rfl, op1, tt, ty1, rr, h14, h15, _, h16⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (h6 ho)
  simp only [HOL.HD] at h14 ⊢
  obtain ⟨rfl, h17, h18⟩ := h3 ho
  obtain ⟨f1, f2, f3⟩ := Aux.M11PartC.BviTailP.check_facts h12
  have h14 := Aux.M11PartC.BviTailP.scan_one_eq h14
  have hty : ty1 = op_type op := by
    rw [← h16]
    exact ((((Aux.M11PartC.BviTail.scan_inv loc).1 x ts).2 op1 (by rw [h14])).2 (by rw [h14]; exact h15) |>.trans
      (by rw [h14])).symm
  have ha := Aux.M11PartC.BviTailP.el_get _ _ h17
  have hta : Aux.M11PartC.BviTail.tyOk (op_type op) (HOL.EL env1.length env2) := by
    cases op with
    | Plus => exact ⟨fun _ => h18, fun h => (by cases h)⟩
    | Times => exact ⟨fun _ => h18, fun h => (by cases h)⟩
    | Append => exact ⟨fun h => (by cases h), fun _ => h18⟩
    | Noop => exact absurd rfl f1
  rw [Aux.M11PartC.BviTailP.compile_some n h12] at h11
  cases h11
  obtain ⟨t1, h19, h20⟩ := (Aux.M11PartC.BviSim.sim H s x).2 env1 env2 s' r t loc n op arity exp md ts _ op1 h4 h2 ha
    f1 hta h5 h10 ⟨f1, f2, f3, _, h13⟩ (by rw [h14]) (by rw [h14]; exact hty) h1 h7
  obtain ⟨t2, h21, h22⟩ := Aux.M11PartC.BviSim.apply_sim (Aux.M11PartC.BviSim.sim H s x).1 h4 h2 ha f1 hta h1 h7
    (by
      rintro v rfl
      have := ((Aux.M11PartC.BviTail.scan_ty loc).1 x ts env1 s t v h5 h1).2
      rw [h14] at this
      rwa [← hty])
  exact ⟨_, t1, t2, h19, h21, h20, h22⟩


end bvi_tailrecProof
