import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Misc.Misc
import CakeML.Aux.M11PartA.Basic
import CakeML.Aux.M11PartA.Bvi
import CakeML.Aux.M11PartE.Basic
import CakeML.Aux.M11PartE.Labels
import CakeML.Aux.M11PartE.Subst
import CakeML.Aux.M11PartE.Bounds
import CakeML.Aux.M11PartE.Rewrite
import CakeML.Aux.M11PartE.Extract
import CakeML.Aux.M11PartE.Pure
import CakeML.Aux.M11PartE.Inl
import CakeML.Aux.M11PartE.Eval
import CakeML.Aux.M11PartE.Sizes
import CakeML.Aux.M11PartE.Refs
import CakeML.Aux.M11PartE.Init
import CakeML.Aux.M11PartE.Semantics
import CakeML.Aux.M11PartE.Fill
import CakeML.Aux.M11PartE.Finalise
import CakeML.Aux.M11PartE.Effect
import CakeML.Aux.M11PartE.Inr
import CakeML.Aux.M11PartE.Wrap
import CakeML.Aux.M11PartE.Main

open Classical
noncomputable section
namespace bvi_tmcProof
open HOL bvi bvi_tmc bviSem bviProps bvlSem backend_common

/- HOL4: in_ns_3 = λn. n MOD bvl_to_bvi_namespaces = 3 -/
def in_ns_3 (n : Nat) : Prop := n % bvl_to_bvi_namespaces = 3

/- HOL4: v_rel is the inductive relation on values preserving numbers, words, blocks, code pointers and mapped references. -/
mutual
  inductive v_rel : HOL.fmap Nat Nat → bvlSem.v → bvlSem.v → Prop
    | Number {f} (i : Int) : v_rel f (.Number i) (.Number i)
    | Word64 {f} (w : HOL.word64) : v_rel f (.Word64 w) (.Word64 w)
    | Block {f} (n : Nat) (xs ys : List bvlSem.v) : v_rel_list f xs ys → v_rel f (.Block n xs) (.Block n ys)
    | CodePtr {f} (n : Nat) : v_rel f (.CodePtr n) (.CodePtr n)
    | RefPtr {f} (b : Prop) (n m : Nat) : HOL.FLOOKUP f n = some m → v_rel f (.RefPtr b n) (.RefPtr b m)
  inductive v_rel_list : HOL.fmap Nat Nat → List bvlSem.v → List bvlSem.v → Prop
    | Nil {f} : v_rel_list f [] []
    | Cons {f} (x y : bvlSem.v) (xs ys : List bvlSem.v) : v_rel f x y → v_rel_list f xs ys → v_rel_list f (x::xs) (y::ys)
end

/- HOL4: ref_rel relates byte arrays, value arrays and thunks while preserving their values. -/
inductive ref_rel : HOL.fmap Nat Nat → bvlSem.ref bvlSem.v → bvlSem.ref bvlSem.v → Prop
  | ByteArray {f} (b : Prop) (bs : List HOL.word8) : ref_rel f (.ByteArray b bs) (.ByteArray b bs)
  | ValueArray {f} (xs ys : List bvlSem.v) : HOL.LIST_REL (v_rel f) xs ys → ref_rel f (.ValueArray xs) (.ValueArray ys)
  | Thunk {f} (tm : ast.thunk_mode) (x y : bvlSem.v) : v_rel f x y → ref_rel f (.Thunk tm x) (.Thunk tm y)

/- HOL4: env_rel opt f env1 env2 ⇔ ∃xs ys. env2 = xs ++ ys ∧ LIST_REL (v_rel f) env1 xs ∧ (opt ⇒ LENGTH ys = 2 ∧ ∃hole_ptr hole_idx. EL 0 ys = RefPtr F hole_ptr ∧ EL 1 ys = Number hole_idx ∧ small_enough_int hole_idx) -/
def env_rel (opt : Prop) (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v) : Prop :=
  ∃ xs ys, env2 = xs ++ ys ∧ HOL.LIST_REL (v_rel f) env1 xs ∧
    (opt → ys.length = 2 ∧ ∃ hole_ptr hole_idx, HOL.EL 0 ys = .RefPtr False hole_ptr ∧ HOL.EL 1 ys = .Number hole_idx ∧ small_enough_int hole_idx)

/- HOL4: no_mutcons_op op ⇔ ∀tag i. op ≠ MemOp (MutCons tag i) -/
def no_mutcons_op (op : closLang.op) : Prop := ∀ tag i, op ≠ .MemOp (.MutCons tag i)

/- HOL4: no_mutcons recursively holds for every expression except MutCons operations, with all child expressions satisfying it. -/
inductive no_mutcons : bvi.exp → Prop
  | var (n) : no_mutcons (.Var n)
  | if_ (a b c) : no_mutcons a → no_mutcons b → no_mutcons c → no_mutcons (.If a b c)
  | let_ (xs e) : (∀ x ∈ xs, no_mutcons x) → no_mutcons e → no_mutcons (.Let xs e)
  | raise_ (e) : no_mutcons e → no_mutcons (.Raise e)
  | tick_ (e) : no_mutcons e → no_mutcons (.Tick e)
  | call_ (n d xs h) : (∀ x ∈ xs, no_mutcons x) → (∀ e, h = some e → no_mutcons e) → no_mutcons (.Call n d xs h)
  | force_ (n m) : no_mutcons (.Force n m)
  | letcall_ (r t d xs e) : (∀ x ∈ xs, no_mutcons x) → no_mutcons e → no_mutcons (.LetCall r t d xs e)
  | return_ (xs) : (∀ x ∈ xs, no_mutcons x) → no_mutcons (.Return xs)
  | op_ (op xs) : no_mutcons_op op → (∀ x ∈ xs, no_mutcons x) → no_mutcons (.Op op xs)

/- HOL4: code_rel c1 c2 ⇔ ∀loc arity exp md. lookup loc c1 = SOME (arity,exp,md) ⇒ no_mutcons exp ∧ ∃n. (compile_exp loc n arity exp = NONE ⇒ lookup loc c2 = SOME (arity,exp,md)) ∧ ∀wrap work. compile_exp loc n arity exp = SOME (wrap,work) ⇒ lookup loc c2 = SOME (arity,wrap,md) ∧ lookup n c2 = SOME (arity+2,work,add_annotation BVI_Worker md) -/
def code_rel (c1 c2 : HOL.num_map (Nat × bvi.exp × metadata)) : Prop :=
  ∀ loc arity exp md, sptree.lookup loc c1 = some (arity, exp, md) →
    no_mutcons exp ∧ ∃ n, (bvi_tmc.compile_exp loc n arity exp = none → sptree.lookup loc c2 = some (arity, exp, md)) ∧
      ∀ wrap work, bvi_tmc.compile_exp loc n arity exp = some (wrap, work) →
        sptree.lookup loc c2 = some (arity, wrap, md) ∧ sptree.lookup n c2 = some (arity + 2, work, add_annotation .BVI_Worker md)

/- HOL4: free_names n name ⇔ ∀k. n + bvl_to_bvi_namespaces*k ≠ name -/
def free_names (n name : Nat) : Prop := ∀ k, n + bvl_to_bvi_namespaces * k ≠ name

/- HOL4: namespace_rel c1 c2 is the namespace allocation relation. -/
def namespace_rel {α : Type} (c1 c2 : HOL.num_map α) : Prop :=
  (∀ n, n ∈ sptree.domain c2 ∧ bvl_num_stubs ≤ n → if in_ns_3 n then n ∉ sptree.domain c1 else n ∈ sptree.domain c1) ∧
  (∀ n, n ∈ sptree.domain c1 ∧ bvl_num_stubs ≤ n → ¬ in_ns_3 n) ∧
  (∀ n, n ∈ sptree.domain c2 ∧ n < bvl_num_stubs → n ∈ sptree.domain c1)

/- HOL4: input_condition next prog ⇔ EVERY (free_names next ∘ FST) prog ∧ EVERY (no_mutcons ∘ FST ∘ SND ∘ SND) prog ∧ ALL_DISTINCT (MAP FST prog) ∧ EVERY ($~ ∘ in_ns_3 ∘ FST) (FILTER ((<=) bvl_num_stubs ∘ FST) prog) ∧ bvl_num_stubs ≤ next ∧ in_ns_3 next -/
def input_condition {α β : Type} (next : Nat) (prog : List (Nat × α × bvi.exp × β)) : Prop :=
  HOL.EVERY (fun x => free_names next x.1) prog ∧ HOL.EVERY (fun x => no_mutcons x.2.2.1) prog ∧
  HOL.ALL_DISTINCT (prog.map Prod.fst) ∧ HOL.EVERY (fun x => ¬ in_ns_3 x.1) (HOL.FILTER (fun x => bvl_num_stubs ≤ x.1) prog) ∧
  bvl_num_stubs ≤ next ∧ in_ns_3 next

/- HOL4: state_ref_rel f s_refs t_refs ⇔ FDOM f = FDOM s_refs ∧ ∀i v. FLOOKUP s_refs i = SOME v ⇒ ∃j w. FLOOKUP f i = SOME j ∧ ref_rel f v w ∧ FLOOKUP t_refs j = SOME w -/
def state_ref_rel (f : HOL.fmap Nat Nat) (s_refs t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) : Prop :=
  HOL.FDOM f = HOL.FDOM s_refs ∧ ∀ i v, HOL.FLOOKUP s_refs i = some v → ∃ j w, HOL.FLOOKUP f i = some j ∧ ref_rel f v w ∧ HOL.FLOOKUP t_refs j = some w

/- HOL4: fmap_inj f ⇔ ∀p1 p2 q. FLOOKUP f p1 = SOME q ∧ FLOOKUP f p2 = SOME q ⇒ p1 = p2 -/
def fmap_inj (f : HOL.fmap Nat Nat) : Prop := ∀ p1 p2 q, HOL.FLOOKUP f p1 = some q → HOL.FLOOKUP f p2 = some q → p1 = p2

/- HOL4: state_rel relates the source and target BVI states, their references, code, namespace and compiler oracles. -/
def state_rel {κ φ : Type} (f : HOL.fmap Nat Nat) (s : bviSem.state (Nat × κ) φ) (t : bviSem.state κ φ) : Prop :=
  state_ref_rel f s.refs t.refs ∧ t.clock = s.clock ∧ t.arch_width = s.arch_width ∧
  HOL.OPTREL (fun p p' => HOL.FLOOKUP f p = some p') s.global t.global ∧ t.ffi = s.ffi ∧
  t.compile_oracle = backendProps.state_co bvi_tmc.compile_each s.compile_oracle ∧
  s.compile = backendProps.state_cc bvi_tmc.compile_each t.compile ∧ code_rel s.code t.code ∧ namespace_rel s.code t.code ∧
  (∀ n, let p := s.compile_oracle n; input_condition p.1.1 p.2) ∧
  (∀ n, n ∈ sptree.domain t.code ∧ in_ns_3 n → n < (s.compile_oracle 0).1.1) ∧ fmap_inj f ∧ t.ptr_eq_oracle = s.ptr_eq_oracle

/- HOL4: eor_rel relates exceptions and return values through v_rel. -/
def eor_rel (f : HOL.fmap Nat Nat) : bviSem.exn_or_ret → bviSem.exn_or_ret → Prop
  | .Exn v1, .Exn v2 => v_rel f v1 v2
  | .Ret vs1, .Ret vs2 => HOL.LIST_REL (v_rel f) vs1 vs2
  | _, _ => False

/- HOL4: opt_res_rel relates an ordinary result to a result containing the unit block, or relates errors through eor_rel. -/
def opt_res_rel (f : HOL.fmap Nat Nat) : bviSem.bvi_result → bviSem.bvi_result → Prop
  | .Rval _, .Rval [.Block 0 []] => True
  | .Rerr e1, .Rerr e2 => semanticPrimitivesProps.exc_rel (eor_rel f) e1 e2
  | _, _ => False

/- HOL4: hole_has_val f env1 env2 refs c ⇔ env2 has two extra entries identifying an unfinalised mutable block containing c. -/
def hole_has_val (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v) (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (c : bvlSem.v) : Prop :=
  env2.length = env1.length + 2 ∧ ∃ hole_ptr tag finalised left right,
    HOL.EL env1.length env2 = .RefPtr False hole_ptr ∧ HOL.EL (env1.length + 1) env2 = .Number (Int.ofNat left.length) ∧
    small_enough_int (Int.ofNat left.length) ∧ ¬ hole_ptr ∈ HOL.FRANGE f ∧ HOL.FLOOKUP refs hole_ptr = some (.MutBlock tag finalised left c right)

/- HOL4: holes_unchanged_except f refs refs' changed records the unchanged fields of all holes outside changed. -/
def holes_unchanged_except {α β γ : Type} [Nonempty β] (f : HOL.fmap α β) (refs refs' : HOL.fmap β (bvlSem.ref γ)) (changed : HOL.set β) : Prop :=
  ∀ ptr tag finalised left child right, ¬ ptr ∈ HOL.FRANGE f → HOL.FLOOKUP refs ptr = some (.MutBlock tag finalised left child right) →
    ∃ finalised' child', HOL.FLOOKUP refs' ptr = some (.MutBlock tag finalised' left child' right) ∧ (¬ ptr ∈ changed → child = child')

/- HOL4: hole_not_finalised refs ptr ⇔ ∃tag left child right. FLOOKUP refs ptr = SOME (MutBlock tag F left child right) -/
def hole_not_finalised {α β : Type} (refs : HOL.fmap α (bvlSem.ref β)) (ptr : α) : Prop := ∃ tag left child right, HOL.FLOOKUP refs ptr = some (.MutBlock tag False left child right)

/- HOL4: holes_still_not_finalised f refs refs' preserves unfinalised holes outside the map range. -/
def holes_still_not_finalised {α β γ : Type} [Nonempty β] (f : HOL.fmap α β) (refs refs' : HOL.fmap β (bvlSem.ref γ)) : Prop :=
  ∀ ptr, ¬ ptr ∈ HOL.FRANGE f → hole_not_finalised refs ptr → hole_not_finalised refs' ptr

/- HOL4: only_fresh f f' refs_old ⇔ ∀n. n ∈ FRANGE f' ∧ n ∉ FRANGE f ⇒ n ∉ FDOM refs_old -/
def only_fresh (f f' : HOL.fmap Nat Nat) (refs_old : HOL.fmap Nat (bvlSem.ref bvlSem.v)) : Prop :=
  ∀ n, n ∈ HOL.FRANGE f' → ¬ n ∈ HOL.FRANGE f → ¬ n ∈ HOL.FDOM refs_old

namespace Aux
/- HOL4: mb_shape (Block _ _) (RefPtr _ _) = T and mb_shape _ _ = F -/
def mb_shape (x y : bvlSem.v) : Prop := match x, y with | .Block _ _, .RefPtr _ _ => True | _, _ => False
inductive mb_rel_aux : HOL.fmap Nat Nat → HOL.fmap Nat (bvlSem.ref bvlSem.v) → HOL.fmap Nat (bvlSem.ref bvlSem.v) → bvlSem.v → bvlSem.v → Prop
  | base {f refs_old} (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (x y : bvlSem.v) : ¬ mb_shape x y → v_rel f x y → mb_rel_aux f refs_old refs x y
  | block {f refs_old} (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (tag : Nat) (xs : List bvlSem.v) (ptr : Nat) (b : Prop) (tag' : Nat)
      (left' : List bvlSem.v) (child' : bvlSem.v) (right' left right : List bvlSem.v) (child : bvlSem.v) :
      ¬ b → ¬ ptr ∈ HOL.FRANGE f → ¬ ptr ∈ HOL.FDOM refs_old → HOL.FLOOKUP refs ptr = some (.MutBlock tag' False left' child' right') →
      tag = tag' → xs = left ++ [child] ++ right → HOL.LIST_REL (v_rel f) left left' →
      mb_rel_aux f refs_old (HOL.fdomsub refs ptr) child child' → HOL.LIST_REL (v_rel f) right right' →
      mb_rel_aux f refs_old refs (.Block tag xs) (.RefPtr b ptr)
end Aux
def mb_rel (f : HOL.fmap Nat Nat) (refs_old refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (x y : bvlSem.v) : Prop := Aux.mb_rel_aux f refs_old refs x y

/- HOL4: is_block_op_cons op ⇔ ∃block_tag. op = BlockOp (Cons block_tag) -/
def is_block_op_cons (op : closLang.op) : Prop := ∃ block_tag, op = .BlockOp (.Cons block_tag)

/- HOL4: optimised_code loc loc_opt c1 c2 ⇔ ∃arity body body_wrap body_work md. lookup loc c1 = SOME (...) ∧ lookup loc c2 = SOME (...) ∧ lookup loc_opt c2 = SOME (...) ∧ rewrite_wrapper ... ∧ rewrite_worker ... -/
def optimised_code (loc loc_opt : Nat) (c1 c2 : HOL.num_map (Nat × bvi.exp × metadata)) : Prop :=
  ∃ arity body body_wrap body_work md, sptree.lookup loc c1 = some (arity, body, md) ∧ sptree.lookup loc c2 = some (arity, body_wrap, md) ∧
    sptree.lookup loc_opt c2 = some (arity + 2, body_work, add_annotation .BVI_Worker md) ∧
    bvi_tmc.rewrite_wrapper loc loc_opt arity body = some body_wrap ∧ bvi_tmc.rewrite_worker loc loc_opt arity (arity + 1) arity body = body_work

/- HOL4: hypothesis xs s clock is the semantic induction hypothesis used by the transformation proof. -/
def hypothesis {κ φ : Type} (xs' : List bvi.exp) (s'' : bviSem.state (Nat × κ) φ) (clock : Nat) : Prop :=
  s''.clock < clock →
    ∀ (env1' : List bvlSem.v) (r' : bviSem.bvi_result) (t' : bviSem.state (Nat × κ) φ) (opt' : Prop)
      (f' : HOL.fmap Nat Nat) (s3 : bviSem.state κ φ) (env2' : List bvlSem.v) (loc' : Nat),
      bviSem.evaluate (xs', env1', s'') = (r', t') ∧ env_rel opt' f' env1' env2' ∧ HOL.EVERY no_mutcons xs' ∧
        state_rel f' s'' s3 ∧ (opt' → xs'.length = 1) ∧
        r' ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
      ∃ t2 f2 r2, bviSem.evaluate (xs', env2', s3) = (r2, t2) ∧
        semanticPrimitivesProps.result_rel (HOL.LIST_REL (v_rel f2)) (eor_rel f2) r' r2 ∧ state_rel f2 t' t2 ∧
        HOL.SUBMAP f' f2 ∧ only_fresh f' f2 s3.refs ∧ holes_unchanged_except f' s3.refs t2.refs HOL.EMPTY ∧
        holes_still_not_finalised f' s3.refs t2.refs ∧
        ∀ loc_opt, optimised_code loc' loc_opt s''.code s3.code →
          (∀ wrap, xs'.length = 1 ∧ bvi_tmc.rewrite_wrapper loc' loc_opt env1'.length (HOL.HD xs') = some wrap →
            ∃ t_wrap f_wrap r_wrap, bviSem.evaluate ([wrap], env2', s3) = (r_wrap, t_wrap) ∧
              semanticPrimitivesProps.result_rel (HOL.LIST_REL (v_rel f_wrap)) (eor_rel f_wrap) r' r_wrap ∧
              state_rel f_wrap t' t_wrap ∧ HOL.SUBMAP f' f_wrap ∧ only_fresh f' f_wrap s3.refs ∧
              holes_unchanged_except f' s3.refs t_wrap.refs HOL.EMPTY ∧ holes_still_not_finalised f' s3.refs t_wrap.refs) ∧
          (opt' → ∀ hole_ptr, (∃ c, hole_has_val f' env1' env2' s3.refs c) ∧
            hole_not_finalised s3.refs hole_ptr ∧ HOL.EL env1'.length env2' = .RefPtr False hole_ptr →
            ∃ r_work f_work t_work,
              bviSem.evaluate ([bvi_tmc.rewrite_worker loc' loc_opt env1'.length (env1'.length + 1) env1'.length (HOL.HD xs')], env2', s3) =
                (r_work, t_work) ∧ opt_res_rel f_work r' r_work ∧ state_rel f_work t' t_work ∧ HOL.SUBMAP f' f_work ∧
                only_fresh f' f_work s3.refs ∧ holes_unchanged_except f' s3.refs t_work.refs (HOL.INSERT hole_ptr HOL.EMPTY) ∧
                holes_still_not_finalised f' s3.refs t_work.refs ∧
                ∀ res_v, r' = semanticPrimitives.Rval [res_v] →
                  ∃ res_v', mb_rel f_work s3.refs (HOL.fdomsub t_work.refs hole_ptr) res_v res_v' ∧
                    hole_has_val f' env1' env2' t_work.refs res_v')

/- HOL4: alloc_hole_has_val f refs extras i_ptr c_idx c records a fresh mutable block hole in extras. -/
def alloc_hole_has_val {α γ : Type} (f : HOL.fmap α Nat) (refs : HOL.fmap Nat (bvlSem.ref γ)) (extras : List bvlSem.v) (i_ptr c_idx : Nat) (c : γ) : Prop :=
  ∃ hole_ptr tag left right, i_ptr < extras.length ∧ HOL.EL i_ptr extras = .RefPtr False hole_ptr ∧ c_idx = left.length ∧
    small_enough_int (Int.ofNat left.length) ∧ ¬ hole_ptr ∈ HOL.FRANGE f ∧ HOL.FLOOKUP refs hole_ptr = some (.MutBlock tag False left c right)

/- HOL4: dest_thunk_ret_rel relates the three outcomes of dest_thunk and relates thunk values through v_rel. -/
def dest_thunk_ret_rel (f : HOL.fmap Nat Nat) : bviSem.dest_thunk_ret → bviSem.dest_thunk_ret → Prop
  | .BadRef, .BadRef | .NotThunk, .NotThunk => True
  | .IsThunk tm1 v1, .IsThunk tm2 v2 => tm1 = tm2 ∧ v_rel f v1 v2
  | _, _ => False


/- HOL4: ∀c1 c2. code_rel c1 c2 ⇒ domain c1 ⊆ domain c2 -/
theorem code_rel_domain : ∀ (c1 c2 : HOL.num_map (Nat × bvi.exp × backend_common.metadata)),
  bvi_tmcProof.code_rel c1 c2 → HOL.SUBSET (sptree.domain c1) (sptree.domain c2) := by
  intro c1 c2 h loc hloc
  obtain ⟨v, hv⟩ := (Aux.mem_domain c1 loc).mp hloc
  have hc := h loc v.1 v.2.1 v.2.2 hv
  obtain ⟨n, hn, hs⟩ := hc.2
  cases he : bvi_tmc.compile_exp loc n v.1 v.2.1 with
  | none => exact (Aux.mem_domain c2 loc).mpr ⟨v, hn he⟩
  | some w =>
      exact (Aux.mem_domain c2 loc).mpr ⟨(v.1, w.1, v.2.2), (hs w.1 w.2 he).1⟩


/- HOL4: fmap_inj FEMPTY -/
theorem fmap_inj_FEMPTY : bvi_tmcProof.fmap_inj HOL.FEMPTY := by
  intro p1 p2 q h1 h2
  simp [HOL.FLOOKUP, HOL.FEMPTY] at h1

/- HOL4: ∀f k v. fmap_inj f ∧ v ∉ FRANGE f ⇒ fmap_inj f⟨k ↦ v⟩ -/
theorem fmap_inj_update : ∀ (f : HOL.fmap Nat Nat) (k v : Nat),
  bvi_tmcProof.fmap_inj f ∧ ¬v ∈ HOL.FRANGE f → bvi_tmcProof.fmap_inj (HOL.FUPDATE f (k, v)) := by
  intro f k v hf p1 p2 q h1 h2
  rcases hf with ⟨hf, hv⟩
  simp only [HOL.FLOOKUP, HOL.FUPDATE] at h1 h2
  by_cases h1k : p1 = k
  · by_cases h2k : p2 = k
    · exact h1k.trans h2k.symm
    · simp [h1k, h2k] at h1 h2
      have hq : f.look p2 = some v := by simpa [h1] using h2
      have hr : v ∈ HOL.FRANGE f := by
        exact ⟨p2, by simp [HOL.FDOM, hq], by simp [HOL.FAPPLY, hq]⟩
      exact (hv hr).elim
  · by_cases h2k : p2 = k
    · simp [h1k, h2k] at h1 h2
      have hq : f.look p1 = some v := by simpa [h2] using h1
      have hr : v ∈ HOL.FRANGE f := by
        exact ⟨p1, by simp [HOL.FDOM, hq], by simp [HOL.FAPPLY, hq]⟩
      exact (hv hr).elim
    · apply hf p1 p2 q
      · simpa [h1k] using h1
      · simpa [h2k] using h2

/- HOL4: free_names n name ⇒ free_names (n + bvl_to_bvi_namespaces) name -/
theorem more_free_names : ∀ {n name : Nat},
  bvi_tmcProof.free_names n name → bvi_tmcProof.free_names (n + backend_common.bvl_to_bvi_namespaces) name := by
  intro n name
  intro h k heq
  apply h (k + 1)
  simp [backend_common.bvl_to_bvi_namespaces] at *
  omega

/- HOL4: free_names n name ⇒ n ≠ name -/
theorem is_free_name : ∀ {n name : Nat}, bvi_tmcProof.free_names n name → n ≠ name := by
  intro n name
  intro h heq
  exact h 0 (by simpa [heq])

/- HOL4: ∀xs. EVERY (free_names n o FST) xs ⇒
       EVERY (free_names (n + bvl_to_bvi_namespaces) o FST) xs -/
theorem EVERY_free_names_SUCSUC : ∀ (α : Type) (xs : List (Nat × α)) (n : Nat),
  HOL.EVERY (fun x => bvi_tmcProof.free_names n x.fst) xs →
    HOL.EVERY (fun x => bvi_tmcProof.free_names (n + backend_common.bvl_to_bvi_namespaces) x.fst) xs := by
  intro α xs n h
  induction xs with
  | nil => simp [HOL.EVERY]
  | cons head tail ih =>
    simp only [HOL.EVERY] at h ⊢
    exact ⟨more_free_names h.1, ih h.2⟩

/- HOL4: EVERY (free_names next o FST) prog ∧ lookup loc (fromAList prog) = SOME x ⇒
  free_names next loc -/
theorem EVERY_free_names_thm : ∀ (α : Type) (prog : List (Nat × α)) (next loc : Nat) (x : α),
  HOL.EVERY (fun q => bvi_tmcProof.free_names next q.fst) prog ∧ sptree.lookup loc (sptree.fromAList prog) = some x →
    bvi_tmcProof.free_names next loc := by
  intro α prog next loc x h
  rw [Aux.lookup_fromAList] at h
  exact fun k => misc.EVERY_ALOOKUP (fun q => bvi_tmcProof.free_names next q.fst) prog loc x h k

/- HOL4: free_names n (n + k * bvl_to_bvi_namespaces) ⇔ F -/
theorem free_names_mult_F : ∀ {n k : Nat},
  bvi_tmcProof.free_names n (n + k * backend_common.bvl_to_bvi_namespaces) ↔ False := by
  intro n k
  constructor
  · intro h
    exact False.elim (h k (by simp [Nat.mul_comm]))
  · intro h
    contradiction

/- HOL4: free_names n n ⇔ F -/
theorem free_names_refl_F : ∀ {n : Nat}, bvi_tmcProof.free_names n n ↔ False := by
  intro n
  constructor
  · intro h
    exact False.elim (h 0 rfl)
  · intro h
    contradiction

/- HOL4: free_names n (n + (bvl_to_bvi_namespaces + k * bvl_to_bvi_namespaces)) ⇔ F -/
theorem free_names_succ_F : ∀ {n k : Nat},
  bvi_tmcProof.free_names n (n + (backend_common.bvl_to_bvi_namespaces + k * backend_common.bvl_to_bvi_namespaces)) ↔
    False := by
  intro n k
  constructor
  · intro h
    exact False.elim (h (k + 1) (by simp [backend_common.bvl_to_bvi_namespaces]; omega))
  · intro h
    contradiction

/- HOL4: ∀loc lo1 n exp lo2.
    rewrite_wrapper loc lo1 n exp = NONE ⇒ rewrite_wrapper loc lo2 n exp = NONE -/
theorem rewrite_wrapper_NONE_irrel : ∀ (loc lo1 n : Nat) (exp : bvi.exp) (lo2 : Nat),
  bvi_tmc.rewrite_wrapper loc lo1 n exp = none → bvi_tmc.rewrite_wrapper loc lo2 n exp = none := by
  intro loc lo1 n exp lo2 h
  induction exp using bvi.exp.recOn (motive_2 := fun _ => True) (motive_3 := fun _ => True) generalizing lo1 lo2 n
  case Var => rfl
  case If xi xt xe hxi hxt hxe =>
    simp only [bvi_tmc.rewrite_wrapper] at h ⊢
    cases ha : bvi_tmc.rewrite_wrapper loc lo1 n xt <;>
      cases hb : bvi_tmc.rewrite_wrapper loc lo1 n xe <;>
      simp_all [hxt lo1 n lo2, hxe lo1 n lo2]
  case Let xs x hxs hx =>
    cases hf : bvi_tmc.float_call n loc (.Let xs x) with
    | none =>
      simp only [bvi_tmc.rewrite_wrapper, hf] at h ⊢
      cases hr : bvi_tmc.rewrite_wrapper loc lo1 (n + xs.length) x with
      | none =>
        have hr2 := hx lo1 (n + xs.length) lo2 hr
        simp [hr2]
      | some y => simp [hr] at h
    | some e =>
      simp only [bvi_tmc.rewrite_wrapper, hf] at h ⊢
      cases hb : bvi_tmc.bvi_to_cb n loc e with
      | none => simp [hb]
      | some z =>
        cases z with
        | mk bs cb =>
          cases cb with
          | RCall ts args => rfl
          | CallBlock tag left child right => simp [hb] at h
  case Raise => rfl
  case Tick x hx =>
    simp only [bvi_tmc.rewrite_wrapper] at h ⊢
    cases ht : bvi_tmc.rewrite_wrapper loc lo1 n x with
    | none => simpa [ht] using hx lo1 n lo2 ht
    | some y => simp [ht] at h
  case Call => rfl
  case Force => rfl
  case Op op xs hxs =>
    simp only [bvi_tmc.rewrite_wrapper] at h ⊢
    cases hb : bvi_tmc.bvi_to_cb n loc (.Op op xs) with
    | none => simp [hb]
    | some z =>
      cases z with
      | mk bs cb =>
        cases cb with
        | RCall ts args => rfl
        | CallBlock tag left child right => simp [hb] at h
  case LetCall => rfl
  case Return => rfl
  case nil => trivial
  case cons => trivial
  case none => trivial
  case some => trivial

/- HOL4: compile_exp loc next args exp = NONE ⇒
  compile_exp loc (next + bvl_to_bvi_namespaces) args exp = NONE -/
theorem compile_exp_next_addr : ∀ (loc next args : Nat) (exp : bvi.exp),
  bvi_tmc.compile_exp loc next args exp = none →
    bvi_tmc.compile_exp loc (next + backend_common.bvl_to_bvi_namespaces) args exp = none := by
  intro loc next args exp h
  cases hw : bvi_tmc.rewrite_wrapper loc next args exp with
  | none =>
      have hw2 := rewrite_wrapper_NONE_irrel loc next args exp
        (next + backend_common.bvl_to_bvi_namespaces) hw
      simp [bvi_tmc.compile_exp, hw2]
  | some w => simp [bvi_tmc.compile_exp, hw] at h

/- HOL4: compile_exp loc next args exp = SOME w ⇒
  ∃w'. compile_exp loc next2 args exp = SOME w' -/
theorem compile_exp_SOME_irrel : ∀ (loc next next2 args : Nat) (exp : bvi.exp) (w : bvi.exp × bvi.exp),
  bvi_tmc.compile_exp loc next args exp = some w → ∃ w', bvi_tmc.compile_exp loc next2 args exp = some w' := by
  intro loc next next2 args exp w h
  cases h1 : bvi_tmc.rewrite_wrapper loc next args exp with
  | none => simp [bvi_tmc.compile_exp, h1] at h
  | some wrap1 =>
      cases h2 : bvi_tmc.rewrite_wrapper loc next2 args exp with
      | none =>
          have hnone := rewrite_wrapper_NONE_irrel loc next2 args exp next h2
          simp [h1] at hnone
      | some wrap2 =>
          exact ⟨(wrap2, bvi_tmc.rewrite_worker loc next2 args (args + 1) args exp), by simp [bvi_tmc.compile_exp, h2]⟩

/- HOL4: ∀n prog. LENGTH (SND (compile_each n prog)) ≥ LENGTH prog -/
theorem compile_each_LENGTH : ∀ (n : Nat) (prog : List (Nat × Nat × bvi.exp × backend_common.metadata)),
  (bvi_tmc.compile_each n prog).snd.length ≥ prog.length := by
  intro n prog
  induction prog generalizing n with
  | nil => simp [bvi_tmc.compile_each]
  | cons p ps ih =>
    simp only [bvi_tmc.compile_each]
    split
    · have hh := ih n
      simp only [List.length_cons] at hh ⊢
      omega
    · have hh := ih (n + backend_common.bvl_to_bvi_namespaces)
      simp only [List.length_cons] at hh ⊢
      omega

/- HOL4: ∀n xs n1 ys. compile_each n xs = (n1,ys) ⇒ ∃k. n1 = n + bvl_to_bvi_namespaces * k -/
theorem compile_each_next_mono : ∀ (n : Nat) (xs : List (Nat × Nat × bvi.exp × backend_common.metadata))
  (n1 : Nat) (ys : List (Nat × Nat × bvi.exp × backend_common.metadata)),
  bvi_tmc.compile_each n xs = (n1, ys) → ∃ k, n1 = n + backend_common.bvl_to_bvi_namespaces * k := by
  intro n xs
  induction xs generalizing n with
  | nil =>
    intro n1 ys h
    simp [bvi_tmc.compile_each] at h
    exact ⟨0, by omega⟩
  | cons p ps ih =>
    intro n1 ys h
    simp only [bvi_tmc.compile_each] at h
    split at h
    · cases h
      exact ih n _ _ rfl
    · cases h
      obtain ⟨k, hk⟩ := ih (n + backend_common.bvl_to_bvi_namespaces) _ _ rfl
      refine ⟨k + 1, ?_⟩
      simp [hk, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/- HOL4: ∀b n xs n1 ys. compile_prog b n xs = (n1,ys) ⇒ ∃k. n1 = n + bvl_to_bvi_namespaces * k -/
theorem compile_prog_next_mono : ∀ (b : Prop) (n : Nat)
  (xs : List (Nat × Nat × bvi.exp × backend_common.metadata)) (n1 : Nat)
  (ys : List (Nat × Nat × bvi.exp × backend_common.metadata)),
  bvi_tmc.compile_prog b n xs = (n1, ys) → ∃ k, n1 = n + backend_common.bvl_to_bvi_namespaces * k := by
  intro b n xs n1 ys h
  unfold bvi_tmc.compile_prog at h
  split at h
  · exact compile_each_next_mono n xs n1 ys h
  · cases h
    exact ⟨0, by omega⟩

/- HOL4: compile_each n xs = (n1,ys) ∧ MEM e (MAP FST ys) ⇒
  MEM e (MAP FST xs) ∨ n ≤ e ∧ e < n1 ∧ ∃k. e = n + k * bvl_to_bvi_namespaces -/
theorem compile_each_MEM : ∀ {n : Nat} {xs : List (Nat × Nat × bvi.exp × backend_common.metadata)}
  {n1 : Nat} {ys : List (Nat × Nat × bvi.exp × backend_common.metadata)} {e : Nat},
  bvi_tmc.compile_each n xs = (n1, ys) ∧ e ∈ List.map Prod.fst ys →
    e ∈ List.map Prod.fst xs ∨ n ≤ e ∧ e < n1 ∧ ∃ k, e = n + k * backend_common.bvl_to_bvi_namespaces := by
  intro n xs
  induction xs generalizing n with
  | nil =>
    intro n1 ys e h
    simp [bvi_tmc.compile_each] at h
    exfalso
    simpa [h.1.2] using h.2
  | cons p ps ih =>
    intro n1 ys e h
    simp only [bvi_tmc.compile_each] at h
    split at h
    · cases h.1
      simp only [List.map_cons, List.mem_cons] at h
      rcases h.2 with he | he
      · left; simp [he]
      · rcases ih ⟨rfl, he⟩ with hi | hi
        · left; simp [hi]
        · right; exact hi
    · cases h.1
      simp only [List.map_cons, List.mem_cons] at h
      have hmono := compile_each_next_mono (n + backend_common.bvl_to_bvi_namespaces) ps
        (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).fst
        (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).snd rfl
      rcases h.2 with he | he | he
      · left; simp [he]
      · right
        simp [backend_common.bvl_to_bvi_namespaces] at hmono ⊢
        refine ⟨by omega, by omega, ?_⟩
        exact ⟨0, by omega⟩
      · rcases ih ⟨rfl, he⟩ with hi | hi
        · left; simp [hi]
        · right
          obtain ⟨k, hk⟩ := hmono
          obtain ⟨j, hj⟩ := hi.2.2
          simp [backend_common.bvl_to_bvi_namespaces, Nat.mul_succ] at hi hk hj ⊢
          refine ⟨by omega, by omega, ?_⟩
          refine ⟨j+1, by omega⟩

/- HOL4: compile_prog b n xs = (n1,ys) ∧ MEM e (MAP FST ys) ⇒
  MEM e (MAP FST xs) ∨ n ≤ e ∧ e < n1 ∧ ∃k. e = n + k * bvl_to_bvi_namespaces -/
theorem compile_prog_MEM : ∀ {b : Prop} {n : Nat}
  {xs : List (Nat × Nat × bvi.exp × backend_common.metadata)} {n1 : Nat}
  {ys : List (Nat × Nat × bvi.exp × backend_common.metadata)} {e : Nat},
  bvi_tmc.compile_prog b n xs = (n1, ys) ∧ e ∈ List.map Prod.fst ys →
    e ∈ List.map Prod.fst xs ∨ n ≤ e ∧ e < n1 ∧ ∃ k, e = n + k * backend_common.bvl_to_bvi_namespaces := by
  intro b n xs n1 ys e h
  unfold bvi_tmc.compile_prog at h
  split at h
  · exact compile_each_MEM h
  · cases h.1
    exact Or.inl h.2

/- HOL4: ∀xs n ys n1 name.
    ¬MEM name (MAP FST xs) ∧ free_names n name ∧
    compile_each n xs = (n1, ys) ⇒
      ¬MEM name (MAP FST ys) ∧ free_names n1 name -/
theorem compile_each_intro : ∀ (xs : List (Nat × Nat × bvi.exp × backend_common.metadata)) (n : Nat)
  (ys : List (Nat × Nat × bvi.exp × backend_common.metadata)) (n1 name : Nat),
  ¬name ∈ List.map Prod.fst xs ∧ bvi_tmcProof.free_names n name ∧ bvi_tmc.compile_each n xs = (n1, ys) →
    ¬name ∈ List.map Prod.fst ys ∧ bvi_tmcProof.free_names n1 name := by
  intro xs n
  induction xs generalizing n with
  | nil =>
    intro ys n1 name h
    simp [bvi_tmc.compile_each] at h ⊢
    rcases h with ⟨hfree, ⟨hn, hys⟩⟩
    subst n1; subst ys
    exact ⟨by simp, hfree⟩
  | cons p ps ih =>
    intro ys n1 name h
    simp only [bvi_tmc.compile_each] at h
    have shift : ∀ a name k, bvi_tmcProof.free_names a name →
        bvi_tmcProof.free_names (a + backend_common.bvl_to_bvi_namespaces * k) name := by
      intro a name k
      induction k with
      | zero => intro h; simpa using h
      | succ k ih =>
        intro h
        rw [Nat.mul_succ, ← Nat.add_assoc]
        apply more_free_names
        exact ih h
    have hnotps : ¬name ∈ List.map Prod.fst ps := by
      intro hm
      exact h.1 (by simp [hm])
    split at h
    · rcases h with ⟨hnot, hfree, hr⟩
      cases hr
      have hi := ih n (bvi_tmc.compile_each n ps).snd (bvi_tmc.compile_each n ps).fst name
        ⟨hnotps, hfree, rfl⟩
      have hp : name ≠ p.fst := by
        intro he
        apply hnot
        simp [he]
      exact ⟨by simp [hi.1, hp], hi.2⟩
    · rcases h with ⟨hnot, hfree, hr⟩
      cases hr
      have hi := ih (n + backend_common.bvl_to_bvi_namespaces)
        (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).snd
        (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).fst name
        ⟨hnotps, shift n name 1 hfree, rfl⟩
      have hn : name ≠ n := Ne.symm (is_free_name hfree)
      have hp : name ≠ p.fst := by
        intro he
        apply hnot
        simp [he]
      exact ⟨by simp [hi.1, hn, hp], hi.2⟩

/- HOL4: compile_each n xs = (n1,ys) ∧ ALL_DISTINCT (MAP FST xs) ∧ EVERY (free_names n ∘ FST) xs ⇒
  ALL_DISTINCT (MAP FST ys) ∧ EVERY (free_names n1 ∘ FST) ys -/
theorem compile_each_ALL_DISTINCT : ∀ {n : Nat} {xs : List (Nat × Nat × bvi.exp × backend_common.metadata)}
  {n1 : Nat} {ys : List (Nat × Nat × bvi.exp × backend_common.metadata)},
  bvi_tmc.compile_each n xs = (n1, ys) ∧
      HOL.ALL_DISTINCT (List.map Prod.fst xs) ∧ HOL.EVERY (fun x => bvi_tmcProof.free_names n x.fst) xs →
    HOL.ALL_DISTINCT (List.map Prod.fst ys) ∧ HOL.EVERY (fun x => bvi_tmcProof.free_names n1 x.fst) ys := by
  intro n xs
  induction xs generalizing n with
  | nil =>
    intro n1 ys h
    rcases h with ⟨hc, hd, hf⟩
    simp [bvi_tmc.compile_each] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨by simp [HOL.ALL_DISTINCT], by simp [HOL.EVERY]⟩
  | cons p ps ih =>
    intro n1 ys h
    rcases h with ⟨hcomp, hdist_input, hfree_input⟩
    simp only [bvi_tmc.compile_each] at hcomp
    have hdist := hdist_input
    simp only [HOL.ALL_DISTINCT] at hdist
    have hdist_ps : HOL.ALL_DISTINCT (List.map Prod.fst ps) := hdist.2
    have hfree_ps : HOL.EVERY (fun x => bvi_tmcProof.free_names n x.fst) ps := hfree_input.2
    have hp_free : bvi_tmcProof.free_names n p.fst := hfree_input.1
    have shift : ∀ a k name, bvi_tmcProof.free_names a name →
        bvi_tmcProof.free_names (a + backend_common.bvl_to_bvi_namespaces * k) name := by
      intro a k name hf
      induction k with
      | zero => simpa using hf
      | succ k ih =>
          rw [Nat.mul_succ, ← Nat.add_assoc]
          apply more_free_names
          exact ih
    have hp_not_ps : ¬p.fst ∈ List.map Prod.fst ps := by
      intro hm
      rcases List.mem_map.1 hm with ⟨q, hq, hqeq⟩
      have hm' : p.fst ∈ List.map Prod.fst ps := List.mem_map.mpr ⟨q, hq, hqeq⟩
      exact hdist.1 hm'
    split at hcomp
    · cases hcomp
      have hi := ih (n1 := (bvi_tmc.compile_each n ps).fst)
        (ys := (bvi_tmc.compile_each n ps).snd) ⟨rfl, hdist_ps, hfree_ps⟩
      obtain ⟨k, hk⟩ := compile_each_next_mono n ps
        (bvi_tmc.compile_each n ps).fst (bvi_tmc.compile_each n ps).snd rfl
      have hp_free_n1 : bvi_tmcProof.free_names (bvi_tmc.compile_each n ps).fst p.fst := by
        rw [hk]
        exact shift n k p.fst hp_free
      have hp_not_ys : ¬p.fst ∈ List.map Prod.fst (bvi_tmc.compile_each n ps).snd := by
        exact (compile_each_intro ps n (bvi_tmc.compile_each n ps).snd
          (bvi_tmc.compile_each n ps).fst p.fst ⟨hp_not_ps, hp_free, rfl⟩).1
      exact ⟨by simpa [HOL.ALL_DISTINCT, hp_not_ys, hi.1], by
        simp [HOL.EVERY, hp_free_n1, hi.2]⟩
    · cases hcomp
      have hfree_ps' := EVERY_free_names_SUCSUC _ ps n hfree_ps
      have hi := ih (n := n + backend_common.bvl_to_bvi_namespaces)
        (n1 := (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).fst)
        (ys := (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).snd)
        ⟨rfl, hdist_ps, hfree_ps'⟩
      obtain ⟨k, hk⟩ := compile_each_next_mono (n + backend_common.bvl_to_bvi_namespaces) ps
        (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).fst
        (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).snd rfl
      have hp_free_n1 : bvi_tmcProof.free_names
          (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).fst p.fst := by
        simpa [hk, Nat.mul_succ, Nat.add_assoc, Nat.add_comm] using
          shift n (k + 1) p.fst hp_free
      have hn_free_n1 : bvi_tmcProof.free_names
          (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).fst n := by
        intro j hj
        rw [hk] at hj
        simp [backend_common.bvl_to_bvi_namespaces, Nat.mul_succ] at hj
        omega
      have hp_not_ys : ¬p.fst ∈ List.map Prod.fst (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).snd := by
        exact (compile_each_intro ps (n + backend_common.bvl_to_bvi_namespaces)
          (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).snd
          (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).fst p.fst
          ⟨hp_not_ps, more_free_names hp_free, rfl⟩).1
      have hn_not_ys : ¬n ∈ List.map Prod.fst (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).snd := by
        intro hn
        rcases compile_each_MEM (n := n + backend_common.bvl_to_bvi_namespaces)
          (xs := ps) (n1 := (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).fst)
          (ys := (bvi_tmc.compile_each (n + backend_common.bvl_to_bvi_namespaces) ps).snd) (e := n)
          ⟨rfl, hn⟩ with hs | hs
        · have hmem : ∃ x, x ∈ ps ∧ x.fst = n := by
            simpa [List.mem_map] using hs
          rcases hmem with ⟨x, hx, hxeq⟩
          have hfx := (Aux.EVERY_iff _ _).mp hfree_ps x hx
          exact (free_names_refl_F.mp (hxeq ▸ hfx)).elim
        · simp [backend_common.bvl_to_bvi_namespaces] at hs
          omega
      have hpn : p.fst ≠ n := Ne.symm (is_free_name hp_free)
      exact ⟨by
        simpa [HOL.ALL_DISTINCT, hp_not_ys, hn_not_ys, hpn, hi.1],
        by simp [HOL.EVERY, hp_free_n1, hn_free_n1, hi.2]⟩

/- HOL4: compile_prog b n xs = (n1,ys) ∧ ALL_DISTINCT (MAP FST xs) ∧ EVERY (free_names n ∘ FST) xs ⇒
  ALL_DISTINCT (MAP FST ys) ∧ EVERY (free_names n1 ∘ FST) ys -/
theorem compile_prog_ALL_DISTINCT : ∀ {b : Prop} {n : Nat}
  {xs : List (Nat × Nat × bvi.exp × backend_common.metadata)} {n1 : Nat}
  {ys : List (Nat × Nat × bvi.exp × backend_common.metadata)},
  bvi_tmc.compile_prog b n xs = (n1, ys) ∧
      HOL.ALL_DISTINCT (List.map Prod.fst xs) ∧ HOL.EVERY (fun x => bvi_tmcProof.free_names n x.fst) xs →
    HOL.ALL_DISTINCT (List.map Prod.fst ys) ∧ HOL.EVERY (fun x => bvi_tmcProof.free_names n1 x.fst) ys := by
  intro b n xs n1 ys h
  unfold bvi_tmc.compile_prog at h
  split at h
  · exact compile_each_ALL_DISTINCT h
  · rcases h with ⟨hc, hd, hf⟩
    cases hc
    exact ⟨hd, hf⟩

/- HOL4: compile_each next prog = (next1,prog2) ∧ next MOD bvl_to_bvi_namespaces = 3 ∧ bvl_num_stubs ≤ next ∧
  EVERY ($¬ ∘ (λn. n MOD bvl_to_bvi_namespaces = 3) ∘ FST) (FILTER ($<= bvl_num_stubs ∘ FST) prog) ⇒
  namespace_rel (fromAList prog) (fromAList prog2) -/
theorem compile_each_namespace_rel : ∀ {next : Nat}
  {prog : List (Nat × Nat × bvi.exp × backend_common.metadata)} {next1 : Nat}
  {prog2 : List (Nat × Nat × bvi.exp × backend_common.metadata)},
  bvi_tmc.compile_each next prog = (next1, prog2) ∧
      bvi_tmcProof.in_ns_3 next ∧
        backend_common.bvl_num_stubs ≤ next ∧
          HOL.EVERY (fun x => ¬bvi_tmcProof.in_ns_3 x.fst)
            (HOL.FILTER (fun x => backend_common.bvl_num_stubs ≤ x.fst) prog) →
    bvi_tmcProof.namespace_rel (sptree.fromAList prog) (sptree.fromAList prog2) := by
  intro next prog next1 prog2 h
  rcases h with ⟨hc, hns, hstub, hev⟩
  have hprog : ∀ n, n ∈ prog.map Prod.fst → backend_common.bvl_num_stubs ≤ n → ¬ in_ns_3 n := by
    intro n hn hle
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    have := (Aux.EVERY_iff _ _).1 hev x (by rw [Aux.FILTER_eq]; simp [hx, hle])
    exact this
  have hback : ∀ n, n ∈ prog2.map Prod.fst → n ∈ prog.map Prod.fst ∨ next ≤ n ∧ in_ns_3 n := by
    intro n hn
    rcases compile_each_MEM ⟨hc, hn⟩ with h | ⟨h1, h2, k, hk⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      unfold in_ns_3 at hns ⊢
      rw [hk, Nat.add_mul_mod_self_right]; exact hns
  have hkeep : ∀ n, n ∈ prog.map Prod.fst → n ∈ prog2.map Prod.fst := by
    intro n hn
    have := Aux.M11PartA.compile_each_keeps prog next n hn
    rwa [hc] at this
  refine ⟨?_, ?_, ?_⟩
  · rintro n ⟨hn, hle⟩
    rw [Aux.M11PartA.mem_domain_fromAList] at hn
    by_cases h3 : in_ns_3 n
    · rw [if_pos h3, Aux.M11PartA.mem_domain_fromAList]
      exact fun hm => hprog n hm hle h3
    · rw [if_neg h3, Aux.M11PartA.mem_domain_fromAList]
      rcases hback n hn with h | h
      · exact h
      · exact absurd h.2 h3
  · rintro n ⟨hn, hle⟩
    rw [Aux.M11PartA.mem_domain_fromAList] at hn
    exact hprog n hn hle
  · rintro n ⟨hn, hlt⟩
    rw [Aux.M11PartA.mem_domain_fromAList] at hn ⊢
    rcases hback n hn with h | h
    · exact h
    · omega

/- HOL4: namespace_rel x y ∧ namespace_rel t s ∧ DISJOINT (domain s) (domain y) ⇒ namespace_rel (union x t) (union y s) -/
theorem namespace_rel_union : ∀ {α : Type} {x y t s : HOL.num_map α},
  bvi_tmcProof.namespace_rel x y ∧ bvi_tmcProof.namespace_rel t s ∧ HOL.DISJOINT (sptree.domain s) (sptree.domain y) →
    bvi_tmcProof.namespace_rel (sptree.union x t) (sptree.union y s) := by
  intro α x y t s h
  rcases h with ⟨hxy, hts, hd⟩
  have du (a b : HOL.num_map α) (n : Nat) : n ∈ sptree.domain (sptree.union a b) ↔ n ∈ sptree.domain a ∨ n ∈ sptree.domain b := by
    change sptree.domain (sptree.union a b) n ↔ sptree.domain a n ∨ sptree.domain b n
    rw [Aux.domain_iff, Aux.lookup_union, Aux.domain_iff, Aux.domain_iff]
    cases sptree.lookup n a <;> simp
  have hdis : ∀ n, n ∈ sptree.domain s → ¬ n ∈ sptree.domain y := by
    intro n hs hy
    have hh := congrFun hd n
    have hh' : sptree.domain s n → ¬ sptree.domain y n := by
      simpa [HOL.DISJOINT, HOL.INTER, HOL.EMPTY] using hh
    exact hh' hs hy
  unfold bvi_tmcProof.namespace_rel at *
  constructor
  · intro n hn
    rcases hn with ⟨hn, hbound⟩
    rw [du y s n] at hn
    by_cases hi : in_ns_3 n
    · rw [du x t n]
      simp only [if_pos hi]
      intro hx
      rcases hx with hx | ht
      · exact (hxy.2.1 n ⟨hx, hbound⟩) hi
      · exact (hts.2.1 n ⟨ht, hbound⟩) hi
    · rw [du x t n]
      simp only [if_neg hi]
      rcases hn with hy | hs
      · have hh := hxy.1 n ⟨hy, hbound⟩
        simp [hi] at hh
        exact Or.inl hh
      · have hh := hts.1 n ⟨hs, hbound⟩
        simp [hi] at hh
        exact Or.inr hh
  constructor
  · intro n hn
    rcases hn with ⟨hn, hbound⟩
    rw [du x t n] at hn
    rcases hn with hx | ht
    · exact hxy.2.1 n ⟨hx, hbound⟩
    · exact hts.2.1 n ⟨ht, hbound⟩
  · intro n hn
    rcases hn with ⟨hn, hsmall⟩
    rw [du y s n] at hn
    rw [du x t n]
    rcases hn with hy | hs
    · exact Or.inl (hxy.2.2 n ⟨hy, hsmall⟩)
    · exact Or.inr (hts.2.2 n ⟨hs, hsmall⟩)

/- HOL4: code_rel x y ∧ code_rel t s ∧ DISJOINT (domain s) (domain y) ⇒ code_rel (union x t) (union y s) -/
theorem code_rel_union : ∀ {x y t s : HOL.num_map (Nat × bvi.exp × backend_common.metadata)},
  bvi_tmcProof.code_rel x y ∧ bvi_tmcProof.code_rel t s ∧ HOL.DISJOINT (sptree.domain s) (sptree.domain y) →
    bvi_tmcProof.code_rel (sptree.union x t) (sptree.union y s) := by
  intro x y t s h
  rcases h with ⟨hxy, hts, hd⟩
  unfold bvi_tmcProof.code_rel at *
  intro loc arity exp md hloc
  rw [Aux.lookup_union] at hloc
  cases hx : sptree.lookup loc x with
  | some v =>
    simp [hx] at hloc
    rcases v with ⟨a, e, m⟩
    have htuple : (a, e, m) = (arity, exp, md) := by simpa using hloc
    cases htuple
    obtain ⟨hno, nm, hnone, hsome⟩ := hxy loc arity exp md hx
    refine ⟨hno, ?_⟩
    refine ⟨nm, ?_, ?_⟩
    · intro heq
      have hy := hnone heq
      rw [Aux.lookup_union]
      simp [hy]
    · intro wrap work heq
      have hh := hsome wrap work heq
      rw [Aux.lookup_union]
      simp only [hh.1]
      rw [Aux.lookup_union, hh.2]
      constructor
      · trivial
      · rfl
  | none =>
    simp [hx] at hloc
    obtain ⟨hno, nm, hnone, hsome⟩ := hts loc arity exp md hloc
    refine ⟨hno, ?_⟩
    refine ⟨nm, ?_, ?_⟩
    · intro he
      rw [Aux.lookup_union]
      have hyloc : sptree.lookup loc y = none := by
        by_cases hyl : sptree.lookup loc y = none
        · exact hyl
        · exfalso
          have hdy : sptree.domain y loc := by
            obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hyl
            exact (Aux.domain_iff y loc).mpr ⟨v, hv⟩
          have hds : sptree.domain s loc := by
            rw [Aux.domain_iff]
            exact ⟨_, hnone he⟩
          have hh := congrFun hd loc
          have hdis : ¬(sptree.domain s loc ∧ sptree.domain y loc) := by
            simpa [HOL.DISJOINT, HOL.INTER, HOL.EMPTY] using hh
          exact hdis ⟨hds, hdy⟩
      simp [hyloc, hnone he]
    · intro wrap work he
      have hh := hsome wrap work he
      rw [Aux.lookup_union]
      have hyloc : sptree.lookup loc y = none := by
        by_cases hyl : sptree.lookup loc y = none
        · exact hyl
        · exfalso
          have hdy : sptree.domain y loc := by
            obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hyl
            exact (Aux.domain_iff y loc).mpr ⟨v, hv⟩
          have hds : sptree.domain s loc := by
            rw [Aux.domain_iff]
            exact ⟨_, hh.1⟩
          have hh' := congrFun hd loc
          have hdis : ¬(sptree.domain s loc ∧ sptree.domain y loc) := by
            simpa [HOL.DISJOINT, HOL.INTER, HOL.EMPTY] using hh'
          exact hdis ⟨hds, hdy⟩
      by_cases hy : sptree.lookup nm y = none
      · simp [hyloc, hh.1]
        rw [Aux.lookup_union, hy]
        exact hh.2
      · have hdy : nm ∈ sptree.domain y := by
          exact (Aux.domain_iff y nm).mpr (Option.ne_none_iff_exists'.mp hy)
        have hds : nm ∈ sptree.domain s := by
          exact (Aux.domain_iff s nm).mpr ⟨_, hh.2⟩
        exfalso
        have hh' := congrFun hd nm
        have hdis : ¬(nm ∈ sptree.domain s ∧ nm ∈ sptree.domain y) := by
          simpa [HOL.DISJOINT, HOL.INTER, HOL.EMPTY] using hh'
        exact hdis ⟨hds, hdy⟩

/- HOL4: state_rel f s t ⇒ code_rel s.code t.code -/
theorem state_rel_code_rel : ∀ {f : HOL.fmap Nat Nat} {β φ : Type} {s : bviSem.state (Nat × β) φ}
  {t : bviSem.state β φ}, bvi_tmcProof.state_rel f s t → bvi_tmcProof.code_rel s.code t.code := by
  intro f β φ s t h
  exact h.2.2.2.2.2.2.2.1

/- HOL4: ∀next prog prog2 loc exp arity md.
    free_names next loc ∧ lookup loc (fromAList prog) = SOME (arity, exp, md) ∧
    compile_exp loc next arity exp = NONE ∧
    compile_each next prog = (next1, prog2) ⇒
      lookup loc (fromAList prog2) = SOME (arity, exp, md) -/
theorem compile_each_untouched : ∀ {next1 : Nat} (next : Nat)
  (prog prog2 : List (Nat × Nat × bvi.exp × backend_common.metadata)) (loc : Nat) (exp : bvi.exp) (arity : Nat)
  (md : backend_common.metadata),
  bvi_tmcProof.free_names next loc ∧
      sptree.lookup loc (sptree.fromAList prog) = some (arity, exp, md) ∧
        bvi_tmc.compile_exp loc next arity exp = none ∧ bvi_tmc.compile_each next prog = (next1, prog2) →
    sptree.lookup loc (sptree.fromAList prog2) = some (arity, exp, md) := by
  intro next1 next prog
  induction prog generalizing next1 next with
  | nil =>
    intro prog2 loc exp arity md h
    simp [Aux.lookup_fromAList, ALOOKUP] at h
  | cons p ps ih =>
    intro prog2 loc exp arity md h
    rcases h with ⟨hfree, hl, hnone, hc⟩
    obtain ⟨l, a, e, m⟩ := p
    rw [Aux.lookup_fromAList, Aux.ALOOKUP_cons] at hl
    rw [Aux.lookup_fromAList]
    simp only [bvi_tmc.compile_each] at hc
    by_cases hll : l = loc
    · subst hll
      rw [if_pos rfl] at hl
      cases hl
      rw [hnone] at hc
      cases hc
      simp [Aux.ALOOKUP_cons]
    · rw [if_neg hll, ← Aux.lookup_fromAList] at hl
      split at hc
      · cases hc
        rw [Aux.ALOOKUP_cons, if_neg hll, ← Aux.lookup_fromAList]
        exact ih next _ loc exp arity md ⟨hfree, hl, hnone, rfl⟩
      · cases hc
        rw [Aux.ALOOKUP_cons, if_neg hll, Aux.ALOOKUP_cons, if_neg (is_free_name hfree),
          ← Aux.lookup_fromAList]
        exact ih _ _ loc exp arity md
          ⟨more_free_names hfree, hl, compile_exp_next_addr _ _ _ _ hnone, rfl⟩

/- HOL4: ∀next prog prog2 loc exp arity md.
    ALL_DISTINCT (MAP FST prog) ∧ EVERY (free_names next o FST) prog ∧
    free_names next loc ∧ lookup loc (fromAList prog) = SOME (arity, exp, md) ∧
    (∃w. compile_exp loc next arity exp = SOME w) ∧
    compile_each next prog = (next1, prog2) ⇒
      ∃k. ∀wrap work.
        compile_exp loc (next + bvl_to_bvi_namespaces * k) arity exp = SOME (wrap, work) ⇒
          lookup loc (fromAList prog2) = SOME (arity, wrap, md) ∧
          lookup (next + bvl_to_bvi_namespaces * k) (fromAList prog2) = SOME (arity + 2, work, add_annotation BVI_Worker md) -/
theorem compile_each_touched : ∀ {next1 : Nat} (next : Nat)
  (prog prog2 : List (Nat × Nat × bvi.exp × backend_common.metadata)) (loc : Nat) (exp : bvi.exp) (arity : Nat)
  (md : backend_common.metadata),
  HOL.ALL_DISTINCT (List.map Prod.fst prog) ∧
      HOL.EVERY (fun x => bvi_tmcProof.free_names next x.fst) prog ∧
        bvi_tmcProof.free_names next loc ∧
          sptree.lookup loc (sptree.fromAList prog) = some (arity, exp, md) ∧
            (∃ w, bvi_tmc.compile_exp loc next arity exp = some w) ∧ bvi_tmc.compile_each next prog = (next1, prog2) →
    ∃ k,
      ∀ (wrap work : bvi.exp),
        bvi_tmc.compile_exp loc (next + backend_common.bvl_to_bvi_namespaces * k) arity exp = some (wrap, work) →
          sptree.lookup loc (sptree.fromAList prog2) = some (arity, wrap, md) ∧
            sptree.lookup (next + backend_common.bvl_to_bvi_namespaces * k) (sptree.fromAList prog2) =
              some (arity + 2, work, backend_common.add_annotation backend_common.BVI_Worker md) := by
  intro next1 next prog
  induction prog generalizing next1 next with
  | nil =>
    intro prog2 loc exp arity md h
    simp [Aux.lookup_fromAList, ALOOKUP] at h
  | cons p ps ih =>
    intro prog2 loc exp arity md h
    rcases h with ⟨hdist, hev, hfree, hl, hsome, hc⟩
    obtain ⟨l, a, e, m⟩ := p
    simp only [List.map_cons, HOL.ALL_DISTINCT] at hdist
    have hfl : free_names next l := hev.1
    rw [Aux.lookup_fromAList, Aux.ALOOKUP_cons] at hl
    simp only [Aux.lookup_fromAList]
    simp only [bvi_tmc.compile_each] at hc
    by_cases hll : l = loc
    · subst hll
      rw [if_pos rfl] at hl
      cases hl
      obtain ⟨⟨w1, w2⟩, hw⟩ := hsome
      rw [hw] at hc
      cases hc
      refine ⟨0, ?_⟩
      intro wrap work hww
      rw [Nat.mul_zero, Nat.add_zero] at hww ⊢
      rw [hw] at hww
      cases hww
      simp [Aux.ALOOKUP_cons, (is_free_name hfree).symm]
    · rw [if_neg hll, ← Aux.lookup_fromAList] at hl
      split at hc
      · cases hc
        obtain ⟨k, hk⟩ := ih next _ loc exp arity md ⟨hdist.2, hev.2, hfree, hl, hsome, rfl⟩
        refine ⟨k, fun wrap work hw => ?_⟩
        have := hk wrap work hw
        rw [Aux.ALOOKUP_cons, if_neg hll, Aux.ALOOKUP_cons, if_neg (fun h => hfl k h.symm)]
        simpa only [Aux.lookup_fromAList] using this
      · cases hc
        obtain ⟨w, hw0⟩ := hsome
        obtain ⟨k, hk⟩ := ih (next + bvl_to_bvi_namespaces) _ loc exp arity md
          ⟨hdist.2, EVERY_free_names_SUCSUC _ _ _ hev.2, more_free_names hfree, hl,
            compile_exp_SOME_irrel _ _ _ _ _ _ hw0, rfl⟩
        have he : next + bvl_to_bvi_namespaces * (k + 1) =
            next + bvl_to_bvi_namespaces + bvl_to_bvi_namespaces * k := by
          rw [Nat.mul_succ]; omega
        refine ⟨k + 1, fun wrap work hw => ?_⟩
        rw [he] at hw
        have := hk wrap work hw
        have hne : ¬ next = next + bvl_to_bvi_namespaces * (k + 1) := by
          simp only [bvl_to_bvi_namespaces]; omega
        rw [Aux.ALOOKUP_cons, if_neg hll, Aux.ALOOKUP_cons, if_neg (is_free_name hfree),
          Aux.ALOOKUP_cons, if_neg (fun h => hfl (k + 1) h.symm), Aux.ALOOKUP_cons, if_neg hne, he]
        simpa only [Aux.lookup_fromAList] using this

/- HOL4: compile_each next prog = (next1,prog2) ∧ ALL_DISTINCT (MAP FST prog) ∧ EVERY (free_names next ∘ FST) prog ∧
  EVERY (no_mutcons ∘ FST ∘ SND ∘ SND) prog ⇒
  code_rel (fromAList prog) (fromAList prog2) -/
theorem compile_each_code_rel : ∀ {next : Nat}
  {prog : List (Nat × Nat × bvi.exp × backend_common.metadata)} {next1 : Nat}
  {prog2 : List (Nat × Nat × bvi.exp × backend_common.metadata)},
  bvi_tmc.compile_each next prog = (next1, prog2) ∧
      HOL.ALL_DISTINCT (List.map Prod.fst prog) ∧
        HOL.EVERY (fun x => bvi_tmcProof.free_names next x.fst) prog ∧
          HOL.EVERY (fun x => bvi_tmcProof.no_mutcons x.snd.snd.fst) prog →
    bvi_tmcProof.code_rel (sptree.fromAList prog) (sptree.fromAList prog2) := by
  intro next prog next1 prog2 h
  rcases h with ⟨hc, hdist, hfree, hmut⟩
  intro loc arity exp md hl
  have hfl := EVERY_free_names_thm _ prog next loc _ ⟨hfree, hl⟩
  refine ⟨?_, ?_⟩
  · have hl' := hl
    rw [Aux.lookup_fromAList] at hl'
    exact (Aux.EVERY_iff _ _).1 hmut _ (Aux.ALOOKUP_some_mem _ _ _ hl')
  · cases he : bvi_tmc.compile_exp loc next arity exp with
    | none =>
      refine ⟨next, fun _ => compile_each_untouched next prog prog2 loc exp arity md ⟨hfl, hl, he, hc⟩, ?_⟩
      intro wrap work hw
      rw [he] at hw; cases hw
    | some w =>
      obtain ⟨k, hk⟩ := compile_each_touched next prog prog2 loc exp arity md
        ⟨hdist, hfree, hfl, hl, ⟨w, he⟩, hc⟩
      refine ⟨next + bvl_to_bvi_namespaces * k, ?_, hk⟩
      intro hn
      obtain ⟨w', hw'⟩ := compile_exp_SOME_irrel loc next (next + bvl_to_bvi_namespaces * k) arity exp w he
      rw [hw'] at hn; cases hn

/- HOL4: ∀f v1 v2 f'. v_rel f v1 v2 ∧ f ⊑ f' ⇒ v_rel f' v1 v2 -/
theorem v_rel_submap : ∀ (f : HOL.fmap Nat Nat) (v1 v2 : bvlSem.v) (f' : HOL.fmap Nat Nat),
  bvi_tmcProof.v_rel f v1 v2 ∧ HOL.SUBMAP f f' → bvi_tmcProof.v_rel f' v1 v2 := by
  intro f v1 v2 f' h
  have hs := h.2
  induction h.1 using bvi_tmcProof.v_rel.rec with
  | Number i => exact .Number i
  | Word64 w => exact .Word64 w
  | CodePtr n => exact .CodePtr n
  | RefPtr b n m hm =>
      exact .RefPtr b n m ((Aux.SUBMAP_iff f f').mp hs n m hm)
  | Block n xs ys hxy ih => exact .Block n xs ys ih
  | Nil => exact .Nil
  | Cons x y xs ys hv htail ihv iht => exact .Cons x y xs ys (ihv ⟨hv, hs⟩) iht

/- HOL4: LIST_REL (v_rel f) env1 env2 ∧ f ⊑ f' ⇒ LIST_REL (v_rel f') env1 env2 -/
theorem list_rel_submap : ∀ {f : HOL.fmap Nat Nat} {env1 env2 : List bvlSem.v} {f' : HOL.fmap Nat Nat},
  HOL.LIST_REL (bvi_tmcProof.v_rel f) env1 env2 ∧ HOL.SUBMAP f f' → HOL.LIST_REL (bvi_tmcProof.v_rel f') env1 env2 := by
  intro f env1 env2 f' h
  rw [Aux.LIST_REL_iff] at h ⊢
  rcases h.1 with ⟨hlen, hidx⟩
  refine ⟨hlen, ?_⟩
  intro i hi
  exact v_rel_submap f env1[i] env2[i] f' ⟨hidx i hi, h.2⟩


/- HOL4: env_rel opt f env1 env2 ∧ f ⊑ f' ⇒ env_rel opt f' env1 env2 -/
theorem env_rel_submap : ∀ {opt : Prop} {f : HOL.fmap Nat Nat} {env1 env2 : List bvlSem.v}
  {f' : HOL.fmap Nat Nat},
  bvi_tmcProof.env_rel opt f env1 env2 ∧ HOL.SUBMAP f f' → bvi_tmcProof.env_rel opt f' env1 env2 := by
  intro opt f env1 env2 f' h
  rcases h.1 with ⟨xs, ys, heq, hl, ho⟩
  exact ⟨xs, ys, heq, list_rel_submap ⟨hl, h.2⟩, ho⟩

/- HOL4: ∀opt f env1 env2. env_rel opt f env1 env2 ⇒ env_rel F f env1 env2 -/
theorem env_rel_relax_opt : ∀ (opt : Prop) (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v),
  bvi_tmcProof.env_rel opt f env1 env2 → bvi_tmcProof.env_rel False f env1 env2 := by
  intro opt f env1 env2 ⟨xs, ys, heq, hl, ho⟩
  exact ⟨xs, ys, heq, hl, by intro h; contradiction⟩

/- HOL4: env_rel opt f env1 env2 ∧ v_rel f a b ⇒ env_rel opt f (a::env1) (b::env2) -/
theorem env_rel_cons : ∀ {opt : Prop} {f : HOL.fmap Nat Nat} {env1 env2 : List bvlSem.v} {a b : bvlSem.v},
  bvi_tmcProof.env_rel opt f env1 env2 ∧ bvi_tmcProof.v_rel f a b →
    bvi_tmcProof.env_rel opt f (a :: env1) (b :: env2) := by
  intro opt f env1 env2 a b h
  rcases h with ⟨⟨xs, ys, heq, hl, ho⟩, hv⟩
  refine ⟨b :: xs, ys, ?_, ?_, ho⟩
  · simpa [heq]
  · simp only [HOL.LIST_REL]
    exact ⟨hv, hl⟩

/- HOL4: env_rel opt f env1 env2 ∧ LIST_REL (v_rel f) a b ⇒ env_rel opt f (a ++ env1) (b ++ env2) -/
theorem env_rel_append : ∀ {opt : Prop} {f : HOL.fmap Nat Nat} {env1 env2 a b : List bvlSem.v},
  bvi_tmcProof.env_rel opt f env1 env2 ∧ HOL.LIST_REL (bvi_tmcProof.v_rel f) a b →
    bvi_tmcProof.env_rel opt f (a ++ env1) (b ++ env2) := by
  intro opt f env1 env2 a b h
  rcases h with ⟨⟨xs, ys, heq, hl, ho⟩, hab⟩
  refine ⟨b ++ xs, ys, ?_, ?_, ho⟩
  · simpa [heq, List.append_assoc]
  · exact Aux.LIST_REL_append (v_rel f) a b env1 xs hab hl

/- HOL4: ∀f env1 env2. env_rel T f env1 env2 ⇒ LENGTH env2 = LENGTH env1 + 2 -/
theorem env_rel_length_opt : ∀ (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v),
  bvi_tmcProof.env_rel True f env1 env2 → env2.length = env1.length + 2 := by
  intro f env1 env2 ⟨xs, ys, heq, hl, ho⟩
  have ho' := ho True.intro
  rw [heq, List.length_append, Aux.LIST_REL_length _ _ _ hl]
  omega

/- HOL4: ∀f env1 env2. env_rel F f env1 env2 ⇒ LENGTH env2 ≥ LENGTH env1 -/
theorem env_rel_length_non_opt : ∀ (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v),
  bvi_tmcProof.env_rel False f env1 env2 → env2.length ≥ env1.length := by
  intro f env1 env2 ⟨xs, ys, heq, hl, ho⟩
  rw [heq, List.length_append, Aux.LIST_REL_length _ _ _ hl]
  omega

/- HOL4: ∀opt f env1 env2. env_rel opt f env1 env2 ⇒ LENGTH env2 ≥ LENGTH env1 -/
theorem env_rel_length : ∀ (opt : Prop) (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v),
  bvi_tmcProof.env_rel opt f env1 env2 → env2.length ≥ env1.length := by
  intro opt f env1 env2 h
  exact env_rel_length_non_opt f env1 env2 (env_rel_relax_opt opt f env1 env2 h)

/- HOL4: ∀f env env'.
    env_rel T f env env' ⇒
    ∃hole_ptr hole_idx. env'❲LENGTH env❳ = RefPtr F hole_ptr ∧ env'❲LENGTH env + 1❳ = Number hole_idx -/
theorem env_rel_extras_opt : ∀ (f : HOL.fmap Nat Nat) (env env' : List bvlSem.v),
  bvi_tmcProof.env_rel True f env env' →
    ∃ hole_ptr hole_idx,
      HOL.EL env.length env' = bvlSem.RefPtr False hole_ptr ∧ HOL.EL (env.length + 1) env' = bvlSem.Number hole_idx := by
  intro f env env' ⟨xs, ys, heq, hl, ho⟩
  have ho' := ho True.intro
  obtain ⟨hp, hi, h0, h1, hs⟩ := ho'.2
  have el0 : ∀ (as bs : List bvlSem.v), HOL.EL as.length (as ++ bs) = HOL.EL 0 bs := by
    intro as
    induction as with
    | nil => simp [HOL.EL]
    | cons x xs ih => intro bs; simp [HOL.EL, HOL.TL, ih]
  have el1 : ∀ (as bs : List bvlSem.v), HOL.EL (as.length + 1) (as ++ bs) = HOL.EL 1 bs := by
    intro as
    induction as with
    | nil => simp [HOL.EL]
    | cons x xs ih => intro bs; simp [HOL.EL, HOL.TL, ih]
  refine ⟨hp, hi, ?_, ?_⟩
  · rw [heq, Aux.LIST_REL_length _ _ _ hl]
    simpa [el0 xs ys] using h0
  · rw [heq, Aux.LIST_REL_length _ _ _ hl]
    simpa [el1 xs ys] using h1

/- HOL4: ∀opt f env1 env2 n. env_rel opt f env1 env2 ∧ n < LENGTH env1 ⇒ v_rel f env1❲n❳ env2❲n❳ -/
theorem env_rel_el_v_rel : ∀ (opt : Prop) (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v) (n : Nat),
  bvi_tmcProof.env_rel opt f env1 env2 ∧ n < env1.length → bvi_tmcProof.v_rel f (HOL.EL n env1) (HOL.EL n env2) := by
  intro opt f env1 env2 n h
  rcases h.1 with ⟨xs, ys, heq, hl, ho⟩
  rw [Aux.LIST_REL_iff] at hl
  have hi := hl.2 n h.2
  have hx : n < xs.length := by rw [← hl.1]; exact h.2
  rw [heq]
  have hxy : n < (xs ++ ys).length := by simp [List.length_append]; omega
  rw [Aux.EL_eq n env1 h.2, Aux.EL_eq n (xs ++ ys) hxy]
  rw [List.getElem_append_left hx]
  exact hi

/- HOL4: ∀f env1 env2.
    env_rel T f env1 env2 ⇒
    ∃env2' hole_ptr hole_idx.
      env_rel F f env1 env2' ∧ env2 = env2' ++ [RefPtr F hole_ptr; Number hole_idx] ∧ small_enough_int hole_idx -/
theorem env_rel_strip_extras : ∀ (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v),
  bvi_tmcProof.env_rel True f env1 env2 →
    ∃ env2' hole_ptr hole_idx,
      bvi_tmcProof.env_rel False f env1 env2' ∧
        env2 = env2' ++ [bvlSem.RefPtr False hole_ptr, bvlSem.Number hole_idx] ∧
          backend_common.small_enough_int hole_idx := by
  intro f env1 env2 h
  rcases h with ⟨xs, ys, heq, hl, ho⟩
  obtain ⟨hlen, hp, hi, h0, h1, hs⟩ := ho True.intro
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
      cases ys with
      | nil => simp at hlen
      | cons y0 ys =>
          have hys : ys = [] := by simp at hlen; exact hlen
          subst ys
          have h0' : y = .RefPtr False hp := by simpa [HOL.EL] using h0
          have h1' : y0 = .Number hi := by simpa [HOL.EL] using h1
          subst y
          subst y0
          refine ⟨xs, hp, hi, ?_, ?_, hs⟩
          · exact ⟨xs, [], by simp, hl, by intro hfalse; contradiction⟩
          · simpa [heq]

/- HOL4: ∀n t f s s'.
    state_rel f s s' ∧ s.clock = SUC n ∧ s'.clock = SUC n ∧ SUC n ≥ t ⇒ state_rel f (dec_clock t s) (dec_clock t s') -/
theorem state_rel_dec : ∀ {κ φ : Type} (n t : Nat) (f : HOL.fmap Nat Nat) (s : bviSem.state (Nat × κ) φ)
  (s' : bviSem.state κ φ),
  bvi_tmcProof.state_rel f s s' ∧ s.clock = n + 1 ∧ s'.clock = n + 1 ∧ n + 1 ≥ t →
    bvi_tmcProof.state_rel f (bviSem.dec_clock t s) (bviSem.dec_clock t s') := by
  intro κ φ n t f s s' h
  rcases h.1 with ⟨href, hclock, harch, hglob, hffi, hco, hcomp, hcode, hns, hinput, hnamespace, hinj, hptr⟩
  refine ⟨href, ?_, harch, hglob, hffi, hco, hcomp, hcode, hns, hinput, hnamespace, hinj, hptr⟩
  · simp only [bviSem.dec_clock]
    rw [h.2.2.1, h.2.1]

/- HOL4: ∀n f s s'. state_rel f s s' ⇒ state_rel f (s with clock := n) (s' with clock := n) -/
theorem state_rel_with_clock : ∀ {κ φ : Type} (n : Nat) (f : HOL.fmap Nat Nat)
  (s : bviSem.state (Nat × κ) φ) (s' : bviSem.state κ φ),
  bvi_tmcProof.state_rel f s s' →
    bvi_tmcProof.state_rel f
      { refs := s.refs, clock := n, arch_width := s.arch_width, global := s.global, compile := s.compile,
        compile_oracle := s.compile_oracle, code := s.code, ffi := s.ffi, ptr_eq_oracle := s.ptr_eq_oracle }
      { refs := s'.refs, clock := n, arch_width := s'.arch_width, global := s'.global, compile := s'.compile,
        compile_oracle := s'.compile_oracle, code := s'.code, ffi := s'.ffi, ptr_eq_oracle := s'.ptr_eq_oracle } := by
  intro κ φ n f s s' h
  rcases h with ⟨href, hclock, harch, hglob, hffi, hco, hcomp, hcode, hns, hinput, hnamespace, hinj, hptr⟩
  exact ⟨href, rfl, harch, hglob, hffi, hco, hcomp, hcode, hns, hinput, hnamespace, hinj, hptr⟩

/- HOL4: ∀f refs refs' k v. state_ref_rel f refs refs' ∧ k ∉ FRANGE f ⇒ state_ref_rel f refs refs'⟨k ↦ v⟩ -/
theorem state_ref_rel_filled : ∀ (f : HOL.fmap Nat Nat) (refs refs' : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (k : Nat) (v : bvlSem.ref bvlSem.v),
  bvi_tmcProof.state_ref_rel f refs refs' ∧ ¬k ∈ HOL.FRANGE f →
    bvi_tmcProof.state_ref_rel f refs (HOL.FUPDATE refs' (k, v)) := by
  intro f refs refs' k v h
  rcases h.1 with ⟨hdom, hrel⟩
  refine ⟨hdom, ?_⟩
  intro i x hi
  obtain ⟨j, y, hf, hr, ht⟩ := hrel i x hi
  refine ⟨j, y, hf, hr, ?_⟩
  by_cases hj : j = k
  · subst j
    exfalso
    apply h.2
    refine ⟨i, (Aux.FDOM_iff f i).mpr ⟨k, hf⟩, ?_⟩
    simp only [HOL.FAPPLY, HOL.FLOOKUP] at hf ⊢
    rw [hf]
  · simpa [HOL.FLOOKUP, HOL.FUPDATE, hj] using ht

/- HOL4: ∀f s s' k v. state_rel f s s' ∧ k ∉ FRANGE f ⇒ state_rel f s (s' with refs := s'.refs⟨k ↦ v⟩) -/
theorem state_rel_filled : ∀ {κ φ : Type} (f : HOL.fmap Nat Nat) (s : bviSem.state (Nat × κ) φ)
  (s' : bviSem.state κ φ) (k : Nat) (v : bvlSem.ref bvlSem.v),
  bvi_tmcProof.state_rel f s s' ∧ ¬k ∈ HOL.FRANGE f →
    bvi_tmcProof.state_rel f s
      { refs := HOL.FUPDATE s'.refs (k, v), clock := s'.clock, arch_width := s'.arch_width, global := s'.global,
        compile := s'.compile, compile_oracle := s'.compile_oracle, code := s'.code, ffi := s'.ffi,
        ptr_eq_oracle := s'.ptr_eq_oracle } := by
  intro κ φ f s s' k v h
  rcases h.1 with ⟨href, hclock, harch, hglob, hffi, hco, hcomp, hcode, hns, hinput, hnamespace, hinj, hptr⟩
  refine ⟨state_ref_rel_filled f s.refs s'.refs k v ⟨href, h.2⟩, hclock, harch, hglob, hffi, hco, hcomp,
    hcode, hns, hinput, hnamespace, hinj, hptr⟩

/- HOL4: ∀f refs. holes_still_not_finalised f refs refs -/
theorem holes_still_not_finalised_refl : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs : HOL.fmap β (bvlSem.ref γ)), bvi_tmcProof.holes_still_not_finalised f refs refs := by
  intro α β γ inst f refs ptr hfr hh
  exact hh

/- HOL4: ∀f refs refs' ptr tag l c r.
    holes_still_not_finalised f refs refs' ⇒ holes_still_not_finalised f refs refs'⟨ptr ↦ MutBlock tag F l c r⟩ -/
theorem holes_still_not_finalised_ins : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs refs' : HOL.fmap β (bvlSem.ref γ)) (ptr : β) (tag : Nat) (l : List γ) (c : γ) (r : List γ),
  bvi_tmcProof.holes_still_not_finalised f refs refs' →
    bvi_tmcProof.holes_still_not_finalised f refs (HOL.FUPDATE refs' (ptr, bvlSem.MutBlock tag False l c r)) := by
  intro α β γ inst f refs refs' ptr tag l c r h ptr0 hfr hh
  have hh' := h ptr0 hfr hh
  rcases hh' with ⟨tag0, left0, child0, right0, hlookup⟩
  by_cases heq : ptr0 = ptr
  · subst ptr0
    exact ⟨tag, l, c, r, by simp [HOL.FLOOKUP, HOL.FUPDATE]⟩
  · exact ⟨tag0, left0, child0, right0, by simpa [HOL.FLOOKUP, HOL.FUPDATE, heq] using hlookup⟩

/- HOL4: ∀f refs refs' ptr tag l c r.
    holes_still_not_finalised f refs⟨ptr ↦ MutBlock tag F l c r⟩ refs' ⇒ holes_still_not_finalised f refs refs' -/
theorem holes_still_not_finalised_del : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs refs' : HOL.fmap β (bvlSem.ref γ)) (ptr : β) (tag : Nat) (l : List γ) (c : γ) (r : List γ),
  bvi_tmcProof.holes_still_not_finalised f (HOL.FUPDATE refs (ptr, bvlSem.MutBlock tag False l c r)) refs' →
    bvi_tmcProof.holes_still_not_finalised f refs refs' := by
  intro α β γ inst f refs refs' ptr tag l c r h ptr0 hfr hh
  by_cases heq : ptr0 = ptr
  · subst ptr0
    exact h ptr hfr ⟨tag, l, c, r, by simp [HOL.FLOOKUP, HOL.FUPDATE]⟩
  · apply h ptr0 hfr
    rcases hh with ⟨tag0, left0, child0, right0, hlookup⟩
    exact ⟨tag0, left0, child0, right0, by simpa [HOL.FLOOKUP, HOL.FUPDATE, heq] using hlookup⟩

/- HOL4: ∀f refs changed. holes_unchanged_except f refs refs changed -/
theorem holes_unchanged_except_refl : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs : HOL.fmap β (bvlSem.ref γ)) (changed : HOL.set β), bvi_tmcProof.holes_unchanged_except f refs refs changed := by
  intro α β γ inst f refs changed ptr tag fin left child right hfr hlookup
  exact ⟨fin, child, hlookup, fun _ => rfl⟩

/- HOL4: ∀f f' refs refs' changed.
    holes_unchanged_except f refs refs' changed ∧ f ⊑ f' ⇒ holes_unchanged_except f' refs refs' changed -/
theorem holes_unchanged_except_submap : ∀ {α β γ : Type} [inst : Nonempty β] (f f' : HOL.fmap α β)
  (refs refs' : HOL.fmap β (bvlSem.ref γ)) (changed : HOL.set β),
  bvi_tmcProof.holes_unchanged_except f refs refs' changed ∧ HOL.SUBMAP f f' →
    bvi_tmcProof.holes_unchanged_except f' refs refs' changed := by
  intro α β γ inst f f' refs refs' changed h ptr tag fin left child right hfr hlookup
  have hfr0 : ¬ptr ∈ HOL.FRANGE f := by
    intro hp
    apply hfr
    rcases hp with ⟨k, hkdom, hkval⟩
    obtain ⟨v, hv⟩ := (Aux.FDOM_iff f k).mp hkdom
    have hv' := (Aux.SUBMAP_iff f f').mp h.2 k v hv
    refine ⟨k, (Aux.FDOM_iff f' k).mpr ⟨v, hv'⟩, ?_⟩
    simpa [HOL.FAPPLY, hv', hv] using hkval
  exact h.1 ptr tag fin left child right hfr0 hlookup

/- HOL4: ∀f f' refs refs' refs'' changed.
    holes_unchanged_except f refs refs' changed ∧ holes_unchanged_except f' refs' refs'' changed ∧
    only_fresh f f' refs ∧ f ⊑ f' ⇒
    holes_unchanged_except f refs refs'' changed -/
theorem holes_unchanged_except_trans : ∀ (f f' : HOL.fmap Nat Nat)
  (refs refs' refs'' : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (changed : HOL.set Nat),
  bvi_tmcProof.holes_unchanged_except f refs refs' changed ∧
      bvi_tmcProof.holes_unchanged_except f' refs' refs'' changed ∧
        bvi_tmcProof.only_fresh f f' refs ∧ HOL.SUBMAP f f' →
    bvi_tmcProof.holes_unchanged_except f refs refs'' changed := by
  intro f f' refs refs' refs'' changed h
  intro ptr tag fin left child right hfr hlookup
  obtain ⟨fin', child', hlookup', heq'⟩ := h.1 ptr tag fin left child right hfr hlookup
  have hfr' : ¬ptr ∈ HOL.FRANGE f' := by
    intro hp
    have hdom : ptr ∈ HOL.FDOM refs := (misc.FDOM_FLOOKUP ptr refs).mpr ⟨_, hlookup⟩
    exact h.2.2.1 ptr hp hfr hdom
  obtain ⟨fin'', child'', hlookup'', heq''⟩ := h.2.1 ptr tag fin' left child' right hfr' hlookup'
  exact ⟨fin'', child'', hlookup'', fun hn => by
    exact (heq' hn).trans (heq'' hn)⟩

/- HOL4: ∀f f' refs refs' refs'' changed.
    holes_still_not_finalised f refs refs' ∧ holes_still_not_finalised f' refs' refs'' ∧ only_fresh f f' refs ∧ f ⊑ f' ⇒
    holes_still_not_finalised f refs refs'' -/
theorem holes_still_not_finalised_trans : ∀ (f f' : HOL.fmap Nat Nat)
  (refs refs' refs'' : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (changed : HOL.set Nat),
  bvi_tmcProof.holes_still_not_finalised f refs refs' ∧
      bvi_tmcProof.holes_still_not_finalised f' refs' refs'' ∧ bvi_tmcProof.only_fresh f f' refs ∧ HOL.SUBMAP f f' →
    bvi_tmcProof.holes_still_not_finalised f refs refs'' := by
  intro f f' refs refs' refs'' changed h ptr hfr hh
  have hh' := h.1 ptr hfr hh
  have hfr' : ¬ptr ∈ HOL.FRANGE f' := by
    intro hp
    have hdom : ptr ∈ HOL.FDOM refs := (misc.FDOM_FLOOKUP ptr refs).mpr (by
      rcases hh with ⟨tag, left, child, right, hl⟩
      exact ⟨.MutBlock tag False left child right, hl⟩)
    exact h.2.2.1 ptr hp hfr hdom
  exact h.2.1 ptr hfr' hh'

/- HOL4: ∀f refs refs' changed changed'.
    holes_unchanged_except f refs refs' changed ∧ changed ⊆ changed' ⇒ holes_unchanged_except f refs refs' changed' -/
theorem holes_unchanged_except_subset : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs refs' : HOL.fmap β (bvlSem.ref γ)) (changed changed' : HOL.set β),
  bvi_tmcProof.holes_unchanged_except f refs refs' changed ∧ HOL.SUBSET changed changed' →
    bvi_tmcProof.holes_unchanged_except f refs refs' changed' := by
  intro α β γ inst f refs refs' changed changed' h
  intro ptr tag fin left child right hfr hlookup
  rcases h.1 ptr tag fin left child right hfr hlookup with ⟨fin', child', hnew, heq⟩
  exact ⟨fin', child', hnew, fun hn => heq (fun hc => hn (h.2 ptr hc))⟩

/- HOL4: ∀f refs_old refs_new changed ptr v.
    holes_unchanged_except f refs_old⟨ptr ↦ v⟩ refs_new changed ∧ ptr ∉ FDOM refs_old ⇒
    holes_unchanged_except f refs_old refs_new (changed DIFF {ptr}) -/
theorem holes_unchanged_except_del : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs_old refs_new : HOL.fmap β (bvlSem.ref γ)) (changed : HOL.set β) (ptr : β) (v : bvlSem.ref γ),
  bvi_tmcProof.holes_unchanged_except f (HOL.FUPDATE refs_old (ptr, v)) refs_new changed ∧ ¬ptr ∈ HOL.FDOM refs_old →
    bvi_tmcProof.holes_unchanged_except f refs_old refs_new (HOL.DIFF changed (HOL.INSERT ptr HOL.EMPTY)) := by
  intro α β γ inst f refs_old refs_new changed ptr v h ptr0 tag fin left child right hfr hlookup
  have hne : ptr0 ≠ ptr := by
    intro he
    subst ptr0
    have hdom : ptr ∈ HOL.FDOM refs_old := (Aux.FDOM_iff refs_old ptr).mpr ⟨_, hlookup⟩
    exact h.2 hdom
  have hlookup' : HOL.FLOOKUP (HOL.FUPDATE refs_old (ptr, v)) ptr0 =
      some (bvlSem.MutBlock tag fin left child right) := by
    simpa [HOL.FLOOKUP, HOL.FUPDATE, hne] using hlookup
  obtain ⟨fin', child', hnew, heq⟩ := h.1 ptr0 tag fin left child right hfr hlookup'
  refine ⟨fin', child', hnew, ?_⟩
  intro hn
  apply heq
  intro hc
  apply hn
  refine ⟨hc, ?_⟩
  intro he
  rcases he with he | he
  · exact hne he
  · exact he.elim

/- HOL4: ∀f refs_old refs_new changed ptr v.
    holes_unchanged_except f refs_old⟨ptr ↦ v⟩ refs_new {ptr} ∧ ptr ∉ FDOM refs_old ⇒
    holes_unchanged_except f refs_old refs_new ∅ -/
theorem holes_unchanged_except_del_SING : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs_old refs_new : HOL.fmap β (bvlSem.ref γ)) (changed : HOL.set β) (ptr : β) (v : bvlSem.ref γ),
  bvi_tmcProof.holes_unchanged_except f (HOL.FUPDATE refs_old (ptr, v)) refs_new (HOL.INSERT ptr HOL.EMPTY) ∧
      ¬ptr ∈ HOL.FDOM refs_old →
    bvi_tmcProof.holes_unchanged_except f refs_old refs_new HOL.EMPTY := by
  intro α β γ inst f refs_old refs_new changed ptr v h
  have hd := holes_unchanged_except_del f refs_old refs_new (HOL.INSERT ptr HOL.EMPTY) ptr v h
  have heq : HOL.DIFF (HOL.INSERT ptr HOL.EMPTY) (HOL.INSERT ptr HOL.EMPTY) = HOL.EMPTY := by
    funext x
    simp [HOL.DIFF, HOL.INSERT, HOL.EMPTY]
  rw [heq] at hd
  exact hd

/- HOL4: ∀f refs_old refs_new changed ptr tag fin l c r.
    holes_unchanged_except f refs_old⟨ptr ↦ MutBlock tag fin l c r⟩ refs_new ∅ ∧
    FLOOKUP refs_old ptr = SOME (MutBlock tag fin' l c' r) ⇒
    holes_unchanged_except f refs_old refs_new {ptr} -/
theorem holes_unchanged_except_changed : ∀ {α β γ δ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs_old refs_new : HOL.fmap β (bvlSem.ref γ)) (changed : δ) (ptr : β) (tag : Nat) (fin fin' : Prop)
  (l : List γ) (c c' : γ) (r : List γ),
  bvi_tmcProof.holes_unchanged_except f (HOL.FUPDATE refs_old (ptr, bvlSem.MutBlock tag fin l c r)) refs_new HOL.EMPTY ∧
      HOL.FLOOKUP refs_old ptr = some (bvlSem.MutBlock tag fin' l c' r) →
    bvi_tmcProof.holes_unchanged_except f refs_old refs_new (HOL.INSERT ptr HOL.EMPTY) := by
  intro α β γ δ inst f refs_old refs_new changed ptr tag fin fin' l c c' r h ptr0 tag0 fin0 left child right hfr hlookup
  by_cases heq : ptr0 = ptr
  · subst ptr0
    have hv : bvlSem.MutBlock tag0 fin0 left child right = bvlSem.MutBlock tag fin' l c' r :=
      Option.some.inj (hlookup.symm.trans h.2)
    cases hv
    have hup : HOL.FLOOKUP (HOL.FUPDATE refs_old (ptr, bvlSem.MutBlock tag fin l c r)) ptr =
        some (bvlSem.MutBlock tag fin l c r) := by simp [HOL.FLOOKUP, HOL.FUPDATE]
    obtain ⟨finNew, childNew, hnew, _⟩ := h.1 ptr tag fin l c r hfr hup
    refine ⟨finNew, childNew, hnew, ?_⟩
    intro hn
    exact False.elim (hn (Or.inl rfl))
  · have hlookup' : HOL.FLOOKUP (HOL.FUPDATE refs_old (ptr, bvlSem.MutBlock tag fin l c r)) ptr0 =
        some (bvlSem.MutBlock tag0 fin0 left child right) := by
      simpa [HOL.FLOOKUP, HOL.FUPDATE, heq] using hlookup
    obtain ⟨finNew, childNew, hnew, heqChild⟩ := h.1 ptr0 tag0 fin0 left child right hfr hlookup'
    refine ⟨finNew, childNew, hnew, ?_⟩
    intro _
    apply heqChild
    change ¬ False
    intro hfalse
    exact hfalse

/- HOL4: ∀f refs_old refs_new changed ptr tag fin l c r.
    holes_unchanged_except f refs_old refs_new ∅ ∧ FLOOKUP refs_old ptr = SOME (MutBlock tag fin' l c' r) ⇒
    holes_unchanged_except f refs_old refs_new⟨ptr ↦ MutBlock tag fin l c r⟩ {ptr} -/
theorem holes_unchanged_except_filled : ∀ {α β γ δ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs_old refs_new : HOL.fmap β (bvlSem.ref γ)) (changed : δ) (ptr : β) (tag : Nat) (fin fin' : Prop)
  (l : List γ) (c c' : γ) (r : List γ),
  bvi_tmcProof.holes_unchanged_except f refs_old refs_new HOL.EMPTY ∧
      HOL.FLOOKUP refs_old ptr = some (bvlSem.MutBlock tag fin' l c' r) →
    bvi_tmcProof.holes_unchanged_except f refs_old (HOL.FUPDATE refs_new (ptr, bvlSem.MutBlock tag fin l c r))
      (HOL.INSERT ptr HOL.EMPTY) := by
  intro α β γ δ inst f refs_old refs_new changed ptr tag fin fin' l c c' r h ptr0 tag0 fin0 left child right hfr hlookup
  by_cases heq : ptr0 = ptr
  · subst ptr0
    have hv : bvlSem.MutBlock tag0 fin0 left child right = bvlSem.MutBlock tag fin' l c' r := by
      have hlookeq := hlookup.symm.trans h.2
      exact Option.some.inj hlookeq
    cases hv
    refine ⟨fin, c, ?_, ?_⟩
    · simp [HOL.FLOOKUP, HOL.FUPDATE]
    · intro hn
      exact False.elim (hn (Or.inl rfl))
  · obtain ⟨fin', child', hnew, heq'⟩ := h.1 ptr0 tag0 fin0 left child right hfr hlookup
    refine ⟨fin', child', ?_, ?_⟩
    · simpa [HOL.FLOOKUP, HOL.FUPDATE, heq] using hnew
    · intro hn
      apply heq'
      change ¬ False
      intro hfalse
      exact hfalse

/- HOL4: ∀f f' env env' hole_ptr hole_idx refs refs' c changed.
    hole_has_val f env (env' ++ [RefPtr F hole_ptr; Number hole_idx]) refs c ∧ only_fresh f f' refs ∧
    holes_unchanged_except f refs refs' changed ∧ hole_ptr ∉ changed ⇒
    hole_has_val f' env (env' ++ [RefPtr F hole_ptr; Number hole_idx]) refs' c -/
theorem unchanged_hole_has_val : ∀ (f f' : HOL.fmap Nat Nat) (env env' : List bvlSem.v) (hole_ptr : Nat)
  (hole_idx : Int) (refs refs' : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (c : bvlSem.v) (changed : HOL.set Nat),
  bvi_tmcProof.hole_has_val f env (env' ++ [bvlSem.RefPtr False hole_ptr, bvlSem.Number hole_idx]) refs c ∧
      bvi_tmcProof.only_fresh f f' refs ∧
        bvi_tmcProof.holes_unchanged_except f refs refs' changed ∧ ¬hole_ptr ∈ changed →
    bvi_tmcProof.hole_has_val f' env (env' ++ [bvlSem.RefPtr False hole_ptr, bvlSem.Number hole_idx]) refs' c := by
  intro f f' env env' hole_ptr hole_idx refs refs' c changed h
  rcases h.1 with ⟨hlen, hole_ptr0, tag, fin, left, right, hp, hi, hs, hfr, href⟩
  have henv : env'.length = env.length := by
    simpa [List.length_append] using hlen
  have hptr : hole_ptr0 = hole_ptr := by
    rw [show env.length = env'.length by omega] at hp
    rw [Aux.EL_eq _ _ (by simp [List.length_append]) , List.getElem_append_right (by omega)] at hp
    simpa using hp.symm
  subst hole_ptr0
  obtain ⟨fin', child', href', heq⟩ := h.2.2.1 hole_ptr tag fin left c right hfr href
  have hchild : child' = c := by
    exact (heq h.2.2.2).symm
  refine ⟨hlen, hole_ptr, tag, fin', left, right, hp, hi, hs, ?_, ?_⟩
  · intro hpfr
    have hdom : hole_ptr ∈ HOL.FDOM refs := (Aux.FDOM_iff refs hole_ptr).mpr ⟨_, href⟩
    exact (h.2.1 hole_ptr hpfr hfr) hdom
  · simpa [hchild] using href'

/- HOL4: ∀f f' env1 env2 refs c. hole_has_val f' env1 env2 refs c ∧ f ⊑ f' ⇒ hole_has_val f env1 env2 refs c -/
theorem hole_has_val_submap : ∀ (f f' : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v)
  (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (c : bvlSem.v),
  bvi_tmcProof.hole_has_val f' env1 env2 refs c ∧ HOL.SUBMAP f f' → bvi_tmcProof.hole_has_val f env1 env2 refs c := by
  intro f f' env1 env2 refs c h
  rcases h.1 with ⟨hlen, hole_ptr, tag, finalised, left, right, hp, hi, hs, hfr, href⟩
  refine ⟨hlen, hole_ptr, tag, finalised, left, right, hp, hi, hs, ?_, href⟩
  intro hptr
  rcases hptr with ⟨x, hxdom, hxval⟩
  obtain ⟨v, hv⟩ := (Aux.FDOM_iff f x).mp hxdom
  have hv' := (Aux.SUBMAP_iff f f').mp h.2 x v hv
  apply hfr
  refine ⟨x, (Aux.FDOM_iff f' x).mpr ⟨v, hv'⟩, ?_⟩
  simpa [HOL.FAPPLY, hv, hv'] using hxval

/- HOL4: ∀f env env' refs c vs vs'.
    hole_has_val f env env' refs c ∧ LIST_REL (v_rel f) vs vs' ⇒ hole_has_val f (vs ++ env) (vs' ++ env') refs c -/
theorem hole_has_val_append : ∀ (f : HOL.fmap Nat Nat) (env env' : List bvlSem.v)
  (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (c : bvlSem.v) (vs vs' : List bvlSem.v),
  bvi_tmcProof.hole_has_val f env env' refs c ∧ HOL.LIST_REL (bvi_tmcProof.v_rel f) vs vs' →
    bvi_tmcProof.hole_has_val f (vs ++ env) (vs' ++ env') refs c := by
  intro f env env' refs c vs vs' h
  rcases h.1 with ⟨hlen, hole_ptr, tag, fin, left, right, hp, hi, hs, hfr, href⟩
  have hlenrel := Aux.LIST_REL_length _ _ _ h.2
  have hlen' : env'.length = env.length + 2 := by
    simpa [List.length_append] using hlen
  have hidx : (vs ++ env).length = vs'.length + env.length := by
    simp only [List.length_append]
    omega
  refine ⟨?_, hole_ptr, tag, fin, left, right, ?_, ?_, hs, hfr, href⟩
  · simp only [List.length_append]
    omega
  · have hb : (vs ++ env).length < (vs' ++ env').length := by
      simp only [List.length_append]
      omega
    rw [Aux.EL_eq _ _ hb, List.getElem_append_right (by omega)]
    have hp' := hp
    rw [Aux.EL_eq _ _ (by omega)] at hp'
    simpa [List.length_append, hlenrel] using hp'
  · have hb : (vs ++ env).length + 1 < (vs' ++ env').length := by
      simp only [List.length_append]
      omega
    have hi' := hi
    rw [Aux.EL_eq _ _ (by omega)] at hi'
    have hpref : vs'.length ≤ (vs ++ env).length + 1 := by
      simp [List.length_append, hlenrel]
      omega
    calc
      HOL.EL ((vs ++ env).length + 1) (vs' ++ env') = (vs' ++ env')[(vs ++ env).length + 1] := Aux.EL_eq _ _ hb
      _ = env'[(vs ++ env).length + 1 - vs'.length] := List.getElem_append_right hpref
      _ = _ := by
        have heqidx : (vs ++ env).length + 1 - vs'.length = env.length + 1 := by
          simp [List.length_append, hlenrel]
          omega
        simpa only [heqidx] using hi'

/- HOL4: ∀f. hole_has_val f (vs ++ env) (vs' ++ env') refs c ∧ LIST_REL (v_rel f) vs vs' ⇒ hole_has_val f env env' refs c -/
theorem hole_has_val_unappend : ∀ {vs env vs' env' : List bvlSem.v}
  {refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)} {c : bvlSem.v} (f : HOL.fmap Nat Nat),
  bvi_tmcProof.hole_has_val f (vs ++ env) (vs' ++ env') refs c ∧ HOL.LIST_REL (bvi_tmcProof.v_rel f) vs vs' →
    bvi_tmcProof.hole_has_val f env env' refs c := by
  intro vs env vs' env' refs c f h
  rcases h.1 with ⟨hlen, hole_ptr, tag, fin, left, right, hp, hi, hs, hfr, href⟩
  have hlenrel := Aux.LIST_REL_length _ _ _ h.2
  have hvs : vs.length = vs'.length := hlenrel
  have hlen' : env'.length = env.length + 2 := by
    simp only [List.length_append] at hlen
    omega
  refine ⟨?_, hole_ptr, tag, fin, left, right, ?_, ?_, hs, hfr, href⟩
  · rw [List.length_append, List.length_append] at hlen
    omega
  · have hb : (vs ++ env).length < (vs' ++ env').length := by
      have hl : (vs ++ env).length = vs.length + env.length := by simp
      have hr : (vs' ++ env').length = vs'.length + env'.length := by simp
      rw [hl, hr]
      omega
    have hpref : vs'.length ≤ (vs ++ env).length := by simp [List.length_append, hvs]
    have hget := List.getElem_append_right (as := vs') (bs := env') (i := (vs ++ env).length) hpref (h₂ := hb)
    have hpget := (Aux.EL_eq _ _ hb).symm.trans hp
    have heqidx : (vs ++ env).length - vs'.length = env.length := by
      simp [List.length_append, hvs]
    have hp0 : env'[env.length] = bvlSem.RefPtr False hole_ptr := by
      simpa only [heqidx] using hget.symm.trans hpget
    exact (Aux.EL_eq _ _ (by omega)).trans hp0
  · have hb : (vs ++ env).length + 1 < (vs' ++ env').length := by
      have hl : (vs ++ env).length = vs.length + env.length := by simp
      have hr : (vs' ++ env').length = vs'.length + env'.length := by simp
      rw [hl, hr]
      omega
    have hpref : vs'.length ≤ (vs ++ env).length + 1 := by simp [List.length_append, hvs]; omega
    have hget := List.getElem_append_right (as := vs') (bs := env') (i := (vs ++ env).length + 1) hpref (h₂ := hb)
    have higet := (Aux.EL_eq _ _ hb).symm.trans hi
    have heqidx : (vs ++ env).length + 1 - vs'.length = env.length + 1 := by
      simp [List.length_append, hvs]
      omega
    have hi0 : env'[env.length + 1] = bvlSem.Number (Int.ofNat left.length) := by
      simpa only [heqidx] using hget.symm.trans higet
    exact (Aux.EL_eq _ _ (by omega)).trans hi0


/- HOL4: ∀f env env' s c n. hole_has_val f env env' s.refs c ∧ s.clock = SUC n ⇒ hole_has_val f env env' (dec_clock 1 s).refs c -/
theorem hole_has_val_dec : ∀ {κ φ : Type} (f : HOL.fmap Nat Nat) (env env' : List bvlSem.v)
  (s : bviSem.state κ φ) (c : bvlSem.v) (n : Nat),
  bvi_tmcProof.hole_has_val f env env' s.refs c ∧ s.clock = n + 1 →
    bvi_tmcProof.hole_has_val f env env' (bviSem.dec_clock 1 s).refs c := by
  intro κ φ f env env' s c n h
  simpa [bviSem.dec_clock] using h.1

/- HOL4: ∀f refs. only_fresh f f refs -/
theorem only_fresh_refl : ∀ (f : HOL.fmap Nat Nat) (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  bvi_tmcProof.only_fresh f f refs := by
  intro f refs n hn hnot
  exact (hnot hn).elim

/- HOL4: ∀f f' f'' refs refs'. only_fresh f f' refs ∧ only_fresh f' f'' refs' ∧ FDOM refs ⊆ FDOM refs' ⇒ only_fresh f f'' refs -/
theorem only_fresh_trans : ∀ (f f' f'' : HOL.fmap Nat Nat)
  (refs refs' : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  bvi_tmcProof.only_fresh f f' refs ∧
      bvi_tmcProof.only_fresh f' f'' refs' ∧ HOL.SUBSET (HOL.FDOM refs) (HOL.FDOM refs') →
    bvi_tmcProof.only_fresh f f'' refs := by
  intro f f' f'' refs refs' h n hn hnot
  intro hdom
  have hnot' : ¬n ∈ HOL.FRANGE f' := by
    intro hn'
    exact h.1 n hn' hnot hdom
  exact h.2.1 n hn hnot' (h.2.2 n hdom)

/- HOL4: ∀f f' f'' refs. only_fresh f f'' refs ∧ f' ⊑ f'' ⇒ only_fresh f f' refs -/
theorem only_fresh_submap : ∀ (f f' f'' : HOL.fmap Nat Nat) (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  bvi_tmcProof.only_fresh f f'' refs ∧ HOL.SUBMAP f' f'' → bvi_tmcProof.only_fresh f f' refs := by
  intro f f' f'' refs h n hn hnot
  apply h.1 n
  · rcases hn with ⟨k, hkdom, hkval⟩
    obtain ⟨m, hm⟩ := (Aux.FDOM_iff f' k).mp hkdom
    have hmval : m = n := by simpa [HOL.FAPPLY, hm] using hkval
    have hm' := (Aux.SUBMAP_iff f' f'').mp h.2 k m hm
    refine ⟨k, (Aux.FDOM_iff f'' k).mpr ⟨m, hm'⟩, ?_⟩
    simpa [HOL.FAPPLY, hm', hmval]
  · exact hnot

/- HOL4: ptr ∈ FDOM refs_old ∧ ptr ∉ FRANGE f ∧ only_fresh f f' refs_old ⇒ ptr ∉ FRANGE f' -/
theorem non_fresh_not_in_frange : ∀ {refs_old : HOL.fmap Nat (bvlSem.ref bvlSem.v)} {ptr : Nat}
  {f f' : HOL.fmap Nat Nat},
  ptr ∈ HOL.FDOM refs_old ∧ ¬ptr ∈ HOL.FRANGE f ∧ bvi_tmcProof.only_fresh f f' refs_old → ¬ptr ∈ HOL.FRANGE f' := by
  intro refs_old ptr f f' h hp
  exact (h.2.2 ptr hp h.2.1) h.1

/- HOL4: ∀refs. (LEAST ptr. ptr ∉ FDOM refs) ∉ FDOM refs -/
theorem fresh_ptr_fresh : ∀ {β : Type} (refs : HOL.fmap Nat β),
  ¬(HOL.LEAST fun ptr => ¬ptr ∈ HOL.FDOM refs) ∈ HOL.FDOM refs := by
  intro β refs
  obtain ⟨l, hl⟩ := refs.finite
  have bound : ∀ l : List Nat, ∃ n, ∀ x ∈ l, x < n := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨a + n + 1, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have hxlt := hn x hx
          omega
  obtain ⟨n, hn⟩ := bound l
  have hex : ∃ n, ¬n ∈ HOL.FDOM refs := by
    refine ⟨n, ?_⟩
    intro hdom
    obtain ⟨v, hv⟩ := (Aux.FDOM_iff refs n).mp hdom
    have hmem : n ∈ l := hl n (by simp [hv])
    exact (Nat.lt_irrefl n) (hn n hmem)
  exact (Aux.LEAST_spec (fun ptr => ¬ptr ∈ HOL.FDOM refs) hex).1

/- HOL4: ∀f s_refs t_refs. state_ref_rel f s_refs t_refs ⇒ (LEAST ptr. ptr ∉ FDOM t_refs) ∉ FRANGE f -/
theorem fresh_not_in_range_f : ∀ (f : HOL.fmap Nat Nat)
  (s_refs t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  bvi_tmcProof.state_ref_rel f s_refs t_refs → ¬(HOL.LEAST fun ptr => ¬ptr ∈ HOL.FDOM t_refs) ∈ HOL.FRANGE f := by
  intro f s_refs t_refs h hp
  let ptr := HOL.LEAST (fun ptr => ¬ptr ∈ HOL.FDOM t_refs)
  change ptr ∈ HOL.FRANGE f at hp
  rcases hp with ⟨n, hfd, hval⟩
  have hdoms : n ∈ HOL.FDOM s_refs := by
    rw [← h.1]
    exact hfd
  obtain ⟨v, hv⟩ := (Aux.FDOM_iff s_refs n).mp hdoms
  obtain ⟨j, w, hf, hr, ht⟩ := h.2 n v hv
  have hj : j = ptr := by
    have hlook : f.look n = some j := by simpa [HOL.FLOOKUP] using hf
    simpa [HOL.FAPPLY, hlook] using hval
  subst j
  have hdomt : ptr ∈ HOL.FDOM t_refs := (Aux.FDOM_iff t_refs ptr).mpr ⟨w, ht⟩
  exact (fresh_ptr_fresh t_refs) hdomt

/- HOL4: ∀f f' refs ptr v. only_fresh f f' refs⟨ptr ↦ v⟩ ∧ ptr ∉ FRANGE f ⇒ only_fresh f f' refs -/
theorem only_fresh_del : ∀ (f f' : HOL.fmap Nat Nat) (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (ptr : Nat) (v : bvlSem.ref bvlSem.v),
  bvi_tmcProof.only_fresh f f' (HOL.FUPDATE refs (ptr, v)) ∧ ¬ptr ∈ HOL.FRANGE f → bvi_tmcProof.only_fresh f f' refs := by
  intro f f' refs ptr v h n hn hnot
  intro hdom
  apply (h.1 n hn hnot)
  by_cases heq : n = ptr
  · subst n
    exact (Aux.FDOM_iff (HOL.FUPDATE refs (ptr, v)) ptr).mpr
      ⟨v, by simp [HOL.FLOOKUP, HOL.FUPDATE]⟩
  · obtain ⟨x, hx⟩ := (Aux.FDOM_iff refs n).mp hdom
    refine (Aux.FDOM_iff (HOL.FUPDATE refs (ptr, v)) n).mpr ⟨x, ?_⟩
    simpa [HOL.FLOOKUP, HOL.FUPDATE, heq] using hx

/- HOL4: ∀m k1 v1 k2 v2. k1 ≠ k2 ⇒ m⟨k1 ↦ v1; k2 ↦ v2⟩ = m⟨k2 ↦ v2; k1 ↦ v1⟩ -/
theorem flookup_com_neq : ∀ {α β : Type} (m : HOL.fmap α β) (k1 : α) (v1 : β) (k2 : α) (v2 : β),
  k1 ≠ k2 → HOL.FUPDATE (HOL.FUPDATE m (k1, v1)) (k2, v2) = HOL.FUPDATE (HOL.FUPDATE m (k2, v2)) (k1, v1) := by
  intro α β m k1 v1 k2 v2 hne
  apply Aux.fmap_ext
  intro x
  simp only [Aux.look_FUPDATE]
  by_cases h1 : x = k1 <;> by_cases h2 : x = k2 <;> simp [h1, h2, hne, Ne.symm hne]

/- HOL4: ∀refs_old refs ptr f tag left left' v v' right right'.
    mb_rel f refs_old (refs \\ ptr) v v' ∧ LIST_REL (v_rel f) left left' ∧ LIST_REL (v_rel f) right right' ∧
    FLOOKUP refs ptr = SOME (MutBlock tag F left' v' right') ∧ ptr ∉ FRANGE f ∧ ptr ∉ FDOM refs_old ⇒
    mb_rel f refs_old refs (Block tag (left ++ [v] ++ right)) (RefPtr F ptr) -/
theorem mb_rel_cons : ∀ (refs_old refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (ptr : Nat)
  (f : HOL.fmap Nat Nat) (tag : Nat) (left left' : List bvlSem.v) (v v' : bvlSem.v) (right right' : List bvlSem.v),
  bvi_tmcProof.mb_rel f refs_old (HOL.fdomsub refs ptr) v v' ∧
      HOL.LIST_REL (bvi_tmcProof.v_rel f) left left' ∧
        HOL.LIST_REL (bvi_tmcProof.v_rel f) right right' ∧
          HOL.FLOOKUP refs ptr = some (bvlSem.MutBlock tag False left' v' right') ∧
            ¬ptr ∈ HOL.FRANGE f ∧ ¬ptr ∈ HOL.FDOM refs_old →
    bvi_tmcProof.mb_rel f refs_old refs (bvlSem.Block tag (left ++ [v] ++ right)) (bvlSem.RefPtr False ptr) := by
  intro refs_old refs ptr f tag left left' v v' right right' h
  rcases h with ⟨hchild, hleft, hright, hlookup, hfr, hdom⟩
  exact .block refs tag (left ++ [v] ++ right) ptr False tag left' v' right' left right v
    (by simp) hfr hdom hlookup rfl rfl hleft hchild hright

/- HOL4: ∀f refs_old refs v1 v2 ptr tag left ptr' right.
    mb_rel f refs_old refs v1 v2 ∧ FLOOKUP refs ptr = SOME (MutBlock tag F left (RefPtr F ptr') right) ∧
    ptr' ∉ FDOM refs ∧ ptr' ∉ FDOM refs_old ∧ ptr' ∉ FRANGE f ⇒
    mb_rel f refs_old (refs \\ ptr) v1 v2 -/
theorem mb_rel_del : ∀ (f : HOL.fmap Nat Nat) (refs_old refs : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (v1 v2 : bvlSem.v) (ptr tag : Nat) (left : List bvlSem.v) (ptr' : Nat) (right : List bvlSem.v),
  bvi_tmcProof.mb_rel f refs_old refs v1 v2 ∧
      HOL.FLOOKUP refs ptr = some (bvlSem.MutBlock tag False left (bvlSem.RefPtr False ptr') right) ∧
        ¬ptr' ∈ HOL.FDOM refs ∧ ¬ptr' ∈ HOL.FDOM refs_old ∧ ¬ptr' ∈ HOL.FRANGE f →
    bvi_tmcProof.mb_rel f refs_old (HOL.fdomsub refs ptr) v1 v2 := by
  intro f refs_old refs v1 v2 ptr tag left ptr' right h
  rcases h with ⟨hrel, hl, hd, hdo, hfr⟩
  have look : ∀ (r : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (k x : Nat),
      HOL.FLOOKUP (HOL.fdomsub r k) x = if x = k then none else HOL.FLOOKUP r x := by
    intro r k x
    simp only [HOL.FLOOKUP, HOL.fdomsub, Aux.look_DRESTRICT, HOL.COMPL, HOL.INSERT, HOL.EMPTY]
    by_cases hx : x = k <;> simp [hx]
  have hnone : ∀ (r : HOL.fmap Nat (bvlSem.ref bvlSem.v)), ¬ ptr' ∈ HOL.FDOM r → HOL.FLOOKUP r ptr' = none := by
    intro r hr
    cases hh : HOL.FLOOKUP r ptr' with
    | none => rfl
    | some v => exact absurd ((Aux.FDOM_iff r ptr').2 ⟨v, hh⟩) hr
  replace hd := hnone refs hd
  unfold mb_rel at hrel ⊢
  induction hrel with
  | base refs x y hs hv => exact .base _ x y hs hv
  | block refs tg xs p b tag' left' child' right' l r child hb hpf hpo hlp ht hxs hll hchild hrr ih =>
    by_cases hp : p = ptr
    · subst hp
      rw [hlp] at hl
      injection hl with hl
      injection hl with h1 h2 h3 h4 h5
      subst h4
      exfalso
      generalize hq : HOL.fdomsub refs p = q at hchild
      generalize hz : bvlSem.RefPtr False ptr' = z at hchild
      cases hchild with
      | base _ _ _ _ hv =>
        subst hz
        cases hv with
        | RefPtr _ n m hm =>
          exact hfr ⟨n, (Aux.FDOM_iff f n).2 ⟨ptr', hm⟩, Aux.FAPPLY_of_look f n ptr' hm⟩
      | block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlq =>
        injection hz with _ hz
        subst hz; subst hq
        rw [look, hd] at hlq
        split at hlq <;> cases hlq
    · refine .block _ tg xs p b tag' left' child' right' l r child hb hpf hpo ?_ ht hxs hll ?_ hrr
      · rw [look, if_neg hp]; exact hlp
      · have hcomm : HOL.fdomsub (HOL.fdomsub refs ptr) p = HOL.fdomsub (HOL.fdomsub refs p) ptr := by
          apply Aux.fmap_ext
          intro x
          have look' : ∀ (r : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (k x : Nat),
              (HOL.fdomsub r k).look x = if x = k then none else r.look x := look
          rw [look', look', look', look']
          by_cases hx : x = p <;> by_cases hy : x = ptr <;> simp [hx, hy]
        rw [hcomm]
        apply ih
        · rw [look, if_neg (Ne.symm hp)]; exact hl
        · rw [look, hd]; split <;> rfl

/- HOL4: ∀f s_refs t_refs ptr ptr' v w.
    state_ref_rel f s_refs t_refs ∧ fmap_inj f ∧ FLOOKUP f ptr = SOME ptr' ∧ ref_rel f v w ⇒
    state_ref_rel f s_refs⟨ptr ↦ v⟩ t_refs⟨ptr' ↦ w⟩ -/
theorem state_ref_rel_update : ∀ (f : HOL.fmap Nat Nat)
  (s_refs t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (ptr ptr' : Nat) (v w : bvlSem.ref bvlSem.v),
  bvi_tmcProof.state_ref_rel f s_refs t_refs ∧
      bvi_tmcProof.fmap_inj f ∧ HOL.FLOOKUP f ptr = some ptr' ∧ bvi_tmcProof.ref_rel f v w →
    bvi_tmcProof.state_ref_rel f (HOL.FUPDATE s_refs (ptr, v)) (HOL.FUPDATE t_refs (ptr', w)) := by
  intro f s_refs t_refs ptr ptr' v w h
  rcases h with ⟨hrel0, hinj, hmap, href⟩
  rcases hrel0 with ⟨hdom, hrel⟩
  have hptrs : ptr ∈ HOL.FDOM s_refs := by
    rw [← hdom]
    exact (Aux.FDOM_iff f ptr).mpr ⟨ptr', hmap⟩
  obtain ⟨sx, hsx⟩ := (Aux.FDOM_iff s_refs ptr).mp hptrs
  obtain ⟨j, sy, hj, hry, hty⟩ := hrel ptr sx hsx
  have hj' : j = ptr' := by
    exact Option.some.inj (hj.symm.trans hmap)
  subst j
  have hptrt : ptr' ∈ HOL.FDOM t_refs := (Aux.FDOM_iff t_refs ptr').mpr ⟨sy, hty⟩
  refine ⟨?_, ?_⟩
  · funext i
    by_cases hi : i = ptr
    · subst i
      have hm : f.look ptr = some ptr' := by simpa [HOL.FLOOKUP] using hmap
      simp [HOL.FDOM, HOL.FUPDATE, hm]
    · have hd := congrFun hdom i
      simpa [HOL.FDOM, HOL.FUPDATE, hi, hptrt] using hd
  · intro i x hi
    by_cases hip : i = ptr
    · subst i
      simp [HOL.FLOOKUP, HOL.FUPDATE] at hi
      subst x
      refine ⟨ptr', w, hmap, href, ?_⟩
      simp [HOL.FLOOKUP, HOL.FUPDATE]
    · have hi' : HOL.FLOOKUP s_refs i = some x := by
        simpa [HOL.FLOOKUP, HOL.FUPDATE, hip] using hi
      obtain ⟨j, y, hf, hr, ht⟩ := hrel i x hi'
      have hj : j ≠ ptr' := by
        intro hjeq
        subst j
        have heq : i = ptr := hinj i ptr ptr' hf hmap
        exact hip heq
      refine ⟨j, y, hf, hr, ?_⟩
      simpa [HOL.FLOOKUP, HOL.FUPDATE, hj] using ht

/- HOL4: bvl_to_bvi (bvi_to_bvl s with refs := r) s = s with refs := r -/
theorem bvl_to_bvi_refs : ∀ {κ φ : Type} {s : bviSem.state κ φ} {r : HOL.fmap Nat (bvlSem.ref bvlSem.v)},
  bviSem.bvl_to_bvi
      (bviSem.bvi_to_bvl
        { refs := r, clock := s.clock, arch_width := s.arch_width, global := s.global, compile := s.compile,
          compile_oracle := s.compile_oracle, code := s.code, ffi := s.ffi, ptr_eq_oracle := s.ptr_eq_oracle })
      s =
    { refs := r, clock := s.clock, arch_width := s.arch_width, global := s.global, compile := s.compile,
      compile_oracle := s.compile_oracle, code := s.code, ffi := s.ffi, ptr_eq_oracle := s.ptr_eq_oracle } := by
  intro κ φ s r
  simp [bviSem.bvl_to_bvi, bviSem.bvi_to_bvl]

/- HOL4: ∀f p k v refs. FLOOKUP f p = SOME k ⇒ holes_unchanged_except f refs refs⟨k ↦ v⟩ ∅ -/
theorem holes_unchanged_except_frange_update : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β) (p : α) (k : β)
  (v : bvlSem.ref γ) (refs : HOL.fmap β (bvlSem.ref γ)),
  HOL.FLOOKUP f p = some k → bvi_tmcProof.holes_unchanged_except f refs (HOL.FUPDATE refs (k, v)) HOL.EMPTY := by
  intro α β γ inst f p k v refs hpk ptr tag fin left child right hfr hlookup
  have hne : ptr ≠ k := by
    intro he
    apply hfr
    refine ⟨p, (Aux.FDOM_iff f p).mpr ⟨k, hpk⟩, ?_⟩
    simp only [HOL.FAPPLY, HOL.FLOOKUP] at hpk ⊢
    rw [hpk, he]
  refine ⟨fin, child, ?_, fun _ => rfl⟩
  simpa [HOL.FLOOKUP, HOL.FUPDATE, hne] using hlookup

/- HOL4: ∀f p k v refs. FLOOKUP f p = SOME k ⇒ holes_still_not_finalised f refs refs⟨k ↦ v⟩ -/
theorem holes_still_not_finalised_frange_update : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β) (p : α) (k : β)
  (v : bvlSem.ref γ) (refs : HOL.fmap β (bvlSem.ref γ)),
  HOL.FLOOKUP f p = some k → bvi_tmcProof.holes_still_not_finalised f refs (HOL.FUPDATE refs (k, v)) := by
  intro α β γ inst f p k v refs hpk ptr hfr hh
  have hne : ptr ≠ k := by
    intro he
    apply hfr
    refine ⟨p, (Aux.FDOM_iff f p).mpr ⟨k, hpk⟩, ?_⟩
    simp only [HOL.FAPPLY, HOL.FLOOKUP] at hpk ⊢
    rw [hpk, he]
  rcases hh with ⟨tag, left, child, right, hlookup⟩
  exact ⟨tag, left, child, right, by simpa [HOL.FLOOKUP, HOL.FUPDATE, hne] using hlookup⟩

/- HOL4: ∀f f' v w. ref_rel f v w ∧ f ⊑ f' ⇒ ref_rel f' v w -/
theorem ref_rel_submap : ∀ (f f' : HOL.fmap Nat Nat) (v w : bvlSem.ref bvlSem.v),
  bvi_tmcProof.ref_rel f v w ∧ HOL.SUBMAP f f' → bvi_tmcProof.ref_rel f' v w := by
  intro f f' v w h
  cases h.1 with
  | ByteArray b bs => exact .ByteArray b bs
  | ValueArray xs ys hl => exact .ValueArray xs ys (list_rel_submap ⟨hl, h.2⟩)
  | Thunk tm x y hv => exact .Thunk tm x y (v_rel_submap f x y f' ⟨hv, h.2⟩)

/- HOL4: ∀f s_refs t_refs src tgt rv rw.
    state_ref_rel f s_refs t_refs ∧ src ∉ FDOM s_refs ∧ tgt ∉ FDOM t_refs ∧ tgt ∉ FRANGE f ∧ ref_rel f⟨src ↦ tgt⟩ rv rw ⇒
    state_ref_rel f⟨src ↦ tgt⟩ s_refs⟨src ↦ rv⟩ t_refs⟨tgt ↦ rw⟩ -/
theorem state_ref_rel_alloc : ∀ (f : HOL.fmap Nat Nat) (s_refs t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (src tgt : Nat) (rv rw : bvlSem.ref bvlSem.v),
  bvi_tmcProof.state_ref_rel f s_refs t_refs ∧
      ¬src ∈ HOL.FDOM s_refs ∧
        ¬tgt ∈ HOL.FDOM t_refs ∧ ¬tgt ∈ HOL.FRANGE f ∧ bvi_tmcProof.ref_rel (HOL.FUPDATE f (src, tgt)) rv rw →
    bvi_tmcProof.state_ref_rel (HOL.FUPDATE f (src, tgt)) (HOL.FUPDATE s_refs (src, rv))
      (HOL.FUPDATE t_refs (tgt, rw)) := by
  intro f s_refs t_refs src tgt rv rw h
  rcases h with ⟨hrel0, hsrc, htgt, hfr, hrv⟩
  rcases hrel0 with ⟨hdom, hrel⟩
  have hsrcf : ¬src ∈ HOL.FDOM f := by simpa [hdom] using hsrc
  have hsub : HOL.SUBMAP f (HOL.FUPDATE f (src, tgt)) := by
    apply (Aux.SUBMAP_iff f (HOL.FUPDATE f (src, tgt))).mpr
    intro k v hk
    by_cases hks : k = src
    · subst k
      exact False.elim (hsrcf ((Aux.FDOM_iff f src).mpr ⟨v, hk⟩))
    · simpa [HOL.FLOOKUP, HOL.FUPDATE, hks] using hk
  refine ⟨?_, ?_⟩
  · funext i
    by_cases hi : i = src
    · subst i
      simp [HOL.FDOM, HOL.FUPDATE]
    · have hd := congrFun hdom i
      simpa [HOL.FDOM, HOL.FUPDATE, hi] using hd
  · intro i x hi
    by_cases his : i = src
    · subst i
      simp [HOL.FLOOKUP, HOL.FUPDATE] at hi
      subst x
      refine ⟨tgt, rw, ?_, hrv, ?_⟩
      · simp [HOL.FLOOKUP, HOL.FUPDATE]
      · simp [HOL.FLOOKUP, HOL.FUPDATE]
    · have hi' : HOL.FLOOKUP s_refs i = some x := by
        simpa [HOL.FLOOKUP, HOL.FUPDATE, his] using hi
      obtain ⟨j, y, hf, hr, ht⟩ := hrel i x hi'
      have hj : j ≠ tgt := by
        intro hjeq
        subst j
        apply hfr
        refine ⟨i, (Aux.FDOM_iff f i).mpr ⟨tgt, hf⟩, ?_⟩
        simp only [HOL.FAPPLY]
        have hf' : f.look i = some tgt := by simpa [HOL.FLOOKUP] using hf
        rw [hf']
      refine ⟨j, y, ?_, ref_rel_submap f (HOL.FUPDATE f (src, tgt)) x y ⟨hr, hsub⟩, ?_⟩
      · simpa [HOL.FLOOKUP, HOL.FUPDATE, his] using hf
      · simpa [HOL.FLOOKUP, HOL.FUPDATE, hj] using ht

/- HOL4: ∀f s s' src tgt rv rw.
    state_rel f s s' ∧ src ∉ FDOM s.refs ∧ tgt ∉ FDOM s'.refs ∧ tgt ∉ FRANGE f ∧ ref_rel f⟨src ↦ tgt⟩ rv rw ⇒
    FLOOKUP f⟨src ↦ tgt⟩ src = SOME tgt ∧
    state_rel f⟨src ↦ tgt⟩ (s with refs := s.refs⟨src ↦ rv⟩) (s' with refs := s'.refs⟨tgt ↦ rw⟩) ∧ f ⊑ f⟨src ↦ tgt⟩ ∧
    only_fresh f f⟨src ↦ tgt⟩ s'.refs ∧ holes_unchanged_except f s'.refs s'.refs⟨tgt ↦ rw⟩ ∅ ∧
    holes_still_not_finalised f s'.refs s'.refs⟨tgt ↦ rw⟩ -/
theorem state_rel_alloc : ∀ {κ φ : Type} (f : HOL.fmap Nat Nat) (s : bviSem.state (Nat × κ) φ)
  (s' : bviSem.state κ φ) (src tgt : Nat) (rv rw : bvlSem.ref bvlSem.v),
  bvi_tmcProof.state_rel f s s' ∧
      ¬src ∈ HOL.FDOM s.refs ∧
        ¬tgt ∈ HOL.FDOM s'.refs ∧ ¬tgt ∈ HOL.FRANGE f ∧ bvi_tmcProof.ref_rel (HOL.FUPDATE f (src, tgt)) rv rw →
    HOL.FLOOKUP (HOL.FUPDATE f (src, tgt)) src = some tgt ∧
      bvi_tmcProof.state_rel (HOL.FUPDATE f (src, tgt))
          { refs := HOL.FUPDATE s.refs (src, rv), clock := s.clock, arch_width := s.arch_width, global := s.global,
            compile := s.compile, compile_oracle := s.compile_oracle, code := s.code, ffi := s.ffi,
            ptr_eq_oracle := s.ptr_eq_oracle }
          { refs := HOL.FUPDATE s'.refs (tgt, rw), clock := s'.clock, arch_width := s'.arch_width, global := s'.global,
            compile := s'.compile, compile_oracle := s'.compile_oracle, code := s'.code, ffi := s'.ffi,
            ptr_eq_oracle := s'.ptr_eq_oracle } ∧
        HOL.SUBMAP f (HOL.FUPDATE f (src, tgt)) ∧
          bvi_tmcProof.only_fresh f (HOL.FUPDATE f (src, tgt)) s'.refs ∧
            bvi_tmcProof.holes_unchanged_except f s'.refs (HOL.FUPDATE s'.refs (tgt, rw)) HOL.EMPTY ∧
              bvi_tmcProof.holes_still_not_finalised f s'.refs (HOL.FUPDATE s'.refs (tgt, rw)) := by
  intro κ φ f s s' src tgt rv rw h
  rcases h with ⟨hs, hsrc, htgt, hfr, hrr⟩
  rcases hs with ⟨href, hclock, harch, hglob, hffi, hco, hcomp, hcode, hns, hinput, hnamespace, hinj, hptr⟩
  have hsub : HOL.SUBMAP f (HOL.FUPDATE f (src, tgt)) := by
    apply (Aux.SUBMAP_iff f (HOL.FUPDATE f (src, tgt))).mpr
    intro k v hk
    by_cases hks : k = src
    · subst k
      exact absurd (href.1 ▸ (Aux.FDOM_iff f src).mpr ⟨v, hk⟩) hsrc
    · simpa [HOL.FUPDATE, hks] using hk
  have hne : ∀ (ptr : Nat) v, HOL.FLOOKUP s'.refs ptr = some v → ptr ≠ tgt := by
    rintro ptr v hv rfl
    exact htgt ((Aux.FDOM_iff _ _).2 ⟨v, hv⟩)
  refine ⟨by simp [HOL.FLOOKUP, HOL.FUPDATE], ?_, hsub, ?_, ?_, ?_⟩
  · refine ⟨state_ref_rel_alloc f s.refs s'.refs src tgt rv rw ⟨href, hsrc, htgt, hfr, hrr⟩, hclock, harch, ?_,
      hffi, hco, hcomp, hcode, hns, hinput, hnamespace, fmap_inj_update f src tgt ⟨hinj, hfr⟩, hptr⟩
    revert hglob
    show HOL.OPTREL _ s.global s'.global → HOL.OPTREL _ s.global s'.global
    cases s.global <;> cases s'.global <;> intro hg
    · trivial
    · exact hg.elim
    · exact hg.elim
    · exact (Aux.SUBMAP_iff f _).1 hsub _ _ hg
  · intro n hn hnf
    obtain ⟨k, hk, hkv⟩ := hn
    obtain ⟨m, hm⟩ := (Aux.FDOM_iff _ _).1 hk
    rw [Aux.FAPPLY_of_look _ _ _ hm] at hkv
    subst hkv
    rw [Aux.look_FUPDATE] at hm
    by_cases hks : k = src
    · simp [hks] at hm
      subst hm; exact htgt
    · simp [hks] at hm
      exact absurd ⟨k, (Aux.FDOM_iff _ _).2 ⟨_, hm⟩, Aux.FAPPLY_of_look _ _ _ hm⟩ hnf
  · intro ptr tag fin left child right _ hl
    refine ⟨fin, child, ?_, fun _ => rfl⟩
    simpa [HOL.FLOOKUP, HOL.FUPDATE, hne ptr _ hl] using hl
  · rintro ptr _ ⟨tag, left, child, right, hl⟩
    exact ⟨tag, left, child, right, by simpa [HOL.FLOOKUP, HOL.FUPDATE, hne ptr _ hl] using hl⟩

/- HOL4: ∀f n m refs t_refs.
    FLOOKUP f n = SOME m ∧ state_ref_rel f refs t_refs ⇒
    ∃v w. FLOOKUP refs n = SOME v ∧ FLOOKUP t_refs m = SOME w ∧ ref_rel f v w -/
theorem state_ref_rel_lookup : ∀ (f : HOL.fmap Nat Nat) (n m : Nat)
  (refs t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  HOL.FLOOKUP f n = some m ∧ bvi_tmcProof.state_ref_rel f refs t_refs →
    ∃ v w, HOL.FLOOKUP refs n = some v ∧ HOL.FLOOKUP t_refs m = some w ∧ bvi_tmcProof.ref_rel f v w := by
  intro f n m refs t_refs h
  have hfd : n ∈ HOL.FDOM refs := by
    rw [← h.2.1]
    exact (Aux.FDOM_iff f n).mpr ⟨m, h.1⟩
  obtain ⟨v, hv⟩ := (Aux.FDOM_iff refs n).mp hfd
  obtain ⟨j, w, hf, hr, ht⟩ := h.2.2 n v hv
  have hj : j = m := by
    have hh : some j = some m := hf.symm.trans h.1
    cases hh
    rfl
  subst j
  exact ⟨v, w, hv, ht, hr⟩

/- HOL4: ∀f n m n' m'. fmap_inj f ∧ FLOOKUP f n = SOME m ∧ FLOOKUP f n' = SOME m' ⇒ (m = m' ⇔ n = n') -/
theorem fmap_inj_flookup_eq : ∀ (f : HOL.fmap Nat Nat) (n m n' m' : Nat),
  bvi_tmcProof.fmap_inj f ∧ HOL.FLOOKUP f n = some m ∧ HOL.FLOOKUP f n' = some m' → (m = m' ↔ n = n') := by
  intro f n m n' m' h
  constructor
  · intro hm
    apply h.1 n n' m
    · exact h.2.1
    · simpa [hm] using h.2.2
  · intro hn
    subst n'
    have hh : some m = some m' := h.2.1.symm.trans h.2.2
    cases hh
    rfl

/- HOL4: ∀lv xs lw f. v_to_list lv = SOME xs ∧ v_rel f lv lw ⇒ ∃ys. v_to_list lw = SOME ys ∧ LIST_REL (v_rel f) xs ys -/
theorem v_to_list_v_rel : ∀ (lv : bvlSem.v) (xs : List bvlSem.v) (lw : bvlSem.v) (f : HOL.fmap Nat Nat),
  bvlSem.v_to_list lv = some xs ∧ bvi_tmcProof.v_rel f lv lw →
    ∃ ys, bvlSem.v_to_list lw = some ys ∧ HOL.LIST_REL (bvi_tmcProof.v_rel f) xs ys := by
  intro lv xs lw f h
  cases h.2 with
  | Number i => simp [bvlSem.v_to_list] at h
  | Word64 w => simp [bvlSem.v_to_list] at h
  | CodePtr n => simp [bvlSem.v_to_list] at h
  | RefPtr b n => simp [bvlSem.v_to_list] at h
  | Block tag as bs hrel =>
      cases as with
      | nil =>
          simp [bvlSem.v_to_list] at h
          rcases h with ⟨⟨htag, hxs⟩, _⟩
          subst tag
          subst xs
          cases hrel
          exact ⟨[], by simp [bvlSem.v_to_list], by simp [HOL.LIST_REL]⟩
      | cons a rest =>
          cases rest with
          | nil => simp [bvlSem.v_to_list] at h
          | cons bt rest =>
              cases rest with
              | nil =>
                  cases he : bvlSem.v_to_list bt with
                  | none => simp [bvlSem.v_to_list, he] at h
                  | some tail =>
                      simp [bvlSem.v_to_list, he] at h
                      rcases h with ⟨⟨htag, hxs⟩, _⟩
                      subst tag
                      subst xs
                      cases hrel with
                      | Cons x y xs ys hv ht =>
                          cases ht with
                          | Cons x2 y2 xs2 ys2 hv2 ht2 =>
                              cases ht2
                              have ih := v_to_list_v_rel bt tail y2 f ⟨he, hv2⟩
                              rcases ih with ⟨zs, hzs, hrelzs⟩
                              refine ⟨y :: zs, ?_, ?_⟩
                              · change (match bvlSem.v_to_list y2 with
                                  | some t => some (y :: t)
                                  | none => none) = some (y :: zs)
                                simp [hzs]
                              · simp only [HOL.LIST_REL]
                                exact ⟨hv, hrelzs⟩
              | cons c rest => simp [bvlSem.v_to_list] at h

/- HOL4: ∀xs ys f. LIST_REL (v_rel f) xs ys ⇒ v_rel f (list_to_v xs) (list_to_v ys) -/
theorem list_to_v_v_rel : ∀ (xs ys : List bvlSem.v) (f : HOL.fmap Nat Nat),
  HOL.LIST_REL (bvi_tmcProof.v_rel f) xs ys → bvi_tmcProof.v_rel f (bvlSem.list_to_v xs) (bvlSem.list_to_v ys) := by
  intro xs
  induction xs with
  | nil =>
      intro ys f h
      cases ys with
      | nil => exact .Block backend_common.nil_tag [] [] .Nil
      | cons y ys => exact False.elim h
  | cons x xs ih =>
      intro ys f h
      cases ys with
      | nil => exact False.elim h
      | cons y ys =>
          simp only [HOL.LIST_REL] at h
          exact .Block backend_common.cons_tag _ _
            (.Cons x y [bvlSem.list_to_v xs] [bvlSem.list_to_v ys] h.1
              (.Cons (bvlSem.list_to_v xs) (bvlSem.list_to_v ys) [] [] (ih ys f h.2) .Nil))

/- HOL4: (∀refs x1 x2 t_refs y1 y2.
     v_rel f x1 y1 ∧ v_rel f x2 y2 ∧ state_ref_rel f refs t_refs ∧ fmap_inj f ⇒ do_cmp refs x1 x2 = do_cmp t_refs y1 y2) ∧
  ∀refs x1s x2s t_refs y1s y2s.
    LIST_REL (v_rel f) x1s y1s ∧ LIST_REL (v_rel f) x2s y2s ∧ state_ref_rel f refs t_refs ∧ fmap_inj f ⇒
    do_cmp_list refs x1s x2s = do_cmp_list t_refs y1s y2s -/
theorem do_cmp_v_rel : ∀ {f : HOL.fmap Nat Nat},
  (∀ (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (x1 x2 : bvlSem.v) (t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v))
      (y1 y2 : bvlSem.v),
      bvi_tmcProof.v_rel f x1 y1 ∧
          bvi_tmcProof.v_rel f x2 y2 ∧ bvi_tmcProof.state_ref_rel f refs t_refs ∧ bvi_tmcProof.fmap_inj f →
        bvlSem.do_cmp refs x1 x2 = bvlSem.do_cmp t_refs y1 y2) ∧
    ∀ (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (x1s x2s : List bvlSem.v)
      (t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (y1s y2s : List bvlSem.v),
      HOL.LIST_REL (bvi_tmcProof.v_rel f) x1s y1s ∧
          HOL.LIST_REL (bvi_tmcProof.v_rel f) x2s y2s ∧
            bvi_tmcProof.state_ref_rel f refs t_refs ∧ bvi_tmcProof.fmap_inj f →
        bvlSem.do_cmp_list refs x1s x2s = bvlSem.do_cmp_list t_refs y1s y2s := by
  intro f
  have main : ∀ (refs t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)), state_ref_rel f refs t_refs → fmap_inj f →
      ∀ x1 y1, v_rel f x1 y1 → ∀ x2 y2, v_rel f x2 y2 → bvlSem.do_cmp refs x1 x2 = bvlSem.do_cmp t_refs y1 y2 := by
    intro refs t_refs hs hi x1 y1 h1
    induction h1 using v_rel.rec
      (motive_2 := fun xs ys _ => (xs.length = ys.length) ∧ ∀ x2s y2s, v_rel_list f x2s y2s →
        bvlSem.do_cmp_list refs xs x2s = bvlSem.do_cmp_list t_refs ys y2s) with
    | Number i => intro x2 y2 h2; cases h2 <;> simp [bvlSem.do_cmp]
    | Word64 i => intro x2 y2 h2; cases h2 <;> simp [bvlSem.do_cmp]
    | CodePtr i => intro x2 y2 h2; cases h2 <;> simp [bvlSem.do_cmp]
    | RefPtr b n m hm =>
      intro x2 y2 h2
      cases h2 with
      | RefPtr c n' m' hm' =>
        obtain ⟨v, w, hv, hw, hr⟩ := state_ref_rel_lookup f n m refs t_refs ⟨hm, hs⟩
        obtain ⟨v', w', hv', hw', hr'⟩ := state_ref_rel_lookup f n' m' refs t_refs ⟨hm', hs⟩
        have he := fmap_inj_flookup_eq f n m n' m' ⟨hi, hm, hm'⟩
        cases hr <;> cases hr' <;> simp [bvlSem.do_cmp, hv, hw, hv', hw', he]
      | _ => simp [bvlSem.do_cmp]
    | Block t xs ys hxs ih =>
      intro x2 y2 h2
      cases h2 with
      | Block u as bs has =>
        have hl2 : as.length = bs.length := by
          have : ∀ (as bs : List bvlSem.v), v_rel_list f as bs → as.length = bs.length := by
            intro as
            induction as with
            | nil => intro bs h; cases h; rfl
            | cons a as ih => intro bs h; cases h with | Cons _ _ _ _ _ h => simp [ih _ h]
          exact this as bs has
        have hn1 : xs = [] ↔ ys = [] := by
          rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, ih.1]
        have hn2 : as = [] ↔ bs = [] := by
          rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hl2]
        have hc1 : bvlSem.isClos t xs ↔ bvlSem.isClos t ys := by simp only [bvlSem.isClos, ne_eq, hn1]
        have hc2 : bvlSem.isClos u as ↔ bvlSem.isClos u bs := by simp only [bvlSem.isClos, ne_eq, hn2]
        simp only [bvlSem.do_cmp, ih.1, hl2, ih.2 as bs has]
        by_cases a1 : bvlSem.isClos t ys <;> by_cases a2 : bvlSem.isClos u bs <;>
          by_cases a3 : ys = [] <;> by_cases a4 : bs = [] <;>
          simp only [hc1, hc2, hn1, hn2, a1, a2, a3, a4, ne_eq, not_true_eq_false, not_false_eq_true,
            and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, if_true, if_false]
      | _ => simp [bvlSem.do_cmp]
    | Nil =>
      refine ⟨rfl, ?_⟩
      intro x2s y2s h2
      cases h2 <;> simp [bvlSem.do_cmp_list]
    | Cons x y xs ys hx hxs ih1 ih2 =>
      refine ⟨by simp [ih2.1], ?_⟩
      intro x2s y2s h2
      cases h2 with
      | Nil => simp [bvlSem.do_cmp_list]
      | Cons a b as bs ha has => simp only [bvlSem.do_cmp_list, ih1 a b ha, ih2.2 as bs has]
  refine ⟨?_, ?_⟩
  · rintro refs x1 x2 t_refs y1 y2 ⟨h1, h2, hs, hi⟩
    exact main refs t_refs hs hi x1 y1 h1 x2 y2 h2
  · intro refs x1s
    induction x1s with
    | nil =>
      rintro x2s t_refs y1s y2s ⟨h1, h2, hs, hi⟩
      cases y1s with
      | cons y ys => exact h1.elim
      | nil => cases x2s <;> cases y2s <;> first | exact h2.elim | simp [bvlSem.do_cmp_list]
    | cons x xs ih =>
      rintro x2s t_refs y1s y2s ⟨h1, h2, hs, hi⟩
      cases y1s with
      | nil => exact h1.elim
      | cons y ys =>
        cases x2s <;> cases y2s
        · simp [bvlSem.do_cmp_list]
        · exact h2.elim
        · exact h2.elim
        · rename_i a as b bs
          simp only [bvlSem.do_cmp_list, main refs t_refs hs hi x y h1.1 a b h2.1,
            ih as t_refs ys bs ⟨h1.2, h2.2, hs, hi⟩]

/- HOL4: ∀w vs res vs' f. do_word_app w vs = SOME res ∧ LIST_REL (v_rel f) vs vs' ⇒ vs' = vs -/
theorem do_word_app_v_rel : ∀ (w : closLang.word_op) (vs : List bvlSem.v) (res : bvlSem.v)
  (vs' : List bvlSem.v) (f : HOL.fmap Nat Nat),
  bvlSem.do_word_app w vs = some res ∧ HOL.LIST_REL (bvi_tmcProof.v_rel f) vs vs' → vs' = vs := by
  intro w vs res vs' f h
  rcases h with ⟨happ, hrel⟩
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨q, qs⟩⟩⟩⟩ <;>
    rcases vs' with _ | ⟨x', _ | ⟨y', _ | ⟨z', _ | ⟨q', qs'⟩⟩⟩⟩ <;>
    cases w <;> simp [bvlSem.do_word_app, HOL.LIST_REL] at *
  all_goals try { cases hrel <;> simp [bvlSem.do_word_app, HOL.LIST_REL] at * }
  all_goals try { simp [HOL.LIST_REL] at hrel; cases hrel <;> simp_all [bvlSem.do_word_app, HOL.LIST_REL] }
  all_goals try { rcases hrel with ⟨hx, hy⟩; cases hx <;> cases hy <;> simp_all [bvlSem.do_word_app] }
  all_goals try { rcases hrel with ⟨hx, hrest⟩; rcases hrest with ⟨hy, hz⟩; cases hx <;> cases hy <;> cases hz <;> simp_all [bvlSem.do_word_app] }

/- HOL4: ∀w vs res f. do_word_app w vs = SOME res ⇒ v_rel f res res -/
theorem do_word_app_v_rel_refl : ∀ (w : closLang.word_op) (vs : List bvlSem.v) (res : bvlSem.v)
  (f : HOL.fmap Nat Nat), bvlSem.do_word_app w vs = some res → bvi_tmcProof.v_rel f res res := by
  intro w vs res f h
  rcases (Aux.M11PartA.do_word_app_atomic w vs res h).1 with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact .Number i
  · exact .Word64 i
  · exact .Block i [] [] .Nil

/- HOL4: ∀f refs t_refs ptr tag fin l c r. state_ref_rel f refs t_refs ∧ FLOOKUP refs ptr = SOME (MutBlock tag fin l c r) ⇒ F -/
theorem no_mutblock : ∀ (f : HOL.fmap Nat Nat) (refs t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (ptr tag : Nat) (fin : Prop) (l : List bvlSem.v) (c : bvlSem.v) (r : List bvlSem.v),
  bvi_tmcProof.state_ref_rel f refs t_refs ∧ HOL.FLOOKUP refs ptr = some (bvlSem.MutBlock tag fin l c r) → False := by
  intro f refs t_refs ptr tag fin l c r h
  obtain ⟨j, w, hf, hr, ht⟩ := h.1.2 ptr (.MutBlock tag fin l c r) h.2
  cases hr

/- HOL4: ∀g ns ys f. LIST_REL (v_rel f) (MAP (Number o g) ns) ys ⇒ ys = MAP (Number o g) ns -/
theorem list_rel_v_rel_number : ∀ {α : Type} (g : α → Int) (ns : List α) (ys : List bvlSem.v)
  (f : HOL.fmap Nat Nat),
  HOL.LIST_REL (bvi_tmcProof.v_rel f) (List.map (fun n => bvlSem.Number (g n)) ns) ys →
    ys = List.map (fun n => bvlSem.Number (g n)) ns := by
  intro α g ns
  induction ns with
  | nil =>
      intro ys f h
      cases ys <;> simp [HOL.LIST_REL] at h ⊢
  | cons n ns ih =>
      intro ys f h
      cases ys with
      | nil => simp [HOL.LIST_REL] at h
      | cons y ys =>
          simp only [List.map_cons, HOL.LIST_REL] at h ⊢
          cases h.1 with
          | Number =>
              have ht := ih ys f h.2
              simp [ht]

/- HOL4: ∀ns ys f. LIST_REL (v_rel f) (MAP Word64 ns) ys ⇒ ys = MAP Word64 ns -/
theorem list_rel_v_rel_word : ∀ (ns : List HOL.word64) (ys : List bvlSem.v) (f : HOL.fmap Nat Nat),
  HOL.LIST_REL (bvi_tmcProof.v_rel f) (List.map (fun w => bvlSem.Word64 w) ns) ys →
    ys = List.map (fun w => bvlSem.Word64 w) ns := by
  intro ns
  induction ns with
  | nil =>
      intro ys f h
      cases ys <;> simp [HOL.LIST_REL] at h ⊢
  | cons w ns ih =>
      intro ys f h
      cases ys with
      | nil => simp [HOL.LIST_REL] at h
      | cons y ys =>
          simp only [List.map_cons, HOL.LIST_REL] at h ⊢
          cases h.1 with
          | Word64 =>
              have ht := ih ys f h.2
              simp [ht]

/- HOL4: (v_to_words lv = SOME ws) ⇔ (v_to_list lv = SOME (MAP Word64 ws)) -/
theorem v_to_words_eq : ∀ (lv : bvlSem.v) (ws : List HOL.word64),
  bvlSem.v_to_words lv = some ws ↔ bvlSem.v_to_list lv = some (List.map (fun w => bvlSem.Word64 w) ws) := by
  intro lv ws
  unfold bvlSem.v_to_words
  simp only [option_some]
  split
  · rename_i h
    have hinj : ∀ (a b : List HOL.word64),
        List.map (fun w => bvlSem.Word64 w) a = List.map (fun w => bvlSem.Word64 w) b → a = b := by
      intro a
      induction a with
      | nil => intro b hb; cases b <;> simp at hb ⊢
      | cons x xs ih =>
          intro b hb
          cases b with
          | nil => simp at hb
          | cons y ys =>
              simp only [List.map_cons] at hb
              injection hb with hxy htail
              cases hxy
              simp [ih ys htail]
    have he : bvlSem.v_to_list lv = some (List.map (fun w => bvlSem.Word64 w)
        (Classical.epsilon (fun ns => bvlSem.v_to_list lv = some (List.map (fun w => bvlSem.Word64 w) ns)))) :=
      Classical.epsilon_spec h
    constructor
    · intro hw
      have hw' := Option.some.inj hw
      simpa [hw'] using he
    · intro hw
      have hm := he.symm.trans hw
      have hml : List.map (fun w => bvlSem.Word64 w)
          (Classical.epsilon (fun ns => bvlSem.v_to_list lv = some (List.map (fun w => bvlSem.Word64 w) ns))) =
          List.map (fun w => bvlSem.Word64 w) ws := Option.some.inj hm
      exact congrArg some (hinj _ _ hml)
  · rename_i h
    constructor
    · intro hn
      cases hn
    · intro hw
      exact (h ⟨ws, hw⟩).elim

/- HOL4: v_to_mlstring refs lv = SOME str ∧ v_rel f lv lw ∧ state_ref_rel f refs refs' ⇒ v_to_mlstring refs' lw = SOME str -/
theorem v_to_mlstring_v_rel : ∀ {refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)} {lv : bvlSem.v}
  {str : mlstring.mlstring} {f : HOL.fmap Nat Nat} {lw : bvlSem.v} {refs' : HOL.fmap Nat (bvlSem.ref bvlSem.v)},
  bvlSem.v_to_mlstring refs lv = some str ∧ bvi_tmcProof.v_rel f lv lw ∧ bvi_tmcProof.state_ref_rel f refs refs' →
    bvlSem.v_to_mlstring refs' lw = some str := by
  intro refs lv str f lw refs' h
  cases h.2.1 with
  | Number i => simp [bvlSem.v_to_mlstring] at h
  | Word64 w => simp [bvlSem.v_to_mlstring] at h
  | CodePtr n => simp [bvlSem.v_to_mlstring] at h
  | Block n xs ys hxy => simp [bvlSem.v_to_mlstring] at h
  | RefPtr b n m hm =>
      cases hx : HOL.FLOOKUP refs n with
      | none => simp [bvlSem.v_to_mlstring, hx] at h
      | some r =>
          cases r with
          | ByteArray flag bs =>
              by_cases hb : flag
              · simp [bvlSem.v_to_mlstring, hx, hb] at h
                obtain ⟨j, w, hj, hr, ht⟩ := h.2.2.2 n (.ByteArray flag bs) hx
                have hjm : j = m := by
                  have hh : some j = some m := hj.symm.trans hm
                  cases hh
                  rfl
                subst j
                cases hr
                simp [bvlSem.v_to_mlstring, ht, hb, h.1]
              · simp [bvlSem.v_to_mlstring, hx, hb] at h
          | ValueArray xs => simp [bvlSem.v_to_mlstring, hx] at h
          | Thunk tm x => simp [bvlSem.v_to_mlstring, hx] at h
          | MutBlock tag fin left child right => simp [bvlSem.v_to_mlstring, hx] at h


/- HOL4: v_to_words lv = SOME ws ∧ v_rel f lv lw ⇒ v_to_words lw = SOME ws -/
theorem v_to_words_v_rel : ∀ {lv : bvlSem.v} {ws : List HOL.word64} {f : HOL.fmap Nat Nat} {lw : bvlSem.v},
  bvlSem.v_to_words lv = some ws ∧ bvi_tmcProof.v_rel f lv lw → bvlSem.v_to_words lw = some ws := by
  intro lv ws f lw h
  apply (v_to_words_eq lw ws).mpr
  have hlist := (v_to_words_eq lv ws).mp h.1
  obtain ⟨ys, hys, hrel⟩ := v_to_list_v_rel lv (List.map (fun w => bvlSem.Word64 w) ws) lw f ⟨hlist, h.2⟩
  have heq := list_rel_v_rel_word ws ys f hrel
  simpa [heq] using hys

/- HOL4: ∀parts m i refs1 v refs1' f m' refs2.
    do_build m i parts refs1 = (v,refs1') ∧ state_ref_rel f refs1 refs2 ∧ fmap_inj f ∧ (∀j. v_rel f (m j) (m' j)) ⇒
    ∃f' v' refs2'.
      do_build m' i parts refs2 = (v',refs2') ∧ v_rel f' v v' ∧ state_ref_rel f' refs1' refs2' ∧ fmap_inj f' ∧ f ⊑ f' ∧
      only_fresh f f' refs2 ∧ holes_unchanged_except f refs2 refs2' ∅ ∧ holes_still_not_finalised f refs2 refs2' -/
theorem do_build_v_rel : ∀ (parts : List closLang.const_part) (m : Nat → bvlSem.v) (i : Nat)
  (refs1 : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (v : bvlSem.v) (refs1' : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (f : HOL.fmap Nat Nat) (m' : Nat → bvlSem.v) (refs2 : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  (bvlSem.do_build m i parts refs1 = (v, refs1') ∧
      bvi_tmcProof.state_ref_rel f refs1 refs2 ∧
        bvi_tmcProof.fmap_inj f ∧ ∀ (j : Nat), bvi_tmcProof.v_rel f (m j) (m' j)) →
    ∃ f' v' refs2',
      bvlSem.do_build m' i parts refs2 = (v', refs2') ∧
        bvi_tmcProof.v_rel f' v v' ∧
          bvi_tmcProof.state_ref_rel f' refs1' refs2' ∧
            bvi_tmcProof.fmap_inj f' ∧
              HOL.SUBMAP f f' ∧
                bvi_tmcProof.only_fresh f f' refs2 ∧
                  bvi_tmcProof.holes_unchanged_except f refs2 refs2' HOL.EMPTY ∧
                    bvi_tmcProof.holes_still_not_finalised f refs2 refs2' := by
  intro parts
  induction parts with
  | nil =>
    rintro m i refs1 v refs1' f m' refs2 ⟨hb, hs, hi, hm⟩
    cases hb
    exact ⟨f, _, _, rfl, hm _, hs, hi, (Aux.SUBMAP_iff f f).2 (fun _ _ h => h), only_fresh_refl _ _,
      holes_unchanged_except_refl _ _ _, holes_still_not_finalised_refl _ _⟩
  | cons p ps ih =>
    rintro m i refs1 v refs1' f m' refs2 ⟨hb, hs, hi, hm⟩
    have upd : ∀ (g : HOL.fmap Nat Nat) x y, (∀ j, v_rel g (m j) (m' j)) → v_rel g x y →
        ∀ j, v_rel g (HOL.UPDATE i x m j) (HOL.UPDATE i y m' j) := by
      intro g x y h1 h2 j
      simp only [HOL.UPDATE]
      split
      · exact h2
      · exact h1 j
    cases p with
    | Int k => exact ih _ (i+1) _ _ _ _ (HOL.UPDATE i (.Number k) m') _ ⟨hb, hs, hi, upd f _ _ hm (.Number k)⟩
    | W64 k => exact ih _ (i+1) _ _ _ _ (HOL.UPDATE i (.Word64 k) m') _ ⟨hb, hs, hi, upd f _ _ hm (.Word64 k)⟩
    | Con t ns =>
      have hmap : ∀ ns : List Nat, v_rel_list f (ns.map m) (ns.map m') := by
        intro ns
        induction ns with
        | nil => exact .Nil
        | cons n ns ih => exact .Cons _ _ _ _ (hm n) ih
      exact ih _ (i+1) _ _ _ _ (HOL.UPDATE i (.Block t (ns.map m')) m') _
        ⟨hb, hs, hi, upd f _ _ hm (.Block t _ _ (hmap ns))⟩
    | Str t =>
      have h1 := fresh_ptr_fresh refs1
      have h2 := fresh_ptr_fresh refs2
      have h3 := fresh_not_in_range_f f refs1 refs2 hs
      have hb : bvlSem.do_build (HOL.UPDATE i (.RefPtr True (HOL.LEAST fun n => ¬ n ∈ HOL.FDOM refs1)) m) (i+1) ps
        (HOL.FUPDATE refs1 (HOL.LEAST fun n => ¬ n ∈ HOL.FDOM refs1,
          .ByteArray True ((mlstring.explode t).map (n2w ∘ ORD)))) = (v, refs1') := hb
      show ∃ f' v' refs2', bvlSem.do_build
        (HOL.UPDATE i (.RefPtr True (HOL.LEAST fun n => ¬ n ∈ HOL.FDOM refs2)) m') (i+1) ps
        (HOL.FUPDATE refs2 (HOL.LEAST fun n => ¬ n ∈ HOL.FDOM refs2,
          .ByteArray True ((mlstring.explode t).map (n2w ∘ ORD)))) = (v', refs2') ∧ _
      revert hb h1 h2 h3
      generalize (HOL.LEAST fun n => ¬ n ∈ HOL.FDOM refs1) = src
      generalize (HOL.LEAST fun n => ¬ n ∈ HOL.FDOM refs2) = tgt
      generalize ((mlstring.explode t).map (n2w ∘ ORD) : List HOL.word8) = bs
      intro hsrc htgt hfr hb
      have hsub : HOL.SUBMAP f (HOL.FUPDATE f (src, tgt)) := by
        apply (Aux.SUBMAP_iff f (HOL.FUPDATE f (src, tgt))).mpr
        intro k v hk
        by_cases hks : k = src
        · subst k
          exact absurd (hs.1 ▸ (Aux.FDOM_iff f src).mpr ⟨v, hk⟩) hsrc
        · simpa [HOL.FUPDATE, hks] using hk
      have hne : ∀ (ptr : Nat) v, HOL.FLOOKUP refs2 ptr = some v → ptr ≠ tgt := by
        rintro ptr v hv rfl
        exact htgt ((Aux.FDOM_iff _ _).2 ⟨v, hv⟩)
      have hof : only_fresh f (HOL.FUPDATE f (src, tgt)) refs2 := by
        intro n hn hnf
        obtain ⟨k, hk, hkv⟩ := hn
        obtain ⟨m, hm⟩ := (Aux.FDOM_iff _ _).1 hk
        rw [Aux.FAPPLY_of_look _ _ _ hm] at hkv
        subst hkv
        rw [Aux.look_FUPDATE] at hm
        by_cases hks : k = src
        · simp [hks] at hm
          subst hm; exact htgt
        · simp [hks] at hm
          exact absurd ⟨k, (Aux.FDOM_iff _ _).2 ⟨_, hm⟩, Aux.FAPPLY_of_look _ _ _ hm⟩ hnf
      have hhu : holes_unchanged_except f refs2 (HOL.FUPDATE refs2 (tgt, .ByteArray True bs)) HOL.EMPTY := by
        intro ptr tag fin left child right _ hl
        refine ⟨fin, child, ?_, fun _ => rfl⟩
        simpa [HOL.FLOOKUP, HOL.FUPDATE, hne ptr _ hl] using hl
      have hhn : holes_still_not_finalised f refs2 (HOL.FUPDATE refs2 (tgt, .ByteArray True bs)) := by
        rintro ptr _ ⟨tag, left, child, right, hl⟩
        exact ⟨tag, left, child, right, by simpa [HOL.FLOOKUP, HOL.FUPDATE, hne ptr _ hl] using hl⟩
      have hdom : HOL.SUBSET (HOL.FDOM refs2) (HOL.FDOM (HOL.FUPDATE refs2 (tgt, .ByteArray True bs))) := by
        intro n hn
        obtain ⟨w, hw⟩ := (Aux.FDOM_iff _ _).1 hn
        refine (Aux.FDOM_iff _ _).2 ⟨w, ?_⟩
        simpa [HOL.FLOOKUP, HOL.FUPDATE, hne n _ hw] using hw
      obtain ⟨f', v', refs2', e, hv, hs2, hi2, sub2, of2, hu2, hn2⟩ :=
        ih _ (i+1) _ v refs1' (HOL.FUPDATE f (src, tgt)) (HOL.UPDATE i (.RefPtr True tgt) m') _
          ⟨hb, state_ref_rel_alloc f refs1 refs2 src tgt _ _ ⟨hs, hsrc, htgt, hfr, .ByteArray True bs⟩,
            fmap_inj_update f src tgt ⟨hi, hfr⟩,
            upd _ _ _ (fun j => v_rel_submap f _ _ _ ⟨hm j, hsub⟩)
              (.RefPtr True src tgt (by simp [HOL.FLOOKUP, HOL.FUPDATE]))⟩
      refine ⟨f', v', refs2', e, hv, hs2, hi2, ?_, only_fresh_trans f _ f' refs2 _ ⟨hof, of2, hdom⟩,
        holes_unchanged_except_trans f _ _ _ _ _ ⟨hhu, hu2, hof, hsub⟩,
        holes_still_not_finalised_trans f _ _ _ _ HOL.EMPTY ⟨hhn, hn2, hof, hsub⟩⟩
      rw [Aux.SUBMAP_iff] at hsub sub2 ⊢
      exact fun k v hk => sub2 k v (hsub k v hk)

/- HOL4: ∀l refs1 v refs1' f refs2.
    do_build_const l refs1 = (v,refs1') ∧ state_ref_rel f refs1 refs2 ∧ fmap_inj f ⇒
    ∃f' v' refs2'.
      do_build_const l refs2 = (v',refs2') ∧ v_rel f' v v' ∧ state_ref_rel f' refs1' refs2' ∧ fmap_inj f' ∧ f ⊑ f' ∧
      only_fresh f f' refs2 ∧ holes_unchanged_except f refs2 refs2' ∅ ∧ holes_still_not_finalised f refs2 refs2' -/
theorem do_build_const_v_rel : ∀ (l : List closLang.const_part)
  (refs1 : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (v : bvlSem.v) (refs1' : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (f : HOL.fmap Nat Nat) (refs2 : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  bvlSem.do_build_const l refs1 = (v, refs1') ∧ bvi_tmcProof.state_ref_rel f refs1 refs2 ∧ bvi_tmcProof.fmap_inj f →
    ∃ f' v' refs2',
      bvlSem.do_build_const l refs2 = (v', refs2') ∧
        bvi_tmcProof.v_rel f' v v' ∧
          bvi_tmcProof.state_ref_rel f' refs1' refs2' ∧
            bvi_tmcProof.fmap_inj f' ∧
              HOL.SUBMAP f f' ∧
                bvi_tmcProof.only_fresh f f' refs2 ∧
                  bvi_tmcProof.holes_unchanged_except f refs2 refs2' HOL.EMPTY ∧
                    bvi_tmcProof.holes_still_not_finalised f refs2 refs2' := by
  rintro l refs1 v refs1' f refs2 ⟨hb, hs, hi⟩
  exact do_build_v_rel l _ 0 refs1 v refs1' f (fun _ => .Number 0) refs2 ⟨hb, hs, hi, fun _ => .Number 0⟩

/- HOL4: (v_rel f (Number i) w <=> w = Number i) /\
  (v_rel f (Block tag []) w <=> w = Block tag []) -/
theorem v_rel_atomic : (∀ (f : HOL.fmap Nat Nat) (i : Int) (w : bvlSem.v),
    bvi_tmcProof.v_rel f (bvlSem.Number i) w ↔ w = bvlSem.Number i) ∧
  ∀ (f : HOL.fmap Nat Nat) (tag : Nat) (w : bvlSem.v),
    bvi_tmcProof.v_rel f (bvlSem.Block tag []) w ↔ w = bvlSem.Block tag [] := by
  constructor
  · intro f i w
    constructor
    · intro h
      cases h with
      | Number => rfl
    · intro hw
      subst w
      exact .Number i
  · intro f tag w
    constructor
    · intro h
      cases h with
      | Block _ _ _ hl =>
          cases hl with
          | Nil => rfl
    · intro hw
      subst w
      exact .Block tag [] [] .Nil

/- HOL4: state_ref_rel f refs target_refs /\ v_rel f v w /\
  bvlSem$smallnum_witness_length refs v = SOME len ==>
  ?limit. bvlSem$smallnum_witness_length target_refs w = SOME limit /\
          len <= limit -/
theorem smallnum_witness_bound : ∀ (f : HOL.fmap Nat Nat)
  (refs target_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (v w : bvlSem.v) (len : Nat),
  bvi_tmcProof.state_ref_rel f refs target_refs ∧
      bvi_tmcProof.v_rel f v w ∧ bvlSem.smallnum_witness_length refs v = some len →
    ∃ limit, bvlSem.smallnum_witness_length target_refs w = some limit ∧ len ≤ limit := by
  intro f refs target_refs v w len h
  rcases h with ⟨hs, hv, hl⟩
  have hv0 := hv
  cases hv with
  | Number i => simp [bvlSem.smallnum_witness_length] at hl
  | Word64 i => simp [bvlSem.smallnum_witness_length] at hl
  | CodePtr i => simp [bvlSem.smallnum_witness_length] at hl
  | Block t xs ys hxs =>
    have hlen : ∀ (as bs : List bvlSem.v), v_rel_list f as bs → as.length = bs.length := by
      intro as
      induction as with
      | nil => intro bs h; cases h; rfl
      | cons a as ih => intro bs h; cases h with | Cons _ _ _ _ _ h => simp [ih _ h]
    have hlx := hlen xs ys hxs
    by_cases ht : t = 0
    · simp only [bvlSem.smallnum_witness_length, if_pos ht, HOL.LENGTH] at hl ⊢
      refine ⟨_, rfl, ?_⟩
      injection hl with hl
      cases hx : bvlSem.v_to_list (.Block t xs) with
      | none =>
        rw [hx] at hl
        simp at hl
        omega
      | some l =>
        obtain ⟨l', hl', hr⟩ := v_to_list_v_rel _ l _ f ⟨hx, hv0⟩
        have := Aux.LIST_REL_length _ _ _ hr
        rw [hx] at hl
        rw [hl']
        simp only [Option.getD_some] at hl ⊢
        omega
    · simp [bvlSem.smallnum_witness_length, ht] at hl
  | RefPtr b n m hm =>
    obtain ⟨v, w, hv, hw, hr⟩ := state_ref_rel_lookup f n m refs target_refs ⟨hm, hs⟩
    cases hr with
    | ByteArray b bs => simp [bvlSem.smallnum_witness_length, hv] at hl; simp [bvlSem.smallnum_witness_length, hw, hl]
    | ValueArray xs ys hxy =>
      have := Aux.LIST_REL_length _ _ _ hxy
      simp [bvlSem.smallnum_witness_length, hv, this] at hl
      simp [bvlSem.smallnum_witness_length, hw, hl]
    | Thunk tm x y hxy => simp [bvlSem.smallnum_witness_length, hv] at hl

/- HOL4: state_rel f s s' /\ LIST_REL (v_rel f) vs vs' /\
  do_app (MemOp (CopyByte T)) vs s = Rval (v,t) ==>
  ∃f' v' t'.
    do_app (MemOp (CopyByte T)) vs' s' = Rval (v',t') ∧ v_rel f' v v' ∧
    state_rel f' t t' ∧ f ⊑ f' ∧ only_fresh f f' s'.refs ∧
    holes_unchanged_except f s'.refs t'.refs ∅ ∧
    holes_still_not_finalised f s'.refs t'.refs -/
theorem do_app_copybyte_new_rel : ∀ {κ φ : Type} (f : HOL.fmap Nat Nat) (s : bviSem.state (Nat × κ) φ)
  (s' : bviSem.state κ φ) (vs vs' : List bvlSem.v) (v : bvlSem.v) (t : bviSem.state (Nat × κ) φ),
  bvi_tmcProof.state_rel f s s' ∧
      HOL.LIST_REL (bvi_tmcProof.v_rel f) vs vs' ∧
        bviSem.do_app (closLang.MemOp (closLang.CopyByte True)) vs s = semanticPrimitives.Rval (v, t) →
    ∃ f' v' t',
      bviSem.do_app (closLang.MemOp (closLang.CopyByte True)) vs' s' = semanticPrimitives.Rval (v', t') ∧
        bvi_tmcProof.v_rel f' v v' ∧
          bvi_tmcProof.state_rel f' t t' ∧
            HOL.SUBMAP f f' ∧
              bvi_tmcProof.only_fresh f f' s'.refs ∧
                bvi_tmcProof.holes_unchanged_except f s'.refs t'.refs HOL.EMPTY ∧
                  bvi_tmcProof.holes_still_not_finalised f s'.refs t'.refs := by
  rintro κ φ f s s' vs vs' v t ⟨hs0, hv, hd⟩
  obtain ⟨hrr, hclock, harch, hglob, hffi, hco, hcc, hcode, hns, hinp, hbound, hinj, hptr⟩ := id hs0
  have LV : ∀ xs ys, v_rel_list f xs ys ↔ HOL.LIST_REL (v_rel f) xs ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys
      constructor
      · intro h; cases h; trivial
      · intro h; cases Aux.M11PartA.LR_nil.1 h; exact .Nil
    | cons x xs ih =>
      intro ys
      constructor
      · intro h
        cases h with
        | Cons _ y _ ys h1 h2 => exact ⟨h1, (ih _).1 h2⟩
      · intro h
        obtain ⟨y, ys, rfl, h1, h2⟩ := Aux.M11PartA.LR_cons.1 h
        exact .Cons _ _ _ _ h1 ((ih _).2 h2)
  have V : Aux.M11PartA.VR (v_rel f) (fun p p' => HOL.FLOOKUP f p = some p') :=
    { num := fun i y => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .Number i⟩
      word := fun i y => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .Word64 i⟩
      code := fun i y => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .CodePtr i⟩
      ptr := fun b p y => ⟨fun h => by cases h with | RefPtr _ _ m h => exact ⟨m, rfl, h⟩,
        by rintro ⟨p', rfl, h⟩; exact .RefPtr _ _ _ h⟩
      block := fun n xs y => ⟨fun h => by cases h with | Block _ _ ys h => exact ⟨ys, rfl, (LV _ _).1 h⟩,
        by rintro ⟨ys, rfl, h⟩; exact .Block _ _ _ ((LV _ _).2 h)⟩
      lst := fun x xs y h1 h2 => v_to_list_v_rel x xs y f ⟨h1, h2⟩
      l2v := fun xs ys h => list_to_v_v_rel xs ys f h }
  have Q : Aux.M11PartA.RR (v_rel f) (fun p p' => HOL.FLOOKUP f p = some p') s.refs s'.refs :=
    { lk := fun p p' hp => by
        obtain ⟨a, b, h1, h2, h3⟩ := state_ref_rel_lookup f p p' _ _ ⟨hp, hrr⟩
        refine ⟨a, b, h1, h2, ?_⟩
        cases h3 with
        | ByteArray b bs => exact .byte b bs
        | ValueArray xs ys h => exact .val _ _ h
        | Thunk m x y h => exact .thunk _ _ _ h
      cmp := fun x1 y1 x2 y2 h1 h2 => do_cmp_v_rel.1 _ _ _ _ _ _ ⟨h1, h2, hrr, hinj⟩
      wit := fun x y n h1 h2 => smallnum_witness_bound f _ _ _ _ _ ⟨hrr, h1, h2⟩ }
  have srefl : HOL.SUBMAP f f := (Aux.SUBMAP_iff f f).2 (fun _ _ h => h)
  have rr : ∀ a a', Aux.M11PartA.refR (v_rel f) a a' → ref_rel f a a' := by
    intro a a' h
    cases h with
    | byte b bs => exact .ByteArray b bs
    | val xs ys h => exact .ValueArray _ _ h
    | thunk m x y h => exact .Thunk _ _ _ h
  have fin : ∀ x t x' t', Aux.M11PartA.OutI (v_rel f) (fun p p' => HOL.FLOOKUP f p = some p') s s' x t x' t' →
      ∃ f', v_rel f' x x' ∧ state_rel f' t t' ∧ HOL.SUBMAP f f' ∧ only_fresh f f' s'.refs ∧
        holes_unchanged_except f s'.refs t'.refs HOL.EMPTY ∧ holes_still_not_finalised f s'.refs t'.refs := by
    intro x t x' t' h
    cases h with
    | same h => exact ⟨f, h, hs0, srefl, only_fresh_refl _ _, holes_unchanged_except_refl _ _ _,
        holes_still_not_finalised_refl _ _⟩
    | orc o h =>
      exact ⟨f, h, ⟨hrr, hclock, harch, hglob, hffi, hco, hcc, hcode, hns, hinp, hbound, hinj, rfl⟩, srefl,
        only_fresh_refl _ _, holes_unchanged_except_refl _ _ _, holes_still_not_finalised_refl _ _⟩
    | upd p p' a a' g hp hr =>
      exact ⟨f, .Block _ [] [] .Nil, ⟨state_ref_rel_update f _ _ p p' a a' ⟨hrr, hinj, hp, rr _ _ hr⟩, hclock,
        harch, hglob, rfl, hco, hcc, hcode, hns, hinp, hbound, hinj, hptr⟩, srefl, only_fresh_refl _ _,
        holes_unchanged_except_frange_update f p p' a' _ hp, holes_still_not_finalised_frange_update f p p' a' _ hp⟩
    | alloc b a a' hr =>
      have hsub : HOL.SUBMAP f (HOL.FUPDATE f (Aux.M11PartA.fresh s.refs, Aux.M11PartA.fresh s'.refs)) := by
        apply (Aux.SUBMAP_iff f _).mpr
        intro k v hk
        by_cases hks : k = Aux.M11PartA.fresh s.refs
        · exact absurd (hrr.1 ▸ (Aux.FDOM_iff f k).mpr ⟨v, hk⟩) (hks ▸ fresh_ptr_fresh s.refs)
        · simpa [HOL.FUPDATE, hks] using hk
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := state_rel_alloc f s s' (Aux.M11PartA.fresh s.refs)
        (Aux.M11PartA.fresh s'.refs) a a' ⟨hs0, fresh_ptr_fresh _, fresh_ptr_fresh _,
          fresh_not_in_range_f f _ _ hrr, ref_rel_submap f _ _ _ ⟨rr _ _ hr, hsub⟩⟩
      exact ⟨_, .RefPtr _ _ _ h1, h2, h3, h4, h5, h6⟩
    | glob p p' hp =>
      exact ⟨f, .Block _ [] [] .Nil, ⟨hrr, hclock, harch, hp, hffi, hco, hcc, hcode, hns, hinp, hbound, hinj, hptr⟩,
        srefl, only_fresh_refl _ _, holes_unchanged_except_refl _ _ _, holes_still_not_finalised_refl _ _⟩
  obtain ⟨x', t', h1, h2⟩ := Aux.M11PartA.sim_bvi V Q harch hglob hffi hptr
    (fun l hl => code_rel_domain _ _ hcode l hl)
    (fun p tag fin l c r h => no_mutblock f _ _ p tag fin l c r ⟨hrr, h⟩)
    (by intro h; cases h) (by intro ps h; cases h) (by intro tag i h; cases h) hv hd
  obtain ⟨f', h3⟩ := fin _ _ _ _ h2
  exact ⟨f', x', t', h1, h3⟩

/- HOL4: state_rel f s t ∧ FLOOKUP f source_pointer = SOME target_pointer ∧
  LIST_REL (v_rel f) source_values target_values ⇒
  state_rel f
    (s with refs := s.refs |+ (source_pointer,ValueArray source_values))
    (t with refs := t.refs |+ (target_pointer,ValueArray target_values)) ∧
  holes_unchanged_except f t.refs
    (t.refs |+ (target_pointer,ValueArray target_values)) ∅ ∧
  holes_still_not_finalised f t.refs
    (t.refs |+ (target_pointer,ValueArray target_values)) -/
theorem state_rel_values_update : ∀ {κ φ : Type} (f : HOL.fmap Nat Nat) (s : bviSem.state (Nat × κ) φ)
  (t : bviSem.state κ φ) (source_pointer target_pointer : Nat) (source_values target_values : List bvlSem.v),
  bvi_tmcProof.state_rel f s t ∧
      HOL.FLOOKUP f source_pointer = some target_pointer ∧
        HOL.LIST_REL (bvi_tmcProof.v_rel f) source_values target_values →
    bvi_tmcProof.state_rel f
        { refs := HOL.FUPDATE s.refs (source_pointer, bvlSem.ValueArray source_values), clock := s.clock,
          arch_width := s.arch_width, global := s.global, compile := s.compile, compile_oracle := s.compile_oracle,
          code := s.code, ffi := s.ffi, ptr_eq_oracle := s.ptr_eq_oracle }
        { refs := HOL.FUPDATE t.refs (target_pointer, bvlSem.ValueArray target_values), clock := t.clock,
          arch_width := t.arch_width, global := t.global, compile := t.compile, compile_oracle := t.compile_oracle,
          code := t.code, ffi := t.ffi, ptr_eq_oracle := t.ptr_eq_oracle } ∧
      bvi_tmcProof.holes_unchanged_except f t.refs
          (HOL.FUPDATE t.refs (target_pointer, bvlSem.ValueArray target_values)) HOL.EMPTY ∧
        bvi_tmcProof.holes_still_not_finalised f t.refs
          (HOL.FUPDATE t.refs (target_pointer, bvlSem.ValueArray target_values)) := by
  intro κ φ f s t source_pointer target_pointer source_values target_values h
  rcases h with ⟨hs, hmap, hvals⟩
  rcases hs with ⟨hrr, hclock, harch, hglob, hffi, hco, hcc, hcode, hns, hinp, hbound, hinj, hptr⟩
  have href : bvi_tmcProof.ref_rel f (bvlSem.ValueArray source_values) (bvlSem.ValueArray target_values) :=
    .ValueArray source_values target_values hvals
  have hrr' := state_ref_rel_update f s.refs t.refs source_pointer target_pointer
    (bvlSem.ValueArray source_values) (bvlSem.ValueArray target_values)
    ⟨hrr, hinj, hmap, href⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hrr', hclock, harch, hglob, hffi, hco, hcc, hcode, hns, hinp, hbound, hinj, hptr⟩
  · apply holes_unchanged_except_frange_update (f := f) (p := source_pointer) (k := target_pointer)
      (v := bvlSem.ValueArray target_values) (refs := t.refs)
    exact hmap
  · apply holes_still_not_finalised_frange_update (f := f) (p := source_pointer) (k := target_pointer)
      (v := bvlSem.ValueArray target_values) (refs := t.refs)
    exact hmap

/- HOL4: ∀f op vs vs' s s' t v.
    do_app op vs s = Rval (v,t) ∧ no_mutcons_op op ∧ LIST_REL (v_rel f) vs vs' ∧ state_rel f s s' ⇒
    ∃f' v' t'.
      do_app op vs' s' = Rval (v',t') ∧ v_rel f' v v' ∧ state_rel f' t t' ∧ f ⊑ f' ∧ only_fresh f f' s'.refs ∧
      holes_unchanged_except f s'.refs t'.refs ∅ ∧ holes_still_not_finalised f s'.refs t'.refs -/
theorem do_app_op_rel : ∀ {κ φ : Type} (f : HOL.fmap Nat Nat) (op : closLang.op) (vs vs' : List bvlSem.v)
  (s : bviSem.state (Nat × κ) φ) (s' : bviSem.state κ φ) (t : bviSem.state (Nat × κ) φ) (v : bvlSem.v),
  bviSem.do_app op vs s = semanticPrimitives.Rval (v, t) ∧
      bvi_tmcProof.no_mutcons_op op ∧ HOL.LIST_REL (bvi_tmcProof.v_rel f) vs vs' ∧ bvi_tmcProof.state_rel f s s' →
    ∃ f' v' t',
      bviSem.do_app op vs' s' = semanticPrimitives.Rval (v', t') ∧
        bvi_tmcProof.v_rel f' v v' ∧
          bvi_tmcProof.state_rel f' t t' ∧
            HOL.SUBMAP f f' ∧
              bvi_tmcProof.only_fresh f f' s'.refs ∧
                bvi_tmcProof.holes_unchanged_except f s'.refs t'.refs HOL.EMPTY ∧
                  bvi_tmcProof.holes_still_not_finalised f s'.refs t'.refs := by
  rintro κ φ f op vs vs' s s' t v ⟨hd, hmc, hv, hs0⟩
  obtain ⟨hrr, hclock, harch, hglob, hffi, hco, hcc, hcode, hns, hinp, hbound, hinj, hptr⟩ := id hs0
  have LV : ∀ xs ys, v_rel_list f xs ys ↔ HOL.LIST_REL (v_rel f) xs ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys
      constructor
      · intro h; cases h; trivial
      · intro h; cases Aux.M11PartA.LR_nil.1 h; exact .Nil
    | cons x xs ih =>
      intro ys
      constructor
      · intro h
        cases h with
        | Cons _ y _ ys h1 h2 => exact ⟨h1, (ih _).1 h2⟩
      · intro h
        obtain ⟨y, ys, rfl, h1, h2⟩ := Aux.M11PartA.LR_cons.1 h
        exact .Cons _ _ _ _ h1 ((ih _).2 h2)
  have V : Aux.M11PartA.VR (v_rel f) (fun p p' => HOL.FLOOKUP f p = some p') :=
    { num := fun i y => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .Number i⟩
      word := fun i y => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .Word64 i⟩
      code := fun i y => ⟨fun h => by cases h; rfl, fun h => by subst h; exact .CodePtr i⟩
      ptr := fun b p y => ⟨fun h => by cases h with | RefPtr _ _ m h => exact ⟨m, rfl, h⟩,
        by rintro ⟨p', rfl, h⟩; exact .RefPtr _ _ _ h⟩
      block := fun n xs y => ⟨fun h => by cases h with | Block _ _ ys h => exact ⟨ys, rfl, (LV _ _).1 h⟩,
        by rintro ⟨ys, rfl, h⟩; exact .Block _ _ _ ((LV _ _).2 h)⟩
      lst := fun x xs y h1 h2 => v_to_list_v_rel x xs y f ⟨h1, h2⟩
      l2v := fun xs ys h => list_to_v_v_rel xs ys f h }
  have Q : Aux.M11PartA.RR (v_rel f) (fun p p' => HOL.FLOOKUP f p = some p') s.refs s'.refs :=
    { lk := fun p p' hp => by
        obtain ⟨a, b, h1, h2, h3⟩ := state_ref_rel_lookup f p p' _ _ ⟨hp, hrr⟩
        refine ⟨a, b, h1, h2, ?_⟩
        cases h3 with
        | ByteArray b bs => exact .byte b bs
        | ValueArray xs ys h => exact .val _ _ h
        | Thunk m x y h => exact .thunk _ _ _ h
      cmp := fun x1 y1 x2 y2 h1 h2 => do_cmp_v_rel.1 _ _ _ _ _ _ ⟨h1, h2, hrr, hinj⟩
      wit := fun x y n h1 h2 => smallnum_witness_bound f _ _ _ _ _ ⟨hrr, h1, h2⟩ }
  have srefl : HOL.SUBMAP f f := (Aux.SUBMAP_iff f f).2 (fun _ _ h => h)
  have rr : ∀ a a', Aux.M11PartA.refR (v_rel f) a a' → ref_rel f a a' := by
    intro a a' h
    cases h with
    | byte b bs => exact .ByteArray b bs
    | val xs ys h => exact .ValueArray _ _ h
    | thunk m x y h => exact .Thunk _ _ _ h
  have fin : ∀ x t x' t', Aux.M11PartA.OutI (v_rel f) (fun p p' => HOL.FLOOKUP f p = some p') s s' x t x' t' →
      ∃ f', v_rel f' x x' ∧ state_rel f' t t' ∧ HOL.SUBMAP f f' ∧ only_fresh f f' s'.refs ∧
        holes_unchanged_except f s'.refs t'.refs HOL.EMPTY ∧ holes_still_not_finalised f s'.refs t'.refs := by
    intro x t x' t' h
    cases h with
    | same h => exact ⟨f, h, hs0, srefl, only_fresh_refl _ _, holes_unchanged_except_refl _ _ _,
        holes_still_not_finalised_refl _ _⟩
    | orc o h =>
      exact ⟨f, h, ⟨hrr, hclock, harch, hglob, hffi, hco, hcc, hcode, hns, hinp, hbound, hinj, rfl⟩, srefl,
        only_fresh_refl _ _, holes_unchanged_except_refl _ _ _, holes_still_not_finalised_refl _ _⟩
    | upd p p' a a' g hp hr =>
      exact ⟨f, .Block _ [] [] .Nil, ⟨state_ref_rel_update f _ _ p p' a a' ⟨hrr, hinj, hp, rr _ _ hr⟩, hclock,
        harch, hglob, rfl, hco, hcc, hcode, hns, hinp, hbound, hinj, hptr⟩, srefl, only_fresh_refl _ _,
        holes_unchanged_except_frange_update f p p' a' _ hp, holes_still_not_finalised_frange_update f p p' a' _ hp⟩
    | alloc b a a' hr =>
      have hsub : HOL.SUBMAP f (HOL.FUPDATE f (Aux.M11PartA.fresh s.refs, Aux.M11PartA.fresh s'.refs)) := by
        apply (Aux.SUBMAP_iff f _).mpr
        intro k v hk
        by_cases hks : k = Aux.M11PartA.fresh s.refs
        · exact absurd (hrr.1 ▸ (Aux.FDOM_iff f k).mpr ⟨v, hk⟩) (hks ▸ fresh_ptr_fresh s.refs)
        · simpa [HOL.FUPDATE, hks] using hk
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := state_rel_alloc f s s' (Aux.M11PartA.fresh s.refs)
        (Aux.M11PartA.fresh s'.refs) a a' ⟨hs0, fresh_ptr_fresh _, fresh_ptr_fresh _,
          fresh_not_in_range_f f _ _ hrr, ref_rel_submap f _ _ _ ⟨rr _ _ hr, hsub⟩⟩
      exact ⟨_, .RefPtr _ _ _ h1, h2, h3, h4, h5, h6⟩
    | glob p p' hp =>
      exact ⟨f, .Block _ [] [] .Nil, ⟨hrr, hclock, harch, hp, hffi, hco, hcc, hcode, hns, hinp, hbound, hinj, hptr⟩,
        srefl, only_fresh_refl _ _, holes_unchanged_except_refl _ _ _, holes_still_not_finalised_refl _ _⟩
  by_cases hb : ∃ ps, op = .BlockOp (.Build ps)
  · obtain ⟨ps, rfl⟩ := hb
    rcases Aux.M11PartA.split_app (by intro h; cases h) hd with ha | ⟨_, u, hu, rfl⟩
    · cases ha
    · cases vs with
      | cons x xs => unfold bvlSem.do_app at hu; cases hu
      | nil =>
        cases Aux.M11PartA.LR_nil.1 hv
        obtain ⟨y, r, hc⟩ : ∃ y r, bvlSem.do_build_const ps s.refs = (y, r) := ⟨_, _, rfl⟩
        obtain ⟨f', y', r', hc', h1, h2, h3, h4, h5, h6, h7⟩ :=
          do_build_const_v_rel ps s.refs y r f s'.refs ⟨hc, hrr, hinj⟩
        unfold bvlSem.do_app at hu
        dsimp only at hu
        rw [show (bviSem.bvi_to_bvl s).refs = s.refs from rfl, hc] at hu
        cases hu
        refine ⟨f', y', { s' with refs := r' }, ?_, h1, ?_, h4, h5, h6, h7⟩
        · unfold bviSem.do_app
          rw [if_neg (by intro h; cases h)]
          show (match bvlSem.do_app (.BlockOp (.Build ps)) [] (bviSem.bvi_to_bvl s') with
            | .Rval (v, t) => semanticPrimitives.Rval (v, bviSem.bvl_to_bvi t s')
            | .Rerr (.Rabort a) => semanticPrimitives.Rerr (semanticPrimitives.Rabort a)
            | .Rerr (.Rraise v) => semanticPrimitives.Rerr (semanticPrimitives.Rraise (bviSem.exn_or_ret.Exn v))) = _
          unfold bvlSem.do_app
          dsimp only
          rw [show (bviSem.bvi_to_bvl s').refs = s'.refs from rfl, hc']
          rfl
        · refine ⟨h2, hclock, harch, ?_, hffi, hco, hcc, hcode, hns, hinp, hbound, h3, hptr⟩
          show HOL.OPTREL _ s.global s'.global
          revert hglob
          cases s.global <;> cases s'.global <;> intro hg
          · trivial
          · exact hg.elim
          · exact hg.elim
          · exact (Aux.SUBMAP_iff f _).1 h4 _ _ hg
  by_cases hi : op = .Install
  · subst hi
    suffices key : ∃ t', bviSem.do_install (α := bviSem.exn_or_ret) vs' s' = semanticPrimitives.Rval (v, t') ∧
        v_rel f v v ∧ state_rel f t t' ∧ t'.refs = s'.refs by
      obtain ⟨t', h1, h2, h3, h4⟩ := key
      refine ⟨f, v, t', ?_, h2, h3, srefl, only_fresh_refl _ _, ?_, ?_⟩
      · unfold bviSem.do_app
        rw [if_pos rfl]; exact h1
      · rw [h4]; exact holes_unchanged_except_refl _ _ _
      · rw [h4]; exact holes_still_not_finalised_refl _ _
    unfold bviSem.do_app at hd
    rw [if_pos rfl] at hd
    unfold bviSem.do_install at hd
    split at hd
    · rename_i v1 v2 vl2
      obtain ⟨w1, _, rfl, hw1, hv⟩ := Aux.M11PartA.LR_cons.1 hv
      obtain ⟨w2, _, rfl, hw2, hv⟩ := Aux.M11PartA.LR_cons.1 hv
      obtain ⟨w3, _, rfl, hw3, hv⟩ := Aux.M11PartA.LR_cons.1 hv
      cases Aux.M11PartA.LR_nil.1 hv
      split at hd
      · rename_i bytes data hb1 hb2
        split at hd
        · cases hd
        · rename_i hvl
          cases Classical.not_not.1 hvl
          cases hw3
          have e1 := v_to_mlstring_v_rel ⟨hb1, hw1, hrr⟩
          have e2 := v_to_words_v_rel ⟨hb2, hw2⟩
          obtain ⟨next, cfg, progs, ho⟩ : ∃ next cfg progs, s.compile_oracle 0 = ((next, cfg), progs) :=
            ⟨_, _, _, rfl⟩
          obtain ⟨next1, prog2, hce⟩ : ∃ next1 prog2, bvi_tmc.compile_each next progs = (next1, prog2) :=
            ⟨_, _, rfl⟩
          have ho' : s'.compile_oracle 0 = (cfg, prog2) := by
            rw [hco]; unfold backendProps.state_co; rw [ho]; dsimp only; rw [hce]
          have ho1 : (s'.compile_oracle 1).1 = (s.compile_oracle 1).1.2 := by
            rw [hco]; rfl
          rw [ho] at hd
          dsimp only at hd
          split at hd
          · rename_i hc
            obtain ⟨hfree, hnomut, hdist, hns3, hstub, hin⟩ := hinp 0
            rw [ho] at hfree hnomut hdist hns3 hstub hin
            dsimp only at hfree hnomut hdist hns3 hstub hin
            cases hcp : s'.compile cfg prog2 with
            | none =>
              have : s.compile (next, cfg) progs = none := by
                rw [hcc]; unfold backendProps.state_cc; dsimp only; rw [hce]; dsimp only; rw [hcp]
              rw [this] at hd; cases hd
            | some res =>
              obtain ⟨bytes2, data2, cfg2⟩ := res
              have hcp' : s.compile (next, cfg) progs = some (bytes2, data2, next1, cfg2) := by
                rw [hcc]; unfold backendProps.state_cc; dsimp only; rw [hce]; dsimp only; rw [hcp]
              rw [hcp'] at hd
              cases progs with
              | nil => cases hd
              | cons p rest =>
                obtain ⟨k, a, e, md⟩ := p
                dsimp only at hd
                split at hd
                · rename_i hq
                  obtain ⟨hq1, hq2, hq3⟩ := hq
                  have hq3 : (s.compile_oracle 1).1 = (next1, cfg2) := hq3
                  cases hd
                  obtain ⟨q, rest2, hp2⟩ : ∃ q rest2, prog2 = (k, q) :: rest2 := by
                    unfold bvi_tmc.compile_each at hce
                    split at hce
                    · cases hce; exact ⟨_, _, rfl⟩
                    · cases hce; exact ⟨_, _, rfl⟩
                  have hdist2 := (compile_each_ALL_DISTINCT ⟨hce, hdist, hfree⟩).1
                  have hname : ∀ n, n ∈ List.map Prod.fst ((k, a, e, md) :: rest) → bvl_num_stubs ≤ n → ¬ in_ns_3 n := by
                    intro n hn hle
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
                    exact (Aux.EVERY_iff _ _).1 hns3 x (by
                      rw [Aux.FILTER_eq]; exact List.mem_filter.2 ⟨hx, by simpa using hle⟩)
                  have hnew : ∀ n, n ∈ List.map Prod.fst prog2 → n ∈ List.map Prod.fst ((k, a, e, md) :: rest) ∨
                      next ≤ n ∧ n < next1 ∧ in_ns_3 n := by
                    intro n hn
                    rcases compile_each_MEM ⟨hce, hn⟩ with h | ⟨h1, h2, j, hj⟩
                    · exact Or.inl h
                    · refine Or.inr ⟨h1, h2, ?_⟩
                      unfold in_ns_3 at hin ⊢
                      rw [hj, Nat.add_mul_mod_self_right]; exact hin
                  have hdis : ∀ n, n ∈ List.map Prod.fst prog2 → ¬ sptree.domain s'.code n := by
                    intro n hn hdn
                    rcases hnew n hn with h | ⟨h1, _, h3⟩
                    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
                      apply hc.1 x hx
                      by_cases hle : bvl_num_stubs ≤ x.1
                      · have := hns.1 x.1 ⟨hdn, hle⟩
                        rw [if_neg (hname _ h hle)] at this
                        exact this
                      · exact hns.2.2 x.1 ⟨hdn, by omega⟩
                    · have := hbound n ⟨hdn, h3⟩
                      rw [ho] at this
                      dsimp only at this
                      omega
                  have hdj : HOL.DISJOINT (sptree.domain (sptree.fromAList prog2)) (sptree.domain s'.code) := by
                    rw [Aux.DISJOINT_iff]
                    rintro n ⟨h1, h2⟩
                    exact hdis n ((Aux.M11PartA.mem_domain_fromAList _ _).1 h1) h2
                  have hmono : next ≤ next1 := by
                    obtain ⟨j, hj⟩ := compile_each_next_mono _ _ _ _ hce
                    omega
                  refine ⟨{ s' with
                    code := sptree.union s'.code (sptree.fromAList prog2)
                    compile_oracle := fun n => s'.compile_oracle (n+1)
                    ptr_eq_oracle := fun n => s'.ptr_eq_oracle (n+1) }, ?_, .CodePtr k, ?_, rfl⟩
                  · unfold bviSem.do_install
                    rw [ho']
                    dsimp only
                    rw [e1, e2]
                    dsimp only
                    rw [if_neg (fun h => h rfl)]
                    rw [if_pos ⟨fun p hp => hdis p.1 (List.mem_map.2 ⟨p, hp, rfl⟩),
                      (Aux.ALL_DISTINCT_iff _).1 hdist2⟩, hcp, hp2]
                    dsimp only
                    rw [if_pos ⟨hq1, hq2, by show (s'.compile_oracle 1).1 = _; rw [ho1, hq3]⟩]
                  · refine ⟨hrr, hclock, harch, hglob, hffi, ?_, hcc,
                      code_rel_union ⟨hcode, compile_each_code_rel ⟨hce, hdist, hfree, hnomut⟩, hdj⟩,
                      namespace_rel_union ⟨hns, compile_each_namespace_rel ⟨hce, hin, hstub, hns3⟩, hdj⟩,
                      fun n => hinp (n+1), ?_, hinj, ?_⟩
                    · funext n
                      show s'.compile_oracle (n+1) = _
                      rw [hco]; rfl
                    · rintro n ⟨hn, h3⟩
                      show n < (s.compile_oracle 1).1.1
                      rw [hq3]
                      show n < next1
                      obtain ⟨w, hw⟩ := (Aux.domain_iff _ _).1 hn
                      rw [Aux.lookup_union] at hw
                      cases hl : sptree.lookup n s'.code with
                      | some z =>
                        have := hbound n ⟨(Aux.domain_iff _ _).2 ⟨z, hl⟩, h3⟩
                        rw [ho] at this
                        dsimp only at this
                        omega
                      | none =>
                        rw [hl] at hw
                        have hm := (Aux.M11PartA.mem_domain_fromAList prog2 n).1 ((Aux.domain_iff _ _).2 ⟨w, hw⟩)
                        rcases hnew n hm with h | h
                        · by_cases hle : bvl_num_stubs ≤ n
                          · exact absurd h3 (hname n h hle)
                          · omega
                        · exact h.2.1
                    · show (fun n => s'.ptr_eq_oracle (n+1)) = fun n => s.ptr_eq_oracle (n+1)
                      rw [hptr]
                · cases hd
          · cases hd
      · cases hd
    · cases hd
  · obtain ⟨x', t', h1, h2⟩ := Aux.M11PartA.sim_bvi V Q harch hglob hffi hptr
      (fun l hl => code_rel_domain _ _ hcode l hl)
      (fun p tag fin l c r h => no_mutblock f _ _ p tag fin l c r ⟨hrr, h⟩)
      hi (fun ps h => hb ⟨ps, h⟩) hmc hv hd
    obtain ⟨f', h3⟩ := fin _ _ _ _ h2
    exact ⟨f', x', t', h1, h3⟩

/- HOL4: ∀v1 refs v1' v2 f s s'.
    finalise_cons v1 s.refs = SOME (v2,refs) ∧ state_rel f s s' ∧ v_rel f v1 v1' ⇒
    ∃f' v2' refs'.
      finalise_cons v1' s'.refs = SOME (v2',refs') ∧ f ⊑ f' ∧ v_rel f' v2 v2' ∧
      state_rel f' (s with refs := refs) (s' with refs := refs') ∧ only_fresh f f' s'.refs ∧
      holes_unchanged_except f s'.refs refs' ∅ ∧ holes_still_not_finalised f s'.refs refs' -/
theorem do_app_op_finalise_rel : ∀ {κ φ : Type} (v1 : bvlSem.v) (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (v1' v2 : bvlSem.v) (f : HOL.fmap Nat Nat) (s : bviSem.state (Nat × κ) φ) (s' : bviSem.state κ φ),
  bviSem.finalise_cons v1 s.refs = some (v2, refs) ∧ bvi_tmcProof.state_rel f s s' ∧ bvi_tmcProof.v_rel f v1 v1' →
    ∃ f' v2' refs',
      bviSem.finalise_cons v1' s'.refs = some (v2', refs') ∧
        HOL.SUBMAP f f' ∧
          bvi_tmcProof.v_rel f' v2 v2' ∧
            bvi_tmcProof.state_rel f'
                { refs := refs, clock := s.clock, arch_width := s.arch_width, global := s.global, compile := s.compile,
                  compile_oracle := s.compile_oracle, code := s.code, ffi := s.ffi, ptr_eq_oracle := s.ptr_eq_oracle }
                { refs := refs', clock := s'.clock, arch_width := s'.arch_width, global := s'.global,
                  compile := s'.compile, compile_oracle := s'.compile_oracle, code := s'.code, ffi := s'.ffi,
                  ptr_eq_oracle := s'.ptr_eq_oracle } ∧
              bvi_tmcProof.only_fresh f f' s'.refs ∧
                bvi_tmcProof.holes_unchanged_except f s'.refs refs' HOL.EMPTY ∧
                  bvi_tmcProof.holes_still_not_finalised f s'.refs refs' := by
  rintro κ φ v1 refs v1' v2 f s s' ⟨hf, hs, hv⟩
  have ha : bviSem.do_app (.MemOp .FinaliseCons) [v1] s =
      semanticPrimitives.Rval (v2, {s with refs := refs}) := by
    simp [bviSem.do_app, bviSem.do_app_aux, hf]
  obtain ⟨f', v', t', ht, hr, hs', hsub, hfr, hu, hn⟩ :=
    do_app_op_rel f (.MemOp .FinaliseCons) [v1] [v1'] s s' _ v2
      ⟨ha, (by intro tag i h; cases h), ⟨hv, trivial⟩, hs⟩
  cases he : bviSem.finalise_cons v1' s'.refs with
  | none => simp [bviSem.do_app, bviSem.do_app_aux, he] at ht
  | some q =>
    rcases q with ⟨v'', refs''⟩
    simp only [bviSem.do_app, bviSem.do_app_aux, he,
      reduceCtorEq, if_false, Option.map_some, semanticPrimitives.result.Rval.injEq,
      Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩
    exact ⟨f', v'', refs'', rfl, hsub, hr, hs', hfr, hu, hn⟩

/- HOL4: ∀v v' refs refs' f.
    dest_thunk v refs = NotThunk ∧ v_rel f v v' ∧ state_ref_rel f refs refs' ⇒ dest_thunk v' refs' = NotThunk -/
theorem dest_thunk_not_thunk_rel : ∀ (v v' : bvlSem.v) (refs refs' : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (f : HOL.fmap Nat Nat),
  bvlSem.dest_thunk v refs = bvlSem.NotThunk ∧ bvi_tmcProof.v_rel f v v' ∧ bvi_tmcProof.state_ref_rel f refs refs' →
    bvlSem.dest_thunk v' refs' = bvlSem.NotThunk := by
  rintro v v' refs refs' f ⟨hn, hv, hs⟩
  cases hv with
  | RefPtr b n m hf =>
    obtain ⟨rv, rw, hl, hl', hr⟩ := state_ref_rel_lookup f n m refs refs' ⟨hf, hs⟩
    cases hr <;> simp_all [bvlSem.dest_thunk]
    split at hn <;> contradiction
  | Number | Word64 | Block | CodePtr => rfl

/- HOL4: do_app (FFI i) vs u = Rerr (Rabort (Rffi_error e)) ∧ state_rel f u u' ∧ LIST_REL (v_rel f) vs vs' ⇒
  do_app (FFI i) vs' u' = Rerr (Rabort (Rffi_error e)) -/
theorem do_app_op_err_rel : ∀ {κ φ : Type} (i : mlstring.mlstring) (vs vs' : List bvlSem.v)
  (u : bviSem.state (Nat × κ) φ) (u' : bviSem.state κ φ) (f : HOL.fmap Nat Nat) (e : ffi.final_event),
  bviSem.do_app (closLang.FFI i) vs u =
        semanticPrimitives.Rerr (semanticPrimitives.Rabort (semanticPrimitives.Rffi_error e)) ∧
      bvi_tmcProof.state_rel f u u' ∧ HOL.LIST_REL (bvi_tmcProof.v_rel f) vs vs' →
    bviSem.do_app (closLang.FFI i) vs' u' =
      semanticPrimitives.Rerr (semanticPrimitives.Rabort (semanticPrimitives.Rffi_error e)) := by
  rintro κ φ i vs vs' u u' f e ⟨ha, hs, hv⟩
  simp only [bviSem.do_app, bviSem.do_app_aux, reduceCtorEq, if_false,
    bvlSem.do_app, bviSem.bvi_to_bvl] at ha
  split at ha
  · contradiction
  · next a he =>
    cases ha
    split at he
    · next b p b' ptr =>
      split at he
      · next bc conf bw ws hc hw =>
        split at he
        · simp [bvlSem.Error] at he
        · next hb =>
          split at he
          · contradiction
          · next oc hffi =>
            cases he
            cases vs' with
            | nil => simp [HOL.LIST_REL] at hv
            | cons v1 rest =>
              cases rest with
              | nil => simp [HOL.LIST_REL] at hv
              | cons v2 rest =>
                cases rest with
                | cons _ _ => simp [HOL.LIST_REL] at hv
                | nil =>
                  have h1 := hv.1
                  have h2 := hv.2.1
                  have href : ∀ b p w, v_rel f (.RefPtr b p) w →
                      ∃ q, w = .RefPtr b q ∧ HOL.FLOOKUP f p = some q := by
                    intro b p w h
                    cases h with
                    | RefPtr _ _ q hf => exact ⟨q, rfl, hf⟩
                  obtain ⟨q, rfl, hq⟩ := href _ _ _ h1
                  obtain ⟨q', rfl, hq'⟩ := href _ _ _ h2
                  obtain ⟨j, w, hj, hr, hl⟩ := hs.1.2 _ _ hc
                  rw [hq] at hj
                  cases hj
                  have hw' : w = .ByteArray bc conf := by cases hr; rfl
                  subst w
                  obtain ⟨j', w', hj', hr', hl'⟩ := hs.1.2 _ _ hw
                  rw [hq'] at hj'
                  cases hj'
                  have hw'' : w' = .ByteArray bw ws := by cases hr'; rfl
                  subst w'
                  simp [bviSem.do_app, bviSem.do_app_aux, bvlSem.do_app,
                    bviSem.bvi_to_bvl, hl, hl', hb, hs.2.2.2.2.1, hffi]
      · simp [bvlSem.Error] at he
    · simp [bvlSem.Error] at he
  · cases ha

/- HOL4: rewrite_wrapper loc loc_opt n (If x1 x2 x3) = SOME w ⇒
  ∃w2 w3. w = If x1 w2 w3 ∧ (rewrite_wrapper loc loc_opt n x2 = SOME w2 ∨ w2 = x2) -/
theorem wrapper_strip_if_then : ∀ {loc loc_opt n : Nat} {x1 x2 x3 w : bvi.exp},
  bvi_tmc.rewrite_wrapper loc loc_opt n (x1.If x2 x3) = some w →
    ∃ w2 w3, w = x1.If w2 w3 ∧ (bvi_tmc.rewrite_wrapper loc loc_opt n x2 = some w2 ∨ w2 = x2) := by
  intro loc loc_opt n x1 x2 x3 w h
  simp only [rewrite_wrapper] at h
  split at h <;> first
    | contradiction
    | (injection h with hw; subst w; exact ⟨_, _, rfl, by simp_all⟩)

/- HOL4: rewrite_wrapper loc loc_opt n (If x1 x2 x3) = SOME w ⇒
  ∃w2 w3. w = If x1 w2 w3 ∧ (rewrite_wrapper loc loc_opt n x3 = SOME w3 ∨ w3 = x3) -/
theorem wrapper_strip_if_else : ∀ {loc loc_opt n : Nat} {x1 x2 x3 w : bvi.exp},
  bvi_tmc.rewrite_wrapper loc loc_opt n (x1.If x2 x3) = some w →
    ∃ w2 w3, w = x1.If w2 w3 ∧ (bvi_tmc.rewrite_wrapper loc loc_opt n x3 = some w3 ∨ w3 = x3) := by
  intro loc loc_opt n x1 x2 x3 w h
  simp only [rewrite_wrapper] at h
  split at h <;> first
    | contradiction
    | (injection h with hw; subst w; exact ⟨_, _, rfl, by simp_all⟩)

/- HOL4: ∀n loc loc_opt xs x w.
    float_call n loc (Let xs x) = NONE ∧ rewrite_wrapper loc loc_opt n (Let xs x) = SOME w ⇒
    ∃w'. w = Let xs w' ∧ rewrite_wrapper loc loc_opt (n + LENGTH xs) x = SOME w' -/
theorem wrapper_strip_let : ∀ (n loc loc_opt : Nat) (xs : List bvi.exp) (x w : bvi.exp),
  bvi_tmc.float_call n loc (bvi.Let xs x) = none ∧ bvi_tmc.rewrite_wrapper loc loc_opt n (bvi.Let xs x) = some w →
    ∃ w', w = bvi.Let xs w' ∧ bvi_tmc.rewrite_wrapper loc loc_opt (n + xs.length) x = some w' := by
  rintro n loc loc_opt xs x w ⟨hf, hw⟩
  simp only [rewrite_wrapper, hf] at hw
  split at hw <;> simp_all

/- HOL4: ∀n loc loc_opt x w.
    rewrite_wrapper loc loc_opt n (Tick x) = SOME w ⇒ ∃w'. w = Tick w' ∧ rewrite_wrapper loc loc_opt n x = SOME w' -/
theorem wrapper_strip_tick : ∀ (n loc loc_opt : Nat) (x w : bvi.exp),
  bvi_tmc.rewrite_wrapper loc loc_opt n x.Tick = some w →
    ∃ w', w = w'.Tick ∧ bvi_tmc.rewrite_wrapper loc loc_opt n x = some w' := by
  intro n loc loc_opt x w h
  simp only [rewrite_wrapper] at h
  cases he : rewrite_wrapper loc loc_opt n x <;> simp_all

/- HOL4: (bvl_to_bvi s t).refs = s.refs -/
theorem bvi_to_bvl_refs : ∀ {κ φ : Type} {s : bvlSem.state κ φ} {t : bviSem.state κ φ},
  (bviSem.bvl_to_bvi s t).refs = s.refs := by
  intros
  rfl

/- HOL4: ∀v1 refs1 v2 refs2. finalise_cons v1 refs1 = SOME (v2,refs2) ⇒ FDOM refs1 ⊆ FDOM refs2 -/
theorem finalise_cons_refs_SUBSET : ∀ (v1 : bvlSem.v) (refs1 refs2 : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (v2 : bvlSem.v), bviSem.finalise_cons v1 refs1 = some (v2, refs2) → HOL.SUBSET (HOL.FDOM refs1) (HOL.FDOM refs2) := by
  intro v1 refs1 refs2 v2 h
  exact _root_.Aux.M11PartE.finalise_fuel_subset _ _ _ _ _ h

/- HOL4: do_app op a r = Rval (q,t) ⇒ FDOM r.refs ⊆ FDOM t.refs -/
theorem do_app_refs_SUBSET : ∀ {κ φ : Type} (op : closLang.op) (a : List bvlSem.v) (r : bviSem.state κ φ)
  (q : bvlSem.v) (t : bviSem.state κ φ),
  bviSem.do_app op a r = semanticPrimitives.Rval (q, t) → HOL.SUBSET (HOL.FDOM r.refs) (HOL.FDOM t.refs) := by
  intro κ φ op a r q t h
  unfold bviSem.do_app at h
  split at h
  · have he := _root_.Aux.M11PartE.install_refs a r t q h
    rw [← he]
    exact fun _ hi => hi
  · split at h
    · contradiction
    · next v u ha =>
      cases h
      exact _root_.Aux.M11PartE.app_aux_refs op a r _ _ ha
    · split at h
      · next v u ha =>
        cases h
        exact bvlProps.do_app_refs_SUBSET op a _ _ _ ha
      · contradiction
      · cases h

/- HOL4: ∀xs env s r t. evaluate (xs,env,s) = (r,t) ⇒ FDOM s.refs ⊆ FDOM t.refs -/
theorem evaluate_refs_SUBSET : ∀ {κ φ : Type} (xs : List bvi.exp) (env : List bvlSem.v)
  (s t : bviSem.state κ φ) (r : bviSem.bvi_result),
  bviSem.evaluate (xs, env, s) = (r, t) → HOL.SUBSET (HOL.FDOM s.refs) (HOL.FDOM t.refs) := by
  intro κ φ xs env s t r he
  have h := _root_.Aux.M11PartE.eval_refs (fun op vs s t v => do_app_refs_SUBSET op vs s v t) (xs, env, s)
  simpa only [he] using h

/- HOL4: ∀r l1 l2. LIST_REL r l1 l2 ⇔ LIST_REL r (REVERSE l1) (REVERSE l2) -/
theorem list_rel_reverse : ∀ {α β : Type} (r : α → β → Prop) (l1 : List α) (l2 : List β),
  HOL.LIST_REL r l1 l2 ↔ HOL.LIST_REL r l1.reverse l2.reverse := by
  intro α β r l1 l2
  constructor
  · exact _root_.Aux.M11PartE.rel_reverse r l1 l2
  · intro h
    simpa using _root_.Aux.M11PartE.rel_reverse r l1.reverse l2.reverse h

/- HOL4: ∀r l1 l2. LIST_REL r l1 l2 ∧ l1 ≠ [] ⇒ r (LAST l1) (LAST l2) -/
theorem list_rel_last : ∀ {α β : Type} [inst : Nonempty α] [inst_1 : Nonempty β] (r : α → β → Prop)
  (l1 : List α) (l2 : List β), HOL.LIST_REL r l1 l2 ∧ l1 ≠ [] → r (HOL.LAST l1) (HOL.LAST l2) := by
  intro α β _ _ r l1 l2 h
  exact misc.LIST_REL_IMP_LAST r l1 l2 ⟨h.1, Or.inl h.2⟩

/- HOL4: ∀r l1 l2. LIST_REL r l1 l2 ⇒ LIST_REL r (FRONT l1) (FRONT l2) -/
theorem list_rel_front : ∀ {α β : Type} (r : α → β → Prop) (l1 : List α) (l2 : List β),
  HOL.LIST_REL r l1 l2 → HOL.LIST_REL r (HOL.FRONT l1) (HOL.FRONT l2) := by
  intro α β r l1
  induction l1 with
  | nil => intro l2 h; cases l2 <;> simp_all [HOL.LIST_REL, HOL.FRONT]
  | cons x xs ih =>
    intro l2 h
    cases l2 with
    | nil => simp [HOL.LIST_REL] at h
    | cons y ys =>
      cases xs <;> cases ys <;> simp_all [HOL.LIST_REL, HOL.FRONT]

/- HOL4: ∀f env1 env2. LIST_REL (v_rel f) env1 env2 ⇒ env_rel F f env1 env2 -/
theorem list_rel_env_rel : ∀ (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v),
  HOL.LIST_REL (bvi_tmcProof.v_rel f) env1 env2 → bvi_tmcProof.env_rel False f env1 env2 := by
  intro f env1 env2 h
  exact ⟨env2, [], by simp, h, by simp⟩

/- HOL4: ∀exp f f' env1 env2 s t s' t' r r' c.
    evaluate ([exp],env1,s) = (r,t) ∧ evaluate ([exp],env2,s') = (r',t') ∧ env_rel T f env1 env2 ∧ state_rel f s s' ∧
    f ⊑ f' ∧ result_rel (LIST_REL (v_rel f')) (eor_rel f') r r' ∧ hole_has_val f env1 env2 s'.refs c ∧
    hole_not_finalised s'.refs hole_ptr ∧ holes_unchanged_except f s'.refs t'.refs ∅ ∧
    holes_still_not_finalised f s'.refs t'.refs ∧ only_fresh f f' s'.refs ∧ state_rel f' t t' ∧
    env2❲LENGTH env1❳ = RefPtr F hole_ptr ⇒
    ∃r_fill f_fill t_fill.
      evaluate ([fill_hole (LENGTH env1) (LENGTH env1 + 1) exp],env2,s') = (r_fill,t_fill) ∧
      opt_res_rel f_fill r r_fill ∧ state_rel f_fill t t_fill ∧ f ⊑ f_fill ∧ only_fresh f f_fill s'.refs ∧
      holes_unchanged_except f s'.refs t_fill.refs {hole_ptr} ∧ holes_still_not_finalised f s'.refs t_fill.refs ∧
      ∀v. r = Rval [v] ⇒
          ∃v_fill.
            mb_rel f_fill s'.refs (t_fill.refs \\ hole_ptr) v v_fill ∧ hole_has_val f env1 env2 t_fill.refs v_fill -/
theorem evaluate_fill_hole : ∀ {hole_ptr : Nat} {κ φ : Type} (exp : bvi.exp) (f f' : HOL.fmap Nat Nat)
  (env1 env2 : List bvlSem.v) (s t : bviSem.state (Nat × κ) φ) (s' t' : bviSem.state κ φ) (r r' : bviSem.bvi_result)
  (c : bvlSem.v),
  bviSem.evaluate ([exp], env1, s) = (r, t) ∧
      bviSem.evaluate ([exp], env2, s') = (r', t') ∧
        bvi_tmcProof.env_rel True f env1 env2 ∧
          bvi_tmcProof.state_rel f s s' ∧
            HOL.SUBMAP f f' ∧
              semanticPrimitivesProps.result_rel (HOL.LIST_REL (bvi_tmcProof.v_rel f')) (bvi_tmcProof.eor_rel f') r r' ∧
                bvi_tmcProof.hole_has_val f env1 env2 s'.refs c ∧
                  bvi_tmcProof.hole_not_finalised s'.refs hole_ptr ∧
                    bvi_tmcProof.holes_unchanged_except f s'.refs t'.refs HOL.EMPTY ∧
                      bvi_tmcProof.holes_still_not_finalised f s'.refs t'.refs ∧
                        bvi_tmcProof.only_fresh f f' s'.refs ∧
                          bvi_tmcProof.state_rel f' t t' ∧ HOL.EL env1.length env2 = bvlSem.RefPtr False hole_ptr →
    ∃ r_fill f_fill t_fill,
      bviSem.evaluate ([bvi_tmc.fill_hole env1.length (env1.length + 1) exp], env2, s') = (r_fill, t_fill) ∧
        bvi_tmcProof.opt_res_rel f_fill r r_fill ∧
          bvi_tmcProof.state_rel f_fill t t_fill ∧
            HOL.SUBMAP f f_fill ∧
              bvi_tmcProof.only_fresh f f_fill s'.refs ∧
                bvi_tmcProof.holes_unchanged_except f s'.refs t_fill.refs (HOL.INSERT hole_ptr HOL.EMPTY) ∧
                  bvi_tmcProof.holes_still_not_finalised f s'.refs t_fill.refs ∧
                    ∀ (v : bvlSem.v),
                      r = semanticPrimitives.Rval [v] →
                        ∃ v_fill,
                          bvi_tmcProof.mb_rel f_fill s'.refs (HOL.fdomsub t_fill.refs hole_ptr) v v_fill ∧
                            bvi_tmcProof.hole_has_val f env1 env2 t_fill.refs v_fill := by
  rintro ptr κ φ exp f f' env1 env2 s t s' t' r r' c
    ⟨he, he', henv, hs, hsub, hrel, hhole, hnot, hunch, hstill, hfresh, hst, hptr⟩
  obtain ⟨hlen, p, tag, fin, l, rr, hp, hi, hsmall, hnr, hl⟩ := hhole
  have hpeq := congrArg (fun v : bvlSem.v => match v with | .RefPtr _ n => n | _ => 0)
    (hp.symm.trans hptr)
  change p = ptr at hpeq
  subst p
  have hn : env1.length + 1 < env2.length := by omega
  have hnr' : ¬ptr ∈ HOL.FRANGE f' := by
    intro hm
    exact hfresh ptr hm hnr (_root_.Aux.M11PartE.lookup_dom _ _ _ hl)
  cases r with
  | Rerr er =>
    cases r' with
    | Rval vs => contradiction
    | Rerr er' =>
      refine ⟨.Rerr er', f', t', ?_, hrel, hst, hsub, hfresh, ?_, hstill, ?_⟩
      · exact _root_.Aux.M11PartE.fill_eval exp env1.length env2 s' t' (.Rerr er') he' hn
      · intro p tag fin l ch rr hnr hl
        obtain ⟨fin', ch', hl', hc⟩ := hunch p tag fin l ch rr hnr hl
        exact ⟨fin', ch', hl', fun _ => hc (by intro h; exact h)⟩
      · intro v heq
        cases heq
  | Rval vs =>
    cases r' with
    | Rerr er => contradiction
    | Rval vs' =>
      obtain ⟨v, rfl⟩ := bviProps.evaluate_SING_IMP exp env1 vs s t he
      obtain ⟨v', rfl⟩ := bviProps.evaluate_SING_IMP exp env2 vs' s' t' he'
      have hv : v_rel f' v v' := hrel.1
      obtain ⟨fin', ch', hlook, hch⟩ := hunch ptr tag fin l c rr hnr hl
      have hch' := hch (by intro h; exact h)
      obtain ⟨tag', l', ch'', rr', hlook'⟩ := hstill ptr hnr hnot
      have hcmp := hlook.symm.trans hlook'
      simp only [Option.some.injEq, bvlSem.ref.MutBlock.injEq] at hcmp
      have hfin : fin' = False := hcmp.2.1
      rw [hfin, ← hch'] at hlook
      let tf := {t' with refs := HOL.FUPDATE t'.refs (ptr, bvlSem.MutBlock tag False l v' rr)}
      have hdo : bviSem.do_app (.MemOp .UpdateCons) [.RefPtr False ptr, .Number (Int.ofNat l.length), v'] t' =
          .Rval (.Block 0 [], tf) := by
        simp [bviSem.do_app, bviSem.do_app_aux, hlook, tf, bvlSem.Unit, backend_common.tuple_tag]
      have hfill := _root_.Aux.M11PartE.fill_eval exp env1.length env2 s' t' (.Rval [v']) he' hn
      dsimp only at hfill
      simp only [HOL.HD] at hfill
      rw [hptr, hi, hdo] at hfill
      refine ⟨.Rval [.Block 0 []], f', tf, hfill, trivial,
        state_rel_filled f' t t' ptr _ ⟨hst, hnr'⟩, hsub, hfresh, ?_, ?_, ?_⟩
      · exact holes_unchanged_except_filled f s'.refs t'.refs (0 : Nat) ptr tag False fin l v' c rr ⟨hunch, hl⟩
      · exact holes_still_not_finalised_ins f s'.refs t'.refs ptr tag l v' rr hstill
      · intro w hw
        have hw' : v = w := by simpa using hw
        subst w
        refine ⟨v', ?_, hlen, ptr, tag, False, l, rr, hptr, hi, hsmall, hnr, ?_⟩
        · exact Aux.mb_rel_aux.base _ _ _ (by cases hv <;> simp [Aux.mb_shape]) hv
        · simp [tf, HOL.FLOOKUP, HOL.FUPDATE]

/- HOL4: ∀exp f f' env1 env2 s t s' t' v v' c.
    evaluate ([exp],env1,s) = (Rval [v],t) ∧ evaluate ([exp],env2,s') = (Rval [v'],t') ∧ env_rel T f env1 env2 ∧
    state_rel f s s' ∧ f ⊑ f' ∧ v_rel f' v v' ∧ hole_has_val f env1 env2 s'.refs c ∧
    hole_not_finalised s'.refs hole_ptr ∧ holes_unchanged_except f s'.refs t'.refs ∅ ∧
    holes_still_not_finalised f s'.refs t'.refs ∧ only_fresh f f' s'.refs ∧ state_rel f' t t' ∧
    env2❲LENGTH env1❳ = RefPtr F hole_ptr ⇒
    ∃r_fill f_fill t_fill.
      evaluate ([fill_hole (LENGTH env1) (LENGTH env1 + 1) exp],env2,s') = (r_fill,t_fill) ∧
      opt_res_rel f_fill (Rval [v]) r_fill ∧ state_rel f_fill t t_fill ∧ f ⊑ f_fill ∧ only_fresh f f_fill s'.refs ∧
      holes_unchanged_except f s'.refs t_fill.refs {hole_ptr} ∧ holes_still_not_finalised f s'.refs t_fill.refs ∧
      ∃v_fill. mb_rel f_fill s'.refs (t_fill.refs \\ hole_ptr) v v_fill ∧ hole_has_val f env1 env2 t_fill.refs v_fill -/
theorem evaluate_fill_hole_val : ∀ {hole_ptr : Nat} {κ φ : Type} (exp : bvi.exp) (f f' : HOL.fmap Nat Nat)
  (env1 env2 : List bvlSem.v) (s t : bviSem.state (Nat × κ) φ) (s' t' : bviSem.state κ φ) (v v' c : bvlSem.v),
  bviSem.evaluate ([exp], env1, s) = (semanticPrimitives.Rval [v], t) ∧
      bviSem.evaluate ([exp], env2, s') = (semanticPrimitives.Rval [v'], t') ∧
        bvi_tmcProof.env_rel True f env1 env2 ∧
          bvi_tmcProof.state_rel f s s' ∧
            HOL.SUBMAP f f' ∧
              bvi_tmcProof.v_rel f' v v' ∧
                bvi_tmcProof.hole_has_val f env1 env2 s'.refs c ∧
                  bvi_tmcProof.hole_not_finalised s'.refs hole_ptr ∧
                    bvi_tmcProof.holes_unchanged_except f s'.refs t'.refs HOL.EMPTY ∧
                      bvi_tmcProof.holes_still_not_finalised f s'.refs t'.refs ∧
                        bvi_tmcProof.only_fresh f f' s'.refs ∧
                          bvi_tmcProof.state_rel f' t t' ∧ HOL.EL env1.length env2 = bvlSem.RefPtr False hole_ptr →
    ∃ r_fill f_fill t_fill,
      bviSem.evaluate ([bvi_tmc.fill_hole env1.length (env1.length + 1) exp], env2, s') = (r_fill, t_fill) ∧
        bvi_tmcProof.opt_res_rel f_fill (semanticPrimitives.Rval [v]) r_fill ∧
          bvi_tmcProof.state_rel f_fill t t_fill ∧
            HOL.SUBMAP f f_fill ∧
              bvi_tmcProof.only_fresh f f_fill s'.refs ∧
                bvi_tmcProof.holes_unchanged_except f s'.refs t_fill.refs (HOL.INSERT hole_ptr HOL.EMPTY) ∧
                  bvi_tmcProof.holes_still_not_finalised f s'.refs t_fill.refs ∧
                    ∃ v_fill,
                      bvi_tmcProof.mb_rel f_fill s'.refs (HOL.fdomsub t_fill.refs hole_ptr) v v_fill ∧
                        bvi_tmcProof.hole_has_val f env1 env2 t_fill.refs v_fill := by
  rintro hole_ptr κ φ exp f f' env1 env2 s t s' t' v v' c
    ⟨he, he', hen, hs, hf, hv, hh, hn, hu, hnf, hfr, ht, hp⟩
  have hr : semanticPrimitivesProps.result_rel (HOL.LIST_REL (v_rel f')) (eor_rel f')
      (semanticPrimitives.Rval [v]) (semanticPrimitives.Rval [v']) := ⟨hv, trivial⟩
  obtain ⟨r, f'', t'', ha, hb, hc, hd, hi, hj, hk, hl⟩ :=
    evaluate_fill_hole exp f f' env1 env2 s t s' t' _ _ c
      ⟨he, he', hen, hs, hf, hr, hh, hn, hu, hnf, hfr, ht, hp⟩
  exact ⟨r, f'', t'', ha, hb, hc, hd, hi, hj, hk, hl v rfl⟩

/- HOL4: ∀vs env s. wf_vars (LENGTH env) vs ⇒ evaluate (MAP (λn. Var n) vs,env,s) = (Rval (MAP (λn. env❲n❳) vs),s) -/
theorem evaluate_vars_source : ∀ {κ φ : Type} (vs : List Nat) (env : List bvlSem.v) (s : bviSem.state κ φ),
  bvi_tmc.wf_vars env.length vs →
    bviSem.evaluate (List.map (fun n => bvi.Var n) vs, env, s) =
      (semanticPrimitives.Rval (List.map (fun n => HOL.EL n env) vs), s) := by
  intro κ φ vs env s h
  rw [_root_.Aux.M11PartE.eval_vars, if_pos h]

/- HOL4: ∀vs n env s. wf_vars n vs ∧ LENGTH env ≥ n ⇒ evaluate (MAP (λn. Var n) vs,env,s) = (Rval (MAP (λn. env❲n❳) vs),s) -/
theorem evaluate_vars_target : ∀ {κ φ : Type} (vs : List Nat) (n : Nat) (env : List bvlSem.v)
  (s : bviSem.state κ φ),
  bvi_tmc.wf_vars n vs ∧ env.length ≥ n →
    bviSem.evaluate (List.map (fun n => bvi.Var n) vs, env, s) =
      (semanticPrimitives.Rval (List.map (fun n => HOL.EL n env) vs), s) := by
  rintro κ φ vs n env s ⟨h, hn⟩
  apply evaluate_vars_source
  intro i hi
  exact Nat.lt_of_lt_of_le (h i hi) hn

/- HOL4: ∀vs env s v extras.
    evaluate (MAP (λn. Var n) vs,env,s) = (Rval v,s) ⇒ evaluate (MAP (λn. Var n) vs,env ++ extras,s) = (Rval v,s) -/
theorem evaluate_vars_expand_env : ∀ {κ φ : Type} (vs : List Nat) (env : List bvlSem.v)
  (s : bviSem.state κ φ) (v extras : List bvlSem.v),
  bviSem.evaluate (List.map (fun n => bvi.Var n) vs, env, s) = (semanticPrimitives.Rval v, s) →
    bviSem.evaluate (List.map (fun n => bvi.Var n) vs, env ++ extras, s) = (semanticPrimitives.Rval v, s) := by
  intro κ φ vs env s v extras h
  rw [_root_.Aux.M11PartE.eval_vars] at h
  split at h
  next hw =>
    have hw' : wf_vars (env ++ extras).length vs := by
      intro i hi
      have := hw i hi
      simp only [List.length_append]
      omega
    rw [evaluate_vars_source vs (env ++ extras) s hw']
    have hm : vs.map (fun n => HOL.EL n (env ++ extras)) = vs.map (fun n => HOL.EL n env) := by
      apply List.map_congr_left
      intro n hn
      exact _root_.Aux.M11PartE.el_append_left env extras n (hw n hn)
    simpa only [hm] using h
  next => cases h

/- HOL4: ∀ns env s t r.
    evaluate (MAP (λn. Var n) ns,env,s) = (r,t) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒ (r,t) = (Rval (MAP (λn. env❲n❳) ns),s) -/
theorem evaluate_var_list : ∀ {κ φ : Type} (ns : List Nat) (env : List bvlSem.v) (s t : bviSem.state κ φ)
  (r : bviSem.bvi_result),
  bviSem.evaluate (List.map (fun n => bvi.Var n) ns, env, s) = (r, t) ∧
      r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
    (r, t) = (semanticPrimitives.Rval (List.map (fun n => HOL.EL n env) ns), s) := by
  rintro κ φ ns env s t r ⟨h, hn⟩
  rw [_root_.Aux.M11PartE.eval_vars] at h
  split at h
  · exact h.symm
  · cases h
    exact (hn rfl).elim

/- HOL4: ∀ns extras env s r t.
    evaluate (MAP (λn. Var n) ns,env,s) = (r,t) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
    evaluate (MAP (λn. Var (n + LENGTH extras)) ns,extras ++ env,s) = (r,t) -/
theorem evaluate_var_list_binders : ∀ {κ φ : Type} (ns : List Nat) (extras env : List bvlSem.v)
  (s t : bviSem.state κ φ) (r : bviSem.bvi_result),
  bviSem.evaluate (List.map (fun n => bvi.Var n) ns, env, s) = (r, t) ∧
      r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
    bviSem.evaluate (List.map (fun n => bvi.Var (n + extras.length)) ns, extras ++ env, s) = (r, t) := by
  rintro κ φ ns extras env s t r ⟨h, hn⟩
  rw [_root_.Aux.M11PartE.eval_vars] at h
  split at h
  next hw =>
    have hw' : wf_vars (extras ++ env).length (ns.map (fun n => n + extras.length)) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have := hw j hj
      simp only [List.length_append]
      omega
    have he := evaluate_vars_source (ns.map (fun n => n + extras.length)) (extras ++ env) s hw'
    simp only [List.map_map, Function.comp_def, _root_.Aux.M11PartE.el_append_right] at he
    exact he.trans h
  next => cases h; exact (hn rfl).elim


/- HOL4: ∀args env s t vs as next next'.
    evaluate (args,env,s) = (Rval as,t) ∧ bind next args = (vs,next') ⇒
    ∀ys. LENGTH ys = next ⇒ evaluate (MAP (λn. Var n) vs,ys ++ as,t) = (Rval as,t) -/
theorem evaluate_binders : ∀ {κ φ : Type} (args : List bvi.exp) (env : List bvlSem.v)
  (s t : bviSem.state κ φ) (vs : List Nat) (as : List bvlSem.v) (next next' : Nat),
  bviSem.evaluate (args, env, s) = (semanticPrimitives.Rval as, t) ∧ bvi_tmc.bind next args = (vs, next') →
    ∀ (ys : List bvlSem.v),
      ys.length = next →
        bviSem.evaluate (List.map (fun n => bvi.Var n) vs, ys ++ as, t) = (semanticPrimitives.Rval as, t) := by
  rintro κ φ args env s t vs as next next' ⟨he, hb⟩ ys hy
  have hl := bviProps.evaluate_IMP_LENGTH args env as s t he
  have hp := _root_.Aux.M11PartE.bind_values args ys as hl.symm
  rw [hy, hb] at hp
  simpa only [hp.2] using evaluate_vars_source vs (ys ++ as) t hp.1

/- HOL4: ∀vs env s bs. evaluate (MAP (λn. Var n) (shift_vars (LENGTH bs) vs),bs ++ env,s) = evaluate (MAP (λn. Var n) vs,env,s) -/
theorem evaluate_shift_vars : ∀ {κ φ : Type} (vs : List Nat) (env : List bvlSem.v) (s : bviSem.state κ φ)
  (bs : List bvlSem.v),
  bviSem.evaluate (List.map (fun n => bvi.Var n) (bvi_tmc.shift_vars bs.length vs), bs ++ env, s) =
    bviSem.evaluate (List.map (fun n => bvi.Var n) vs, env, s) := by
  intro κ φ vs env s bs
  have hw : wf_vars (bs ++ env).length (shift_vars bs.length vs) ↔ wf_vars env.length vs := by
    rw [_root_.Aux.M11PartE.shift_vars_map]
    constructor
    · intro h i hi
      have := h (i + bs.length) (List.mem_map.mpr ⟨i, hi, rfl⟩)
      simp only [List.length_append] at this
      omega
    · intro h i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have := h j hj
      simp only [List.length_append]
      omega
  have hm : (shift_vars bs.length vs).map (fun n => HOL.EL n (bs ++ env)) = vs.map (fun n => HOL.EL n env) := by
    simp [_root_.Aux.M11PartE.shift_vars_map, List.map_map, _root_.Aux.M11PartE.el_append_right]
  rw [_root_.Aux.M11PartE.eval_vars, _root_.Aux.M11PartE.eval_vars]
  simp only [hw, hm]

/- HOL4: ∀vs env s b. evaluate (MAP (λn. Var n) (shift_vars 1 vs),b::env,s) = evaluate (MAP (λn. Var n) vs,env,s) -/
theorem evaluate_shift_vars_sing : ∀ {κ φ : Type} (vs : List Nat) (env : List bvlSem.v)
  (s : bviSem.state κ φ) (b : bvlSem.v),
  bviSem.evaluate (List.map (fun n => bvi.Var n) (bvi_tmc.shift_vars 1 vs), b :: env, s) =
    bviSem.evaluate (List.map (fun n => bvi.Var n) vs, env, s) := by
  intro κ φ vs env s b
  simpa using evaluate_shift_vars vs env s [b]

/- HOL4: ∀cb loc env s bs.
    evaluate ([cb_to_bvi loc (shift_cb (LENGTH bs) cb)],bs ++ env,s) = evaluate ([cb_to_bvi loc cb],env,s) -/
theorem evaluate_shift_cb : ∀ {κ φ : Type} (cb : bvi_tmc.call_block) (loc : Nat) (env : List bvlSem.v)
  (s : bviSem.state κ φ) (bs : List bvlSem.v),
  bviSem.evaluate ([bvi_tmc.cb_to_bvi loc (bvi_tmc.shift_cb bs.length cb)], bs ++ env, s) =
    bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], env, s) := by
  intro κ φ cb loc env s bs
  induction cb generalizing env s bs with
  | RCall ts args =>
    simp only [shift_cb, cb_to_bvi]
    conv => lhs; rw [bviSem.evaluate]
    conv => rhs; rw [bviSem.evaluate]
    rw [evaluate_shift_vars]
    simp
  | CallBlock tag left child right ih =>
    have hl : ∀ t : bviSem.state κ φ,
        bviSem.evaluate ((shift_vars bs.length left).map bvi.exp.Var ++
          [cb_to_bvi loc (shift_cb bs.length child)], bs ++ env, t) =
        bviSem.evaluate (left.map bvi.exp.Var ++ [cb_to_bvi loc child], env, t) := by
      intro t
      exact _root_.Aux.M11PartE.eval_append_congr _ _ _ _ _ _
        (fun u => evaluate_shift_vars left env u bs) (fun u => ih env u bs) t
    have ha := _root_.Aux.M11PartE.eval_append_congr _ _
      ((shift_vars bs.length right).map bvi.exp.Var) (right.map bvi.exp.Var) _ _ hl
      (fun u => evaluate_shift_vars right env u bs) s
    simp only [shift_cb, cb_to_bvi]
    conv => lhs; rw [bviSem.evaluate]
    conv => rhs; rw [bviSem.evaluate]
    rw [ha]

/- HOL4: ∀cb loc env s b. evaluate ([cb_to_bvi loc (shift_cb 1 cb)],b::env,s) = evaluate ([cb_to_bvi loc cb],env,s) -/
theorem evaluate_shift_cb_sing : ∀ {κ φ : Type} (cb : bvi_tmc.call_block) (loc : Nat) (env : List bvlSem.v)
  (s : bviSem.state κ φ) (b : bvlSem.v),
  bviSem.evaluate ([bvi_tmc.cb_to_bvi loc (bvi_tmc.shift_cb 1 cb)], b :: env, s) =
    bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], env, s) := by
  intro κ φ cb loc env s b
  simpa using evaluate_shift_cb cb loc env s [b]

/- HOL4: (∀n e.
     pure_exp n e ⇒
     ∀env.
       n ≤ LENGTH env ⇒
       ∃v. ∀(s:('c,'ffi) bviSem$state). evaluate ([e],env,s) = (Rval v,s)) ∧
  (∀n xs.
     pure_exps n xs ⇒
     ∀env.
       n ≤ LENGTH env ⇒
       ∃v. ∀(s:('c,'ffi) bviSem$state). evaluate (xs,env,s) = (Rval v,s)) -/
theorem evaluate_pure_exp_lemma : ∀ {κ φ : Type}, (∀ (n : Nat) (e : bvi.exp),
    bvi_tmc.pure_exp n e →
      ∀ (env : List bvlSem.v),
        n ≤ env.length →
          ∃ v, ∀ (s : bviSem.state κ φ), bviSem.evaluate ([e], env, s) = (semanticPrimitives.Rval v, s)) ∧
  ∀ (n : Nat) (xs : List bvi.exp),
    bvi_tmc.pure_exps n xs →
      ∀ (env : List bvlSem.v),
        n ≤ env.length → ∃ v, ∀ (s : bviSem.state κ φ), bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rval v, s) := by
  intro κ φ
  constructor
  · intro n e hp env hn
    obtain ⟨v, hv⟩ := _root_.Aux.M11PartE.pure_eval (κ := κ) (φ := φ) n e hp env hn
    exact ⟨[v], hv⟩
  · intro n xs hp env hn
    obtain ⟨vs, hl, hv⟩ := _root_.Aux.M11PartE.pures_eval (κ := κ) (φ := φ) n xs hp env hn
    exact ⟨vs, hv⟩

/- HOL4: ∀n xs. pure_exps n xs ⇒ ∀env. n ≤ LENGTH env ⇒ ∃v. ∀s. evaluate (xs,env,s) = (Rval v,s) -/
theorem evaluate_pure_exps : ∀ {κ φ : Type} (n : Nat) (xs : List bvi.exp),
  bvi_tmc.pure_exps n xs →
    ∀ (env : List bvlSem.v),
      n ≤ env.length → ∃ v, ∀ (s : bviSem.state κ φ), bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rval v, s) := by
  exact evaluate_pure_exp_lemma.2

/- HOL4: (∀n loc tag exp bs vs.
     bvi_to_cb_aux_sing n loc tag exp = SOME (bs,INL vs) ⇒
     bs = [exp] ∧
     ∀env.
       n ≤ LENGTH env ⇒
       ∃v.
         ∀(s:('c,'ffi) bviSem$state).
           evaluate ([exp],env,s) = (Rval v,s) ∧
           evaluate (MAP (λn. Var n) vs,v,s) = (Rval v,s)) ∧
  (∀n loc tag args bs vs.
     bvi_to_cb_aux n loc tag args = SOME (bs,INL vs) ⇒
     bs = args ∧
     ∀env.
       n ≤ LENGTH env ⇒
       ∃v.
         ∀(s:('c,'ffi) bviSem$state).
           evaluate (args,env,s) = (Rval v,s) ∧
           evaluate (MAP (λn. Var n) vs,v,s) = (Rval v,s)) -/
theorem evaluate_bvi_to_cb_aux_inl_lemma : ∀ {κ φ : Type}, (∀ (n loc tag : Nat) (exp : bvi.exp)
    (bs : List bvi.exp) (vs : List Nat),
    bvi_tmc.bvi_to_cb_aux_sing n loc tag exp = some (bs, Sum.inl vs) →
      bs = [exp] ∧
        ∀ (env : List bvlSem.v),
          n ≤ env.length →
            ∃ v,
              ∀ (s : bviSem.state κ φ),
                bviSem.evaluate ([exp], env, s) = (semanticPrimitives.Rval v, s) ∧
                  bviSem.evaluate (List.map (fun n => bvi.Var n) vs, v, s) = (semanticPrimitives.Rval v, s)) ∧
  ∀ (n loc tag : Nat) (args bs : List bvi.exp) (vs : List Nat),
    bvi_tmc.bvi_to_cb_aux n loc tag args = some (bs, Sum.inl vs) →
      bs = args ∧
        ∀ (env : List bvlSem.v),
          n ≤ env.length →
            ∃ v,
              ∀ (s : bviSem.state κ φ),
                bviSem.evaluate (args, env, s) = (semanticPrimitives.Rval v, s) ∧
                  bviSem.evaluate (List.map (fun n => bvi.Var n) vs, v, s) = (semanticPrimitives.Rval v, s) := by
  intro κ φ
  constructor
  · intro n loc tag exp bs vs h
    obtain ⟨rfl, rfl, hp⟩ := _root_.Aux.M11PartE.extract_inl n loc tag exp bs vs h
    refine ⟨rfl, fun env hn => ?_⟩
    simpa only [bvi_tmc.bind] using
      _root_.Aux.M11PartE.pure_bind_eval (κ := κ) (φ := φ) n [exp] ⟨hp, trivial⟩ env hn
  · intro n loc tag args bs vs h
    obtain ⟨rfl, rfl, hp⟩ := _root_.Aux.M11PartE.extracts_inl n loc tag args bs vs h
    exact ⟨rfl, _root_.Aux.M11PartE.pure_bind_eval n _ hp⟩

/- HOL4: ∀n loc tag args bs vs.
    bvi_to_cb_aux n loc tag args = SOME (bs,INL vs) ⇒
    bs = args ∧
    ∀env. n ≤ LENGTH env ⇒ ∃v. ∀s. evaluate (args,env,s) = (Rval v,s) ∧ evaluate (MAP (λn. Var n) vs,v,s) = (Rval v,s) -/
theorem evaluate_bvi_to_cb_aux_inl : ∀ {κ φ : Type} (n loc tag : Nat) (args bs : List bvi.exp)
  (vs : List Nat),
  bvi_tmc.bvi_to_cb_aux n loc tag args = some (bs, Sum.inl vs) →
    bs = args ∧
      ∀ (env : List bvlSem.v),
        n ≤ env.length →
          ∃ v,
            ∀ (s : bviSem.state κ φ),
              bviSem.evaluate (args, env, s) = (semanticPrimitives.Rval v, s) ∧
                bviSem.evaluate (List.map (fun n => bvi.Var n) vs, v, s) = (semanticPrimitives.Rval v, s) := by
  exact evaluate_bvi_to_cb_aux_inl_lemma.2

/- HOL4: (∀n loc tag exp env s t r bs cb.
     bvi_to_cb_aux_sing n loc tag exp = SOME (bs,INR cb) ∧
     evaluate ([Op (BlockOp (Cons tag)) [exp]],env,
               (s:('c,'ffi) bviSem$state)) = (r,t) ∧
     n ≤ LENGTH env ⇒
     ∃as u.
       evaluate (bs,env,s) = (as,u) ∧
       (∀vs.
          as = Rval vs ⇒
          evaluate ([cb_to_bvi loc cb],vs,u) = (r,t) ∧
          ∀extras.
            evaluate ([cb_to_bvi loc cb],vs ++ extras,u) = (r,t)) ∧
       (∀e.
          as = Rerr e ⇒
          (as,u) = (r,t))) ∧
  (∀n loc tag args env s t r bs cb.
     bvi_to_cb_aux n loc tag args = SOME (bs,INR cb) ∧
     evaluate ([Op (BlockOp (Cons tag)) args],env,
               (s:('c,'ffi) bviSem$state)) = (r,t) ∧
     n ≤ LENGTH env ⇒
     ∃as u.
       evaluate (bs,env,s) = (as,u) ∧
       (∀vs.
          as = Rval vs ⇒
          evaluate ([cb_to_bvi loc cb],vs,u) = (r,t) ∧
          ∀extras.
            evaluate ([cb_to_bvi loc cb],vs ++ extras,u) = (r,t)) ∧
       (∀e.
          as = Rerr e ⇒
          (as,u) = (r,t))) -/
theorem evaluate_bvi_to_cb_aux_inr_lemma : ∀ {κ φ : Type}, (∀ (n loc tag : Nat) (exp : bvi.exp)
    (env : List bvlSem.v) (s t : bviSem.state κ φ) (r : bviSem.bvi_result) (bs : List bvi.exp)
    (cb : bvi_tmc.call_block),
    bvi_tmc.bvi_to_cb_aux_sing n loc tag exp = some (bs, Sum.inr cb) ∧
        bviSem.evaluate ([bvi.Op (closLang.BlockOp (closLang.Cons tag)) [exp]], env, s) = (r, t) ∧ n ≤ env.length →
      ∃ as u,
        bviSem.evaluate (bs, env, s) = (as, u) ∧
          (∀ (vs : List bvlSem.v),
              as = semanticPrimitives.Rval vs →
                bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], vs, u) = (r, t) ∧
                  ∀ (extras : List bvlSem.v), bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], vs ++ extras, u) = (r, t)) ∧
            ∀ (e : semanticPrimitives.error_result bviSem.exn_or_ret),
              as = semanticPrimitives.Rerr e → (as, u) = (r, t)) ∧
  ∀ (n loc tag : Nat) (args : List bvi.exp) (env : List bvlSem.v) (s t : bviSem.state κ φ)
    (r : bviSem.bvi_result) (bs : List bvi.exp) (cb : bvi_tmc.call_block),
    bvi_tmc.bvi_to_cb_aux n loc tag args = some (bs, Sum.inr cb) ∧
        bviSem.evaluate ([bvi.Op (closLang.BlockOp (closLang.Cons tag)) args], env, s) = (r, t) ∧ n ≤ env.length →
      ∃ as u,
        bviSem.evaluate (bs, env, s) = (as, u) ∧
          (∀ (vs : List bvlSem.v),
              as = semanticPrimitives.Rval vs →
                bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], vs, u) = (r, t) ∧
                  ∀ (extras : List bvlSem.v), bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], vs ++ extras, u) = (r, t)) ∧
            ∀ (e : semanticPrimitives.error_result bviSem.exn_or_ret),
              as = semanticPrimitives.Rerr e → (as, u) = (r, t) := by
  intro κ φ
  constructor
  · rintro n loc tag exp env s t r bs cb ⟨hc, he, hn⟩
    exact _root_.Aux.M11PartE.extract_result n loc tag [exp] bs cb env s t r hc he hn
  · rintro n loc tag args env s t r bs cb ⟨hc, he, hn⟩
    exact _root_.Aux.M11PartE.extract_result n loc tag args bs cb env s t r hc he hn

/- HOL4: ∀n loc tag args env s t r bs cb.
    bvi_to_cb_aux n loc tag args = SOME (bs,INR cb) ∧ evaluate ([Op (BlockOp (Cons tag)) args],env,s) = (r,t) ∧
    n ≤ LENGTH env ⇒
    ∃as u.
      evaluate (bs,env,s) = (as,u) ∧
      (∀vs.
         as = Rval vs ⇒
         evaluate ([cb_to_bvi loc cb],vs,u) = (r,t) ∧ ∀extras. evaluate ([cb_to_bvi loc cb],vs ++ extras,u) = (r,t)) ∧
      ∀e. as = Rerr e ⇒ (as,u) = (r,t) -/
theorem evaluate_bvi_to_cb_aux_inr : ∀ {κ φ : Type} (n loc tag : Nat) (args : List bvi.exp)
  (env : List bvlSem.v) (s t : bviSem.state κ φ) (r : bviSem.bvi_result) (bs : List bvi.exp) (cb : bvi_tmc.call_block),
  bvi_tmc.bvi_to_cb_aux n loc tag args = some (bs, Sum.inr cb) ∧
      bviSem.evaluate ([bvi.Op (closLang.BlockOp (closLang.Cons tag)) args], env, s) = (r, t) ∧ n ≤ env.length →
    ∃ as u,
      bviSem.evaluate (bs, env, s) = (as, u) ∧
        (∀ (vs : List bvlSem.v),
            as = semanticPrimitives.Rval vs →
              bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], vs, u) = (r, t) ∧
                ∀ (extras : List bvlSem.v), bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], vs ++ extras, u) = (r, t)) ∧
          ∀ (e : semanticPrimitives.error_result bviSem.exn_or_ret),
            as = semanticPrimitives.Rerr e → (as, u) = (r, t) := by
  exact evaluate_bvi_to_cb_aux_inr_lemma.2

/- HOL4: ∀cb n loc x env s t r bs.
    evaluate ([x],env,s) = (r,t) ∧ bvi_to_cb n loc x = SOME (bs,cb) ∧ n ≤ LENGTH env ⇒
    evaluate ([Let bs (cb_to_bvi loc cb)],env,s) = (r,t) -/
theorem evaluate_bvi_to_cb : ∀ {κ φ : Type} (cb : bvi_tmc.call_block) (n loc : Nat) (x : bvi.exp)
  (env : List bvlSem.v) (s t : bviSem.state κ φ) (r : bviSem.bvi_result) (bs : List bvi.exp),
  bviSem.evaluate ([x], env, s) = (r, t) ∧ bvi_tmc.bvi_to_cb n loc x = some (bs, cb) ∧ n ≤ env.length →
    bviSem.evaluate ([bvi.Let bs (bvi_tmc.cb_to_bvi loc cb)], env, s) = (r, t) := by
  rintro κ φ cb n loc x env s t r bs ⟨he, hc, hn⟩
  cases x <;> simp only [bvi_to_cb] at hc
  all_goals try contradiction
  · rename_i ts dest args handler
    simp only [call_to_cb] at hc
    split at hc
    · next hp =>
      rcases hp with ⟨rfl, rfl⟩
      cases hc
      rw [bviSem.evaluate_def.2.2.2.2.1]
      rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1] at he
      simp only [reduceCtorEq, false_and, if_false] at he
      cases hx : bviSem.evaluate (bs, env, s) with
      | mk rx sx =>
        rw [hx] at he
        cases rx with
        | Rerr err => exact he
        | Rval vs =>
          have hl := bviProps.evaluate_IMP_LENGTH bs env vs s sx hx
          have hb := _root_.Aux.M11PartE.bind_values bs [] vs hl.symm
          simp only [List.nil_append, List.length_nil] at hb
          have hv := evaluate_vars_source _ vs sx hb.1
          rw [hb.2] at hv
          have hv' := evaluate_vars_expand_env _ vs sx vs env hv
          simp only [cb_to_bvi]
          rw [bviSem.evaluate_def.2.2.2.2.2.2.2.2.2.2.1, hv']
          simpa using he
    · contradiction
  · rename_i op args
    split at hc
    · contradiction
    · next tag hop =>
      have hop' : op = .BlockOp (.Cons tag) := by
        cases op <;> simp only [dest_Cons] at hop
        all_goals try contradiction
        rename_i bop
        cases bop <;> simp_all [dest_Cons]
      subst op
      split at hc
      · next bs' cb' hx =>
        cases hc
        obtain ⟨as, u, hb, hv, herr⟩ := evaluate_bvi_to_cb_aux_inr n loc tag args env s t r bs cb ⟨hx, he, hn⟩
        rw [bviSem.evaluate_def.2.2.2.2.1, hb]
        cases as with
        | Rval vs => simpa only [List.append_nil] using (hv vs rfl).2 env
        | Rerr err => exact herr err rfl
      · contradiction

/- HOL4: ∀xs n loc i j.
    find_call n loc xs i = SOME j ⇒
    i ≤ j ∧ j < i + LENGTH xs ∧
    ∀k. k < LENGTH xs ∧ k ≠ j − i ⇒ pure_exp n (EL k xs) -/
theorem find_call_SOME : ∀ (xs : List bvi.exp) (n loc i j : Nat),
  bvi_tmc.find_call n loc xs i = some j →
    i ≤ j ∧ j < i + xs.length ∧ ∀ (k : Nat), k < xs.length ∧ k ≠ j - i → bvi_tmc.pure_exp n (HOL.EL k xs) := by
  intro xs
  induction xs with
  | nil => simp [find_call]
  | cons x xs ih =>
    intro n loc i j h
    simp only [find_call] at h
    split at h
    · next hp =>
      obtain ⟨hij, hj, hk⟩ := ih n loc (i + 1) j h
      refine ⟨by omega, by simp; omega, ?_⟩
      rintro k ⟨hkl, hkn⟩
      cases k with
      | zero => exact hp
      | succ k =>
        exact hk k ⟨by simpa using hkl, by omega⟩
    · split at h
      · next hc =>
        cases h
        refine ⟨Nat.le_refl _, by simp, ?_⟩
        rintro k ⟨hk, hn⟩
        cases k with
        | zero => simp at hn
        | succ k =>
          have hl : k < xs.length := by simpa using hk
          rw [HOL.EL, HOL.TL, _root_.Aux.EL_eq k xs hl]
          exact hc.2 _ (List.getElem_mem hl)
      · contradiction

/- HOL4: ∀n loc x e.
    float_call n loc x = SOME e ⇒
    ∃xs b j op es us.
      x = Let xs b ∧ j < LENGTH xs ∧ (∀k. k < LENGTH xs ∧ k ≠ j ⇒ pure_exp n xs❲k❳) ∧
      inline (n + LENGTH xs) b = SOME (Op op es) ∧ pure_exp (n + LENGTH xs) (Op op es) ∧
      subst xs (Op op es) = SOME (e,us) ∧ ALL_DISTINCT us ∧ MEM j us -/
theorem float_call_SOME : ∀ (n loc : Nat) (x e : bvi.exp),
  bvi_tmc.float_call n loc x = some e →
    ∃ xs b j op es us,
      x = bvi.Let xs b ∧
        j < xs.length ∧
          (∀ (k : Nat), k < xs.length ∧ k ≠ j → bvi_tmc.pure_exp n (HOL.EL k xs)) ∧
            bvi_tmc.inline (n + xs.length) b = some (bvi.Op op es) ∧
              bvi_tmc.pure_exp (n + xs.length) (bvi.Op op es) ∧
                bvi_tmc.subst xs (bvi.Op op es) = some (e, us) ∧ HOL.ALL_DISTINCT us ∧ j ∈ us := by
  intro n loc x e h
  cases x <;> simp only [float_call] at h
  all_goals try contradiction
  rename_i xs b
  split at h
  · contradiction
  · next j hj =>
    split at h
    · next op es hi =>
      split at h
      · next hp =>
        split at h
        · next e' us hs =>
          split at h
          · next hd =>
            cases h
            have hf := find_call_SOME xs n loc 0 j hj
            refine ⟨xs, b, j, op, es, us, rfl, by simpa using hf.2.1, ?_, hi, hp, hs,
              (_root_.Aux.ALL_DISTINCT_iff us).mpr hd.1, hd.2⟩
            simpa using hf.2.2
          · contradiction
        · contradiction
      · contradiction
    · contradiction

/- HOL4: ∀xs op es e us. subst xs (Op op es) = SOME (e,us) ⇒ ∃es'. e = Op op es' -/
theorem subst_Op : ∀ (xs : List bvi.exp) (op : closLang.op) (es : List bvi.exp) (e : bvi.exp)
  (us : List Nat), bvi_tmc.subst xs (bvi.Op op es) = some (e, us) → ∃ es', e = bvi.Op op es' := by
  intro xs op es e us h
  simp only [bvi_tmc.subst] at h
  split at h <;> simp_all
  exact ⟨_, h.1.symm⟩

/- HOL4: (∀xs E e us.
     subst xs E = SOME (e,us) ⇒ EVERY (λi. i < LENGTH xs) us) ∧
  (∀xs Es es us.
     substs xs Es = SOME (es,us) ⇒ EVERY (λi. i < LENGTH xs) us) -/
theorem subst_uses_lt_lemma : (∀ (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat),
    bvi_tmc.subst xs E = some (e, us) → HOL.EVERY (fun i => i < xs.length) us) ∧
  ∀ (xs Es es : List bvi.exp) (us : List Nat),
    bvi_tmc.substs xs Es = some (es, us) → HOL.EVERY (fun i => i < xs.length) us := by
  exact ⟨_root_.Aux.M11PartE.subst_uses, _root_.Aux.M11PartE.substs_uses⟩

/- HOL4: (∀xs E e us n.
     subst xs E = SOME (e,us) ∧ pure_exp (n + LENGTH xs) E ∧
     (∀i. MEM i us ⇒ pure_exp n (EL i xs)) ⇒
     pure_exp n e) ∧
  (∀xs Es es us n.
     substs xs Es = SOME (es,us) ∧ pure_exps (n + LENGTH xs) Es ∧
     (∀i. MEM i us ⇒ pure_exp n (EL i xs)) ⇒
     pure_exps n es) -/
theorem subst_pure_fwd_lemma : (∀ (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat) (n : Nat),
    (bvi_tmc.subst xs E = some (e, us) ∧
        bvi_tmc.pure_exp (n + xs.length) E ∧ ∀ (i : Nat), i ∈ us → bvi_tmc.pure_exp n (HOL.EL i xs)) →
      bvi_tmc.pure_exp n e) ∧
  ∀ (xs Es es : List bvi.exp) (us : List Nat) (n : Nat),
    (bvi_tmc.substs xs Es = some (es, us) ∧
        bvi_tmc.pure_exps (n + xs.length) Es ∧ ∀ (i : Nat), i ∈ us → bvi_tmc.pure_exp n (HOL.EL i xs)) →
      bvi_tmc.pure_exps n es := by
  exact ⟨fun xs E e us n h => _root_.Aux.M11PartE.subst_pure xs E e us n h.1 h.2.1 h.2.2,
    fun xs Es es us n h => _root_.Aux.M11PartE.substs_pure xs Es es us n h.1 h.2.1 h.2.2⟩

/- HOL4: (∀xs E e us.
     subst xs E = SOME (e,us) ⇒
     exp_size e + LENGTH us ≤
     exp_size E + SUM (MAP (λi. exp_size (EL i xs)) us)) ∧
  (∀xs Es es us.
     substs xs Es = SOME (es,us) ⇒
     list_size exp_size es + LENGTH us ≤
     list_size exp_size Es + SUM (MAP (λi. exp_size (EL i xs)) us)) -/
theorem subst_size_lemma : (∀ (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat),
    bvi_tmc.subst xs E = some (e, us) →
      bvi.exp_size e + us.length ≤ bvi.exp_size E + List.foldl (fun z i => z + bvi.exp_size (HOL.EL i xs)) 0 us) ∧
  ∀ (xs Es es : List bvi.exp) (us : List Nat),
    bvi_tmc.substs xs Es = some (es, us) →
      HOL.list_size bvi.exp_size es + us.length ≤ HOL.list_size bvi.exp_size Es + List.foldl (fun z i => z + bvi.exp_size (HOL.EL i xs)) 0 us := by
  simp only [_root_.Aux.M11PartE.fold_sum, Nat.zero_add]
  exact ⟨_root_.Aux.M11PartE.subst_size, _root_.Aux.M11PartE.substs_size⟩

/- HOL4: ∀us xs (f:α -> num).
    ALL_DISTINCT us ∧ EVERY (λi. i < LENGTH xs) us ⇒
    SUM (MAP (λi. f (EL i xs)) us) ≤ SUM (MAP f xs) -/
theorem SUM_MAP_EL_distinct : ∀ {α : Type} [inst : Nonempty α] (us : List Nat) (xs : List α) (f : α → Nat),
  HOL.ALL_DISTINCT us ∧ HOL.EVERY (fun i => i < xs.length) us →
    List.foldl (fun z i => z + f (HOL.EL i xs)) 0 us ≤ List.foldl (fun z x => z + f x) 0 xs := by
  rintro α _ us xs f ⟨hd, hb⟩
  exact _root_.Aux.M11PartE.sum_indices us xs f hd hb

/- HOL4: ∀xs E e us.
    subst xs E = SOME (e,us) ∧ ALL_DISTINCT us ⇒
    exp_size e ≤ exp_size E + list_size exp_size xs -/
theorem subst_size_distinct : ∀ (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat),
  bvi_tmc.subst xs E = some (e, us) ∧ HOL.ALL_DISTINCT us →
    bvi.exp_size e ≤ bvi.exp_size E + HOL.list_size bvi.exp_size xs := by
  rintro xs E e us ⟨hs, hd⟩
  exact _root_.Aux.M11PartE.subst_distinct_size xs E e us hs hd

/- HOL4: ∀m b E. inline m b = SOME E ⇒ exp_size E ≤ exp_size b -/
theorem inline_size : ∀ (m : Nat) (b E : bvi.exp),
  bvi_tmc.inline m b = some E → bvi.exp_size E ≤ bvi.exp_size b := by
  exact _root_.Aux.M11PartE.inline_size

/- HOL4: ∀n loc x e. float_call n loc x = SOME e ⇒ exp_size e < exp_size x -/
theorem float_call_size : ∀ (n loc : Nat) (x e : bvi.exp),
  bvi_tmc.float_call n loc x = some e → bvi.exp_size e < bvi.exp_size x := by
  intro n loc x e h
  obtain ⟨xs, b, j, op, es, us, rfl, _, _, hi, _, hs, hd, _⟩ := float_call_SOME n loc x e h
  have hb := inline_size _ b (.Op op es) hi
  have he := subst_size_distinct xs (.Op op es) e us ⟨hs, hd⟩
  rw [_root_.Aux.M11PartE.size_let]
  omega

/- HOL4: (∀xs E e us.
     subst xs E = SOME (e,us) ∧ EVERY no_mutcons xs ∧ no_mutcons E ⇒
     no_mutcons e) ∧
  (∀xs Es es us.
     substs xs Es = SOME (es,us) ∧ EVERY no_mutcons xs ∧ EVERY no_mutcons Es ⇒
     EVERY no_mutcons es) -/
theorem subst_no_mutcons_lemma : (∀ (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat),
    bvi_tmc.subst xs E = some (e, us) ∧ HOL.EVERY bvi_tmcProof.no_mutcons xs ∧ bvi_tmcProof.no_mutcons E →
      bvi_tmcProof.no_mutcons e) ∧
  ∀ (xs Es es : List bvi.exp) (us : List Nat),
    bvi_tmc.substs xs Es = some (es, us) ∧ HOL.EVERY bvi_tmcProof.no_mutcons xs ∧ HOL.EVERY bvi_tmcProof.no_mutcons Es →
      HOL.EVERY bvi_tmcProof.no_mutcons es := by
  have ho : ∀ op es es', no_mutcons (.Op op es) →
      (∀ e ∈ es', no_mutcons e) → no_mutcons (.Op op es') := by
    intro op es es' h he
    cases h with
    | op_ _ _ hp _ => exact no_mutcons.op_ op es' hp he
  have hc : ∀ op es, no_mutcons (.Op op es) → ∀ e ∈ es, no_mutcons e := by
    intro op es h
    cases h with
    | op_ _ _ _ he => exact he
  have hev : ∀ es, HOL.EVERY no_mutcons es ↔ ∀ e ∈ es, no_mutcons e := by
    intro es
    induction es <;> simp_all [HOL.EVERY]
  constructor
  · rintro xs E e us ⟨hs, hx, he⟩
    exact _root_.Aux.M11PartE.subst_pred no_mutcons no_mutcons.var ho hc xs E e us
      ((hev xs).mp hx) he hs
  · rintro xs Es es us ⟨hs, hx, he⟩
    apply (hev es).mpr
    exact _root_.Aux.M11PartE.substs_pred no_mutcons no_mutcons.var ho hc xs Es es us
      ((hev xs).mp hx) ((hev Es).mp he) hs

/- HOL4: ∀m b E. inline m b = SOME E ∧ no_mutcons b ⇒ no_mutcons E -/
theorem inline_no_mutcons : ∀ (m : Nat) (b E : bvi.exp),
  bvi_tmc.inline m b = some E ∧ bvi_tmcProof.no_mutcons b → bvi_tmcProof.no_mutcons E := by
  rintro m b E ⟨h, hp⟩
  apply _root_.Aux.M11PartE.inline_pred no_mutcons no_mutcons.var _ _ _ m b E hp h
  · intro op es es' ho he
    cases ho with
    | op_ _ _ hop _ => exact no_mutcons.op_ op es' hop he
  · intro op es ho
    cases ho with
    | op_ _ _ _ he => exact he
  · intro es e hl
    cases hl with
    | let_ _ _ hxs he => exact ⟨hxs, he⟩

/- HOL4: ∀n loc x e. float_call n loc x = SOME e ∧ no_mutcons x ⇒ no_mutcons e -/
theorem float_call_no_mutcons : ∀ (n loc : Nat) (x e : bvi.exp),
  bvi_tmc.float_call n loc x = some e ∧ bvi_tmcProof.no_mutcons x → bvi_tmcProof.no_mutcons e := by
  rintro n loc x e ⟨h, hx⟩
  obtain ⟨xs, b, j, op, es, us, rfl, _, _, hi, _, hs, _, _⟩ := float_call_SOME n loc x e h
  cases hx with
  | let_ _ _ hxs hb =>
    apply subst_no_mutcons_lemma.1 xs (.Op op es) e us
    refine ⟨hs, ?_, inline_no_mutcons _ _ _ ⟨hi, hb⟩⟩
    have hev : ∀ ys : List bvi.exp, (∀ x ∈ ys, no_mutcons x) → HOL.EVERY no_mutcons ys := by
      intro ys hy
      induction ys with
      | nil => trivial
      | cons y ys ih => exact ⟨hy y (by simp), ih (fun z hz => hy z (by simp [hz]))⟩
    exact hev xs hxs

/- HOL4: ∀n xs. pure_exps n xs ⇔ EVERY (pure_exp n) xs -/
theorem pure_exps_EVERY : ∀ (n : Nat) (xs : List bvi.exp),
  bvi_tmc.pure_exps n xs ↔ HOL.EVERY (bvi_tmc.pure_exp n) xs := by
  intro n xs
  induction xs <;> simp_all [pure_exps, HOL.EVERY]

/- HOL4: ∀xs n env (s:('c,'ffi) bviSem$state) vs s1 i.
    evaluate (xs,env,s) = (Rval vs,s1) ∧ i < LENGTH xs ∧
    pure_exp n (EL i xs) ∧ n ≤ LENGTH env ⇒
    ∀(t:('c,'ffi) bviSem$state).
      evaluate ([EL i xs],env,t) = (Rval [EL i vs],t) -/
theorem evaluate_EL_pure : ∀ {κ φ : Type} (xs : List bvi.exp) (n : Nat) (env : List bvlSem.v)
  (s : bviSem.state κ φ) (vs : List bvlSem.v) (s1 : bviSem.state κ φ) (i : Nat),
  bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rval vs, s1) ∧
      i < xs.length ∧ bvi_tmc.pure_exp n (HOL.EL i xs) ∧ n ≤ env.length →
    ∀ (t : bviSem.state κ φ), bviSem.evaluate ([HOL.EL i xs], env, t) = (semanticPrimitives.Rval [HOL.EL i vs], t) := by
  rintro κ φ xs n env s vs s1 i ⟨he, hi, hp, hn⟩
  exact _root_.Aux.M11PartE.eval_index xs n env s vs s1 i he hi hp hn

/- HOL4: ∀xs j n env (s:('c,'ffi) bviSem$state).
    j < LENGTH xs ∧
    (∀k. k < LENGTH xs ∧ k ≠ j ⇒ pure_exp n (EL k xs)) ∧
    n ≤ LENGTH env ⇒
    evaluate ([EL j xs],env,s) =
    case evaluate (xs,env,s) of
    | (Rval vs,s1) => (Rval [EL j vs],s1)
    | (Rerr err,s1) => (Rerr err,s1) -/
theorem evaluate_bindings_except : ∀ {κ φ : Type} (xs : List bvi.exp) (j n : Nat) (env : List bvlSem.v)
  (s : bviSem.state κ φ),
  j < xs.length ∧ (∀ (k : Nat), k < xs.length ∧ k ≠ j → bvi_tmc.pure_exp n (HOL.EL k xs)) ∧ n ≤ env.length →
    bviSem.evaluate ([HOL.EL j xs], env, s) =
      match bviSem.evaluate (xs, env, s) with
      | (r, s1) =>
        match r with
        | semanticPrimitives.Rval vs => (semanticPrimitives.Rval [HOL.EL j vs], s1)
        | semanticPrimitives.Rerr err => (semanticPrimitives.Rerr err, s1) := by
  rintro κ φ xs j n env s ⟨hj, hp, hn⟩
  have he := _root_.Aux.M11PartE.eval_except xs j n env s hj hp hn
  cases hh : bviSem.evaluate (xs, env, s) with
  | mk r t => cases r <;> simpa only [hh] using he

/- HOL4: (∀xs E e us n env (s:('c,'ffi) bviSem$state) vs s1.
     subst xs E = SOME (e,us) ∧
     (∀i. MEM i us ⇒ pure_exp n (EL i xs)) ∧
     evaluate (xs,env,s) = (Rval vs,s1) ∧ n ≤ LENGTH env ⇒
     ∀(t:('c,'ffi) bviSem$state).
       evaluate ([e],env,t) = evaluate ([E],vs ++ env,t)) ∧
  (∀xs Es es us n env (s:('c,'ffi) bviSem$state) vs s1.
     substs xs Es = SOME (es,us) ∧
     (∀i. MEM i us ⇒ pure_exp n (EL i xs)) ∧
     evaluate (xs,env,s) = (Rval vs,s1) ∧ n ≤ LENGTH env ⇒
     ∀(t:('c,'ffi) bviSem$state).
       evaluate (es,env,t) = evaluate (Es,vs ++ env,t)) -/
theorem evaluate_subst_0_lemma : ∀ {κ φ : Type}, (∀ (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (n : Nat) (env : List bvlSem.v) (s : bviSem.state κ φ) (vs : List bvlSem.v) (s1 : bviSem.state κ φ),
    bvi_tmc.subst xs E = some (e, us) ∧
        (∀ (i : Nat), i ∈ us → bvi_tmc.pure_exp n (HOL.EL i xs)) ∧
          bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rval vs, s1) ∧ n ≤ env.length →
      ∀ (t : bviSem.state κ φ), bviSem.evaluate ([e], env, t) = bviSem.evaluate ([E], vs ++ env, t)) ∧
  ∀ (xs Es es : List bvi.exp) (us : List Nat) (n : Nat) (env : List bvlSem.v) (s : bviSem.state κ φ)
    (vs : List bvlSem.v) (s1 : bviSem.state κ φ),
    bvi_tmc.substs xs Es = some (es, us) ∧
        (∀ (i : Nat), i ∈ us → bvi_tmc.pure_exp n (HOL.EL i xs)) ∧
          bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rval vs, s1) ∧ n ≤ env.length →
      ∀ (t : bviSem.state κ φ), bviSem.evaluate (es, env, t) = bviSem.evaluate (Es, vs ++ env, t) := by
  intro κ φ
  exact ⟨fun xs E e us n env s vs s1 h =>
      _root_.Aux.M11PartE.subst_eval xs E e us n env s vs s1 h.1 h.2.1 h.2.2.1 h.2.2.2,
    fun xs Es es us n env s vs s1 h =>
      _root_.Aux.M11PartE.substs_eval xs Es es us n env s vs s1 h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/- HOL4: (∀xs E e us j n env (s:('c,'ffi) bviSem$state) s1.
     subst xs E = SOME (e,us) ∧ ALL_DISTINCT us ∧ MEM j us ∧
     (∀k. k < LENGTH xs ∧ k ≠ j ⇒ pure_exp n (EL k xs)) ∧
     pure_exp (n + LENGTH xs) E ∧ n ≤ LENGTH env ⇒
     (∀vs. evaluate (xs,env,s) = (Rval vs,s1) ⇒
           evaluate ([e],env,s) = evaluate ([E],vs ++ env,s1)) ∧
     (∀err. evaluate (xs,env,s) = (Rerr err,s1) ⇒
            evaluate ([e],env,s) = (Rerr err,s1))) ∧
  (∀xs Es es us j n env (s:('c,'ffi) bviSem$state) s1.
     substs xs Es = SOME (es,us) ∧ ALL_DISTINCT us ∧ MEM j us ∧
     (∀k. k < LENGTH xs ∧ k ≠ j ⇒ pure_exp n (EL k xs)) ∧
     pure_exps (n + LENGTH xs) Es ∧ n ≤ LENGTH env ⇒
     (∀vs. evaluate (xs,env,s) = (Rval vs,s1) ⇒
           evaluate (es,env,s) = evaluate (Es,vs ++ env,s1)) ∧
     (∀err. evaluate (xs,env,s) = (Rerr err,s1) ⇒
            evaluate (es,env,s) = (Rerr err,s1))) -/
theorem evaluate_subst_1_lemma : ∀ {κ φ : Type}, (∀ (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat)
    (j n : Nat) (env : List bvlSem.v) (s s1 : bviSem.state κ φ),
    bvi_tmc.subst xs E = some (e, us) ∧
        HOL.ALL_DISTINCT us ∧
          j ∈ us ∧
            (∀ (k : Nat), k < xs.length ∧ k ≠ j → bvi_tmc.pure_exp n (HOL.EL k xs)) ∧
              bvi_tmc.pure_exp (n + xs.length) E ∧ n ≤ env.length →
      (∀ (vs : List bvlSem.v),
          bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rval vs, s1) →
            bviSem.evaluate ([e], env, s) = bviSem.evaluate ([E], vs ++ env, s1)) ∧
        ∀ (err : semanticPrimitives.error_result bviSem.exn_or_ret),
          bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rerr err, s1) →
            bviSem.evaluate ([e], env, s) = (semanticPrimitives.Rerr err, s1)) ∧
  ∀ (xs Es es : List bvi.exp) (us : List Nat) (j n : Nat) (env : List bvlSem.v) (s s1 : bviSem.state κ φ),
    bvi_tmc.substs xs Es = some (es, us) ∧
        HOL.ALL_DISTINCT us ∧
          j ∈ us ∧
            (∀ (k : Nat), k < xs.length ∧ k ≠ j → bvi_tmc.pure_exp n (HOL.EL k xs)) ∧
              bvi_tmc.pure_exps (n + xs.length) Es ∧ n ≤ env.length →
      (∀ (vs : List bvlSem.v),
          bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rval vs, s1) →
            bviSem.evaluate (es, env, s) = bviSem.evaluate (Es, vs ++ env, s1)) ∧
        ∀ (err : semanticPrimitives.error_result bviSem.exn_or_ret),
          bviSem.evaluate (xs, env, s) = (semanticPrimitives.Rerr err, s1) →
            bviSem.evaluate (es, env, s) = (semanticPrimitives.Rerr err, s1) := by
  intro κ φ
  constructor
  · rintro xs E e us j n env s s1 ⟨hs, hd, hj, hp, hE, hn⟩
    have hh := _root_.Aux.M11PartE.subst_effect xs E e us j n env s s1
    have hd' := (_root_.Aux.ALL_DISTINCT_iff us).mp hd
    exact ⟨fun vs he => hh (.Rval vs) hs hd' hj hp hE hn he,
      fun err he => hh (.Rerr err) hs hd' hj hp hE hn he⟩
  · rintro xs Es es us j n env s s1 ⟨hs, hd, hj, hp, hE, hn⟩
    have hh := _root_.Aux.M11PartE.substs_effect xs Es es us j n env s s1
    have hd' := (_root_.Aux.ALL_DISTINCT_iff us).mp hd
    exact ⟨fun vs he => hh (.Rval vs) hs hd' hj hp hE hn he,
      fun err he => hh (.Rerr err) hs hd' hj hp hE hn he⟩


/- HOL4: ∀m b E env (s:('c,'ffi) bviSem$state).
    inline m b = SOME E ∧ m ≤ LENGTH env ⇒
    evaluate ([b],env,s) = evaluate ([E],env,s) -/
theorem evaluate_inline : ∀ {κ φ : Type} (m : Nat) (b E : bvi.exp) (env : List bvlSem.v)
  (s : bviSem.state κ φ),
  bvi_tmc.inline m b = some E ∧ m ≤ env.length → bviSem.evaluate ([b], env, s) = bviSem.evaluate ([E], env, s) := by
  rintro κ φ m b E env s ⟨h, hn⟩
  exact _root_.Aux.M11PartE.inline_eval m b E env h hn s

/- HOL4: ∀n loc x e env s. float_call n loc x = SOME e ∧ n ≤ LENGTH env ⇒ evaluate ([x],env,s) = evaluate ([e],env,s) -/
theorem evaluate_float_call : ∀ {κ φ : Type} (n loc : Nat) (x e : bvi.exp) (env : List bvlSem.v)
  (s : bviSem.state κ φ),
  bvi_tmc.float_call n loc x = some e ∧ n ≤ env.length →
    bviSem.evaluate ([x], env, s) = bviSem.evaluate ([e], env, s) := by
  rintro κ φ n loc x e env s ⟨hf, hn⟩
  obtain ⟨xs, b, j, op, es, us, rfl, hj, hp, hi, hpe, hs, hd, hu⟩ := float_call_SOME n loc x e hf
  have hh := evaluate_subst_1_lemma.1 xs (.Op op es) e us j n env s
  rw [bviSem.evaluate_def.2.2.2.2.1]
  cases hx : bviSem.evaluate (xs, env, s) with
  | mk r t =>
    have hh' := hh t ⟨hs, hd, hu, hp, hpe, hn⟩
    cases r with
    | Rval vs =>
      have hl := bviProps.evaluate_IMP_LENGTH xs env vs s t hx
      have hb := evaluate_inline (n + xs.length) b (.Op op es) (vs ++ env) t
        ⟨hi, by simp; omega⟩
      exact hb.trans (hh'.1 vs hx).symm
    | Rerr err => exact (hh'.2 err hx).symm

/- HOL4: ∀n loc x e loc_opt p i.
    float_call n loc x = SOME e ⇒
    rewrite_wrapper loc loc_opt n x = rewrite_wrapper loc loc_opt n e ∧
    rewrite_worker loc loc_opt p i n x = rewrite_worker loc loc_opt p i n e -/
theorem float_call_rewrite : ∀ (n loc : Nat) (x e : bvi.exp) (loc_opt p i : Nat),
  bvi_tmc.float_call n loc x = some e →
    bvi_tmc.rewrite_wrapper loc loc_opt n x = bvi_tmc.rewrite_wrapper loc loc_opt n e ∧
      bvi_tmc.rewrite_worker loc loc_opt p i n x = bvi_tmc.rewrite_worker loc loc_opt p i n e := by
  intro n loc x e loc_opt p i h
  obtain ⟨xs, b, j, op, es, us, rfl, _, _, _, _, hs, _, _⟩ := float_call_SOME n loc x e h
  obtain ⟨es', rfl⟩ := subst_Op xs op es e us hs
  simp only [rewrite_wrapper, rewrite_worker, h]
  trivial

/- HOL4: WF (measure I LEX measure I) -/
theorem WF_I_I : WellFounded (fun a b : Nat × Nat => a.fst < b.fst ∨ a.fst = b.fst ∧ a.snd < b.snd) := by
  constructor
  rintro ⟨a, b⟩
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    induction b using Nat.strongRecOn with
    | ind b jh =>
      constructor
      rintro ⟨c, d⟩ (hc | ⟨hc, hd⟩)
      · exact ih c hc d
      · dsimp at hc hd
        subst c
        exact jh d hd

/- HOL4: ∀n xs s env1 r t opt f s' env2 loc.
    evaluate (xs,env1,s) = (r,t) ∧ n = (s.clock,list_size exp_size xs) ∧ env_rel opt f env1 env2 ∧ EVERY no_mutcons xs ∧
    state_rel f s s' ∧ (opt ⇒ LENGTH xs = 1) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
    ∃t' f' r'.
      evaluate (xs,env2,s') = (r',t') ∧ result_rel (LIST_REL (v_rel f')) (eor_rel f') r r' ∧ state_rel f' t t' ∧
      f ⊑ f' ∧ only_fresh f f' s'.refs ∧ holes_unchanged_except f s'.refs t'.refs ∅ ∧
      holes_still_not_finalised f s'.refs t'.refs ∧
      ∀loc_opt.
        optimised_code loc loc_opt s.code s'.code ⇒
        (∀wrap.
           LENGTH xs = 1 ∧ rewrite_wrapper loc loc_opt (LENGTH env1) (HD xs) = SOME wrap ⇒
           ∃t_wrap f_wrap r_wrap.
             evaluate ([wrap],env2,s') = (r_wrap,t_wrap) ∧
             result_rel (LIST_REL (v_rel f_wrap)) (eor_rel f_wrap) r r_wrap ∧ state_rel f_wrap t t_wrap ∧ f ⊑ f_wrap ∧
             only_fresh f f_wrap s'.refs ∧ holes_unchanged_except f s'.refs t_wrap.refs ∅ ∧
             holes_still_not_finalised f s'.refs t_wrap.refs) ∧
        (opt ⇒
         ∀i j hole_ptr work.
           i = LENGTH env1 ∧ j = LENGTH env1 + 1 ∧ (∃c. hole_has_val f env1 env2 s'.refs c) ∧
           hole_not_finalised s'.refs hole_ptr ∧ rewrite_worker loc loc_opt i j (LENGTH env1) (HD xs) = work ∧
           env2❲i❳ = RefPtr F hole_ptr ⇒
           ∃r_work f_work t_work.
             evaluate ([work],env2,s') = (r_work,t_work) ∧ opt_res_rel f_work r r_work ∧ state_rel f_work t t_work ∧
             f ⊑ f_work ∧ only_fresh f f_work s'.refs ∧ holes_unchanged_except f s'.refs t_work.refs {hole_ptr} ∧
             holes_still_not_finalised f s'.refs t_work.refs ∧
             ∀res_v.
               r = Rval [res_v] ⇒
               ∃res_v'.
                 mb_rel f_work s'.refs (t_work.refs \\ hole_ptr) res_v res_v' ∧
                 hole_has_val f env1 env2 t_work.refs res_v') -/
theorem evaluate_rewrite_tmc : ∀ {κ φ : Type} (n : Nat × Nat) (xs : List bvi.exp)
  (s : bviSem.state (Nat × κ) φ) (env1 : List bvlSem.v) (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ)
  (opt : Prop) (f : HOL.fmap Nat Nat) (s' : bviSem.state κ φ) (env2 : List bvlSem.v) (loc : Nat),
  bviSem.evaluate (xs, env1, s) = (r, t) ∧
      n = (s.clock, HOL.list_size sizeOf xs) ∧
        bvi_tmcProof.env_rel opt f env1 env2 ∧
          HOL.EVERY bvi_tmcProof.no_mutcons xs ∧
            bvi_tmcProof.state_rel f s s' ∧
              (opt → xs.length = 1) ∧
                r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
    bvi_tmcProof.hypothesis xs s (s.clock + 1) := by
  rintro κ φ n xs s env1 r t opt f s' env2 loc -
  have F : _root_.Aux.M11PartE.Facts ⟨v_rel, ref_rel, no_mutcons, mb_rel⟩ := by
    refine
      { V_sub := fun f v w f' h hs => v_rel_submap f v w f' ⟨h, hs⟩
        V_block := ?_, V_nil := ?_, V_code := ?_, V_ref := ?_, V_ref' := ?_, R_cases := ?_, N_if := ?_
        N_let := ?_, N_raise := ?_, N_tick := ?_, N_call := ?_, N_letcall := ?_, N_return := ?_, N_op := ?_
        N_float := fun n loc x e h hx => float_call_no_mutcons n loc x e ⟨h, hx⟩
        M_base := ?_, M_cons := ?_
        M_del := fun f ro refs v1 v2 ptr tag left ptr' right h => mb_rel_del f ro refs v1 v2 ptr tag left ptr' right h
        M_old := ?_, M_cases := ?_ }
    · intro f n xs ys h
      apply v_rel.Block
      induction xs generalizing ys with
      | nil => cases ys with
        | nil => exact .Nil
        | cons _ _ => simp [HOL.LIST_REL] at h
      | cons x xs ih => cases ys with
        | nil => simp [HOL.LIST_REL] at h
        | cons y ys => exact .Cons _ _ _ _ h.1 (ih ys h.2)
    · intro f n w h
      cases h with
      | Block _ _ _ hl => cases hl; rfl
    · intro f n w h
      cases h; rfl
    · intro f b n w h
      cases h with
      | RefPtr _ _ m hl => exact ⟨m, rfl, hl⟩
    · intro f b m v h
      cases h with
      | RefPtr _ n _ hl => exact ⟨n, rfl⟩
    · intro f a b h
      cases h with
      | ByteArray p bs => exact Or.inr (Or.inl ⟨p, bs, rfl, rfl⟩)
      | ValueArray xs ys _ => exact Or.inr (Or.inr ⟨xs, ys, rfl, rfl⟩)
      | Thunk tm x y hv => exact Or.inl ⟨tm, x, y, rfl, rfl, hv⟩
    · intro a b c h; cases h with | if_ _ _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
    · intro xs e h; cases h with | let_ _ _ h1 h2 => exact ⟨h1, h2⟩
    · intro e h; cases h with | raise_ _ h1 => exact h1
    · intro e h; cases h with | tick_ _ h1 => exact h1
    · intro n d xs hd h; cases h with | call_ _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
    · intro a b d xs e h; cases h with | letcall_ _ _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
    · intro xs h; cases h with | return_ _ h1 => exact h1
    · intro op xs h; cases h with | op_ _ _ h1 h2 => exact ⟨h1, h2⟩
    · intro f ro refs x y h
      refine .base refs x y ?_ h
      cases h <;> exact fun h => h
    · rintro ro refs ptr f tag left left' v v' right right' ⟨h1, h2, h3, h4, h5, h6⟩
      exact .block refs tag _ ptr False tag left' v' right' left right v (fun h => h) h5 h6 h4 rfl rfl h2 h1 h3
    · intro f r2 r3 v1 v2 r1 h hs
      induction h generalizing r1 with
      | base refs x y hn hv => exact .base refs x y hn hv
      | block refs tag xs ptr b tag' left' child' right' left right child hb hf hp hl ht hx hleft hc hright ih =>
        exact .block refs tag xs ptr b tag' left' child' right' left right child
          hb hf (fun hi => hp (hs ptr hi)) hl ht hx hleft (ih r1 hs) hright
    · intro f ro refs x y h
      cases h with
      | base _ _ _ _ hv => exact Or.inl hv
      | block _ tag xs ptr b tag' left' child' right' left right child hb hf hp hl ht hx hleft hc hright =>
        have hbf : b = False := eq_false hb
        subst hbf ht hx
        exact Or.inr ⟨tag, ptr, left', child', right', left, right, child, rfl, hf, hp, hl, rfl, hleft, hc, hright⟩
  have A : _root_.Aux.M11PartE.AppFacts ⟨v_rel, ref_rel, no_mutcons, mb_rel⟩ κ φ :=
    ⟨fun f op vs vs' s s' t v h hn hv hs => do_app_op_rel f op vs vs' s s' t v ⟨h, hn, hv, hs⟩,
      fun i vs vs' u u' f e h hs hv => do_app_op_err_rel i vs vs' u u' f e ⟨h, hs, hv⟩⟩
  have E : _root_.Aux.M11PartE.EvalFacts κ φ :=
    { cb := fun cb n loc x env s t r bs h1 h2 h3 => evaluate_bvi_to_cb cb n loc x env s t r bs ⟨h1, h2, h3⟩
      fl := fun n loc x e env s h1 h2 => evaluate_float_call n loc x e env s ⟨h1, h2⟩
      fs := float_call_size
      frw := float_call_rewrite }
  exact _root_.Aux.M11PartE.hyp_sim F A E xs s (s.clock + 1)

/- HOL4: ∀vars opt f env1 env2.
    env_rel opt f env1 env2 ∧ wf_vars (LENGTH env1) vars ⇒
    LIST_REL (v_rel f) (MAP (λn. env1❲n❳) vars) (MAP (λn. env2❲n❳) vars) -/
theorem wf_vars_list_rel : ∀ (vars : List Nat) (opt : Prop) (f : HOL.fmap Nat Nat)
  (env1 env2 : List bvlSem.v),
  bvi_tmcProof.env_rel opt f env1 env2 ∧ bvi_tmc.wf_vars env1.length vars →
    HOL.LIST_REL (bvi_tmcProof.v_rel f) (List.map (fun n => HOL.EL n env1) vars)
      (List.map (fun n => HOL.EL n env2) vars) := by
  intro vars opt f env1 env2 h
  induction vars with
  | nil => trivial
  | cons i is ih =>
    simp only [List.map_cons, HOL.LIST_REL]
    refine ⟨?_, ih ⟨h.1, fun j hj => h.2 j (by simp [hj])⟩⟩
    obtain ⟨xs, ys, he, hr, _⟩ := h.1
    have hi := h.2 i (by simp)
    have hl := ((_root_.Aux.LIST_REL_iff _ _ _).mp hr).1
    rw [he, _root_.Aux.M11PartE.el_append_left xs ys i (by omega)]
    exact _root_.Aux.M11PartE.rel_el _ _ _ _ hr hi

/- HOL4: ∀vars opt f env1 env2.
    env_rel opt f env1 env2 ∧ wf_vars (LENGTH env1) vars ⇒ env_rel F f (MAP (λn. env1❲n❳) vars) (MAP (λn. env2❲n❳) vars) -/
theorem wf_vars_env_rel : ∀ (vars : List Nat) (opt : Prop) (f : HOL.fmap Nat Nat)
  (env1 env2 : List bvlSem.v),
  bvi_tmcProof.env_rel opt f env1 env2 ∧ bvi_tmc.wf_vars env1.length vars →
    bvi_tmcProof.env_rel False f (List.map (fun n => HOL.EL n env1) vars) (List.map (fun n => HOL.EL n env2) vars) := by
  intro vars opt f env1 env2 h
  exact list_rel_env_rel f _ _ (wf_vars_list_rel vars opt f env1 env2 h)

/- HOL4: ∀vars opt f env1 env2 ptr idx.
    env_rel opt f env1 env2 ∧ wf_vars (LENGTH env1) vars ∧ small_enough_int idx ⇒
    env_rel T f (MAP (λn. env1❲n❳) vars) (MAP (λn. env2❲n❳) vars ++ [RefPtr F ptr; Number idx]) -/
theorem wf_vars_env_rel_opt : ∀ (vars : List Nat) (opt : Prop) (f : HOL.fmap Nat Nat)
  (env1 env2 : List bvlSem.v) (ptr : Nat) (idx : Int),
  bvi_tmcProof.env_rel opt f env1 env2 ∧ bvi_tmc.wf_vars env1.length vars ∧ backend_common.small_enough_int idx →
    bvi_tmcProof.env_rel True f (List.map (fun n => HOL.EL n env1) vars)
      (List.map (fun n => HOL.EL n env2) vars ++ [bvlSem.RefPtr False ptr, bvlSem.Number idx]) := by
  rintro vars opt f env1 env2 ptr idx ⟨he, hw, hi⟩
  refine ⟨_, _, rfl, wf_vars_list_rel vars opt f env1 env2 ⟨he, hw⟩, ?_⟩
  intro _
  exact ⟨rfl, ptr, idx, rfl, rfl, hi⟩

/- HOL4: ∀ptr f s_refs t_refs. ptr ∉ FRANGE f ∧ state_ref_rel f s_refs t_refs ⇒ state_ref_rel f s_refs (t_refs \\ ptr) -/
theorem state_ref_rel_sub : ∀ (ptr : Nat) (f : HOL.fmap Nat Nat)
  (s_refs t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  ¬ptr ∈ HOL.FRANGE f ∧ bvi_tmcProof.state_ref_rel f s_refs t_refs →
    bvi_tmcProof.state_ref_rel f s_refs (HOL.fdomsub t_refs ptr) := by
  rintro ptr f s_refs t_refs ⟨hp, hd, hr⟩
  refine ⟨hd, ?_⟩
  intro i v hv
  obtain ⟨j, w, hj, hw, ht⟩ := hr i v hv
  refine ⟨j, w, hj, hw, ?_⟩
  have hn : j ≠ ptr := by
    intro he
    subst j
    exact hp (_root_.Aux.M11PartE.lookup_range f i ptr hj)
  rw [_root_.Aux.M11PartE.lookup_delete, if_neg hn]
  exact ht

/- HOL4: ∀f p ptr r1 r2 tag fin1 left child right fin2.
    holes_unchanged_except f (r1 \\ ptr) r2 ∅ ∧ FLOOKUP r1 ptr = SOME (MutBlock tag fin1 left child right) ∧
    ptr ∉ FRANGE f ⇒
    holes_unchanged_except f r1 r2⟨ptr ↦ MutBlock tag fin2 left child right⟩ ∅ -/
theorem holes_unchanged_except_finalised : ∀ {α β γ δ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (p : δ) (ptr : β) (r1 r2 : HOL.fmap β (bvlSem.ref γ)) (tag : Nat) (fin1 fin2 : Prop) (left right : List γ)
  (child : γ),
  bvi_tmcProof.holes_unchanged_except f (HOL.fdomsub r1 ptr) r2 HOL.EMPTY ∧
      HOL.FLOOKUP r1 ptr = some (bvlSem.MutBlock tag fin1 left child right) ∧ ¬ptr ∈ HOL.FRANGE f →
    bvi_tmcProof.holes_unchanged_except f r1 (HOL.FUPDATE r2 (ptr, bvlSem.MutBlock tag fin2 left child right))
      HOL.EMPTY := by
  rintro α β γ δ _ f p ptr r1 r2 tag fin1 fin2 left right child ⟨hu, hl, hp⟩
  intro i t fin l c r hi hr
  by_cases he : i = ptr
  · subst i
    rw [hl] at hr
    cases hr
    exact ⟨fin2, child, by simp [HOL.FLOOKUP, HOL.FUPDATE], fun _ => rfl⟩
  · have hr' : HOL.FLOOKUP (HOL.fdomsub r1 ptr) i = some (.MutBlock t fin l c r) := by
      rw [_root_.Aux.M11PartE.lookup_delete, if_neg he]
      exact hr
    obtain ⟨fin', c', hl', hc⟩ := hu i t fin l c r hi hr'
    refine ⟨fin', c', ?_, hc⟩
    simpa [HOL.FLOOKUP, HOL.FUPDATE, he] using hl'

/- HOL4: ptr ∉ FDOM refs ∧ holes_still_not_finalised f refs refs' ⇒ holes_still_not_finalised f refs (refs' \\ ptr) -/
theorem holes_still_not_finalised_sub : ∀ {α β γ : Type} [inst : Nonempty β] (ptr : β) (f : HOL.fmap α β)
  (refs refs' : HOL.fmap β (bvlSem.ref γ)),
  ¬ptr ∈ HOL.FDOM refs ∧ bvi_tmcProof.holes_still_not_finalised f refs refs' →
    bvi_tmcProof.holes_still_not_finalised f refs (HOL.fdomsub refs' ptr) := by
  rintro α β γ _ ptr f refs refs' ⟨hp, hh⟩ i hi hv
  have hn : i ≠ ptr := by
    intro he
    subst i
    obtain ⟨t, l, c, r, hl⟩ := hv
    exact hp (_root_.Aux.M11PartE.lookup_dom refs ptr _ hl)
  obtain ⟨t, l, c, r, hl⟩ := hh i hi hv
  refine ⟨t, l, c, r, ?_⟩
  rw [_root_.Aux.M11PartE.lookup_delete, if_neg hn]
  exact hl

/- HOL4: ∀f refs refs' ptr tag l c r.
    holes_still_not_finalised f refs refs' ∧ ptr ∉ FDOM refs ⇒
    holes_still_not_finalised f refs refs'⟨ptr ↦ MutBlock tag T l c r⟩ -/
theorem holes_still_not_finalised_non_dom : ∀ {α β γ : Type} [inst : Nonempty β] (f : HOL.fmap α β)
  (refs refs' : HOL.fmap β (bvlSem.ref γ)) (ptr : β) (tag : Nat) (l : List γ) (c : γ) (r : List γ),
  bvi_tmcProof.holes_still_not_finalised f refs refs' ∧ ¬ptr ∈ HOL.FDOM refs →
    bvi_tmcProof.holes_still_not_finalised f refs (HOL.FUPDATE refs' (ptr, bvlSem.MutBlock tag True l c r)) := by
  rintro α β γ _ f refs refs' ptr tag l c r ⟨hh, hp⟩ i hi hv
  have hn : i ≠ ptr := by
    intro he
    subst i
    obtain ⟨t, l, c, r, hl⟩ := hv
    exact hp (_root_.Aux.M11PartE.lookup_dom refs ptr _ hl)
  obtain ⟨t, l', c', r', hl⟩ := hh i hi hv
  refine ⟨t, l', c', r', ?_⟩
  simpa [HOL.FLOOKUP, HOL.FUPDATE, hn] using hl

/- HOL4: ∀v2 t_refs f f' u_refs v1 s_refs.
    state_ref_rel f' u_refs t_refs ∧ mb_rel f' s_refs t_refs v1 v2 ∧ holes_still_not_finalised f s_refs t_refs ⇒
    ∃v3 t_refs'.
      finalise_cons v2 t_refs = SOME (v3,t_refs') ∧ v_rel f' v1 v3 ∧ state_ref_rel f' u_refs t_refs' ∧
      holes_unchanged_except f' t_refs t_refs' ∅ ∧ holes_still_not_finalised f s_refs t_refs' -/
theorem evaluate_finalise_cons : ∀ (v2 : bvlSem.v) (t_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (f f' : HOL.fmap Nat Nat) (u_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (v1 : bvlSem.v)
  (s_refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  bvi_tmcProof.state_ref_rel f' u_refs t_refs ∧
      bvi_tmcProof.mb_rel f' s_refs t_refs v1 v2 ∧ bvi_tmcProof.holes_still_not_finalised f s_refs t_refs →
    ∃ v3 t_refs',
      bviSem.finalise_cons v2 t_refs = some (v3, t_refs') ∧
        bvi_tmcProof.v_rel f' v1 v3 ∧
          bvi_tmcProof.state_ref_rel f' u_refs t_refs' ∧
            bvi_tmcProof.holes_unchanged_except f' t_refs t_refs' HOL.EMPTY ∧
              bvi_tmcProof.holes_still_not_finalised f s_refs t_refs' := by
  rintro v2 t_refs f f' u_refs v1 s_refs ⟨hs, hm, hh⟩
  unfold bviSem.finalise_cons
  generalize he : HOL.FCARD t_refs + 1 = fuel
  have hb : HOL.FCARD t_refs < fuel := by omega
  clear he
  induction hm generalizing fuel with
  | base refs x y hn hv =>
    have hfin : bviSem.Aux.finaliseFuel fuel y refs = some (y, refs) := by
      cases fuel with
      | zero => omega
      | succ fuel =>
        cases hv with
        | Number => rfl
        | Word64 => rfl
        | Block => rfl
        | CodePtr => rfl
        | RefPtr b n m hl =>
          have hd : n ∈ HOL.FDOM u_refs := by
            rw [← hs.1]
            exact _root_.Aux.M11PartE.lookup_dom f' n m hl
          obtain ⟨w, hw⟩ := (_root_.Aux.FDOM_iff u_refs n).mp hd
          obtain ⟨j, w', hj, hr, ht⟩ := hs.2 n w hw
          have hjm : j = m := by rw [hl] at hj; exact Option.some.inj hj.symm
          subst j
          cases hr <;> simp [bviSem.Aux.finaliseFuel, ht]
    exact ⟨y, refs, hfin, hv, hs, fun _ _ _ _ _ _ _ hl =>
      ⟨_, _, hl, fun _ => rfl⟩, hh⟩
  | block refs tag xs ptr b tag' left' child' right' left right child hnb hpr hpo hl ht hx hleft hc hright ih =>
    have hdel := _root_.Aux.M11PartE.card_delete_lt refs ptr _ hl
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨v3, refs', hfin, hv, hs', hu, hh'⟩ := ih
        (state_ref_rel_sub ptr f' u_refs refs ⟨hpr, hs⟩)
        (holes_still_not_finalised_sub ptr f s_refs refs ⟨hpo, hh⟩)
        fuel (by omega)
      refine ⟨.Block tag' (left' ++ [v3] ++ right'),
        HOL.FUPDATE refs' (ptr, .MutBlock tag' True left' child' right'), ?_, ?_, ?_, ?_, ?_⟩
      · simp [bviSem.Aux.finaliseFuel, hl, hfin]
      · subst tag
        subst xs
        apply v_rel.Block
        have hadd : ∀ (a b : List bvlSem.v), HOL.LIST_REL (v_rel f') a b →
            ∀ c d, v_rel_list f' c d → v_rel_list f' (a ++ c) (b ++ d) := by
          intro a b hr
          induction a generalizing b with
          | nil => cases b <;> simp_all [HOL.LIST_REL]
          | cons a as ih =>
            cases b with
            | nil => simp [HOL.LIST_REL] at hr
            | cons b bs =>
              intro c d hd
              exact v_rel_list.Cons _ _ _ _ hr.1 (ih bs hr.2 c d hd)
        simpa only [List.append_nil, List.append_assoc, List.singleton_append] using
          hadd left left' hleft _ _
            (v_rel_list.Cons _ _ _ _ hv (hadd right right' hright [] [] v_rel_list.Nil))
      · refine ⟨hs'.1, ?_⟩
        intro i v hi
        obtain ⟨j, w, hj, hr, hjw⟩ := hs'.2 i v hi
        refine ⟨j, w, hj, hr, ?_⟩
        have hne : j ≠ ptr := by
          intro he
          subst j
          exact hpr (_root_.Aux.M11PartE.lookup_range f' i ptr hj)
        simpa [HOL.FLOOKUP, HOL.FUPDATE, hne] using hjw
      · exact holes_unchanged_except_finalised f' () ptr refs refs' tag' False True
          left' right' child' ⟨hu, hl, hpr⟩
      · exact holes_still_not_finalised_non_dom f s_refs refs' ptr tag' left' child' right' ⟨hh', hpo⟩

/- HOL4: ∀loc arity body1 md c1 c2.
    lookup loc c1 = SOME (arity,body1,md) ∧ code_rel c1 c2 ⇒
    no_mutcons body1 ∧
    ∃loc_opt body2.
      lookup loc c2 = SOME (arity,body2,md) ∧
      (body1 ≠ body2 ⇒ optimised_code loc loc_opt c1 c2 ∧ rewrite_wrapper loc loc_opt arity body1 = SOME body2) -/
theorem code_rel_cases : ∀ (loc arity : Nat) (body1 : bvi.exp) (md : backend_common.metadata)
  (c1 : HOL.spt (Nat × bvi.exp × backend_common.metadata)) (c2 : HOL.num_map (Nat × bvi.exp × backend_common.metadata)),
  sptree.lookup loc c1 = some (arity, body1, md) ∧ bvi_tmcProof.code_rel c1 c2 →
    bvi_tmcProof.no_mutcons body1 ∧
      ∃ loc_opt body2,
        sptree.lookup loc c2 = some (arity, body2, md) ∧
          (body1 ≠ body2 →
            bvi_tmcProof.optimised_code loc loc_opt c1 c2 ∧
              bvi_tmc.rewrite_wrapper loc loc_opt arity body1 = some body2) := by
  rintro loc arity body1 md c1 c2 ⟨hl, hc⟩
  obtain ⟨hn, n, hnone, hsome⟩ := hc loc arity body1 md hl
  refine ⟨hn, ?_⟩
  cases he : rewrite_wrapper loc n arity body1 with
  | none =>
    exact ⟨n, body1, hnone (by simp [compile_exp, he]), fun hn => (hn rfl).elim⟩
  | some wrap =>
    obtain ⟨hw, hk⟩ := hsome wrap (rewrite_worker loc n arity (arity + 1) arity body1)
      (by simp [compile_exp, he])
    refine ⟨n, wrap, hw, fun _ => ?_⟩
    exact ⟨⟨arity, body1, wrap, _, md, hl, hw, hk, he, rfl⟩, he⟩

/- HOL4: ∀v l. v::l = [v] ++ l -/
theorem cons_append : ∀ {α : Type} (v : α) (l : List α), v :: l = [v] ++ l := by
  intros
  rfl

/- HOL4: ∀left child right f.
    REVERSE (MAP f left ++ [child] ++ MAP f right) = MAP f (REVERSE right) ++ [child] ++ MAP f (REVERSE left) -/
theorem rw_block_args : ∀ {α β : Type} (left right : List α) (child : β) (f : α → β),
  (List.map f left ++ [child] ++ List.map f right).reverse =
    List.map f right.reverse ++ [child] ++ List.map f left.reverse := by
  intros
  simp [List.reverse_append, List.map_reverse, List.append_assoc]

/- HOL4: ∀n cb. shift_cb (SUC (SUC n)) cb = shift_cb (n + 2) cb -/
theorem shift_cb_suc : ∀ (n : Nat) (cb : bvi_tmc.call_block),
  bvi_tmc.shift_cb (n + 1 + 1) cb = bvi_tmc.shift_cb (n + 2) cb := by
  intros
  rfl

/- HOL4: ∀f r2 r3 v1 v2 r1. mb_rel f r2 r3 v1 v2 ∧ FDOM r1 ⊆ FDOM r2 ⇒ mb_rel f r1 r3 v1 v2 -/
theorem mb_rel_refs_old_subset : ∀ (f : HOL.fmap Nat Nat) (r2 r3 : HOL.fmap Nat (bvlSem.ref bvlSem.v))
  (v1 v2 : bvlSem.v) (r1 : HOL.fmap Nat (bvlSem.ref bvlSem.v)),
  bvi_tmcProof.mb_rel f r2 r3 v1 v2 ∧ HOL.SUBSET (HOL.FDOM r1) (HOL.FDOM r2) → bvi_tmcProof.mb_rel f r1 r3 v1 v2 := by
  rintro f r2 r3 v1 v2 r1 ⟨h, hs⟩
  induction h generalizing r1 with
  | base refs x y hn hv => exact Aux.mb_rel_aux.base refs x y hn hv
  | block refs tag xs ptr b tag' left' child' right' left right child hb hf hp hl ht hx hleft hc hright ih =>
    exact Aux.mb_rel_aux.block refs tag xs ptr b tag' left' child' right' left right child
      hb hf (fun hi => hp (hs ptr hi)) hl ht hx hleft (ih r1 hs) hright

/- HOL4: ∀cb loc f opt env env2 s s' t r clock.
    evaluate ([cb_to_bvi loc cb],env,s) = (r,t) ∧ wf_cb (LENGTH env) cb ∧ env_rel opt f env env2 ∧ state_rel f s s' ∧
    s.clock ≤ clock ∧ r ≠ Rerr (Rabort Rtype_error) ∧ (∀xs' s''. hypothesis xs' s'' clock) ⇒
    (∃r' t' f'.
       evaluate ([cb_to_bvi loc cb],env2,s') = (r',t') ∧ result_rel (LIST_REL (v_rel f')) (eor_rel f') r r' ∧
       state_rel f' t t' ∧ f ⊑ f' ∧ only_fresh f f' s'.refs ∧ holes_unchanged_except f s'.refs t'.refs ∅ ∧
       holes_still_not_finalised f s'.refs t'.refs) ∧
    ∀loc_opt.
      optimised_code loc loc_opt s.code s'.code ⇒
      (∀tag left child right.
         cb = CallBlock tag left child right ⇒
         ∃t_wrap f_wrap r_wrap.
           evaluate ([cb_to_bvi_wrapper tag left child right loc_opt],env2,s') = (r_wrap,t_wrap) ∧
           result_rel (LIST_REL (v_rel f_wrap)) (eor_rel f_wrap) r r_wrap ∧ state_rel f_wrap t t_wrap ∧ f ⊑ f_wrap ∧
           only_fresh f f_wrap s'.refs ∧ holes_unchanged_except f s'.refs t_wrap.refs ∅ ∧
           holes_still_not_finalised f s'.refs t_wrap.refs) ∧
      (∀refs extras ptr idx hole_ptr.
         state_ref_rel f s.refs refs ∧ (∃c. alloc_hole_has_val f refs extras ptr idx c) ∧ FDOM s'.refs ⊆ FDOM refs ∧
         extras❲ptr❳ = RefPtr F hole_ptr ⇒
         ∃r_aux t_aux f_aux.
           evaluate
             ([cb_to_bvi_worker_aux (shift_cb (LENGTH extras) cb) loc_opt ptr idx],extras ++ env2,s' with refs := refs) =
           (r_aux,t_aux) ∧ opt_res_rel f_aux r r_aux ∧ state_rel f_aux t t_aux ∧ f ⊑ f_aux ∧ only_fresh f f_aux refs ∧
           holes_unchanged_except f refs t_aux.refs {hole_ptr} ∧ holes_still_not_finalised f refs t_aux.refs ∧
           ∀res_v.
             r = Rval [res_v] ⇒
             ∃res_v'.
               mb_rel f_aux s'.refs (t_aux.refs \\ hole_ptr) res_v res_v' ∧
               alloc_hole_has_val f t_aux.refs extras ptr idx res_v') ∧
      (opt ⇒
       ∀ptr idx work hole_ptr.
         ptr = LENGTH env ∧ idx = LENGTH env + 1 ∧ (∃c. hole_has_val f env env2 s'.refs c) ∧
         hole_not_finalised s'.refs hole_ptr ∧ env2❲ptr❳ = RefPtr F hole_ptr ⇒
         ∃r_work f_work t_work.
           evaluate ([cb_to_bvi_worker cb loc_opt ptr idx],env2,s') = (r_work,t_work) ∧ opt_res_rel f_work r r_work ∧
           state_rel f_work t t_work ∧ f ⊑ f_work ∧ only_fresh f f_work s'.refs ∧
           holes_unchanged_except f s'.refs t_work.refs {hole_ptr} ∧ holes_still_not_finalised f s'.refs t_work.refs ∧
           ∀res_v.
             r = Rval [res_v] ⇒
             ∃res_v'.
               mb_rel f_work s'.refs (t_work.refs \\ hole_ptr) res_v res_v' ∧ hole_has_val f env env2 t_work.refs res_v') -/
theorem evaluate_cb : ∀ {κ φ : Type} (cb : bvi_tmc.call_block) (loc : Nat) (f : HOL.fmap Nat Nat)
  (opt : Prop) (env env2 : List bvlSem.v) (s : bviSem.state (Nat × κ) φ) (s' : bviSem.state κ φ)
  (t : bviSem.state (Nat × κ) φ) (r : bviSem.bvi_result) (clock : Nat),
  (bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], env, s) = (r, t) ∧
      bvi_tmc.wf_cb env.length cb ∧
        bvi_tmcProof.env_rel opt f env env2 ∧
          bvi_tmcProof.state_rel f s s' ∧
            s.clock ≤ clock ∧
              r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) ∧
                ∀ (xs' : List bvi.exp) (s'' : bviSem.state (Nat × κ) φ), bvi_tmcProof.hypothesis xs' s'' clock) →
    (∃ r' t' f',
        bviSem.evaluate ([bvi_tmc.cb_to_bvi loc cb], env2, s') = (r', t') ∧
          semanticPrimitivesProps.result_rel (HOL.LIST_REL (bvi_tmcProof.v_rel f')) (bvi_tmcProof.eor_rel f') r r' ∧
            bvi_tmcProof.state_rel f' t t' ∧
              HOL.SUBMAP f f' ∧
                bvi_tmcProof.only_fresh f f' s'.refs ∧
                  bvi_tmcProof.holes_unchanged_except f s'.refs t'.refs HOL.EMPTY ∧
                    bvi_tmcProof.holes_still_not_finalised f s'.refs t'.refs) ∧
      ∀ (loc_opt : Nat),
        bvi_tmcProof.optimised_code loc loc_opt s.code s'.code →
          (∀ (tag : Nat) (left : List Nat) (child : bvi_tmc.call_block) (right : List Nat),
              cb = bvi_tmc.CallBlock tag left child right →
                ∃ t_wrap f_wrap r_wrap,
                  bviSem.evaluate ([bvi_tmc.cb_to_bvi_wrapper tag left child right loc_opt], env2, s') =
                      (r_wrap, t_wrap) ∧
                    semanticPrimitivesProps.result_rel (HOL.LIST_REL (bvi_tmcProof.v_rel f_wrap))
                        (bvi_tmcProof.eor_rel f_wrap) r r_wrap ∧
                      bvi_tmcProof.state_rel f_wrap t t_wrap ∧
                        HOL.SUBMAP f f_wrap ∧
                          bvi_tmcProof.only_fresh f f_wrap s'.refs ∧
                            bvi_tmcProof.holes_unchanged_except f s'.refs t_wrap.refs HOL.EMPTY ∧
                              bvi_tmcProof.holes_still_not_finalised f s'.refs t_wrap.refs) ∧
            (∀ (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) (extras : List bvlSem.v) (ptr idx hole_ptr : Nat),
                bvi_tmcProof.state_ref_rel f s.refs refs ∧
                    (∃ c, bvi_tmcProof.alloc_hole_has_val f refs extras ptr idx c) ∧
                      HOL.SUBSET (HOL.FDOM s'.refs) (HOL.FDOM refs) ∧ HOL.EL ptr extras = bvlSem.RefPtr False hole_ptr →
                  ∃ r_aux t_aux f_aux,
                    bviSem.evaluate
                          ([bvi_tmc.cb_to_bvi_worker_aux (bvi_tmc.shift_cb extras.length cb) loc_opt ptr idx],
                            extras ++ env2,
                            { refs := refs, clock := s'.clock, arch_width := s'.arch_width, global := s'.global,
                              compile := s'.compile, compile_oracle := s'.compile_oracle, code := s'.code,
                              ffi := s'.ffi, ptr_eq_oracle := s'.ptr_eq_oracle }) =
                        (r_aux, t_aux) ∧
                      bvi_tmcProof.opt_res_rel f_aux r r_aux ∧
                        bvi_tmcProof.state_rel f_aux t t_aux ∧
                          HOL.SUBMAP f f_aux ∧
                            bvi_tmcProof.only_fresh f f_aux refs ∧
                              bvi_tmcProof.holes_unchanged_except f refs t_aux.refs (HOL.INSERT hole_ptr HOL.EMPTY) ∧
                                bvi_tmcProof.holes_still_not_finalised f refs t_aux.refs ∧
                                  ∀ (res_v : bvlSem.v),
                                    r = semanticPrimitives.Rval [res_v] →
                                      ∃ res_v',
                                        bvi_tmcProof.mb_rel f_aux s'.refs (HOL.fdomsub t_aux.refs hole_ptr) res_v
                                            res_v' ∧
                                          bvi_tmcProof.alloc_hole_has_val f t_aux.refs extras ptr idx res_v') ∧
              (opt →
                ∀ (ptr idx : Nat) (work : bvi.exp) (hole_ptr : Nat),
                  ptr = env.length ∧
                      idx = env.length + 1 ∧
                        (∃ c, bvi_tmcProof.hole_has_val f env env2 s'.refs c) ∧
                          bvi_tmcProof.hole_not_finalised s'.refs hole_ptr ∧
                            HOL.EL ptr env2 = bvlSem.RefPtr False hole_ptr →
                    ∃ r_work f_work t_work,
                      bviSem.evaluate ([bvi_tmc.cb_to_bvi_worker cb loc_opt ptr idx], env2, s') = (r_work, t_work) ∧
                        bvi_tmcProof.opt_res_rel f_work r r_work ∧
                          bvi_tmcProof.state_rel f_work t t_work ∧
                            HOL.SUBMAP f f_work ∧
                              bvi_tmcProof.only_fresh f f_work s'.refs ∧
                                bvi_tmcProof.holes_unchanged_except f s'.refs t_work.refs
                                    (HOL.INSERT hole_ptr HOL.EMPTY) ∧
                                  bvi_tmcProof.holes_still_not_finalised f s'.refs t_work.refs ∧
                                    ∀ (res_v : bvlSem.v),
                                      r = semanticPrimitives.Rval [res_v] →
                                        ∃ res_v',
                                          bvi_tmcProof.mb_rel f_work s'.refs (HOL.fdomsub t_work.refs hole_ptr) res_v
                                              res_v' ∧
                                            bvi_tmcProof.hole_has_val f env env2 t_work.refs res_v') := by
  rintro κ φ cb loc f opt env env2 s s' t r clock ⟨he, hw, hen, hs, hk, hr, hy⟩
  have F : _root_.Aux.M11PartE.Facts ⟨v_rel, ref_rel, no_mutcons, mb_rel⟩ := by
    refine
      { V_sub := fun f v w f' h hs => v_rel_submap f v w f' ⟨h, hs⟩
        V_block := ?_, V_nil := ?_, V_code := ?_, V_ref := ?_, V_ref' := ?_, R_cases := ?_, N_if := ?_
        N_let := ?_, N_raise := ?_, N_tick := ?_, N_call := ?_, N_letcall := ?_, N_return := ?_, N_op := ?_
        N_float := fun n loc x e h hx => float_call_no_mutcons n loc x e ⟨h, hx⟩
        M_base := ?_, M_cons := ?_
        M_del := fun f ro refs v1 v2 ptr tag left ptr' right h => mb_rel_del f ro refs v1 v2 ptr tag left ptr' right h
        M_old := ?_, M_cases := ?_ }
    · intro f n xs ys h
      apply v_rel.Block
      induction xs generalizing ys with
      | nil => cases ys with
        | nil => exact .Nil
        | cons _ _ => simp [HOL.LIST_REL] at h
      | cons x xs ih => cases ys with
        | nil => simp [HOL.LIST_REL] at h
        | cons y ys => exact .Cons _ _ _ _ h.1 (ih ys h.2)
    · intro f n w h
      cases h with
      | Block _ _ _ hl => cases hl; rfl
    · intro f n w h
      cases h; rfl
    · intro f b n w h
      cases h with
      | RefPtr _ _ m hl => exact ⟨m, rfl, hl⟩
    · intro f b m v h
      cases h with
      | RefPtr _ n _ hl => exact ⟨n, rfl⟩
    · intro f a b h
      cases h with
      | ByteArray p bs => exact Or.inr (Or.inl ⟨p, bs, rfl, rfl⟩)
      | ValueArray xs ys _ => exact Or.inr (Or.inr ⟨xs, ys, rfl, rfl⟩)
      | Thunk tm x y hv => exact Or.inl ⟨tm, x, y, rfl, rfl, hv⟩
    · intro a b c h; cases h with | if_ _ _ _ h1 h2 h3 => exact ⟨h1, h2, h3⟩
    · intro xs e h; cases h with | let_ _ _ h1 h2 => exact ⟨h1, h2⟩
    · intro e h; cases h with | raise_ _ h1 => exact h1
    · intro e h; cases h with | tick_ _ h1 => exact h1
    · intro n d xs hd h; cases h with | call_ _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
    · intro a b d xs e h; cases h with | letcall_ _ _ _ _ _ h1 h2 => exact ⟨h1, h2⟩
    · intro xs h; cases h with | return_ _ h1 => exact h1
    · intro op xs h; cases h with | op_ _ _ h1 h2 => exact ⟨h1, h2⟩
    · intro f ro refs x y h
      refine .base refs x y ?_ h
      cases h <;> exact fun h => h
    · rintro ro refs ptr f tag left left' v v' right right' ⟨h1, h2, h3, h4, h5, h6⟩
      exact .block refs tag _ ptr False tag left' v' right' left right v (fun h => h) h5 h6 h4 rfl rfl h2 h1 h3
    · intro f r2 r3 v1 v2 r1 h hs
      exact mb_rel_refs_old_subset f r2 r3 v1 v2 r1 ⟨h, hs⟩
    · intro f ro refs x y h
      cases h with
      | base _ _ _ _ hv => exact Or.inl hv
      | block _ tag xs ptr b tag' left' child' right' left right child hb hf hp hl ht hx hleft hc hright =>
        have hbf : b = False := eq_false hb
        subst hbf ht hx
        exact Or.inr ⟨tag, ptr, left', child', right', left, right, child, rfl, hf, hp, hl, rfl, hleft, hc, hright⟩
  have hy' : _root_.Aux.M11PartE.Hyps ⟨v_rel, ref_rel, no_mutcons, mb_rel⟩ κ φ clock := hy
  obtain ⟨t1, f1, r1, h1, h2, h3, h4, h5, h6, h7⟩ :=
    _root_.Aux.M11PartE.cb_plain F hy' loc cb he hw hen hs hk hr
  refine ⟨⟨r1, t1, f1, h1, h2, h3, h4, h5, h6, h7⟩, ?_⟩
  intro lo ho
  refine ⟨?_, ?_, ?_⟩
  · rintro tag lv child rv rfl
    obtain ⟨t1, f1, r1, h1, h2, h3, h4, h5, h6, h7⟩ :=
      _root_.Aux.M11PartE.cb_wrapper F hy' loc lo tag lv rv child he hw hen hs hk hr ho
    exact ⟨t1, f1, r1, h1, h2, h3, h4, h5, h6, h7⟩
  · rintro refs extras ptr idx hole_ptr ⟨href, ⟨c, hp, tag, left, right, hlt, hel, rfl, hsm, hrange, hl⟩, hsub, hel'⟩
    have hpe : hp = hole_ptr := by
      have := hel.symm.trans hel'
      simp only [bvlSem.v.RefPtr.injEq, true_and] at this
      exact this
    subst hpe
    have hsr : _root_.Aux.M11PartE.StateRel ⟨v_rel, ref_rel, no_mutcons, mb_rel⟩ f s {s' with refs := refs} := ⟨href, hs.2⟩
    have hv : ∀ u : bviSem.state κ φ, bviSem.evaluate ([bvi.exp.Var ptr], extras ++ env2, u) =
        (semanticPrimitives.Rval [.RefPtr False hp], u) := by
      intro u
      rw [_root_.Aux.M11PartE.var_eval ptr _ (by simp; omega), _root_.Aux.M11PartE.el_append_left extras env2 ptr hlt, hel]
    have hv' : ∀ v (u : bviSem.state κ φ), bviSem.evaluate ([bvi.exp.Var (ptr + 1)], v :: (extras ++ env2), u) =
        (semanticPrimitives.Rval [.RefPtr False hp], u) := by
      intro v u
      rw [_root_.Aux.M11PartE.var_eval (ptr + 1) _ (by simp; omega)]
      change (semanticPrimitives.Rval [HOL.EL ptr (extras ++ env2)], u) = _
      rw [_root_.Aux.M11PartE.el_append_left extras env2 ptr hlt, hel]
    obtain ⟨ra, fa, ta, g0, g1, g2, g3, g4, g5, g6, g7⟩ :=
      _root_.Aux.M11PartE.cb_core F hy' loc lo cb he hw (_root_.Aux.M11PartE.env_relax hen) hsr hk hr ho hrange hl hsm
        hv (fun u => _root_.Aux.M11PartE.const_eval _ hsm _ u) hv' (fun v u => _root_.Aux.M11PartE.const_eval _ hsm _ u)
    refine ⟨ra, ta, fa, ?_, g1, g2, g3, g4, g5, g6, ?_⟩
    · rw [_root_.Aux.M11PartE.aux_workG]
      exact g0
    · intro v hv
      obtain ⟨v', hm, hlv⟩ := g7 v hv
      exact ⟨v', mb_rel_refs_old_subset _ _ _ _ _ _ ⟨hm, hsub⟩, hp, tag, left, right, hlt, hel, rfl, hsm, hrange,
        hlv _ _ _ _ hl⟩
  · rintro hopt ptr idx work hole_ptr ⟨rfl, rfl, ⟨c, hlen, hp, tag, fin, left, right, e0, e1, hsm, hrange, hl⟩, hnf, e0'⟩
    have hpe : hp = hole_ptr := by
      have := e0.symm.trans e0'
      simp only [bvlSem.v.RefPtr.injEq, true_and] at this
      exact this
    subst hpe
    obtain ⟨tag1, left1, c1, right1, hl1⟩ := hnf
    rw [hl1] at hl
    simp only [Option.some.injEq, bvlSem.ref.MutBlock.injEq] at hl
    obtain ⟨rfl, hfin, rfl, rfl, rfl⟩ := hl
    subst hfin
    have hcore := _root_.Aux.M11PartE.cb_core F hy' loc lo cb (ex := []) (ep := .Var env.length) (ei := .Var (env.length + 1))
        (ep' := .Var (env.length + 1)) (ei' := .Var (env.length + 1 + 1))
        he hw (_root_.Aux.M11PartE.env_relax hen) hs hk hr ho hrange hl1 hsm
        (fun u => by rw [List.nil_append, _root_.Aux.M11PartE.var_eval _ _ (by omega), e0])
        (fun u => by rw [List.nil_append, _root_.Aux.M11PartE.var_eval _ _ (by omega), e1])
        (fun v u => by
          rw [List.nil_append, _root_.Aux.M11PartE.var_eval _ _ (by simp; omega)]
          change (semanticPrimitives.Rval [HOL.EL env.length env2], u) = _
          rw [e0])
        (fun v u => by
          rw [List.nil_append, _root_.Aux.M11PartE.var_eval _ _ (by simp; omega)]
          change (semanticPrimitives.Rval [HOL.EL (env.length + 1) env2], u) = _
          rw [e1])
    obtain ⟨ra, fa, ta, g0, g1, g2, g3, g4, g5, g6, g7⟩ := hcore
    refine ⟨ra, fa, ta, ?_, g1, g2, g3, g4, g5, g6, ?_⟩
    · rw [_root_.Aux.M11PartE.worker_workG]
      rw [List.length_nil, shift_cb_zero] at g0
      exact g0
    · intro v hv
      obtain ⟨v', hm, hlv⟩ := g7 v hv
      exact ⟨v', hm, hlen, hp, tag1, False, left1, right1, e0, e1, hsm, hrange, hlv _ _ _ _ hl1⟩

/- HOL4: ∀loc loc_opt s1 s2 xs env1 env2 r1 u1 r2 u2.
    optimised_code loc loc_opt s1.code s2.code ∧ evaluate (xs,env1,s1) = (r1,u1) ∧ evaluate (xs,env2,s2) = (r2,u2) ⇒
    optimised_code loc loc_opt u1.code u2.code -/
theorem evaluate_pres_opt_code : ∀ {κ φ κ' φ' : Type} (loc loc_opt : Nat) (s1 : bviSem.state κ φ)
  (s2 : bviSem.state κ' φ') (xs : List bvi.exp) (env1 env2 : List bvlSem.v)
  (r1 : bviSem.bvi_result) (u1 : bviSem.state κ φ) (r2 : bviSem.bvi_result) (u2 : bviSem.state κ' φ'),
  bvi_tmcProof.optimised_code loc loc_opt s1.code s2.code ∧
      bviSem.evaluate (xs, env1, s1) = (r1, u1) ∧ bviSem.evaluate (xs, env2, s2) = (r2, u2) →
    bvi_tmcProof.optimised_code loc loc_opt u1.code u2.code := by
  rintro κ φ κ' φ' loc loc_opt s1 s2 xs env1 env2 r1 u1 r2 u2
    ⟨⟨arity, body, wrap, work, md, hs, ht, hw, hrw, hrk⟩, he, he'⟩
  have hm := bviProps.evaluate_code_mono xs env1 s1 r1 u1 he
  have hm' := bviProps.evaluate_code_mono xs env2 s2 r2 u2 he'
  exact ⟨arity, body, wrap, work, md, _root_.Aux.subspt_lookup _ _ loc _ hm hs,
    _root_.Aux.subspt_lookup _ _ loc _ hm' ht, _root_.Aux.subspt_lookup _ _ loc_opt _ hm' hw, hrw, hrk⟩

/- HOL4: (∀n loc tag exp cb bs.
     bvi_to_cb_aux_sing n loc tag exp = SOME (bs,cb) ∧
     no_mutcons (Op (BlockOp (Cons tag)) [exp]) ⇒
     EVERY no_mutcons bs) ∧
  (∀n loc tag args cb bs.
     bvi_to_cb_aux n loc tag args = SOME (bs,cb) ∧
     no_mutcons (Op (BlockOp (Cons tag)) args) ⇒
     EVERY no_mutcons bs) -/
theorem bvi_to_cb_aux_no_mutcons_lemma : (∀ (n loc tag : Nat) (exp : bvi.exp)
    (cb : List Nat ⊕ bvi_tmc.call_block) (bs : List bvi.exp),
    bvi_tmc.bvi_to_cb_aux_sing n loc tag exp = some (bs, cb) ∧
        bvi_tmcProof.no_mutcons (bvi.Op (closLang.BlockOp (closLang.Cons tag)) [exp]) →
      HOL.EVERY bvi_tmcProof.no_mutcons bs) ∧
  ∀ (n loc tag : Nat) (args : List bvi.exp) (cb : List Nat ⊕ bvi_tmc.call_block) (bs : List bvi.exp),
    bvi_tmc.bvi_to_cb_aux n loc tag args = some (bs, cb) ∧
        bvi_tmcProof.no_mutcons (bvi.Op (closLang.BlockOp (closLang.Cons tag)) args) →
      HOL.EVERY bvi_tmcProof.no_mutcons bs := by
  have ho : ∀ op es, no_mutcons (.Op op es) → ∀ e ∈ es, no_mutcons e := by
    intro op es h
    cases h with
    | op_ _ _ _ hx => exact hx
  have hc : ∀ ts dest es handler, no_mutcons (.Call ts dest es handler) →
      ∀ e ∈ es, no_mutcons e := by
    intro ts dest es handler h
    cases h with
    | call_ _ _ _ _ hx _ => exact hx
  have hev : ∀ bs : List bvi.exp, (∀ e ∈ bs, no_mutcons e) → HOL.EVERY no_mutcons bs := by
    intro bs h
    induction bs with
    | nil => trivial
    | cons b bs ih => exact ⟨h b (by simp), ih (fun e he => h e (by simp [he]))⟩
  constructor
  · rintro n loc tag e cb bs ⟨h, hp⟩
    apply hev
    apply _root_.Aux.M11PartE.extract_pred no_mutcons ho hc n loc tag e bs cb _ h
    exact ho _ _ hp e (by simp)
  · rintro n loc tag es cb bs ⟨h, hp⟩
    apply hev
    exact _root_.Aux.M11PartE.extracts_pred no_mutcons ho hc n loc tag es bs cb (ho _ _ hp) h

/- HOL4: ∀n loc tag args cb bs.
    bvi_to_cb_aux n loc tag args = SOME (bs,cb) ∧ no_mutcons (Op (BlockOp (Cons tag)) args) ⇒ EVERY no_mutcons bs -/
theorem bvi_to_cb_aux_no_mutcons : ∀ (n loc tag : Nat) (args : List bvi.exp)
  (cb : List Nat ⊕ bvi_tmc.call_block) (bs : List bvi.exp),
  bvi_tmc.bvi_to_cb_aux n loc tag args = some (bs, cb) ∧
      bvi_tmcProof.no_mutcons (bvi.Op (closLang.BlockOp (closLang.Cons tag)) args) →
    HOL.EVERY bvi_tmcProof.no_mutcons bs := by
  exact bvi_to_cb_aux_no_mutcons_lemma.2

/- HOL4: ∀cb bs n loc x. bvi_to_cb n loc x = SOME (bs,cb) ∧ no_mutcons x ⇒ EVERY no_mutcons bs -/
theorem bvi_to_cb_no_mutcons : ∀ (cb : bvi_tmc.call_block) (bs : List bvi.exp) (n loc : Nat) (x : bvi.exp),
  bvi_tmc.bvi_to_cb n loc x = some (bs, cb) ∧ bvi_tmcProof.no_mutcons x → HOL.EVERY bvi_tmcProof.no_mutcons bs := by
  rintro cb bs n loc x ⟨h, hx⟩
  cases x <;> simp only [bvi_to_cb] at h
  all_goals try contradiction
  · rename_i ts dest args handler
    simp only [call_to_cb] at h
    split at h
    · cases h
      cases hx with
      | call_ _ _ _ _ ha _ =>
        have hev : ∀ ys : List bvi.exp, (∀ x ∈ ys, no_mutcons x) → HOL.EVERY no_mutcons ys := by
          intro ys hy
          induction ys with
          | nil => trivial
          | cons y ys ih => exact ⟨hy y (by simp), ih (fun z hz => hy z (by simp [hz]))⟩
        exact hev _ ha
    · contradiction
  · split at h
    · contradiction
    · next tag ht =>
      split at h
      · next bs' cb' hc =>
        cases h
        cases hx with
        | op_ op args hp ha =>
          apply bvi_to_cb_aux_no_mutcons n loc tag _ _ _
          refine ⟨hc, no_mutcons.op_ _ _ ?_ ha⟩
          intro t i he
          cases he
      · contradiction

/- HOL4: ∀f vs vs' s s' dest args body.
    find_code dest vs s.code = SOME (args,body) ∧ LIST_REL (v_rel f) vs vs' ∧ state_rel f s s' ⇒
    no_mutcons body ∧
    ∃args' body' loc.
      find_code dest vs' s'.code = SOME (args',body') ∧ env_rel F f args args' ∧ LENGTH args = LENGTH args' ∧
      (body ≠ body' ⇒
       ∃loc_opt. optimised_code loc loc_opt s.code s'.code ∧ rewrite_wrapper loc loc_opt (LENGTH args) body = SOME body') -/
theorem find_code_rel : ∀ {κ φ : Type} (f : HOL.fmap Nat Nat) (vs vs' : List bvlSem.v)
  (s : bviSem.state (Nat × κ) φ) (s' : bviSem.state κ φ) (dest : Option Nat) (args : List bvlSem.v) (body : bvi.exp),
  bvlSem.find_code dest vs s.code = some (args, body) ∧
      HOL.LIST_REL (bvi_tmcProof.v_rel f) vs vs' ∧ bvi_tmcProof.state_rel f s s' →
    bvi_tmcProof.no_mutcons body ∧
      ∃ args' body' loc,
        bvlSem.find_code dest vs' s'.code = some (args', body') ∧
          bvi_tmcProof.env_rel False f args args' ∧
            args.length = args'.length ∧
              (body ≠ body' →
                ∃ loc_opt,
                  bvi_tmcProof.optimised_code loc loc_opt s.code s'.code ∧
                    bvi_tmc.rewrite_wrapper loc loc_opt args.length body = some body') := by
  rintro κ φ f vs vs' s s' dest args body ⟨hc, hv, hs⟩
  have hcode : code_rel s.code s'.code := hs.2.2.2.2.2.2.2.1
  have hlen := ((_root_.Aux.LIST_REL_iff _ _ _).mp hv).1
  cases dest with
  | some loc =>
    simp only [bvlSem.find_code] at hc
    split at hc
    · next arity e md hl =>
      split at hc
      · next ha =>
        cases hc
        obtain ⟨hp, lo, e', hl', hr⟩ := code_rel_cases loc arity body md s.code s'.code ⟨hl, hcode⟩
        refine ⟨hp, vs', e', loc, ?_, list_rel_env_rel f _ _ hv, hlen, ?_⟩
        · simp [bvlSem.find_code, hl', ← hlen, ha]
        · intro he
          obtain ⟨ho, hw⟩ := hr he
          exact ⟨lo, ho, by simpa only [ha] using hw⟩
      · contradiction
    · contradiction
  | none =>
    simp only [bvlSem.find_code] at hc
    split at hc
    · contradiction
    · next hne =>
      split at hc
      · next loc hlast =>
        have hvlast := list_rel_last (v_rel f) vs vs' ⟨hv, hne⟩
        rw [hlast] at hvlast
        have hptr : ∀ w, v_rel f (.CodePtr loc) w → w = .CodePtr loc := by
          intro w hw
          cases hw
          rfl
        have hlast' : HOL.LAST vs' = .CodePtr loc := hptr _ hvlast
        have hne' : vs' ≠ [] := by intro he; subst vs'; cases vs <;> simp_all
        split at hc
        · next arity e md hl =>
          split at hc
          · next ha =>
            cases hc
            have hvfront := list_rel_front (v_rel f) vs vs' hv
            have hfl := ((_root_.Aux.LIST_REL_iff _ _ _).mp hvfront).1
            have har : (HOL.FRONT vs).length = arity := by
              rw [_root_.Aux.FRONT_eq]
              simp only [List.length_dropLast]
              omega
            obtain ⟨hp, lo, e', hl', hr⟩ := code_rel_cases loc arity body md s.code s'.code ⟨hl, hcode⟩
            refine ⟨hp, HOL.FRONT vs', e', loc, ?_, list_rel_env_rel f _ _ hvfront, hfl, ?_⟩
            · simp [bvlSem.find_code, hne', hlast', hl', ← hlen, ha]
            · intro he
              obtain ⟨ho, hw⟩ := hr he
              exact ⟨lo, ho, by simpa only [har] using hw⟩
          · contradiction
        · contradiction
      · contradiction

/- HOL4: ∀opt f env1 env2 n. env_rel opt f env1 env2 ∧ n < LENGTH env1 ⇒ v_rel f env1❲n❳ env2❲n❳ -/
theorem env_rel_el : ∀ (opt : Prop) (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v) (n : Nat),
  bvi_tmcProof.env_rel opt f env1 env2 ∧ n < env1.length → bvi_tmcProof.v_rel f (HOL.EL n env1) (HOL.EL n env2) := by
  rintro opt f env1 env2 n ⟨⟨xs, ys, he, hr, _⟩, hn⟩
  have hl := ((_root_.Aux.LIST_REL_iff _ _ _).mp hr).1
  rw [he, _root_.Aux.M11PartE.el_append_left xs ys n (by omega)]
  exact _root_.Aux.M11PartE.rel_el _ _ _ _ hr hn

/- HOL4: ∀opt f env1 env2 s1 s2 n.
    env_rel opt f env1 env2 ∧ state_rel f s1 s2 ∧ n < LENGTH env1 ⇒
    dest_thunk_ret_rel f (dest_thunk env1❲n❳ s1.refs) (dest_thunk env2❲n❳ s2.refs) -/
theorem dest_thunk_rel : ∀ {κ φ : Type} (opt : Prop) (f : HOL.fmap Nat Nat) (env1 env2 : List bvlSem.v)
  (s1 : bviSem.state (Nat × κ) φ) (s2 : bviSem.state κ φ) (n : Nat),
  bvi_tmcProof.env_rel opt f env1 env2 ∧ bvi_tmcProof.state_rel f s1 s2 ∧ n < env1.length →
    bvi_tmcProof.dest_thunk_ret_rel f (bviSem.dest_thunk (HOL.EL n env1) s1.refs)
      (bviSem.dest_thunk (HOL.EL n env2) s2.refs) := by
  rintro κ φ opt f env1 env2 s1 s2 n ⟨he, hs, hn⟩
  have hv := env_rel_el opt f env1 env2 n ⟨he, hn⟩
  generalize hx : HOL.EL n env1 = x at hv ⊢
  generalize hy : HOL.EL n env2 = y at hv ⊢
  cases hv with
  | RefPtr b i j hf =>
    obtain ⟨rv, rw, hl, hl', hr⟩ := state_ref_rel_lookup f i j s1.refs s2.refs ⟨hf, hs.1⟩
    cases hr <;> simp [bviSem.dest_thunk, hl, hl', dest_thunk_ret_rel]
    by_cases hb : b <;> simp_all
  | Number | Word64 | Block | CodePtr => trivial

/- HOL4: input_condition next prog ∧ (∀n next cfg prog. co n = ((next,cfg),prog) ⇒ input_condition next prog) ∧
  (∀n. MEM n (MAP FST (SND (compile_each next prog))) ∧ n MOD bvl_to_bvi_namespaces = 3 ⇒ n < FST (FST (co 0))) ∧
  evaluate ([Call 0 (SOME start) [] NONE],[],initial_state ffi0 (fromAList prog) co (state_cc compile_each cc) pe aw k) =
  (r,s) ∧ r ≠ Rerr (Rabort Rtype_error) ⇒
  ∃f s2 r2.
    evaluate
      ([Call 0 (SOME start) [] NONE],[],
       initial_state ffi0 (fromAList (SND (compile_each next prog))) (state_co compile_each co) cc pe aw k) = (r2,s2) ∧
    result_rel (LIST_REL (v_rel f)) (eor_rel f) r r2 ∧ state_rel f s s2 -/
theorem evaluate_compile_each : ∀ {κ φ : Type} (next : Nat)
  (prog : List (Nat × Nat × bvi.exp × backend_common.metadata))
  (co : Nat → (Nat × κ) × List (Nat × Nat × bvi.exp × backend_common.metadata))
  (cc : κ → List (Nat × Nat × bvi.exp × backend_common.metadata) → Option (mlstring.mlstring × List HOL.word64 × κ))
  (pe : Nat → Nat → Prop) (aw : asm.arch_width) (k start : Nat) (ffi0 : ffi.ffi_state φ) (r : bviSem.bvi_result)
  (s : bviSem.state (Nat × κ) φ),
  bvi_tmcProof.input_condition next prog ∧
      (∀ (n next : Nat) (cfg : κ) (prog : List (Nat × Nat × bvi.exp × backend_common.metadata)),
          co n = ((next, cfg), prog) → bvi_tmcProof.input_condition next prog) ∧
        (∀ (n : Nat),
            n ∈ List.map Prod.fst (bvi_tmc.compile_each next prog).snd → bvi_tmcProof.in_ns_3 n → n < (co 0).fst.fst) ∧
          bviSem.evaluate
                ([bvi.Call 0 (some start) [] none], [],
                  bviSem.initial_state ffi0 (sptree.fromAList prog) co (backendProps.state_cc bvi_tmc.compile_each cc)
                    pe aw k) =
              (r, s) ∧
            r ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
    ∃ f s2 r2,
      bviSem.evaluate
            ([bvi.Call 0 (some start) [] none], [],
              bviSem.initial_state ffi0 (sptree.fromAList (bvi_tmc.compile_each next prog).snd)
                (backendProps.state_co bvi_tmc.compile_each co) cc pe aw k) =
          (r2, s2) ∧
        semanticPrimitivesProps.result_rel (HOL.LIST_REL (bvi_tmcProof.v_rel f)) (bvi_tmcProof.eor_rel f) r r2 ∧
          bvi_tmcProof.state_rel f s s2 := by
  rintro κ φ next prog co cc pe aw k start io r s ⟨hp, hc, hn, he, hr⟩
  let xs : List bvi.exp := [.Call 0 (some start) [] none]
  let s0 := bviSem.initial_state io (sptree.fromAList prog) co
    (backendProps.state_cc bvi_tmc.compile_each cc) pe aw k
  let t0 := bviSem.initial_state io (sptree.fromAList (bvi_tmc.compile_each next prog).2)
    (backendProps.state_co bvi_tmc.compile_each co) cc pe aw k
  have hcomp : bvi_tmc.compile_each next prog =
      ((bvi_tmc.compile_each next prog).1, (bvi_tmc.compile_each next prog).2) := rfl
  have hcode := compile_each_code_rel ⟨hcomp, hp.2.2.1, hp.1, hp.2.1⟩
  have hns := compile_each_namespace_rel ⟨hcomp, hp.2.2.2.2.2, hp.2.2.2.2.1, hp.2.2.2.1⟩
  have hs0 : state_rel HOL.FEMPTY s0 t0 := by
    refine ⟨?_, rfl, rfl, trivial, rfl, rfl, rfl, hcode, hns, ?_, ?_, ?_, rfl⟩
    · constructor
      · rfl
      · intro i v h
        simp [s0, bviSem.initial_state, HOL.FLOOKUP, HOL.FEMPTY] at h
    · intro n
      rcases heq : co n with ⟨⟨nx, cfg⟩, pg⟩
      simpa only [s0, bviSem.initial_state, heq] using hc n nx cfg pg heq
    · rintro n ⟨hm, hns⟩
      exact hn n ((_root_.Aux.M11PartE.domain_from_alist _ n).mp hm) hns
    · intro p1 p2 q hf
      simp [HOL.FLOOKUP, HOL.FEMPTY] at hf
  have henv : env_rel False HOL.FEMPTY [] [] := ⟨[], [], rfl, trivial, by simp⟩
  have hnm : HOL.EVERY no_mutcons xs := by
    refine ⟨no_mutcons.call_ _ _ _ _ ?_ ?_, trivial⟩
    · simp
    · simp
  have hopt : False → xs.length = 1 := False.elim
  have hh := evaluate_rewrite_tmc (s0.clock, HOL.list_size sizeOf xs) xs s0 [] r s
    False HOL.FEMPTY t0 [] 0 ⟨he, rfl, henv, hnm, hs0, hopt, hr⟩
  obtain ⟨t2, f2, r2, hev, hrr, hsr, _⟩ :=
    hh (Nat.lt_succ_self _) [] r s False HOL.FEMPTY t0 [] 0 ⟨he, henv, hnm, hs0, hopt, hr⟩
  exact ⟨f2, t2, r2, hev, hrr, hsr⟩

/- HOL4: state_rel f s t ⇒ t.clock = s.clock ∧ t.ffi = s.ffi -/
theorem state_rel_const : ∀ {f : HOL.fmap Nat Nat} {β φ : Type} {s : bviSem.state (Nat × β) φ}
  {t : bviSem.state β φ}, bvi_tmcProof.state_rel f s t → t.clock = s.clock ∧ t.ffi = s.ffi := by
  intro f β φ s t h
  exact ⟨h.2.1, h.2.2.2.2.1⟩

/- HOL4: input_condition n prog ∧ (∀k n cfg prog. co k = ((n,cfg),prog) ⇒ input_condition n prog) ∧
  (∀k. MEM k (MAP FST prog2) ∧ k MOD bvl_to_bvi_namespaces = 3 ⇒ k < FST (FST (co 0))) ∧
  SND (compile_each n prog) = prog2 ∧ semantics ffi (fromAList prog) co (state_cc compile_each cc) pe aw start ≠ Fail ⇒
  semantics ffi (fromAList prog) co (state_cc compile_each cc) pe aw start =
  semantics ffi (fromAList prog2) (state_co compile_each co) cc pe aw start -/
theorem compile_each_semantics : ∀ {κ φ : Type} (n : Nat)
  (prog prog2 : List (Nat × Nat × bvi.exp × backend_common.metadata))
  (co : Nat → (Nat × κ) × List (Nat × Nat × bvi.exp × backend_common.metadata))
  (cc : κ → List (Nat × Nat × bvi.exp × backend_common.metadata) → Option (mlstring.mlstring × List HOL.word64 × κ))
  (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) (ffi : ffi.ffi_state φ),
  bvi_tmcProof.input_condition n prog ∧
      (∀ (k n : Nat) (cfg : κ) (prog : List (Nat × Nat × bvi.exp × backend_common.metadata)),
          co k = ((n, cfg), prog) → bvi_tmcProof.input_condition n prog) ∧
        (∀ (k : Nat), k ∈ List.map Prod.fst prog2 ∧ bvi_tmcProof.in_ns_3 k → k < (co 0).fst.fst) ∧
          (bvi_tmc.compile_each n prog).snd = prog2 ∧
            bviSem.semantics ffi (sptree.fromAList prog) co (backendProps.state_cc bvi_tmc.compile_each cc) pe aw
                start ≠
              _root_.ffi.behaviour.Fail →
    bviSem.semantics ffi (sptree.fromAList prog) co (backendProps.state_cc bvi_tmc.compile_each cc) pe aw start =
      bviSem.semantics ffi (sptree.fromAList prog2) (backendProps.state_co bvi_tmc.compile_each co) cc pe aw start := by
  rintro κ φ n prog prog2 co cc pe aw start io ⟨hp, hc, hn, he, hs⟩
  subst prog2
  let ev := fun k => bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none], [],
    bviSem.initial_state io (sptree.fromAList prog) co
      (backendProps.state_cc bvi_tmc.compile_each cc) pe aw k)
  let ev' := fun k => bviSem.evaluate ([bvi.exp.Call 0 (some start) [] none], [],
    bviSem.initial_state io (sptree.fromAList (bvi_tmc.compile_each n prog).2)
      (backendProps.state_co bvi_tmc.compile_each co) cc pe aw k)
  have hv : ∀ k, _root_.Aux.M11PartE.run_view (ev k).1 = _root_.Aux.M11PartE.run_view (ev' k).1 ∧
      (ev k).2.ffi.io_events = (ev' k).2.ffi.io_events := by
    intro k
    have hnt := _root_.Aux.M11PartE.semantics_no_type_error io _ co
      (backendProps.state_cc bvi_tmc.compile_each cc) pe aw start hs k
    obtain ⟨f, t, r, ht, hrr, hsr⟩ :=
      evaluate_compile_each n prog co cc pe aw k start io (ev k).1 (ev k).2
        ⟨hp, hc, fun m hm hi => hn m ⟨hm, hi⟩, rfl, hnt⟩
    change ev' k = (r, t) at ht
    constructor
    · simpa only [ht] using _root_.Aux.M11PartE.related_run_view _ _ _ _ hrr
    · simpa only [ht] using congrArg (fun x : _root_.ffi.ffi_state φ => x.io_events)
        hsr.2.2.2.2.1.symm
  rw [_root_.Aux.M11PartE.semantics_runs, _root_.Aux.M11PartE.semantics_runs]
  change _root_.Aux.M11PartE.runs_semantics _ _ = _root_.Aux.M11PartE.runs_semantics _ _
  congr 1
  · funext k
    exact (hv k).1
  · funext k
    exact (hv k).2

/- HOL4: input_condition n prog ∧ (∀k n cfg prog. co k = ((n,cfg),prog) ⇒ input_condition n prog) ∧
  (∀k. MEM k (MAP FST prog2) ∧ k MOD bvl_to_bvi_namespaces = 3 ⇒ k < FST (FST (co 0))) ∧
  SND (compile_prog b n prog) = prog2 ∧
  semantics ffi (fromAList prog) co (state_cc (compile_prog b) cc) pe aw start ≠ Fail ⇒
  semantics ffi (fromAList prog) co (state_cc (compile_prog b) cc) pe aw start =
  semantics ffi (fromAList prog2) (state_co (compile_prog b) co) cc pe aw start -/
theorem compile_prog_semantics : ∀ {κ φ : Type} (b : Prop) (n : Nat)
  (prog prog2 : List (Nat × Nat × bvi.exp × backend_common.metadata))
  (co : Nat → (Nat × κ) × List (Nat × Nat × bvi.exp × backend_common.metadata))
  (cc : κ → List (Nat × Nat × bvi.exp × backend_common.metadata) → Option (mlstring.mlstring × List HOL.word64 × κ))
  (pe : Nat → Nat → Prop) (aw : asm.arch_width) (start : Nat) (ffi : ffi.ffi_state φ),
  bvi_tmcProof.input_condition n prog ∧
      (∀ (k n : Nat) (cfg : κ) (prog : List (Nat × Nat × bvi.exp × backend_common.metadata)),
          co k = ((n, cfg), prog) → bvi_tmcProof.input_condition n prog) ∧
        (∀ (k : Nat), k ∈ List.map Prod.fst prog2 ∧ bvi_tmcProof.in_ns_3 k → k < (co 0).fst.fst) ∧
          (bvi_tmc.compile_prog b n prog).snd = prog2 ∧
            bviSem.semantics ffi (sptree.fromAList prog) co (backendProps.state_cc (bvi_tmc.compile_prog b) cc) pe aw
                start ≠
              _root_.ffi.behaviour.Fail →
    bviSem.semantics ffi (sptree.fromAList prog) co (backendProps.state_cc (bvi_tmc.compile_prog b) cc) pe aw start =
      bviSem.semantics ffi (sptree.fromAList prog2) (backendProps.state_co (bvi_tmc.compile_prog b) co) cc pe aw
        start := by
  rintro κ φ b n prog prog2 co cc pe aw start io ⟨hp, hc, hn, he, hs⟩
  by_cases hb : b
  · have hf : bvi_tmc.compile_prog b = bvi_tmc.compile_each := by
      funext n p
      simp [bvi_tmc.compile_prog, hb]
    rw [hf] at he hs ⊢
    exact compile_each_semantics n prog prog2 co cc pe aw start io ⟨hp, hc, hn, he, hs⟩
  · have hf : bvi_tmc.compile_prog b = fun n p => (n, p) := by
      funext n p
      simp [bvi_tmc.compile_prog, hb]
    rw [hf] at he hs ⊢
    dsimp only at he
    subst prog2
    exact bviProps.semantics_CURRY_I io _ co cc pe aw start hs


/- HOL4: BIGUNION (set (MAP get_code_labels (MAP (λn. Var n) vs))) = ∅ -/
theorem get_code_labels_MAP_Var : ∀ (vs : List Nat),
  HOL.BIGUNION (HOL.LIST_TO_SET (List.map (fun n => bviProps.get_code_labels (bvi.Var n)) vs)) = HOL.EMPTY := by
  intro vs
  simpa only [List.map_map, Function.comp_def] using
    (_root_.Aux.M11PartE.labels_list_set (vs.map bvi.exp.Var)).trans
      (_root_.Aux.M11PartE.labels_vars vs)

/- HOL4: ∀cb loc_opt ptr idx.
    get_code_labels (cb_to_bvi_worker_aux cb loc_opt ptr idx) = {loc_opt} -/
theorem cb_to_bvi_worker_aux_code_labels : ∀ (cb : bvi_tmc.call_block) (loc_opt ptr idx : Nat),
  bviProps.get_code_labels (bvi_tmc.cb_to_bvi_worker_aux cb loc_opt ptr idx) = HOL.INSERT loc_opt HOL.EMPTY := by
  exact _root_.Aux.M11PartE.worker_aux_labels

/- HOL4: get_code_labels (cb_to_bvi_worker cb loc_opt ptr idx) = {loc_opt} -/
theorem cb_to_bvi_worker_code_labels : ∀ (cb : bvi_tmc.call_block) (loc_opt ptr idx : Nat),
  bviProps.get_code_labels (bvi_tmc.cb_to_bvi_worker cb loc_opt ptr idx) = HOL.INSERT loc_opt HOL.EMPTY := by
  exact _root_.Aux.M11PartE.worker_labels

/- HOL4: get_code_labels (cb_to_bvi_wrapper tag left child right loc_opt) = {loc_opt} -/
theorem cb_to_bvi_wrapper_code_labels : ∀ (tag : Nat) (left : List Nat) (child : bvi_tmc.call_block)
  (right : List Nat) (loc_opt : Nat),
  bviProps.get_code_labels (bvi_tmc.cb_to_bvi_wrapper tag left child right loc_opt) = HOL.INSERT loc_opt HOL.EMPTY := by
  exact _root_.Aux.M11PartE.wrapper_labels

/- HOL4: (∀n loc tag exp bs r.
     bvi_to_cb_aux_sing n loc tag exp = SOME (bs,r) ⇒
     BIGUNION (set (MAP get_code_labels bs)) ⊆ get_code_labels exp) ∧
  (∀n loc tag args bs r.
     bvi_to_cb_aux n loc tag args = SOME (bs,r) ⇒
     BIGUNION (set (MAP get_code_labels bs)) ⊆
     BIGUNION (set (MAP get_code_labels args))) -/
theorem bvi_to_cb_aux_code_labels_lemma : (∀ (n loc tag : Nat) (exp : bvi.exp) (bs : List bvi.exp)
    (r : List Nat ⊕ bvi_tmc.call_block),
    bvi_tmc.bvi_to_cb_aux_sing n loc tag exp = some (bs, r) →
      HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (List.map bviProps.get_code_labels bs)))
        (bviProps.get_code_labels exp)) ∧
  ∀ (n loc tag : Nat) (args bs : List bvi.exp) (r : List Nat ⊕ bvi_tmc.call_block),
    bvi_tmc.bvi_to_cb_aux n loc tag args = some (bs, r) →
      HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (List.map bviProps.get_code_labels bs)))
        (HOL.BIGUNION (HOL.LIST_TO_SET (List.map bviProps.get_code_labels args))) := by
  simp only [_root_.Aux.M11PartE.labels_list_set]
  constructor
  · intro n loc tag e bs r h
    have hi := _root_.Aux.M11PartE.extract_pred
      (fun x => HOL.SUBSET (get_code_labels x) (get_code_labels e))
      (_root_.Aux.M11PartE.labels_op_child _)
      (_root_.Aux.M11PartE.labels_call_child _)
      n loc tag e bs r (fun _ hk => hk) h
    rw [← _root_.Aux.M11PartE.labels_list_set, _root_.Aux.M11PartE.union_map_subset]
    exact hi
  · intro n loc tag es bs r h
    have hi := _root_.Aux.M11PartE.extracts_pred
      (fun x => HOL.SUBSET (get_code_labels x) (get_code_labels_list es))
      (_root_.Aux.M11PartE.labels_op_child _)
      (_root_.Aux.M11PartE.labels_call_child _)
      n loc tag es bs r (_root_.Aux.M11PartE.labels_mem es) h
    rw [← _root_.Aux.M11PartE.labels_list_set, _root_.Aux.M11PartE.union_map_subset]
    exact hi

/- HOL4: ∀n loc exp bs cb.
    bvi_to_cb n loc exp = SOME (bs,cb) ⇒
    BIGUNION (set (MAP get_code_labels bs)) ⊆ get_code_labels exp -/
theorem bvi_to_cb_code_labels : ∀ (n loc : Nat) (exp : bvi.exp) (bs : List bvi.exp)
  (cb : bvi_tmc.call_block),
  bvi_tmc.bvi_to_cb n loc exp = some (bs, cb) →
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (List.map bviProps.get_code_labels bs))) (bviProps.get_code_labels exp) := by
  intro n loc exp bs cb h
  cases exp <;> simp only [bvi_to_cb] at h
  all_goals try contradiction
  · simp only [call_to_cb] at h
    split at h
    · cases h
      intro k hk
      rw [_root_.Aux.M11PartE.labels_list_set] at hk
      rw [bviProps.get_code_labels.eq_def]
      exact Or.inr (Or.inr hk)
    · contradiction
  · split at h
    · contradiction
    · next tag ht =>
      split at h
      · next bs' cb' hc =>
        have hh := bvi_to_cb_aux_code_labels_lemma.2 n loc tag _ bs' (.inr cb') hc
        cases h
        intro k hk
        have hk' := hh k hk
        rw [_root_.Aux.M11PartE.labels_list_set] at hk'
        simp only [get_code_labels, HOL.UNION]
        exact Or.inr hk'
      · contradiction

/- HOL4: (∀xs E e us.
     subst xs E = SOME (e,us) ⇒
     get_code_labels e ⊆
     get_code_labels E ∪ BIGUNION (set (MAP get_code_labels xs))) ∧
  (∀xs Es es us.
     substs xs Es = SOME (es,us) ⇒
     BIGUNION (set (MAP get_code_labels es)) ⊆
     BIGUNION (set (MAP get_code_labels Es)) ∪
     BIGUNION (set (MAP get_code_labels xs))) -/
theorem subst_code_labels_lemma : (∀ (xs : List bvi.exp) (E e : bvi.exp) (us : List Nat),
    bvi_tmc.subst xs E = some (e, us) →
      HOL.SUBSET (bviProps.get_code_labels e)
        (HOL.UNION (bviProps.get_code_labels E)
          (HOL.BIGUNION (HOL.LIST_TO_SET (List.map bviProps.get_code_labels xs))))) ∧
  ∀ (xs Es es : List bvi.exp) (us : List Nat),
    bvi_tmc.substs xs Es = some (es, us) →
      HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (List.map bviProps.get_code_labels es)))
        (HOL.UNION (HOL.BIGUNION (HOL.LIST_TO_SET (List.map bviProps.get_code_labels Es)))
          (HOL.BIGUNION (HOL.LIST_TO_SET (List.map bviProps.get_code_labels xs)))) := by
  simp only [_root_.Aux.M11PartE.labels_list_set]
  exact ⟨_root_.Aux.M11PartE.subst_labels, _root_.Aux.M11PartE.substs_labels⟩

/- HOL4: ∀m b E. inline m b = SOME E ⇒ get_code_labels E ⊆ get_code_labels b -/
theorem inline_code_labels : ∀ (m : Nat) (b E : bvi.exp),
  bvi_tmc.inline m b = some E → HOL.SUBSET (bviProps.get_code_labels E) (bviProps.get_code_labels b) := by
  exact _root_.Aux.M11PartE.inline_labels

/- HOL4: ∀n loc x e.
    float_call n loc x = SOME e ⇒ get_code_labels e ⊆ get_code_labels x -/
theorem float_call_code_labels : ∀ (n loc : Nat) (x e : bvi.exp),
  bvi_tmc.float_call n loc x = some e → HOL.SUBSET (bviProps.get_code_labels e) (bviProps.get_code_labels x) := by
  intro n loc x e h
  obtain ⟨xs, b, j, op, es, us, rfl, _, _, hi, _, hs, _, _⟩ := float_call_SOME n loc x e h
  intro k hk
  have he := subst_code_labels_lemma.1 xs (.Op op es) e us hs k hk
  rw [_root_.Aux.M11PartE.labels_list_set] at he
  simp only [get_code_labels, HOL.UNION]
  exact he.elim (fun hk => Or.inr (inline_code_labels _ _ _ hi k hk)) Or.inl

/- HOL4: ∀loc loc_opt n exp y.
    rewrite_wrapper loc loc_opt n exp = SOME y ⇒
    get_code_labels y ⊆ get_code_labels exp ∪ {loc_opt} -/
theorem rewrite_wrapper_code_labels : ∀ (loc loc_opt n : Nat) (exp y : bvi.exp),
  bvi_tmc.rewrite_wrapper loc loc_opt n exp = some y →
    HOL.SUBSET (bviProps.get_code_labels y) (HOL.UNION (bviProps.get_code_labels exp) (HOL.INSERT loc_opt HOL.EMPTY)) := by
  apply _root_.Aux.M11PartE.rewrite_wrapper_labels float_call_code_labels
  intro n loc e bs cb h
  simpa only [← _root_.Aux.M11PartE.labels_list_set] using bvi_to_cb_code_labels n loc e bs cb h

/- HOL4: ∀loc loc_opt p i n exp.
    get_code_labels (rewrite_worker loc loc_opt p i n exp) ⊆
    get_code_labels exp ∪ {loc_opt} -/
theorem rewrite_worker_code_labels : ∀ (loc loc_opt p i n : Nat) (exp : bvi.exp),
  HOL.SUBSET (bviProps.get_code_labels (bvi_tmc.rewrite_worker loc loc_opt p i n exp))
    (HOL.UNION (bviProps.get_code_labels exp) (HOL.INSERT loc_opt HOL.EMPTY)) := by
  apply _root_.Aux.M11PartE.rewrite_worker_labels float_call_code_labels
  intro n loc e bs cb h
  simpa only [← _root_.Aux.M11PartE.labels_list_set] using bvi_to_cb_code_labels n loc e bs cb h

/- HOL4: compile_exp loc next arity exp = SOME (exp_w,exp_k) ⇒
  get_code_labels exp_w ⊆ get_code_labels exp ∪ {next} ∧
  get_code_labels exp_k ⊆ get_code_labels exp ∪ {next} -/
theorem compile_exp_code_labels : ∀ (loc next arity : Nat) (exp exp_w exp_k : bvi.exp),
  bvi_tmc.compile_exp loc next arity exp = some (exp_w, exp_k) →
    HOL.SUBSET (bviProps.get_code_labels exp_w) (HOL.UNION (bviProps.get_code_labels exp) (HOL.INSERT next HOL.EMPTY)) ∧
      HOL.SUBSET (bviProps.get_code_labels exp_k)
        (HOL.UNION (bviProps.get_code_labels exp) (HOL.INSERT next HOL.EMPTY)) := by
  intro loc next arity exp exp_w exp_k h
  simp only [compile_exp] at h
  split at h
  · contradiction
  · next wrap hw =>
      injection h with he
      cases he
      exact ⟨rewrite_wrapper_code_labels loc next arity exp _ hw,
        rewrite_worker_code_labels loc next arity (arity + 1) arity exp⟩

/- HOL4: ∀n c n2 c2.
    compile_each n c = (n2,c2) ∧ BIGUNION (set (MAP (get_code_labels ∘ FST ∘ SND ∘ SND) c)) ⊆ all ∧
    {n + k * bvl_to_bvi_namespaces | k | n + k * bvl_to_bvi_namespaces < n2} ⊆ all ⇒
    BIGUNION (set (MAP (get_code_labels ∘ FST ∘ SND ∘ SND) c2)) ⊆ all -/
theorem compile_each_good_code_labels : ∀ (n : Nat)
  (c c2 : List (Nat × Nat × bvi.exp × backend_common.metadata)) (n2 : Nat) (all : HOL.set Nat),
  bvi_tmc.compile_each n c = (n2, c2) ∧
      HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (List.map (fun q => bviProps.get_code_labels q.snd.snd.fst) c))) all ∧
        HOL.SUBSET (fun x => ∃ k, x = n + k * backend_common.bvl_to_bvi_namespaces ∧ x < n2) all →
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (List.map (fun q => bviProps.get_code_labels q.snd.snd.fst) c2))) all := by
  intro n c
  induction c generalizing n with
  | nil =>
    rintro c2 n2 all ⟨hc, hl, hn⟩
    cases hc
    exact hl
  | cons q cs ih =>
    rcases q with ⟨loc, arity, e, md⟩
    rintro c2 n2 all ⟨hc, hl, hn⟩
    rw [_root_.Aux.M11PartE.union_map_subset] at hl ⊢
    have he := hl (loc, arity, e, md) (by simp)
    have htail : HOL.SUBSET
        (HOL.BIGUNION (HOL.LIST_TO_SET
          (cs.map (fun q => bviProps.get_code_labels q.snd.snd.fst)))) all :=
      (_root_.Aux.M11PartE.union_map_subset _ _ _).mpr
        (fun q hq => hl q (by simp [hq]))
    simp only [compile_each] at hc
    split at hc
    · next hx =>
      cases ht : compile_each n cs with
      | mk n' ys =>
        simp only [ht, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        have hi := (_root_.Aux.M11PartE.union_map_subset _ _ _).mp
          (ih n ys n' all ⟨ht, htail, hn⟩)
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact he
        · exact hi q hq
    · next wrap work hx =>
      cases ht : compile_each (n + bvl_to_bvi_namespaces) cs with
      | mk n' ys =>
        simp only [ht, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        have hnext : all n := by
          have hk := _root_.Aux.M11PartE.compile_each_mono (n + bvl_to_bvi_namespaces) cs
          rw [ht] at hk
          apply hn n
          refine ⟨0, by simp, ?_⟩
          rw [bvl_to_bvi_namespaces] at hk
          omega
        have hn' : HOL.SUBSET
            (fun x => ∃ k, x = n + bvl_to_bvi_namespaces + k * bvl_to_bvi_namespaces ∧ x < n') all := by
          rintro x ⟨k, rfl, hk⟩
          apply hn _
          refine ⟨k + 1, ?_, hk⟩
          simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        have hi := (_root_.Aux.M11PartE.union_map_subset _ _ _).mp
          (ih _ ys n' all ⟨ht, htail, hn'⟩)
        have hb := compile_exp_code_labels loc n arity e wrap work hx
        intro q hq k hk
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (hb.1 k hk).elim (he k) (fun h => by
            rcases h with h | h
            · exact h ▸ hnext
            · contradiction)
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact (hb.2 k hk).elim (he k) (fun h => by
              rcases h with h | h
              · exact h ▸ hnext
              · contradiction)
          · exact hi q hq k hk

/- HOL4: ∀b n c n2 c2.
    compile_prog b n c = (n2,c2) ∧ BIGUNION (set (MAP (get_code_labels ∘ FST ∘ SND ∘ SND) c)) ⊆ all ∧
    {n + k * bvl_to_bvi_namespaces | k | n + k * bvl_to_bvi_namespaces < n2} ⊆ all ⇒
    BIGUNION (set (MAP (get_code_labels ∘ FST ∘ SND ∘ SND) c2)) ⊆ all -/
theorem compile_prog_good_code_labels : ∀ (b : Prop) (n : Nat)
  (c c2 : List (Nat × Nat × bvi.exp × backend_common.metadata)) (n2 : Nat) (all : HOL.set Nat),
  bvi_tmc.compile_prog b n c = (n2, c2) ∧
      HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (List.map (fun q => bviProps.get_code_labels q.snd.snd.fst) c))) all ∧
        HOL.SUBSET (fun x => ∃ k, x = n + k * backend_common.bvl_to_bvi_namespaces ∧ x < n2) all →
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (List.map (fun q => bviProps.get_code_labels q.snd.snd.fst) c2))) all := by
  rintro b n c c2 n2 all ⟨hc, hl, hn⟩
  by_cases hb : b
  · rw [compile_prog, if_pos hb] at hc
    exact compile_each_good_code_labels n c c2 n2 all ⟨hc, hl, hn⟩
  · rw [compile_prog, if_neg hb] at hc
    cases hc
    exact hl

/- HOL4: ∀next xs next' ys. compile_each next xs = (next',ys) ∧ MEM x (MAP FST xs) ⇒ MEM x (MAP FST ys) -/
theorem compile_each_keeps_names : ∀ (next : Nat)
  (xs : List (Nat × Nat × bvi.exp × backend_common.metadata)) (next' : Nat)
  (ys : List (Nat × Nat × bvi.exp × backend_common.metadata)) (x : Nat),
  bvi_tmc.compile_each next xs = (next', ys) ∧ x ∈ List.map Prod.fst xs → x ∈ List.map Prod.fst ys := by
  intro next xs
  induction xs generalizing next with
  | nil => simp
  | cons q xs ih =>
    rcases q with ⟨loc, arity, e, md⟩
    rintro next' ys x ⟨hc, hx⟩
    simp only [compile_each] at hc
    split at hc
    · next he =>
        cases ht : compile_each next xs with
        | mk n zs =>
          simp only [ht, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [List.map_cons, List.mem_cons] at hx ⊢
          exact hx.imp_right (fun h => ih next n zs x ⟨ht, h⟩)
    · next wrap work he =>
        cases ht : compile_each (next + bvl_to_bvi_namespaces) xs with
        | mk n zs =>
          simp only [ht, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [List.map_cons, List.mem_cons] at hx ⊢
          exact hx.elim Or.inl (fun h => Or.inr (Or.inr (ih _ n zs x ⟨ht, h⟩)))

/- HOL4: ∀b next xs next' ys. compile_prog b next xs = (next',ys) ∧ MEM x (MAP FST xs) ⇒ MEM x (MAP FST ys) -/
theorem compile_prog_keeps_names : ∀ (b : Prop) (next : Nat)
  (xs : List (Nat × Nat × bvi.exp × backend_common.metadata)) (next' : Nat)
  (ys : List (Nat × Nat × bvi.exp × backend_common.metadata)) (x : Nat),
  bvi_tmc.compile_prog b next xs = (next', ys) ∧ x ∈ List.map Prod.fst xs → x ∈ List.map Prod.fst ys := by
  rintro b next xs next' ys x ⟨hc, hx⟩
  by_cases hb : b
  · rw [compile_prog, if_pos hb] at hc
    exact compile_each_keeps_names next xs next' ys x ⟨hc, hx⟩
  · rw [compile_prog, if_neg hb] at hc
    cases hc
    exact hx

end bvi_tmcProof

