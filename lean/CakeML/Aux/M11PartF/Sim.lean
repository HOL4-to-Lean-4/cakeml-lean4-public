import CakeML.Aux.M11PartF.Stubs
import CakeML.Aux.M11PartF.Compile
import CakeML.Aux.M3PartA.Unification
import CakeML.Compiler.Backend.Semantics.BvlProps
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Compiler.Backend.Proofs.BvlHandleProof
import CakeML.Compiler.Backend.Proofs.BviLetProof

/-! The simulation between BVL and BVI evaluation, over an abstract value translation `adj` and an
abstract well-formedness predicate `ok` (the ones of `BvlToBviProof` satisfy the equations below). -/
open Classical
noncomputable section
namespace Aux.M11PartF
open HOL bvl_to_bvi backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
set_option maxRecDepth 4096

abbrev V := bvlSem.v
abbrev Refs := HOL.fmap Nat (bvlSem.ref bvlSem.v)
abbrev Adj := (Nat → Nat) → V → V
abbrev OK := Refs → V → Prop

structure Eqs (adj : Adj) (ok : OK) : Prop where
  num : ∀ b i, adj b (.Number i) = .Number i
  w64 : ∀ b i, adj b (.Word64 i) = .Word64 i
  ref : ∀ b l r, adj b (.RefPtr l r) = .RefPtr l (b r)
  code : ∀ b c, adj b (.CodePtr c) = .CodePtr (nm c)
  block : ∀ b t vs, adj b (.Block t vs) = .Block t (vs.map (adj b))
  okref : ∀ rs l r, ok rs (.RefPtr l r) ↔ FDOM rs r
  okblock : ∀ rs t vs, ok rs (.Block t vs) ↔ ∀ v, v ∈ vs → ok rs v
  oknum : ∀ rs i, ok rs (.Number i)
  okw64 : ∀ rs i, ok rs (.Word64 i)
  okcode : ∀ rs i, ok rs (.CodePtr i)

/-- `names_ok` of `BvlToBviProof` -/
def NOK {α β γ δ ε ζ : Type}
    (s_code : HOL.num_map α) (t_code : HOL.num_map β)
    (s_oracle : Nat → (Nat × γ) × List (δ × ε × bvl.exp × ζ)) : Prop :=
  (∀ n k prog, s_oracle n = (k, prog) →
    ∀ p ∈ prog, let (_, _, e, _) := p; bvl_handleProof.handle_ok [e]) ∧
    let next := (s_oracle 0).1.1
  ∀ n, sptree.domain t_code n ∧ backend_common.bvl_num_stubs ≤ n →
    if n % backend_common.bvl_to_bvi_namespaces = 1 then
      n < backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces * next
    else
      n % backend_common.bvl_to_bvi_namespaces = 0 ∧
        (n - backend_common.bvl_num_stubs) / backend_common.bvl_to_bvi_namespaces ∈ sptree.domain s_code

/-- `state_rel` of `BvlToBviProof` -/
structure SR {κ φ : Type} (adj : Adj) (b : Nat → Nat)
    (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) : Prop where
  inj : HOL.INJ b (HOL.FDOM s.refs) (HOL.FDOM t.refs)
  refs : (∀ k, match HOL.FLOOKUP s.refs k with
    | none => True
    | some (.ValueArray vs) => HOL.FLOOKUP t.refs (b k) = some (.ValueArray (vs.map (adj b)))
    | some (.ByteArray fl bs) => HOL.FLOOKUP t.refs (b k) = some (.ByteArray fl bs)
    | some (.Thunk m v) => HOL.FLOOKUP t.refs (b k) = some (.Thunk m (adj b v))
    | some (.MutBlock tg fin l c r) => HOL.FLOOKUP t.refs (b k) = some (.MutBlock tg fin l c r))
  ffi : s.ffi = t.ffi
  global : (∀ p, t.global = some p →
    p ∉ IMAGE b (HOL.FDOM s.refs) ∧
    (∃ z, HOL.FLOOKUP t.refs p = some (.ValueArray
      (.Number (Int.ofNat (s.globals.length + 1)) ::
        (s.globals.map (fun x => misc.the (.Number 0) (x.map (adj b))) ++
          List.replicate (z - (s.globals.length + 1)) (.Number 0)))) ∧
      s.globals.length + 1 ≤ z))
  clock : s.clock = t.clock
  oracle : t.compile_oracle = backendProps.state_co bvl_to_bvi.compile_inc s.compile_oracle
  compile : s.compile = backendProps.state_cc bvl_to_bvi.compile_inc t.compile
  allocGlobal : sptree.lookup bvl_to_bvi.AllocGlobal_location t.code =
    some (bvl_to_bvi.AllocGlobal_code.1, bvl_to_bvi.AllocGlobal_code.2,
      Metadata (mlstring.mlit "AllocGlobal") [Stub])
  listLength : sptree.lookup bvl_to_bvi.ListLength_location t.code =
    some (bvl_to_bvi.ListLength_code.1, bvl_to_bvi.ListLength_code.2,
      Metadata (mlstring.mlit "ListLength") [Stub])
  fromListByte : sptree.lookup bvl_to_bvi.FromListByte_location t.code =
    some (bvl_to_bvi.FromListByte_code.1, bvl_to_bvi.FromListByte_code.2,
      Metadata (mlstring.mlit "FromListByte") [Stub])
  toListByte : sptree.lookup bvl_to_bvi.ToListByte_location t.code =
    some (bvl_to_bvi.ToListByte_code.1, bvl_to_bvi.ToListByte_code.2,
      Metadata (mlstring.mlit "ToListByte") [Stub])
  sumListLength : sptree.lookup bvl_to_bvi.SumListLength_location t.code =
    some (bvl_to_bvi.SumListLength_code.1, bvl_to_bvi.SumListLength_code.2,
      Metadata (mlstring.mlit "SumListLength") [Stub])
  concatByte : sptree.lookup bvl_to_bvi.ConcatByte_location t.code =
    some (bvl_to_bvi.ConcatByte_code.1, bvl_to_bvi.ConcatByte_code.2,
      Metadata (mlstring.mlit "ConcatByte") [Stub])
  names : NOK s.code t.code s.compile_oracle
  ptr : t.ptr_eq_oracle = s.ptr_eq_oracle
  code : (∀ name arity exp md, sptree.lookup name s.code = some (arity, exp, md) →
    ∃ n, let (c1, aux1, _) := bvl_to_bvi.compile_exps n [exp]
      sptree.lookup (backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces * name) t.code =
          some (arity, bvi_let.compile_exp (c1.headD (.Var 0)), md) ∧
        (∀ p ∈ misc.append aux1, ∃ md,
          sptree.lookup p.1 t.code = some (p.2.1, p.2.2, md)) ∧
        bvl_handleProof.handle_ok [exp])

/-- `state_ok` of `BvlToBviProof` -/
def SOK {κ φ : Type} (ok : OK) (s : bvlSem.state κ φ) : Prop :=
  (∀ x ∈ s.globals, match x with
    | none => True
    | some v => ok s.refs v) ∧
  (∀ k, match HOL.FLOOKUP s.refs k with
    | none => True
    | some (.ValueArray vs) => ∀ v ∈ vs, ok s.refs v
    | some (.ByteArray _ _) => True
    | some (.Thunk _ v) => ok s.refs v
    | some (.MutBlock _ _ _ _ _) => True)

abbrev Inst {μ : Type} (l : AuxCode) (c : HOL.num_map (Nat × bvi.exp × μ)) : Prop :=
  ∀ p ∈ l, ∃ md, sptree.lookup p.1 c = some (p.2.1,p.2.2,md)

abbrev BVLres := semanticPrimitives.result (List V) V

abbrev mres (adj : Adj) (b : Nat → Nat) (r : BVLres) : bviSem.bvi_result :=
  semanticPrimitivesProps.map_result (List.map (adj b)) (fun v => .Exn (adj b v)) r

def resok (ok : OK) (rs : Refs) : BVLres → Prop
  | .Rval vs => ∀ v ∈ vs, ok rs v
  | .Rerr (.Rraise v) => ok rs v
  | _ => True

/-- the BVI run `ys` simulates the outcome `(res,s2)` -/
def Out {κ φ : Type} (adj : Adj) (rs : Refs) (b1 : Nat → Nat) (ys : List bvi.exp) (E : List V)
    (t1 : bviSem.state κ φ) (res : BVLres) (s2 : bvlSem.state (Nat × κ) φ) : Prop :=
  ∃ t2 b2 c, bviSem.evaluate (ys,E,bviProps.inc_clock c t1) = (mres adj b2 res,t2) ∧
    SR adj b2 s2 t2 ∧ (∀ a, FDOM rs a → b1 a = b2 a)

def Sim {κ φ : Type} (adj : Adj) (ok : OK) (xs : List bvl.exp) (env : List V)
    (s1 : bvlSem.state (Nat × κ) φ) : Prop :=
  ∀ n ys l n2 res s2 (t1 : bviSem.state κ φ) b1,
    bvlSem.evaluate (xs,env,s1) = (res,s2) → res ≠ Rerr (Rabort Rtype_error) →
    CL n xs ys l n2 → SR adj b1 s1 t1 → SOK ok s1 → (∀ v ∈ env, ok s1.refs v) →
    Inst l t1.code → bvl_handleProof.handle_ok xs → IS_SOME t1.global →
    Out adj s1.refs b1 ys (env.map (adj b1)) t1 res s2

/-- facts about well-formedness, proved in `BvlToBviProof` -/
structure EvalOk (κ φ : Type) (ok : OK) : Prop where
  evOk : ∀ xs env (s : bvlSem.state κ φ) res t,
    bvlSem.evaluate (xs,env,s) = (res,t) ∧ SOK ok s ∧ (∀ v ∈ env, ok s.refs v) →
    SOK ok t ∧ resok ok t.refs res ∧ ∀ v ∈ env, ok t.refs v
  mono : ∀ xs env (s t : bvlSem.state κ φ) res v,
    bvlSem.evaluate (xs,env,s) = (res,t) → ok s.refs v → ok t.refs v

/-- the treatment of primitive operations -/
def OpSim (κ φ : Type) (adj : Adj) (ok : OK) : Prop :=
  ∀ op (c : List bvi.exp) (vs : List V) (E : List V) (t0 t : bviSem.state κ φ)
    (s : bvlSem.state (Nat × κ) φ) b,
    SR adj b s t → SOK ok s → (∀ v ∈ vs, ok s.refs v) → IS_SOME t.global → c.length = vs.length →
    bviSem.evaluate (c,E,t0) = (Rval (vs.map (adj b)),t) →
    (∀ q s2, bvlSem.do_app op vs.reverse s = Rval (q,s2) →
      Out adj s.refs b [compile_op op c] E t0 (Rval [q]) s2) ∧
    (∀ a, bvlSem.do_app op vs.reverse s = Rerr (Rabort a) → a ≠ Rtype_error →
      Out adj s.refs b [compile_op op c] E t0 (Rerr (Rabort a)) s)

section
variable {κ φ : Type} {adj : Adj} {ok : OK}

theorem Eqs.ok_adj (F : Eqs adj ok) (rs : Refs) (b1 b2 : Nat → Nat)
    (h : ∀ a, FDOM rs a → b1 a = b2 a) : ∀ n (v : V), sizeOf v ≤ n → ok rs v → adj b1 v = adj b2 v := by
  intro n
  induction n with
  | zero => intro v hv; cases v <;> simp at hv
  | succ n ih =>
    intro v hv hk
    cases v with
    | Number i => rw [F.num,F.num]
    | Word64 i => rw [F.w64,F.w64]
    | CodePtr i => rw [F.code,F.code]
    | RefPtr l r => rw [F.ref,F.ref,h r ((F.okref rs l r).1 hk)]
    | Block t vs =>
      rw [F.block,F.block]
      congr 1
      apply List.map_congr_left
      intro v hm
      refine ih v ?_ ((F.okblock rs t vs).1 hk v hm)
      have := List.sizeOf_lt_of_mem hm
      simp at hv
      omega

theorem Eqs.adj_eq (F : Eqs adj ok) {rs : Refs} {b1 b2 : Nat → Nat}
    (h : ∀ a, FDOM rs a → b1 a = b2 a) {v : V} (hk : ok rs v) : adj b1 v = adj b2 v :=
  F.ok_adj rs b1 b2 h _ v (Nat.le_refl _) hk

theorem Eqs.adj_map (F : Eqs adj ok) {rs : Refs} {b1 b2 : Nat → Nat}
    (h : ∀ a, FDOM rs a → b1 a = b2 a) {vs : List V} (hk : ∀ v ∈ vs, ok rs v) :
    vs.map (adj b1) = vs.map (adj b2) :=
  List.map_congr_left fun v hv => F.adj_eq h (hk v hv)

theorem Eqs.boolv (F : Eqs adj ok) (b : Nat → Nat) (p : Prop) :
    adj b (bvlSem.Boolv p) = bvlSem.Boolv p := by
  unfold bvlSem.Boolv; rw [F.block]; rfl

theorem Eqs.unit (F : Eqs adj ok) (b : Nat → Nat) : adj b bvlSem.Unit = bvlSem.Unit := by
  unfold bvlSem.Unit; rw [F.block]; rfl

theorem boolv_ne : bvlSem.Boolv True ≠ bvlSem.Boolv False := by
  unfold bvlSem.Boolv bool_to_tag
  rw [if_pos trivial,if_neg not_false]
  intro h
  injection h with h _
  exact absurd h (by decide)

theorem Eqs.boolv_eq (F : Eqs adj ok) (b : Nat → Nat) (p : Prop) (v : V)
    (h : bvlSem.Boolv p = v) : bvlSem.Boolv p = adj b v := by
  subst h; exact (F.boolv b p).symm

theorem HD_map {b : Nat → Nat} {vs : List V} (h : vs ≠ []) :
    HD (vs.map (adj b)) = adj b (HD vs) := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs => rfl

theorem inc_inc (a c : Nat) (t : bviSem.state κ φ) :
    bviProps.inc_clock a (bviProps.inc_clock c t) = bviProps.inc_clock (c+a) t := by
  simp only [bviProps.inc_clock]
  congr 1
  omega

theorem ev_add {ys : List bvi.exp} {E : List V} {t t' : bviSem.state κ φ} {r}
    (h : bviSem.evaluate (ys,E,t) = (r,t')) (hr : r ≠ Rerr (Rabort Rtimeout_error)) (k : Nat) :
    bviSem.evaluate (ys,E,bviProps.inc_clock k t) = (r,bviProps.inc_clock k t') :=
  bviProps.evaluate_add_clock _ _ _ _ _ ⟨h,hr⟩ k

/-- the enriched conclusion of a simulated run -/
structure After (adj : Adj) (ok : OK) (env : List V) (s1 : bvlSem.state (Nat × κ) φ)
    (t1 : bviSem.state κ φ) (b1 : Nat → Nat)
    (res : BVLres) (s2 : bvlSem.state (Nat × κ) φ) (t2 : bviSem.state κ φ) (b2 : Nat → Nat) : Prop where
  rel : SR adj b2 s2 t2
  agree : ∀ a, FDOM s1.refs a → b1 a = b2 a
  sok : SOK ok s2
  rok : resok ok s2.refs res
  eok : ∀ v ∈ env, ok s2.refs v
  glob : IS_SOME t2.global
  inst : ∀ l, Inst l t1.code → Inst l t2.code
  envEq : env.map (adj b1) = env.map (adj b2)
  dom : ∀ a, FDOM s1.refs a → FDOM s2.refs a
  okm : ∀ v, ok s1.refs v → ok s2.refs v

theorem Sim.use (F : Eqs adj ok) (G : EvalOk (Nat × κ) φ ok) {xs env} {s1 : bvlSem.state (Nat × κ) φ}
    (h : Sim adj ok xs env s1) {n ys l n2 res s2} {t1 : bviSem.state κ φ} {b1}
    (he : bvlSem.evaluate (xs,env,s1) = (res,s2)) (hr : res ≠ Rerr (Rabort Rtype_error))
    (hc : CL n xs ys l n2) (hs : SR adj b1 s1 t1) (hk : SOK ok s1) (hv : ∀ v ∈ env, ok s1.refs v)
    (hi : Inst l t1.code) (hh : bvl_handleProof.handle_ok xs) (hg : IS_SOME t1.global) :
    ∃ t2 b2 c, bviSem.evaluate (ys,env.map (adj b1),bviProps.inc_clock c t1) = (mres adj b2 res,t2) ∧
      After adj ok env s1 t1 b1 res s2 t2 b2 := by
  obtain ⟨t2,b2,c,e,r,a⟩ := h n ys l n2 res s2 t1 b1 he hr hc hs hk hv hi hh hg
  obtain ⟨k1,k2,k3⟩ := G.evOk _ _ _ _ _ ⟨he,hk,hv⟩
  refine ⟨t2,b2,c,e,r,a,k1,k2,k3,bviProps.evaluate_global_mono _ _ _ _ _ e hg,?_,F.adj_map a hv,?_,
    fun v => G.mono _ _ _ _ _ v he⟩
  · intro l hl p hp
    obtain ⟨md,hm⟩ := hl p hp
    refine ⟨md,?_⟩
    have := bviProps.evaluate_code_mono _ _ _ _ _ e
    exact Aux.M3PartA.lookup_subspt _ _ this _ _ hm
  · intro d hd
    exact (F.okref _ True d).1 (G.mono _ _ _ _ _ _ he ((F.okref _ True d).2 hd))

end
end Aux.M11PartF
