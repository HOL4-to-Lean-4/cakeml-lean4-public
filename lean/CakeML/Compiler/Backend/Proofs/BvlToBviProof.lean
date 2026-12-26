import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.Proofs.BvlHandleProof
import CakeML.Compiler.Backend.Proofs.BviLetProof
import CakeML.Compiler.Backend.Proofs.BvlInlineProof
import CakeML.Compiler.Backend.Proofs.BviTailrecProof
import CakeML.Compiler.Backend.Proofs.BviInlineProof
import CakeML.Compiler.Backend.Proofs.BviTmcProof
import CakeML.Compiler.Backend.Semantics.BvlSem
import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.Semantics.BviProps
import CakeML.Prelude.RichListSublist
import CakeML.Aux.M11PartB.Basic
import CakeML.Aux.M11PartB.Compiler
import CakeML.Aux.M11PartB.Runtime
import CakeML.Aux.M11PartB.Alloc
import CakeML.Aux.M11PartB.Bounds
import CakeML.Aux.M11PartB.Lists
import CakeML.Aux.M11PartF.NoMutcons
import CakeML.Aux.M11PartF.Labels
import CakeML.Aux.M11PartF.Pipeline
import CakeML.Aux.M11PartF.Stubs
import CakeML.Aux.M11PartF.Start
import CakeML.Aux.M11PartF.Observe
import CakeML.Aux.M11PartF.Install
open Classical
noncomputable section
namespace bvl_to_bviProof
open HOL bvl bvi bvlSem bvl_to_bvi backend_common backendProps misc mlstring

/- HOL4:
  (adjust_bv b (Number i) = Number i) /\
  (adjust_bv b (Word64 w) = Word64 w) /\
  (adjust_bv b (RefPtr l r) = RefPtr l (b r)) /\
  (adjust_bv b (CodePtr c) = CodePtr (num_stubs + nss * c)) /\
  (adjust_bv b (Block tag vs) = Block tag (MAP (adjust_bv b) vs)) -/
def adjust_bv (b : Nat → Nat) : bvlSem.v → bvlSem.v
  | .Number i => .Number i
  | .Word64 w => .Word64 w
  | .RefPtr l r => .RefPtr l (b r)
  | .CodePtr c => .CodePtr (backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces*c)
  | .Block tag vs => .Block tag (vs.map (adjust_bv b))

/- HOL4:
  (aux_code_installed [] t <=> T) /\
  (aux_code_installed ((name,arg_count,body)::rest) t <=>
     (?md. sptree$lookup name t = SOME (arg_count,body,md)) /\
     aux_code_installed rest t) -/
def aux_code_installed {α β γ : Type} (xs : List (Nat × α × β))
    (t : HOL.num_map (α × β × γ)) : Prop :=
  ∀ p ∈ xs, ∃ md, sptree.lookup p.1 t = some (p.2.1,p.2.2,md)

/- HOL4:
  names_ok s_code t_code s_oracle <=>
    (!n k prog. s_oracle n = (k,prog) ==>
                EVERY (\(name,arity,exp,md). handle_ok [exp]) prog) /\
    let next = FST (FST (s_oracle 0n)) in
      (!n. n IN sptree$domain t_code /\ num_stubs <= n ==>
           if in_ns_1 n then n < num_stubs + nss * next
           else in_ns_0 n /\
                (n - num_stubs) DIV bvl_to_bvi_namespaces IN sptree$domain s_code) -/
def names_ok {α β γ δ ε ζ : Type}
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

/- HOL4: state_rel b s t ⇔ INJ b (FDOM s.refs) (FDOM t.refs) ∧
  (∀k. FLOOKUP s.refs k = NONE ∨ matching value-array, byte-array, thunk or mut-block at b k)
  ∧ equal ffi and clock ∧ global pointer validity and translated global array
  ∧ translated compile oracle and compiler ∧ all generated runtime stubs installed
  ∧ names_ok s.code t.code s.compile_oracle ∧ equal pointer-equality oracles
  ∧ every source code entry compiles to the target entry with its auxiliary code installed. -/
def state_rel {κ φ : Type} (b : Nat → Nat)
    (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) : Prop :=
  HOL.INJ b (HOL.FDOM s.refs) (HOL.FDOM t.refs) ∧
  (∀ k, match HOL.FLOOKUP s.refs k with
    | none => True
    | some (.ValueArray vs) => HOL.FLOOKUP t.refs (b k) = some (.ValueArray (vs.map (adjust_bv b)))
    | some (.ByteArray fl bs) => HOL.FLOOKUP t.refs (b k) = some (.ByteArray fl bs)
    | some (.Thunk m v) => HOL.FLOOKUP t.refs (b k) = some (.Thunk m (adjust_bv b v))
    | some (.MutBlock tg fin l c r) => HOL.FLOOKUP t.refs (b k) = some (.MutBlock tg fin l c r)) ∧
  s.ffi = t.ffi ∧
  (∀ p, t.global = some p →
    p ∉ IMAGE b (HOL.FDOM s.refs) ∧
    (∃ z, HOL.FLOOKUP t.refs p = some (.ValueArray
      (.Number (Int.ofNat (s.globals.length + 1)) ::
        (s.globals.map (fun x => misc.the (.Number 0) (x.map (adjust_bv b))) ++
          List.replicate (z - (s.globals.length + 1)) (.Number 0)))) ∧
      s.globals.length + 1 ≤ z)) ∧
  s.clock = t.clock ∧
  t.compile_oracle = backendProps.state_co bvl_to_bvi.compile_inc s.compile_oracle ∧
  s.compile = backendProps.state_cc bvl_to_bvi.compile_inc t.compile ∧
  sptree.lookup bvl_to_bvi.AllocGlobal_location t.code =
    some (bvl_to_bvi.AllocGlobal_code.1, bvl_to_bvi.AllocGlobal_code.2,
      Metadata (mlit "AllocGlobal") [Stub]) ∧
  sptree.lookup bvl_to_bvi.ListLength_location t.code =
    some (bvl_to_bvi.ListLength_code.1, bvl_to_bvi.ListLength_code.2,
      Metadata (mlit "ListLength") [Stub]) ∧
  sptree.lookup bvl_to_bvi.FromListByte_location t.code =
    some (bvl_to_bvi.FromListByte_code.1, bvl_to_bvi.FromListByte_code.2,
      Metadata (mlit "FromListByte") [Stub]) ∧
  sptree.lookup bvl_to_bvi.ToListByte_location t.code =
    some (bvl_to_bvi.ToListByte_code.1, bvl_to_bvi.ToListByte_code.2,
      Metadata (mlit "ToListByte") [Stub]) ∧
  sptree.lookup bvl_to_bvi.SumListLength_location t.code =
    some (bvl_to_bvi.SumListLength_code.1, bvl_to_bvi.SumListLength_code.2,
      Metadata (mlit "SumListLength") [Stub]) ∧
  sptree.lookup bvl_to_bvi.ConcatByte_location t.code =
    some (bvl_to_bvi.ConcatByte_code.1, bvl_to_bvi.ConcatByte_code.2,
      Metadata (mlit "ConcatByte") [Stub]) ∧
  names_ok s.code t.code s.compile_oracle ∧
  t.ptr_eq_oracle = s.ptr_eq_oracle ∧
  (∀ name arity exp md, sptree.lookup name s.code = some (arity, exp, md) →
    ∃ n, let (c1, aux1, _) := bvl_to_bvi.compile_exps n [exp]
      sptree.lookup (backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces * name) t.code =
          some (arity, bvi_let.compile_exp (c1.headD (.Var 0)), md) ∧
        (∀ p ∈ misc.append aux1, ∃ md,
          sptree.lookup p.1 t.code = some (p.2.1, p.2.2, md)) ∧
        bvl_handleProof.handle_ok [exp])

namespace Aux
theorem vs_size_mem_lt (xs : List bvlSem.v) : ∀ x,
    x ∈ xs → bvlSem.v_size x < bvlSem.Aux.vs_size xs := by
  induction xs with
  | nil => intro x h; simp at h
  | cons y ys ih =>
    intro x h
    simp only [bvlSem.Aux.vs_size]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have hh := ih x h
      omega
end Aux

/- HOL4: (bv_ok refs (RefPtr l r) <=> r IN FDOM refs) /\
  (bv_ok refs (Block tag vs) <=> EVERY (bv_ok refs) vs) /\
  (bv_ok refs _ = T) -/
def bv_ok (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) : bvlSem.v → Prop
  | .RefPtr _ r => HOL.FDOM refs r
  | .Block _ vs => ∀ v, v ∈ vs → bv_ok refs v
  | _ => True
termination_by v => bvlSem.v_size v
decreasing_by
  all_goals
    simp_wf
    have hmem : v ∈ vs := by assumption
    have hlt := Aux.vs_size_mem_lt vs v hmem
    simp [bvlSem.v_size, bvlSem.Aux.vs_size]
    omega

/- HOL4: state_ok s ⇔
    EVERY (λx. case x of NONE => T | SOME v => bv_ok s.refs v) s.globals ∧
    ∀k. case FLOOKUP s.refs k of NONE => T
      | SOME (ValueArray vs) => EVERY (bv_ok s.refs) vs
      | SOME (ByteArray _ _) => T | SOME (Thunk _ v) => bv_ok s.refs v
      | SOME (MutBlock _ _ _ _ _) => T -/
def state_ok {κ φ : Type} (s : bvlSem.state κ φ) : Prop :=
  (∀ x ∈ s.globals, match x with
    | none => True
    | some v => bv_ok s.refs v) ∧
  (∀ k, match HOL.FLOOKUP s.refs k with
    | none => True
    | some (.ValueArray vs) => ∀ v ∈ vs, bv_ok s.refs v
    | some (.ByteArray _ _) => True
    | some (.Thunk _ v) => bv_ok s.refs v
    | some (.MutBlock _ _ _ _ _) => True)
/- HOL4: in_ns k n ⇔ n MOD bvl_to_bvi_namespaces = k -/
def in_ns (k n : Nat) : Prop := n % backend_common.bvl_to_bvi_namespaces = k
abbrev pipeline_state (α : Type) :=
  HOL.num_map (Nat × bvl.exp) × (Nat × (Nat × (Nat × (HOL.num_map (Nat × bvi.exp) × α))))

/- HOL4: full_cc c cc composes the BVL inlining, BVL-to-BVI, tail-recursion, TMC and BVI inlining compiler transformations. -/
/- HOL4: full_cc c cc = state_cc (compile_inc c.inline_size_limit c.split_main_at_seq c.exp_cut)
    (state_cc compile_inc
      (state_cc (bvi_tailrec$compile_prog c.do_tailrec)
        (state_cc (bvi_tmc$compile_prog c.do_tmc)
          (state_cc bvi_inline$compile_inc cc)))) -/
def full_cc {α β γ δ : Type} (c : bvl_to_bvi.config)
    (cc : α → List (Nat × Nat × bvi.exp × metadata) → Option (β × γ × δ)) :
    pipeline_state α → List (Nat × Nat × bvl.exp × metadata) →
      Option (β × γ × pipeline_state δ) := by
  let tr : Nat → List (Nat × Nat × bvi.exp × metadata) →
      Nat × List (Nat × Nat × bvi.exp × metadata) :=
    bvi_tailrec.compile_prog c.do_tailrec
  let tm : Nat → List (Nat × Nat × bvi.exp × metadata) →
      Nat × List (Nat × Nat × bvi.exp × metadata) :=
    bvi_tmc.compile_prog c.do_tmc
  exact backendProps.state_cc (bvl_inline.compile_inc c.inline_size_limit c.split_main_at_seq c.exp_cut)
    (backendProps.state_cc bvl_to_bvi.compile_inc
      (backendProps.state_cc tr (backendProps.state_cc tm
        (backendProps.state_cc bvi_inline.compile_inc cc))))

/- HOL4: full_co c co maps the full compiler oracle through the same sequence of incremental passes. -/
/- HOL4: full_co c co = state_co compile_inc
    (state_co (compile_prog c.do_tmc)
      (state_co (compile_prog c.do_tailrec) (state_co compile_inc
        (state_co (compile_inc c.inline_size_limit c.split_main_at_seq c.exp_cut) co)))) -/
def full_co {ι β : Type} (c : bvl_to_bvi.config)
    (co : ι → pipeline_state β × List (Nat × Nat × bvl.exp × metadata)) :
    ι → β × List (Nat × Nat × bvi.exp × metadata) := by
  let tr : Nat → List (Nat × Nat × bvi.exp × metadata) →
      Nat × List (Nat × Nat × bvi.exp × metadata) :=
    bvi_tailrec.compile_prog c.do_tailrec
  let tm : Nat → List (Nat × Nat × bvi.exp × metadata) →
      Nat × List (Nat × Nat × bvi.exp × metadata) :=
    bvi_tmc.compile_prog c.do_tmc
  exact backendProps.state_co bvi_inline.compile_inc
    (backendProps.state_co tm
      (backendProps.state_co tr
        (backendProps.state_co bvl_to_bvi.compile_inc
          (backendProps.state_co
            (bvl_inline.compile_inc c.inline_size_limit c.split_main_at_seq c.exp_cut) co))))
/- HOL4: adjust_bv x Unit = Unit -/
theorem adjust_bv_Unit (x : Nat → Nat) : adjust_bv x bvlSem.Unit = bvlSem.Unit := by
  simp [bvlSem.Unit, adjust_bv]

/- HOL4: adjust_bv x (Boolv b) = Boolv b -/
theorem adjust_bv_Boolv (x : Nat → Nat) (b : Prop) : adjust_bv x (bvlSem.Boolv b) = bvlSem.Boolv b := by
  simp [bvlSem.Boolv, adjust_bv]

/- HOL4: !xs ys.
      aux_code_installed (xs++ys) code ==>
      aux_code_installed xs code /\
      aux_code_installed ys code -/
theorem aux_code_installed_APPEND {α β γ : Type} (code : HOL.num_map (α × β × γ)) :
    ∀ xs ys, aux_code_installed (xs ++ ys) code →
    aux_code_installed xs code ∧ aux_code_installed ys code := by
  intro xs ys h
  exact ⟨fun p hp => h p (List.mem_append_left _ hp),
    fun p hp => h p (List.mem_append_right _ hp)⟩

/- HOL4: !x c1 c2. aux_code_installed x c1 /\ subspt c1 c2 ==>
              aux_code_installed x c2 -/
theorem aux_code_installed_subspt {α β γ : Type} : ∀ x (c1 c2 : HOL.num_map (α × β × γ)),
    aux_code_installed x c1 ∧ sptree.subspt c1 c2 → aux_code_installed x c2 := by
  intro x c1 c2 ⟨h, hs⟩ p hp
  obtain ⟨md, hm⟩ := h p hp
  exact ⟨md, _root_.Aux.M11PartB.lookup_subspt c1 c2 hs _ _ hm⟩

/- HOL4: !b s t m l n. state_rel b s t /\ FLOOKUP s.refs n = SOME (ByteArray m l)
  ==> FLOOKUP t.refs (b n) = SOME (ByteArray m l) -/
theorem state_rel_FLOOKUP_byteArray {κ φ : Type} : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) m l n,
    state_rel b s t ∧ HOL.FLOOKUP s.refs n = some (.ByteArray m l) → HOL.FLOOKUP t.refs (b n) = some (.ByteArray m l) := by
  intro b s t m l n ⟨h, he⟩
  simpa only [he] using h.2.1 n

/- HOL4: state_rel b s t ∧
  FLOOKUP s.refs ptr = SOME (ValueArray vs) ⇒
    FLOOKUP t.refs (b ptr) = SOME (ValueArray (MAP (adjust_bv b) vs)) -/
theorem state_rel_FLOOKUP_valueArray {κ φ : Type} : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) ptr vs,
    state_rel b s t ∧ HOL.FLOOKUP s.refs ptr = some (.ValueArray vs) → HOL.FLOOKUP t.refs (b ptr) = some (.ValueArray (vs.map (adjust_bv b))) := by
  intro b s t ptr vs ⟨h, he⟩
  simpa only [he] using h.2.1 ptr

/- HOL4: state_rel b s t ∧
  FLOOKUP s.refs ptr = SOME (MutBlock tg fin l c r) ⇒
    FLOOKUP t.refs (b ptr) = SOME (MutBlock tg fin l c r) -/
theorem state_rel_FLOOKUP_MutBlock {κ φ : Type} : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) ptr tg fin l c r,
    state_rel b s t ∧ HOL.FLOOKUP s.refs ptr = some (.MutBlock tg fin l c r) → HOL.FLOOKUP t.refs (b ptr) = some (.MutBlock tg fin l c r) := by
  intro b s t ptr tg fin l c r ⟨h, he⟩
  simpa only [he] using h.2.1 ptr

/- HOL4: state_rel b s t ∧
  FLOOKUP s.refs ptr = SOME (Thunk m v) ⇒
    FLOOKUP t.refs (b ptr) = SOME (Thunk m (adjust_bv b v)) -/
theorem state_rel_FLOOKUP_Thunk {κ φ : Type} : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) ptr m v,
    state_rel b s t ∧ HOL.FLOOKUP s.refs ptr = some (.Thunk m v) → HOL.FLOOKUP t.refs (b ptr) = some (.Thunk m (adjust_bv b v)) := by
  intro b s t ptr m v ⟨h, he⟩
  simpa only [he] using h.2.1 ptr

/- HOL4: !refs x refs2.
      bv_ok refs x /\ FDOM refs SUBSET FDOM refs2 ==> bv_ok refs2 x -/
theorem bv_ok_SUBSET_IMP : ∀ refs x refs2,
    bv_ok refs x ∧ HOL.SUBSET (HOL.FDOM refs) (HOL.FDOM refs2) → bv_ok refs2 x := by
  intro refs x
  induction x using bv_ok.induct <;> simp_all [bv_ok, HOL.SUBSET]

/- HOL4: bv_ok refs Unit -/
theorem bv_ok_Unit : ∀ refs, bv_ok refs bvlSem.Unit := by
  intro refs
  simp [bvlSem.Unit, bv_ok]

/- HOL4: bv_ok refs (Boolv b) -/
theorem bv_ok_Boolv : ∀ refs b, bv_ok refs (bvlSem.Boolv b) := by
  intro refs b
  simp [bvlSem.Boolv, bv_ok]

/- HOL4: !b2 a1 b3.
      bv_ok refs a1 /\
      (!a. a IN FDOM refs ==> b2 a = b3 a) ==>
      (adjust_bv b2 a1 = adjust_bv b3 a1) -/
theorem bv_ok_IMP_adjust_bv_eq (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) : ∀ b2 a1 b3,
    bv_ok refs a1 ∧ (∀ a, HOL.FDOM refs a → b2 a = b3 a) →
    adjust_bv b2 a1 = adjust_bv b3 a1 := by
  intro b2 a1
  induction a1 using bv_ok.induct <;>
    simp_all [bv_ok, adjust_bv]
  rename_i x _ _
  cases x <;> simp_all [adjust_bv]
  rename_i a _ h
  exact False.elim (h a Iff.rfl)

/- HOL4: (state_ok (dec_clock n s) = state_ok s) /\
    ((dec_clock n s).refs = s.refs) -/
theorem evaluate_ok_lemma {κ φ : Type} (n : Nat) (s : bvlSem.state κ φ) :
    (state_ok (bvlSem.dec_clock n s) = state_ok s) ∧ (bvlSem.dec_clock n s).refs = s.refs := by
  exact ⟨rfl, rfl⟩

/- HOL4: (bvlSem$evaluate (xs,env,s) = (res,t)) ==>
    (bv_ok s.refs a1 ==> bv_ok t.refs a1) /\
    (EVERY (bv_ok s.refs) as ==> EVERY (bv_ok t.refs) as) -/
theorem evaluate_IMP_bv_ok {κ φ : Type} xs env (s t : bvlSem.state κ φ) res a1 as_ :
    bvlSem.evaluate (xs,env,s) = (res,t) →
    (bv_ok s.refs a1 → bv_ok t.refs a1) ∧
    (HOL.EVERY (bv_ok s.refs) as_ → HOL.EVERY (bv_ok t.refs) as_) := by
  intro h
  have mono (v) (hv : bv_ok s.refs v) : bv_ok t.refs v :=
    bv_ok_SUBSET_IMP s.refs v t.refs ⟨hv, bvlProps.evaluate_refs_SUBSET xs env s res t h⟩
  refine ⟨mono a1, ?_⟩
  induction as_ with
  | nil => exact id
  | cons a as_ ih => exact fun h => ⟨mono a h.1, ih h.2⟩

/- HOL4: ∀v x. v_to_list v = SOME x ∧
         bv_ok refs v ⇒
         EVERY (bv_ok refs) x -/
theorem v_to_list_ok (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) : ∀ v x,
    bvlSem.v_to_list v = some x ∧ bv_ok refs v → HOL.EVERY (bv_ok refs) x := by
  intro v
  induction v using bvlSem.v_to_list.induct <;>
    simp_all [bvlSem.v_to_list, bv_ok, HOL.EVERY]
  all_goals split <;> simp_all [HOL.EVERY]

/- HOL4: !xs. EVERY (bv_ok refs) xs ==> bv_ok refs (list_to_v xs) -/
theorem list_to_v_ok : ∀ (xs : List bvlSem.v) (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)), (∀ x ∈ xs, bv_ok refs x) → bv_ok refs (bvlSem.list_to_v xs) := by
  intro xs refs
  induction xs with
  | nil => simp [bvlSem.list_to_v, bv_ok]
  | cons x xs ih =>
    intro h
    simp only [bvlSem.list_to_v, bv_ok]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact h v (by simp)
    · exact ih (fun y hy => h y (by simp [hy]))

/- HOL4: !xs ys.
     bv_ok refs (list_to_v xs) /\
     bv_ok refs (list_to_v ys) ==>
       bv_ok refs (list_to_v (xs ++ ys)) -/
theorem list_to_v_ok_APPEND : ∀ (xs ys : List bvlSem.v) (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)), bv_ok refs (bvlSem.list_to_v xs) ∧ bv_ok refs (bvlSem.list_to_v ys) → bv_ok refs (bvlSem.list_to_v (xs ++ ys)) := by
  intro xs ys refs
  induction xs with
  | nil => exact fun h => h.2
  | cons x xs ih =>
    simp only [List.cons_append, bvlSem.list_to_v, bv_ok]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact fun h => ⟨h.1.1, ih ⟨h.1.2, h.2⟩⟩

/- HOL4: ∀parts m n r q rs.
    do_build m n parts r.refs = (q,rs) ∧
    state_ok r ∧ (∀k. bv_ok r.refs (m k)) ⇒
    state_ok (r with refs := rs) ∧ bv_ok rs q -/
theorem do_build_ok {κ φ : Type} : ∀ parts m n (r : bvlSem.state κ φ) q rs,
    bvlSem.do_build m n parts r.refs = (q,rs) ∧ state_ok r ∧ (∀ k, bv_ok r.refs (m k)) →
    state_ok {r with refs := rs} ∧ bv_ok rs q := by
  have byteok (r : bvlSem.state κ φ) p fl ws (hs : state_ok r) :
      state_ok {r with refs := HOL.FUPDATE r.refs (p,.ByteArray fl ws)} := by
    have mono (v) (h : bv_ok r.refs v) :
        bv_ok (HOL.FUPDATE r.refs (p,.ByteArray fl ws)) v :=
      bv_ok_SUBSET_IMP _ _ _ ⟨h,_root_.Aux.M11PartB.fdom_update_subset _ _ _⟩
    constructor
    · intro x hx
      have h := hs.1 x hx
      cases x with
      | none => trivial
      | some v => exact mono v h
    · intro k
      by_cases hk : k = p
      · simp only [_root_.Aux.M11PartB.flookup_update,if_pos hk]
      · simp only [_root_.Aux.M11PartB.flookup_update,if_neg hk]
        have h := hs.2 k
        cases he : HOL.FLOOKUP r.refs k with
        | none => trivial
        | some ref =>
          cases ref <;> simp only [he] at h
          all_goals first
            | trivial
            | exact mono _ h
            | exact fun v hv => mono v (h v hv)
  intro parts
  induction parts with
  | nil =>
    intro m n r q rs ⟨h,hs,hm⟩
    cases h
    exact ⟨hs,hm _⟩
  | cons p ps ih =>
    intro m n r q rs ⟨h,hs,hm⟩
    have step (v refs) (he : bvlSem.do_part m p r.refs = (v,refs))
        (hs' : state_ok {r with refs := refs}) (hv : bv_ok refs v)
        (mono : ∀ x, bv_ok r.refs x → bv_ok refs x) :
        state_ok {r with refs := rs} ∧ bv_ok rs q := by
      apply ih (HOL.UPDATE n v m) (n+1) {r with refs := refs} q rs
      refine ⟨?_,hs',?_⟩
      · simpa only [bvlSem.do_build,he] using h
      · intro k
        simp only [HOL.UPDATE]
        split <;> first | exact hv | exact mono _ (hm k)
    cases p with
    | Int i => exact step (.Number i) r.refs rfl hs (by simp [bv_ok]) (fun _ h => h)
    | W64 w => exact step (.Word64 w) r.refs rfl hs (by simp [bv_ok]) (fun _ h => h)
    | Con tag ns =>
      apply step (.Block tag (ns.map m)) r.refs rfl hs ?_ (fun _ h => h)
      simp only [bv_ok]
      intro v hv
      obtain ⟨k,_,rfl⟩ := List.mem_map.1 hv
      exact hm k
    | Str str =>
      let ptr := HOL.LEAST (fun ptr => ¬ ptr ∈ HOL.FDOM r.refs)
      let ws : List HOL.word8 := (mlstring.explode str).map (HOL.n2w ∘ HOL.ORD)
      refine step (.RefPtr True ptr) (HOL.FUPDATE r.refs (ptr,.ByteArray True ws))
        rfl (byteok r ptr True ws hs) ?_ ?_
      · simp [bv_ok,HOL.FDOM,HOL.FUPDATE]
      · intro v hv
        exact bv_ok_SUBSET_IMP _ _ _ ⟨hv,_root_.Aux.M11PartB.fdom_update_subset _ _ _⟩

/- HOL4: state_ok s /\ FLOOKUP s.refs pointer = SOME (ValueArray values) ==>
  EVERY (bv_ok s.refs) values -/
theorem state_ok_value_array_lookup {κ φ : Type} (s : bvlSem.state κ φ) pointer values :
    state_ok s ∧ HOL.FLOOKUP s.refs pointer = some (.ValueArray values) →
    HOL.EVERY (bv_ok s.refs) values := by
  intro ⟨hs, hl⟩
  have h := hs.2 pointer
  rw [hl] at h
  exact (_root_.Aux.M11PartB.every_iff _ _).2 h

/- HOL4: state_ok s /\ pointer IN FDOM s.refs /\ EVERY (bv_ok s.refs) values ==>
  state_ok (s with refs := s.refs |+ (pointer,ValueArray values)) -/
theorem state_ok_value_array_update {κ φ : Type} (s : bvlSem.state κ φ) pointer values :
    state_ok s ∧ HOL.FDOM s.refs pointer ∧ HOL.EVERY (bv_ok s.refs) values →
    state_ok {s with refs := HOL.FUPDATE s.refs (pointer,.ValueArray values)} := by
  intro ⟨hs,_,hv⟩
  have mono (v) (h : bv_ok s.refs v) :
      bv_ok (HOL.FUPDATE s.refs (pointer,.ValueArray values)) v :=
    bv_ok_SUBSET_IMP _ _ _ ⟨h, _root_.Aux.M11PartB.fdom_update_subset _ _ _⟩
  constructor
  · intro x hx
    have h := hs.1 x hx
    cases x with
    | none => trivial
    | some v => exact mono v h
  · intro k
    by_cases hk : k = pointer
    · subst k
      simp only [_root_.Aux.M11PartB.flookup_update, if_pos rfl]
      intro v hmem
      exact mono v ((_root_.Aux.M11PartB.every_iff _ _).1 hv v hmem)
    · simp only [_root_.Aux.M11PartB.flookup_update, if_neg hk]
      have h := hs.2 k
      cases he : HOL.FLOOKUP s.refs k with
      | none => trivial
      | some ref =>
        cases ref <;> simp only [he] at h
        all_goals first
          | trivial
          | exact mono _ h
          | exact fun v hv => mono v (h v hv)

/- HOL4: state_ok r /\ EVERY (bv_ok r.refs) a /\
  (do_app op a r = Rval (q,t)) ==>
  state_ok t /\ bv_ok t.refs q -/
theorem do_app_ok_lemma {κ φ : Type} (r : bvlSem.state κ φ) a op q t :
    state_ok r ∧ HOL.EVERY (bv_ok r.refs) a ∧ bvlSem.do_app op a r = .Rval (q,t) →
    state_ok t ∧ bv_ok t.refs q := by
  set_option maxHeartbeats 4000000 in
    intro ⟨hs,ha,he⟩
    have reflstate (s : bvlSem.state κ φ) (h : s.refs = r.refs) (g : s.globals = r.globals) : state_ok s := by
      simpa only [state_ok,h,g] using hs
    have upd (k : Nat) (ref : bvlSem.ref bvlSem.v)
        (hr : match ref with
          | .ValueArray vs => ∀ v ∈ vs, bv_ok r.refs v
          | .Thunk _ v => bv_ok r.refs v
          | _ => True) :
        state_ok {r with refs := HOL.FUPDATE r.refs (k,ref)} := by
      have mono (v) (hv : bv_ok r.refs v) : bv_ok (HOL.FUPDATE r.refs (k,ref)) v :=
        bv_ok_SUBSET_IMP _ _ _ ⟨hv,_root_.Aux.M11PartB.fdom_update_subset _ _ _⟩
      constructor
      · intro x hx
        cases x with
        | none => trivial
        | some v => exact mono _ (hs.1 _ hx)
      · intro p
        by_cases hp : p=k
        · subst p
          rw [_root_.Aux.M11PartB.flookup_update,if_pos rfl]
          cases ref <;> first | trivial | exact mono _ hr | exact fun v hv => mono _ (hr v hv)
        · rw [_root_.Aux.M11PartB.flookup_update,if_neg hp]
          have hh := hs.2 p
          cases h : HOL.FLOOKUP r.refs p with
          | none => trivial
          | some ref =>
            cases ref <;> simp only [h] at hh
            all_goals first | trivial | exact mono _ hh | exact fun v hv => mono _ (hh v hv)
    have intok op a v (h : bvlSem.do_int_app op a = some v) : bv_ok r.refs v := by
      simp only [bvlSem.do_int_app,HOL.OPTION_MAP,Option.map] at h
      repeat' first
        | contradiction
        | split at h
        | (solve | (cases h; simp [bv_ok,bvlSem.Boolv]))
    have wordok op a v (h : bvlSem.do_word_app op a = some v) : bv_ok r.refs v := by
      unfold bvlSem.do_word_app at h
      repeat' first
        | contradiction
        | split at h
        | (solve | (cases h; simp [bv_ok,bvlSem.Boolv]))
    have elmem {α : Type} [Nonempty α] (xs : List α) n (hn : n < xs.length) : EL n xs ∈ xs := by
      induction n generalizing xs with
      | zero => cases xs <;> simp_all [HOL.EL,HOL.HD]
      | succ n ih =>
        cases xs with
        | nil => simp_all
        | cons x xs => exact List.mem_cons_of_mem _ (ih xs (by simpa using hn))
    have elok xs n (hx : ∀ v ∈ xs, bv_ok r.refs v) (hn : n < xs.length) : bv_ok r.refs (EL n xs) :=
      hx _ (elmem xs n hn)
    have arrok k xs (hl : FLOOKUP r.refs k = some (.ValueArray xs)) : ∀ v ∈ xs, bv_ok r.refs v := by
      simpa only [hl] using hs.2 k
    have sliceok xs n m (h : ∀ v ∈ xs, bv_ok r.refs v) :
        ∀ v ∈ TAKE n (DROP m xs), bv_ok r.refs v := by
      intro v hv
      exact h v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
    have copyok xs off len dst ys (hc : semanticPrimitives.copy_array (xs,off) len dst = some ys)
        (hx : ∀ v ∈ xs, bv_ok r.refs v)
        (hd : ∀ ds i, dst = some (ds,i) → ∀ v ∈ ds, bv_ok r.refs v) :
        ∀ v ∈ ys, bv_ok r.refs v := by
      cases dst with
      | none =>
        simp only [semanticPrimitives.copy_array] at hc
        split at hc
        · contradiction
        · cases hc; exact sliceok _ _ _ hx
      | some dst =>
        rcases dst with ⟨ds,i⟩
        simp only [semanticPrimitives.copy_array] at hc
        split at hc
        · contradiction
        · split at hc
          · contradiction
          · cases hc
            intro v hv
            rcases List.mem_append.1 hv with hv | hv
            · rcases List.mem_append.1 hv with hv | hv
              · exact hd ds i rfl v (List.mem_of_mem_take hv)
              · exact sliceok _ _ _ hx v hv
            · exact hd ds i rfl v (List.mem_of_mem_drop hv)
    have globok n x (h : closSem.get_global n r.globals = some (some x)) : bv_ok r.refs x := by
      unfold closSem.get_global at h
      split at h
      · rename_i hn
        have hh := hs.1 _ (elmem r.globals n hn)
        rw [Option.some.inj h] at hh
        exact hh
      · contradiction
    have lupok {α : Type} (P : α → Prop) xs x n (hx : P x) (hs : ∀ v ∈ xs, P v) :
        ∀ v ∈ LUPDATE x n xs, P v := by
      induction n generalizing xs with
      | zero => cases xs <;> simp_all [HOL.LUPDATE]
      | succ n ih =>
        cases xs with
        | nil => simp [HOL.LUPDATE]
        | cons y ys =>
          simp only [HOL.LUPDATE,List.mem_cons,forall_eq_or_imp]
          exact ⟨hs y (by simp),ih ys (fun v hv => hs v (by simp [hv]))⟩
    have repok {α : Type} (P : α → Prop) x n (hx : P x) : ∀ v ∈ REPLICATE n x, P v := by
      induction n <;> simp_all [HOL.REPLICATE]
    have allok xs (h : EVERY (bv_ok r.refs) xs) : ∀ v ∈ xs, bv_ok r.refs v := (_root_.Aux.M11PartB.every_iff _ _).1 h
    have vlok v xs (he : v_to_list v = some xs) (hv : bv_ok r.refs v) : ∀ v ∈ xs, bv_ok r.refs v :=
      allok xs (v_to_list_ok r.refs v xs ⟨he,hv⟩)
    have appendok (xs ys : List bvlSem.v) (hx : ∀ v ∈ xs, bv_ok r.refs v) (hy : ∀ v ∈ ys, bv_ok r.refs v) :
        ∀ v ∈ (xs++ys), bv_ok r.refs v := by
      intro v hv
      exact (List.mem_append.1 hv).elim (hx v) (hy v)
    have numlt (i : Int) (n : Nat) (h : 0 ≤ i ∧ i < (n : Int)) : Num i < n := by
      have hi := Int.toNat_of_nonneg h.1
      rw [← hi]
      change Num (Int.ofNat i.toNat) < n
      rw [_root_.Aux.M11PartB.num_nat]
      omega
    have blockok tag xs (hx : ∀ v ∈ xs, bv_ok r.refs v) : bv_ok r.refs (.Block tag xs) := by
      simpa only [bv_ok] using hx
    cases op <;> simp only [bvlSem.do_app,bvlSem.do_install] at he
    all_goals
      repeat' first
        | contradiction
        | split at he
        | (solve | (cases he; constructor; exact hs; simp [bv_ok,bvlSem.Boolv,bvlSem.Unit]))
    all_goals cases he
    all_goals try simp only [HOL.EVERY,bv_ok,and_true,true_and] at ha
    all_goals repeat' rcases ha with ⟨h,ha⟩
    all_goals try (solve | (constructor; exact hs; apply intok; assumption))
    all_goals try (solve | (constructor; exact hs; apply wordok; assumption))
    all_goals try (solve | (constructor; exact reflstate _ rfl rfl; simp [bv_ok,bvlSem.Boolv,bvlSem.Unit]))
    all_goals try (solve | (constructor; apply upd; trivial; simp [bv_ok,bvlSem.Unit,HOL.FDOM,HOL.FUPDATE]))
    all_goals try (solve | (constructor; exact hs; apply globok; assumption))
    all_goals try (solve | (constructor; exact hs; apply elok; apply arrok; assumption; assumption))
    all_goals try (solve | (constructor; exact hs; apply elok; assumption; assumption))
    all_goals try (solve | (constructor; exact hs; apply elok; apply arrok; assumption; apply numlt; assumption))
    all_goals try (solve | (constructor; exact hs; apply elok; assumption; exact (by assumption : _ ∧ _).2))
    all_goals try (solve | (constructor; exact hs; change ∀ v ∈ _, bv_ok r.refs v; apply vlok; assumption; assumption))
    all_goals try (solve | (constructor; exact hs; change ∀ v ∈ _, bv_ok r.refs v; apply allok; assumption))
    all_goals try (solve | (constructor; apply upd; exact ha; simp [bv_ok,bvlSem.Unit,HOL.FDOM,HOL.FUPDATE]))
    all_goals try (solve | (constructor; apply upd; apply allok; assumption; simp [bv_ok,bvlSem.Unit,HOL.FDOM,HOL.FUPDATE]))
    all_goals try (solve | (constructor; apply upd; apply repok; assumption; simp [bv_ok,bvlSem.Unit,HOL.FDOM,HOL.FUPDATE]))
    all_goals try (solve | (constructor; exact hs; change ∀ v ∈ _, bv_ok r.refs v; apply appendok; apply allok; assumption; apply sliceok; assumption))
    all_goals try (solve | (constructor; exact hs; apply list_to_v_ok; apply appendok; apply vlok; assumption; assumption; apply vlok; assumption; assumption))
    all_goals try (solve | (constructor; exact hs; apply list_to_v_ok; intro v hv; obtain ⟨b,_,rfl⟩ := List.mem_map.1 hv; trivial))
    all_goals try (solve | (constructor; exact hs; change ∀ v ∈ _, bv_ok r.refs v; apply copyok; assumption; first | assumption | (apply arrok; assumption); intro ds i hh; cases hh))
    next bop vs ps =>
      exact do_build_ok ps (fun _ => .Number 0) 0 r _ _ ⟨rfl,hs,fun _ => by simp [bv_ok]⟩
    next xs hl hn => exact ⟨hs,elok xs _ (arrok _ xs hl) hn⟩
    next tag => exact ⟨hs,blockok _ _ (allok a ha)⟩
    next => exact ⟨hs,blockok _ _ (appendok _ _ (allok _ ha) (sliceok _ _ _ h))⟩
    next hl => exact ⟨hs,blockok _ _ (vlok _ _ hl ha)⟩
    next =>
      refine ⟨⟨?_,hs.2⟩,bv_ok_Unit _⟩
      exact lupok _ _ _ _ ha hs.1
    next =>
      refine ⟨⟨?_,hs.2⟩,bv_ok_Unit _⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hs.1 x hx
      · exact repok (fun x : Option bvlSem.v => match x with | none => True | some v => bv_ok r.refs v) none _ True.intro x hx
    next hrange => exact ⟨hs,elok _ _ ha hrange.2⟩
    next hl hrange => exact ⟨hs,elok _ _ (arrok _ _ hl) (numlt _ _ hrange)⟩
    next =>
      refine ⟨hs,list_to_v_ok _ _ ?_⟩
      intro v hv
      obtain ⟨b,_,rfl⟩ := List.mem_map.1 hv
      simp [bv_ok]
    next hc =>
      have hb := copyok _ _ _ _ _ hc h (by
        intro ds i hi
        cases hi
        exact arrok _ _ (by assumption))
      exact ⟨upd _ _ hb,bv_ok_Unit _⟩
    next hc =>
      have hb := copyok _ _ _ _ _ hc (arrok _ _ (by assumption)) (by
        intro ds i hi
        cases hi
        exact arrok _ _ (by assumption))
      exact ⟨upd _ _ hb,bv_ok_Unit _⟩
    next hc => exact ⟨hs,blockok _ _ (copyok _ _ _ _ _ hc ha (by intro ds i hi; cases hi))⟩
    next hc => exact ⟨hs,blockok _ _ (copyok _ _ _ _ _ hc (arrok _ _ (by assumption)) (by intro ds i hi; cases hi))⟩
    next hl hrange => exact ⟨upd _ _ (lupok _ _ _ _ ha (arrok _ _ hl)),bv_ok_Unit _⟩

/- HOL4: state_ok r /\ EVERY (bv_ok r.refs) a /\
    (do_app op a r = Rval (q,t)) ==>
    state_ok t /\ bv_ok t.refs q /\
    (EVERY (bv_ok r.refs) env ==> EVERY (bv_ok t.refs) env) -/
theorem do_app_ok {κ φ : Type} (r : bvlSem.state κ φ) a op q t env :
    state_ok r ∧ HOL.EVERY (bv_ok r.refs) a ∧ bvlSem.do_app op a r = .Rval (q,t) →
    state_ok t ∧ bv_ok t.refs q ∧ (HOL.EVERY (bv_ok r.refs) env → HOL.EVERY (bv_ok t.refs) env) := by
  intro h
  obtain ⟨hs,hv⟩ := do_app_ok_lemma r a op q t h
  refine ⟨hs,hv,?_⟩
  rw [_root_.Aux.M11PartB.every_iff, _root_.Aux.M11PartB.every_iff]
  intro he v hm
  exact bv_ok_SUBSET_IMP _ _ _ ⟨he v hm, bvlProps.do_app_refs_SUBSET op a r q t h.2.2⟩

/- HOL4: c <> 0 ==> dec_clock 1 (inc_clock c t) =
               inc_clock (c-1) (t: ('c,'ffi) bviSem$state) -/
theorem dec_clock_inc_clock {κ φ : Type} (c : Nat) (t : bviSem.state κ φ) :
    c ≠ 0 → bviSem.dec_clock 1 (bviProps.inc_clock c t) = bviProps.inc_clock (c-1) t := by
  intro h
  simp only [bviSem.dec_clock, bviProps.inc_clock]
  congr 1
  omega

/- HOL4: bvlSem$find_code dest vs s = SOME (args,e2) /\
    EVERY (bv_ok (refs : num |-> bvlSem$v ref)) vs ==> EVERY (bv_ok refs) args -/
theorem find_code_bv_ok {α β : Type} dest vs (s : HOL.num_map (Nat × α × β)) args e2
    (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) :
    bvlSem.find_code dest vs s = some (args,e2) ∧ HOL.EVERY (bv_ok refs) vs →
    HOL.EVERY (bv_ok refs) args := by
  intro ⟨h, ha⟩
  have front (xs : List bvlSem.v) (h : HOL.EVERY (bv_ok refs) xs) :
      HOL.EVERY (bv_ok refs) (HOL.FRONT xs) := by
    induction xs using HOL.FRONT.induct <;> simp_all [HOL.FRONT, HOL.EVERY]
  unfold bvlSem.find_code at h
  split at h <;> (repeat' split at h) <;> cases h <;>
    first | exact ha | exact front vs ha

/- HOL4: !xs env s res t.
      (evaluate (xs,env,s) = (res,t)) /\
      state_ok s /\ EVERY (bv_ok s.refs) env ==>
      state_ok t /\
      (case res of
       | Rval vs => EVERY (bv_ok t.refs) vs
       | Rerr(Rraise v) => bv_ok t.refs v
       | _ => T) /\
      EVERY (bv_ok t.refs) env -/
theorem evaluate_ok {κ φ : Type} : ∀ xs env (s : bvlSem.state κ φ) res t,
    bvlSem.evaluate (xs,env,s) = (res,t) ∧ state_ok s ∧ HOL.EVERY (bv_ok s.refs) env →
    state_ok t ∧ (match res with
      | .Rval vs => HOL.EVERY (bv_ok t.refs) vs
      | .Rerr (.Rraise v) => bv_ok t.refs v
      | _ => True) ∧ HOL.EVERY (bv_ok t.refs) env := by
  have mono xs env (s t : bvlSem.state κ φ) res
      (he : bvlSem.evaluate (xs,env,s) = (res,t))
      (hv : HOL.EVERY (bv_ok s.refs) env) : HOL.EVERY (bv_ok t.refs) env :=
    (evaluate_IMP_bv_ok xs env s t res (.Number 0) env he).2 hv
  have elok (refs : HOL.fmap Nat (bvlSem.ref bvlSem.v)) n env
      (hv : HOL.EVERY (bv_ok refs) env) (hn : n < env.length) : bv_ok refs (HOL.EL n env) := by
    induction n generalizing env with
    | zero => cases env <;> simp_all [HOL.EVERY,HOL.EL,HOL.HD]
    | succ n ih => cases env <;> simp_all [HOL.EVERY,HOL.EL,HOL.TL]
  have thunkok (s : bvlSem.state κ φ) (hs : state_ok s) w m v
      (he : bvlSem.dest_thunk w s.refs = .IsThunk m v) : bv_ok s.refs v := by
    cases w <;> simp only [bvlSem.dest_thunk] at he <;> try contradiction
    rename_i b p
    cases hl : HOL.FLOOKUP s.refs p with
    | none => simp [hl] at he
    | some ref =>
      cases ref <;> simp only [hl] at he <;> try contradiction
      split at he <;> try contradiction
      cases he
      simpa only [hl] using hs.2 p
  suffices main : ∀ xs env (s : bvlSem.state κ φ) res t,
      bvlSem.evaluate (xs,env,s) = (res,t) ∧ state_ok s ∧ HOL.EVERY (bv_ok s.refs) env →
        state_ok t ∧ (match res with
          | .Rval vs => HOL.EVERY (bv_ok t.refs) vs
          | .Rerr (.Rraise v) => bv_ok t.refs v
          | _ => True) by
    intro xs env s res t h
    exact ⟨(main xs env s res t h).1,(main xs env s res t h).2,mono xs env s t res h.1 h.2.2⟩
  apply bvlSem.evaluate_ind (fun p => ∀ res t,
    bvlSem.evaluate p = (res,t) ∧ state_ok p.2.2 ∧ HOL.EVERY (bv_ok p.2.2.refs) p.2.1 →
      state_ok t ∧ (match res with
        | .Rval vs => HOL.EVERY (bv_ok t.refs) vs
        | .Rerr (.Rraise v) => bv_ok t.refs v
        | _ => True))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro env s res t ⟨he,hs,hv⟩
    simp only [bvlSem.evaluate_def.1,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    exact ⟨hs,trivial⟩
  · rintro x y xs env s ⟨iht,ihx⟩ res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.1] at he
    cases hx : bvlSem.evaluate ([x],env,s) with
    | mk rx u =>
      obtain ⟨hu,hrx⟩ := ihx rx u ⟨hx,hs,hv⟩
      cases rx with
      | Rerr err =>
        simp only [hx] at he
        cases he
        exact ⟨hu,hrx⟩
      | Rval vs =>
        obtain ⟨v,rfl⟩ := bvlProps.evaluate_SING x env s vs u hx
        have hvu := mono [x] env s u _ hx hv
        have hit := iht _ u [v] ⟨hx,rfl⟩
        simp only [hx] at he
        cases ht : bvlSem.evaluate (y::xs,env,u) with
        | mk rt t' =>
          obtain ⟨ht',hrt⟩ := hit rt t' ⟨ht,hu,hvu⟩
          have hv' := (evaluate_IMP_bv_ok (y::xs) env u t' rt v [] ht).1 hrx.1
          cases rt with
          | Rerr err => simp only [ht] at he; cases he; exact ⟨ht',hrt⟩
          | Rval ws => simp only [ht,HOL.HD] at he; cases he; exact ⟨ht',hv',hrt⟩
  · rintro n env s res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.1] at he
    split at he
    · rename_i hn
      cases he
      exact ⟨hs,elok s.refs n env hv hn,trivial⟩
    · cases he
      exact ⟨hs,trivial⟩
  · rintro a b c env s ⟨ihc,ihb,iha⟩ res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.2.1] at he
    cases ha : bvlSem.evaluate ([a],env,s) with
    | mk ra u =>
      obtain ⟨hu,hra⟩ := iha ra u ⟨ha,hs,hv⟩
      have hvu := mono [a] env s u ra ha hv
      cases ra with
      | Rerr err => simp only [ha] at he; cases he; exact ⟨hu,hra⟩
      | Rval vs =>
        simp only [ha] at he
        split at he
        · rename_i hb
          exact ihb _ u vs ⟨ha,rfl,hb⟩ res t ⟨he,hu,hvu⟩
        · rename_i hb
          split at he
          · rename_i hc
            exact ihc _ u vs ⟨ha,rfl,hb,hc⟩ res t ⟨he,hu,hvu⟩
          · cases he
            exact ⟨hu,trivial⟩
  · rintro xs x env s ⟨ihx,ihs⟩ res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.2.2.1] at he
    cases hx : bvlSem.evaluate (xs,env,s) with
    | mk rx u =>
      obtain ⟨hu,hrx⟩ := ihs rx u ⟨hx,hs,hv⟩
      cases rx with
      | Rerr err => simp only [hx] at he; cases he; exact ⟨hu,hrx⟩
      | Rval vs =>
        have hvu := mono xs env s u _ hx hv
        have hb : HOL.EVERY (bv_ok u.refs) (vs++env) := by
          dsimp only at hrx
          rw [_root_.Aux.M11PartB.every_iff] at hrx hvu ⊢
          intro v hm
          rcases List.mem_append.1 hm with hm | hm
          · exact hrx v hm
          · exact hvu v hm
        exact ihx _ u vs ⟨hx,rfl⟩ res t ⟨by simpa only [hx] using he,hu,hb⟩
  · rintro x env s ih res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.2.2.2.1] at he
    cases hx : bvlSem.evaluate ([x],env,s) with
    | mk rx u =>
      obtain ⟨hu,hrx⟩ := ih rx u ⟨hx,hs,hv⟩
      cases rx with
      | Rerr err => simp only [hx] at he; cases he; exact ⟨hu,hrx⟩
      | Rval vs =>
        obtain ⟨v,rfl⟩ := bvlProps.evaluate_SING x env s vs u hx
        simp only [hx,HOL.HD] at he
        cases he
        exact ⟨hu,hrx.1⟩
  · rintro a b env s ⟨ihb,iha⟩ res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.1] at he
    cases ha : bvlSem.evaluate ([a],env,s) with
    | mk ra u =>
      obtain ⟨hu,hra⟩ := iha ra u ⟨ha,hs,hv⟩
      have hvu := mono [a] env s u ra ha hv
      cases ra with
      | Rval vs => simp only [ha] at he; cases he; exact ⟨hu,hra⟩
      | Rerr err =>
        cases err with
        | Rabort err => simp only [ha] at he; cases he; exact ⟨hu,trivial⟩
        | Rraise v =>
          exact ihb _ u _ v ⟨ha,rfl,rfl⟩ res t ⟨by simpa only [ha] using he,hu,hra,hvu⟩
  · rintro op xs env s ih res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.1] at he
    cases hx : bvlSem.evaluate (xs,env,s) with
    | mk rx u =>
      obtain ⟨hu,hrx⟩ := ih rx u ⟨hx,hs,hv⟩
      cases rx with
      | Rerr err => simp only [hx] at he; cases he; exact ⟨hu,hrx⟩
      | Rval vs =>
        have hvrev : HOL.EVERY (bv_ok u.refs) vs.reverse := by
          simpa only [_root_.Aux.M11PartB.every_iff,List.mem_reverse] using hrx
        simp only [hx] at he
        cases ha : bvlSem.do_app op vs.reverse u with
        | Rerr err =>
          rcases bvlProps.do_app_err op vs.reverse u err ha with rfl | ⟨i,x,_,rfl⟩
          all_goals simp only [ha] at he
          all_goals cases he
          all_goals exact ⟨hu,trivial⟩
        | Rval q =>
          rcases q with ⟨q,t'⟩
          obtain ⟨ht,hq⟩ := do_app_ok_lemma u vs.reverse op q t' ⟨hu,hvrev,ha⟩
          simp only [ha] at he
          cases he
          exact ⟨ht,hq,trivial⟩
  · rintro x env s ih res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.1] at he
    split at he
    · cases he
      exact ⟨hs,trivial⟩
    · rename_i hc
      exact ih hc res t ⟨he,hs,hv⟩
  · rintro loc n env s ih res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.1] at he
    split at he
    · cases he
      exact ⟨hs,trivial⟩
    · rename_i hn
      have hn : n < env.length := by simpa only [not_not] using hn
      dsimp only at he
      cases hd : bvlSem.dest_thunk (HOL.EL n env) s.refs with
      | BadRef => simp only [hd] at he; cases he; exact ⟨hs,trivial⟩
      | NotThunk => simp only [hd] at he; cases he; exact ⟨hs,trivial⟩
      | IsThunk mode v =>
        cases mode with
        | Evaluated =>
          simp only [hd] at he
          cases he
          exact ⟨hs,thunkok s hs _ _ v hd,trivial⟩
        | NotEvaluated =>
          simp only [hd] at he
          split at he
          · cases he
            exact ⟨hs,trivial⟩
          · rename_i args exp hf
            split at he
            · cases he
              exact ⟨hs,trivial⟩
            · rename_i hc
              have hv' := thunkok s hs _ _ v hd
              have hw := elok s.refs n env hv hn
              have hargs := find_code_bv_ok (some loc) [HOL.EL n env,v] s.code args exp s.refs
                ⟨hf,hw,hv',trivial⟩
              exact ih _ _ v (args,exp) args exp ⟨hn,rfl,hd,rfl,hf,rfl,hc⟩ res t ⟨he,hs,hargs⟩
  · rintro ticks dest xs env s ⟨ihcall,ihxs⟩ res t ⟨he,hs,hv⟩
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2] at he
    cases hx : bvlSem.evaluate (xs,env,s) with
    | mk rx u =>
      obtain ⟨hu,hrx⟩ := ihxs rx u ⟨hx,hs,hv⟩
      cases rx with
      | Rerr err => simp only [hx] at he; cases he; exact ⟨hu,hrx⟩
      | Rval vs =>
        simp only [hx] at he
        split at he
        · cases he
          exact ⟨hu,trivial⟩
        · rename_i args exp hf
          split at he
          · cases he
            exact ⟨hu,trivial⟩
          · rename_i hc
            have hargs := find_code_bv_ok dest vs u.code args exp u.refs ⟨hf,hrx⟩
            exact ihcall _ u vs (args,exp) args exp ⟨hx,rfl,hf,rfl,hc⟩ res t ⟨he,hu,hargs⟩

/- HOL4: !xs vs s env.
      bVarBound (LENGTH vs) xs ==>
      (bvlSem$evaluate (xs,vs ++ env,s) = evaluate (xs,vs,s)) -/
theorem bEval_bVarBound {κ φ : Type} : ∀ xs vs (s : bvlSem.state κ φ) env,
    bvlProps.bVarBound vs.length xs →
    bvlSem.evaluate (xs,vs ++ env,s) = bvlSem.evaluate (xs,vs,s) := by
  have hel (n : Nat) (xs ys : List bvlSem.v) (h : n < xs.length) :
      HOL.EL n (xs++ys) = HOL.EL n xs := by
    induction n generalizing xs with
    | zero => cases xs <;> simp_all [HOL.EL,HOL.HD]
    | succ n ih => cases xs <;> simp_all [HOL.EL,HOL.TL]
  apply bvlSem.evaluate_ind (fun p => ∀ extra,
    bvlProps.bVarBound p.2.1.length p.1 →
      bvlSem.evaluate (p.1,p.2.1++extra,p.2.2) = bvlSem.evaluate p)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro env s extra h
    simp only [bvlSem.evaluate_def.1]
  · rintro x y xs env s ⟨iht,ihx⟩ extra h
    have hx : bvlProps.bVarBound env.length [x] := ⟨h.1,trivial⟩
    rw [bvlSem.evaluate_def.2.1,bvlSem.evaluate_def.2.1,ihx extra hx]
    cases he : bvlSem.evaluate ([x],env,s) with
    | mk res t =>
      cases res with
      | Rerr err => rfl
      | Rval vs =>
        dsimp only
        rw [iht _ t vs ⟨he,rfl⟩ extra h.2]
  · intro n env s extra h
    have hn : n < env.length := h.1
    have hn' : n < (env++extra).length := by simp only [List.length_append]; omega
    simp only [bvlSem.evaluate_def.2.2.1,hn,hn',if_pos,hel n env extra hn]
  · rintro a b c env s ⟨ihc,ihb,iha⟩ extra h
    have ha : bvlProps.bVarBound env.length [a] := ⟨h.1.1,trivial⟩
    rw [bvlSem.evaluate_def.2.2.2.1,bvlSem.evaluate_def.2.2.2.1,iha extra ha]
    cases he : bvlSem.evaluate ([a],env,s) with
    | mk res t =>
      cases res with
      | Rerr err => rfl
      | Rval vs =>
        by_cases hb : bvlSem.Boolv True = HOL.HD vs
        · simp only [hb,if_pos]
          exact ihb _ t vs ⟨he,rfl,hb⟩ extra ⟨h.1.2.1,trivial⟩
        · simp only [hb,if_neg]
          by_cases hc : bvlSem.Boolv False = HOL.HD vs
          · simp only [hc,if_pos]
            exact ihc _ t vs ⟨he,rfl,hb,hc⟩ extra ⟨h.1.2.2,trivial⟩
          · simp only [hc,if_neg,ite_false]
  · rintro xs x env s ⟨ihx,ihs⟩ extra h
    rw [bvlSem.evaluate_def.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.1,ihs extra h.1.1]
    cases he : bvlSem.evaluate (xs,env,s) with
    | mk res t =>
      cases res with
      | Rerr err => rfl
      | Rval vs =>
        have hl := bvlProps.evaluate_IMP_LENGTH xs env s vs t he
        have hb : bvlProps.bVarBound (vs++env).length [x] := by
          simpa only [bvlProps.bVarBound,bvlProps.Aux.bound,List.length_append,hl,
            Nat.add_comm,and_true] using h.1.2
        simpa only [List.append_assoc] using ihx _ t vs ⟨he,rfl⟩ extra hb
  · intro x env s ih extra h
    rw [bvlSem.evaluate_def.2.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.2.1,
      ih extra ⟨h.1,trivial⟩]
  · rintro a b env s ⟨ihb,iha⟩ extra h
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.2.2.1,
      iha extra ⟨h.1.1,trivial⟩]
    cases he : bvlSem.evaluate ([a],env,s) with
    | mk res t =>
      cases res with
      | Rval vs => rfl
      | Rerr err =>
        cases err with
        | Rabort err => rfl
        | Rraise v =>
          simpa only [List.cons_append] using
            ihb _ t _ v ⟨he,rfl,rfl⟩ extra
              (show bvlProps.bVarBound (v::env).length [b] from ⟨h.1.2,trivial⟩)
  · intro op xs env s ih extra h
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.2.2.2.1,
      ih extra h.1]
  · intro x env s ih extra h
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.1,bvlSem.evaluate_def.2.2.2.2.2.2.2.2.1]
    split
    · rfl
    · rename_i hc
      exact ih hc extra ⟨h.1,trivial⟩
  · intro loc n env s ih extra h
    have hn : n < env.length := h.1
    have hn' : n < (env++extra).length := by simp only [List.length_append]; omega
    simp only [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.1,hn,hn',not_true_eq_false,
      if_false,hel n env extra hn]
  · rintro ticks dest xs env s ⟨ihcall,ihxs⟩ extra h
    rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,
      bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2,ihxs extra h.1]

/- HOL4: (m + k ≤ len ⇒
   bounded_smallnum_app (SOME len) SmallAdd (&m) (&k) = SOME (INL (&(m + k)))) ∧
  (k ≤ m ∧ m ≤ len ⇒
   bounded_smallnum_app (SOME len) SmallSub (&m) (&k) = SOME (INL (&(m - k)))) -/
theorem bounded_smallnum_app_num (m k len : Nat) :
    (m+k ≤ len → backendProps.bounded_smallnum_app (some len) .SmallAdd (Int.ofNat m) (Int.ofNat k) =
      some (.inl (Int.ofNat (m+k)))) ∧
    (k ≤ m ∧ m ≤ len → backendProps.bounded_smallnum_app (some len) .SmallSub (Int.ofNat m) (Int.ofNat k) =
      some (.inl (Int.ofNat (m-k)))) := by
  constructor
  · intro h
    simp [backendProps.bounded_smallnum_app, backendProps.smallnum_app,
      semanticPrimitives.index_in_bounds]
    omega
  · intro h
    have he : Int.ofNat m - Int.ofNat k = Int.ofNat (m-k) := by
      simp only [Int.ofNat_eq_natCast]
      omega
    simp [backendProps.bounded_smallnum_app, backendProps.smallnum_app,
      semanticPrimitives.index_in_bounds, he]
    omega

/- HOL4: FLOOKUP s.refs p = SOME (ValueArray (Number(&(SUC n))::ls)) ∧ n ≤ LENGTH ls ∧
   s.global = SOME p
   ⇒
   ∃p1 c extra.
     (p1 ≠ p ⇒ p1 ∉ FDOM s.refs) ∧
     n+k+1 ≤ LENGTH ls + extra ∧
     evaluate ([SND AllocGlobal_code],[Number (& k)],inc_clock c s) =
       (Rval [Unit],
        s with <| global := SOME p1; refs := s.refs
          |+ (p, ValueArray ((Number(&(SUC(n+k))))::ls))
          |+ (p1, ValueArray ((Number(&(SUC(n+k))))::
                              ls ++ (REPLICATE extra (Number 0))))|>) -/
theorem evaluate_AllocGlobal_code {κ φ : Type} (s : bviSem.state κ φ) p n ls k :
    HOL.FLOOKUP s.refs p = some (.ValueArray (.Number (Int.ofNat (n+1)) :: ls)) ∧
    n ≤ ls.length ∧ s.global = some p →
    ∃ p1 c extra, (p1 ≠ p → ¬ HOL.FDOM s.refs p1) ∧ n+k+1 ≤ ls.length + extra ∧
    bviSem.evaluate ([bvl_to_bvi.AllocGlobal_code.2],[.Number (Int.ofNat k)],bviProps.inc_clock c s) =
      (.Rval [bvlSem.Unit],
        {s with global := some p1
                refs := HOL.FUPDATE (HOL.FUPDATE s.refs (p,.ValueArray (.Number (Int.ofNat (n+k+1)) :: ls)))
                  (p1,.ValueArray (.Number (Int.ofNat (n+k+1)) :: ls ++ List.replicate extra (.Number 0)))}) := by
  intro ⟨hr,hn,hg⟩
  let s0 := {s with refs := HOL.FUPDATE s.refs (p,.ValueArray (.Number (Int.ofNat (n+k+1))::ls))}
  let env := [bvlSem.Unit,.Number (Int.ofNat (ls.length+1)),.Number (Int.ofNat (n+k+1)),
    .Number (Int.ofNat (n+1)),.RefPtr True p,.Number (Int.ofNat k)]
  by_cases hcap : n+k+1 < ls.length+1
  · refine ⟨p,0,0,by simp,by simp; omega,?_⟩
    simp only [bviProps.inc_clock,Nat.add_zero]
    rw [_root_.Aux.M11PartB.evaluate_allocglobals_prefix s p n ls k hr hg]
    simp only [_root_.Aux.M11PartB.alloc_cont]
    rw [_root_.Aux.M11PartB.evaluate_if_true]
    · simp [bviSem.evaluate.eq_3,HOL.EL,HOL.HD,s0,
        _root_.Aux.M11PartB.fupdate_overwrite,hg]
    · simpa only [hcap] using _root_.Aux.M11PartB.evaluate_alloc_cont_test s0 env
        (ls.length+1) (n+k+1) (by simp [env]) rfl rfl
  · obtain ⟨q,hq,he⟩ := _root_.Aux.M11PartB.evaluate_alloc_cont_grow s0 p (n+k+1) ls k
      (.Number (Int.ofNat (n+1))) (by simp [s0,HOL.FLOOKUP,HOL.FUPDATE]) (by omega)
    refine ⟨q,0,2*(n+k+1)-(ls.length+1),?_,by omega,?_⟩
    · intro _ hmem
      exact hq (_root_.Aux.M11PartB.fdom_update_subset _ _ _ _ hmem)
    · simp only [bviProps.inc_clock,Nat.add_zero]
      rw [_root_.Aux.M11PartB.evaluate_allocglobals_prefix s p n ls k hr hg]
      exact he

/- HOL4: v_to_list v = SOME vs ==>
  ?len. smallnum_witness_length refs v = SOME len /\ LENGTH vs <= len -/
theorem smallnum_witness_length_list {α : Type} (refs : HOL.fmap Nat (bvlSem.ref α)) v vs :
    bvlSem.v_to_list v = some vs →
    ∃ len, bvlSem.smallnum_witness_length refs v = some len ∧ vs.length ≤ len := by
  intro h
  cases v with
  | Block tag xs =>
    have ht : tag = 0 := by
      apply Classical.byContradiction
      intro ht
      cases xs with
      | nil => simp_all [bvlSem.v_to_list, backend_common.nil_tag]
      | cons x xs =>
        cases xs with
        | nil => simp_all [bvlSem.v_to_list]
        | cons y ys =>
          cases ys <;> simp_all [bvlSem.v_to_list, backend_common.cons_tag]
    subst tag
    simp only [bvlSem.smallnum_witness_length, if_true, h, Option.getD_some]
    exact ⟨_, rfl, by omega⟩
  | _ => simp_all [bvlSem.v_to_list]

/- HOL4: !lv vs n.
      (?md. lookup ListLength_location s.code = SOME (3,SND ListLength_code,md)) /\
      v_to_list lv = SOME vs /\ v_to_list wv = SOME ws /\
      n + LENGTH vs <= LENGTH ws ==>
      ∃c.
        evaluate ([SND ListLength_code],[lv;Number (&n);wv],inc_clock c s) =
          (Rval [Number (&(n + LENGTH vs))],s) -/
theorem evaluate_ListLength_code {κ φ : Type} (s : bviSem.state κ φ) wv ws :
    ∀ lv vs n,
    (∃ md, sptree.lookup bvl_to_bvi.ListLength_location s.code = some (3,bvl_to_bvi.ListLength_code.2,md)) ∧
    bvlSem.v_to_list lv = some vs ∧ bvlSem.v_to_list wv = some ws ∧ n + vs.length ≤ ws.length →
    ∃ c, bviSem.evaluate ([bvl_to_bvi.ListLength_code.2],[lv,.Number (Int.ofNat n),wv],bviProps.inc_clock c s) =
      (.Rval [.Number (Int.ofNat (n+vs.length))],s) := by
  intro lv vs n ⟨⟨md,hl⟩,hv,hw,hn⟩
  obtain rfl := _root_.Aux.M11PartB.v_to_list_to_v lv vs hv
  clear hv
  obtain ⟨len,hlen,hws⟩ := smallnum_witness_length_list s.refs wv ws hw
  induction vs generalizing n with
  | nil =>
    refine ⟨0,?_⟩
    simp only [bvl_to_bvi.ListLength_code,bvlSem.list_to_v]
    rw [_root_.Aux.M11PartB.evaluate_if_true]
    · simp [bviSem.evaluate.eq_3,bviProps.inc_clock,HOL.EL,HOL.HD,HOL.TL]
    · simpa only [List.length_nil,eq_self,and_self] using
        _root_.Aux.M11PartB.evaluate_tag (bviProps.inc_clock 0 s)
          [.Block nil_tag [],.Number (Int.ofNat n),wv] 0 nil_tag [] (by simp) rfl nil_tag 0
  | cons v vs ih =>
    have hn' : n+1+vs.length ≤ ws.length := by simp only [List.length_cons] at hn; omega
    obtain ⟨c,hc⟩ := ih (n+1) hn'
    have hadd := (bounded_smallnum_app_num 1 n len).1 (by
      simp only [List.length_cons] at hn
      omega)
    refine ⟨c+1,?_⟩
    simp only [bvl_to_bvi.ListLength_code,bvlSem.list_to_v]
    rw [_root_.Aux.M11PartB.evaluate_if_false]
    · let env := [bvlSem.list_to_v (v::vs),.Number (Int.ofNat n),wv]
      let st := bviProps.inc_clock (c+1) s
      have htail := _root_.Aux.M11PartB.evaluate_tail st env v vs 0 (by simp [env]) rfl
      have hsmall := _root_.Aux.M11PartB.evaluate_small_add st env n wv len 2 1
        (by simp [env]) (by simp [env]) rfl rfl hlen (by simpa only [Nat.add_comm] using hadd)
      have hvar : bviSem.evaluate ([bvi.Var 2],env,st) = (.Rval [wv],st) := by
        simp [bviSem.evaluate.eq_3,env,HOL.EL,HOL.HD,HOL.TL]
      have hargs := _root_.Aux.M11PartB.evaluate_cons_same st env _ _ _ _ htail
        (_root_.Aux.M11PartB.evaluate_cons_same st env _ _ _ _ hsmall hvar)
      have hdec : bviSem.dec_clock 1 st = bviProps.inc_clock c s := by
        simp [st,bviSem.dec_clock,bviProps.inc_clock,Nat.add_assoc]
      have heval := _root_.Aux.M11PartB.evaluate_call_success st s env _
        [bvlSem.list_to_v vs,.Number (Int.ofNat (n+1)),wv]
        bvl_to_bvi.ListLength_code.2 bvl_to_bvi.ListLength_location 0 _ _ hargs
        (by simp [bvlSem.find_code,st,bviProps.inc_clock,hl])
        (by simp [st,bviProps.inc_clock])
        (by simpa only [Nat.zero_add,hdec] using hc)
        (by simp [bviSem.dec_clock,st,bviProps.inc_clock])
      simpa only [env,bvlSem.list_to_v,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using heval
    · simpa [cons_tag,nil_tag] using
        _root_.Aux.M11PartB.evaluate_tag (bviProps.inc_clock (c+1) s)
          [.Block cons_tag [v,bvlSem.list_to_v vs],.Number (Int.ofNat n),wv]
          0 cons_tag [v,bvlSem.list_to_v vs] (by simp) rfl nil_tag 0

/- HOL4: !lv vs.
      (?md. lookup ListLength_location s.code = SOME (3,SND ListLength_code,md)) /\
      v_to_list lv = SOME vs ==>
      ∃c.
        evaluate ([SND ListLength_code],[lv;Number 0;lv],inc_clock c s) =
          (Rval [Number (&LENGTH vs)],s) -/
theorem evaluate_ListLength_code_0 {κ φ : Type} (s : bviSem.state κ φ) : ∀ lv vs,
    (∃ md, sptree.lookup bvl_to_bvi.ListLength_location s.code = some (3,bvl_to_bvi.ListLength_code.2,md)) ∧
    bvlSem.v_to_list lv = some vs →
    ∃ c, bviSem.evaluate ([bvl_to_bvi.ListLength_code.2],[lv,.Number 0,lv],bviProps.inc_clock c s) =
      (.Rval [.Number (Int.ofNat vs.length)],s) := by
  intro lv vs ⟨hc, hv⟩
  simpa using evaluate_ListLength_code s lv vs lv vs 0 ⟨hc, hv, hv, by omega⟩

/- HOL4: ∀lv vs n bs (s:('c,'ffi) bviSem$state).
    v_to_list lv = SOME (MAP (Number o $&) vs) ∧ LENGTH vs ≤ LENGTH bs ∧
    (?md. lookup FromListByte_location s.code = SOME (3,SND FromListByte_code,md)) ∧
    EVERY (λn. n < 256) vs ∧
    FLOOKUP s.refs p = SOME (ByteArray fl bs) ∧ n = LENGTH bs - LENGTH vs
    ⇒
    ∃c.
      evaluate ([SND FromListByte_code],[lv;Number (&n);RefPtr b p],inc_clock c s) =
        (Rval [RefPtr b p], s with refs := s.refs |+ (p,ByteArray fl (TAKE n bs ++ (MAP n2w vs)))) -/
theorem evaluate_FromListByte_code {κ φ : Type} p fl b :
    ∀ lv vs n bs (s : bviSem.state κ φ),
    bvlSem.v_to_list lv = some (vs.map (fun n => bvlSem.Number (Int.ofNat n))) ∧ vs.length ≤ bs.length ∧
    (∃ md, sptree.lookup bvl_to_bvi.FromListByte_location s.code = some (3,bvl_to_bvi.FromListByte_code.2,md)) ∧
    HOL.EVERY (fun n => n < 256) vs ∧ HOL.FLOOKUP s.refs p = some (.ByteArray fl bs) ∧ n = bs.length - vs.length →
    ∃ c, bviSem.evaluate ([bvl_to_bvi.FromListByte_code.2],[lv,.Number (Int.ofNat n),.RefPtr b p],bviProps.inc_clock c s) =
      (.Rval [.RefPtr b p], {s with refs := HOL.FUPDATE s.refs (p,.ByteArray fl (bs.take n ++ vs.map (fun n => (HOL.n2w n : HOL.word8))))}) := by
  intro lv vs
  induction vs generalizing lv with
  | nil =>
    intro n bs s ⟨hv,_,_,_,hr,hn⟩
    obtain rfl := _root_.Aux.M11PartB.v_to_list_to_v lv _ hv
    have hn' : n = bs.length := by simpa using hn
    subst n
    have hu := _root_.Aux.M11PartB.fupdate_same s.refs p _ hr
    refine ⟨0,?_⟩
    simp only [List.map_nil,bvl_to_bvi.FromListByte_code,bvlSem.list_to_v,
      List.take_length,List.append_nil,hu]
    rw [_root_.Aux.M11PartB.evaluate_if_true]
    · simp [bviSem.evaluate.eq_3,bviProps.inc_clock,HOL.EL,HOL.HD,HOL.TL,hu]
    · simpa using _root_.Aux.M11PartB.evaluate_tag (bviProps.inc_clock 0 s)
        [.Block nil_tag [],.Number (Int.ofNat bs.length),.RefPtr b p]
        0 nil_tag [] (by simp) rfl nil_tag 0
  | cons v vs ih =>
    intro n bs s ⟨hv,hsize,⟨md,hl⟩,hall,hr,hn⟩
    obtain rfl := _root_.Aux.M11PartB.v_to_list_to_v lv _ hv
    have hbound : n < bs.length := by simp only [List.length_cons] at hsize hn; omega
    let bs' := HOL.LUPDATE (HOL.n2w v : HOL.word8) n bs
    let s' := {s with refs := HOL.FUPDATE s.refs (p,.ByteArray fl bs')}
    have hlen : bs'.length = bs.length := _root_.Aux.M11PartB.lupdate_length _ _ _
    obtain ⟨c,hc⟩ := ih (bvlSem.list_to_v (vs.map (fun n => .Number (Int.ofNat n))))
      (n+1) bs' s' ⟨_root_.Aux.M11PartB.list_to_v_to_list _,by simp only [hlen]; simp only [List.length_cons] at hsize; omega,
        ⟨md,hl⟩,hall.2,by simp [s',HOL.FLOOKUP,HOL.FUPDATE],by simp only [hlen]; simp only [List.length_cons] at hn hsize; omega⟩
    have hout : bs'.take (n+1) ++ vs.map (fun n => (HOL.n2w n : HOL.word8)) =
        bs.take n ++ (v::vs).map (fun n => (HOL.n2w n : HOL.word8)) := by
      rw [_root_.Aux.M11PartB.take_lupdate_succ _ _ _ hbound]
      simp
    have hfinal : {s' with refs := HOL.FUPDATE s'.refs (p,.ByteArray fl (bs'.take (n+1) ++ vs.map (fun n => (HOL.n2w n : HOL.word8))))} =
        {s with refs := HOL.FUPDATE s.refs (p,.ByteArray fl (bs.take n ++ (v::vs).map (fun n => (HOL.n2w n : HOL.word8))))} := by
      simp [s',hout,_root_.Aux.M11PartB.fupdate_overwrite]
    rw [hfinal] at hc
    let env := [bvlSem.list_to_v ((v::vs).map (fun n => .Number (Int.ofNat n))),
      .Number (Int.ofNat n),.RefPtr b p]
    let env' := bvlSem.Unit :: env
    let st := bviProps.inc_clock (c+1) s
    let st' := bviProps.inc_clock (c+1) s'
    have hhead := _root_.Aux.M11PartB.evaluate_head st env (.Number (Int.ofNat v))
      (vs.map (fun n => .Number (Int.ofNat n))) 0 (by simp [env]) rfl
    have hup := _root_.Aux.M11PartB.evaluate_updatebyte st env p b fl bs n v _ 1 2 hhead
      (by simp [env]) (by simp [env]) rfl rfl hr hbound hall.1
    have hup' : bviSem.evaluate ([.Op (.MemOp .UpdateByte)
        [.Op (.MemOp .El) [.Op (.IntOp (.Const 0)) [],.Var 0],.Var 1,.Var 2]],env,st) =
        (.Rval [bvlSem.Unit],st') := by simpa [st,st',s',bs',bviProps.inc_clock] using hup
    have htail := _root_.Aux.M11PartB.evaluate_tail st' env' (.Number (Int.ofNat v))
      (vs.map (fun n => .Number (Int.ofNat n))) 1 (by simp [env',env]) rfl
    have hsmall := _root_.Aux.M11PartB.evaluate_small_add st' env' n (.RefPtr b p)
      (32*bs'.length) 3 2 (by simp [env',env]) (by simp [env',env]) rfl rfl
      (by simp [bvlSem.smallnum_witness_length,st',bviProps.inc_clock,s',HOL.FLOOKUP,HOL.FUPDATE])
      (by have hh := (bounded_smallnum_app_num 1 n (32*bs'.length)).1 (by rw [hlen]; omega)
          simpa only [Nat.add_comm] using hh)
    have hvar : bviSem.evaluate ([bvi.Var 3],env',st') = (.Rval [.RefPtr b p],st') := by
      simp [bviSem.evaluate.eq_3,env',env,HOL.EL,HOL.HD,HOL.TL]
    have hargs := _root_.Aux.M11PartB.evaluate_cons_same st' env' _ _ _ _ htail
      (_root_.Aux.M11PartB.evaluate_cons_same st' env' _ _ _ _ hsmall hvar)
    have hdec : bviSem.dec_clock 1 st' = bviProps.inc_clock c s' := by
      simp [st',bviSem.dec_clock,bviProps.inc_clock,Nat.add_assoc]
    have heval := _root_.Aux.M11PartB.evaluate_call_success st' _ env' _
      [bvlSem.list_to_v (vs.map (fun n => .Number (Int.ofNat n))),.Number (Int.ofNat (n+1)),.RefPtr b p]
      bvl_to_bvi.FromListByte_code.2 bvl_to_bvi.FromListByte_location 0 _ _ hargs
      (by simp [bvlSem.find_code,st',s',bviProps.inc_clock,hl])
      (by simp [st',s',bviProps.inc_clock])
      (by simpa only [Nat.zero_add,hdec] using hc)
      (by simp [bviSem.dec_clock,st',s',bviProps.inc_clock])
    refine ⟨c+1,?_⟩
    simp only [bvl_to_bvi.FromListByte_code,List.map_cons,bvlSem.list_to_v]
    rw [_root_.Aux.M11PartB.evaluate_if_false]
    · change bviSem.evaluate ([bvi.Let _ _],env,st) = _
      rw [_root_.Aux.M11PartB.evaluate_let_to _ _ _ _ _ _ hup' (by simp [st,st',s',bviProps.inc_clock])]
      exact heval
    · simpa [cons_tag,nil_tag] using _root_.Aux.M11PartB.evaluate_tag st env
        0 cons_tag [.Number (Int.ofNat v),bvlSem.list_to_v (vs.map (fun n => .Number (Int.ofNat n)))]
        (by simp [env]) rfl nil_tag 0

/- HOL4: ∀bs rest p (s:('c,'ffi) bviSem$state).
    (?md. lookup ToListByte_location s.code = SOME (3,SND ToListByte_code,md)) ∧
    FLOOKUP s.refs p = SOME (ByteArray fl (bs ++ rest))
    ⇒
    ∃c.
      evaluate ([SND ToListByte_code],
        [list_to_v (MAP (\b. Number (& (w2n b))) rest);
         Number (& (LENGTH bs)); RefPtr b p],inc_clock c s) =
        (Rval [list_to_v (MAP (\b. Number (& (w2n b))) bs ++
                          MAP (\b. Number (& (w2n b))) rest)],
         s with refs := s.refs |+ (p,ByteArray fl (bs ++ rest))) -/
theorem evaluate_ToListByte_code {κ φ : Type} fl b : ∀ bs rest p (s : bviSem.state κ φ),
    (∃ md, sptree.lookup bvl_to_bvi.ToListByte_location s.code = some (3,bvl_to_bvi.ToListByte_code.2,md)) ∧
    HOL.FLOOKUP s.refs p = some (.ByteArray fl (bs ++ rest)) →
    ∃ c, bviSem.evaluate ([bvl_to_bvi.ToListByte_code.2],
      [bvlSem.list_to_v (rest.map (fun b => .Number (Int.ofNat (HOL.w2n b)))),
       .Number (Int.ofNat bs.length),.RefPtr b p],bviProps.inc_clock c s) =
      (.Rval [bvlSem.list_to_v (bs.map (fun b => .Number (Int.ofNat (HOL.w2n b))) ++
                              rest.map (fun b => .Number (Int.ofNat (HOL.w2n b))))],
       {s with refs := HOL.FUPDATE s.refs (p,.ByteArray fl (bs ++ rest))}) := by
  intro bs
  induction bs using _root_.Aux.M11PartB.list_reverse_induction with
  | h0 =>
    intro rest p s ⟨⟨md,hl⟩,hr⟩
    refine ⟨0,?_⟩
    have hu := _root_.Aux.M11PartB.fupdate_same s.refs p _ hr
    simp only [List.nil_append] at hu
    simp only [bvl_to_bvi.ToListByte_code,List.length_nil,Int.ofNat_zero,
      List.map_nil,List.nil_append,hu]
    rw [_root_.Aux.M11PartB.evaluate_if_true]
    · simp [bviSem.evaluate.eq_3,bviProps.inc_clock,HOL.EL,HOL.HD,HOL.TL]
    · simpa using _root_.Aux.M11PartB.evaluate_equal_zero (bviProps.inc_clock 0 s)
        [bvlSem.list_to_v (rest.map (fun w => .Number (Int.ofNat (HOL.w2n w)))),.Number 0,.RefPtr b p]
        0 1 (by simp) rfl
  | hs bs w ih =>
    intro rest p s ⟨⟨md,hl⟩,hr⟩
    have hr' : HOL.FLOOKUP s.refs p = some (.ByteArray fl (bs++w::rest)) := by
      simpa only [List.append_assoc,List.singleton_append] using hr
    obtain ⟨c,hc⟩ := ih (w::rest) p s ⟨⟨md,hl⟩,hr'⟩
    have hu := _root_.Aux.M11PartB.fupdate_same s.refs p _ hr'
    simp only [hu] at hc
    let env := [bvlSem.list_to_v (rest.map (fun w => .Number (Int.ofNat (HOL.w2n w)))),
      .Number (Int.ofNat (bs.length+1)),.RefPtr b p]
    let st := bviProps.inc_clock (c+1) s
    let env1 := .Number (Int.ofNat bs.length) :: env
    let env2 := .Number (Int.ofNat (HOL.w2n w)) :: env1
    have hsmall := _root_.Aux.M11PartB.evaluate_small_sub st env bs.length (.RefPtr b p)
      (32*(bs++w::rest).length) 2 1 (by simp [env]) (by simp [env]) rfl rfl
      (by simp [bvlSem.smallnum_witness_length,st,bviProps.inc_clock,hr'])
      (by simpa using ((bounded_smallnum_app_num (bs.length+1) 1 (32*(bs++w::rest).length)).2
        ⟨by omega,by simp; omega⟩))
    have hderef := _root_.Aux.M11PartB.evaluate_derefbyte st env1 p b fl bs w rest 0 3
      (by simp [env1,env]) (by simp [env1,env]) rfl rfl hr'
    have hcons := _root_.Aux.M11PartB.evaluate_list_cons st env2
      (.Number (Int.ofNat (HOL.w2n w)))
      (rest.map (fun w => .Number (Int.ofNat (HOL.w2n w)))) 2 0
      (by simp [env2,env1,env]) (by simp [env2,env1,env]) rfl rfl
    have hvar1 : bviSem.evaluate ([bvi.Var 1],env2,st) = (.Rval [.Number (Int.ofNat bs.length)],st) := by
      simp [bviSem.evaluate.eq_3,env2,env1,env,HOL.EL,HOL.HD,HOL.TL]
    have hvar4 : bviSem.evaluate ([bvi.Var 4],env2,st) = (.Rval [.RefPtr b p],st) := by
      simp [bviSem.evaluate.eq_3,env2,env1,env,HOL.EL,HOL.HD,HOL.TL]
    have hargs := _root_.Aux.M11PartB.evaluate_cons_same st env2 _ _ _ _ hcons
      (_root_.Aux.M11PartB.evaluate_cons_same st env2 _ _ _ _ hvar1 hvar4)
    have hdec : bviSem.dec_clock 1 st = bviProps.inc_clock c s := by
      simp [st,bviSem.dec_clock,bviProps.inc_clock,Nat.add_assoc]
    have heval := _root_.Aux.M11PartB.evaluate_call_success st s env2 _
      [bvlSem.list_to_v ((w::rest).map (fun w => .Number (Int.ofNat (HOL.w2n w)))),
        .Number (Int.ofNat bs.length),.RefPtr b p]
      bvl_to_bvi.ToListByte_code.2 bvl_to_bvi.ToListByte_location 0 _ _ hargs
      (by simp [bvlSem.find_code,st,bviProps.inc_clock,hl])
      (by simp [st,bviProps.inc_clock])
      (by simpa only [Nat.zero_add,hdec] using hc)
      (by simp [bviSem.dec_clock,st,bviProps.inc_clock])
    refine ⟨c+1,?_⟩
    simp only [bvl_to_bvi.ToListByte_code,List.length_append,List.length_singleton]
    rw [_root_.Aux.M11PartB.evaluate_if_false]
    · change bviSem.evaluate ([bvi.Let _ _],env,st) = _
      rw [_root_.Aux.M11PartB.evaluate_let_same _ _ _ _ _ hsmall]
      change bviSem.evaluate ([bvi.Let _ _],env1,st) = _
      rw [_root_.Aux.M11PartB.evaluate_let_same _ _ _ _ _ hderef]
      simpa [env2,env1,env,List.map_append,List.append_assoc,hu] using heval
    · simpa using _root_.Aux.M11PartB.evaluate_equal_zero st env (bs.length+1) 1
        (by simp [env]) rfl

/- HOL4: ∀lv ps wss n.
   (?md. lookup SumListLength_location s.code = SOME (2,SND SumListLength_code,md)) ∧
   v_to_list lv = SOME (MAP (RefPtr T) ps) ∧
   MAP (FLOOKUP s.refs) ps = MAP (SOME o ByteArray T) wss
   ⇒
   ∃c.
     evaluate
       ([SND SumListLength_code],[lv;Number(&n)],inc_clock c s) =
       (Rval [Number (&(n + LENGTH (FLAT wss)))],s) -/
theorem evaluate_SumListLength_code {κ φ : Type} (s : bviSem.state κ φ) : ∀ lv (ps : List Nat) (wss : List (List HOL.word8)) n,
    (∃ md, sptree.lookup bvl_to_bvi.SumListLength_location s.code = some (2,bvl_to_bvi.SumListLength_code.2,md)) ∧
    bvlSem.v_to_list lv = some (ps.map (bvlSem.RefPtr True)) ∧
    ps.map (HOL.FLOOKUP s.refs) = wss.map (fun ws => some (bvlSem.ByteArray True ws)) →
    ∃ c, bviSem.evaluate ([bvl_to_bvi.SumListLength_code.2],[lv,.Number (Int.ofNat n)],bviProps.inc_clock c s) =
      (.Rval [.Number (Int.ofNat (n+wss.flatten.length))],s) := by
  intro lv ps wss n ⟨⟨md,hl⟩,hv,hr⟩
  obtain rfl := _root_.Aux.M11PartB.v_to_list_to_v lv _ hv
  clear hv
  induction ps generalizing wss n with
  | nil =>
    cases wss with
    | cons ws wss => simp at hr
    | nil =>
      refine ⟨0,?_⟩
      simp only [List.map_nil,bvl_to_bvi.SumListLength_code,bvlSem.list_to_v]
      rw [_root_.Aux.M11PartB.evaluate_if_true]
      · simp [bviSem.evaluate.eq_3,bviProps.inc_clock,HOL.EL,HOL.HD,HOL.TL]
      · simpa using _root_.Aux.M11PartB.evaluate_tag (bviProps.inc_clock 0 s)
          [.Block nil_tag [],.Number (Int.ofNat n)] 0 nil_tag [] (by simp) rfl nil_tag 0
  | cons p ps ih =>
    cases wss with
    | nil => simp at hr
    | cons bs wss =>
      simp only [List.map_cons,List.cons.injEq,Option.some.injEq] at hr
      obtain ⟨c,hc⟩ := ih wss (n+bs.length) hr.2
      refine ⟨c+1,?_⟩
      simp only [List.map_cons,bvl_to_bvi.SumListLength_code,bvlSem.list_to_v]
      rw [_root_.Aux.M11PartB.evaluate_if_false]
      · let env := [bvlSem.list_to_v (.RefPtr True p :: ps.map (.RefPtr True)),.Number (Int.ofNat n)]
        let st := bviProps.inc_clock (c+1) s
        have htail := _root_.Aux.M11PartB.evaluate_tail st env (.RefPtr True p) _ 0 (by simp [env]) rfl
        have hhead := _root_.Aux.M11PartB.evaluate_head st env (.RefPtr True p) _ 0 (by simp [env]) rfl
        have hlen := _root_.Aux.M11PartB.evaluate_lengthbyte st env _ True p True bs hhead hr.1
        have hvar : bviSem.evaluate ([bvi.Var 1],env,st) = (.Rval [.Number (Int.ofNat n)],st) := by
          simp [bviSem.evaluate.eq_3,env,HOL.EL,HOL.HD,HOL.TL]
        have hadd := _root_.Aux.M11PartB.evaluate_add st env _ _ n bs.length hvar hlen
        have hargs := _root_.Aux.M11PartB.evaluate_cons_same st env _ _ _ _ htail hadd
        have hdec : bviSem.dec_clock 1 st = bviProps.inc_clock c s := by
          simp [st,bviSem.dec_clock,bviProps.inc_clock,Nat.add_assoc]
        have heval := _root_.Aux.M11PartB.evaluate_call_success st s env _
          [bvlSem.list_to_v (ps.map (.RefPtr True)),.Number (Int.ofNat (n+bs.length))]
          bvl_to_bvi.SumListLength_code.2 bvl_to_bvi.SumListLength_location 0 _ _ hargs
          (by simp [bvlSem.find_code,st,bviProps.inc_clock,hl])
          (by simp [st,bviProps.inc_clock])
          (by simpa only [Nat.zero_add,hdec] using hc)
          (by simp [bviSem.dec_clock,st,bviProps.inc_clock])
        simpa only [env,bvlSem.list_to_v,List.flatten_cons,List.length_append,Nat.add_assoc] using heval
      · simpa [cons_tag,nil_tag] using
          _root_.Aux.M11PartB.evaluate_tag (bviProps.inc_clock (c+1) s)
            [.Block cons_tag [.RefPtr True p,bvlSem.list_to_v (ps.map (.RefPtr True))],.Number (Int.ofNat n)]
            0 cons_tag [.RefPtr True p,bvlSem.list_to_v (ps.map (.RefPtr True))] (by simp) rfl nil_tag 0

/- HOL4: ∀lv ps wss (s:('c,'ffi) bviSem$state) ds1 ds2 n.
   (?md. lookup SumListLength_location s.code = SOME (2,SND SumListLength_code,md)) ∧
   (?md. lookup ConcatByte_location s.code = SOME (3,SND ConcatByte_code,md)) ∧
   v_to_list lv = SOME (MAP (RefPtr T) ps) ∧ dst ∉ set ps ∧
   MAP (FLOOKUP s.refs) ps = MAP (SOME o ByteArray T) wss ∧
   FLOOKUP s.refs dst = SOME (ByteArray T (ds1++ds2)) ∧
   n = LENGTH ds1 ∧ LENGTH (FLAT wss) = LENGTH ds2
   ⇒
   ∃c.
     evaluate
       ([SND ConcatByte_code],[lv;Number(&n);RefPtr b dst],inc_clock c s) =
       (Rval [RefPtr b dst], s with refs := s.refs |+ (dst, ByteArray T (ds1++FLAT wss))) -/
theorem evaluate_ConcatByte_code {κ φ : Type} dst b :
    ∀ lv (ps : List Nat) (wss : List (List HOL.word8)) (s : bviSem.state κ φ) ds1 ds2 n,
    (∃ md, sptree.lookup bvl_to_bvi.SumListLength_location s.code = some (2,bvl_to_bvi.SumListLength_code.2,md)) ∧
    (∃ md, sptree.lookup bvl_to_bvi.ConcatByte_location s.code = some (3,bvl_to_bvi.ConcatByte_code.2,md)) ∧
    bvlSem.v_to_list lv = some (ps.map (bvlSem.RefPtr True)) ∧ ¬ dst ∈ ps ∧
    ps.map (HOL.FLOOKUP s.refs) = wss.map (fun ws => some (bvlSem.ByteArray True ws)) ∧
    HOL.FLOOKUP s.refs dst = some (.ByteArray True (ds1++ds2)) ∧ n = ds1.length ∧
    wss.flatten.length = ds2.length →
    ∃ c, bviSem.evaluate ([bvl_to_bvi.ConcatByte_code.2],[lv,.Number (Int.ofNat n),.RefPtr b dst],bviProps.inc_clock c s) =
      (.Rval [.RefPtr b dst], {s with refs := HOL.FUPDATE s.refs (dst,.ByteArray True (ds1++wss.flatten))}) := by
  intro lv ps
  induction ps generalizing lv with
  | nil =>
    intro wss s ds1 ds2 n ⟨_,_,hv,_,hr,hd,hn,hlen⟩
    cases wss with
    | cons ws wss => simp at hr
    | nil =>
      have hz : ds2=[] := by cases ds2 <;> simp_all
      subst ds2
      obtain rfl := _root_.Aux.M11PartB.v_to_list_to_v lv _ hv
      have hu := _root_.Aux.M11PartB.fupdate_same s.refs dst _ hd
      refine ⟨0,?_⟩
      simp only [List.map_nil,bvl_to_bvi.ConcatByte_code,bvlSem.list_to_v]
      rw [_root_.Aux.M11PartB.evaluate_if_true]
      · simpa [bviSem.evaluate.eq_3,bviProps.inc_clock,HOL.EL,HOL.HD,HOL.TL] using
          congrArg (fun refs => s.refs=refs) hu
      · simpa using _root_.Aux.M11PartB.evaluate_tag (bviProps.inc_clock 0 s)
          [.Block nil_tag [],.Number (Int.ofNat n),.RefPtr b dst]
          0 nil_tag [] (by simp) rfl nil_tag 0
  | cons p ps ih =>
    intro wss s ds1 ds2 n ⟨hsl,hcl,hv,hnot,hr,hd,hn,hlen⟩
    cases wss with
    | nil => simp at hr
    | cons bs wss =>
      subst n
      obtain rfl := _root_.Aux.M11PartB.v_to_list_to_v lv _ hv
      simp only [List.map_cons,List.cons.injEq] at hr
      have hnot' : ¬ dst ∈ ps := fun h => hnot (List.mem_cons_of_mem _ h)
      have hbound : bs.length ≤ ds2.length := by simp only [List.flatten_cons,List.length_append] at hlen; omega
      let ds := ds1++bs++ds2.drop bs.length
      let s' := {s with refs := HOL.FUPDATE s.refs (dst,.ByteArray True ds)}
      have hrmap : ps.map (HOL.FLOOKUP s'.refs) = wss.map (fun ws => some (.ByteArray True ws)) := by
        rw [← hr.2]
        apply List.map_congr_left
        intro q hq
        have hqd : q ≠ dst := by rintro rfl; exact hnot' hq
        simp [s',HOL.FLOOKUP,HOL.FUPDATE,hqd]
      obtain ⟨c,hc⟩ := ih (bvlSem.list_to_v (ps.map (.RefPtr True))) wss s' (ds1++bs)
        (ds2.drop bs.length) (ds1++bs).length
        ⟨hsl,hcl,_root_.Aux.M11PartB.list_to_v_to_list _,hnot',hrmap,
          by simp [s',ds,HOL.FLOOKUP,HOL.FUPDATE],rfl,
          by simp only [List.length_drop]; simp only [List.flatten_cons,List.length_append] at hlen; omega⟩
      have hfinal : {s' with refs := HOL.FUPDATE s'.refs (dst,.ByteArray True ((ds1++bs)++wss.flatten))} =
          {s with refs := HOL.FUPDATE s.refs (dst,.ByteArray True (ds1++(bs::wss).flatten))} := by
        simp [s',_root_.Aux.M11PartB.fupdate_overwrite,List.append_assoc]
      rw [hfinal] at hc
      let env := [bvlSem.list_to_v ((p::ps).map (.RefPtr True)),.Number (Int.ofNat ds1.length),.RefPtr b dst]
      let env1 := .RefPtr True p :: env
      let env2 := .Number (Int.ofNat bs.length) :: env1
      let env3 := bvlSem.Unit :: env2
      let st := bviProps.inc_clock (c+1) s
      let st' := bviProps.inc_clock (c+1) s'
      have hhead := _root_.Aux.M11PartB.evaluate_head st env (.RefPtr True p) (ps.map (.RefPtr True))
        0 (by simp [env]) rfl
      have hvar : bviSem.evaluate ([bvi.Var 0],env1,st) = (.Rval [.RefPtr True p],st) := by
        simp [bviSem.evaluate.eq_3,env1,env,HOL.EL,HOL.HD]
      have hlenbyte := _root_.Aux.M11PartB.evaluate_lengthbyte st env1 _ True p True bs hvar hr.1
      have hcopy := _root_.Aux.M11PartB.evaluate_copybyte st env2 p dst b True bs ds1 ds2 3 4 0 1
        (by simp [env2,env1,env]) (by simp [env2,env1,env])
        (by simp [env2,env1,env]) (by simp [env2,env1,env]) rfl rfl rfl rfl hr.1 hd hbound
      have hcopy' : bviSem.evaluate ([.Op (.MemOp (.CopyByte False))
          [.Var 3,.Var 4,.Var 0,.Op (.IntOp (.Const 0)) [],.Var 1]],env2,st) =
          (.Rval [bvlSem.Unit],st') := by simpa [st,st',s',ds,bviProps.inc_clock] using hcopy
      have htail := _root_.Aux.M11PartB.evaluate_tail st' env3 (.RefPtr True p) (ps.map (.RefPtr True))
        3 (by simp [env3,env2,env1,env]) rfl
      have hsmall := _root_.Aux.M11PartB.evaluate_small_add_vars st' env3 ds1.length bs.length
        (.RefPtr b dst) (32*ds.length) 5 4 1
        (by simp [env3,env2,env1,env]) (by simp [env3,env2,env1,env]) (by simp [env3,env2,env1,env])
        rfl rfl rfl (by simp [bvlSem.smallnum_witness_length,st',bviProps.inc_clock,s',HOL.FLOOKUP,HOL.FUPDATE])
        (by have hh := (bounded_smallnum_app_num bs.length ds1.length (32*ds.length)).1 (by simp [ds]; omega)
            simpa only [Nat.add_comm] using hh)
      have hdst : bviSem.evaluate ([bvi.Var 5],env3,st') = (.Rval [.RefPtr b dst],st') := by
        simp [bviSem.evaluate.eq_3,env3,env2,env1,env,HOL.EL,HOL.HD,HOL.TL]
      have hargs := _root_.Aux.M11PartB.evaluate_cons_same st' env3 _ _ _ _ htail
        (_root_.Aux.M11PartB.evaluate_cons_same st' env3 _ _ _ _ hsmall hdst)
      have hdec : bviSem.dec_clock 1 st' = bviProps.inc_clock c s' := by
        simp [st',bviSem.dec_clock,bviProps.inc_clock,Nat.add_assoc]
      have heval := _root_.Aux.M11PartB.evaluate_call_success st' _ env3 _
        [bvlSem.list_to_v (ps.map (.RefPtr True)),.Number (Int.ofNat (ds1.length+bs.length)),.RefPtr b dst]
        bvl_to_bvi.ConcatByte_code.2 bvl_to_bvi.ConcatByte_location 0 _ _ hargs
        (by obtain ⟨md,hl⟩ := hcl; simp [bvlSem.find_code,st',s',bviProps.inc_clock,hl])
        (by simp [st',s',bviProps.inc_clock])
        (by simpa only [Nat.zero_add,hdec,List.length_append] using hc)
        (by simp [bviSem.dec_clock,st',s',bviProps.inc_clock])
      refine ⟨c+1,?_⟩
      simp only [bvl_to_bvi.ConcatByte_code,List.map_cons,bvlSem.list_to_v]
      rw [_root_.Aux.M11PartB.evaluate_if_false]
      · change bviSem.evaluate ([bvi.Let _ _],env,st) = _
        rw [_root_.Aux.M11PartB.evaluate_let_same _ _ _ _ _ hhead]
        change bviSem.evaluate ([bvi.Let _ _],env1,st) = _
        rw [_root_.Aux.M11PartB.evaluate_let_same _ _ _ _ _ hlenbyte]
        change bviSem.evaluate ([bvi.Let _ _],env2,st) = _
        rw [_root_.Aux.M11PartB.evaluate_let_to _ _ _ _ _ _ hcopy' (by simp [st,st',s',bviProps.inc_clock])]
        exact heval
      · simpa [cons_tag,nil_tag] using _root_.Aux.M11PartB.evaluate_tag st env
          0 cons_tag [.RefPtr True p,bvlSem.list_to_v (ps.map (.RefPtr True))] (by simp [env]) rfl nil_tag 0

/- HOL4: !l n. EVERY isVar l ==> (∃aux. compile_exps n l = (MAP (Var o destVar) l ,aux,n) ∧ append aux = []) -/
theorem compile_exps_Var_list : ∀ l n, HOL.EVERY bvlProps.isVar l →
    ∃ aux, bvl_to_bvi.compile_exps n l = (l.map (bvi.Var ∘ bvlProps.destVar),aux,n) ∧ misc.append aux = [] := by
  have hc : ∀ l fuel n, l.length + 1 ≤ fuel → HOL.EVERY bvlProps.isVar l →
      ∃ aux, bvl_to_bvi.compileL fuel n l =
        (l.map (bvi.Var ∘ bvlProps.destVar),aux,n) ∧ misc.append aux = [] := by
    intro l
    induction l with
    | nil =>
      intro fuel n hf _
      cases fuel with
      | zero => omega
      | succ fuel => exact ⟨.Nil,rfl,rfl⟩
    | cons x xs ih =>
      intro fuel n hf hv
      cases x <;> simp only [HOL.EVERY,bvlProps.isVar,false_and] at hv <;> try contradiction
      rename_i v
      cases fuel with
      | zero => simp at hf
      | succ fuel =>
        cases fuel with
        | zero => simp at hf
        | succ fuel =>
          obtain ⟨aux,he,ha⟩ := ih (fuel+1) n (by simp only [List.length_cons] at hf; omega) hv.2
          refine ⟨aux,?_,ha⟩
          simp [bvl_to_bvi.compileL,bvl_to_bvi.compileE,he,misc.SmartAppend,
            bvlProps.destVar,Function.comp_def]
  have hb : ∀ l acc, HOL.EVERY bvlProps.isVar l →
      l.length + acc ≤ (l.map bvl.exp_size).foldl (· + ·) acc := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro acc hv
      cases x <;> simp only [HOL.EVERY,bvlProps.isVar,false_and] at hv <;> try contradiction
      rename_i v
      have h := ih (acc+(1+v)) hv.2
      simp only [List.length_cons,List.map_cons,List.foldl_cons,bvl.exp_size]
      omega
  intro l n hv
  exact hc l _ n (by have h := hb l 0 hv; omega) hv

/- HOL4: ∀i env s. evaluate ([compile_int i],env,s) = (Rval [Number i],s) -/
theorem compile_int_thm {κ φ : Type} : ∀ i env (s : bviSem.state κ φ),
    bviSem.evaluate ([bvl_to_bvi.compile_int i],env,s) = (.Rval [.Number i],s) := by
  intro i env s
  unfold bvl_to_bvi.compile_int
  split
  · rename_i h
    rw [bviSem.evaluate, bviSem.evaluate]
    simp only [bviSem.fix_clock, Nat.min_self, List.reverse_nil]
    simp [bviSem.do_app, bviSem.do_app_aux, backend_common.small_enough_int,
      bvl_to_bvi.large_int] at *
    simp_all [bviSem.do_app, bviSem.do_app_aux, backend_common.small_enough_int]
  · rw [bviSem.evaluate, bviSem.evaluate]
    simp [bviSem.fix_clock, bviSem.do_app, bviSem.do_app_aux,
      bvlSem.do_app, bvlSem.do_build_const, bvlSem.do_build, bvlSem.do_part, HOL.UPDATE,
      bviSem.bvl_to_bvi, bviSem.bvi_to_bvl]

/- HOL4: 0 < LENGTH (l1 ++ l2) ⇒ HD (l1 ++ l2 ++ l3) = HD (l1 ++ l2) -/
theorem HD_APPEND3 {α : Type} [Nonempty α] (l1 l2 l3 : List α) :
    0 < (l1++l2).length → HOL.HD (l1++l2++l3) = HOL.HD (l1++l2) := by
  cases l1 <;> cases l2 <;> simp [HOL.HD]

/- HOL4: ∀(n:num) xs n vs (s:('c,'ffi) bviSem$state) env.
    bVarBound (LENGTH vs) xs /\ handle_ok xs ==>
    (evaluate (FST (compile_exps n xs),vs ++ env,s) =
     evaluate (FST (compile_exps n xs),vs,s)) -/
theorem iEval_bVarBound {κ φ : Type} :
    ∀ (n₀ : Nat) xs n vs (s : bviSem.state κ φ) env,
    bvlProps.bVarBound vs.length xs ∧ bvl_handleProof.handle_ok xs →
    bviSem.evaluate ((bvl_to_bvi.compile_exps n xs).1,vs++env,s) =
    bviSem.evaluate ((bvl_to_bvi.compile_exps n xs).1,vs,s) := by
  intro n₀ xs n vs s env h
  exact _root_.Aux.M11PartB.evaluate_ibounds
    ((bvl_to_bvi.compile_exps n xs).1,vs,s) env
    (_root_.Aux.M11PartB.compile_exps_bound n vs.length xs h.1)

/- HOL4: ∀x. v_to_list (adjust_bv f x) = OPTION_MAP (MAP (adjust_bv f)) (v_to_list x) -/
theorem v_to_list_adjust (f : Nat → Nat) : ∀ x,
    bvlSem.v_to_list (adjust_bv f x) =
    Option.map (List.map (adjust_bv f)) (bvlSem.v_to_list x) := by
  intro x
  induction x using bvlSem.v_to_list.induct <;>
    simp_all [bvlSem.v_to_list, adjust_bv]
  all_goals
    first
    | (split <;> simp_all)
    | (rename_i x h1 h2
       cases x <;> simp_all [adjust_bv, bvlSem.v_to_list]
       rename_i tag xs
       cases xs with
       | nil => simp_all
       | cons a xs =>
         cases xs with
         | nil => simp [adjust_bv, bvlSem.v_to_list]
         | cons b xs =>
           cases xs <;> simp_all [adjust_bv, bvlSem.v_to_list])

/- HOL4: state_rel b s t /\ bvlSem$smallnum_witness_length s.refs v = SOME len ==>
  bvlSem$smallnum_witness_length t.refs (adjust_bv b v) = SOME len -/
theorem smallnum_witness_length_adjust {κ φ : Type} b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) v len :
    state_rel b s t ∧ bvlSem.smallnum_witness_length s.refs v = some len →
    bvlSem.smallnum_witness_length t.refs (adjust_bv b v) = some len := by
  intro ⟨hr,hv⟩
  cases v <;> simp only [bvlSem.smallnum_witness_length] at hv <;> try contradiction
  · rename_i tag xs
    have ha := v_to_list_adjust b (.Block tag xs)
    simp only [adjust_bv] at ha
    simp only [adjust_bv, bvlSem.smallnum_witness_length, List.length_map, ha]
    cases hl : bvlSem.v_to_list (.Block tag xs) <;> simp_all
  · rename_i flag p
    cases hl : HOL.FLOOKUP s.refs p with
    | none => simp [hl] at hv
    | some ref =>
      cases ref <;> simp only [hl] at hv <;> try contradiction
      · have hh := state_rel_FLOOKUP_valueArray b s t _ _ ⟨hr,hl⟩
        simpa [adjust_bv, bvlSem.smallnum_witness_length, hh] using hv
      · have hh := state_rel_FLOOKUP_byteArray b s t _ _ _ ⟨hr,hl⟩
        simpa [adjust_bv, bvlSem.smallnum_witness_length, hh] using hv

/- HOL4: (∀refs x1 x2.
     refs = r.refs ∧ state_rel b2 r t2 ∧
     bv_ok r.refs x1 ∧ bv_ok r.refs x2 ⇒
     do_cmp t2.refs (adjust_bv b2 x1) (adjust_bv b2 x2) = do_cmp refs x1 x2) ∧
  (∀refs xs ys.
     refs = r.refs ∧ state_rel b2 r t2 ∧
     EVERY (bv_ok r.refs) xs ∧ EVERY (bv_ok r.refs) ys ⇒
     do_cmp_list t2.refs (MAP (adjust_bv b2) xs) (MAP (adjust_bv b2) ys) =
     do_cmp_list refs xs ys) -/
theorem do_cmp_adjust_lemma {κ φ : Type} (r : bvlSem.state (Nat × κ) φ) (t2 : bviSem.state κ φ) b2 :
    (∀ refs x1 x2, refs = r.refs ∧ state_rel b2 r t2 ∧ bv_ok r.refs x1 ∧ bv_ok r.refs x2 →
      bvlSem.do_cmp t2.refs (adjust_bv b2 x1) (adjust_bv b2 x2) = bvlSem.do_cmp refs x1 x2) ∧
    (∀ refs xs ys, refs = r.refs ∧ state_rel b2 r t2 ∧ HOL.EVERY (bv_ok r.refs) xs ∧ HOL.EVERY (bv_ok r.refs) ys →
      bvlSem.do_cmp_list t2.refs (xs.map (adjust_bv b2)) (ys.map (adjust_bv b2)) = bvlSem.do_cmp_list refs xs ys) := by
  set_option maxHeartbeats 4000000 in
  have both (hr : state_rel b2 r t2) :
      (∀ x y, bv_ok r.refs x → bv_ok r.refs y →
        bvlSem.do_cmp t2.refs (adjust_bv b2 x) (adjust_bv b2 y) = bvlSem.do_cmp r.refs x y) ∧
      (∀ xs ys, HOL.EVERY (bv_ok r.refs) xs → HOL.EVERY (bv_ok r.refs) ys →
        bvlSem.do_cmp_list t2.refs (xs.map (adjust_bv b2)) (ys.map (adjust_bv b2)) =
          bvlSem.do_cmp_list r.refs xs ys) := by
    have bytes (k) (hk : HOL.FDOM r.refs k) :
        (match HOL.FLOOKUP t2.refs (b2 k) with
          | some (.ByteArray f bs) => if f then some bs else none
          | _ => none) =
        (match HOL.FLOOKUP r.refs k with
          | some (.ByteArray f bs) => if f then some bs else none
          | _ => none) := by
      have hh := hr.2.1 k
      cases he : HOL.FLOOKUP r.refs k with
      | none => simp [HOL.FDOM,HOL.FLOOKUP] at *; simp_all
      | some ref =>
        cases ref <;> simp only [he] at hh
        all_goals simp only [hh]
    have ptr (l n c m) (hn : HOL.FDOM r.refs n) (hm : HOL.FDOM r.refs m) :
        bvlSem.do_cmp t2.refs (.RefPtr l (b2 n)) (.RefPtr c (b2 m)) =
          bvlSem.do_cmp r.refs (.RefPtr l n) (.RefPtr c m) := by
      simp only [bvlSem.do_cmp]
      split
      · have he : b2 n = b2 m ↔ n = m := ⟨hr.1.2 n m hn hm, congrArg b2⟩
        simp only [he]
        congr 1
        · have h := bytes n hn
          cases ht : HOL.FLOOKUP t2.refs (b2 n) with
          | none =>
            cases hs : HOL.FLOOKUP r.refs n with
            | none => rfl
            | some v => cases v <;> simpa only [ht,hs] using h
          | some v =>
            cases v <;> cases hs : HOL.FLOOKUP r.refs n with
            | none => simpa only [ht,hs] using h
            | some w => cases w <;> simpa only [ht,hs] using h
        · have h := bytes m hm
          cases ht : HOL.FLOOKUP t2.refs (b2 m) with
          | none =>
            cases hs : HOL.FLOOKUP r.refs m with
            | none => rfl
            | some v => cases v <;> simpa only [ht,hs] using h
          | some v =>
            cases v <;> cases hs : HOL.FLOOKUP r.refs m with
            | none => simpa only [ht,hs] using h
            | some w => cases w <;> simpa only [ht,hs] using h
      · rfl
    apply bvlSem.do_cmp.mutual_induct r.refs
    all_goals intros
    all_goals simp only [bv_ok,HOL.EVERY] at *
    all_goals clear bytes
    all_goals try (simp only [adjust_bv]; apply ptr <;> assumption)
    all_goals try rfl
    case case15 x y h1 h2 h3 h4 hx hy =>
      cases x <;> cases y
      all_goals first
        | exact False.elim (h1 _ _ rfl rfl)
        | exact False.elim (h2 _ _ rfl rfl)
        | exact False.elim (h3 _ _ _ _ rfl rfl)
        | exact False.elim (h4 _ _ _ _ rfl rfl)
        | simp only [adjust_bv,bvlSem.do_cmp]
    all_goals try simp only [_root_.Aux.M11PartB.every_iff,bvlSem.isClos,List.length_map] at *
    all_goals try (simp [adjust_bv,bvlSem.do_cmp,bvlSem.isClos,
      List.length_map,List.map_eq_nil_iff, *])
    all_goals try grind only
    case case19 x xs y ys he ihv ihl hx hy =>
      simp only [List.map_cons,bvlSem.do_cmp_list,ihv hx.1 hy.1,he,ite_true]
      exact ihl hx.2 hy.2
    case case20 x xs y ys n he hn ihv hx hy =>
      simp only [List.map_cons,bvlSem.do_cmp_list,ihv hx.1 hy.1,he,if_neg hn]
    case case21 x xs y ys he ihv hx hy =>
      simp only [List.map_cons,bvlSem.do_cmp_list,ihv hx.1 hy.1]
  constructor
  · rintro refs x y ⟨rfl,hr,hx,hy⟩
    exact (both hr).1 x y hx hy
  · rintro refs xs ys ⟨rfl,hr,hx,hy⟩
    exact (both hr).2 xs ys hx hy

/- HOL4: do_cmp r.refs x1 x2 = Cmp_val result ∧ state_rel b2 r t2 ∧
  bv_ok r.refs x1 ∧ bv_ok r.refs x2 ⇒
  do_cmp t2.refs (adjust_bv b2 x1) (adjust_bv b2 x2) = Cmp_val result -/
theorem do_cmp_adjust {κ φ : Type} (r : bvlSem.state (Nat × κ) φ) (t2 : bviSem.state κ φ) b2 x1 x2 result :
    bvlSem.do_cmp r.refs x1 x2 = .Cmp_val result ∧ state_rel b2 r t2 ∧ bv_ok r.refs x1 ∧ bv_ok r.refs x2 →
      bvlSem.do_cmp t2.refs (adjust_bv b2 x1) (adjust_bv b2 x2) = .Cmp_val result := by
  intro ⟨he, hr, h1, h2⟩
  rw [(do_cmp_adjust_lemma r t2 b2).1 r.refs x1 x2 ⟨rfl, hr, h1, h2⟩, he]

/- HOL4: !xs.
   list_to_v (MAP (adjust_bv b) xs) = adjust_bv b (list_to_v xs) -/
theorem list_to_v_adjust : ∀ (xs : List bvlSem.v) (b : Nat → Nat), bvlSem.list_to_v (xs.map (adjust_bv b)) = adjust_bv b (bvlSem.list_to_v xs) := by
  intro xs b
  induction xs <;> simp [bvlSem.list_to_v, adjust_bv, *]

/- HOL4: !xs ys.
     list_to_v (MAP (adjust_bv b) xs) = adjust_bv b (list_to_v xs) /\
     list_to_v (MAP (adjust_bv b) xs) = adjust_bv b (list_to_v xs) ==>
      list_to_v (MAP (adjust_bv b) (xs ++ ys)) =
      adjust_bv b (list_to_v (xs ++ ys)) -/
theorem list_to_v_adjust_APPEND (b : Nat → Nat) : ∀ xs ys,
    bvlSem.list_to_v (xs.map (adjust_bv b)) = adjust_bv b (bvlSem.list_to_v xs) ∧
    bvlSem.list_to_v (xs.map (adjust_bv b)) = adjust_bv b (bvlSem.list_to_v xs) →
    bvlSem.list_to_v ((xs++ys).map (adjust_bv b)) = adjust_bv b (bvlSem.list_to_v (xs++ys)) := by
  intro xs ys _
  exact list_to_v_adjust (xs ++ ys) b

/- HOL4: state_rel b s (t:('c,'ffi) bviSem$state) ∧ ptr ∈ FDOM s.refs ⇒
  state_rel b
    (s with refs := s.refs |+ (ptr,ByteArray m ws))
    (t with refs := t.refs |+ (b ptr,ByteArray m ws)) -/
theorem state_rel_update_bytearray {κ φ : Type} b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) ptr m ws :
    state_rel b s t ∧ HOL.FDOM s.refs ptr →
    state_rel b {s with refs := HOL.FUPDATE s.refs (ptr,.ByteArray m ws)}
      {t with refs := HOL.FUPDATE t.refs (b ptr,.ByteArray m ws)} := by
  intro ⟨hr,hp⟩
  rcases hr with ⟨hi,hl,hffi,hg,hs⟩
  have ds := _root_.Aux.M11PartB.fdom_update_same s.refs ptr (.ByteArray m ws) hp
  have dt := _root_.Aux.M11PartB.fdom_update_same t.refs (b ptr) (.ByteArray m ws) (hi.1 ptr hp)
  refine ⟨?_,?_,hffi,?_,hs⟩
  · simpa only [ds,dt] using hi
  · intro k
    by_cases hk : k = ptr
    · subst k
      simp [HOL.FLOOKUP, HOL.FUPDATE]
    · cases he : HOL.FLOOKUP s.refs k with
      | none => simp only [_root_.Aux.M11PartB.flookup_update, if_neg hk, he]
      | some ref =>
        have hd : HOL.FDOM s.refs k := by simp [HOL.FDOM, HOL.FLOOKUP] at *; simp_all
        have hn : b k ≠ b ptr := fun h => hk (hi.2 k ptr hd hp h)
        have hh := hl k
        cases ref <;> simpa [HOL.FLOOKUP, HOL.FUPDATE, hk, hn, he] using hh
  · intro p hp'
    obtain ⟨hni,z,hz,hlen⟩ := hg p hp'
    have hn : p ≠ b ptr := fun h => hni ⟨ptr,h,hp⟩
    refine ⟨?_,z,?_,hlen⟩
    · simpa only [ds] using hni
    · simpa [HOL.FLOOKUP, HOL.FUPDATE, hn] using hz

/- HOL4: state_rel b s (t:('c,'ffi) bviSem$state) /\ ptr IN FDOM s.refs ==>
  state_rel b
    (s with refs := s.refs |+ (ptr,ValueArray values))
    (t with refs := t.refs |+ (b ptr,ValueArray (MAP (adjust_bv b) values))) -/
theorem state_rel_update_valuearray {κ φ : Type} b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) ptr values :
    state_rel b s t ∧ HOL.FDOM s.refs ptr →
    state_rel b {s with refs := HOL.FUPDATE s.refs (ptr,.ValueArray values)}
      {t with refs := HOL.FUPDATE t.refs (b ptr,.ValueArray (values.map (adjust_bv b)))} := by
  intro ⟨hr,hp⟩
  rcases hr with ⟨hi,hl,hffi,hg,hs⟩
  have ds := _root_.Aux.M11PartB.fdom_update_same s.refs ptr (.ValueArray values) hp
  have dt := _root_.Aux.M11PartB.fdom_update_same t.refs (b ptr)
    (.ValueArray (values.map (adjust_bv b))) (hi.1 ptr hp)
  refine ⟨?_,?_,hffi,?_,hs⟩
  · simpa only [ds,dt] using hi
  · intro k
    by_cases hk : k = ptr
    · subst k
      simp [HOL.FLOOKUP, HOL.FUPDATE]
    · cases he : HOL.FLOOKUP s.refs k with
      | none => simp only [_root_.Aux.M11PartB.flookup_update, if_neg hk, he]
      | some ref =>
        have hd : HOL.FDOM s.refs k := by simp [HOL.FDOM, HOL.FLOOKUP] at *; simp_all
        have hn : b k ≠ b ptr := fun h => hk (hi.2 k ptr hd hp h)
        have hh := hl k
        cases ref <;> simpa [HOL.FLOOKUP, HOL.FUPDATE, hk, hn, he] using hh
  · intro p hp'
    obtain ⟨hni,z,hz,hlen⟩ := hg p hp'
    have hn : p ≠ b ptr := fun h => hni ⟨ptr,h,hp⟩
    refine ⟨?_,z,?_,hlen⟩
    · simpa only [ds] using hni
    · simpa [HOL.FLOOKUP, HOL.FUPDATE, hn] using hz

/- HOL4: state_rel b2 s5 t2 /\
  (!i. op ≠ IntOp (Const i)) /\ (op ≠ MemOp Ref) /\
  (∀flag. op ≠ MemOp (RefByte flag)) ∧ (op ≠ MemOp RefArray) ∧
  (∀n. op ≠ GlobOp (Global n)) ∧ (∀n. op ≠ GlobOp (SetGlobal n)) ∧ (op ≠ GlobOp AllocGlobal) ∧
  op ≠ Install /\
  (∀t. op ≠ ThunkOp t) ∧
  (∀n. op ≠ BlockOp (FromList n)) ∧ (op ≠ MemOp FromListByte) ∧
  (op ≠ MemOp ToListByte) ∧ (∀c. op ≠ BlockOp (Build c)) ∧ op ≠ MemOp XorByte ∧
  (∀b. op ≠ MemOp (CopyByte b)) ∧ (op ≠ MemOp ConcatByteVec) ∧ (∀n. op ≠ Label n) ∧
  (do_app op (REVERSE a) s5 = Rval (q,r)) /\ EVERY (bv_ok s5.refs) (REVERSE a) ==>
  ?t3. (do_app op (MAP (adjust_bv b2) (REVERSE a)) t2 =
        Rval (adjust_bv b2 q,t3)) /\
      state_rel b2 r t3 -/
theorem do_app_adjust {κ φ : Type} b2 (s5 : bvlSem.state (Nat × κ) φ) (t2 : bviSem.state κ φ) op (a : List bvlSem.v) q r :
    state_rel b2 s5 t2 ∧
    (∀ i, op ≠ .IntOp (.Const i)) ∧ op ≠ .MemOp .Ref ∧
    (∀ flag, op ≠ .MemOp (.RefByte flag)) ∧ op ≠ .MemOp .RefArray ∧
    (∀ n, op ≠ .GlobOp (.Global n)) ∧ (∀ n, op ≠ .GlobOp (.SetGlobal n)) ∧ op ≠ .GlobOp .AllocGlobal ∧
    op ≠ .Install ∧ (∀ t, op ≠ .ThunkOp t) ∧
    (∀ n, op ≠ .BlockOp (.FromList n)) ∧ op ≠ .MemOp .FromListByte ∧ op ≠ .MemOp .ToListByte ∧
    (∀ c, op ≠ .BlockOp (.Build c)) ∧ op ≠ .MemOp .XorByte ∧
    (∀ b, op ≠ .MemOp (.CopyByte b)) ∧ op ≠ .MemOp .ConcatByteVec ∧ (∀ n, op ≠ .Label n) ∧
    bvlSem.do_app op a.reverse s5 = .Rval (q,r) ∧ HOL.EVERY (bv_ok s5.refs) a.reverse →
    ∃ t3, bviSem.do_app op (a.reverse.map (adjust_bv b2)) t2 = .Rval (adjust_bv b2 q,t3) ∧ state_rel b2 r t3 := by
  set_option maxHeartbeats 4000000 in
  generalize a.reverse = xs
  clear a
  rintro ⟨hr,hconst,href,hbyte,harr,hglobal,hset,halloc,hinst,hthunk,hfrom,hfb,htb,hbuild,hxor,hcopy,hconcat,hlab,he,hxs⟩
  have bytes k f ws (h : FLOOKUP s5.refs k = some (.ByteArray f ws)) :
      FLOOKUP t2.refs (b2 k) = some (.ByteArray f ws) :=
    state_rel_FLOOKUP_byteArray b2 s5 t2 f ws k ⟨hr,h⟩
  have arrays k vs (h : FLOOKUP s5.refs k = some (.ValueArray vs)) :
      FLOOKUP t2.refs (b2 k) = some (.ValueArray (vs.map (adjust_bv b2))) :=
    state_rel_FLOOKUP_valueArray b2 s5 t2 k vs ⟨hr,h⟩
  have numlt (i : Int) (n : Nat) (h : 0 ≤ i ∧ i < (n : Int)) : HOL.Num i < n := by
    have hi := Int.toNat_of_nonneg h.1
    rw [← hi]
    change HOL.Num (Int.ofNat i.toNat) < n
    rw [_root_.Aux.M11PartB.num_nat]
    omega
  have intapp iop xs v (hc : ∀ i, iop ≠ closLang.int_op.Const i)
      (h : bvlSem.do_int_app iop xs = some v) :
      bviSem.do_app (.IntOp iop) (xs.map (adjust_bv b2)) t2 = .Rval (adjust_bv b2 v,t2) := by
    unfold bvlSem.do_int_app at h
    repeat' first
      | contradiction
      | split at h
    all_goals try exact False.elim (hc _ rfl)
    all_goals try cases h
    all_goals try (solve | simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bvlSem.do_int_app,bviSem.bvi_to_bvl,bviSem.bvl_to_bvi,adjust_bv,adjust_bv_Boolv, *])
    next o i j =>
      cases ha : backendProps.bounded_smallnum_app none o i j with
      | none => simp [ha,HOL.OPTION_MAP] at h
      | some val =>
        have hat := backendProps.bounded_smallnum_app_arch o i j val t2.arch_width ha
        cases val <;> simp [ha,HOL.OPTION_MAP] at h
        all_goals subst v
        all_goals simp [bviSem.do_app,bviSem.do_app_aux,hat,adjust_bv_Boolv,adjust_bv]
  have wordapp wop xs v (h : bvlSem.do_word_app wop xs = some v) :
      bviSem.do_app (.WordOp wop) (xs.map (adjust_bv b2)) t2 = .Rval (adjust_bv b2 v,t2) := by
    unfold bvlSem.do_word_app at h
    repeat' first
      | contradiction
      | split at h
    all_goals cases h
    all_goals simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
      bvlSem.do_word_app,bviSem.bvi_to_bvl,bviSem.bvl_to_bvi,adjust_bv,adjust_bv_Boolv, *]
  have hffi : s5.ffi = t2.ffi := hr.2.2.1
  have hpo : t2.ptr_eq_oracle = s5.ptr_eq_oracle := by
    rcases hr with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩
    exact h
  have ffi_rel (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) (ffi' : ffi.ffi_state φ)
      (h : state_rel b2 s t) : state_rel b2 {s with ffi := ffi'} {t with ffi := ffi'} := by
    rcases h with ⟨hi,hl,_,hg,hs⟩
    exact ⟨hi,hl,rfl,hg,hs⟩
  have ptr_rel oracle : state_rel b2 {s5 with ptr_eq_oracle := oracle}
      {t2 with ptr_eq_oracle := oracle} := by
    rcases hr with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_,h16⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,rfl,h16⟩
  cases op <;> simp only [bvlSem.do_app] at he
  all_goals repeat' first
    | contradiction
    | split at he
  all_goals try contradiction
  all_goals cases he
  all_goals try exact False.elim (hconst _ rfl)
  all_goals try exact False.elim (hbyte _ rfl)
  all_goals try exact False.elim (hglobal _ rfl)
  all_goals try exact False.elim (hset _ rfl)
  all_goals try exact False.elim (hthunk _ rfl)
  all_goals try exact False.elim (hfrom _ rfl)
  all_goals try exact False.elim (hbuild _ rfl)
  all_goals try exact False.elim (hcopy _ rfl)
  all_goals try exact False.elim (hlab _ rfl)
  all_goals expose_names
  all_goals try have hb0 := bytes _ _ _ heq
  all_goals try have hb1 := bytes _ _ _ heq_1
  all_goals try have hb2 := bytes _ _ _ heq_2
  all_goals try have ha0 := arrays _ _ heq
  all_goals try have ha1 := arrays _ _ heq_1
  all_goals try have ha2 := arrays _ _ heq_2
  all_goals simp only [closLang.op.IntOp.injEq] at *
  all_goals subst_vars
  all_goals try have hci (i : Int) : iop ≠ closLang.int_op.Const i :=
    fun hh => hconst i (congrArg closLang.op.IntOp hh)
  all_goals clear hconst href hbyte harr hglobal hset halloc hinst hthunk hfrom hfb htb hbuild hxor hcopy hconcat hlab
  all_goals try simp only [HOL.EVERY,bv_ok,and_true,true_and] at hxs
  all_goals try have hcmp := do_cmp_adjust s5 t2 b2 _ _ _ ⟨heq,hr,hxs⟩
  all_goals try have hn := numlt _ _ h
  all_goals try have hw := smallnum_witness_length_adjust b2 s5 t2 _ _ ⟨hr,heq_1⟩
  all_goals try exact False.elim (hci _ rfl)
  all_goals clear hpo
  all_goals try (solve | (refine ⟨t2,?_,hr⟩; simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,
    bviSem.bvi_to_bvl,bviSem.bvl_to_bvi,adjust_bv,adjust_bv_Unit,adjust_bv_Boolv,
    _root_.Aux.M11PartB.el_map,v_to_list_adjust,list_to_v_adjust_APPEND, HOL.LENGTH, *]))
  all_goals try (solve | (refine ⟨t2,?_,hr⟩; simp [bviSem.do_app,bviSem.do_app_aux,
    bvlSem.do_app,bviSem.bvi_to_bvl,bviSem.bvl_to_bvi,v_to_list_adjust,
    ← list_to_v_adjust,List.map_append, *]))
  all_goals try (solve | exact ⟨t2,intapp _ _ _ hci heq_1,hr⟩)
  all_goals try (solve | exact ⟨t2,wordapp _ _ _ heq,hr⟩)
  all_goals try (solve | (refine ⟨{t2 with refs := HOL.FUPDATE t2.refs (b2 ptr,.ByteArray _ _)},?_,?_⟩
                          · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
                              bviSem.bvl_to_bvi,adjust_bv_Unit,adjust_bv, *]
                          · exact state_rel_update_bytearray b2 s5 t2 _ _ _ ⟨hr,hxs⟩))
  all_goals try (solve | (refine ⟨{t2 with refs := HOL.FUPDATE t2.refs (b2 ptr,.ValueArray _)},?_,?_⟩
                          · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
                              bviSem.bvl_to_bvi,adjust_bv_Unit,adjust_bv,_root_.Aux.M11PartB.lupdate_map, *]
                          · exact state_rel_update_valuearray b2 s5 t2 _ _ ⟨hr,hxs.1⟩))
  all_goals try (solve | (refine ⟨{t2 with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (s5.ptr_eq_oracle 0)) s5.ptr_eq_oracle},?_,ptr_rel _⟩
                          have hpo : t2.ptr_eq_oracle = s5.ptr_eq_oracle := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
                            bviSem.bvl_to_bvi,adjust_bv_Boolv,hcmp,hpo]))
  next =>
    refine ⟨{t2 with refs := FUPDATE t2.refs (b2 ptr,.ByteArray False ws'),ffi := ffi'},?_,?_⟩
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
        bviSem.bvl_to_bvi,adjust_bv_Unit,adjust_bv,hb0,hb1,← hffi,heq_2,h]
    · exact ffi_rel _ _ ffi' (state_rel_update_bytearray b2 s5 t2 ptr False ws' ⟨hr,hxs.2⟩)
  next =>
    have hc (i : Int) : closLang.int_op.Smallnum smallop ≠ .Const i := by
      intro he
      cases he
    exact ⟨t2,intapp _ _ _ hc heq_1,hr⟩
  next =>
    have hv1 : v1 = Boolv True ∨ v1 = Boolv False := by
      by_cases hx : v1 = Boolv True
      · exact Or.inl hx
      · exact Or.inr (Classical.byContradiction (fun hy => h ⟨hx,hy⟩))
    have hv2 : v2 = Boolv True ∨ v2 = Boolv False := by
      by_cases hx : v2 = Boolv True
      · exact Or.inl hx
      · exact Or.inr (Classical.byContradiction (fun hy => h_1 ⟨hx,hy⟩))
    rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
    all_goals refine ⟨t2,?_,hr⟩
    all_goals simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
      bviSem.bvl_to_bvi,adjust_bv_Boolv,bvlSem.Boolv,adjust_bv]
  next =>
    refine ⟨{t2 with refs := FUPDATE t2.refs (b2 ptr,.ByteArray b_1 (LUPDATE (i2w b) (Num i) j))},?_,?_⟩
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
        bviSem.bvl_to_bvi,adjust_bv_Unit,adjust_bv,hb0,h]
    · exact state_rel_update_bytearray b2 s5 t2 ptr b_1 _ ⟨hr,hxs⟩
  next =>
    refine ⟨{t2 with refs := FUPDATE t2.refs (b2 ptr,.ByteArray b
      (LUPDATE (FCP_UPDATE (Num i % 8) (x = Boolv True) (EL (Num i / 8) j)) (Num i / 8) j))},?_,
      state_rel_update_bytearray b2 s5 t2 ptr b _ ⟨hr,hxs.1⟩⟩
    rcases h.2.2 with hx | hx <;> subst x
    all_goals simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
      bviSem.bvl_to_bvi,adjust_bv_Unit,adjust_bv,adjust_bv_Boolv,hb0,h,bvlSem.Boolv]
  next =>
    have cp := _root_.Aux.M11PartB.copy_array_map (adjust_bv b2) ws srcoff len (some (xs,dstoff))
    simp only [Option.map_some,heq_1] at cp
    refine ⟨{t2 with refs := FUPDATE t2.refs (b2 dst,.ValueArray (t.map (adjust_bv b2)))},?_,?_⟩
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
        bviSem.bvl_to_bvi,adjust_bv_Unit,adjust_bv,ha0,h,cp]
    · exact state_rel_update_valuearray b2 s5 t2 dst t ⟨hr,hxs.2⟩
  next =>
    have cp := _root_.Aux.M11PartB.copy_array_map (adjust_bv b2) ws srcoff len (some (ds,dstoff))
    simp only [Option.map_some,heq_2] at cp
    refine ⟨{t2 with refs := FUPDATE t2.refs (b2 dst,.ValueArray (t.map (adjust_bv b2)))},?_,?_⟩
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
        bviSem.bvl_to_bvi,adjust_bv_Unit,adjust_bv,ha0,ha1,h,cp]
    · exact state_rel_update_valuearray b2 s5 t2 dst t ⟨hr,hxs.2⟩
  next =>
    have cp := _root_.Aux.M11PartB.copy_array_map (adjust_bv b2) ws srcoff len none
    simp only [Option.map_none,heq,Option.map_some] at cp
    refine ⟨t2,?_,hr⟩
    simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
      bviSem.bvl_to_bvi,adjust_bv,cp,h]
  next =>
    have cp := _root_.Aux.M11PartB.copy_array_map (adjust_bv b2) xs srcoff len none
    simp only [Option.map_none,heq_1,Option.map_some] at cp
    refine ⟨t2,?_,hr⟩
    simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
      bviSem.bvl_to_bvi,adjust_bv,cp,h,ha0]
  next =>
    refine ⟨{t2 with refs := FUPDATE t2.refs (b2 ptr,.ValueArray ((LUPDATE x (Num i) xs).map (adjust_bv b2)))},?_,?_⟩
    · simp [bviSem.do_app,bviSem.do_app_aux,bvlSem.do_app,bviSem.bvi_to_bvl,
        bviSem.bvl_to_bvi,adjust_bv_Unit,adjust_bv,ha0,h,_root_.Aux.M11PartB.lupdate_map,HOL.LENGTH]
    · exact state_rel_update_valuearray b2 s5 t2 ptr _ ⟨hr,hxs.1⟩

/- HOL4: ∀P.
     (∀env s. P ([],env,s)) ∧
     (∀x y xs env s.
        (∀v3 s1 v1.
           evaluate ([x],env,s) = (v3,s1) ∧ v3 = Rval v1 ⇒
           P (y::xs,env,s1)) ∧ P ([x],env,s) ⇒
        P (x::y::xs,env,s)) ∧ (∀n env s. P ([Var n],env,s)) ∧
     (∀x1 x2 x3 env s.
        (∀v2 s1 vs.
           evaluate ([x1],env,s) = (v2,s1) ∧ v2 = Rval vs ∧
           Boolv T ≠ HD vs ∧ Boolv F = HD vs ⇒
           P ([x3],env,s1)) ∧
        (∀v2 s1 vs.
           evaluate ([x1],env,s) = (v2,s1) ∧ v2 = Rval vs ∧
           Boolv T = HD vs ⇒
           P ([x2],env,s1)) ∧ P ([x1],env,s) ⇒
        P ([If x1 x2 x3],env,s)) ∧
     (∀xs x2 env s.
        (∀ys v2 s1 vs.
           list_size exp_size ys <= exp_size x2 /\ evaluate (xs,env,s) = (v2,s1) ⇒
           P (ys,vs,s1)) ∧
        (∀ys env. list_size exp_size ys <= exp_size x2 ⇒ P (ys,env,s)) ∧
        (∀v2 s1 vs.
           evaluate (xs,env,s) = (v2,s1) ∧ v2 = Rval vs ⇒
           P ([x2],vs ++ env,s1)) ∧
        P (xs,env,s) ⇒
        P ([Let xs x2],env,s)) ∧
     (∀x1 env s. P ([x1],env,s) ⇒ P ([Raise x1],env,s)) ∧
     (∀op xs env s. P (xs,env,s) ⇒ P ([Op op xs],env,s)) ∧
     (∀x1 x2 env s1.
        (∀v3 s v8 v.
           evaluate ([x1],env,s1) = (v3,s) ∧ v3 = Rerr v8 ∧
           v8 = Rraise v ⇒
           P ([x2],v::env,s)) ∧
        (∀xs env. list_size exp_size xs <= exp_size x1 ⇒ P (xs,env,s1)) ⇒
        P ([Handle x1 x2],env,s1)) ∧
     (∀force_loc n env s.
        (∀thunk_v v1 v v' args exp.
           n < LENGTH env ∧ thunk_v = EL n env ∧
           dest_thunk thunk_v s.refs = IsThunk v1 v ∧ v1 = NotEvaluated ∧
           s.clock ≠ 0 ∧
           find_code (SOME force_loc) [thunk_v; v] s.code = SOME v' ∧
           v' = (args,exp) ∧ s.clock ≠ 0 ⇒
           P ([exp],args,dec_clock 1 s)) ⇒
        P ([Force force_loc n],env,s)) ∧
     (∀x env s.
        (s.clock ≠ 0 ⇒ P ([x],env,dec_clock 1 s)) ⇒
        P ([Tick x],env,s)) ∧
     (∀ticks dest xs env s1.
        (∀v2 s vs v args exp.
           evaluate (xs,env,s1) = (v2,s) ∧ v2 = Rval vs ∧
           find_code dest vs s.code = SOME v ∧ v = (args,exp) ∧
           ¬(s.clock < ticks + 1) ⇒
           P ([exp],args,dec_clock (ticks + 1) s)) ∧ P (xs,env,s1) ⇒
        P ([Call ticks dest xs],env,s1)) ⇒
     ∀v v1 v2. P (v,v1,v2:('c,'ffi) bvlSem$state) -/
theorem eval_ind_alt {κ φ : Type} :
    ∀ P : List bvl.exp × List bvlSem.v × bvlSem.state κ φ → Prop,
    (∀ env s, P ([],env,s)) ∧
    (∀ x y xs env s,
      (∀ v3 s1 v1, bvlSem.evaluate ([x],env,s) = (v3,s1) ∧ v3 = .Rval v1 → P (y::xs,env,s1)) ∧
      P ([x],env,s) → P (x::y::xs,env,s)) ∧
    (∀ n env s, P ([.Var n],env,s)) ∧
    (∀ x1 x2 x3 env s,
      (∀ v2 s1 vs, bvlSem.evaluate ([x1],env,s) = (v2,s1) ∧ v2 = .Rval vs ∧
        bvlSem.Boolv True ≠ HOL.HD vs ∧ bvlSem.Boolv False = HOL.HD vs → P ([x3],env,s1)) ∧
      (∀ v2 s1 vs, bvlSem.evaluate ([x1],env,s) = (v2,s1) ∧ v2 = .Rval vs ∧
        bvlSem.Boolv True = HOL.HD vs → P ([x2],env,s1)) ∧ P ([x1],env,s) → P ([.If x1 x2 x3],env,s)) ∧
    (∀ xs x2 env s,
      (∀ ys v2 s1 vs, HOL.list_size bvl.exp_size ys ≤ bvl.exp_size x2 ∧ bvlSem.evaluate (xs,env,s) = (v2,s1) →
        P (ys,vs,s1)) ∧
      (∀ ys env, HOL.list_size bvl.exp_size ys ≤ bvl.exp_size x2 → P (ys,env,s)) ∧
      (∀ v2 s1 vs, bvlSem.evaluate (xs,env,s) = (v2,s1) ∧ v2 = .Rval vs → P ([x2],vs++env,s1)) ∧
      P (xs,env,s) → P ([.Let xs x2],env,s)) ∧
    (∀ x1 env s, P ([x1],env,s) → P ([.Raise x1],env,s)) ∧
    (∀ op xs env s, P (xs,env,s) → P ([.Op op xs],env,s)) ∧
    (∀ x1 x2 env s1,
      (∀ v3 s v8 v, bvlSem.evaluate ([x1],env,s1) = (v3,s) ∧ v3 = .Rerr v8 ∧ v8 = .Rraise v →
        P ([x2],v::env,s)) ∧
      (∀ xs env, HOL.list_size bvl.exp_size xs ≤ bvl.exp_size x1 → P (xs,env,s1)) → P ([.Handle x1 x2],env,s1)) ∧
    (∀ force_loc n env s,
      (∀ thunk_v v1 v v' args exp,
        n < env.length ∧ thunk_v = HOL.EL n env ∧ bvlSem.dest_thunk thunk_v s.refs = .IsThunk v1 v ∧
        v1 = .NotEvaluated ∧ s.clock ≠ 0 ∧ bvlSem.find_code (some force_loc) [thunk_v,v] s.code = some v' ∧
        v' = (args,exp) ∧ s.clock ≠ 0 → P ([exp],args,bvlSem.dec_clock 1 s)) → P ([.Force force_loc n],env,s)) ∧
    (∀ x env s, (s.clock ≠ 0 → P ([x],env,bvlSem.dec_clock 1 s)) → P ([.Tick x],env,s)) ∧
    (∀ ticks dest xs env s1,
      (∀ v2 s vs v args exp,
        bvlSem.evaluate (xs,env,s1) = (v2,s) ∧ v2 = .Rval vs ∧ bvlSem.find_code dest vs s.code = some v ∧
        v = (args,exp) ∧ ¬ s.clock < ticks+1 → P ([exp],args,bvlSem.dec_clock (ticks+1) s)) ∧
      P (xs,env,s1) → P ([.Call ticks dest xs],env,s1)) →
    ∀ v v1 v2, P (v,v1,v2) := by
  rintro P ⟨hnil,hcons,hvar,hif,hlet,hraise,hop,hhandle,hforce,htick,hcall⟩
  have sizes (xs : List bvl.exp) : HOL.list_size bvl.exp_size xs = bvl.Aux.exps_size xs := by
    induction xs <;> simp_all [HOL.list_size,bvl.Aux.exps_size]
  let rec go (xs : List bvl.exp) (env : List bvlSem.v) (s : bvlSem.state κ φ) : P (xs,env,s) := by
    cases xs with
    | nil => exact hnil env s
    | cons x xs =>
      cases xs with
      | cons y xs =>
        apply hcons x y xs env s
        refine ⟨?_,go [x] env s⟩
        intro v3 s1 v1 h
        have hc := bvlSem.evaluate_clock _ _ _ _ _ h.1
        exact go (y::xs) env s1
      | nil =>
        cases x with
        | Var n => exact hvar n env s
        | If a b c =>
          apply hif a b c env s
          refine ⟨?_,?_,go [a] env s⟩
          · intro v2 s1 vs h
            have hc := bvlSem.evaluate_clock _ _ _ _ _ h.1
            exact go [c] env s1
          · intro v2 s1 vs h
            have hc := bvlSem.evaluate_clock _ _ _ _ _ h.1
            exact go [b] env s1
        | Let xs x =>
          apply hlet xs x env s
          refine ⟨?_,?_,?_,go xs env s⟩
          · intro ys v2 s1 vs h
            have hc := bvlSem.evaluate_clock _ _ _ _ _ h.2
            have hs := h.1
            rw [sizes] at hs
            exact go ys vs s1
          · intro ys env h
            rw [sizes] at h
            exact go ys env s
          · intro v2 s1 vs h
            have hc := bvlSem.evaluate_clock _ _ _ _ _ h.1
            exact go [x] (vs++env) s1
        | Raise x => exact hraise x env s (go [x] env s)
        | Op op xs => exact hop op xs env s (go xs env s)
        | Handle a b =>
          apply hhandle a b env s
          constructor
          · intro v3 s1 v8 v h
            have hc := bvlSem.evaluate_clock _ _ _ _ _ h.1
            exact go [b] (v::env) s1
          · intro xs env h
            rw [sizes] at h
            exact go xs env s
        | Force loc n =>
          apply hforce loc n env s
          intro thunk_v v1 v v' args exp h
          have hc := h.2.2.2.2.1
          exact go [exp] args (bvlSem.dec_clock 1 s)
        | Tick x =>
          apply htick x env s
          intro hc
          exact go [x] env (bvlSem.dec_clock 1 s)
        | Call ticks dest xs =>
          apply hcall ticks dest xs env s
          refine ⟨?_,go xs env s⟩
          intro v2 s1 vs v args exp h
          have hc := bvlSem.evaluate_clock _ _ _ _ _ h.1
          have ht := h.2.2.2.2
          exact go [exp] args (bvlSem.dec_clock (ticks+1) s1)
    termination_by (s.clock,bvl.Aux.exps_size xs)
    decreasing_by
      all_goals simp_wf
      all_goals simp only [_root_.Aux.M11PartB.bvl_list_size_eq] at *
      all_goals simp only [bvl.Aux.exps_size,bvl.exp_size,bvlSem.dec_clock] at *
      all_goals omega
  exact go

/- HOL4: !l env a s r.
      EVERY isVar l /\ bvlSem$evaluate (l,env,s) = (Rval a,r) ==>
      EVERY (\x. MEM x env) a /\ s = r -/
theorem EVERY_isVar_evaluate_Rval_MEM {κ φ : Type} : ∀ l env a (s : bvlSem.state κ φ) r,
    HOL.EVERY bvlProps.isVar l ∧ bvlSem.evaluate (l,env,s) = (.Rval a,r) →
    HOL.EVERY (fun x => x ∈ env) a ∧ s = r := by
  have em (n : Nat) (xs : List bvlSem.v) (h : n < xs.length) : HOL.EL n xs ∈ xs := by
    induction n generalizing xs <;> cases xs <;> simp_all [HOL.EL,HOL.HD,HOL.TL]
  have gm (ns : List Nat) (env vs : List bvlSem.v)
      (h : bvlProps.get_vars ns env = some vs) : HOL.EVERY (fun x => x ∈ env) vs := by
    induction ns generalizing vs with
    | nil =>
      simp only [bvlProps.get_vars,Option.some.injEq] at h
      subst vs
      trivial
    | cons n ns ih =>
      simp only [bvlProps.get_vars] at h
      split at h
      · rename_i hn
        cases he : bvlProps.get_vars ns env with
        | none => simp [he] at h
        | some ys =>
          simp only [he,Option.map_some,Option.some.injEq] at h
          subst vs
          exact ⟨em n env hn, ih ys he⟩
      · contradiction
  intro l env a s r ⟨hv,he⟩
  rcases bvlProps.evaluate_Var_list env s l hv with herr | ⟨vs,hres,hg,_⟩
  · rw [he] at herr
    cases herr
  · rw [he] at hres
    have hp := Prod.mk.inj hres
    have ha := semanticPrimitives.result.Rval.inj hp.1
    subst vs
    exact ⟨gm _ _ _ hg,hp.2.symm⟩

/- HOL4: do_app (MemOp Ref) vs s =
     Rval
      (RefPtr T (LEAST ptr. ptr ∉ FDOM s.refs),
       bvl_to_bvi
        (bvi_to_bvl s with
         refs :=
           s.refs |+ ((LEAST ptr. ptr ∉ FDOM s.refs),ValueArray vs)) s) -/
theorem do_app_Ref {κ φ : Type} vs (s : bviSem.state κ φ) :
    bviSem.do_app (.MemOp .Ref) vs s =
    .Rval (.RefPtr True (HOL.LEAST (fun ptr => ¬ HOL.FDOM s.refs ptr)),
      bviSem.bvl_to_bvi
        {bviSem.bvi_to_bvl s with refs := HOL.FUPDATE s.refs (HOL.LEAST (fun ptr => ¬ HOL.FDOM s.refs ptr),.ValueArray vs)} s) := by
  simp [bviSem.do_app, bviSem.do_app_aux, bvlSem.do_app, bviSem.bvi_to_bvl,
    HOL.IN]
  exact ⟨rfl,rfl⟩

/- HOL4: state_rel b2 s5 (t2:('c,'ffi) bviSem$state) ∧
   state_ok s5 ∧
   pp ∉ FDOM s5.refs ∧
   qq ∉ FDOM t2.refs ⇒
   state_rel ((pp =+ qq) b2)
     (s5 with refs := s5.refs |+ (pp,ByteArray fl ws))
     (t2 with refs := t2.refs |+ (qq,ByteArray fl ws)) -/
theorem state_rel_add_bytearray {κ φ : Type} b2 (s5 : bvlSem.state (Nat × κ) φ) (t2 : bviSem.state κ φ) pp qq fl ws :
    state_rel b2 s5 t2 ∧ state_ok s5 ∧ ¬ HOL.FDOM s5.refs pp ∧ ¬ HOL.FDOM t2.refs qq →
    state_rel (HOL.UPDATE pp qq b2)
      {s5 with refs := HOL.FUPDATE s5.refs (pp,.ByteArray fl ws)}
      {t2 with refs := HOL.FUPDATE t2.refs (qq,.ByteArray fl ws)} := by
  intro ⟨hr,hok,hpp,hqq⟩
  rcases hr with ⟨hi,hl,hffi,hg,hs⟩
  let b := HOL.UPDATE pp qq b2
  change state_rel b {s5 with refs := HOL.FUPDATE s5.refs (pp,.ByteArray fl ws)}
    {t2 with refs := HOL.FUPDATE t2.refs (qq,.ByteArray fl ws)}
  have hb (k) (hk : HOL.FDOM s5.refs k) : b k = b2 k := by
    have hn : pp ≠ k := fun h => hpp (h.symm ▸ hk)
    simp only [b,HOL.UPDATE,if_neg hn]
  have adj (v) (hv : bv_ok s5.refs v) : adjust_bv b v = adjust_bv b2 v :=
    bv_ok_IMP_adjust_bv_eq s5.refs b v b2 ⟨hv,hb⟩
  have globals : s5.globals.map (fun x => misc.the (.Number 0) (x.map (adjust_bv b))) =
      s5.globals.map (fun x => misc.the (.Number 0) (x.map (adjust_bv b2))) := by
    apply List.map_congr_left
    intro x hx
    have hv := hok.1 x hx
    cases x with
    | none => rfl
    | some v => simp only [Option.map_some,adj v hv]
  refine ⟨_root_.Aux.M11PartB.inj_update _ _ _ _ _ _ _ hi hpp hqq,?_,hffi,?_,hs⟩
  · intro k
    by_cases hk : k = pp
    · subst k
      simp [HOL.FLOOKUP,HOL.FUPDATE,HOL.UPDATE,b]
    · simp only [_root_.Aux.M11PartB.flookup_update,if_neg hk]
      cases he : HOL.FLOOKUP s5.refs k with
      | none => trivial
      | some ref =>
        have hd : HOL.FDOM s5.refs k := by
          change (HOL.FLOOKUP s5.refs k).isSome = true
          simp [he]
        have hne : b2 k ≠ qq := fun h => hqq (h ▸ hi.1 k hd)
        simp only [hb k hd,_root_.Aux.M11PartB.flookup_update,if_neg hne]
        have hh := hl k
        have hv := hok.2 k
        simp only [he] at hh hv
        cases ref with
        | ValueArray vs =>
          have hm : vs.map (adjust_bv b) = vs.map (adjust_bv b2) :=
            List.map_congr_left (fun v h => adj v (hv v h))
          simpa only [hm] using hh
        | Thunk m v => simpa only [adj v hv] using hh
        | ByteArray _ _ => exact hh
        | MutBlock _ _ _ _ _ => exact hh
  · intro p hp
    obtain ⟨hni,z,hz,hlen⟩ := hg p hp
    have hd : HOL.FDOM t2.refs p := by
      change (HOL.FLOOKUP t2.refs p).isSome = true
      simp [hz]
    have hn : p ≠ qq := fun h => hqq (h ▸ hd)
    refine ⟨?_,z,?_,hlen⟩
    · rintro ⟨k,he,hk⟩
      by_cases hkp : k = pp
      · subst k
        exact hn (by simpa [b,HOL.UPDATE] using he)
      · have hkold : HOL.FDOM s5.refs k := by
          simpa [HOL.FDOM,HOL.FUPDATE,hkp] using hk
        exact hni ⟨k,by simpa only [hb k hkold] using he,hkold⟩
    · change HOL.FLOOKUP (HOL.FUPDATE t2.refs (qq,.ByteArray fl ws)) p = _
      rw [_root_.Aux.M11PartB.flookup_update,if_neg hn,globals]
      exact hz

/- HOL4: state_rel b s (t:('c,'ffi) bviSem$state) ∧
   state_ok s ∧
   pp ∉ FDOM s.refs ∧
   qq ∉ FDOM t.refs ⇒
   state_rel ((pp =+ qq) b)
     (s with refs := s.refs |+ (pp,Thunk m v))
     (t with refs := t.refs |+ (qq,Thunk m (adjust_bv ((pp =+ qq) b) v))) -/
theorem state_rel_add_thunk {κ φ : Type} b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) pp qq m v :
    state_rel b s t ∧ state_ok s ∧ ¬ HOL.FDOM s.refs pp ∧ ¬ HOL.FDOM t.refs qq →
    state_rel (HOL.UPDATE pp qq b)
      {s with refs := HOL.FUPDATE s.refs (pp,.Thunk m v)}
      {t with refs := HOL.FUPDATE t.refs (qq,.Thunk m (adjust_bv (HOL.UPDATE pp qq b) v))} := by
  intro ⟨hr,hok,hpp,hqq⟩
  rcases hr with ⟨hi,hl,hffi,hg,hs⟩
  let b' := HOL.UPDATE pp qq b
  change state_rel b' {s with refs := HOL.FUPDATE s.refs (pp,.Thunk m v)}
    {t with refs := HOL.FUPDATE t.refs (qq,.Thunk m (adjust_bv b' v))}
  have hb (k) (hk : HOL.FDOM s.refs k) : b' k = b k := by
    have hn : pp ≠ k := fun h => hpp (h.symm ▸ hk)
    simp only [b',HOL.UPDATE,if_neg hn]
  have adj (v) (hv : bv_ok s.refs v) : adjust_bv b' v = adjust_bv b v :=
    bv_ok_IMP_adjust_bv_eq s.refs b' v b ⟨hv,hb⟩
  have globals : s.globals.map (fun x => misc.the (.Number 0) (x.map (adjust_bv b'))) =
      s.globals.map (fun x => misc.the (.Number 0) (x.map (adjust_bv b))) := by
    apply List.map_congr_left
    intro x hx
    have hv := hok.1 x hx
    cases x with
    | none => rfl
    | some v => simp only [Option.map_some,adj v hv]
  refine ⟨_root_.Aux.M11PartB.inj_update _ _ _ _ _ _ _ hi hpp hqq,?_,hffi,?_,hs⟩
  · intro k
    by_cases hk : k = pp
    · subst k
      simp [HOL.FLOOKUP,HOL.FUPDATE,HOL.UPDATE,b']
    · simp only [_root_.Aux.M11PartB.flookup_update,if_neg hk]
      cases he : HOL.FLOOKUP s.refs k with
      | none => trivial
      | some ref =>
        have hd : HOL.FDOM s.refs k := by
          change (HOL.FLOOKUP s.refs k).isSome = true
          simp [he]
        have hne : b k ≠ qq := fun h => hqq (h ▸ hi.1 k hd)
        simp only [hb k hd,_root_.Aux.M11PartB.flookup_update,if_neg hne]
        have hh := hl k
        have hv := hok.2 k
        simp only [he] at hh hv
        cases ref with
        | ValueArray vs =>
          have hm : vs.map (adjust_bv b') = vs.map (adjust_bv b) :=
            List.map_congr_left (fun v h => adj v (hv v h))
          simpa only [hm] using hh
        | Thunk m v => simpa only [adj v hv] using hh
        | ByteArray _ _ => exact hh
        | MutBlock _ _ _ _ _ => exact hh
  · intro p hp
    obtain ⟨hni,z,hz,hlen⟩ := hg p hp
    have hd : HOL.FDOM t.refs p := by
      change (HOL.FLOOKUP t.refs p).isSome = true
      simp [hz]
    have hn : p ≠ qq := fun h => hqq (h ▸ hd)
    refine ⟨?_,z,?_,hlen⟩
    · rintro ⟨k,he,hk⟩
      by_cases hkp : k = pp
      · subst k
        exact hn (by simpa [b',HOL.UPDATE] using he)
      · have hkold : HOL.FDOM s.refs k := by
          simpa [HOL.FDOM,HOL.FUPDATE,hkp] using hk
        exact hni ⟨k,by simpa only [hb k hkold] using he,hkold⟩
    · change HOL.FLOOKUP (HOL.FUPDATE t.refs (qq,.Thunk m (adjust_bv b' v))) p = _
      rw [_root_.Aux.M11PartB.flookup_update,if_neg hn,globals]
      exact hz

/- HOL4: state_rel b s (t:('c,'ffi) bviSem$state) ∧
   state_ok s ∧
   ptr ∈ FDOM s.refs ⇒
   state_rel b
     (s with refs := s.refs |+ (ptr,Thunk m v))
     (t with refs := t.refs |+ (b ptr,Thunk m (adjust_bv b v))) -/
theorem state_rel_update_thunk {κ φ : Type} b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) ptr m v :
    state_rel b s t ∧ state_ok s ∧ HOL.FDOM s.refs ptr →
    state_rel b {s with refs := HOL.FUPDATE s.refs (ptr,.Thunk m v)}
      {t with refs := HOL.FUPDATE t.refs (b ptr,.Thunk m (adjust_bv b v))} := by
  intro ⟨hr,_,hp⟩
  rcases hr with ⟨hi,hl,hffi,hg,hs⟩
  have ds := _root_.Aux.M11PartB.fdom_update_same s.refs ptr (.Thunk m v) hp
  have dt := _root_.Aux.M11PartB.fdom_update_same t.refs (b ptr)
    (.Thunk m (adjust_bv b v)) (hi.1 ptr hp)
  refine ⟨?_,?_,hffi,?_,hs⟩
  · simpa only [ds,dt] using hi
  · intro k
    by_cases hk : k = ptr
    · subst k
      simp [HOL.FLOOKUP, HOL.FUPDATE]
    · cases he : HOL.FLOOKUP s.refs k with
      | none => simp only [_root_.Aux.M11PartB.flookup_update, if_neg hk, he]
      | some ref =>
        have hd : HOL.FDOM s.refs k := by simp [HOL.FDOM, HOL.FLOOKUP] at *; simp_all
        have hn : b k ≠ b ptr := fun h => hk (hi.2 k ptr hd hp h)
        have hh := hl k
        cases ref <;> simpa [HOL.FLOOKUP, HOL.FUPDATE, hk, hn, he] using hh
  · intro p hp'
    obtain ⟨hni,z,hz,hlen⟩ := hg p hp'
    have hn : p ≠ b ptr := fun h => hni ⟨ptr,h,hp⟩
    refine ⟨?_,z,?_,hlen⟩
    · simpa only [ds] using hni
    · simpa [HOL.FLOOKUP, HOL.FUPDATE, hn] using hz

/- HOL4: ∀n xs n vs s env d.
     bVarBound (LENGTH vs) xs ∧ handle_ok xs /\ d = FST (compile_exps n xs) ⇒
     evaluate (d,vs ⧺ env,s)  =
     evaluate (d,vs,s) -/
theorem iEval_bVarBound_extra {α κ φ : Type} :
    ∀ (n₀ : α) xs n vs (s : bviSem.state κ φ) env d,
    bvlProps.bVarBound vs.length xs ∧ bvl_handleProof.handle_ok xs ∧ d = (bvl_to_bvi.compile_exps n xs).1 →
    bviSem.evaluate (d,vs++env,s) = bviSem.evaluate (d,vs,s) := by
  intro _ xs n vs s env d ⟨hb, hh, hd⟩
  rw [hd]
  exact iEval_bVarBound 0 xs n vs s env ⟨hb, hh⟩

/- HOL4: !ns:word8 list ns'.
      MAP (λx. Number (&w2n x)) ns = MAP (λx. Number (&w2n x)) ns' <=> ns' = ns -/
theorem MAP_Num_11 : ∀ (ns ns' : List HOL.word8),
    ns.map (fun x => bvlSem.Number (Int.ofNat (HOL.w2n x))) =
    ns'.map (fun x => bvlSem.Number (Int.ofNat (HOL.w2n x))) ↔ ns' = ns := by
  intro ns
  induction ns with
  | nil => intro ns'; cases ns' <;> simp
  | cons x xs ih =>
    intro ns'
    cases ns' with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, bvlSem.v.Number.injEq,
        Int.ofNat_inj, ih]
      constructor
      · rintro ⟨h,rfl⟩
        have hn : HOL.w2n x = HOL.w2n y := by
          simpa only [Int.toNat_natCast] using congrArg Int.toNat h
        exact ⟨(BitVec.eq_of_toNat_eq hn).symm,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,rfl⟩

/- HOL4: !ns ns'. MAP Word64 ns = MAP Word64 ns' <=> ns' = ns -/
theorem MAP_Word_11 : ∀ (ns ns' : List HOL.word64), ns.map bvlSem.Word64 = ns'.map bvlSem.Word64 ↔ ns' = ns := by
  intro ns ns'
  constructor
  · intro h
    induction ns generalizing ns' with
    | nil => cases ns' <;> simp_all
    | cons x xs ih =>
      cases ns' with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq, bvlSem.v.Word64.injEq] at h
        simp [h.1, ih ys h.2]
  · rintro rfl
    rfl

/- HOL4: !v1 str.
      state_rel b2 s t /\ v_to_mlstring s.refs v1 = SOME str ==>
      v_to_mlstring t.refs (adjust_bv b2 v1) = SOME str -/
theorem IMP_v_to_mlstring {κ φ : Type} b2 (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ) : ∀ v1 str,
    state_rel b2 s t ∧ bvlSem.v_to_mlstring s.refs v1 = some str →
    bvlSem.v_to_mlstring t.refs (adjust_bv b2 v1) = some str := by
  intro v1 str ⟨hr,hv⟩
  cases v1 <;> simp only [bvlSem.v_to_mlstring] at hv <;> try contradiction
  rename_i flag p
  cases hl : HOL.FLOOKUP s.refs p with
  | none => simp [hl] at hv
  | some ref =>
    cases ref <;> simp only [hl] at hv <;> try contradiction
    have hh := state_rel_FLOOKUP_byteArray b2 s t _ _ _ ⟨hr,hl⟩
    simpa [adjust_bv, bvlSem.v_to_mlstring, hh] using hv

/- HOL4: v_to_list v2 = SOME (MAP Word64 ns') ==>
    v_to_words (adjust_bv b2 v2) = SOME ns' -/
theorem IMP_v_to_words b2 v2 ns' :
    bvlSem.v_to_list v2 = some (ns'.map bvlSem.Word64) → bvlSem.v_to_words (adjust_bv b2 v2) = some ns' := by
  intro h
  have he : bvlSem.v_to_list (adjust_bv b2 v2) = some (ns'.map bvlSem.Word64) := by
    simp [v_to_list_adjust, h, List.map_map, adjust_bv]
  unfold bvlSem.v_to_words HOL.option_some
  split
  · rename_i hex
    have hc := Classical.epsilon_spec hex
    congr 1
    apply (MAP_Word_11 _ _).1
    exact Option.some.inj (he.symm.trans hc)
  · rename_i hn
    exact False.elim (hn ⟨ns',he⟩)

/- HOL4: aux_code_installed aux code <=>
  EVERY (λ(name,arity,body). ?md. lookup name code = SOME (arity,body,md)) aux -/
theorem aux_code_installed_EVERY {α β γ : Type} (aux : List (Nat × α × β)) (code : HOL.num_map (α × β × γ)) :
    aux_code_installed aux code ↔ HOL.EVERY (fun (name,arity,body) =>
      ∃ md, sptree.lookup name code = some (arity,body,md)) aux := by
  rw [_root_.Aux.M11PartB.every_iff]
  rfl

/- HOL4: ∀aux ls.
    IS_SUBLIST (MAP (I ## I ## FST) ls) aux ∧
    ALL_DISTINCT (MAP FST ls) ⇒
    aux_code_installed aux (fromAList ls) -/
theorem aux_code_installed_sublist {α β γ : Type} :
    ∀ (aux : List (Nat × α × β)) (ls : List (Nat × α × β × γ)),
    HOL.IS_SUBLIST (ls.map (fun (n,a,b,_) => (n,a,b))) aux ∧ HOL.ALL_DISTINCT (ls.map Prod.fst) →
    aux_code_installed aux (sptree.fromAList ls) := by
  intro aux ls ⟨hsub,hd⟩ p hp
  have hm := _root_.Aux.M11PartB.sublist_mem _ _ hsub p hp
  obtain ⟨⟨n,a,b,md⟩,hentry,he⟩ := List.mem_map.1 hm
  cases he
  exact ⟨md,_root_.Aux.M11PartB.lookup_fromAList_mem ls n (a,b,md) hd hentry⟩

/- HOL4: ∀n es c aux n1. compile_exps n es = (c,aux,n1) ⇒
   SORTED $< (MAP FST (append aux)) ∧
   EVERY (λx. ∃n. x = num_stubs + nss * n + 1) (MAP FST (append aux)) ∧
   EVERY (between (num_stubs + nss * n) (num_stubs + nss * n1)) (MAP FST (append aux)) ∧ n ≤ n1 -/
theorem compile_exps_aux_sorted : ∀ n es c aux n1,
    bvl_to_bvi.compile_exps n es = (c,aux,n1) →
    HOL.SORTED (fun a b : Nat => a < b) ((misc.append aux).map Prod.fst) ∧
    HOL.EVERY (fun x => ∃ n, x = backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces*n+1)
      ((misc.append aux).map Prod.fst) ∧
    HOL.EVERY (misc.between (backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces*n)
      (backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces*n1)) ((misc.append aux).map Prod.fst) ∧
    n ≤ n1 := by
  intro n es c aux n1 he
  have hg := (_root_.Aux.M11PartB.compiler_good
    ((es.map bvl.exp_size).foldl (· + ·) 0 + 1)).2 n es
  change _root_.Aux.M11PartB.GoodAux n (bvl_to_bvi.compile_exps n es).2.1
    (bvl_to_bvi.compile_exps n es).2.2 at hg
  rw [he] at hg
  dsimp only at hg
  rcases hg with ⟨hle,hs,hmem⟩
  refine ⟨_root_.Aux.M11PartB.sorted_of_pairwise _ hs,?_,?_,hle⟩
  · rw [_root_.Aux.M11PartB.every_iff]
    intro x hx
    obtain ⟨i,_,_,hi⟩ := hmem x hx
    exact ⟨i,hi⟩
  · rw [_root_.Aux.M11PartB.every_iff]
    intro x hx
    obtain ⟨i,hni,hin,rfl⟩ := hmem x hx
    simp only [misc.between,backend_common.bvl_to_bvi_namespaces]
    omega

/- HOL4: in_ns k nss ⇔ k = 0 -/
theorem nss_in_ns : ∀ k, in_ns k backend_common.bvl_to_bvi_namespaces ↔ k = 0 := by
  intro k
  simp [in_ns, Eq.comm]

/- HOL4: in_ns k (m * nss) ⇔ k = 0 -/
theorem mult_nss_in_ns : ∀ k m, in_ns k (m * backend_common.bvl_to_bvi_namespaces) ↔ k = 0 := by
  intro k m
  simp [in_ns, Eq.comm]

/- HOL4: in_ns k (m * nss + 1) ⇔ k = 1 -/
theorem mult_nss_in_ns_1 : ∀ k m, in_ns k (m * backend_common.bvl_to_bvi_namespaces + 1) ↔ k = 1 := by
  intro k m
  simp [in_ns, Nat.add_mod, backend_common.bvl_to_bvi_namespaces, Eq.comm]

/- HOL4: in_ns k (m * nss + 2) ⇔ k = 2 -/
theorem mult_nss_in_ns_2 : ∀ k m, in_ns k (m * backend_common.bvl_to_bvi_namespaces + 2) ↔ k = 2 := by
  intro k m
  simp [in_ns, Nat.add_mod, backend_common.bvl_to_bvi_namespaces, Eq.comm]

/- HOL4: in_ns 0 x ⇒ in_ns 1 (x + 1) -/
theorem in_ns_1_add_1 : ∀ x, in_ns 0 x → in_ns 1 (x + 1) := by
  intro x hx
  unfold in_ns at *
  change x % 4 = 0 at hx
  change (x + 1) % 4 = 1
  rw [Nat.add_mod]
  simp [hx]

/- HOL4: in_ns k (num_stubs + x) ⇔ in_ns k x -/
theorem in_ns_add_num_stubs : ∀ k x, in_ns k (backend_common.bvl_num_stubs + x) ↔ in_ns k x := by
  intro k x
  unfold in_ns
  rw [Nat.add_mod]
  rw [backend_common.bvl_num_stub_MOD]
  simp

/- HOL4: ALOOKUP (add_metadata md xs) name =
  OPTION_MAP (\(arity,body). (arity,body,md)) (ALOOKUP xs name) -/
theorem ALOOKUP_add_metadata {α β γ δ : Type} (md : α) (xs : List (β × γ × δ)) name :
    HOL.ALOOKUP (backend_common.add_metadata md xs) name =
    Option.map (fun (arity,body) => (arity,body,md)) (HOL.ALOOKUP xs name) := by
  induction xs with
  | nil => simp [backend_common.add_metadata, HOL.ALOOKUP]
  | cons x xs ih =>
    rcases x with ⟨n,a,e⟩
    by_cases h : n = name
    · simp [backend_common.add_metadata, HOL.ALOOKUP, h]
    · simp only [backend_common.add_metadata, HOL.ALOOKUP, List.map]
      simp only [if_neg h]
      simpa [backend_common.add_metadata] using ih

/- HOL4: ∀n prog code n' name arity exp md.
     compile_list n prog = (code,n') ∧
     ALOOKUP prog name = SOME (arity,exp,md) ⇒
     ∃n0 c aux n1.
     compile_exps n0 [exp] = ([c],aux,n1) ∧
     ALOOKUP (append code) (nss * name + num_stubs) = SOME (arity,bvi_let$compile_exp c,md) ∧
     IS_SUBLIST (MAP (I ## I ## FST) (append code)) (append aux) -/
theorem compile_list_imp {α : Type} : ∀ n (prog : List (Nat × Nat × bvl.exp × α)) code n' name arity exp md,
    bvl_to_bvi.compile_list n prog = (code,n') ∧ HOL.ALOOKUP prog name = some (arity,exp,md) →
    ∃ n0 c aux n1, bvl_to_bvi.compile_exps n0 [exp] = ([c],aux,n1) ∧
      HOL.ALOOKUP (misc.append code) (backend_common.bvl_to_bvi_namespaces*name + backend_common.bvl_num_stubs) =
        some (arity,bvi_let.compile_exp c,md) ∧
      HOL.IS_SUBLIST ((misc.append code).map (fun (n,a,b,_) => (n,a,b))) (misc.append aux) := by
  rintro n prog code n' name arity exp md ⟨h1, h2⟩
  rw [Nat.add_comm]
  exact _root_.Aux.M11PartF.list_imp prog n code n' name arity exp md h1 h2

/- HOL4: n * nss <> k * nss + 1 -/
theorem nss_lemma (n k : Nat) :
    n*backend_common.bvl_to_bvi_namespaces ≠ k*backend_common.bvl_to_bvi_namespaces+1 := by
  intro h
  have hh := congrArg (fun z => z % backend_common.bvl_to_bvi_namespaces) h
  simp [Nat.add_mod, backend_common.bvl_to_bvi_namespaces] at hh

/- HOL4: in_ns 0 (nss * p_1 + num_stubs) -/
theorem in_ns_0_simp (p_1 : Nat) :
    in_ns 0 (backend_common.bvl_to_bvi_namespaces*p_1 + backend_common.bvl_num_stubs) := by
  unfold in_ns
  rw [Nat.add_mod]
  rw [backend_common.bvl_num_stub_MOD]
  simp

/- HOL4: compile_inc next1 prog1 = (next2,prog2) ==>
    (ALL_DISTINCT (MAP FST prog1) ==>
    ALL_DISTINCT (MAP FST prog2)) /\ next1 <= next2 /\
    (!p. MEM (num_stubs + p * nss) (MAP FST prog2) ==>
         MEM p (MAP FST prog1)) /\
    (!p. MEM p (MAP FST prog2) ==>
         if in_ns 0 p then (?q. num_stubs + q * nss = p) else
         in_ns 1 p /\ num_stubs + nss * next1 <= p /\
                      p < num_stubs + nss * next2) -/
theorem compile_inc_lemma {α : Type} next1 (prog1 : List (Nat × Nat × bvl.exp × α)) next2 prog2 :
    bvl_to_bvi.compile_inc next1 prog1 = (next2,prog2) →
    (HOL.ALL_DISTINCT (prog1.map Prod.fst) → HOL.ALL_DISTINCT (prog2.map Prod.fst)) ∧ next1 ≤ next2 ∧
    (∀ p, backend_common.bvl_num_stubs + p*backend_common.bvl_to_bvi_namespaces ∈ prog2.map Prod.fst →
      p ∈ prog1.map Prod.fst) ∧
    (∀ p, p ∈ prog2.map Prod.fst →
      if in_ns 0 p then ∃ q, backend_common.bvl_num_stubs + q*backend_common.bvl_to_bvi_namespaces = p
      else in_ns 1 p ∧ backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces*next1 ≤ p ∧
        p < backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces*next2) := by
  intro h
  rcases hc : bvl_to_bvi.compile_list next1 prog1 with ⟨q, m⟩
  simp only [bvl_to_bvi.compile_inc, hc, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have r := _root_.Aux.M11PartF.compile_list_rel hc
  refine ⟨fun hd => (_root_.Aux.ALL_DISTINCT_iff _).2 (r.nodup ((_root_.Aux.ALL_DISTINCT_iff _).1 hd)), r.le, ?_, ?_⟩
  · intro p hp
    rw [_root_.Aux.M11PartF.nm_comm] at hp
    rcases (r.names _).1 hp with ⟨k, hk, h⟩ | ⟨k, h, _⟩
    · have : p = k := by simp only [_root_.Aux.M11PartF.nm_eq] at h; omega
      rw [this]; exact hk
    · simp only [_root_.Aux.M11PartF.nm_eq] at h; omega
  · intro p hp
    rcases (r.names p).1 hp with ⟨k, _, h⟩ | ⟨k, h, h1, h2⟩ <;> rw [_root_.Aux.M11PartF.nm_eq] at h
    · rw [if_pos (show in_ns 0 p from (show p % 4 = 0 by omega))]
      exact ⟨k, by rw [_root_.Aux.M11PartF.nm_comm, _root_.Aux.M11PartF.nm_eq]; exact h.symm⟩
    · rw [if_neg (show ¬ in_ns 0 p from (show ¬ p % 4 = 0 by omega))]
      refine ⟨show p % 4 = 1 by omega, show 80 + 4 * next1 ≤ p by omega, show p < 80 + 4 * m by omega⟩

/- HOL4: bvl_to_bvi$compile_inc next1 prog1 = (next2,prog2) ==>
    next1 <= next2 -/
theorem compile_inc_next {α : Type} next1 (prog1 : List (Nat × Nat × bvl.exp × α)) next2 prog2 :
    bvl_to_bvi.compile_inc next1 prog1 = (next2,prog2) → next1 ≤ next2 := by
  intro h
  exact (compile_inc_lemma next1 prog1 next2 prog2 h).2.1

/- HOL4: compile_inc next1 prog1 = (next2,prog2) /\
    ALL_DISTINCT (MAP FST prog1) ==>
    ALL_DISTINCT (MAP FST prog2) -/
theorem compile_inc_DISTINCT {α : Type} next1 (prog1 : List (Nat × Nat × bvl.exp × α)) next2 prog2 :
    bvl_to_bvi.compile_inc next1 prog1 = (next2,prog2) ∧ HOL.ALL_DISTINCT (prog1.map Prod.fst) →
    HOL.ALL_DISTINCT (prog2.map Prod.fst) := by
  rintro ⟨h, hd⟩
  exact (compile_inc_lemma next1 prog1 next2 prog2 h).1 hd

/- HOL4: compile_inc next1 prog1 = (next2,prog2) /\
    MEM x (MAP FST prog2) ==>
    if in_ns_1 x then num_stubs + nss * next1 <= x /\ x < num_stubs + nss * next2
    else in_ns_0 x /\ num_stubs <= x /\ MEM ((x - num_stubs) DIV nss) (MAP FST prog1) -/
theorem compile_inc_next_range {α : Type} next1 (prog1 : List (Nat × Nat × bvl.exp × α)) next2 prog2 x :
    bvl_to_bvi.compile_inc next1 prog1 = (next2,prog2) ∧ x ∈ prog2.map Prod.fst →
    if in_ns 1 x then backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces*next1 ≤ x ∧
      x < backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces*next2
    else in_ns 0 x ∧ backend_common.bvl_num_stubs ≤ x ∧
      (x-backend_common.bvl_num_stubs)/backend_common.bvl_to_bvi_namespaces ∈ prog1.map Prod.fst := by
  rintro ⟨hc,hx⟩
  have hh := compile_inc_lemma next1 prog1 next2 prog2 hc
  by_cases h0 : in_ns 0 x
  · have hq := hh.2.2.2 x hx
    simp [h0] at hq
    rcases hq with ⟨q,hq⟩
    have hn1 : ¬ in_ns 1 x := by
      intro h1
      unfold in_ns at h1
      have hm : (bvl_num_stubs + q * bvl_to_bvi_namespaces) % bvl_to_bvi_namespaces = 1 := by simpa [hq] using h1
      have hm0 : bvl_num_stubs % 4 = 0 := by simpa [backend_common.bvl_to_bvi_namespaces] using backend_common.bvl_num_stub_MOD
      simp [Nat.add_mod, backend_common.bvl_to_bvi_namespaces] at hm
      omega
    simp only [if_neg hn1]
    refine ⟨h0, ?_, ?_⟩
    · omega
    · have hmemq : bvl_num_stubs + q * bvl_to_bvi_namespaces ∈ prog2.map Prod.fst := by simpa [hq] using hx
      have hqmem := hh.2.2.1 q hmemq
      rw [← hq]
      change (bvl_num_stubs + q * 4 - bvl_num_stubs) / 4 ∈ prog1.map Prod.fst
      have hdiv : (bvl_num_stubs + q * 4 - bvl_num_stubs) / 4 = q := by omega
      rw [hdiv]
      exact hqmem
  · have hq := hh.2.2.2 x hx
    simp [h0] at hq
    rcases hq with ⟨h1, hlo, hhi⟩
    simp [h1]
    exact ⟨hlo,hhi⟩

/- HOL4: ~(in_ns_1 (num_stubs + name * nss)) -/
theorem not_in_ns_1 (name : Nat) : ¬ in_ns 1 (backend_common.bvl_num_stubs + name*backend_common.bvl_to_bvi_namespaces) := by
  unfold in_ns
  rw [Nat.add_mod]
  rw [backend_common.bvl_num_stub_MOD]
  simp

/- HOL4: (name * nss) DIV nss = name -/
theorem names_nss_DIV_nss (name : Nat) :
    (name*backend_common.bvl_to_bvi_namespaces)/backend_common.bvl_to_bvi_namespaces = name := by
  simp [backend_common.bvl_to_bvi_namespaces]

/- HOL4: ∀f g r t.
    (case map_result f (λv. Exn (g v)) r of
       Rval v6 => (Rval v6,t)
     | Rerr (Rraise (Exn v14)) => (Rerr (Rraise (Exn v14)),t)
     | Rerr (Rraise (Ret v15)) => (Rerr (Rabort Rtype_error),t)
     | Rerr (Rabort v11) => (Rerr (Rabort v11),t)) =
    (map_result f (λv. Exn (g v)) r,t) -/
theorem call_SOME_handler_result {α β γ δ : Type} :
    ∀ (f : α → β) (g : γ → bvlSem.v) (r : semanticPrimitives.result α γ) (t : δ),
    (match semanticPrimitivesProps.map_result f (fun v => bviSem.Exn (g v)) r with
      | .Rval v6 => (.Rval v6,t)
      | .Rerr (.Rraise (.Exn v14)) => (.Rerr (.Rraise (.Exn v14)),t)
      | .Rerr (.Rraise (.Ret _)) => (.Rerr (.Rabort .Rtype_error),t)
      | .Rerr (.Rabort v11) => (.Rerr (.Rabort v11),t)) =
    (semanticPrimitivesProps.map_result f (fun v => bviSem.Exn (g v)) r,t) := by
  intro f g r t
  cases r with
  | Rval v => simp [semanticPrimitivesProps.map_result]
  | Rerr e => cases e with
    | Rraise v => simp [semanticPrimitivesProps.map_result, semanticPrimitivesProps.map_error_result]
    | Rabort a => simp [semanticPrimitivesProps.map_result, semanticPrimitivesProps.map_error_result]

/- HOL4: !xs env s1 n res s2 (t1:('c,'ffi) bviSem$state) n2 ys aux b1.
     (evaluate (xs,env,s1) = (res,s2)) /\ res <> Rerr(Rabort Rtype_error) /\
     (compile_exps n xs = (ys,aux,n2)) /\
     state_rel b1 s1 t1 /\
     state_ok s1 /\ EVERY (bv_ok s1.refs) env /\
     aux_code_installed (append aux) t1.code /\
     handle_ok xs /\ IS_SOME t1.global
     ==>
     ?t2 b2 c.
        (evaluate (ys,MAP (adjust_bv b2) env,inc_clock c t1) =
           (map_result (MAP (adjust_bv b2)) (λv. Exn (adjust_bv b2 v)) res,t2)) /\
        state_rel b2 s2 t2 /\
        (MAP (adjust_bv b1) env = MAP (adjust_bv b2) env) /\
        (!a. a IN FDOM s1.refs ==> (b1 a = b2 a)) -/
theorem compile_exps_correct {κ φ : Type} :
    ∀ xs env s1 n res s2 (t1 : bviSem.state κ φ) n2 ys aux b1,
    bvlSem.evaluate (xs,env,s1) = (res,s2) ∧ res ≠ .Rerr (.Rabort .Rtype_error) ∧
    bvl_to_bvi.compile_exps n xs = (ys,aux,n2) ∧ state_rel b1 s1 t1 ∧
    state_ok s1 ∧ HOL.EVERY (bv_ok s1.refs) env ∧ aux_code_installed (misc.append aux) t1.code ∧
    bvl_handleProof.handle_ok xs ∧ HOL.IS_SOME t1.global →
    ∃ t2 b2 c,
      bviSem.evaluate (ys,env.map (adjust_bv b2),bviProps.inc_clock c t1) =
        (semanticPrimitivesProps.map_result (List.map (adjust_bv b2)) (fun v => .Exn (adjust_bv b2 v)) res,t2) ∧
      state_rel b2 s2 t2 ∧ env.map (adjust_bv b1) = env.map (adjust_bv b2) ∧
      (∀ a, HOL.FDOM s1.refs a → b1 a = b2 a) := by
  have toSR : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ), state_rel b s t →
      _root_.Aux.M11PartF.SR adjust_bv b s t := by
    rintro b s t ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
  have ofSR : ∀ b (s : bvlSem.state (Nat × κ) φ) (t : bviSem.state κ φ),
      _root_.Aux.M11PartF.SR adjust_bv b s t → state_rel b s t := by
    intro b s t h
    exact ⟨h.inj,h.refs,h.ffi,h.global,h.clock,h.oracle,h.compile,h.allocGlobal,h.listLength,h.fromListByte,
      h.toListByte,h.sumListLength,h.concatByte,h.names,h.ptr,h.code⟩
  have F : _root_.Aux.M11PartF.Eqs adjust_bv bv_ok := {
    num := fun _ _ => by simp only [adjust_bv]
    w64 := fun _ _ => by simp only [adjust_bv]
    ref := fun _ _ _ => by simp only [adjust_bv]
    code := fun _ _ => by simp only [adjust_bv]
    block := fun _ _ _ => by simp only [adjust_bv]
    okref := fun _ _ _ => by simp only [bv_ok]
    okblock := fun _ _ _ => by simp only [bv_ok]
    oknum := fun _ _ => by simp only [bv_ok]
    okw64 := fun _ _ => by simp only [bv_ok]
    okcode := fun _ _ => by simp only [bv_ok] }
  have G : _root_.Aux.M11PartF.EvalOk (Nat × κ) φ bv_ok := {
    evOk := by
      rintro xs env s res t ⟨h1,h2,h3⟩
      obtain ⟨k1,k2,k3⟩ := evaluate_ok xs env s res t ⟨h1,h2,(_root_.Aux.EVERY_iff _ _).2 h3⟩
      refine ⟨k1,?_,(_root_.Aux.EVERY_iff _ _).1 k3⟩
      cases res with
      | Rval vs => exact (_root_.Aux.EVERY_iff _ _).1 k2
      | Rerr e => cases e with
        | Rraise v => exact k2
        | Rabort a => trivial
    mono := fun xs env s t res v h => (evaluate_IMP_bv_ok xs env s t res v [] h).1 }
  have HB : _root_.Aux.M11PartF.Bound κ φ := fun y vs s env h => bEval_bVarBound [y] vs s env h
  have H : _root_.Aux.M11PartF.Given κ φ adjust_bv bv_ok := {
    eqs := F
    app := by
      rintro b s t op a q r hs ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17⟩ hd hv
      obtain ⟨t3,h1,h2⟩ := do_app_adjust b s t op a q r
        ⟨ofSR _ _ _ hs,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,hd,(_root_.Aux.EVERY_iff _ _).2 hv⟩
      exact ⟨t3,h1,toSR _ _ _ h2⟩
    addBytes := fun b s t pp qq fl ws h1 h2 h3 h4 =>
      toSR _ _ _ (state_rel_add_bytearray b s t pp qq fl ws ⟨ofSR _ _ _ h1,h2,h3,h4⟩)
    addThunk := fun b s t pp qq m v h1 h2 h3 h4 =>
      toSR _ _ _ (state_rel_add_thunk b s t pp qq m v ⟨ofSR _ _ _ h1,h2,h3,h4⟩)
    updBytes := fun b s t p fl ws h1 h2 =>
      toSR _ _ _ (state_rel_update_bytearray b s t p fl ws ⟨ofSR _ _ _ h1,h2⟩)
    updVals := fun b s t p vs h1 h2 =>
      toSR _ _ _ (state_rel_update_valuearray b s t p vs ⟨ofSR _ _ _ h1,h2⟩)
    updThunk := fun b s t p m v h1 h2 h3 =>
      toSR _ _ _ (state_rel_update_thunk b s t p m v ⟨ofSR _ _ _ h1,h2,h3⟩)
    const := fun i env s => compile_int_thm i env s
    smallAdd := fun m k len h => (bounded_smallnum_app_num m k len).1 h
    allocCode := fun s p n ls k h => evaluate_AllocGlobal_code s p n ls k h
    listLen := fun s lv vs h => evaluate_ListLength_code_0 s lv vs h
    fromList := fun p fl b lv vs n bs s h => evaluate_FromListByte_code p fl b lv vs n bs s h
    toList := fun fl b bs rest p s h => evaluate_ToListByte_code fl b bs rest p s h
    sumList := fun s lv ps wss n h => evaluate_SumListLength_code s lv ps wss n h
    concat := fun dst b lv ps wss s ds1 ds2 n h => evaluate_ConcatByte_code dst b lv ps wss s ds1 ds2 n h
    vtl := fun b x => v_to_list_adjust b x
    ltv := fun xs b => list_to_v_adjust xs b
    mlstr := fun b s t v str h1 h2 => IMP_v_to_mlstring b s t v str ⟨ofSR _ _ _ h1,h2⟩
    words := fun b v ns h => IMP_v_to_words b v ns h
    buildOk := fun parts m n r q rs h => do_build_ok parts m n r q rs h }
  rintro xs env s1 n res s2 t1 n2 ys aux b1 ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  have h6' := (_root_.Aux.EVERY_iff _ _).1 h6
  obtain ⟨t2,b2,c,e,r,a⟩ := _root_.Aux.M11PartF.core F G HB (_root_.Aux.M11PartF.opSim H) s1.clock
    (bvl.Aux.exps_size xs) xs env s1 (Nat.le_refl _) (Nat.le_refl _) n ys (misc.append aux) n2 res s2 t1 b1
    h1 h2 (_root_.Aux.M11PartF.compile_exps_rel h3) (toSR _ _ _ h4) h5 h6' h7 h8 h9
  have henv := F.adj_map a h6'
  exact ⟨t2,b2,c,henv ▸ e,ofSR _ _ _ r,henv,a⟩

/- HOL4: evaluate ([Call 0 (SOME start) []],[],s1) = (res,s2) ∧
   state_rel b1 s1 t1 ∧ IS_SOME t1.global ∧ state_ok s1 ∧
   res ≠ Rerr (Rabort Rtype_error)
   ⇒
   ∃ck b2 t2.
     evaluate ([Call 0 (SOME (num_stubs + nss * start))[] NONE],[],inc_clock ck t1) =
       (map_result (MAP (adjust_bv b2)) (λv. Exn (adjust_bv b2 v)) res,t2) ∧
     state_rel b2 s2 (t2:('c,'ffi) bviSem$state) -/
theorem compile_single_evaluate {κ φ : Type} start s1 res s2 b1 (t1 : bviSem.state κ φ) :
    bvlSem.evaluate ([.Call 0 (some start) []],[],s1) = (res,s2) ∧ state_rel b1 s1 t1 ∧
    HOL.IS_SOME t1.global ∧ state_ok s1 ∧ res ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ ck b2 t2,
      bviSem.evaluate ([.Call 0 (some (backend_common.bvl_num_stubs+backend_common.bvl_to_bvi_namespaces*start)) [] none],
        [],bviProps.inc_clock ck t1) =
      (semanticPrimitivesProps.map_result (List.map (adjust_bv b2)) (fun v => .Exn (adjust_bv b2 v)) res,t2) ∧
      state_rel b2 s2 t2 := by
  rintro ⟨he, hr, hg, hok, hne⟩
  rw [bvlSem.evaluate_def.2.2.2.2.2.2.2.2.2.2, bvlSem.evaluate_def.1] at he
  dsimp only at he
  have hr0 := hr
  obtain ⟨r1, r2, r3, r4, hclk, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, hcode⟩ := hr
  cases hl : sptree.lookup start s1.code with
  | none =>
    simp only [bvlSem.find_code, hl] at he
    exact absurd (Prod.mk.inj he).1.symm hne
  | some p =>
    obtain ⟨n, e, md⟩ := p
    obtain ⟨m, hm⟩ := hcode start n e md hl
    rcases hcomp : bvl_to_bvi.compile_exps m [e] with ⟨c, aux, n1⟩
    rw [hcomp] at hm
    obtain ⟨hl2, haux, hh⟩ := hm
    obtain ⟨c0, rfl, _⟩ := (_root_.Aux.M11PartF.compile_exps_rel hcomp).sing
    simp only [List.headD_cons] at hl2
    simp only [bvlSem.find_code, hl] at he
    by_cases ha : ([] : List bvlSem.v).length = n
    · simp only [if_pos ha] at he
      have hf : ∀ ck, bvlSem.find_code (some (backend_common.bvl_num_stubs+backend_common.bvl_to_bvi_namespaces*start))
          ([] : List bvlSem.v) (bviProps.inc_clock ck t1).code = some ([], bvi_let.compile_exp c0) := by
        intro ck
        show bvlSem.find_code (some _) ([] : List bvlSem.v) t1.code = _
        simp only [bvlSem.find_code, hl2, if_pos ha]
      by_cases hc : s1.clock < 0 + 1
      · rw [if_pos hc] at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨0, b1, {t1 with clock := 0}, ?_,
          r1, r2, r3, r4, rfl, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, hcode⟩
        rw [_root_.Aux.M11PartF.ev_call, _root_.Aux.M11PartF.ev_nil]
        simp only [reduceCtorEq, false_and, if_false, hf]
        rw [if_pos (show (bviProps.inc_clock 0 t1).clock < 0 + 1 from (show t1.clock + 0 < 0 + 1 by omega))]
        rfl
      · rw [if_neg hc] at he
        obtain ⟨t2, b2, ck, h1, h2, _⟩ := compile_exps_correct [e] [] (bvlSem.dec_clock (0+1) s1) m res s2
          (bviSem.dec_clock (0+1) t1) n1 [c0] aux b1
          ⟨he, hne, hcomp,
            ⟨r1, r2, r3, r4, congrArg (fun z => z - (0+1)) hclk, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, hcode⟩,
            hok, (_root_.Aux.EVERY_iff _ _).2 (by simp), haux, hh, hg⟩
        refine ⟨ck, b2, t2, ?_, h2⟩
        rw [_root_.Aux.M11PartF.ev_call, _root_.Aux.M11PartF.ev_nil]
        simp only [reduceCtorEq, false_and, if_false, hf]
        rw [if_neg (show ¬ (bviProps.inc_clock ck t1).clock < 0 + 1 from (show ¬ t1.clock + ck < 0 + 1 by omega))]
        have hs : bviSem.dec_clock (0+1) (bviProps.inc_clock ck t1) =
            bviProps.inc_clock ck (bviSem.dec_clock (0+1) t1) := by
          have : t1.clock + ck - (0+1) = t1.clock - (0+1) + ck := by omega
          simp only [bviSem.dec_clock, bviProps.inc_clock, this]
        have h3 := bvi_letProof.evaluate_compile_exp ⟨h1, by
            intro h
            rcases res with v | (v | a) <;>
              simp_all [semanticPrimitivesProps.map_result, semanticPrimitivesProps.map_error_result]⟩
        rw [hs]
        simp only [List.map_nil] at h3
        rw [h3]
        rcases res with v | (v | a) <;> rfl
    · simp only [if_neg ha] at he
      exact absurd (Prod.mk.inj he).1.symm hne

/- HOL4: !n. evaluate (REPLICATE n (Op (IntOp (Const 0)) []),env,s) =
          (Rval (REPLICATE n (Number 0)),s) -/
theorem evaluate_REPLICATE_0 {κ φ : Type} env (s : bviSem.state κ φ) : ∀ n,
    bviSem.evaluate (List.replicate n (.Op (.IntOp (.Const 0)) []),env,s) =
    (.Rval (List.replicate n (.Number 0)),s) := by
  intro n
  induction n with
  | zero => simp only [List.replicate_zero]; exact _root_.Aux.M11PartF.ev_nil s env
  | succ n ih =>
    have hop : bviSem.evaluate ([.Op (.IntOp (.Const 0)) []],env,s) = (.Rval [.Number 0],s) := by
      rw [_root_.Aux.M11PartF.ev_op]
      rw [_root_.Aux.M11PartF.ev_nil]
      simp [bviSem.do_app, bviSem.do_app_aux, backend_common.small_enough_int]
    cases n with
    | zero => simpa [List.replicate_succ] using hop
    | succ n =>
      simp only [List.replicate_succ]
      rw [_root_.Aux.M11PartF.ev_cons]
      have htail : bviSem.evaluate (.Op (.IntOp (.Const 0)) [] :: List.replicate n (.Op (.IntOp (.Const 0)) []), env, s) =
          (.Rval (List.replicate (n+1) (.Number 0)),s) := by
        simpa [List.replicate_succ] using ih
      simp [hop, htail, List.replicate_succ, HOL.HD]

/- HOL4: ∀kk start ffi0 code k pe.
     0 < k ∧ num_stubs ≤ start ⇒
  let t0 = <| global := SOME 0
            ; ffi := ffi0
            ; clock := k
            ; compile := cc
            ; compile_oracle := co
            ; arch_width := aw
            ; code := fromAList (stubs start kk ++ code)
            ; ptr_eq_oracle := pe;
              refs := FEMPTY |+
                (0,ValueArray ([Number 1] ++
                  REPLICATE ((MIN (MAX kk 1) InitGlobals_max) - 1) (Number 0))) |>
                :('c,'ffi) bviSem$state in
      evaluate ([Call 0 (SOME InitGlobals_location) [] NONE],[],
        initial_state ffi0 (fromAList (stubs start kk ++ code)) co cc pe aw (k+1)) =
   let (r,s) = evaluate ([Call 0 (SOME start) [] NONE],[],t0) in
     ((case r of Rerr(Rraise (Exn v)) => Rval [v] | _ => r), s) -/
theorem bvi_stubs_evaluate {κ φ : Type}
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List HOL.word64 × κ))
    (co : Nat → κ × List (Nat × Nat × bvi.exp × metadata)) (aw : asm.arch_width) :
    ∀ kk start (ffi0 : ffi.ffi_state φ) code k pe,
    0 < k ∧ backend_common.bvl_num_stubs ≤ start →
    let t0 : bviSem.state κ φ :=
      { global := some 0, ffi := ffi0, clock := k, compile := cc, compile_oracle := co, arch_width := aw,
        code := sptree.fromAList (bvl_to_bvi.stubs start kk ++ code), ptr_eq_oracle := pe,
        refs := HOL.FUPDATE HOL.FEMPTY (0,.ValueArray ([.Number 1] ++
          List.replicate (min (max kk 1) bvl_to_bvi.InitGlobals_max - 1) (.Number 0))) }
    bviSem.evaluate ([.Call 0 (some bvl_to_bvi.InitGlobals_location) [] none],[],
      bviSem.initial_state ffi0 (sptree.fromAList (bvl_to_bvi.stubs start kk ++ code)) co cc pe aw (k+1)) =
    let (r,s) := bviSem.evaluate ([.Call 0 (some start) [] none],[],t0)
    ((match r with | .Rerr (.Rraise (.Exn v)) => .Rval [v] | _ => r),s) := by
  intro kk start ffi0 code k pe _ t0
  rw [_root_.Aux.M11PartF.stubs_run cc co aw kk start ffi0 code k pe t0 rfl]
  rcases bviSem.evaluate ([.Call 0 (some start) [] none],[],t0) with ⟨r, s⟩
  rcases r with v | (⟨v | v⟩ | a) <;> rfl

/- HOL4: ∀n prog code_app code n'.
     ALL_DISTINCT (MAP FST prog) ∧
     compile_list n prog = (code_app,n') ∧
     code = append code_app
     ⇒
     ALL_DISTINCT (MAP FST code) ∧
     EVERY (between (num_stubs + nss * n) (num_stubs + nss * n'))
       (FILTER (λn. in_ns 1 (n - num_stubs)) (MAP FST code)) ∧
     FILTER (λn. in_ns 0 (n - num_stubs)) (MAP FST code) =
       MAP (λn. num_stubs + nss * n) (MAP FST prog) ∧
     (*  redundant, but useful *) EVERY ($<= num_stubs) (MAP FST code) ∧
     EVERY (λn. ¬ in_ns 2 (n - num_stubs) ∧ ¬ in_ns 3 (n - num_stubs))
       (MAP FST code) ∧
     n ≤ n' -/
theorem compile_list_distinct_locs {α : Type} :
    ∀ n (prog : List (Nat × Nat × bvl.exp × α)) code_app code n',
    HOL.ALL_DISTINCT (prog.map Prod.fst) ∧ bvl_to_bvi.compile_list n prog = (code_app,n') ∧ code = misc.append code_app →
    HOL.ALL_DISTINCT (code.map Prod.fst) ∧
    HOL.EVERY (misc.between (backend_common.bvl_num_stubs+backend_common.bvl_to_bvi_namespaces*n)
      (backend_common.bvl_num_stubs+backend_common.bvl_to_bvi_namespaces*n'))
      (HOL.FILTER (fun n => in_ns 1 (n-backend_common.bvl_num_stubs)) (code.map Prod.fst)) ∧
    HOL.FILTER (fun n => in_ns 0 (n-backend_common.bvl_num_stubs)) (code.map Prod.fst) =
      (prog.map Prod.fst).map (fun n => backend_common.bvl_num_stubs+backend_common.bvl_to_bvi_namespaces*n) ∧
    HOL.EVERY (fun n => backend_common.bvl_num_stubs ≤ n) (code.map Prod.fst) ∧
    HOL.EVERY (fun n => ¬ in_ns 2 (n-backend_common.bvl_num_stubs) ∧ ¬ in_ns 3 (n-backend_common.bvl_num_stubs))
      (code.map Prod.fst) ∧ n ≤ n' := by
  rintro n prog code_app code n' ⟨hd, hc, rfl⟩
  have r := _root_.Aux.M11PartF.compile_list_rel hc
  have hn : ∀ v ∈ (misc.append code_app).map Prod.fst,
      (∃ k, v = 80 + 4 * k) ∨ (∃ k, v = 80 + 4 * k + 1 ∧ n ≤ k ∧ k < n') := by
    intro v hv
    rcases (r.names v).1 hv with ⟨k, _, h⟩ | ⟨k, h⟩
    · exact .inl ⟨k, h⟩
    · exact .inr ⟨k, h⟩
  refine ⟨(_root_.Aux.ALL_DISTINCT_iff _).2 (r.nodup ((_root_.Aux.ALL_DISTINCT_iff _).1 hd)), ?_, ?_, ?_, ?_, r.le⟩
  · rw [_root_.Aux.EVERY_iff, _root_.Aux.FILTER_eq]
    intro v hv
    rw [List.mem_filter] at hv
    have h1 : (v - 80) % 4 = 1 :=
      show in_ns 1 (v - backend_common.bvl_num_stubs) from of_decide_eq_true hv.2
    rcases hn v hv.1 with ⟨k, h⟩ | ⟨k, h, h2, h3⟩
    · omega
    · exact ⟨show 80 + 4 * n ≤ v by omega, show v < 80 + 4 * n' by omega⟩
  · rw [_root_.Aux.FILTER_eq]
    refine Eq.trans ?_ r.filter0
    apply List.filter_congr
    intro x _
    exact decide_eq_decide.2 Iff.rfl
  · rw [_root_.Aux.EVERY_iff]
    intro v hv
    show 80 ≤ v
    rcases hn v hv with ⟨k, h⟩ | ⟨k, h, _⟩ <;> omega
  · rw [_root_.Aux.EVERY_iff]
    intro v hv
    show ¬ (v - 80) % 4 = 2 ∧ ¬ (v - 80) % 4 = 3
    rcases hn v hv with ⟨k, h⟩ | ⟨k, h, _⟩ <;> omega

/- HOL4: compile_prog start n prog = (start', prog', n') ∧
   evaluate ([Call 0 (SOME start) []],[],
             initial_state ffi0 (fromAList prog) co (state_cc compile_inc cc) pe k) = (r,s) ∧
   0 < k ∧
   ALL_DISTINCT (MAP FST prog) ∧
   handle_ok (MAP (FST o SND o SND) prog) ∧
   (∀n. EVERY ((λe. handle_ok [e]) o FST o SND o SND) (SND (co n))) ∧
   n' ≤ (FST(FST(co 0))) ∧
   r ≠ Rerr (Rabort Rtype_error)
   ⇒
   ∃ck b2 s2.
   evaluate ([Call 0 (SOME start') [] NONE],[],
             initial_state ffi0 (fromAList prog') (state_co compile_inc co) cc pe aw (k+ck)) =
     (map_result (MAP (adjust_bv b2)) (λv. Exn (adjust_bv b2 v))
       (case r of Rerr(Rraise v) => Rval [v] | _ => r),s2) ∧
   state_rel b2 s (s2:('c,'ffi) bviSem$state) -/
theorem compile_prog_evaluate {κ φ : Type} start n prog start' prog' n' (ffi0 : ffi.ffi_state φ)
    (co : bvlSem.CO (Nat × κ))
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List HOL.word64 × κ))
    pe k r s aw :
    bvl_to_bvi.compile_prog start n prog = (start',prog',n') ∧
    bvlSem.evaluate ([.Call 0 (some start) []],[],
      bvlSem.initial_state ffi0 (sptree.fromAList prog) co (backendProps.state_cc bvl_to_bvi.compile_inc cc) pe k) = (r,s) ∧
    0 < k ∧ HOL.ALL_DISTINCT (prog.map Prod.fst) ∧
    bvl_handleProof.handle_ok (prog.map (fun p => p.2.2.1)) ∧
    (∀ n, HOL.EVERY (fun p => bvl_handleProof.handle_ok [p.2.2.1]) (co n).2) ∧
    n' ≤ (co 0).1.1 ∧ r ≠ .Rerr (.Rabort .Rtype_error) →
    ∃ ck b2 s2,
      bviSem.evaluate ([.Call 0 (some start') [] none],[],
        bviSem.initial_state ffi0 (sptree.fromAList prog') (backendProps.state_co bvl_to_bvi.compile_inc co) cc pe aw (k+ck)) =
      (semanticPrimitivesProps.map_result (List.map (adjust_bv b2)) (fun v => .Exn (adjust_bv b2 v))
        (match r with | .Rerr (.Rraise v) => .Rval [v] | _ => r),s2) ∧ state_rel b2 s s2 := by
  rintro ⟨hc, he, hk, hd, hh, hco, hn, hne⟩
  have hd2 := _root_.Aux.M11PartF.prog_nodup hc ((_root_.Aux.ALL_DISTINCT_iff _).1 hd)
  rcases hl : bvl_to_bvi.compile_list n prog with ⟨c, m⟩
  simp only [bvl_to_bvi.compile_prog, hl, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl, rfl⟩ := hc
  generalize bvl_to_bvi.alloc_glob_count _ = kk at hd2 ⊢
  obtain ⟨hdom, hent⟩ := _root_.Aux.M11PartF.start_code
    (s := backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces * start) (kk := kk) hl
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := _root_.Aux.M11PartF.stub_lookups
    (backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces * start) kk (misc.append c)
  let s0 : bvlSem.state (Nat × κ) φ :=
    bvlSem.initial_state ffi0 (sptree.fromAList prog) co (backendProps.state_cc bvl_to_bvi.compile_inc cc) pe k
  let t0 : Nat → bviSem.state κ φ := fun k =>
    { global := some 0, ffi := ffi0, clock := k, compile := cc,
      compile_oracle := backendProps.state_co bvl_to_bvi.compile_inc co, arch_width := aw,
      code := sptree.fromAList (bvl_to_bvi.stubs
        (backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces * start) kk ++ misc.append c),
      ptr_eq_oracle := pe,
      refs := HOL.FUPDATE HOL.FEMPTY (0,.ValueArray ([.Number 1] ++
        List.replicate (min (max kk 1) bvl_to_bvi.InitGlobals_max - 1) (.Number 0))) }
  have hrel : state_rel id s0 (t0 k) := by
    have hem : ∀ x, ¬ HOL.FDOM s0.refs x := by
      intro x hx; simp [HOL.FDOM, HOL.FEMPTY, s0, bvlSem.initial_state] at hx
    refine ⟨⟨fun x hx => absurd hx (hem x), fun x _ hx => absurd hx (hem x)⟩, fun _ => trivial, rfl, ?_, rfl, rfl, rfl,
      l1, l2, l3, l4, l5, l6, ⟨?_, ?_⟩, rfl, ?_⟩
    · intro p hp
      cases hp
      refine ⟨fun ⟨x, _, hx⟩ => hem x hx, min (max kk 1) bvl_to_bvi.InitGlobals_max, ?_,
        Nat.le_min.2 ⟨by show 0 + 1 ≤ _; omega, show 0 + 1 ≤ 10000 by omega⟩⟩
      show HOL.FLOOKUP (HOL.FUPDATE HOL.FEMPTY (0, _)) 0 = _
      simp only [HOL.FLOOKUP, HOL.FUPDATE, if_true]
      rfl
    · intro i j ps hp p hpm
      have h1 := (_root_.Aux.EVERY_iff _ _).1 (hco i) p (by
        rw [show co i = (j, ps) from hp]; exact hpm)
      exact h1
    · intro next v hv
      obtain ⟨hv1, hv2⟩ := hv
      rcases hdom v hv1 hv2 with ⟨j, hj, rfl⟩ | ⟨j, rfl, hj⟩
      · rw [if_neg (show ¬ (80 + 4 * j) % backend_common.bvl_to_bvi_namespaces = 1 from
          (show ¬ (80 + 4 * j) % 4 = 1 by omega))]
        refine ⟨show (80 + 4 * j) % 4 = 0 by omega, ?_⟩
        rw [show (80 + 4 * j - backend_common.bvl_num_stubs) / backend_common.bvl_to_bvi_namespaces = j from
          (show (80 + 4 * j - 80) / 4 = j by omega)]
        exact hj
      · rw [if_pos (show (80 + 4 * j + 1) % backend_common.bvl_to_bvi_namespaces = 1 from
          (show (80 + 4 * j + 1) % 4 = 1 by omega))]
        have : m ≤ next := hn
        exact show 80 + 4 * j + 1 < 80 + 4 * next by omega
    · intro name arity exp md hx
      obtain ⟨n0, c0, aux, n1, h1, h2, h3, h4⟩ := hent name arity exp md hx
      refine ⟨n0, ?_⟩
      rw [h1]
      exact ⟨h2, aux_code_installed_sublist _ _ ⟨h3, (_root_.Aux.ALL_DISTINCT_iff _).2 hd2⟩,
        (_root_.Aux.EVERY_iff _ _).1 ((bvl_handleProof.handle_ok_EVERY _).1 hh) exp h4⟩
  have hok : state_ok s0 := ⟨fun x hx => absurd hx (List.not_mem_nil), fun _ => trivial⟩
  obtain ⟨ck, b2, t2, h1, h2⟩ := compile_single_evaluate start s0 r s id (t0 k) ⟨he, hrel, trivial, hok, hne⟩
  refine ⟨ck + 1, b2, t2, ?_, h2⟩
  have h3 := bvi_stubs_evaluate cc (backendProps.state_co bvl_to_bvi.compile_inc co) aw kk
    (backend_common.bvl_num_stubs + backend_common.bvl_to_bvi_namespaces * start) ffi0 (misc.append c) (k + ck) pe
    ⟨by omega, Nat.le_add_right _ _⟩
  have h4 := congrArg (fun q : bviSem.bvi_result × bviSem.state κ φ =>
    let (r,s) := q
    (((match r with | .Rerr (.Rraise (.Exn v)) => .Rval [v] | _ => r),s) : bviSem.bvi_result × bviSem.state κ φ)) h1
  refine (h3.trans h4).trans ?_
  rcases r with v | (v | a) <;> rfl

/- HOL4: compile_prog start n prog = (start', prog', n') ∧
   ALL_DISTINCT (MAP FST prog) ∧
   handle_ok (MAP (FST o SND o SND) prog) ∧
   (∀n. EVERY ((λe. handle_ok [e]) o FST o SND o SND) (SND (co n))) ∧
   n' ≤ FST (FST ((co:num -> (num # 'c) # (num # num # bvl$exp # metadata) list) 0)) ∧
   semantics (ffi0:'ffi ffi_state) (fromAList prog) co (state_cc compile_inc cc) pe start ≠ Fail
   ⇒
   semantics ffi0 (fromAList prog') (state_co compile_inc co) cc pe aw start' =
   semantics ffi0 (fromAList prog) co (state_cc compile_inc cc) pe start -/
theorem compile_prog_semantics {κ φ : Type} start n prog start' prog' n' (ffi0 : ffi.ffi_state φ)
    (co : bvlSem.CO (Nat × κ))
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List HOL.word64 × κ))
    pe aw :
    bvl_to_bvi.compile_prog start n prog = (start',prog',n') ∧
    HOL.ALL_DISTINCT (prog.map Prod.fst) ∧ bvl_handleProof.handle_ok (prog.map (fun p => p.2.2.1)) ∧
    (∀ n, HOL.EVERY (fun p => bvl_handleProof.handle_ok [p.2.2.1]) (co n).2) ∧ n' ≤ (co 0).1.1 ∧
    bvlSem.semantics ffi0 (sptree.fromAList prog) co (backendProps.state_cc bvl_to_bvi.compile_inc cc) pe start ≠ .Fail →
    bviSem.semantics ffi0 (sptree.fromAList prog') (backendProps.state_co bvl_to_bvi.compile_inc co) cc pe aw start' =
    bvlSem.semantics ffi0 (sptree.fromAList prog) co (backendProps.state_cc bvl_to_bvi.compile_inc cc) pe start := by
  rintro ⟨hc, hd, hh, hco, hn, hnf⟩
  have nt : ∀ k, (bvlSem.evaluate ([.Call 0 (some start) []],[],
      bvlSem.initial_state ffi0 (sptree.fromAList prog) co
        (backendProps.state_cc bvl_to_bvi.compile_inc cc) pe k)).1 ≠ .Rerr (.Rabort .Rtype_error) := by
    intro k h
    apply hnf
    unfold bvlSem.semantics
    exact if_pos ⟨k, h⟩
  unfold bviSem.semantics bvlSem.semantics
  apply _root_.Aux.M11PartF.sem_eq
    (fun k => bvlSem.evaluate ([.Call 0 (some start) []],[],
      bvlSem.initial_state ffi0 (sptree.fromAList prog) co
        (backendProps.state_cc bvl_to_bvi.compile_inc cc) pe k))
    (fun k => bviSem.evaluate ([.Call 0 (some start') [] none],[],
      bviSem.initial_state ffi0 (sptree.fromAList prog') (backendProps.state_co bvl_to_bvi.compile_inc co) cc pe aw k))
    nt
  · intro k hk
    obtain ⟨ck, b2, s2, h1, h2⟩ := compile_prog_evaluate start n prog start' prog' n' ffi0 co cc pe k _ _ aw
      ⟨hc, rfl, hk, hd, hh, hco, hn, nt k⟩
    refine ⟨ck, ?_, ?_⟩
    · dsimp only
      rw [h1]
      generalize (bvlSem.evaluate _).1 = r
      rcases r with v | (v | a)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rfl
    · dsimp only
      rw [h1]
      exact h2.2.2.1
  · intro k d h
    have := bvlProps.evaluate_add_clock _ _ _ _ _ ⟨rfl, h⟩ d
    have := (show bvlSem.evaluate ([.Call 0 (some start) []],[],
      bvlSem.initial_state ffi0 (sptree.fromAList prog) co
        (backendProps.state_cc bvl_to_bvi.compile_inc cc) pe (k + d)) = _ from this)
    rw [this]
    exact ⟨rfl, rfl⟩
  · intro k d h
    have := bviProps.evaluate_add_clock _ _ _ _ _ ⟨rfl, h⟩ d
    have := (show bviSem.evaluate ([.Call 0 (some start') [] none],[],
      bviSem.initial_state ffi0 (sptree.fromAList prog') (backendProps.state_co bvl_to_bvi.compile_inc co) cc pe aw
        (k + d)) = _ from this)
    rw [this]
    exact ⟨rfl, rfl⟩
  · intro k d
    exact bvlProps.evaluate_add_to_clock_io_events_mono _ _ _ d
  · intro k d
    exact bviProps.evaluate_add_to_clock_io_events_mono _ _ _ d

/- HOL4: compile_prog start n prog = (k,prog1,n1) /\ ALL_DISTINCT (MAP FST prog) ==>
    ALL_DISTINCT (MAP FST prog1) /\
    EVERY (between (nss * n + num_stubs) (nss * n1 + num_stubs))
      (FILTER (λn. in_ns 1 (n − num_stubs)) (MAP FST prog1)) /\
    EVERY (λn. ¬in_ns 2 (n - num_stubs) ∧ ¬in_ns 3 (n - num_stubs))
      (MAP FST prog1) -/
theorem compile_prog_distinct_locs start n prog k prog1 n1 :
    bvl_to_bvi.compile_prog start n prog = (k,prog1,n1) ∧ HOL.ALL_DISTINCT (prog.map Prod.fst) →
    HOL.ALL_DISTINCT (prog1.map Prod.fst) ∧
    HOL.EVERY (misc.between (backend_common.bvl_to_bvi_namespaces*n+backend_common.bvl_num_stubs)
      (backend_common.bvl_to_bvi_namespaces*n1+backend_common.bvl_num_stubs))
      (HOL.FILTER (fun n => in_ns 1 (n-backend_common.bvl_num_stubs)) (prog1.map Prod.fst)) ∧
    HOL.EVERY (fun n => ¬ in_ns 2 (n-backend_common.bvl_num_stubs) ∧ ¬ in_ns 3 (n-backend_common.bvl_num_stubs))
      (prog1.map Prod.fst) := by
  rintro ⟨h, hd⟩
  obtain ⟨g, code, rfl, r⟩ := _root_.Aux.M11PartF.compile_prog_split h
  have hc : ∀ v ∈ code.map Prod.fst,
      (∃ k, v = 80 + 4 * k) ∨ (∃ k, v = 80 + 4 * k + 1 ∧ n ≤ k ∧ k < n1) := by
    intro v hv
    rcases (r.names v).1 hv with ⟨k, _, h⟩ | ⟨k, h⟩
    · exact .inl ⟨k, h⟩
    · exact .inr ⟨k, h⟩
  have hn : ∀ v ∈ (bvl_to_bvi.stubs (_root_.Aux.M11PartF.nm start) g ++ code).map Prod.fst,
      v < 80 ∨ (∃ k, v = 80 + 4 * k) ∨ (∃ k, v = 80 + 4 * k + 1 ∧ n ≤ k ∧ k < n1) := by
    intro v hv
    rw [List.map_append] at hv
    rcases List.mem_append.1 hv with hv | hv
    · have := (_root_.Aux.M11PartF.mem_stubs _ _ _).1 hv; exact .inl (by omega)
    · exact .inr (hc v hv)
  refine ⟨?_, ?_, ?_⟩
  · rw [_root_.Aux.ALL_DISTINCT_iff, List.map_append, List.nodup_append]
    refine ⟨by rw [_root_.Aux.M11PartF.stubs_fst]; decide, r.nodup ((_root_.Aux.ALL_DISTINCT_iff _).1 hd), ?_⟩
    intro a ha b hb
    have := (_root_.Aux.M11PartF.mem_stubs _ _ _).1 ha
    rcases hc b hb with ⟨k, h⟩ | ⟨k, h, _⟩ <;> omega
  · rw [_root_.Aux.EVERY_iff, _root_.Aux.FILTER_eq]
    intro v hv
    rw [List.mem_filter] at hv
    have h1 : (v - 80) % 4 = 1 :=
      show in_ns 1 (v - backend_common.bvl_num_stubs) from of_decide_eq_true hv.2
    rcases hn v hv.1 with h | ⟨k, h⟩ | ⟨k, h, h2, h3⟩
    · omega
    · omega
    · exact ⟨show 4 * n + 80 ≤ v by omega, show v < 4 * n1 + 80 by omega⟩
  · rw [_root_.Aux.EVERY_iff]
    intro v hv
    show ¬ (v - 80) % 4 = 2 ∧ ¬ (v - 80) % 4 = 3
    rcases hn v hv with h | ⟨k, h⟩ | ⟨k, h, _⟩ <;> omega

/- HOL4: ODD (2 * n + k) = ODD k -/
theorem ODD_lemma (n k : Nat) : HOL.ODD (2*n+k) = HOL.ODD k := by
  simp only [Aux.ODD_iff]
  rw [Nat.add_mod]
  simp

/- HOL4: compile_prog start f prog = (loc,code,new_state) /\
    ALL_DISTINCT (MAP FST prog) /\
    k MOD nss = 2 /\ MEM k (MAP FST code) ==>
    k ≤ num_stubs -/
theorem compile_prog_avoids_nss_2 start f prog loc code new_state k :
    bvl_to_bvi.compile_prog start f prog = (loc,code,new_state) ∧ HOL.ALL_DISTINCT (prog.map Prod.fst) ∧
    k % backend_common.bvl_to_bvi_namespaces = 2 ∧ k ∈ code.map Prod.fst →
    k ≤ backend_common.bvl_num_stubs := by
  rintro ⟨hc, hd, hk, hmem⟩
  have hloc := compile_prog_distinct_locs start f prog loc code new_state ⟨hc,hd⟩
  have every_mem : ∀ {α : Type} (P : α → Prop) (l : List α), HOL.EVERY P l → ∀ x ∈ l, P x := by
    intro α P l
    induction l with
    | nil => simp [HOL.EVERY]
    | cons a l ih =>
      intro h x hx
      simp [HOL.EVERY] at h
      rcases List.mem_cons.mp hx with hax | hx
      · simpa [hax] using h.1
      · exact ih h.2 x hx
  have hr := every_mem _ _ hloc.2.2 k hmem
  by_cases hle : k ≤ backend_common.bvl_num_stubs
  · exact hle
  · exfalso
    have hgt : backend_common.bvl_num_stubs < k := by omega
    have hsub : k - backend_common.bvl_num_stubs + backend_common.bvl_num_stubs = k := Nat.sub_add_cancel (Nat.le_of_lt hgt)
    have hh := congrArg (fun z => z % backend_common.bvl_to_bvi_namespaces) hsub
    have hh' : (k - backend_common.bvl_num_stubs) % 4 = k % 4 := by
      simpa [Nat.add_mod, backend_common.bvl_num_stub_MOD] using hh
    have hmod : (k - backend_common.bvl_num_stubs) % 4 = 2 := hh'.trans hk
    exact hr.1 (by unfold in_ns; simpa [backend_common.bvl_to_bvi_namespaces] using hmod)

/- HOL4: compile_prog start f prog = (loc,code,new_state) /\
    ALL_DISTINCT (MAP FST prog) /\
    k MOD nss = 3 /\ MEM k (MAP FST code) ==>
    k ≤ num_stubs -/
theorem compile_prog_avoids_nss_3 start f prog loc code new_state k :
    bvl_to_bvi.compile_prog start f prog = (loc,code,new_state) ∧ HOL.ALL_DISTINCT (prog.map Prod.fst) ∧
    k % backend_common.bvl_to_bvi_namespaces = 3 ∧ k ∈ code.map Prod.fst →
    k ≤ backend_common.bvl_num_stubs := by
  rintro ⟨hc, hd, hk, hmem⟩
  have hloc := compile_prog_distinct_locs start f prog loc code new_state ⟨hc,hd⟩
  have every_mem : ∀ {α : Type} (P : α → Prop) (l : List α), HOL.EVERY P l → ∀ x ∈ l, P x := by
    intro α P l
    induction l with
    | nil => simp [HOL.EVERY]
    | cons a l ih =>
      intro h x hx
      simp [HOL.EVERY] at h
      rcases List.mem_cons.mp hx with hax | hx
      · simpa [hax] using h.1
      · exact ih h.2 x hx
  have hr := every_mem _ _ hloc.2.2 k hmem
  by_cases hle : k ≤ backend_common.bvl_num_stubs
  · exact hle
  · exfalso
    have hgt : backend_common.bvl_num_stubs < k := by omega
    have hsub : k - backend_common.bvl_num_stubs + backend_common.bvl_num_stubs = k := Nat.sub_add_cancel (Nat.le_of_lt hgt)
    have hh := congrArg (fun z => z % backend_common.bvl_to_bvi_namespaces) hsub
    have hh' : (k - backend_common.bvl_num_stubs) % 4 = k % 4 := by
      simpa [Nat.add_mod, backend_common.bvl_num_stub_MOD] using hh
    have hmod : (k - backend_common.bvl_num_stubs) % 4 = 3 := hh'.trans hk
    exact hr.2 (by unfold in_ns; simpa [backend_common.bvl_to_bvi_namespaces] using hmod)

/- HOL4: no_mutcons x ⇒ no_mutcons (bvi_let$delete_var x) -/
theorem bvi_let_delete_var_no_mutcons (x : bvi.exp) :
    bvi_tmcProof.no_mutcons x → bvi_tmcProof.no_mutcons (bvi_let.delete_var x) := by
  intro h
  cases x with
  | Var n => exact .op_ _ [] (by intro tag i hi; cases hi) (by simp)
  | If a b c | Let a b | Raise a | Tick a | Call a b c d | Force a b | LetCall a b c d e | Return a | Op a b => exact h

/- HOL4: (∀env d e. no_mutcons e ⇒ no_mutcons (bvi_let$compile_sing env d e)) ∧
  (∀env d es. EVERY no_mutcons es ⇒ EVERY no_mutcons (bvi_let$compile_list env d es)) -/
theorem bvi_let_compile_no_mutcons :
    (∀ env d e, bvi_tmcProof.no_mutcons e → bvi_tmcProof.no_mutcons (bvi_let.compile_sing env d e)) ∧
    (∀ env d es, HOL.EVERY bvi_tmcProof.no_mutcons es →
      HOL.EVERY bvi_tmcProof.no_mutcons (bvi_let.compile_list env d es)) := by
  refine ⟨fun env d e h => _root_.Aux.M11PartF.nmc_compile_sing h env d, fun env d es h => ?_⟩
  rw [_root_.Aux.EVERY_iff] at *
  rw [_root_.Aux.M11PartF.compile_list_map]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact _root_.Aux.M11PartF.nmc_compile_sing (h y hy) env d

/- HOL4: no_mutcons x ⇒ no_mutcons (bvi_let$compile_exp x) -/
theorem bvi_let_compile_exp_no_mutcons (x : bvi.exp) :
    bvi_tmcProof.no_mutcons x → bvi_tmcProof.no_mutcons (bvi_let.compile_exp x) := by
  intro h
  exact _root_.Aux.M11PartF.nmc_compile_exp h

/- HOL4: no_mutcons (compile_int i) -/
theorem compile_int_no_mutcons (i : Int) :
    bvi_tmcProof.no_mutcons (bvl_to_bvi.compile_int i) := by
  unfold bvl_to_bvi.compile_int
  split
  · exact .op_ _ [] (by intro tag j h; cases h) (by simp)
  · exact .op_ _ [] (by intro tag j h; cases h) (by simp)

/- HOL4: EVERY no_mutcons c1 ⇒ no_mutcons (compile_op op c1) -/
theorem compile_op_no_mutcons op c1 :
    HOL.EVERY bvi_tmcProof.no_mutcons c1 → bvi_tmcProof.no_mutcons (bvl_to_bvi.compile_op op c1) := by
  intro h
  exact _root_.Aux.M11PartF.nmc_compile_op ((_root_.Aux.EVERY_iff _ _).1 h)

/- HOL4: (∀n e c aux n1.
     compile_exps_sing n e = (c,aux,n1) ⇒
     no_mutcons c ∧ EVERY (no_mutcons o SND o SND) (append aux)) ∧
  (∀n es c aux n1.
     compile_exps_list n es = (c,aux,n1) ⇒
     EVERY no_mutcons c ∧ EVERY (no_mutcons o SND o SND) (append aux)) -/
theorem compile_exps_sing_no_mutcons :
    (∀ n e c aux n1, bvl_to_bvi.compile_exps_sing n e = (c,aux,n1) →
      bvi_tmcProof.no_mutcons c ∧ HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2) (misc.append aux)) ∧
    (∀ n es c aux n1, bvl_to_bvi.compile_exps_list n es = (c,aux,n1) →
      HOL.EVERY bvi_tmcProof.no_mutcons c ∧ HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2) (misc.append aux)) := by
  constructor
  · intro n e c aux n1 h
    have := (_root_.Aux.M11PartF.compile_sing_rel h).nmc
    exact ⟨this.1, (_root_.Aux.EVERY_iff _ _).2 this.2⟩
  · intro n e c aux n1 h
    have := (_root_.Aux.M11PartF.compile_exps_rel h).nmc
    exact ⟨(_root_.Aux.EVERY_iff _ _).2 this.1, (_root_.Aux.EVERY_iff _ _).2 this.2⟩

/- HOL4: compile_exps n xs = (c,aux,n1) ⇒
  EVERY no_mutcons c ∧ EVERY (no_mutcons o SND o SND) (append aux) -/
theorem compile_exps_no_mutcons n xs c aux n1 :
    bvl_to_bvi.compile_exps n xs = (c,aux,n1) →
    HOL.EVERY bvi_tmcProof.no_mutcons c ∧ HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2) (misc.append aux) := by
  intro h
  exact compile_exps_sing_no_mutcons.2 n xs c aux n1 h

/- HOL4: EVERY (no_mutcons o FST o SND o SND) (bvl_to_bvi$stubs start n) -/
theorem stubs_no_mutcons start n :
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) (bvl_to_bvi.stubs start n) := by
  exact (_root_.Aux.EVERY_iff _ _).2 (_root_.Aux.M11PartF.nmc_stubs start n)

/- HOL4: compile_single n p = (q,n1) ⇒
  EVERY (no_mutcons o FST o SND o SND) (append q) -/
theorem compile_single_no_mutcons {α : Type} n (p : Nat × Nat × bvl.exp × α) q n1 :
    bvl_to_bvi.compile_single n p = (q,n1) →
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) (misc.append q) := by
  intro h
  obtain ⟨name, arity, e, md⟩ := p
  obtain ⟨c, l, hc, he⟩ := _root_.Aux.M11PartF.compile_single_rel h
  rw [he, _root_.Aux.EVERY_iff]
  intro p hp
  rcases List.mem_cons.1 hp with hp | hp
  · rw [hp]; exact _root_.Aux.M11PartF.nmc_compile_exp hc.nmc.1
  · obtain ⟨q, hq, hp⟩ := _root_.Aux.M11PartF.mem_add_metadata.1 hp
    rw [hp]; exact hc.nmc.2 q hq

/- HOL4: ∀n progs q n1.
    compile_list n progs = (q,n1) ⇒
    EVERY (no_mutcons o FST o SND o SND) (append q) -/
theorem compile_list_no_mutcons {α : Type} : ∀ n (progs : List (Nat × Nat × bvl.exp × α)) q n1,
    bvl_to_bvi.compile_list n progs = (q,n1) →
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) (misc.append q) := by
  intro n progs q n1 h
  exact (_root_.Aux.EVERY_iff _ _).2 (_root_.Aux.M11PartF.compile_list_rel h).nmc

/- HOL4: bvl_to_bvi$compile_inc n prog = (n1,prog1) ⇒
  EVERY (no_mutcons o FST o SND o SND) prog1 -/
theorem compile_inc_no_mutcons {α : Type} n (prog : List (Nat × Nat × bvl.exp × α)) n1 prog1 :
    bvl_to_bvi.compile_inc n prog = (n1,prog1) →
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) prog1 := by
  intro h
  rcases hc : bvl_to_bvi.compile_list n prog with ⟨q, m⟩
  simp only [bvl_to_bvi.compile_inc, hc, Prod.mk.injEq] at h
  rw [← h.2]
  exact compile_list_no_mutcons n prog q m hc

/- HOL4: compile_prog start n prog = (loc,code,n1) ⇒
  EVERY (no_mutcons o FST o SND o SND) code -/
theorem compile_prog_no_mutcons start n prog loc code n1 :
    bvl_to_bvi.compile_prog start n prog = (loc,code,n1) →
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) code := by
  intro h
  rcases hc : bvl_to_bvi.compile_list n prog with ⟨q, m⟩
  simp only [bvl_to_bvi.compile_prog, hc, Prod.mk.injEq] at h
  rw [← h.2.1, _root_.Aux.EVERY_iff]
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact _root_.Aux.M11PartF.nmc_stubs _ _ p hp
  · exact (_root_.Aux.M11PartF.compile_list_rel hc).nmc p hp

/- HOL4: no_mutcons_op (bvi_tailrec$to_op op) -/
theorem to_op_no_mutcons op : bvi_tmcProof.no_mutcons_op (bvi_tailrec.to_op op) := by
  cases op <;> intro tag i h <;> simp [bvi_tailrec.to_op] at h

/- HOL4: no_mutcons (bvi_tailrec$apply_op op e1 e2) ⇔ no_mutcons e1 ∧ no_mutcons e2 -/
theorem apply_op_no_mutcons op e1 e2 :
    bvi_tmcProof.no_mutcons (bvi_tailrec.apply_op op e1 e2) ↔
    bvi_tmcProof.no_mutcons e1 ∧ bvi_tmcProof.no_mutcons e2 := by
  constructor
  · intro h
    cases h with
    | op_ op xs hop hall => exact ⟨hall e1 (by simp [bvi_tailrec.apply_op]), hall e2 (by simp [bvi_tailrec.apply_op])⟩
  · rintro ⟨h1,h2⟩
    exact .op_ _ _ (by intro tag i h; cases op <;> simp [bvi_tailrec.to_op] at h) (by simp [h1,h2])

/- HOL4: no_mutcons (bvi_tailrec$id_from_op op) -/
theorem id_from_op_no_mutcons op : bvi_tmcProof.no_mutcons (bvi_tailrec.id_from_op op) := by
  cases op
  · exact .op_ _ [] (by intro tag i h; cases h) (by simp)
  · exact .op_ _ [] (by intro tag i h; cases h) (by simp)
  · exact .op_ _ [] (by intro tag i h; cases h) (by simp)
  · exact .var _

/- HOL4: no_mutcons (bvi_tailrec$let_wrap arity id x) ⇔ no_mutcons id ∧ no_mutcons x -/
theorem let_wrap_no_mutcons arity id x :
    bvi_tmcProof.no_mutcons (bvi_tailrec.let_wrap arity id x) ↔
    bvi_tmcProof.no_mutcons id ∧ bvi_tmcProof.no_mutcons x := by
  constructor
  · intro h
    cases h with
    | let_ xs e hall he => exact ⟨hall id (by simp), he⟩
  · rintro ⟨hi,hx⟩
    exact .let_ (List.ofFn (n := arity) (fun i => .Var i) ++ [id]) x (by
      intro y hy
      have hh : (∃ i : Fin arity, bvi.Var i.val = y) ∨ y = id := by simpa [List.mem_append] using hy
      rcases hh with ⟨i,rfl⟩ | rfl
      · exact .var i.val
      · exact hi) hx

/- HOL4: get_bin_args exp = SOME (e1,e2) ∧ no_mutcons exp ⇒
  no_mutcons e1 ∧ no_mutcons e2 -/
theorem get_bin_args_no_mutcons exp e1 e2 :
    bvi_tailrec.get_bin_args exp = some (e1,e2) ∧ bvi_tmcProof.no_mutcons exp →
    bvi_tmcProof.no_mutcons e1 ∧ bvi_tmcProof.no_mutcons e2 := by
  rintro ⟨he,hx⟩
  cases exp with
  | Var _ | If _ _ _ | Let _ _ | Raise _ | Tick _ | Force _ _ | Call _ _ _ _ | LetCall _ _ _ _ _ | Return _ =>
      simp [bvi_tailrec.get_bin_args] at he
  | Op op xs =>
      cases xs with
      | nil => simp [bvi_tailrec.get_bin_args] at he
      | cons a xs =>
        cases xs with
        | nil => simp [bvi_tailrec.get_bin_args] at he
        | cons b xs =>
          cases xs with
          | nil =>
            simp [bvi_tailrec.get_bin_args] at he
            rcases he with ⟨rfl,rfl⟩
            cases hx with
            | op_ _ _ _ hall => exact ⟨hall a (by simp), hall b (by simp)⟩
          | cons c xs => simp [bvi_tailrec.get_bin_args] at he

/- HOL4: opbinargs opr exp = SOME (e1,e2) ∧ no_mutcons exp ⇒
  no_mutcons e1 ∧ no_mutcons e2 -/
theorem opbinargs_no_mutcons opr exp e1 e2 :
    bvi_tailrec.opbinargs opr exp = some (e1,e2) ∧ bvi_tmcProof.no_mutcons exp →
    bvi_tmcProof.no_mutcons e1 ∧ bvi_tmcProof.no_mutcons e2 := by
  rintro ⟨he,hx⟩
  unfold bvi_tailrec.opbinargs at he
  split at he
  · exact get_bin_args_no_mutcons exp e1 e2 ⟨he,hx⟩
  · contradiction

/- HOL4: no_mutcons exp ⇒ no_mutcons (bvi_tailrec$try_swap loc opr exp) -/
theorem try_swap_no_mutcons loc opr exp :
    bvi_tmcProof.no_mutcons exp → bvi_tmcProof.no_mutcons (bvi_tailrec.try_swap loc opr exp) := by
  intro hx
  cases opr with
  | Append => simpa [bvi_tailrec.try_swap]
  | Plus | Times | Noop =>
    simp only [bvi_tailrec.try_swap]
    split
    · exact hx
    · next h =>
      rename_i a b
      simp [bvi_tailrec.opbinargs] at h
      split
      · next hr =>
        have hgb : bvi_tailrec.get_bin_args exp = some (a,b) := h.2
        have hab := get_bin_args_no_mutcons exp a b ⟨hgb, hx⟩
        exact (apply_op_no_mutcons _ b a).2 ⟨hab.2, hab.1⟩
      · exact hx

/- HOL4: check_op ts opr loc exp = SOME exp2 ∧ no_mutcons exp ⇒ no_mutcons exp2 -/
theorem check_op_no_mutcons ts opr loc exp exp2 :
    bvi_tailrec.check_op ts opr loc exp = some exp2 ∧ bvi_tmcProof.no_mutcons exp →
    bvi_tmcProof.no_mutcons exp2 := by
  rintro ⟨h, he⟩
  exact _root_.Aux.M11PartF.nmc_check_op h he

/- HOL4: args_from f = SOME (t,d,args,hdl) ∧ no_mutcons f ⇒
  EVERY no_mutcons args ∧ (case hdl of NONE => T | SOME h => no_mutcons h) -/
theorem args_from_no_mutcons f t d args hdl :
    bvi_tailrec.args_from f = some (t,d,args,hdl) ∧ bvi_tmcProof.no_mutcons f →
    HOL.EVERY bvi_tmcProof.no_mutcons args ∧ (match hdl with | none => True | some h => bvi_tmcProof.no_mutcons h) := by
  rintro ⟨h, hf⟩
  have := _root_.Aux.M11PartF.nmc_args_from h hf
  refine ⟨(_root_.Aux.EVERY_iff _ _).2 this.1, ?_⟩
  cases hdl with
  | none => trivial
  | some e => exact this.2 e rfl

/- HOL4: no_mutcons x ∧ no_mutcons f ⇒
  no_mutcons (bvi_tailrec$push_call n op acc x (args_from f)) -/
theorem push_call_no_mutcons n op acc x f :
    bvi_tmcProof.no_mutcons x ∧ bvi_tmcProof.no_mutcons f →
    bvi_tmcProof.no_mutcons (bvi_tailrec.push_call n op acc x (bvi_tailrec.args_from f)) := by
  rintro ⟨hx, hf⟩
  exact _root_.Aux.M11PartF.nmc_push_call hx hf

/- HOL4: (case check_op ts opr loc exp of
     NONE => (F, bvi_tailrec$apply_op opr (Var acc) exp)
   | SOME v1 =>
       case opbinargs opr v1 of
         NONE => (F, bvi_tailrec$apply_op opr (Var acc) v1)
       | SOME (xs,f) => (T, bvi_tailrec$push_call next opr acc xs (args_from f)))
    = (r,y) ∧
  no_mutcons exp ⇒
  no_mutcons y -/
theorem rewrite_catchall_no_mutcons ts opr loc exp acc next r y :
    (match bvi_tailrec.check_op ts opr loc exp with
      | none => (False,bvi_tailrec.apply_op opr (.Var acc) exp)
      | some v1 => match bvi_tailrec.opbinargs opr v1 with
        | none => (False,bvi_tailrec.apply_op opr (.Var acc) v1)
        | some (xs,f) => (True,bvi_tailrec.push_call next opr acc xs (bvi_tailrec.args_from f))) = (r,y) ∧
    bvi_tmcProof.no_mutcons exp → bvi_tmcProof.no_mutcons y := by
  rintro ⟨h, he⟩
  exact _root_.Aux.M11PartF.nmc_catchall h he

/- HOL4: ∀loc next opr acc ts exp r y.
    rewrite loc next opr acc ts exp = (r,y) ∧ no_mutcons exp ⇒ no_mutcons y -/
theorem rewrite_no_mutcons : ∀ loc next opr acc ts exp r y,
    bvi_tailrec.rewrite loc next opr acc ts exp = (r,y) ∧ bvi_tmcProof.no_mutcons exp →
    bvi_tmcProof.no_mutcons y := by
  rintro loc next opr acc ts exp r y ⟨h, he⟩
  have := _root_.Aux.M11PartF.nmc_rewrite he loc next opr acc ts
  rw [h] at this
  exact this

/- HOL4: bvi_tailrec$compile_exp loc next arity exp = SOME (aux,opt) ∧
  no_mutcons exp ⇒
  no_mutcons aux ∧ no_mutcons opt -/
theorem tailrec_compile_exp_no_mutcons loc next arity exp aux opt :
    bvi_tailrec.compile_exp loc next arity exp = some (aux,opt) ∧ bvi_tmcProof.no_mutcons exp →
    bvi_tmcProof.no_mutcons aux ∧ bvi_tmcProof.no_mutcons opt := by
  rintro ⟨h, he⟩
  exact _root_.Aux.M11PartF.nmc_tailrec_compile_exp h he

/- HOL4: ∀next prog next1 prog1.
    bvi_tailrec$compile_each next prog = (next1,prog1) ∧
    EVERY (no_mutcons o FST o SND o SND) prog ⇒
    EVERY (no_mutcons o FST o SND o SND) prog1 -/
theorem bvi_tailrec_compile_each_no_mutcons : ∀ next prog next1 prog1,
    bvi_tailrec.compile_each next prog = (next1,prog1) ∧
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) prog →
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) prog1 := by
  rintro next prog next1 prog1 ⟨h, hp⟩
  have := _root_.Aux.M11PartF.nmc_compile_each prog next ((_root_.Aux.EVERY_iff _ _).1 hp)
  rw [h] at this
  exact (_root_.Aux.EVERY_iff _ _).2 this

/- HOL4: ∀b next prog next1 prog1.
    bvi_tailrec$compile_prog b next prog = (next1,prog1) ∧
    EVERY (no_mutcons o FST o SND o SND) prog ⇒
    EVERY (no_mutcons o FST o SND o SND) prog1 -/
theorem bvi_tailrec_compile_prog_no_mutcons : ∀ b next prog next1 prog1,
    bvi_tailrec.compile_prog b next prog = (next1,prog1) ∧
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) prog →
    HOL.EVERY (fun p => bvi_tmcProof.no_mutcons p.2.2.1) prog1 := by
  rintro b next prog next1 prog1 ⟨h, hp⟩
  unfold bvi_tailrec.compile_prog at h
  split at h
  · exact bvi_tailrec_compile_each_no_mutcons next prog next1 prog1 ⟨h, hp⟩
  · simp only [Prod.mk.injEq] at h
    rw [← h.2]; exact hp

/- HOL4: EVERY (λn. ¬in_ns 2 (n − num_stubs)) (MAP FST xs) ⇒
   EVERY (bvi_tailrecProof$free_names (num_stubs + 2) o FST) xs -/
theorem EVERY_free_names_not_in_ns_2 {α : Type} (xs : List (Nat × α)) :
    HOL.EVERY (fun n => ¬ in_ns 2 (n-backend_common.bvl_num_stubs)) (xs.map Prod.fst) →
    HOL.EVERY (fun p => bvi_tailrecProof.free_names (backend_common.bvl_num_stubs+2) p.1) xs := by
  rw [_root_.Aux.EVERY_iff, _root_.Aux.EVERY_iff]
  intro h p hp k hk
  have h1 : ¬ (p.1 - 80) % 4 = 2 := h p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
  have h2 : 82 + 4 * k = p.1 := hk
  omega

/- HOL4: compile start c prog = (start',prog',inlines,bvi_inlines,n1,n2,n3) ∧
   FST (FST (co 0)) = inlines /\
   FST (SND (FST (co 0))) = n1 /\
   FST (SND (SND (FST (co 0)))) = n2 /\
   FST (SND (SND (SND (FST (co 0))))) = n3 /\
   FST (SND (SND (SND (SND (FST (co 0)))))) = bvi_inlines /\
   (∀n. ALL_DISTINCT (MAP FST (SND (co n))) ∧
        num_stubs ≤ FST(SND(SND(FST(co n)))) ∧ in_ns 2 (FST(SND(SND(FST(co n))))) ∧
        num_stubs ≤ FST(SND(SND(SND(FST(co n))))) ∧
        in_ns 3 (FST(SND(SND(SND(FST(co n))))))) /\
   ALL_DISTINCT (MAP FST prog) ==>
   semantics (ffi0:'ffi ffi_state) (fromAList prog) co (full_cc c cc) pe start ≠ Fail
   ⇒
   semantics ffi0 (fromAList prog') (full_co c co) cc pe aw start' =
   semantics ffi0 (fromAList prog) co (full_cc c cc) pe start -/
theorem compile_semantics {κ φ : Type} start c prog start' prog' inlines bvi_inlines n1 n2 n3
    (co : bvlSem.CO (pipeline_state κ))
    (cc : κ → List (Nat × Nat × bvi.exp × metadata) → Option (mlstring.mlstring × List HOL.word64 × κ))
    (ffi0 : ffi.ffi_state φ) pe aw :
    bvl_to_bvi.compile start c prog = (start',prog',inlines,bvi_inlines,n1,n2,n3) ∧
    (co 0).1.1 = inlines ∧ (co 0).1.2.1 = n1 ∧ (co 0).1.2.2.1 = n2 ∧
    (co 0).1.2.2.2.1 = n3 ∧ (co 0).1.2.2.2.2.1 = bvi_inlines ∧
    (∀ n, HOL.ALL_DISTINCT ((co n).2.map Prod.fst) ∧
      backend_common.bvl_num_stubs ≤ (co n).1.2.2.1 ∧ in_ns 2 (co n).1.2.2.1 ∧
      backend_common.bvl_num_stubs ≤ (co n).1.2.2.2.1 ∧ in_ns 3 (co n).1.2.2.2.1) ∧
    HOL.ALL_DISTINCT (prog.map Prod.fst) →
    bvlSem.semantics ffi0 (sptree.fromAList prog) co (full_cc c cc) pe start ≠ .Fail →
    bviSem.semantics ffi0 (sptree.fromAList prog') (full_co c co) cc pe aw start' =
    bvlSem.semantics ffi0 (sptree.fromAList prog) co (full_cc c cc) pe start := by
  rintro ⟨h, hi, hn1, hn2, hn3, hbi, hco, hd⟩ hF
  obtain ⟨p1, c1, c2, c3, h1, h2, h3, h4, h5⟩ := _root_.Aux.M11PartF.compile_split h
  have hdn := (_root_.Aux.ALL_DISTINCT_iff _).1 hd
  have e1 : p1.map Prod.fst = prog.map Prod.fst := by
    have := _root_.Aux.M11PartF.bvl_inline_fst c.inline_size_limit c.split_main_at_seq c.exp_cut HOL.LN prog
    rwa [show bvl_inline.compile_inc _ _ _ _ prog = (inlines, p1) from h1] at this
  -- the oracles and compilers between the passes
  let tr := bvi_tailrec.compile_prog c.do_tailrec
  let tm := bvi_tmc.compile_prog c.do_tmc
  let inl := bvl_inline.compile_inc (α := metadata) c.inline_size_limit c.split_main_at_seq c.exp_cut
  let co1 := backendProps.state_co inl co
  let co2 := backendProps.state_co bvl_to_bvi.compile_inc co1
  let co3 := backendProps.state_co tr co2
  let co4 := backendProps.state_co tm co3
  let cc4 := backendProps.state_cc bvi_inline.compile_inc cc
  let cc3 := backendProps.state_cc tm cc4
  let cc2 := backendProps.state_cc tr cc3
  let cc1 := backendProps.state_cc bvl_to_bvi.compile_inc cc2
  have hco1 : ∀ k, (_root_.Aux.M11PartF.fsts (co1 k).2).Nodup := fun k =>
    (_root_.Aux.M11PartF.bvl_inline_fst c.inline_size_limit c.split_main_at_seq c.exp_cut
      (co k).1.1 (co k).2) ▸ (_root_.Aux.ALL_DISTINCT_iff _).1 (hco k).1
  have hns2 : ∀ k, (co k).1.2.2.1 % 4 = 2 := fun k => (hco k).2.2.1
  have hns3 : ∀ k, (co k).1.2.2.2.1 % 4 = 3 := fun k => (hco k).2.2.2.2
  have hstep := fun k => _root_.Aux.M11PartF.inc_tailrec (b := c.do_tailrec) (n1 := (co k).1.2.1)
    (n2 := (co k).1.2.2.1) (ps := (co1 k).2) rfl rfl (hco1 k) (hns2 k)
  -- pass 1
  have s1 : bvlSem.semantics ffi0 (sptree.fromAList p1) co1 cc1 pe start =
      bvlSem.semantics ffi0 (sptree.fromAList prog) co (full_cc c cc) pe start :=
    bvl_inlineProof.compile_prog_semantics c.inline_size_limit c.split_main_at_seq c.exp_cut prog inlines p1
      co cc1 ffi0 pe start ⟨h1, hi, hd⟩ hF
  -- pass 2
  have hok : ∀ k, HOL.EVERY (fun p => bvl_handleProof.handle_ok [p.2.2.1]) (co1 k).2 := by
    intro k
    have := (bvl_handleProof.handle_ok_EVERY _).1
      (bvl_inlineProof.handle_ok_optimise c.split_main_at_seq c.exp_cut
        (bvl_inline.tick_compile_prog c.inline_size_limit (co k).1.1 (co k).2).2)
    rw [_root_.Aux.EVERY_iff] at *
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact this _ (List.mem_map.2 ⟨q, hq, rfl⟩)
  have s2 := compile_prog_semantics start 0 p1 start' c1 n1 ffi0 co1 cc2 pe aw
    ⟨h2, e1.symm ▸ hd, bvl_inlineProof.compile_prog_handle_ok _ _ _ _ _ _ h1, hok, Nat.le_of_eq hn1.symm, s1 ▸ hF⟩
  have hF2 := s2.trans s1 ▸ hF
  -- pass 3
  have m1 := _root_.Aux.M11PartF.prog_mem h2
  have d1 := _root_.Aux.M11PartF.prog_nodup h2 (show (p1.map Prod.fst).Nodup from e1.symm ▸ hdn)
  have w3 := _root_.Aux.M11PartF.tailrec_W h3
  have w4 := _root_.Aux.M11PartF.tmc_W h4
  have e80 : backend_common.bvl_num_stubs = 80 := rfl
  have l3 := w3.le
  have l4 := w4.le
  rw [e80] at w3 w4 l3 l4
  have m2 : ∀ v ∈ _root_.Aux.M11PartF.fsts c2, 68 ≤ v ∧ v ≠ 75 ∧ (v < 80 ∨ v % 4 < 3) := by
    intro v hv
    rcases w3.mem v hv with h | ⟨j, h, _⟩
    · have := m1 v h; omega
    · omega
  have d2 := w3.nodup d1 fun v hv j => by have := m1 v hv; omega
  have a3 : bvi_tailrecProof.input_condition (backend_common.bvl_num_stubs + 2) c1 := by
    refine ⟨?_, (_root_.Aux.ALL_DISTINCT_iff _).2 d1, ?_, by rw [e80]; omega, rfl⟩
    · rw [_root_.Aux.EVERY_iff]
      intro p hp k hk
      have := m1 p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
      have hk : 82 + 4 * k = p.1 := hk
      omega
    · rw [_root_.Aux.EVERY_iff, _root_.Aux.FILTER_eq]
      intro p hp hk
      have h80 : 80 ≤ p.1 := show backend_common.bvl_num_stubs ≤ p.1 by
        simpa using (List.mem_filter.1 hp).2
      have := m1 p.1 (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
      have hk : p.1 % 4 = 2 := hk
      omega
  have b3 : ∀ k n (cfg : Nat × HOL.num_map (Nat × bvi.exp) × κ) (q : List (Nat × Nat × bvi.exp × metadata)),
      co2 k = ((n, cfg), q) → bvi_tailrecProof.input_condition n q := by
    intro k n cfg q hk
    have hq : q = (co2 k).2 := by rw [hk]
    have hn : n = (co k).1.2.2.1 := (congrArg (fun x => x.1.1) hk).symm
    subst hq hn
    have i := _root_.Aux.M11PartF.inc_mem (n := (co k).1.2.1) (ps := (co1 k).2) rfl
    have hns := hns2 k
    refine ⟨?_, (_root_.Aux.ALL_DISTINCT_iff _).2 (_root_.Aux.M11PartF.inc_nodup (n := (co k).1.2.1) rfl (hco1 k)),
      ?_, (hco k).2.1, hns⟩
    · rw [_root_.Aux.EVERY_iff]
      intro p hp j hj
      have := i p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
      have hj : (co k).1.2.2.1 + 4 * j = p.1 := hj
      omega
    · rw [_root_.Aux.EVERY_iff, _root_.Aux.FILTER_eq]
      intro p hp hk
      have := i p.1 (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
      have hk : p.1 % 4 = 2 := hk
      omega
  have o3 : ∀ k, k ∈ c2.map Prod.fst ∧ k % backend_common.bvl_to_bvi_namespaces = 2 → k < (co2 0).1.1 := by
    rintro k ⟨hk, h⟩
    have h : k % 4 = 2 := h
    show k < (co 0).1.2.2.1
    rw [hn2]
    rcases w3.mem k hk with hk | ⟨j, _, h⟩
    · have := m1 k hk; omega
    · exact h
  have s3 := bvi_tailrecProof.compile_prog_semantics c.do_tailrec (backend_common.bvl_num_stubs + 2) c1 c2
    co2 cc3 ffi0 pe aw start' ⟨a3, b3, o3, by rw [h3], hF2⟩
  have hF3 := s3 ▸ hF2
  -- pass 4
  have a4 : bvi_tmcProof.input_condition (backend_common.bvl_num_stubs + 3) c2 := by
    have hnm := bvi_tailrec_compile_prog_no_mutcons _ _ _ _ _ ⟨h3, compile_prog_no_mutcons _ _ _ _ _ _ h2⟩
    refine ⟨?_, hnm, (_root_.Aux.ALL_DISTINCT_iff _).2 d2, ?_, by rw [e80]; omega, rfl⟩
    · rw [_root_.Aux.EVERY_iff]
      intro p hp k hk
      have := m2 p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
      have hk : 83 + 4 * k = p.1 := hk
      omega
    · rw [_root_.Aux.EVERY_iff, _root_.Aux.FILTER_eq]
      intro p hp hk
      have h80 : 80 ≤ p.1 := show backend_common.bvl_num_stubs ≤ p.1 by
        simpa using (List.mem_filter.1 hp).2
      have := m2 p.1 (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
      have hk : p.1 % 4 = 3 := hk
      omega
  have b4 : ∀ k n (cfg : HOL.num_map (Nat × bvi.exp) × κ) (q : List (Nat × Nat × bvi.exp × metadata)),
      co3 k = ((n, cfg), q) → bvi_tmcProof.input_condition n q := by
    intro k n cfg q hk
    have hq : q = (co3 k).2 := by rw [hk]
    have hn : n = (co k).1.2.2.2.1 := (congrArg (fun x => x.1.1) hk).symm
    subst hq hn
    obtain ⟨i1, i2, i3⟩ := hstep k
    have hns := hns3 k
    have hnm := bvi_tailrec_compile_prog_no_mutcons c.do_tailrec (co k).1.2.2.1 _ _ _
      ⟨rfl, compile_inc_no_mutcons (co k).1.2.1 (co1 k).2 _ _ rfl⟩
    refine ⟨?_, hnm, (_root_.Aux.ALL_DISTINCT_iff _).2 i1, ?_, (hco k).2.2.2.1, hns⟩
    · rw [_root_.Aux.EVERY_iff]
      intro p hp j hj
      have := i2 p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
      have hj : (co k).1.2.2.2.1 + 4 * j = p.1 := hj
      omega
    · rw [_root_.Aux.EVERY_iff, _root_.Aux.FILTER_eq]
      intro p hp hk
      have := i2 p.1 (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
      have hk : p.1 % 4 = 3 := hk
      omega
  have o4 : ∀ k, k ∈ c3.map Prod.fst ∧ bvi_tmcProof.in_ns_3 k → k < (co3 0).1.1 := by
    rintro k ⟨hk, h⟩
    have h : k % 4 = 3 := h
    show k < (co 0).1.2.2.2.1
    rw [hn3]
    rcases w4.mem k hk with hk | ⟨j, _, h⟩
    · have := m2 k hk; omega
    · exact h
  have s4 := bvi_tmcProof.compile_prog_semantics c.do_tmc (backend_common.bvl_num_stubs + 3) c2 c3
    co3 cc4 pe aw start' ffi0 ⟨a4, b4, o4, by rw [h4], hF3⟩
  have hF4 := s4 ▸ hF3
  -- pass 5
  have d3 : HOL.ALL_DISTINCT (c3.map Prod.fst) :=
    (_root_.Aux.ALL_DISTINCT_iff _).2 (w4.nodup d2 fun v hv j => by have := m2 v hv; omega)
  have s5 := bvi_inlineProof.compile_prog_semantics (α := Nat) (β := Nat) c3 bvi_inlines prog' co4 ffi0 cc pe aw start'
    ⟨h5, hbi, d3⟩ hF4
  exact s5.trans (s4.symm.trans (s3.symm.trans (s2.trans s1)))

/- HOL4: bvl_to_bvi$compile n0 c p2 = (k,p3,l,bl,n1,n2,n3) /\
   ALL_DISTINCT (MAP FST p2) /\
   c.next_name2 = bvl_num_stubs + 2 + n02 * nss
   ==>
   EVERY (λn. data_num_stubs ≤ n) (MAP FST p3) /\
   ALL_DISTINCT (MAP FST p3) -/
theorem compile_distinct_names n0 c p2 k p3 l bl n1 n2 n3 n02 :
    bvl_to_bvi.compile n0 c p2 = (k,p3,l,bl,n1,n2,n3) ∧ HOL.ALL_DISTINCT (p2.map Prod.fst) ∧
    c.next_name2 = backend_common.bvl_num_stubs+2+n02*backend_common.bvl_to_bvi_namespaces →
    HOL.EVERY (fun n => backend_common.data_num_stubs ≤ n) (p3.map Prod.fst) ∧ HOL.ALL_DISTINCT (p3.map Prod.fst) := by
  rintro ⟨h, hd, _⟩
  rw [_root_.Aux.EVERY_iff, _root_.Aux.ALL_DISTINCT_iff]
  exact _root_.Aux.M11PartF.compile_locs h ((_root_.Aux.ALL_DISTINCT_iff _).1 hd)

/- HOL4: ALL_DISTINCT (MAP FST (SND (co n))) ∧
   (FST (SND (SND (FST (co n)))) MOD bvl_to_bvi_namespaces = 2) ∧
   (FST (SND (SND (SND (FST (co n))))) MOD bvl_to_bvi_namespaces = 3)
  ⇒
   ALL_DISTINCT (MAP FST (SND (full_co c co n))) -/
theorem ALL_DISTINCT_MAP_FST_SND_full_co {α ι : Type} c
    (co : ι → pipeline_state α × bvlSem.Prog) n :
    HOL.ALL_DISTINCT ((co n).2.map Prod.fst) ∧ (co n).1.2.2.1 % backend_common.bvl_to_bvi_namespaces = 2 ∧
    (co n).1.2.2.2.1 % backend_common.bvl_to_bvi_namespaces = 3 →
    HOL.ALL_DISTINCT ((full_co c co n).2.map Prod.fst) := by
  rintro ⟨hd, h2, h3⟩
  rw [_root_.Aux.ALL_DISTINCT_iff] at *
  have e1 := _root_.Aux.M11PartF.bvl_inline_fst c.inline_size_limit c.split_main_at_seq c.exp_cut
    (co n).1.1 (co n).2
  have hd1 : (_root_.Aux.M11PartF.fsts (co n).2).Nodup := hd
  rw [← e1] at hd1
  have hr := _root_.Aux.M11PartF.inc_tailrec (b := c.do_tailrec) (n1 := (co n).1.2.1)
    (n2 := (co n).1.2.2.1) rfl rfl hd1 h2
  have w := _root_.Aux.M11PartF.tmc_W (b := c.do_tmc) (n := (co n).1.2.2.2.1)
    (xs := (bvi_tailrec.compile_prog c.do_tailrec (co n).1.2.2.1
      (bvl_to_bvi.compile_inc (co n).1.2.1 (bvl_inline.compile_inc c.inline_size_limit
        c.split_main_at_seq c.exp_cut (co n).1.1 (co n).2).2).2).2) rfl
  have h3' : (co n).1.2.2.2.1 % 4 = 3 := h3
  have hn := w.nodup hr.1 fun v hv j => by have := hr.2.1 v hv; omega
  have e5 := _root_.Aux.M11PartF.bvi_inline_fst (co n).1.2.2.2.2.1
    (bvi_tmc.compile_prog c.do_tmc (co n).1.2.2.2.1 (bvi_tailrec.compile_prog c.do_tailrec (co n).1.2.2.1
      (bvl_to_bvi.compile_inc (co n).1.2.1 (bvl_inline.compile_inc c.inline_size_limit
        c.split_main_at_seq c.exp_cut (co n).1.1 (co n).2).2).2).2).2
  exact (congrArg List.Nodup e5).mpr hn

/- HOL4: destLet x = (y,z) ⇒
    BIGUNION (set (MAP get_code_labels y)) ∪ get_code_labels z ⊆ get_code_labels x -/
theorem destLet_code_labels x y z :
    bvl_to_bvi.destLet x = (y,z) →
    HOL.SUBSET (HOL.UNION (HOL.BIGUNION (HOL.LIST_TO_SET (y.map bvlProps.get_code_labels)))
      (bvlProps.get_code_labels z)) (bvlProps.get_code_labels x) := by
  intro h v hv
  apply _root_.Aux.M11PartF.destLet_labels
  rw [h]
  exact Or.imp_left (_root_.Aux.M11PartF.bigU _ _ _).1 hv

/- HOL4: ∀i. get_code_labels (compile_int i) = {} -/
theorem compile_int_code_labels : ∀ i,
    bviProps.get_code_labels (bvl_to_bvi.compile_int i) = HOL.EMPTY := by
  intro i
  unfold bvl_to_bvi.compile_int
  split <;> funext x <;> simp [bviProps.get_code_labels, bviProps.get_code_labels_list,
    closLang.assign_get_code_label, HOL.UNION, HOL.EMPTY]

/- HOL4: get_code_labels (compile_op op c) ⊆
    BIGUNION (set (MAP get_code_labels c)) ∪
    IMAGE (λn. bvl_num_stubs + n * bvl_to_bvi_namespaces) (closLang$assign_get_code_label op) ∪
    set (MAP FST (bvl_to_bvi$stubs x y)) -/
theorem compile_op_code_labels op c x y :
    HOL.SUBSET (bviProps.get_code_labels (bvl_to_bvi.compile_op op c))
      (HOL.UNION (HOL.UNION (HOL.BIGUNION (HOL.LIST_TO_SET (c.map bviProps.get_code_labels)))
        (HOL.IMAGE (fun n => bvl_num_stubs+n*bvl_to_bvi_namespaces) (closLang.assign_get_code_label op)))
        (HOL.LIST_TO_SET ((bvl_to_bvi.stubs x y).map Prod.fst))) := by
  intro v hv
  rcases _root_.Aux.M11PartF.LI_compile_op hv with h | ⟨k, hk, h⟩ | h
  · exact .inl (.inl ((_root_.Aux.M11PartF.bigU _ _ _).2 h))
  · exact .inl (.inr (_root_.Aux.M11PartF.image_nm hk h))
  · exact .inr ((_root_.Aux.M11PartF.mem_stubs _ _ _).2 h)

/- HOL4: ∀n xs ys aux m.
    bvl_to_bvi$compile_exps n xs = (ys,aux,m) ⇒
     BIGUNION (set (MAP get_code_labels ys)) ∪
     BIGUNION (set (MAP (get_code_labels o SND o SND) (append aux)))
     ⊆
     IMAGE (λk. bvl_num_stubs + (k * bvl_to_bvi_namespaces)) (BIGUNION (set (MAP get_code_labels xs))) ∪
     { bvl_num_stubs + (k * bvl_to_bvi_namespaces + 1) | k | n ≤ k ∧ k < m } ∪
     set (MAP FST (bvl_to_bvi$stubs x y)) -/
theorem compile_exps_get_code_labels x y : ∀ n xs ys aux m,
    bvl_to_bvi.compile_exps n xs = (ys,aux,m) →
    HOL.SUBSET
      (HOL.UNION (HOL.BIGUNION (HOL.LIST_TO_SET (ys.map bviProps.get_code_labels)))
        (HOL.BIGUNION (HOL.LIST_TO_SET ((misc.append aux).map (fun p => bviProps.get_code_labels p.2.2)))))
      (HOL.UNION
        (HOL.UNION (HOL.IMAGE (fun k => bvl_num_stubs+k*bvl_to_bvi_namespaces)
          (HOL.BIGUNION (HOL.LIST_TO_SET (xs.map bvlProps.get_code_labels))))
          (fun v => ∃ k, bvl_num_stubs+(k*bvl_to_bvi_namespaces+1) = v ∧ n ≤ k ∧ k < m))
        (HOL.LIST_TO_SET ((bvl_to_bvi.stubs x y).map Prod.fst))) := by
  intro n xs ys aux m h v hv
  have hv' := Or.imp (_root_.Aux.M11PartF.bigU _ _ _).1 (_root_.Aux.M11PartF.bigU _ _ _).1 hv
  rcases (_root_.Aux.M11PartF.compile_exps_rel h).lab v hv' with ⟨k, hk, h⟩ | ⟨k, h, h1⟩ | h
  · exact .inl (.inl (_root_.Aux.M11PartF.image_nm ((_root_.Aux.M11PartF.bigU _ _ _).2 hk) h))
  · refine .inl (.inr ⟨k, ?_, h1⟩)
    rw [h, ← _root_.Aux.M11PartF.nm_comm]; rfl
  · exact .inr ((_root_.Aux.M11PartF.mem_stubs _ _ _).2 h)

/- HOL4: ∀n es c aux n1. compile_exps n es = (c,aux,n1) ⇒
    { bvl_num_stubs + (k * bvl_to_bvi_namespaces + 1) | k | n ≤ k ∧ k < n1 } ⊆ set (MAP FST (append aux)) -/
theorem compile_exps_aux_contains : ∀ n es c aux n1,
    bvl_to_bvi.compile_exps n es = (c,aux,n1) →
    HOL.SUBSET (fun v => ∃ k, bvl_num_stubs+(k*bvl_to_bvi_namespaces+1) = v ∧ n ≤ k ∧ k < n1)
      (HOL.LIST_TO_SET ((misc.append aux).map Prod.fst)) := by
  rintro n es c aux n1 h v ⟨k, hk, h1⟩
  show v ∈ (misc.append aux).map Prod.fst
  rw [(_root_.Aux.M11PartF.compile_exps_rel h).names, _root_.Aux.M11PartF.mem_names]
  refine ⟨k, ?_, h1⟩
  rw [← hk, ← _root_.Aux.M11PartF.nm_comm]; rfl

/- HOL4: ∀n p code m. compile_single n p = (code, m) ⇒
      BIGUNION (set (MAP (get_code_labels o FST o SND o SND) (append code))) ⊆
      IMAGE (λk. bvl_num_stubs + k * bvl_to_bvi_namespaces) (get_code_labels (FST(SND(SND p)))) ∪
      set (MAP FST (append code)) ∪
      set (MAP FST (bvl_to_bvi$stubs x y)) -/
theorem compile_single_get_code_labels {α : Type} x y :
    ∀ n (p : Nat × Nat × bvl.exp × α) code m,
    bvl_to_bvi.compile_single n p = (code,m) →
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET ((misc.append code).map (fun p => bviProps.get_code_labels p.2.2.1))))
      (HOL.UNION
        (HOL.UNION (HOL.IMAGE (fun k => bvl_num_stubs+k*bvl_to_bvi_namespaces) (bvlProps.get_code_labels p.2.2.1))
          (HOL.LIST_TO_SET ((misc.append code).map Prod.fst)))
        (HOL.LIST_TO_SET ((bvl_to_bvi.stubs x y).map Prod.fst))) := by
  rintro n ⟨name, arity, e, md⟩ code m h v hv
  obtain ⟨c, l, hc, he⟩ := _root_.Aux.M11PartF.compile_single_rel h
  obtain ⟨p, hp, hv⟩ := (_root_.Aux.M11PartF.bigU _ _ _).1 hv
  rw [he] at hp
  rcases _root_.Aux.M11PartF.single_lab hc p hp v hv with ⟨k, hk, h⟩ | ⟨k, h, h1⟩ | h
  · exact .inl (.inl (_root_.Aux.M11PartF.image_nm hk h))
  · refine .inl (.inr ?_)
    show v ∈ (misc.append code).map Prod.fst
    rw [he, List.map_cons, _root_.Aux.M11PartF.add_metadata_fst, hc.names]
    exact List.mem_cons_of_mem _ (_root_.Aux.M11PartF.mem_names.2 ⟨k, h.symm, h1⟩)
  · exact .inr ((_root_.Aux.M11PartF.mem_stubs _ _ _).2 h)

/- HOL4: ∀n p code m. compile_list n p = (code,m) ⇒
     n ≤ m ∧
     BIGUNION (set (MAP (get_code_labels o FST o SND o SND) (append code))) ⊆
     set (MAP FST (append code)) ∪
     IMAGE (λk. bvl_num_stubs + k * bvl_to_bvi_namespaces)
       (BIGUNION (set (MAP (get_code_labels o FST o SND o SND) p))) ∪
     set (MAP FST (bvl_to_bvi$stubs x y)) -/
theorem compile_list_get_code_labels {α : Type} x y :
    ∀ n (p : List (Nat × Nat × bvl.exp × α)) code m,
    bvl_to_bvi.compile_list n p = (code,m) →
    n ≤ m ∧
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET ((misc.append code).map (fun p => bviProps.get_code_labels p.2.2.1))))
      (HOL.UNION
        (HOL.UNION (HOL.LIST_TO_SET ((misc.append code).map Prod.fst))
          (HOL.IMAGE (fun k => bvl_num_stubs+k*bvl_to_bvi_namespaces)
            (HOL.BIGUNION (HOL.LIST_TO_SET (p.map (fun p => bvlProps.get_code_labels p.2.2.1))))))
        (HOL.LIST_TO_SET ((bvl_to_bvi.stubs x y).map Prod.fst))) := by
  intro n p code m h
  have r := _root_.Aux.M11PartF.compile_list_rel h
  refine ⟨r.le, ?_⟩
  intro v hv
  obtain ⟨q, hq, hv⟩ := (_root_.Aux.M11PartF.bigU _ _ _).1 hv
  rcases r.lab q hq v hv with ⟨k, hk, h⟩ | ⟨k, h, h1⟩ | h
  · exact .inl (.inr (_root_.Aux.M11PartF.image_nm ((_root_.Aux.M11PartF.bigU _ _ _).2 hk) h))
  · exact .inl (.inl ((r.names v).2 (.inr ⟨k, h, h1⟩)))
  · exact .inr ((_root_.Aux.M11PartF.mem_stubs _ _ _).2 h)

/- HOL4: ∀s n p t q m.
   bvl_to_bvi$compile_prog s n p = (t,q,m) ⇒
   BIGUNION (set (MAP (get_code_labels o FST o SND o SND) q)) ⊆
     bvl_num_stubs + s * bvl_to_bvi_namespaces INSERT
     set (MAP FST q) ∪
     IMAGE (λk. bvl_num_stubs + (k * bvl_to_bvi_namespaces)) (BIGUNION (set (MAP (get_code_labels o FST o SND o SND) p))) -/
theorem compile_prog_get_code_labels : ∀ s n p t q m,
    bvl_to_bvi.compile_prog s n p = (t,q,m) →
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (q.map (fun p => bviProps.get_code_labels p.2.2.1))))
      (HOL.INSERT (bvl_num_stubs+s*bvl_to_bvi_namespaces)
        (HOL.UNION (HOL.LIST_TO_SET (q.map Prod.fst))
          (HOL.IMAGE (fun k => bvl_num_stubs+k*bvl_to_bvi_namespaces)
            (HOL.BIGUNION (HOL.LIST_TO_SET (p.map (fun p => bvlProps.get_code_labels p.2.2.1))))))) := by
  intro s n p t q m h v hv
  obtain ⟨g, code, rfl, r⟩ := _root_.Aux.M11PartF.compile_prog_split h
  obtain ⟨q, hq, hv⟩ := (_root_.Aux.M11PartF.bigU _ _ _).1 hv
  have hstub : 68 ≤ v ∧ v ≤ 74 →
      v ∈ (bvl_to_bvi.stubs (_root_.Aux.M11PartF.nm s) g ++ code).map Prod.fst := by
    intro h
    rw [List.map_append]
    exact List.mem_append_left _ ((_root_.Aux.M11PartF.mem_stubs _ _ _).2 h)
  rcases List.mem_append.1 hq with hq | hq
  · rcases _root_.Aux.M11PartF.LI_stubs _ _ q hq v hv with h | h
    · exact .inl (h.trans (_root_.Aux.M11PartF.nm_comm s).symm)
    · exact .inr (.inl (hstub h))
  · rcases r.lab q hq v hv with ⟨k, hk, h⟩ | ⟨k, h, h1⟩ | h
    · exact .inr (.inr (_root_.Aux.M11PartF.image_nm ((_root_.Aux.M11PartF.bigU _ _ _).2 hk) h))
    · refine .inr (.inl ?_)
      show v ∈ (bvl_to_bvi.stubs (_root_.Aux.M11PartF.nm s) g ++ code).map Prod.fst
      rw [List.map_append]
      exact List.mem_append_right _ ((r.names v).2 (.inr ⟨k, h, h1⟩))
    · exact .inr (.inl (hstub h))

/- HOL4: ∀start c prog loc code inlines bvi_inlines n1 n2 n3.
   bvl_to_bvi$compile start c prog =
     (loc,code,inlines,bvi_inlines,n1,n2,n3) ⇒
   BIGUNION (set (MAP (get_code_labels o FST o SND o SND) code)) ⊆
     num_stubs + start * nss INSERT
     set (MAP FST code) ∪
     IMAGE (λk. num_stubs + (k * nss))
       (BIGUNION (set (MAP (get_code_labels o FST o SND o SND) prog))) ∪
     { num_stubs + 2 + k * nss | k | num_stubs + 2 + k * nss < n2 } ∪
     { num_stubs + 3 + k * nss | k | num_stubs + 3 + k * nss < n3 } -/
theorem compile_get_code_labels : ∀ start c prog loc code inlines bvi_inlines n1 n2 n3,
    bvl_to_bvi.compile start c prog = (loc,code,inlines,bvi_inlines,n1,n2,n3) →
    HOL.SUBSET (HOL.BIGUNION (HOL.LIST_TO_SET (code.map (fun p => bviProps.get_code_labels p.2.2.1))))
      (HOL.UNION
        (HOL.UNION
          (HOL.INSERT (bvl_num_stubs+start*bvl_to_bvi_namespaces)
            (HOL.UNION (HOL.LIST_TO_SET (code.map Prod.fst))
              (HOL.IMAGE (fun k => bvl_num_stubs+k*bvl_to_bvi_namespaces)
                (HOL.BIGUNION (HOL.LIST_TO_SET (prog.map (fun p => bvlProps.get_code_labels p.2.2.1)))))))
          (fun v => ∃ k, bvl_num_stubs+2+k*bvl_to_bvi_namespaces = v ∧ bvl_num_stubs+2+k*bvl_to_bvi_namespaces < n2))
        (fun v => ∃ k, bvl_num_stubs+3+k*bvl_to_bvi_namespaces = v ∧ bvl_num_stubs+3+k*bvl_to_bvi_namespaces < n3)) := by
  intro start c prog loc code inlines bvi_inlines n1 n2 n3 h
  obtain ⟨p1, c1, c2, c3, h1, h2, h3, h4, h5⟩ := _root_.Aux.M11PartF.compile_split h
  have e5 : c3.map Prod.fst = code.map Prod.fst := by
    have := _root_.Aux.M11PartF.bvi_inline_fst HOL.LN c3
    rw [show bvi_inline.compile_inc _ c3 = (bvi_inlines, code) from h5] at this
    exact this.symm
  intro v hv
  have hv := bvi_inlineProof.compile_prog_code_labels _ _ _ h5 v hv
  refine bvi_tmcProof.compile_prog_good_code_labels _ _ _ _ _ _ ⟨h4, ?_, ?_⟩ v hv
  · refine bvi_tailrecProof.compile_prog_good_code_labels _ _ _ _ _ ⟨h3, ?_, ?_⟩
    · intro v hv
      rcases compile_prog_get_code_labels _ _ _ _ _ _ h2 v hv with h | h | h
      · exact .inl (.inl (.inl h))
      · refine .inl (.inl (.inr (.inl ?_)))
        show v ∈ code.map Prod.fst
        rw [← e5]
        exact (_root_.Aux.M11PartF.tmc_W h4).keep v ((_root_.Aux.M11PartF.tailrec_W h3).keep v h)
      · refine .inl (.inl (.inr (.inr ?_)))
        obtain ⟨k, hk, h⟩ := h
        exact ⟨k, hk, bvl_inlineProof.compile_prog_get_code_labels _ _ _ _ _ _ h1 k h⟩
    · rintro v ⟨k, hk, h⟩
      exact .inl (.inr ⟨k, hk.symm, hk ▸ h⟩)
  · rintro v ⟨k, hk, h⟩
    exact .inr ⟨k, hk.symm, hk ▸ h⟩

/- HOL4: ∀n p code m. compile_list n p = (code,m) ⇒
     n ≤ m ∧
     set (MAP FST (append code)) =
     IMAGE (λk. bvl_num_stubs + k * bvl_to_bvi_namespaces) (set (MAP FST p)) ∪
     { bvl_num_stubs + k * bvl_to_bvi_namespaces + 1 | k | n ≤ k ∧ k < m } -/
theorem compile_list_code_labels_domain {α : Type} :
    ∀ n (p : List (Nat × Nat × bvl.exp × α)) code m,
    bvl_to_bvi.compile_list n p = (code,m) →
    n ≤ m ∧ HOL.LIST_TO_SET ((misc.append code).map Prod.fst) =
      HOL.UNION (HOL.IMAGE (fun k => bvl_num_stubs+k*bvl_to_bvi_namespaces) (HOL.LIST_TO_SET (p.map Prod.fst)))
        (fun v => ∃ k, bvl_num_stubs+k*bvl_to_bvi_namespaces+1 = v ∧ n ≤ k ∧ k < m) := by
  intro n p code m h
  have r := _root_.Aux.M11PartF.compile_list_rel h
  refine ⟨r.le, _root_.Aux.set_ext fun v => (r.names v).trans (or_congr ?_ ?_)⟩
  · exact _root_.Aux.M11PartF.image_nm_iff.symm
  · simp only [_root_.Aux.M11PartF.nm_comm]
    exact exists_congr fun k => and_congr_left' eq_comm

/- HOL4: ∀s n p t q m.
   bvl_to_bvi$compile_prog s n p = (t,q,m) ⇒
   set (MAP FST q) =
     IMAGE (λk. bvl_num_stubs + k * bvl_to_bvi_namespaces) (set (MAP FST p)) ∪
     { bvl_num_stubs + k * bvl_to_bvi_namespaces + 1 | k | n ≤ k ∧ k < m } ∪
     set (MAP FST (bvl_to_bvi$stubs x y)) -/
theorem compile_prog_code_labels_domain x y : ∀ s n p t q m,
    bvl_to_bvi.compile_prog s n p = (t,q,m) →
    HOL.LIST_TO_SET (q.map Prod.fst) =
      HOL.UNION
        (HOL.UNION (HOL.IMAGE (fun k => bvl_num_stubs+k*bvl_to_bvi_namespaces) (HOL.LIST_TO_SET (p.map Prod.fst)))
          (fun v => ∃ k, bvl_num_stubs+k*bvl_to_bvi_namespaces+1 = v ∧ n ≤ k ∧ k < m))
        (HOL.LIST_TO_SET ((bvl_to_bvi.stubs x y).map Prod.fst)) := by
  intro s n p t q m h
  obtain ⟨g, code, rfl, r⟩ := _root_.Aux.M11PartF.compile_prog_split h
  refine _root_.Aux.set_ext fun v => ?_
  have h1 : v ∈ (bvl_to_bvi.stubs (_root_.Aux.M11PartF.nm s) g ++ code).map Prod.fst ↔
      v ∈ code.map Prod.fst ∨ v ∈ (bvl_to_bvi.stubs x y).map Prod.fst := by
    rw [List.map_append, List.mem_append, or_comm, _root_.Aux.M11PartF.stubs_fst, _root_.Aux.M11PartF.stubs_fst]
  refine h1.trans (or_congr ((r.names v).trans (or_congr ?_ ?_)) Iff.rfl)
  · exact _root_.Aux.M11PartF.image_nm_iff.symm
  · simp only [_root_.Aux.M11PartF.nm_comm]
    exact exists_congr fun k => and_congr_left' eq_comm

end bvl_to_bviProof
