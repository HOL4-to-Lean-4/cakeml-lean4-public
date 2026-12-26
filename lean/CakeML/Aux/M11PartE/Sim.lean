import CakeML.Aux.M11PartE.Inr
import CakeML.Aux.M11PartE.Fill
import CakeML.Aux.M11PartE.Finalise
import CakeML.Aux.M11PartE.Refs
import CakeML.Aux.M11PartE.Extract
import CakeML.Aux.M11PartE.Sizes
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Compiler.Backend.BackendCommon

/-! The simulation relations of the call-block transformation, parametric in the relations on
values, references, expressions and mutable blocks.  The proof file instantiates `Rels`. -/

open Classical HOL bvi_tmc backend_common
open semanticPrimitives (Rval Rerr Rraise Rabort Rtype_error Rtimeout_error Rffi_error)
open semanticPrimitivesProps (result_rel exc_rel)
noncomputable section
namespace Aux.M11PartE

abbrev Rf := fmap Nat (bvlSem.ref bvlSem.v)
abbrev Fm := fmap Nat Nat
abbrev Cd := num_map (Nat × bvi.exp × metadata)

structure Rels where
  V : Fm → bvlSem.v → bvlSem.v → Prop
  R : Fm → bvlSem.ref bvlSem.v → bvlSem.ref bvlSem.v → Prop
  N : bvi.exp → Prop
  M : Fm → Rf → Rf → bvlSem.v → bvlSem.v → Prop

variable (X : Rels)

def EnvRel (opt : Prop) (f : Fm) (env1 env2 : List bvlSem.v) : Prop :=
  ∃ xs ys, env2 = xs ++ ys ∧ LIST_REL (X.V f) env1 xs ∧
    (opt → ys.length = 2 ∧ ∃ hole_ptr hole_idx, EL 0 ys = .RefPtr False hole_ptr ∧
      EL 1 ys = .Number hole_idx ∧ small_enough_int hole_idx)

def CodeRel (c1 c2 : Cd) : Prop :=
  ∀ loc arity exp md, sptree.lookup loc c1 = some (arity, exp, md) →
    X.N exp ∧ ∃ n, (bvi_tmc.compile_exp loc n arity exp = none → sptree.lookup loc c2 = some (arity, exp, md)) ∧
      ∀ wrap work, bvi_tmc.compile_exp loc n arity exp = some (wrap, work) →
        sptree.lookup loc c2 = some (arity, wrap, md) ∧ sptree.lookup n c2 = some (arity + 2, work, add_annotation .BVI_Worker md)

def InNs (n : Nat) : Prop := n % bvl_to_bvi_namespaces = 3

def NamespaceRel {α : Type} (c1 c2 : num_map α) : Prop :=
  (∀ n, n ∈ sptree.domain c2 ∧ bvl_num_stubs ≤ n →
    if InNs n then n ∉ sptree.domain c1 else n ∈ sptree.domain c1) ∧
  (∀ n, n ∈ sptree.domain c1 ∧ bvl_num_stubs ≤ n → ¬ InNs n) ∧
  (∀ n, n ∈ sptree.domain c2 ∧ n < bvl_num_stubs → n ∈ sptree.domain c1)

def InputCondition {α β : Type} (next : Nat) (prog : List (Nat × α × bvi.exp × β)) : Prop :=
  EVERY (fun x => ∀ k, next + bvl_to_bvi_namespaces * k ≠ x.1) prog ∧ EVERY (fun x => X.N x.2.2.1) prog ∧
  ALL_DISTINCT (prog.map Prod.fst) ∧
  EVERY (fun x => ¬ x.1 % bvl_to_bvi_namespaces = 3) (FILTER (fun x => bvl_num_stubs ≤ x.1) prog) ∧
  bvl_num_stubs ≤ next ∧ next % bvl_to_bvi_namespaces = 3

def StateRefRel (f : Fm) (s_refs t_refs : Rf) : Prop :=
  FDOM f = FDOM s_refs ∧ ∀ i v, FLOOKUP s_refs i = some v →
    ∃ j w, FLOOKUP f i = some j ∧ X.R f v w ∧ FLOOKUP t_refs j = some w

def StateRel {κ φ : Type} (f : Fm) (s : bviSem.state (Nat × κ) φ) (t : bviSem.state κ φ) : Prop :=
  StateRefRel X f s.refs t.refs ∧ t.clock = s.clock ∧ t.arch_width = s.arch_width ∧
  OPTREL (fun p p' => FLOOKUP f p = some p') s.global t.global ∧ t.ffi = s.ffi ∧
  t.compile_oracle = backendProps.state_co bvi_tmc.compile_each s.compile_oracle ∧
  s.compile = backendProps.state_cc bvi_tmc.compile_each t.compile ∧ CodeRel X s.code t.code ∧
  NamespaceRel s.code t.code ∧
  (∀ n, let p := s.compile_oracle n; InputCondition X p.1.1 p.2) ∧
  (∀ n, n ∈ sptree.domain t.code ∧ n % bvl_to_bvi_namespaces = 3 → n < (s.compile_oracle 0).1.1) ∧
  (∀ p1 p2 q, FLOOKUP f p1 = some q → FLOOKUP f p2 = some q → p1 = p2) ∧ t.ptr_eq_oracle = s.ptr_eq_oracle

def EorRel (f : Fm) : bviSem.exn_or_ret → bviSem.exn_or_ret → Prop
  | .Exn v1, .Exn v2 => X.V f v1 v2
  | .Ret vs1, .Ret vs2 => LIST_REL (X.V f) vs1 vs2
  | _, _ => False

def OptRes (f : Fm) : bviSem.bvi_result → bviSem.bvi_result → Prop
  | .Rval _, .Rval [.Block 0 []] => True
  | .Rerr e1, .Rerr e2 => exc_rel (EorRel X f) e1 e2
  | _, _ => False

def HoleVal (f : Fm) (env1 env2 : List bvlSem.v) (refs : Rf) (c : bvlSem.v) : Prop :=
  env2.length = env1.length + 2 ∧ ∃ hole_ptr tag finalised left right,
    EL env1.length env2 = .RefPtr False hole_ptr ∧ EL (env1.length + 1) env2 = .Number (Int.ofNat left.length) ∧
    small_enough_int (Int.ofNat left.length) ∧ ¬ hole_ptr ∈ FRANGE f ∧ FLOOKUP refs hole_ptr = some (.MutBlock tag finalised left c right)

def Unch (f : Fm) (refs refs' : Rf) (changed : HOL.set Nat) : Prop :=
  ∀ ptr tag finalised left child right, ¬ ptr ∈ FRANGE f → FLOOKUP refs ptr = some (.MutBlock tag finalised left child right) →
    ∃ finalised' child', FLOOKUP refs' ptr = some (.MutBlock tag finalised' left child' right) ∧ (¬ ptr ∈ changed → child = child')

def NotFin (refs : Rf) (ptr : Nat) : Prop :=
  ∃ tag left child right, FLOOKUP refs ptr = some (.MutBlock tag False left child right)

def Still (f : Fm) (refs refs' : Rf) : Prop :=
  ∀ ptr, ¬ ptr ∈ FRANGE f → NotFin refs ptr → NotFin refs' ptr

def OnlyFresh (f f' : Fm) (refs_old : Rf) : Prop :=
  ∀ n, n ∈ FRANGE f' → ¬ n ∈ FRANGE f → ¬ n ∈ FDOM refs_old

def OptCode (loc loc_opt : Nat) (c1 c2 : Cd) : Prop :=
  ∃ arity body body_wrap body_work md, sptree.lookup loc c1 = some (arity, body, md) ∧ sptree.lookup loc c2 = some (arity, body_wrap, md) ∧
    sptree.lookup loc_opt c2 = some (arity + 2, body_work, add_annotation .BVI_Worker md) ∧
    bvi_tmc.rewrite_wrapper loc loc_opt arity body = some body_wrap ∧ bvi_tmc.rewrite_worker loc loc_opt arity (arity + 1) arity body = body_work

def Hyp {κ φ : Type} (xs' : List bvi.exp) (s'' : bviSem.state (Nat × κ) φ) (clock : Nat) : Prop :=
  s''.clock < clock →
    ∀ (env1' : List bvlSem.v) (r' : bviSem.bvi_result) (t' : bviSem.state (Nat × κ) φ) (opt' : Prop)
      (f' : Fm) (s3 : bviSem.state κ φ) (env2' : List bvlSem.v) (loc' : Nat),
      bviSem.evaluate (xs', env1', s'') = (r', t') ∧ EnvRel X opt' f' env1' env2' ∧ EVERY X.N xs' ∧
        StateRel X f' s'' s3 ∧ (opt' → xs'.length = 1) ∧
        r' ≠ semanticPrimitives.Rerr (semanticPrimitives.Rabort semanticPrimitives.Rtype_error) →
      ∃ t2 f2 r2, bviSem.evaluate (xs', env2', s3) = (r2, t2) ∧
        result_rel (LIST_REL (X.V f2)) (EorRel X f2) r' r2 ∧ StateRel X f2 t' t2 ∧
        SUBMAP f' f2 ∧ OnlyFresh f' f2 s3.refs ∧ Unch f' s3.refs t2.refs EMPTY ∧
        Still f' s3.refs t2.refs ∧
        ∀ loc_opt, OptCode loc' loc_opt s''.code s3.code →
          (∀ wrap, xs'.length = 1 ∧ bvi_tmc.rewrite_wrapper loc' loc_opt env1'.length (HD xs') = some wrap →
            ∃ t_wrap f_wrap r_wrap, bviSem.evaluate ([wrap], env2', s3) = (r_wrap, t_wrap) ∧
              result_rel (LIST_REL (X.V f_wrap)) (EorRel X f_wrap) r' r_wrap ∧
              StateRel X f_wrap t' t_wrap ∧ SUBMAP f' f_wrap ∧ OnlyFresh f' f_wrap s3.refs ∧
              Unch f' s3.refs t_wrap.refs EMPTY ∧ Still f' s3.refs t_wrap.refs) ∧
          (opt' → ∀ hole_ptr, (∃ c, HoleVal f' env1' env2' s3.refs c) ∧
            NotFin s3.refs hole_ptr ∧ EL env1'.length env2' = .RefPtr False hole_ptr →
            ∃ r_work f_work t_work,
              bviSem.evaluate ([bvi_tmc.rewrite_worker loc' loc_opt env1'.length (env1'.length + 1) env1'.length (HD xs')], env2', s3) =
                (r_work, t_work) ∧ OptRes X f_work r' r_work ∧ StateRel X f_work t' t_work ∧ SUBMAP f' f_work ∧
                OnlyFresh f' f_work s3.refs ∧ Unch f' s3.refs t_work.refs (INSERT hole_ptr EMPTY) ∧
                Still f' s3.refs t_work.refs ∧
                ∀ res_v, r' = semanticPrimitives.Rval [res_v] →
                  ∃ res_v', X.M f_work s3.refs (fdomsub t_work.refs hole_ptr) res_v res_v' ∧
                    HoleVal f' env1' env2' t_work.refs res_v')

/-- The properties of the relations that the simulation proof needs. -/
structure Facts : Prop where
  V_sub : ∀ f v w f', X.V f v w → SUBMAP f f' → X.V f' v w
  V_block : ∀ f n xs ys, LIST_REL (X.V f) xs ys → X.V f (.Block n xs) (.Block n ys)
  V_nil : ∀ f n w, X.V f (.Block n []) w → w = .Block n []
  V_code : ∀ f n w, X.V f (.CodePtr n) w → w = .CodePtr n
  V_ref : ∀ f b n w, X.V f (.RefPtr b n) w → ∃ m, w = .RefPtr b m ∧ FLOOKUP f n = some m
  V_ref' : ∀ f b m v, X.V f v (.RefPtr b m) → ∃ n, v = .RefPtr b n
  R_cases : ∀ f a b, X.R f a b →
    (∃ tm x y, a = .Thunk tm x ∧ b = .Thunk tm y ∧ X.V f x y) ∨
      (∃ p l, a = .ByteArray p l ∧ b = .ByteArray p l) ∨ ∃ l l', a = .ValueArray l ∧ b = .ValueArray l'
  N_if : ∀ a b c, X.N (.If a b c) → X.N a ∧ X.N b ∧ X.N c
  N_let : ∀ xs e, X.N (.Let xs e) → (∀ x ∈ xs, X.N x) ∧ X.N e
  N_raise : ∀ e, X.N (.Raise e) → X.N e
  N_tick : ∀ e, X.N (.Tick e) → X.N e
  N_call : ∀ n d xs h, X.N (.Call n d xs h) → (∀ x ∈ xs, X.N x) ∧ ∀ e, h = some e → X.N e
  N_letcall : ∀ r t d xs e, X.N (.LetCall r t d xs e) → (∀ x ∈ xs, X.N x) ∧ X.N e
  N_return : ∀ xs, X.N (.Return xs) → ∀ x ∈ xs, X.N x
  N_op : ∀ op xs, X.N (.Op op xs) → (∀ tag i, op ≠ .MemOp (.MutCons tag i)) ∧ ∀ x ∈ xs, X.N x
  N_float : ∀ n loc x e, bvi_tmc.float_call n loc x = some e → X.N x → X.N e
  M_base : ∀ f ro refs x y, X.V f x y → X.M f ro refs x y
  M_cons : ∀ (ro refs : Rf) ptr f tag left left' v v' right right',
    X.M f ro (fdomsub refs ptr) v v' ∧ LIST_REL (X.V f) left left' ∧ LIST_REL (X.V f) right right' ∧
      FLOOKUP refs ptr = some (.MutBlock tag False left' v' right') ∧ ¬ptr ∈ FRANGE f ∧ ¬ptr ∈ FDOM ro →
    X.M f ro refs (.Block tag (left ++ [v] ++ right)) (.RefPtr False ptr)
  M_del : ∀ f (ro refs : Rf) v1 v2 ptr tag left ptr' right,
    X.M f ro refs v1 v2 ∧ FLOOKUP refs ptr = some (.MutBlock tag False left (.RefPtr False ptr') right) ∧
      ¬ptr' ∈ FDOM refs ∧ ¬ptr' ∈ FDOM ro ∧ ¬ptr' ∈ FRANGE f → X.M f ro (fdomsub refs ptr) v1 v2
  M_old : ∀ f r2 r3 v1 v2 r1, X.M f r2 r3 v1 v2 → SUBSET (FDOM r1) (FDOM r2) → X.M f r1 r3 v1 v2
  M_cases : ∀ f (ro refs : Rf) x y, X.M f ro refs x y → X.V f x y ∨
    ∃ tag ptr left' child' right' left right child, y = .RefPtr False ptr ∧ ¬ptr ∈ FRANGE f ∧ ¬ptr ∈ FDOM ro ∧
      FLOOKUP refs ptr = some (.MutBlock tag False left' child' right') ∧
      x = .Block tag (left ++ [child] ++ right) ∧ LIST_REL (X.V f) left left' ∧
      X.M f ro (fdomsub refs ptr) child child' ∧ LIST_REL (X.V f) right right'

/-- The behaviour of primitive operations under the simulation. -/
def AppFacts (κ φ : Type) : Prop :=
  (∀ (f : Fm) (op : closLang.op) (vs vs' : List bvlSem.v) (s : bviSem.state (Nat × κ) φ) (s' : bviSem.state κ φ)
      (t : bviSem.state (Nat × κ) φ) (v : bvlSem.v),
    bviSem.do_app op vs s = Rval (v, t) → (∀ tag i, op ≠ .MemOp (.MutCons tag i)) →
      LIST_REL (X.V f) vs vs' → StateRel X f s s' →
      ∃ f' v' t', bviSem.do_app op vs' s' = Rval (v', t') ∧ X.V f' v v' ∧ StateRel X f' t t' ∧ SUBMAP f f' ∧
        OnlyFresh f f' s'.refs ∧ Unch f s'.refs t'.refs EMPTY ∧ Still f s'.refs t'.refs) ∧
  ∀ (i : mlstring.mlstring) (vs vs' : List bvlSem.v) (u : bviSem.state (Nat × κ) φ) (u' : bviSem.state κ φ)
      (f : Fm) (e : ffi.final_event),
    bviSem.do_app (.FFI i) vs u = Rerr (Rabort (Rffi_error e)) → StateRel X f u u' → LIST_REL (X.V f) vs vs' →
      bviSem.do_app (.FFI i) vs' u' = Rerr (Rabort (Rffi_error e))

/-! Finite maps -/

theorem look_update {α β : Type} (f : fmap α β) (k i : α) (v : β) :
    FLOOKUP (FUPDATE f (k, v)) i = if i = k then some v else FLOOKUP f i := by
  simp [FLOOKUP, FUPDATE]

theorem look_update_eq {α β : Type} (f : fmap α β) (k : α) (v : β) :
    FLOOKUP (FUPDATE f (k, v)) k = some v := by simp [look_update]

theorem look_update_ne {α β : Type} (f : fmap α β) (k i : α) (v : β) (h : i ≠ k) :
    FLOOKUP (FUPDATE f (k, v)) i = FLOOKUP f i := by simp [look_update, h]

theorem delete_comm {α β : Type} (f : fmap α β) (a b : α) :
    fdomsub (fdomsub f a) b = fdomsub (fdomsub f b) a := by
  apply Aux.fmap_ext
  intro x
  change FLOOKUP _ x = FLOOKUP _ x
  simp only [lookup_delete]
  split <;> split <;> rfl

theorem dom_look {α β : Type} (f : fmap α β) (k : α) (h : k ∈ FDOM f) : ∃ v, FLOOKUP f k = some v :=
  Option.isSome_iff_exists.mp h

theorem range_look {f : Fm} {q : Nat} (h : q ∈ FRANGE f) : ∃ p, FLOOKUP f p = some q := by
  obtain ⟨p, hp, hq⟩ := h
  obtain ⟨v, hv⟩ := dom_look f p hp
  change f.look p = some v at hv
  simp only [FAPPLY, hv] at hq
  exact ⟨p, by subst hq; exact hv⟩

theorem submap_look {f g : Fm} {p q : Nat} (h : SUBMAP f g) (hp : FLOOKUP f p = some q) :
    FLOOKUP g p = some q := by
  obtain ⟨hd, he⟩ := h p (lookup_dom f p q hp)
  obtain ⟨v, hv⟩ := dom_look g p hd
  change f.look p = some q at hp
  change g.look p = some v at hv
  simp only [FAPPLY, hv, hp] at he
  subst he
  exact hv

theorem submap_of_look {f g : Fm} (h : ∀ p q, FLOOKUP f p = some q → FLOOKUP g p = some q) : SUBMAP f g := by
  intro p hp
  obtain ⟨q, hq⟩ := dom_look f p hp
  have hg := h p q hq
  refine ⟨lookup_dom g p q hg, ?_⟩
  change f.look p = some q at hq
  change g.look p = some q at hg
  simp [FAPPLY, hq, hg]

theorem submap_refl (f : Fm) : SUBMAP f f := fun _ h => ⟨h, rfl⟩

theorem submap_trans {f g h : Fm} (a : SUBMAP f g) (b : SUBMAP g h) : SUBMAP f h :=
  submap_of_look fun _ _ hp => submap_look b (submap_look a hp)

theorem submap_range {f g : Fm} {q : Nat} (h : SUBMAP f g) (hq : q ∈ FRANGE f) : q ∈ FRANGE g := by
  obtain ⟨p, hp⟩ := range_look hq
  exact lookup_range g p q (submap_look h hp)

theorem fresh_dom (refs : Rf) : ¬ (LEAST fun p => ¬ FDOM refs p) ∈ FDOM refs := by
  obtain ⟨l, hl⟩ := refs.finite
  have hb : ∀ (l : List Nat), ∃ n, ∀ x ∈ l, x < n := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max n (a + 1), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hn x hx; omega
  obtain ⟨n, hn⟩ := hb l
  exact (Aux.LEAST_spec (fun p => ¬ FDOM refs p) ⟨n, fun h => Nat.lt_irrefl n (hn n (hl n h))⟩).1

variable {X}

theorem range_dom {f : Fm} {r1 r2 : Rf} {q : Nat} (h : StateRefRel X f r1 r2) (hq : q ∈ FRANGE f) :
    q ∈ FDOM r2 := by
  obtain ⟨p, hp⟩ := range_look hq
  have hd : p ∈ FDOM r1 := by rw [← h.1]; exact lookup_dom f p q hp
  obtain ⟨v, hv⟩ := dom_look r1 p hd
  obtain ⟨j, w, hj, _, hl⟩ := h.2 p v hv
  rw [hp] at hj
  cases hj
  exact lookup_dom r2 q w hl

theorem fresh_range {f : Fm} {r1 r2 : Rf} (h : StateRefRel X f r1 r2) :
    ¬ (LEAST fun p => ¬ FDOM r2 p) ∈ FRANGE f :=
  fun hq => fresh_dom r2 (range_dom h hq)

theorem refs_update {f : Fm} {r1 r2 : Rf} (h : StateRefRel X f r1 r2) {p : Nat} (hp : ¬ p ∈ FRANGE f)
    (v : bvlSem.ref bvlSem.v) : StateRefRel X f r1 (FUPDATE r2 (p, v)) := by
  refine ⟨h.1, ?_⟩
  intro i a ha
  obtain ⟨j, w, hj, hw, hl⟩ := h.2 i a ha
  refine ⟨j, w, hj, hw, ?_⟩
  rw [look_update_ne]
  · exact hl
  · rintro rfl; exact hp (lookup_range f i j hj)

theorem refs_delete {f : Fm} {r1 r2 : Rf} (h : StateRefRel X f r1 r2) {p : Nat} (hp : ¬ p ∈ FRANGE f) :
    StateRefRel X f r1 (fdomsub r2 p) := by
  refine ⟨h.1, ?_⟩
  intro i a ha
  obtain ⟨j, w, hj, hw, hl⟩ := h.2 i a ha
  refine ⟨j, w, hj, hw, ?_⟩
  rw [lookup_delete, if_neg]
  · exact hl
  · rintro rfl; exact hp (lookup_range f i j hj)

theorem state_update {κ φ : Type} {f : Fm} {s : bviSem.state (Nat × κ) φ} {t : bviSem.state κ φ}
    (h : StateRel X f s t) {p : Nat} (hp : ¬ p ∈ FRANGE f) (v : bvlSem.ref bvlSem.v) :
    StateRel X f s {t with refs := FUPDATE t.refs (p, v)} := ⟨refs_update h.1 hp v, h.2⟩

theorem state_clock {κ φ : Type} {f : Fm} {s : bviSem.state (Nat × κ) φ} {t : bviSem.state κ φ}
    (h : StateRel X f s t) (n : Nat) :
    StateRel X f {s with clock := n} {t with clock := n} := ⟨h.1, rfl, h.2.2⟩

theorem state_dec {κ φ : Type} {f : Fm} {s : bviSem.state (Nat × κ) φ} {t : bviSem.state κ φ}
    (h : StateRel X f s t) (n : Nat) :
    StateRel X f (bviSem.dec_clock n s) (bviSem.dec_clock n t) := by
  refine ⟨h.1, ?_, h.2.2⟩
  simp only [bviSem.dec_clock, h.2.1]

/-! Extensions of the reference map -/

/-- `f'` extends `f` with fresh references, and the holes of `r` are preserved in `r'`. -/
def Ext (f f' : Fm) (r r' : Rf) : Prop := SUBMAP f f' ∧ OnlyFresh f f' r ∧ Unch f r r' EMPTY ∧ Still f r r'

theorem fresh_not_range {f f' : Fm} {r : Rf} {p : Nat} (hf : OnlyFresh f f' r) (hd : p ∈ FDOM r)
    (hp : ¬ p ∈ FRANGE f) : ¬ p ∈ FRANGE f' := fun h => hf p h hp hd

theorem unch_trans {f f1 : Fm} {r r1 r2 : Rf} {c c' d : HOL.set Nat} (hf : OnlyFresh f f1 r)
    (h : Unch f r r1 c) (h' : Unch f1 r1 r2 c') (hc : ∀ p, c p → d p) (hc' : ∀ p, c' p → d p) :
    Unch f r r2 d := by
  intro p tag fin l ch rr hp hl
  obtain ⟨f1', c1, h1, e1⟩ := h p tag fin l ch rr hp hl
  obtain ⟨f2', c2, h2, e2⟩ := h' p tag f1' l c1 rr (fresh_not_range hf (lookup_dom r p _ hl) hp) h1
  exact ⟨f2', c2, h2, fun hd => (e1 fun h => hd (hc p h)).trans (e2 fun h => hd (hc' p h))⟩

theorem still_trans {f f1 : Fm} {r r1 r2 : Rf} (hf : OnlyFresh f f1 r)
    (h : Still f r r1) (h' : Still f1 r1 r2) : Still f r r2 := by
  intro p hp hn
  obtain ⟨tag, l, c, rr, hl⟩ := id hn
  exact h' p (fresh_not_range hf (lookup_dom r p _ hl) hp) (h p hp hn)

theorem fresh_trans {f f1 f2 : Fm} {r r1 : Rf} (h : OnlyFresh f f1 r) (h' : OnlyFresh f1 f2 r1)
    (hd : SUBSET (FDOM r) (FDOM r1)) : OnlyFresh f f2 r := by
  intro n hn hf
  by_cases h1 : n ∈ FRANGE f1
  · exact h n h1 hf
  · exact fun hr => h' n hn h1 (hd n hr)

theorem ext_refl (f : Fm) (r : Rf) : Ext f f r r :=
  ⟨submap_refl f, fun _ h h' => (h' h).elim, fun _ _ _ _ _ _ _ hl => ⟨_, _, hl, fun _ => rfl⟩, fun _ _ h => h⟩

theorem ext_trans {f f1 f2 : Fm} {r r1 r2 : Rf} (h : Ext f f1 r r1) (h' : Ext f1 f2 r1 r2)
    (hd : SUBSET (FDOM r) (FDOM r1)) : Ext f f2 r r2 :=
  ⟨submap_trans h.1 h'.1, fresh_trans h.2.1 h'.2.1 hd,
    unch_trans h.2.1 h.2.2.1 h'.2.2.1 (fun _ h => h) (fun _ h => h), still_trans h.2.1 h.2.2.2 h'.2.2.2⟩

/-- An unfinalised hole outside the range keeps everything but its child. -/
theorem hole_after {f : Fm} {r r' : Rf} {c : HOL.set Nat} {p tag : Nat} {l rr : List bvlSem.v} {ch : bvlSem.v}
    (hu : Unch f r r' c) (hs : Still f r r') (hp : ¬ p ∈ FRANGE f)
    (hl : FLOOKUP r p = some (.MutBlock tag False l ch rr)) :
    ∃ ch', FLOOKUP r' p = some (.MutBlock tag False l ch' rr) ∧ (¬ p ∈ c → ch = ch') := by
  obtain ⟨fin, ch', h1, h2⟩ := hu p tag False l ch rr hp hl
  obtain ⟨t', l', c', r'', h3⟩ := hs p hp ⟨tag, l, ch, rr, hl⟩
  have he := h1.symm.trans h3
  simp only [Option.some.injEq, bvlSem.ref.MutBlock.injEq] at he
  have hf : fin = False := he.2.1
  subst hf
  exact ⟨ch', h1, h2⟩

theorem list_sub (F : Facts X) {f f' : Fm} {xs ys : List bvlSem.v} (h : LIST_REL (X.V f) xs ys)
    (hs : SUBMAP f f') : LIST_REL (X.V f') xs ys := by
  obtain ⟨hl, hr⟩ := (Aux.LIST_REL_iff _ _ _).mp h
  exact (Aux.LIST_REL_iff _ _ _).mpr ⟨hl, fun i hi => F.V_sub f _ _ f' (hr i hi) hs⟩

theorem list_append {R : bvlSem.v → bvlSem.v → Prop} {a b c d : List bvlSem.v} (h : LIST_REL R a b)
    (h' : LIST_REL R c d) : LIST_REL R (a ++ c) (b ++ d) := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact h'
    | cons _ _ => simp [LIST_REL] at h
  | cons x xs ih => cases b with
    | nil => simp [LIST_REL] at h
    | cons y ys => exact ⟨h.1, ih h.2⟩

theorem list_len {R : bvlSem.v → bvlSem.v → Prop} {a b : List bvlSem.v} (h : LIST_REL R a b) :
    a.length = b.length := ((Aux.LIST_REL_iff _ _ _).mp h).1

theorem env_sub (F : Facts X) {opt : Prop} {f f' : Fm} {e1 e2 : List bvlSem.v} (h : EnvRel X opt f e1 e2)
    (hs : SUBMAP f f') : EnvRel X opt f' e1 e2 := by
  obtain ⟨xs, ys, he, hr, ho⟩ := h
  exact ⟨xs, ys, he, list_sub F hr hs, ho⟩

theorem env_append {opt : Prop} {f : Fm} {e1 e2 a b : List bvlSem.v} (h : EnvRel X opt f e1 e2)
    (ha : LIST_REL (X.V f) a b) : EnvRel X opt f (a ++ e1) (b ++ e2) := by
  obtain ⟨xs, ys, he, hr, ho⟩ := h
  exact ⟨b ++ xs, ys, by rw [he, List.append_assoc], list_append ha hr, ho⟩

theorem env_relax {opt : Prop} {f : Fm} {e1 e2 : List bvlSem.v} (h : EnvRel X opt f e1 e2) :
    EnvRel X False f e1 e2 := by
  obtain ⟨xs, ys, he, hr, _⟩ := h
  exact ⟨xs, ys, he, hr, False.elim⟩

theorem env_list {f : Fm} {e1 e2 : List bvlSem.v} (h : LIST_REL (X.V f) e1 e2) : EnvRel X False f e1 e2 :=
  ⟨e2, [], by simp, h, False.elim⟩

theorem env_len {opt : Prop} {f : Fm} {e1 e2 : List bvlSem.v} (h : EnvRel X opt f e1 e2) :
    e1.length ≤ e2.length := by
  obtain ⟨xs, ys, he, hr, _⟩ := h
  have := list_len hr
  simp [he, this]

theorem env_el {opt : Prop} {f : Fm} {e1 e2 : List bvlSem.v} (h : EnvRel X opt f e1 e2) {n : Nat}
    (hn : n < e1.length) : X.V f (EL n e1) (EL n e2) := by
  obtain ⟨xs, ys, he, hr, _⟩ := h
  have hl := list_len hr
  rw [he, el_append_left xs ys n (by omega)]
  exact rel_el _ _ _ _ hr hn

theorem env_vars {opt : Prop} {f : Fm} {e1 e2 : List bvlSem.v} (h : EnvRel X opt f e1 e2) {vars : List Nat}
    (hw : wf_vars e1.length vars) :
    LIST_REL (X.V f) (vars.map (fun n => EL n e1)) (vars.map (fun n => EL n e2)) := by
  induction vars with
  | nil => trivial
  | cons i is ih => exact ⟨env_el h (hw i (by simp)), ih fun j hj => hw j (by simp [hj])⟩

/-! Results -/

abbrev TE : bviSem.bvi_result := Rerr (Rabort Rtype_error)

variable (X)

/-- The ordinary simulation of a result. -/
def Plain {κ φ : Type} (f : Fm) (refs : Rf) (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ)
    (r' : bviSem.bvi_result) (t' : bviSem.state κ φ) (f' : Fm) : Prop :=
  result_rel (LIST_REL (X.V f')) (EorRel X f') r r' ∧ StateRel X f' t t' ∧ Ext f f' refs t'.refs

def PlainEx {κ φ : Type} (f : Fm) (es : List bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ)
    (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ) : Prop :=
  ∃ t' f' r', bviSem.evaluate (es, env, s) = (r', t') ∧ Plain X f s.refs r t r' t' f'

/-- The simulation of a result that is written into the hole `hp`. -/
def Fill {κ φ : Type} (f : Fm) (refs : Rf) (hp : Nat) (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ)
    (ra : bviSem.bvi_result) (ta : bviSem.state κ φ) (fa : Fm) : Prop :=
  OptRes X fa r ra ∧ StateRel X fa t ta ∧ SUBMAP f fa ∧ OnlyFresh f fa refs ∧
    Unch f refs ta.refs (INSERT hp EMPTY) ∧ Still f refs ta.refs ∧
    ∀ v, r = Rval [v] → ∃ v', X.M fa refs (fdomsub ta.refs hp) v v' ∧
      ∀ tag l c rr, FLOOKUP refs hp = some (.MutBlock tag False l c rr) →
        FLOOKUP ta.refs hp = some (.MutBlock tag False l v' rr)

def FillEx {κ φ : Type} (f : Fm) (hp : Nat) (e : bvi.exp) (env : List bvlSem.v) (s : bviSem.state κ φ)
    (r : bviSem.bvi_result) (t : bviSem.state (Nat × κ) φ) : Prop :=
  ∃ ra fa ta, bviSem.evaluate ([e], env, s) = (ra, ta) ∧ Fill X f s.refs hp r t ra ta fa

variable {X}

theorem plain_lift {κ φ : Type} {f f1 : Fm} {r0 r1 : Rf} {r r' : bviSem.bvi_result}
    {t : bviSem.state (Nat × κ) φ} {t' : bviSem.state κ φ} {f' : Fm} (h : Plain X f1 r1 r t r' t' f')
    (he : Ext f f1 r0 r1) (hd : SUBSET (FDOM r0) (FDOM r1)) : Plain X f r0 r t r' t' f' :=
  ⟨h.1, h.2.1, ext_trans he h.2.2 hd⟩

theorem fill_lift (F : Facts X) {κ φ : Type} {f f1 : Fm} {r0 r1 : Rf} {hp : Nat} {r ra : bviSem.bvi_result}
    {t : bviSem.state (Nat × κ) φ} {ta : bviSem.state κ φ} {fa : Fm} (h : Fill X f1 r1 hp r t ra ta fa)
    (he : Ext f f1 r0 r1) (hd : SUBSET (FDOM r0) (FDOM r1)) (hr : ¬ hp ∈ FRANGE f) :
    Fill X f r0 hp r t ra ta fa := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, submap_trans he.1 h3, fresh_trans he.2.1 h4 hd,
    unch_trans he.2.1 he.2.2.1 h5 (fun _ h => h.elim) (fun _ h => h), still_trans he.2.1 he.2.2.2 h6, ?_⟩
  intro v hv
  obtain ⟨v', hm, hl⟩ := h7 v hv
  refine ⟨v', F.M_old _ _ _ _ _ _ hm hd, ?_⟩
  intro tag l c rr hk
  obtain ⟨c', hk', _⟩ := hole_after he.2.2.1 he.2.2.2 hr hk
  exact hl tag l c' rr hk'

theorem fill_err {κ φ : Type} {f f' : Fm} {refs : Rf} {hp : Nat} {er : semanticPrimitives.error_result bviSem.exn_or_ret}
    {r' : bviSem.bvi_result} {t : bviSem.state (Nat × κ) φ} {t' : bviSem.state κ φ}
    (h : Plain X f refs (Rerr er) t r' t' f') : Fill X f refs hp (Rerr er) t r' t' f' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, h2, h3, h4, ?_, h6, by intro v hv; cases hv⟩
  · cases r' with
    | Rval _ => exact h1.elim
    | Rerr _ => exact h1
  · intro p tag fin l c rr hp hl
    obtain ⟨fin', c', hl', hc⟩ := h5 p tag fin l c rr hp hl
    exact ⟨fin', c', hl', fun _ => hc fun h => h⟩

theorem eval_dom {κ φ : Type} {xs : List bvi.exp} {env : List bvlSem.v} {s t : bviSem.state κ φ}
    {r : bviSem.bvi_result} (h : bviSem.evaluate (xs, env, s) = (r, t)) :
    SUBSET (FDOM s.refs) (FDOM t.refs) := by
  have hh := eval_refs (κ := κ) (φ := φ) (fun op vs s t v => by
    intro ha
    unfold bviSem.do_app at ha
    split at ha
    · have he := install_refs vs s t v ha
      rw [← he]
      exact fun _ hi => hi
    · split at ha
      · contradiction
      · next v u hx =>
        cases ha
        exact app_aux_refs op vs s _ _ hx
      · split at ha
        · next v u hx =>
          cases ha
          exact bvlProps.do_app_refs_SUBSET op vs _ _ _ hx
        · contradiction
        · cases ha) (xs, env, s)
  simpa only [h] using hh

theorem result_val {f : Fm} {vs : List bvlSem.v} {r' : bviSem.bvi_result}
    (h : result_rel (LIST_REL (X.V f)) (EorRel X f) (Rval vs) r') : ∃ vs', r' = Rval vs' ∧ LIST_REL (X.V f) vs vs' := by
  cases r' with
  | Rval vs' => exact ⟨vs', rfl, h⟩
  | Rerr _ => exact h.elim

theorem result_err {f : Fm} {e : semanticPrimitives.error_result bviSem.exn_or_ret} {r' : bviSem.bvi_result}
    (h : result_rel (LIST_REL (X.V f)) (EorRel X f) (Rerr e) r') : ∃ e', r' = Rerr e' ∧ exc_rel (EorRel X f) e e' := by
  cases r' with
  | Rval vs' => exact h.elim
  | Rerr e' => exact ⟨e', rfl, h⟩

end Aux.M11PartE
