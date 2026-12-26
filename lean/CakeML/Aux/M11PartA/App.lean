/-
  Simulation of the primitive operations of BVL for an arbitrary value relation. `BviTmcProof` applies
  it to its own relation; nothing here mentions `BviTmcProof`.
-/
import CakeML.Aux.M11PartA.Basic
import CakeML.Compiler.Backend.Semantics.BviSem
import CakeML.Compiler.Backend.Semantics.BackendProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps

open Classical
set_option linter.unusedVariables false

namespace Aux.M11PartA
open HOL bvlSem
open semanticPrimitives (Rval copy_array)

theorem LR_nil {α β : Type} {R : α → β → Prop} {l : List β} : LIST_REL R [] l ↔ l = [] := by
  cases l <;> simp [LIST_REL]

theorem LR_cons {α β : Type} {R : α → β → Prop} {x : α} {xs : List α} {l : List β} :
    LIST_REL R (x :: xs) l ↔ ∃ y ys, l = y :: ys ∧ R x y ∧ LIST_REL R xs ys := by
  cases l with
  | nil => simp [LIST_REL]
  | cons y ys =>
    constructor
    · intro h; exact ⟨y, ys, rfl, h⟩
    · rintro ⟨_, _, h, h'⟩; cases h; exact h'

/-- What the simulation needs to know about the value relation `R` and the pointer map `F`. -/
structure VR (R : v → v → Prop) (F : Nat → Nat → Prop) : Prop where
  num : ∀ i y, R (.Number i) y ↔ y = .Number i
  word : ∀ w y, R (.Word64 w) y ↔ y = .Word64 w
  ptr : ∀ b p y, R (.RefPtr b p) y ↔ ∃ p', y = .RefPtr b p' ∧ F p p'
  block : ∀ t xs y, R (.Block t xs) y ↔ ∃ ys, y = .Block t ys ∧ LIST_REL R xs ys
  code : ∀ n y, R (.CodePtr n) y ↔ y = .CodePtr n
  lst : ∀ x xs y, v_to_list x = some xs → R x y → ∃ ys, v_to_list y = some ys ∧ LIST_REL R xs ys
  l2v : ∀ xs ys,LIST_REL R xs ys → R (list_to_v xs) (list_to_v ys)

inductive refR (R : v → v → Prop) : ref v → ref v → Prop
  | byte (b bs) : refR R (.ByteArray b bs) (.ByteArray b bs)
  | val (xs ys) : LIST_REL R xs ys → refR R (.ValueArray xs) (.ValueArray ys)
  | thunk (m x y) : R x y → refR R (.Thunk m x) (.Thunk m y)

/-- What the simulation needs to know about the two reference maps. -/
structure RR (R : v → v → Prop) (F : Nat → Nat → Prop) (r r' : fmap Nat (ref v)) : Prop where
  lk : ∀ p p', F p p' → ∃ a a', FLOOKUP r p = some a ∧ FLOOKUP r' p' = some a' ∧ refR R a a'
  cmp : ∀ x1 y1 x2 y2, R x1 y1 → R x2 y2 → do_cmp r x1 x2 = do_cmp r' y1 y2
  wit : ∀ x y n, R x y → smallnum_witness_length r x = some n →
    ∃ m, smallnum_witness_length r' y = some m ∧ n ≤ m

variable {R : v → v → Prop} {F : Nat → Nat → Prop} {r r' : fmap Nat (ref v)}

theorem RR.byte (Q : RR R F r r') {p p' : Nat} (hp : F p p') {b : Prop} {bs : List word8}
    (h : FLOOKUP r p = some (.ByteArray b bs)) : FLOOKUP r' p' = some (.ByteArray b bs) := by
  obtain ⟨a, a', h1, h2, h3⟩ := Q.lk p p' hp
  rw [h] at h1; cases h1; cases h3; exact h2

theorem RR.val (Q : RR R F r r') {p p' : Nat} (hp : F p p') {xs : List v}
    (h : FLOOKUP r p = some (.ValueArray xs)) :
    ∃ ys, FLOOKUP r' p' = some (.ValueArray ys) ∧ LIST_REL R xs ys := by
  obtain ⟨a, a', h1, h2, h3⟩ := Q.lk p p' hp
  rw [h] at h1; cases h1; cases h3 with
  | val _ ys h => exact ⟨ys, h2, h⟩

theorem RR.thunk (Q : RR R F r r') {p p' : Nat} (hp : F p p') {m : ast.thunk_mode} {x : v}
    (h : FLOOKUP r p = some (.Thunk m x)) :
    ∃ y, FLOOKUP r' p' = some (.Thunk m y) ∧ R x y := by
  obtain ⟨a, a', h1, h2, h3⟩ := Q.lk p p' hp
  rw [h] at h1; cases h1; cases h3 with
  | thunk _ _ y h => exact ⟨y, h2, h⟩

theorem VR.nil (V : VR R F) (t : Nat) : R (.Block t []) (.Block t []) :=
  (V.block t [] _).2 ⟨[], rfl, trivial⟩

theorem VR.atom (V : VR R F) {x y : v} (ha : atomic x) (h : R x y) : y = x := by
  rcases ha with ⟨i, rfl⟩ | ⟨w, rfl⟩ | ⟨t, rfl⟩
  · exact (V.num i y).1 h
  · exact (V.word w y).1 h
  · obtain ⟨ys, rfl, hy⟩ := (V.block t [] y).1 h
    rw [LR_nil.1 hy]

theorem VR.atom_refl (V : VR R F) {x : v} (ha : atomic x) : R x x := by
  rcases ha with ⟨i, rfl⟩ | ⟨w, rfl⟩ | ⟨t, rfl⟩
  · exact (V.num i _).2 rfl
  · exact (V.word w _).2 rfl
  · exact V.nil t

theorem VR.atoms (V : VR R F) : ∀ {xs ys : List v}, (∀ x ∈ xs, atomic x) → LIST_REL R xs ys → ys = xs
  | [], ys, _, h => LR_nil.1 h
  | x :: xs, ys, ha, h => by
    obtain ⟨y, ys, rfl, h1, h2⟩ := LR_cons.1 h
    rw [V.atom (ha x (by simp)) h1, V.atoms (fun x hx => ha x (by simp [hx])) h2]

theorem VR.isBool (V : VR R F) {x y : v} (h : R x y) (hx : ¬(x ≠ Boolv True ∧ x ≠ Boolv False)) :
    y = x := by
  apply V.atom _ h
  by_cases h1 : x = Boolv True
  · exact h1 ▸ atomic_Boolv True
  · by_cases h2 : x = Boolv False
    · exact h2 ▸ atomic_Boolv False
    · exact absurd ⟨h1, h2⟩ hx

theorem VR.bool_iff (V : VR R F) {x y : v} (b : Prop) (h : R x y) : x = Boolv b ↔ y = Boolv b := by
  constructor
  · rintro rfl; exact V.atom (atomic_Boolv b) h
  · rintro rfl
    cases x with
    | Number i => exact ((V.num i _).1 h).symm
    | Word64 i => exact ((V.word i _).1 h).symm
    | CodePtr i => exact ((V.code i _).1 h).symm
    | RefPtr c p => obtain ⟨p', h, _⟩ := (V.ptr c p _).1 h; cases h
    | Block t xs =>
      obtain ⟨ys, h, hy⟩ := (V.block t xs _).1 h
      cases h
      cases xs with
      | nil => rfl
      | cons => exact hy.elim

theorem copy_none {ws ws' : List v} (h : LIST_REL R ws ws') {o l : Int} {ds : List v}
    (hc : copy_array (ws, o) l none = some ds) :
    ∃ ds', copy_array (ws', o) l none = some ds' ∧ LIST_REL R ds ds' := by
  have := semanticPrimitivesProps.LIST_REL_copy_array R ws ws' none none o l ⟨h, trivial⟩
  rw [hc] at this
  cases hd : copy_array (ws', o) l none with
  | none => rw [hd] at this; exact this.elim
  | some c => rw [hd] at this; exact ⟨c, rfl, this⟩

theorem copy_some {ws ws' es es' : List v} (h : LIST_REL R ws ws') (he : LIST_REL R es es') {o l d : Int}
    {ds : List v} (hc : copy_array (ws, o) l (some (es, d)) = some ds) :
    ∃ ds', copy_array (ws', o) l (some (es', d)) = some ds' ∧ LIST_REL R ds ds' :=
  semanticPrimitivesProps.LIST_REL_copy_array_SOME_forward R ws ws' es es' o l d ds ⟨h, he, hc⟩

theorem LIST_REL_set {α β : Type} {R : α → β → Prop} {x : α} {y : β} (h : R x y) :
    ∀ (n : Nat) {xs : List α} {ys : List β}, LIST_REL R xs ys → LIST_REL R (LUPDATE x n xs) (LUPDATE y n ys)
  | n, [], [], _ => by simp [LUPDATE, LIST_REL]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | 0, _ :: _, _ :: _, h' => ⟨h, h'.2⟩
  | n + 1, _ :: _, _ :: _, h' => ⟨h'.1, LIST_REL_set h n h'.2⟩

theorem thunk_bad (V : VR R F) (Q : RR R F r r') {m : ast.thunk_mode} {x y : v} (h : R x y)
    (hb : ¬ bad_thunk_update m x r) : ¬ bad_thunk_update m y r' := by
  rintro ⟨hm, hn⟩
  apply hb
  refine ⟨hm, fun hx => hn ?_⟩
  cases x with
  | Number i => rw [(V.num i _).1 h]; rfl
  | Word64 i => rw [(V.word i _).1 h]; rfl
  | CodePtr i => rw [(V.code i _).1 h]; rfl
  | Block t xs => obtain ⟨ys, rfl, _⟩ := (V.block t xs _).1 h; rfl
  | RefPtr b p =>
    obtain ⟨p', rfl, hp⟩ := (V.ptr b p _).1 h
    obtain ⟨a, a', h1, h2, h3⟩ := Q.lk p p' hp
    simp only [dest_thunk, h1] at hx
    simp only [dest_thunk, h2]
    cases h3 with
    | byte => rfl
    | val => rfl
    | thunk m x y h => exfalso; revert hx; dsimp only; split <;> intro hx <;> cases hx

/-- The least unused address. -/
noncomputable abbrev fresh (r : fmap Nat (ref v)) : Nat := LEAST (fun p => ¬ p ∈ FDOM r)

variable {κ κ' φ : Type}

/-- The related outcomes of a primitive operation. -/
inductive Out (R : v → v → Prop) (F : Nat → Nat → Prop) (s : state κ φ) (s' : state κ' φ) :
    v → state κ φ → v → state κ' φ → Prop
  | same {x x'} : R x x' → Out R F s s' x s x' s'
  | orc {x x'} (o) : R x x' → Out R F s s' x { s with ptr_eq_oracle := o } x' { s' with ptr_eq_oracle := o }
  | upd (p p' a a' g) : F p p' → refR R a a' →
      Out R F s s' bvlSem.Unit { s with refs := FUPDATE s.refs (p, a), ffi := g }
        bvlSem.Unit { s' with refs := FUPDATE s'.refs (p', a'), ffi := g }
  | alloc (b a a') : refR R a a' →
      Out R F s s' (.RefPtr b (fresh s.refs)) { s with refs := FUPDATE s.refs (fresh s.refs, a) }
        (.RefPtr b (fresh s'.refs)) { s' with refs := FUPDATE s'.refs (fresh s'.refs, a') }

local macro "app_at" h:ident : tactic => `(tactic| (unfold bvlSem.do_app at $h:ident; dsimp only at $h:ident))
local macro "app" : tactic => `(tactic| (unfold bvlSem.do_app; dsimp only))
local macro "cs" h:ident : tactic => `(tactic| (
  split at $h:ident
  all_goals (try (rename (_ : closLang.block_op) = _ => he; cases he))
  all_goals (try (rename (_ : closLang.mem_op) = _ => he; cases he))
  all_goals (try (cases $h:ident; done))))

theorem LEN {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : LIST_REL R xs ys) :
    LENGTH xs = LENGTH ys := Aux.LIST_REL_length _ _ _ h

theorem of_Num {i : Int} (h : 0 ≤ i) : i = (Num i : Int) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  have := Classical.epsilon_spec (p := fun m : Nat => if 0 ≤ (n : Int) then (n : Int) = (m : Int) else (n : Int) = -(m : Int))
    ⟨n, by show (if 0 ≤ (n : Int) then _ else _); rw [if_pos h]⟩
  rw [if_pos h] at this
  exact this

section
variable {s : state κ φ} {s' : state κ' φ} {vs vs' : List v} {x : v} {t : state κ φ}

theorem sim_int (V : VR R F) (Q : RR R F s.refs s'.refs) {o : closLang.int_op}
    (hv : LIST_REL R vs vs') (h : do_app (.IntOp o) vs s = Rval (x, t)) :
    ∃ x' t', do_app (.IntOp o) vs' s' = Rval (x', t') ∧ Out R F s s' x t x' t' := by
  have gen : ∀ res, do_int_app o vs = some res → vs' = vs ∧ R res res := fun res hr =>
    have ha := do_int_app_atomic o vs res hr
    ⟨V.atoms ha.2 hv, V.atom_refl ha.1⟩
  cases o with
  | Smallnum o =>
    app_at h
    split at h
    · rename_i i j w
      simp only [LR_cons, LR_nil, V.num] at hv
      obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, w', _, rfl, hw, rfl⟩ := hv
      cs h
      rename_i len hl
      obtain ⟨m, hm, hle⟩ := Q.wit _ _ _ hw hl
      have mono : ∀ q, backendProps.bounded_smallnum_app (some len) o i j = some q →
          backendProps.bounded_smallnum_app (some m) o i j = some q := by
        intro q hq
        apply backendProps.bounded_smallnum_app_mono (some len) (some m) o i j q ⟨_, hq⟩
        intro n hn
        simp only [semanticPrimitives.index_in_bounds] at hn ⊢
        omega
      cs h
      · rename_i n hb
        cases h
        exact ⟨.Number n, s', by app; rw [hm]; dsimp only; rw [mono _ hb], .same (V.atom_refl (atomic_Number n))⟩
      · rename_i b hb
        cases h
        exact ⟨Boolv b, s', by app; rw [hm]; dsimp only; rw [mono _ hb], .same (V.atom_refl (atomic_Boolv b))⟩
    · rename_i hne
      cs h
      rename_i res hr
      cases h
      obtain ⟨rfl, h2⟩ := gen _ hr
      refine ⟨x, s', ?_, .same h2⟩
      unfold bvlSem.do_app
      simp only [hr]
  | _ =>
    app_at h
    cs h
    rename_i res hr
    cases h
    obtain ⟨rfl, h2⟩ := gen _ hr
    exact ⟨x, s', by app; rw [hr], .same h2⟩

theorem sim_word (V : VR R F) {o : closLang.word_op}
    (hv : LIST_REL R vs vs') (h : do_app (.WordOp o) vs s = Rval (x, t)) :
    ∃ x' t', do_app (.WordOp o) vs' s' = Rval (x', t') ∧ Out R F s s' x t x' t' := by
  app_at h
  cs h
  rename_i res hr
  cases h
  have ha := do_word_app_atomic o vs x hr
  cases V.atoms ha.2 hv
  exact ⟨x, s', by app; rw [hr], .same (V.atom_refl ha.1)⟩

theorem sim_ffi (V : VR R F) (Q : RR R F s.refs s'.refs) (hf : s'.ffi = s.ffi) {n : mlstring.mlstring}
    (hv : LIST_REL R vs vs') (h : do_app (.FFI n) vs s = Rval (x, t)) :
    ∃ x' t', do_app (.FFI n) vs' s' = Rval (x', t') ∧ Out R F s s' x t x' t' := by
  app_at h
  cs h
  simp only [LR_cons, LR_nil, V.ptr] at hv
  obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, ⟨q', rfl, hq⟩, rfl⟩ := hv
  cs h
  rename_i h1 h2
  cs h
  rename_i hb
  cs h
  rename_i hc
  cases h
  exact ⟨bvlSem.Unit, _, by
    app; rw [Q.byte hp h1, Q.byte hq h2]; dsimp only; rw [if_neg hb, hf, hc], .upd _ _ _ _ _ hq (.byte _ _)⟩

theorem sim_thunk (V : VR R F) (Q : RR R F s.refs s'.refs) (hf : s'.ffi = s.ffi) {o : ast.thunk_op}
    (hv : LIST_REL R vs vs') (h : do_app (.ThunkOp o) vs s = Rval (x, t)) :
    ∃ x' t', do_app (.ThunkOp o) vs' s' = Rval (x', t') ∧ Out R F s s' x t x' t' := by
  app_at h
  cs h
  · simp only [LR_cons, LR_nil] at hv
    obtain ⟨y, _, rfl, hy, rfl⟩ := hv
    cs h
    rename_i hb
    cases h
    exact ⟨_, _, by app; rw [if_neg (thunk_bad V Q hy hb)], .alloc _ _ _ (.thunk _ _ _ hy)⟩
  · simp only [LR_cons, LR_nil, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, y, _, rfl, hy, rfl⟩ := hv
    cs h
    rename_i hc
    cs h
    rename_i hb
    cs h
    rename_i hl
    cases h
    obtain ⟨z, hz, _⟩ := Q.thunk hp hl
    exact ⟨bvlSem.Unit, _, by app; rw [if_neg hc, if_neg (thunk_bad V Q hy hb), hz, hf],
      .upd _ _ _ _ s.ffi hp (.thunk _ _ _ hy)⟩

theorem sim_block (V : VR R F) (Q : RR R F s.refs s'.refs) (ho : s'.ptr_eq_oracle = s.ptr_eq_oracle)
    {o : closLang.block_op} (h1 : ∀ ps, o ≠ .Build ps)
    (hv : LIST_REL R vs vs') (h : do_app (.BlockOp o) vs s = Rval (x, t)) :
    ∃ x' t', do_app (.BlockOp o) vs' s' = Rval (x', t') ∧ Out R F s s' x t x' t' := by
  have bl : ∀ b, Out R F s s' (Boolv b) s (Boolv b) s' := fun b => .same (V.atom_refl (atomic_Boolv b))
  have nm : ∀ b, Out R F s s' (.Number b) s (.Number b) s' := fun b => .same (V.atom_refl (atomic_Number b))
  cases o with
  | Build ps => exact absurd rfl (h1 ps)
  | Constant => app_at h; cases h
  | Cons tag =>
    app_at h; cases h
    exact ⟨.Block tag vs', s', by app, .same ((V.block _ _ _).2 ⟨_, rfl, hv⟩)⟩
  | ElemAt n =>
    app_at h
    cs h
    · simp only [LR_cons, LR_nil, V.ptr] at hv
      obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, rfl⟩ := hv
      cs h
      rename_i hl
      cs h
      rename_i hc
      cases h
      obtain ⟨ys, hy, hr⟩ := Q.val hp hl
      exact ⟨_, s', by app; rw [hy]; dsimp only; rw [if_pos (show n < LENGTH ys by rw [← LEN hr]; exact hc)],
        .same (LIST_REL_EL hr n hc)⟩
    · simp only [LR_cons, LR_nil, V.block] at hv
      obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, rfl⟩ := hv
      cs h
      rename_i hc
      cases h
      exact ⟨_, s', by app; rw [if_pos (LEN hr ▸ hc)], .same (LIST_REL_EL hr n hc)⟩
  | TagLenEq n l =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.block] at hv
    obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, rfl⟩ := hv
    cases h
    exact ⟨_, s', by app; rw [← LEN hr], bl _⟩
  | LenEq l =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.block] at hv
    obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, rfl⟩ := hv
    cases h
    exact ⟨_, s', by app; rw [← LEN hr], bl _⟩
  | TagEq n =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.block] at hv
    obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, rfl⟩ := hv
    cases h
    exact ⟨_, s', by app, bl _⟩
  | LengthBlock =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.block] at hv
    obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, rfl⟩ := hv
    cases h
    exact ⟨_, s', by app; rw [← LEN hr], nm _⟩
  | BoolTest =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil] at hv
    obtain ⟨y1, _, rfl, hy1, y2, _, rfl, hy2, rfl⟩ := hv
    cs h
    rename_i c1
    cs h
    rename_i c2
    cases h
    cases V.isBool hy1 c1
    cases V.isBool hy2 c2
    exact ⟨_, s', by app; rw [if_neg c1, if_neg c2], bl _⟩
  | BoolNot =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil] at hv
    obtain ⟨y1, _, rfl, hy1, rfl⟩ := hv
    rw [propext (V.bool_iff True hy1), propext (V.bool_iff False hy1)] at h
    split at h
    · rename_i c1
      cases h
      exact ⟨_, s', by app; rw [if_pos c1], bl _⟩
    · rename_i c1
      cs h
      rename_i c2
      cases h
      exact ⟨_, s', by app; rw [if_neg c1, if_pos c2], bl _⟩
  | BoundsCheckBlock =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.block, V.num] at hv
    obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, _, _, rfl, rfl, rfl⟩ := hv
    cases h
    exact ⟨_, s', by app; rw [← LEN hr], bl _⟩
  | ConsExtend tag =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.block, V.num] at hv
    obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, _, _, rfl, rfl, _, _, rfl, rfl, _, zs, rfl, rfl, hz⟩ := hv
    cs h
    rename_i hc
    cases h
    refine ⟨_, s', by
      app; rw [← LEN hr, ← LEN hz, if_neg hc], .same ?_⟩
    exact (V.block _ _ _).2 ⟨_, rfl, LIST_REL_append hz (LIST_REL_take _ (LIST_REL_drop _ hr))⟩
  | FromList n =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil] at hv
    obtain ⟨y1, _, rfl, hy1, rfl⟩ := hv
    cs h
    rename_i hl
    cases h
    obtain ⟨ys, hy, hr⟩ := V.lst _ _ _ hl hy1
    exact ⟨_, s', by app; rw [hy], .same ((V.block _ _ _).2 ⟨_, rfl, hr⟩)⟩
  | ListAppend =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil] at hv
    obtain ⟨y1, _, rfl, hy1, y2, _, rfl, hy2, rfl⟩ := hv
    cs h
    rename_i hl1 hl2
    cases h
    obtain ⟨ys, hy, hr⟩ := V.lst _ _ _ hl1 hy1
    obtain ⟨zs, hz, hr2⟩ := V.lst _ _ _ hl2 hy2
    exact ⟨_, s', by app; rw [hy, hz], .same (V.l2v _ _ (LIST_REL_append hr hr2))⟩
  | Equal =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil] at hv
    obtain ⟨y1, _, rfl, hy1, y2, _, rfl, hy2, rfl⟩ := hv
    rw [Q.cmp _ _ _ _ hy1 hy2] at h
    cs h
    rename_i hc
    cases h
    exact ⟨_, s', by app; rw [hc], bl _⟩
  | PolyCompare =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil] at hv
    obtain ⟨y1, _, rfl, hy1, y2, _, rfl, hy2, rfl⟩ := hv
    rw [Q.cmp _ _ _ _ hy1 hy2] at h
    cs h
    rename_i hc
    cases h
    exact ⟨_, s', by app; rw [hc], nm _⟩
  | PtrEqual =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil] at hv
    obtain ⟨y1, _, rfl, hy1, y2, _, rfl, hy2, rfl⟩ := hv
    rw [Q.cmp _ _ _ _ hy1 hy2] at h
    cs h
    rename_i hc
    cases h
    exact ⟨_, _, by app; rw [hc, ho], .orc _ (V.atom_refl (atomic_Boolv _))⟩
  | EqualConst p =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil] at hv
    obtain ⟨y1, _, rfl, hy1, rfl⟩ := hv
    cs h
    · cases (V.num _ _).1 hy1
      cases h
      exact ⟨_, s', by app, bl _⟩
    · cases (V.word _ _).1 hy1
      cases h
      exact ⟨_, s', by app, bl _⟩
    · obtain ⟨p', rfl, hp⟩ := (V.ptr _ _ _).1 hy1
      cs h
      rename_i hl
      cs h
      rename_i hc
      cases h
      exact ⟨_, s', by app; rw [Q.byte hp hl]; dsimp only; rw [if_pos hc], bl _⟩

theorem sim_mem (V : VR R F) (Q : RR R F s.refs s'.refs) (hf : s'.ffi = s.ffi)
    {o : closLang.mem_op} (h1 : o ≠ .ConcatByteVec) (h2 : o ≠ .FromListByte) (h3 : o ≠ .ToListByte)
    (hv : LIST_REL R vs vs') (h : do_app (.MemOp o) vs s = Rval (x, t)) :
    ∃ x' t', do_app (.MemOp o) vs' s' = Rval (x', t') ∧ Out R F s s' x t x' t' := by
  have bl : ∀ b, Out R F s s' (Boolv b) s (Boolv b) s' := fun b => .same (V.atom_refl (atomic_Boolv b))
  have nm : ∀ b, Out R F s s' (.Number b) s (.Number b) s' := fun b => .same (V.atom_refl (atomic_Number b))
  have un : Out R F s s' bvlSem.Unit s bvlSem.Unit s' := .same (V.nil _)
  cases o with
  | ConcatByteVec => exact absurd rfl h1
  | FromListByte => exact absurd rfl h2
  | ToListByte => exact absurd rfl h3
  | LengthByteVec => app_at h; cases h
  | DerefByteVec => app_at h; cases h
  | MutCons => app_at h; cases h
  | UpdateCons => app_at h; cases h
  | FinaliseCons => app_at h; cases h
  | Ref =>
    app_at h; cases h
    exact ⟨_, _, by app, .alloc _ _ _ (.val _ _ hv)⟩
  | Update =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.ptr, V.num] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, y, _, rfl, hy, rfl⟩ := hv
    cs h
    rename_i hl
    cs h
    rename_i hc
    cases h
    obtain ⟨ys, hys, hr⟩ := Q.val hp hl
    exact ⟨bvlSem.Unit, _, by
      app; rw [hys]; dsimp only; rw [← LEN hr, if_pos hc, hf],
      .upd _ _ _ _ s.ffi hp (.val _ _ (LIST_REL_set hy _ hr))⟩
  | El =>
    app_at h
    cs h
    · simp only [LR_cons, LR_nil, V.block, V.num] at hv
      obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, _, _, rfl, rfl, rfl⟩ := hv
      cs h
      rename_i hc
      cases h
      exact ⟨_, s', by app; rw [← LEN hr, if_pos hc], .same (LIST_REL_EL hr _ hc.2)⟩
    · simp only [LR_cons, LR_nil, V.ptr, V.num] at hv
      obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, rfl⟩ := hv
      cs h
      rename_i hl
      cs h
      rename_i hc
      cases h
      obtain ⟨ys, hys, hr⟩ := Q.val hp hl
      refine ⟨_, s', by
        app; rw [hys]; dsimp only; rw [← LEN hr, if_pos hc], .same (LIST_REL_EL hr _ ?_)⟩
      have := of_Num hc.1
      have := hc.2
      simp only [LENGTH] at this
      omega
  | Length =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, rfl⟩ := hv
    cs h
    rename_i hl
    cases h
    obtain ⟨ys, hys, hr⟩ := Q.val hp hl
    exact ⟨_, s', by app; rw [hys]; dsimp only; rw [← LEN hr], nm _⟩
  | LengthByte =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, rfl⟩ := hv
    cs h
    rename_i hl
    cases h
    exact ⟨_, s', by app; rw [Q.byte hp hl], nm _⟩
  | RefByte b =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.num] at hv
    obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := hv
    cs h
    rename_i hb
    cs h
    rename_i hc
    cases h
    exact ⟨_, _, by app; rw [if_neg hb, if_pos hc], .alloc _ _ _ (.byte _ _)⟩
  | RefArray =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.num] at hv
    obtain ⟨_, _, rfl, rfl, y, _, rfl, hy, rfl⟩ := hv
    cs h
    rename_i hc
    cases h
    exact ⟨_, _, by app; rw [if_pos hc], .alloc _ _ _ (.val _ _ (LIST_REL_REPLICATE hy _))⟩
  | ScanByte b =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.num, V.ptr] at hv
    obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, ⟨p', rfl, hp⟩, rfl⟩ := hv
    cs h
    rename_i hl
    cs h
    rename_i hc
    cases h
    exact ⟨_, s', by app; rw [Q.byte hp hl]; dsimp only; rw [if_pos hc], nm _⟩
  | DerefByte =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.num, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, rfl⟩ := hv
    cs h
    rename_i hl
    cs h
    rename_i hc
    cases h
    exact ⟨_, s', by app; rw [Q.byte hp hl]; dsimp only; rw [if_pos hc], nm _⟩
  | UpdateByte =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.num, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := hv
    cs h
    rename_i hl
    cs h
    rename_i hc
    cases h
    exact ⟨bvlSem.Unit, _, by app; rw [Q.byte hp hl]; dsimp only; rw [if_pos hc, hf],
      .upd _ _ _ _ s.ffi hp (.byte _ _)⟩
  | DerefBit =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.num, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, rfl⟩ := hv
    cs h
    rename_i hl
    cs h
    rename_i hc
    cases h
    exact ⟨_, s', by app; rw [Q.byte hp hl]; dsimp only; rw [if_pos hc], bl _⟩
  | UpdateBit =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.num, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, y, _, rfl, hy, rfl⟩ := hv
    cs h
    rename_i hl
    rw [propext (V.bool_iff True hy), propext (V.bool_iff False hy)] at h
    cs h
    rename_i hc
    cases h
    exact ⟨bvlSem.Unit, _, by app; rw [Q.byte hp hl]; dsimp only; rw [if_pos hc, hf],
      .upd _ _ _ _ s.ffi hp (.byte _ _)⟩
  | CopyWord b =>
    app_at h
    cs h
    · simp only [LR_cons, LR_nil, V.num, V.ptr, V.block] at hv
      obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, ⟨p', rfl, hp⟩,
        _, _, rfl, rfl, rfl⟩ := hv
      cs h
      rename_i hb
      cs h
      rename_i hl
      cs h
      rename_i hc
      cases h
      obtain ⟨zs, hzs, hz⟩ := Q.val hp hl
      obtain ⟨ds, hds, hd⟩ := copy_some hr hz hc
      exact ⟨bvlSem.Unit, _, by app; rw [if_neg hb, hzs]; dsimp only; rw [hds, hf],
        .upd _ _ _ _ s.ffi hp (.val _ _ hd)⟩
    · simp only [LR_cons, LR_nil, V.num, V.ptr, V.block] at hv
      obtain ⟨_, _, rfl, ⟨q', rfl, hq⟩, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, ⟨p', rfl, hp⟩,
        _, _, rfl, rfl, rfl⟩ := hv
      cs h
      rename_i hb
      cs h
      rename_i hl1 hl
      cs h
      rename_i hc
      cases h
      obtain ⟨ys, hys, hr⟩ := Q.val hq hl1
      obtain ⟨zs, hzs, hz⟩ := Q.val hp hl
      obtain ⟨ds, hds, hd⟩ := copy_some hr hz hc
      exact ⟨bvlSem.Unit, _, by app; rw [if_neg hb, hys, hzs]; dsimp only; rw [hds, hf],
        .upd _ _ _ _ s.ffi hp (.val _ _ hd)⟩
    · simp only [LR_cons, LR_nil, V.num, V.ptr, V.block] at hv
      obtain ⟨_, _, rfl, ⟨ys, rfl, hr⟩, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := hv
      cs h
      rename_i hb
      cs h
      rename_i hc
      cases h
      obtain ⟨ds, hds, hd⟩ := copy_none hr hc
      exact ⟨_, s', by app; rw [if_pos hb, hds], .same ((V.block _ _ _).2 ⟨_, rfl, hd⟩)⟩
    · simp only [LR_cons, LR_nil, V.num, V.ptr, V.block] at hv
      obtain ⟨_, _, rfl, ⟨q', rfl, hq⟩, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := hv
      cs h
      rename_i hb
      cs h
      rename_i hl
      cs h
      rename_i hc
      cases h
      obtain ⟨ys, hys, hr⟩ := Q.val hq hl
      obtain ⟨ds, hds, hd⟩ := copy_none hr hc
      exact ⟨_, s', by app; rw [if_pos hb, hys]; dsimp only; rw [hds], .same ((V.block _ _ _).2 ⟨_, rfl, hd⟩)⟩
  | CopyByte b =>
    app_at h
    cs h
    · simp only [LR_cons, LR_nil, V.num, V.ptr] at hv
      obtain ⟨_, _, rfl, ⟨q', rfl, hq⟩, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, ⟨p', rfl, hp⟩,
        _, _, rfl, rfl, rfl⟩ := hv
      cs h
      rename_i hb
      cs h
      rename_i hl1 hl
      cs h
      rename_i hc
      cases h
      exact ⟨bvlSem.Unit, _, by app; rw [if_neg hb, Q.byte hq hl1, Q.byte hp hl]; dsimp only; rw [hc, hf],
        .upd _ _ _ _ s.ffi hp (.byte _ _)⟩
    · simp only [LR_cons, LR_nil, V.num, V.ptr] at hv
      obtain ⟨_, _, rfl, ⟨q', rfl, hq⟩, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := hv
      cs h
      rename_i hb
      cs h
      rename_i hl
      cs h
      rename_i hc
      cases h
      exact ⟨_, _, by app; rw [if_pos hb, Q.byte hq hl]; dsimp only; rw [hc], .alloc _ _ _ (.byte _ _)⟩
  | StringCmp b c =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, ⟨q', rfl, hq⟩, rfl⟩ := hv
    cs h
    rename_i hl1 hl2
    cases h
    exact ⟨_, s', by app; rw [Q.byte hp hl1, Q.byte hq hl2], bl _⟩
  | XorByte =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.ptr] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, ⟨q', rfl, hq⟩, rfl⟩ := hv
    cs h
    rename_i hl1 hl2
    cs h
    rename_i hc
    cases h
    exact ⟨bvlSem.Unit, _, by app; rw [Q.byte hq hl1, Q.byte hp hl2]; dsimp only; rw [hc, hf],
      .upd _ _ _ _ s.ffi hp (.byte _ _)⟩
  | BoundsCheckArray =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.ptr, V.num] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, rfl⟩ := hv
    cs h
    rename_i hl
    cases h
    obtain ⟨ys, hys, hr⟩ := Q.val hp hl
    exact ⟨_, s', by app; rw [hys]; dsimp only; rw [← LEN hr], bl _⟩
  | BoundsCheckBit =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.ptr, V.num] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, rfl⟩ := hv
    cs h
    rename_i hl
    cases h
    exact ⟨_, s', by app; rw [Q.byte hp hl], bl _⟩
  | BoundsCheckByte b =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.ptr, V.num] at hv
    obtain ⟨_, _, rfl, ⟨p', rfl, hp⟩, _, _, rfl, rfl, rfl⟩ := hv
    cs h
    rename_i hl
    cases h
    exact ⟨_, s', by app; rw [Q.byte hp hl], bl _⟩
  | ConfigGC =>
    app_at h
    cs h
    simp only [LR_cons, LR_nil, V.num] at hv
    obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩ := hv
    cases h
    exact ⟨_, s', by app, un⟩

end

end Aux.M11PartA
