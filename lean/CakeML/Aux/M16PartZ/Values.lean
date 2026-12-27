import CakeML.Basis.AstProg
import CakeML.Aux.PartA.Basic

noncomputable section
namespace Aux.M16PartZ
open HOL semanticPrimitives std_prelude AstProg
open ml_translator hiding Eq And
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

variable {α β : Type} {f : α → v} {g : β → v} {R : α → v → Prop} {S : β → v → Prop}

/-- A canonical, closure-free encoding with equality and type comparison. -/
structure Good (f : α → v) (R : α → v → Prop) (x : α) : Prop where
  graph : ∀ u, R x u ↔ u = f x
  closed : no_closures (f x)
  compare : ∀ y, (f x = f y ↔ x = y) ∧ types_match (f x) (f y)

theorem Good.eq {x : α} (h : Good f R x) (y : α) : f x = f y ↔ x = y := (h.compare y).1
theorem Good.matches {x : α} (h : Good f R x) (y : α) : types_match (f x) (f y) := (h.compare y).2

theorem equality (h : ∀ x, Good f R x) : EqualityType R := by
  unfold EqualityType
  simp only [fun x => (h x).graph]
  exact ⟨fun x u e => e.symm ▸ (h x).closed,
    fun x u y w ⟨e,d⟩ => by subst u w; exact (h x).eq y,
    fun x u y w ⟨e,d⟩ => by subst u w; exact (h x).matches y⟩

theorem goodSTRING (x : mlstring.mlstring) : Good STRING_v STRING_TYPE x := by
  constructor <;> simp [STRING_TYPE, STRING_v, no_closures, types_match, lit_same_type]

theorem goodCHAR (x : char) : Good CHAR_v CHAR x := by
  constructor <;> simp [CHAR, CHAR_v, no_closures, types_match, lit_same_type]

theorem goodINT (x : Int) : Good INT_v INT x := by
  constructor <;> simp [INT, INT_v, no_closures, types_match, lit_same_type]

theorem goodNUM (x : Nat) : Good NUM_v NUM x := by
  constructor <;> simp [NUM, NUM_v, no_closures, types_match, lit_same_type, Int.ofNat_inj]

theorem goodW8 (x : word8) : Good WORD_v WORD x := by
  have hw (z : word8) : WORD_v z = Litv (.Word8 z) := by
    simp [WORD_v, _root_.Aux.dimindex_8, w2w, n2w, w2n]
  constructor <;> simp [WORD, _root_.Aux.dimindex_8, hw, no_closures, types_match, lit_same_type]

theorem goodW64 (x : word64) : Good WORD_v WORD x := by
  have hw (z : word64) : WORD_v z = Litv (.Word64 z) := by
    simp [WORD_v, _root_.Aux.dimindex_64, w2w, n2w, w2n]
  constructor <;> simp [WORD, _root_.Aux.dimindex_64, hw, no_closures, types_match, lit_same_type]

theorem goodList (h : ∀ x, Good f R x) (xs : List α) : Good (LIST_v f) (LIST_TYPE R) xs := by
  induction xs with
  | nil =>
    constructor
    · simp [LIST_TYPE, LIST_v]
    · simp [LIST_v, no_closures]
    · intro ys; cases ys <;> simp [LIST_v, no_closures, types_match, types_match_list, ctor_same_type, same_type]
  | cons x xs ih =>
    have hx := h x
    constructor
    · simp [LIST_TYPE, LIST_v, hx.graph, ih.graph]
    · simp [LIST_v, no_closures, hx.closed, ih.closed]
    · intro ys; cases ys <;>
        simp [LIST_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, hx.eq, ih.eq, hx.matches, ih.matches]

theorem goodPair (h : ∀ x, Good f R x) (k : ∀ y, Good g S y) (p : α × β) :
    Good (PAIR_v f g) (PAIR_TYPE R S) p := by
  rcases p with ⟨x,y⟩
  have hx := h x
  have hy := k y
  constructor
  · simp [PAIR_TYPE, PAIR_v, hx.graph, hy.graph]
  · simp [PAIR_v, no_closures, hx.closed, hy.closed]
  · rintro ⟨u,w⟩
    simp [PAIR_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, hx.eq, hy.eq, hx.matches, hy.matches]

theorem goodOption (h : ∀ x, Good f R x) (x : Option α) :
    Good (OPTION_v f) (OPTION_TYPE R) x := by
  cases x <;> constructor
  all_goals
    try (intro y; guard_hyp y : Option α; cases y)
  all_goals simp [OPTION_TYPE, OPTION_v, no_closures, types_match, types_match_list, ctor_same_type, same_type, fun a => (h a).graph,
    fun a => (h a).closed, fun a => (h a).eq, fun a => (h a).matches]

end Aux.M16PartZ
