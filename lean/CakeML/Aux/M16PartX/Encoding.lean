import CakeML.Compiler.Bootstrap.Translation.FromLabProg

noncomputable section
open Classical HOL semanticPrimitives ml_translator std_prelude hol_baseProg
open AstProg explorerProg from_labProg
namespace Aux.M16PartX
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000


variable {α β : Type} {f : α → v} {r : α → v → Prop} {g : β → v} {s : β → v → Prop}

/-- The relation is the graph of a closure-free encoding. The comparison
    property is asymmetric so induction needs a bound on only one input. -/
structure Valid (f : α → v) (r : α → v → Prop) (x : α) : Prop where
  graph : ∀ w, r x w ↔ w = f x
  clean : no_closures (f x)
  compare : ∀ y, types_match (f x) (f y) ∧ (f x = f y → x = y)

theorem Valid.inj {x : α} (h : Valid f r x) (y : α) : f x = f y ↔ x = y :=
  ⟨(h.compare y).2, congrArg f⟩

theorem Valid.matching {x : α} (h : Valid f r x) (y : α) : types_match (f x) (f y) :=
  (h.compare y).1

theorem tagged {x y : α} {t i j : Nat} {a b : mlstring.mlstring} {xs ys : List v}
    (h : i = j → types_match_list xs ys ∧ (xs = ys → x = y)) :
    types_match (.Conv (some (.TypeStamp a t i)) xs) (.Conv (some (.TypeStamp b t j)) ys) ∧
      (v.Conv (some (.TypeStamp a t i)) xs = .Conv (some (.TypeStamp b t j)) ys → x = y) := by
  rw [types_match]
  refine ⟨⟨show t = t from rfl, fun e => (h ?_).1⟩, fun e => ?_⟩
  · cases e
    rfl
  · cases e
    exact (h rfl).2 rfl

/-- A constructor index determines the source constructor and its fields.
    This avoids comparing every pair of constructors separately. -/
def Describes (f : α → v) (t : Nat) (shape : Nat → α → List v → Prop) :=
  ∀ y, ∃ a i ys,
    f y = .Conv (some (.TypeStamp a t i)) ys ∧ shape i y ys

theorem compareFields {x : α} {t i : Nat} {a : mlstring.mlstring} {xs : List v}
    {shape : Nat → α → List v → Prop}
    (desc : Describes f t shape)
    (h : ∀ y ys, shape i y ys → types_match_list xs ys ∧ (xs = ys → x = y)) :
    ∀ y, types_match (.Conv (some (.TypeStamp a t i)) xs) (f y) ∧
      (v.Conv (some (.TypeStamp a t i)) xs = f y → x = y) := by
  intro y
  obtain ⟨b, j, ys, he, hs⟩ := desc y
  rw [he]
  exact tagged (fun hij => h y ys (hij.symm ▸ hs))

theorem cleanConv {a : Option stamp} {xs : List v} :
    no_closures (.Conv a xs) ↔ ∀ z ∈ xs, no_closures z := by rw [no_closures]

theorem validNum (x : Nat) : Valid NUM_v NUM x := by
  refine ⟨fun _ => Iff.rfl, by simp [NUM_v, no_closures], fun y => ?_⟩
  simp [NUM_v, types_match, lit_same_type]
  omega

theorem validInt (x : Int) : Valid INT_v INT x := by
  refine ⟨fun _ => Iff.rfl, by simp [INT_v, no_closures], fun y => ?_⟩
  simp [INT_v, types_match, lit_same_type]

theorem validString (x : mlstring.mlstring) : Valid STRING_v STRING_TYPE x := by
  refine ⟨fun _ => Iff.rfl, by simp [STRING_v, no_closures], fun y => ?_⟩
  simp [STRING_v, types_match, lit_same_type]

theorem validChar (x : char) : Valid CHAR_v CHAR x := by
  refine ⟨fun _ => Iff.rfl, by simp [CHAR_v, no_closures], fun y => ?_⟩
  simp [CHAR_v, types_match, lit_same_type]

theorem validUnit (x : Unit) : Valid UNIT_v UNIT_TYPE x := by
  refine ⟨fun _ => Iff.rfl, by simp [UNIT_v, no_closures], fun y => ?_⟩
  simp [UNIT_v, types_match, ctor_same_type, types_match_list]

theorem validBool (x : Prop) : Valid BOOL_v BOOL x := by
  refine ⟨fun _ => Iff.rfl, ?_, fun y => ?_⟩
  · unfold BOOL_v Boolv
    split <;> simp [no_closures]
  · by_cases hx : x <;> by_cases hy : y <;>
      simp [BOOL_v, Boolv, hx, hy, types_match, ctor_same_type, same_type, types_match_list]

theorem validWord8 (x : word8) : Valid WORD_v WORD x := by
  have eq (a : word8) : WORD_v a = .Litv (.Word8 a) := by
    simp [WORD_v, Aux.dimindex_8, w2w, n2w, w2n]
  refine ⟨fun w => by simp [WORD, Aux.dimindex_8], by simp [eq, no_closures], fun y => ?_⟩
  simp [eq, types_match, lit_same_type]

theorem validWord64 (x : word64) : Valid WORD_v WORD x := by
  have eq (a : word64) : WORD_v a = .Litv (.Word64 a) := by
    simp [WORD_v, Aux.dimindex_64, w2w, n2w, w2n]
  refine ⟨fun w => by simp [WORD, Aux.dimindex_64], by simp [eq, no_closures], fun y => ?_⟩
  simp [eq, types_match, lit_same_type]

theorem validPair {a : α} {b : β} (ha : Valid f r a) (hb : Valid g s b) :
    Valid (PAIR_v f g) (PAIR_TYPE r s) (a,b) := by
  refine ⟨fun w => ?_, ?_, ?_⟩
  · simp [PAIR_TYPE, PAIR_v, ha.graph, hb.graph]
  · simp [PAIR_v, cleanConv, ha.clean, hb.clean]
  · rintro ⟨c,d⟩
    simp [PAIR_v, types_match, ctor_same_type, types_match_list, ha.matching, hb.matching,
      ha.inj, hb.inj]

theorem validOption (o : Option α) (h : ∀ a, o = some a → Valid f r a) :
    Valid (OPTION_v f) (OPTION_TYPE r) o := by
  cases o with
  | none =>
    refine ⟨fun _ => Iff.rfl, by simp [OPTION_v, cleanConv], fun y => ?_⟩
    cases y <;> simp [OPTION_v, types_match, ctor_same_type, same_type, types_match_list]
  | some x =>
    have hx := h x rfl
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [OPTION_TYPE, OPTION_v, hx.graph]
    · simp [OPTION_v, cleanConv, hx.clean]
    · cases y <;> simp [OPTION_v, types_match, ctor_same_type, same_type, types_match_list,
        hx.matching, hx.inj]

theorem validList (l : List α) (h : ∀ a ∈ l, Valid f r a) :
    Valid (LIST_v f) (LIST_TYPE r) l := by
  induction l with
  | nil =>
    refine ⟨fun _ => Iff.rfl, by simp [LIST_v, cleanConv], fun y => ?_⟩
    cases y <;> simp [LIST_v, types_match, ctor_same_type, same_type, types_match_list]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [LIST_TYPE, LIST_v, hx.graph, ht.graph]
    · simp [LIST_v, cleanConv, hx.clean, ht.clean]
    · cases y <;> simp [LIST_v, types_match, ctor_same_type, same_type, types_match_list,
        hx.matching, hx.inj, ht.matching, ht.inj]

theorem validTree (a : spt α) (h : ∀ x, Valid f r x) :
    Valid (SPTREE_SPT_v f) (SPTREE_SPT_TYPE r) a := by
  induction a with
  | LN =>
    refine ⟨fun _ => Iff.rfl, by simp [SPTREE_SPT_v, cleanConv], fun y => ?_⟩
    cases y <;> simp [SPTREE_SPT_v, types_match, ctor_same_type, same_type, types_match_list]
  | LS x =>
    have hx := h x
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SPTREE_SPT_TYPE, SPTREE_SPT_v, hx.graph]
    · simp [SPTREE_SPT_v, cleanConv, hx.clean]
    · cases y <;> simp [SPTREE_SPT_v, types_match, ctor_same_type, same_type, types_match_list,
        hx.matching, hx.inj]
  | BN a b ha hb =>
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SPTREE_SPT_TYPE, SPTREE_SPT_v, ha.graph, hb.graph]
    · simp [SPTREE_SPT_v, cleanConv, ha.clean, hb.clean]
    · cases y <;> simp [SPTREE_SPT_v, types_match, ctor_same_type, same_type, types_match_list,
        ha.matching, hb.matching, ha.inj, hb.inj]
  | BS a x b ha hb =>
    have hx := h x
    refine ⟨fun w => ?_, ?_, fun y => ?_⟩
    · simp [SPTREE_SPT_TYPE, SPTREE_SPT_v, ha.graph, hx.graph, hb.graph, ← and_assoc]
    · simp [SPTREE_SPT_v, cleanConv, ha.clean, hx.clean, hb.clean]
    · cases y <;> simp [SPTREE_SPT_v, types_match, ctor_same_type, same_type, types_match_list,
        ha.matching, hx.matching, hb.matching, ha.inj, hx.inj, hb.inj]

end Aux.M16PartX
