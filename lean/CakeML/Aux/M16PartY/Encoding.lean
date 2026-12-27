import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg

noncomputable section
namespace Aux.M16PartY
open HOL mlstring semanticPrimitives ml_translator ml_hol_kernel_funsProg

variable {α β : Type}

structure Good (f : α → v) (x : α) : Prop where
  nc : no_closures (f x)
  eq : ∀ y, f x = f y ↔ x = y
  tm : ∀ y, types_match (f x) (f y)

theorem encoding {f : α → v} {r : α → v → Prop}
    (hr : ∀ x u, r x u ↔ u = f x) (h : ∀ x, Good f x) : EqualityType r := by
  constructor
  · intro x u hu
    rw [(hr x u).mp hu]
    exact (h x).nc
  constructor
  · rintro x u y w ⟨hu, hw⟩
    rw [(hr x u).mp hu, (hr y w).mp hw]
    exact (h x).eq y
  · rintro x u y w ⟨hu, hw⟩
    rw [(hr x u).mp hu, (hr y w).mp hw]
    exact (h x).tm y

theorem tmConv (a b : Option stamp) (xs ys : List v) :
    types_match (Conv a xs) (Conv b ys) ↔
      ctor_same_type a b ∧ (a = b → types_match_list xs ys) := by
  rw [types_match]

theorem tmString (x y : mlstring) : types_match (STRING_v x) (STRING_v y) := by
  simp [STRING_v, types_match, lit_same_type]

theorem strEq (x y : mlstring) : STRING_v x = STRING_v y ↔ x = y := by
  simp [STRING_v]

theorem tmNum (x y : Nat) : types_match (NUM_v x) (NUM_v y) := by
  simp [NUM_v, types_match, lit_same_type]

theorem numEq (x y : Nat) : NUM_v x = NUM_v y ↔ x = y := by
  simp [NUM_v]
  exact Int.ofNat_inj

theorem listGood {f : α → v} (xs : List α) (h : ∀ x ∈ xs, Good f x) :
    Good (LIST_v f) xs := by
  induction xs with
  | nil =>
    constructor
    · simp [LIST_v, no_closures]
    all_goals intro ys; cases ys <;>
      simp [LIST_v, types_match, types_match_list, ctor_same_type, same_type]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    constructor
    · simp [LIST_v, no_closures, hx.nc, ht.nc]
    all_goals intro ys; cases ys <;>
      simp [LIST_v, types_match, types_match_list, ctor_same_type, same_type,
        hx.eq, ht.eq, hx.tm, ht.tm]

theorem listRel {f : α → v} {r : α → v → Prop} (hr : ∀ x u, r x u ↔ u = f x)
    (xs : List α) (u : v) : LIST_TYPE r xs u ↔ u = LIST_v f xs := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih => simp [LIST_TYPE, LIST_v, hr, ih]

theorem listMap (f : α → v) (xs : List α) : LIST_v id (xs.map f) = LIST_v f xs := by
  induction xs <;> simp_all [LIST_v]

theorem tyGood (x : holSyntax.type) : Good TYPE_v x := by
  cases x with
  | Tyvar n =>
    constructor
    · simp [TYPE_v, no_closures, STRING_v]
    all_goals intro y; cases y <;>
      simp [TYPE_v, strEq, tmString, tmConv, types_match_list, ctor_same_type, same_type]
  | Tyapp n xs =>
    have ht := listGood (f := TYPE_v) xs (fun a ha => tyGood a)
    constructor
    · simp [TYPE_v, listMap, no_closures, STRING_v, ht.nc]
    all_goals intro y; cases y <;>
      simp [TYPE_v, listMap, strEq, tmString, tmConv, types_match_list, ctor_same_type, same_type,
        ht.eq, ht.tm]
termination_by sizeOf x
decreasing_by
  have := List.sizeOf_lt_of_mem ha
  simp
  omega

def termVal : holSyntax.term → v
  | .Var n t => Conv (some (TypeStamp (mlit "Var") 42 0)) [STRING_v n, TYPE_v t]
  | .Const n t => Conv (some (TypeStamp (mlit "Const") 42 1)) [STRING_v n, TYPE_v t]
  | .Comb a b => Conv (some (TypeStamp (mlit "Comb") 42 2)) [termVal a, termVal b]
  | .Abs a b => Conv (some (TypeStamp (mlit "Abs") 42 3)) [termVal a, termVal b]

theorem termRel (x : holSyntax.term) (u : v) : TERM_TYPE x u ↔ u = termVal x := by
  induction x generalizing u <;> simp_all [TERM_TYPE, STRING_TYPE, TYPE_TYPE, termVal]

theorem termGood (x : holSyntax.term) : Good termVal x := by
  induction x with
  | Var n t | Const n t =>
    constructor
    · simp [termVal, no_closures, STRING_v, (tyGood t).nc]
    all_goals intro y; cases y <;>
      simp [termVal, strEq, tmString, tmConv, types_match_list, ctor_same_type, same_type,
        (tyGood t).eq, (tyGood t).tm]
  | Comb a b ha hb | Abs a b ha hb =>
    constructor
    · simp [termVal, no_closures, ha.nc, hb.nc]
    all_goals intro y; cases y <;>
      simp [termVal, tmConv, types_match_list, ctor_same_type, same_type,
        ha.eq, hb.eq, ha.tm, hb.tm]

theorem allListGood {f : α → v} (h : ∀ x, Good f x) (xs : List α) : Good (LIST_v f) xs :=
  listGood xs fun x _ => h x

theorem pairGood {f : α → v} {g : β → v} (hf : ∀ x, Good f x) (hg : ∀ x, Good g x)
    (p : α × β) : Good (PAIR_v f g) p := by
  obtain ⟨x, y⟩ := p
  constructor
  · simp [PAIR_v, no_closures, (hf x).nc, (hg y).nc]
  all_goals rintro ⟨a,b⟩ <;>
    simp [PAIR_v, tmConv, ctor_same_type, types_match_list, (hf x).eq, (hg y).eq,
      (hf x).tm, (hg y).tm]

theorem termListGood (xs : List holSyntax.term) : Good (LIST_v termVal) xs := allListGood termGood xs

def thmVal : holKernel.thm → v
  | .Sequent xs x => Conv (some (TypeStamp (mlit "Sequent") 43 0)) [LIST_v termVal xs, termVal x]

theorem thmRel (x : holKernel.thm) (u : v) : THM_TYPE x u ↔ u = thmVal x := by
  cases x
  simp [THM_TYPE, thmVal, termRel, listRel termRel]

theorem thmGood (x : holKernel.thm) : Good thmVal x := by
  cases x with
  | Sequent xs t =>
    constructor
    · simp [thmVal, no_closures, (termListGood xs).nc, (termGood t).nc]
    all_goals intro y; cases y <;>
      simp [thmVal, tmConv, ctor_same_type, same_type, types_match_list,
        (termListGood xs).eq, (termListGood xs).tm, (termGood t).eq, (termGood t).tm]

theorem pairRel (x : mlstring × holSyntax.term) (u : v) :
    PAIR_TYPE STRING_TYPE TERM_TYPE x u ↔ u = PAIR_v STRING_v termVal x := by
  simp [PAIR_TYPE, PAIR_v, STRING_TYPE, termRel]

theorem strGood (x : mlstring) : Good STRING_v x :=
  ⟨by simp [STRING_v, no_closures], strEq x, tmString x⟩

theorem specGood (xs : List (mlstring × holSyntax.term)) :
    Good (LIST_v (PAIR_v STRING_v termVal)) xs :=
  allListGood (pairGood strGood termGood) xs

def updateVal : holSyntax.update → v
  | .ConstSpec xs t => Conv (some (TypeStamp (mlit "Constspec") 44 0))
      [LIST_v (PAIR_v STRING_v termVal) xs, termVal t]
  | .TypeDefn a t b c => Conv (some (TypeStamp (mlit "Typedefn") 44 1))
      [STRING_v a, termVal t, STRING_v b, STRING_v c]
  | .NewType a n => Conv (some (TypeStamp (mlit "Newtype") 44 2)) [STRING_v a, NUM_v n]
  | .NewConst a t => Conv (some (TypeStamp (mlit "Newconst") 44 3)) [STRING_v a, TYPE_v t]
  | .NewAxiom t => Conv (some (TypeStamp (mlit "Newaxiom") 44 4)) [termVal t]

theorem updateRel (x : holSyntax.update) (u : v) : UPDATE_TYPE x u ↔ u = updateVal x := by
  cases x <;>
    simp [UPDATE_TYPE, updateVal, listRel pairRel, termRel, STRING_TYPE, NUM, TYPE_TYPE]
  constructor
  · rintro ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  · intro h
    exact ⟨_, _, _, _, h, rfl, rfl, rfl, rfl⟩

theorem updateGood (x : holSyntax.update) : Good updateVal x := by
  have hnc := fun x => (termGood x).nc
  have htm := fun x => (termGood x).tm
  have heq := fun x => (termGood x).eq
  have tnc := fun x => (tyGood x).nc
  have ttm := fun x => (tyGood x).tm
  have teq := fun x => (tyGood x).eq
  have snc := fun x => (specGood x).nc
  have stm := fun x => (specGood x).tm
  have seq := fun x => (specGood x).eq
  cases x <;> constructor
  all_goals first
    | solve | simp [updateVal, no_closures, STRING_v, NUM_v, hnc, tnc, snc]
    | intro y; cases y <;>
        simp [updateVal, tmConv, ctor_same_type, same_type, types_match_list,
          strEq, tmString, numEq, tmNum, heq, htm, teq, ttm, seq, stm]

end Aux.M16PartY
