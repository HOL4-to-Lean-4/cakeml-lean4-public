import CakeML.Prelude.BalancedMap
import CakeML.Prelude.BasisSizes

noncomputable section
open Classical
namespace mlset
open HOL balanced_map
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Datatype: mlset = Set ('a -> 'a -> ordering) (('a,one) balanced_map) -/
structure mlset (α : Type) where
  Set ::
  cmp : C α
  tree : Tree α Unit
  deriving Nonempty
export mlset (Set)
/- HOL4: ∀cmp. mlset$empty cmp = mlset$Set cmp empty -/
def empty (c : C α) := Set c Tip
/- HOL4: ∀cmp x. mlset$singleton cmp x = mlset$Set cmp (singleton x ()) -/
def singleton (c : C α) (x : α) := Set c (balanced_map.singleton x ())
/- HOL4: ∀x cmp s. mlset$member x (mlset$Set cmp s) ⇔ member cmp x s -/
def member (x : α) (s : mlset α) := balanced_map.member s.cmp x s.tree
/- HOL4: ∀x cmp s. mlset$insert x (mlset$Set cmp s) = mlset$Set cmp (insert cmp x () s) -/
def insert (x : α) (s : mlset α) := Set s.cmp (balanced_map.insert s.cmp x () s.tree)
/- HOL4: ∀x cmp s. mlset$delete x (mlset$Set cmp s) = mlset$Set cmp (delete cmp x s) -/
def delete [Nonempty α] (x : α) (s : mlset α) := Set s.cmp (balanced_map.delete s.cmp x s.tree)
/- HOL4: mlset$union (mlset$Set cmp s) (mlset$Set v0 t) = mlset$Set cmp (union cmp s t) -/
def union (s t : mlset α) := Set s.cmp (balanced_map.union s.cmp s.tree t.tree)
/- HOL4: mlset$isSubset (mlset$Set cmp s) (mlset$Set v0 t) ⇔ isSubmapOf cmp s t -/
def isSubset (s t : mlset α) := isSubmapOf s.cmp s.tree t.tree
/- HOL4: mlset$compare (mlset$Set cmp s) (mlset$Set v0 t) = compare cmp (λx y. Equal) s t -/
def compare (s t : mlset α) := balanced_map.compare s.cmp (fun _ _ => EQUAL) s.tree t.tree
/- HOL4: ∀f cmp s. mlset$all f (mlset$Set cmp s) ⇔ every (λk _0. f k) s -/
def all (p : α → Prop) (s : mlset α) := every (fun x _ => p x) s.tree
/- HOL4: ∀f cmp s. mlset$exists f (mlset$Set cmp s) ⇔ exists (λk _0. f k) s -/
def «exists» (p : α → Prop) (s : mlset α) := balanced_map.exists (fun x _ => p x) s.tree
/- HOL4: ∀f cmp v0 s.
    mlset$translate f cmp (mlset$Set v0 s) = mlset$Set cmp (foldrWithKey (λk _0 t. insert cmp (f k) () t) empty s) -/
def translate (f : α → β) (c : C β) (s : mlset α) := Set c (foldrWithKey (fun k _ => balanced_map.insert c (f k) ()) Tip s.tree)
/- HOL4: ∀f cmp s. mlset$map f (mlset$Set cmp s) = mlset$translate f cmp (mlset$Set cmp s) -/
def map (f : α → α) (s : mlset α) := translate f s.cmp s
/- HOL4: ∀f cmp s. mlset$filter f (mlset$Set cmp s) = mlset$Set cmp (filterWithKey (λk (). f k) s) -/
def filter [Nonempty α] (p : α → Prop) (s : mlset α) := Set s.cmp (filterWithKey (fun k _ => p k) s.tree)
/- HOL4: ∀cmp xs. mlset$fromList cmp xs = mlset$Set cmp (FOLDL (λt k. insert cmp k () t) empty xs) -/
def fromList (c : C α) (xs : List α) := Set c (xs.foldl (fun t k => balanced_map.insert c k () t) Tip)
/- HOL4: ∀cmp s. mlset$null (mlset$Set cmp s) ⇔ null s -/
def null (s : mlset α) := balanced_map.null s.tree
/- HOL4: ∀cmp s. mlset$size (mlset$Set cmp s) = size s -/
def size (s : mlset α) := balanced_map.size s.tree
/- HOL4: ∀cmp s. mlset$toList (mlset$Set cmp s) = foldrWithKey (λk _0 xs. k::xs) [] s -/
def toList (s : mlset α) := foldrWithKey (fun k _ xs => k::xs) [] s.tree
/- HOL4: ∀f e cmp s. mlset$fold f e (mlset$Set cmp s) = foldrWithKey (λk _0 t. f k t) e s -/
def fold (f : α → β → β) (e : β) (s : mlset α) := foldrWithKey (fun k _ => f k) e s.tree
/- HOL4: ∀a0 a1 f. mlset_CASE (mlset$Set a0 a1) f = f a0 a1 -/
def mlset_CASE {ρ : Type} (z : mlset α) (h0 : (C α) → (Tree α Unit) → ρ) : ρ :=
  match z with
  | .Set x0 x1 => h0 x0 x1
/- HOL4: ∀f0 a0 a1. mlset$mlset_size f0 (mlset$Set a0 a1) = 1 + balanced_map_size f0 one_size a1 -/
/- HOL4: ∀f0 a0 a1. mlset$mlset_size f0 (mlset$Set a0 a1) = 1 + balanced_map_size f0 one_size a1 -/
def mlset_size (f0 : α → Nat) : mlset α → Nat
  | .Set x0 x1 => 1 + balanced_map_size f0 one_size x1
/- HOL4: (∀a. mlset$mlset_ABS (mlset$mlset_REP a) = a) ∧ ∀r. (λx. T) r ⇔ mlset$mlset_REP (mlset$mlset_ABS r) = r -/
private structure mlsetBij (α : Type) where
  abs : ((C α) × (Tree α Unit)) → mlset α
  rep : mlset α → ((C α) × (Tree α Unit))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def mlsetFrom {α : Type} : ((C α) × (Tree α Unit)) → mlset α
  | (x0,x1) => .Set x0 x1
private def mlsetTo {α : Type} : mlset α → ((C α) × (Tree α Unit))
  | .Set x0 x1 => (x0,x1)
private def mlsetChoice (α : Type) : mlsetBij α :=
  Classical.choice ⟨⟨mlsetFrom, mlsetTo, by intro x; cases x <;> rfl, by
    intro y
    repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _›
  ⟩⟩
/- HOL4: (∀a. mlset$mlset_ABS (mlset$mlset_REP a) = a) ∧ ∀r. (λx. T) r ⇔ mlset$mlset_REP (mlset$mlset_ABS r) = r -/
def mlset_ABS := (mlsetChoice α).abs
/- HOL4: (∀a. mlset$mlset_ABS (mlset$mlset_REP a) = a) ∧ ∀r. (λx. T) r ⇔ mlset$mlset_REP (mlset$mlset_ABS r) = r -/
def mlset_REP := (mlsetChoice α).rep
/- HOL4: mlset$mlset_CONS = mlset$mlset_ABS -/
/- HOL4: mlset$mlset_CONS = mlset$mlset_ABS -/
def mlset_CONS := (mlsetChoice α).abs

end mlset
