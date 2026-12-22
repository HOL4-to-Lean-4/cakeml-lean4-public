import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Toto
noncomputable section
namespace balanced_map
open HOL Classical
variable {α β γ κ : Type}
/- HOL4: balanced_map$balanced_map -/
inductive balanced_map (α β : Type) where
  | Tip
  | Bin : Nat → α → β → balanced_map α β → balanced_map α β → balanced_map α β
  deriving Nonempty
export balanced_map (Bin Tip)
abbrev C (α : Type) := α → α → ordering
abbrev Tree := balanced_map
/- HOL4: balanced_map$size -/
def size : Tree α β → Nat
  | .Tip => 0
  | .Bin n .. => n
/- HOL4: balanced_map$empty -/
def empty : Tree α β := Tip
/- HOL4: balanced_map$null -/
def null (t : Tree α β) := t = Tip
/- HOL4: balanced_map$singleton -/
def singleton (x : α) (a : β) := Bin 1 x a Tip Tip
/- HOL4: balanced_map$bin -/
def bin (x : α) (a : β) (l r : Tree α β) := Bin (1+size l+size r) x a l r
/- HOL4: balanced_map$ratio -/
def ratio := 2
/- HOL4: balanced_map$delta -/
def delta := 3
/- HOL4: balanced_map$lookup -/
def lookup (c : κ → α → ordering) (x : κ) : Tree α β → Option β
  | .Tip => none
  | .Bin _ y b l r => match c x y with
    | .LESS => lookup c x l
    | .GREATER => lookup c x r
    | .EQUAL => some b
/- HOL4: balanced_map$member -/
def member (c : κ → α → ordering) (x : κ) (t : Tree α β) := lookup c x t ≠ none
/- HOL4: balanced_map$key_set -/
def key_set (c : α → κ → ordering) (k : α) : set κ := fun x => c k x = EQUAL
/- HOL4: balanced_map$to_fmap -/
def to_fmap (c : α → κ → ordering) : Tree α β → fmap (set κ) β
  | .Tip => FEMPTY
  | .Bin _ k v l r => FUPDATE (FUNION (to_fmap c l) (to_fmap c r)) (key_set c k,v)
/- HOL4: balanced_map$foldrWithKey -/
def foldrWithKey (f : α → β → γ → γ) (z : γ) : Tree α β → γ
  | .Tip => z
  | .Bin _ x a l r => foldrWithKey f (f x a (foldrWithKey f z r)) l
/- HOL4: balanced_map$toAscList -/
def toAscList (t : Tree α β) := foldrWithKey (fun k v l => (k,v)::l) [] t
/- HOL4: balanced_map$balanced_mapMAP -/
def balanced_mapMAP (f : α → κ) (g : β → γ) : Tree α β → Tree κ γ
  | .Tip => Tip
  | .Bin n k v l r => Bin n (f k) (g v) (balanced_mapMAP f g l) (balanced_mapMAP f g r)
/- HOL4: balanced_map$balanced_mapSET1 -/
def balanced_mapSET1 (t : Tree α β) : set α := fun k => ∃ v, (k,v) ∈ toAscList t
/- HOL4: balanced_map$balanced_mapSET2 -/
def balanced_mapSET2 (t : Tree α β) : set β := fun v => ∃ k, (k,v) ∈ toAscList t
/- HOL4: balanced_map$every -/
def every (p : α → β → Prop) (t : Tree α β) := ∀ z ∈ toAscList t, p z.1 z.2
/- HOL4: balanced_map$«exists» -/
def «exists» (p : α → β → Prop) (t : Tree α β) := ∃ z ∈ toAscList t, p z.1 z.2
/- HOL4: balanced_map$invariant -/
def invariant (c : C α) : Tree α β → Prop
  | .Tip => True
  | .Bin n x _ l r =>
    n = 1 + size l + size r ∧ (size l + size r ≤ 1 ∨ (size l ≤ delta * size r ∧ size r ≤ delta * size l)) ∧
    every (fun k _ => c x k = GREATER) l ∧ every (fun k _ => c x k = LESS) r ∧ invariant c l ∧ invariant c r
/- HOL4: balanced_map$mapWithKey -/
def mapWithKey (f : α → β → γ) : Tree α β → Tree α γ
  | .Tip => Tip
  | .Bin n k v l r => Bin n k (f k v) (mapWithKey f l) (mapWithKey f r)
/- HOL4: balanced_map$map -/
def map (f : β → γ) (t : Tree α β) := mapWithKey (fun _ => f) t
/- HOL4: balanced_map$balanceL -/
def balanceL (x : α) (a : β) (l r : Tree α β) : Tree α β :=
  match l with
  | .Tip => bin x a l r
  | .Bin n y b s t =>
    if r = Tip ∨ n > delta * size r then
      match s,t with
      | .Tip,.Tip => if r = Tip then (Bin (2) x a l r) else Tip
      | .Tip,.Bin _ z d .. => if r = Tip then (Bin (3) z d (singleton y b) (singleton x a)) else Tip
      | .Bin ..,.Tip => if r = Tip then (Bin (3) y b s (singleton x a)) else Tip
      | .Bin ..,.Bin _ z d u v =>
        if size t < ratio * size s then
          (Bin (1+n+size r) y b s (Bin (1+size t+size r) x a t r))
        else (Bin (1+n+size r) z d (Bin (1+size s+size u) y b s u) (Bin (1+size v+size r) x a v r))
    else bin x a l r
/- HOL4: balanced_map$insertMin -/
def insertMin (x : α) (a : β) : Tree α β → Tree α β
  | .Tip => singleton x a
  | .Bin _ y b l r => balanceL y b (insertMin x a l) r
/- HOL4: balanced_map$balanceR -/
def balanceR (x : α) (a : β) (l r : Tree α β) : Tree α β :=
  match r with
  | .Tip => bin x a l r
  | .Bin n y b t s =>
    if l = Tip ∨ n > delta * size l then
      match s,t with
      | .Tip,.Tip => if l = Tip then (Bin (2) x a l r) else Tip
      | .Tip,.Bin _ z d .. => if l = Tip then (Bin (3) z d (singleton x a) (singleton y b)) else Tip
      | .Bin ..,.Tip => if l = Tip then (Bin (3) y b (singleton x a) s) else Tip
      | .Bin ..,.Bin _ z d v u =>
        if size t < ratio * size s then
          (Bin (1+n+size l) y b (Bin (1+size t+size l) x a l t) s)
        else (Bin (1+n+size l) z d (Bin (1+size v+size l) x a l v) (Bin (1+size s+size u) y b u s))
    else bin x a l r
/- HOL4: balanced_map$deleteFindMin -/
def deleteFindMin [Nonempty α] [Nonempty β] : Tree α β → (α × β) × Tree α β
  | .Tip => (HOL.ARB,Tip)
  | .Bin _ x a l r =>
    if l = Tip then ((x,a),r) else
    let p := deleteFindMin l
    (p.1,balanceR x a p.2 r)
/- HOL4: balanced_map$insertMax -/
def insertMax (x : α) (a : β) : Tree α β → Tree α β
  | .Tip => singleton x a
  | .Bin _ y b l r => balanceR y b l (insertMax x a r)
/- HOL4: balanced_map$deleteFindMax -/
def deleteFindMax [Nonempty α] [Nonempty β] : Tree α β → (α × β) × Tree α β
  | .Tip => (HOL.ARB,Tip)
  | .Bin _ x a l r =>
    if r = Tip then ((x,a),l) else
    let p := deleteFindMax r
    (p.1,balanceL x a l p.2)
/- HOL4: balanced_map$glue -/
def glue [Nonempty α] [Nonempty β] (l r : Tree α β) : Tree α β :=
  if l = Tip then r else if r = Tip then l else
  if size l > size r then
    let p := deleteFindMax l
    balanceR p.1.1 p.1.2 p.2 r
  else
    let p := deleteFindMin r
    balanceL p.1.1 p.1.2 l p.2
/- HOL4: balanced_map$insert -/
def insert (c : C α) (x : α) (a : β) : Tree α β → Tree α β
  | .Tip => singleton x a
  | .Bin n y b l r => match c x y with
    | .LESS => balanceL y b (insert c x a l) r
    | .GREATER => balanceR y b l (insert c x a r)
    | .EQUAL => Bin n x a l r
/- HOL4: balanced_map$insertR -/
def insertR (c : C α) (x : α) (a : β) : Tree α β → Tree α β
  | .Tip => singleton x a
  | .Bin n y b l r => match c x y with
    | .LESS => balanceL y b (insertR c x a l) r
    | .GREATER => balanceR y b l (insertR c x a r)
    | .EQUAL => Bin n y b l r
/- HOL4: balanced_map$delete -/
def delete [Nonempty α] [Nonempty β] (c : κ → α → ordering) (x : κ) : Tree α β → Tree α β
  | .Tip => Tip
  | .Bin _ y b l r => match c x y with
    | .LESS => balanceR y b (delete c x l) r
    | .GREATER => balanceL y b l (delete c x r)
    | .EQUAL => glue l r
/- HOL4: balanced_map$fromList -/
def fromList (c : C α) (xs : List (α × β)) := xs.foldr (fun p => insert c p.1 p.2) Tip
/- HOL4: balanced_map$link -/
def link (x : α) (a : β) (l r : Tree α β) : Tree α β :=
  match l,r with
  | .Tip,_ => insertMin x a r
  | _,.Tip => insertMax x a l
  | .Bin n y b s t,.Bin m z d u w =>
    if delta*n < m then balanceL z d (link x a (Bin n y b s t) u) w
    else if delta*m < n then balanceR y b s (link x a t (Bin m z d u w))
    else bin x a l r
termination_by sizeOf l + sizeOf r
decreasing_by all_goals simp_wf <;> omega
/- HOL4: balanced_map$link2 -/
def link2 [Nonempty α] [Nonempty β] (l r : Tree α β) : Tree α β :=
  match l,r with
  | .Tip,_ => r
  | _,.Tip => l
  | .Bin n y b s t,.Bin m z d u w =>
    if delta*n < m then balanceL z d (link2 (Bin n y b s t) u) w
    else if delta*m < n then balanceR y b s (link2 t (Bin m z d u w))
    else glue l r
termination_by sizeOf l + sizeOf r
decreasing_by all_goals simp_wf <;> omega
/- HOL4: balanced_map$filterWithKey -/
def filterWithKey [Nonempty α] [Nonempty β] (p : α → β → Prop) : Tree α β → Tree α β
  | .Tip => Tip
  | .Bin _ k v l r =>
    let a := filterWithKey p l
    let b := filterWithKey p r
    if p k v then link k v a b else link2 a b
/- HOL4: balanced_map$filter -/
def filter [Nonempty α] [Nonempty β] (p : β → Prop) := filterWithKey (α := α) (fun _ => p)
/- HOL4: balanced_map$trim -/
def trim (c : α → κ → ordering) (lo hi : Option κ) : Tree α β → Tree α β
  | .Tip => Tip
  | .Bin n k v l r =>
    if ∃ a, lo = some a ∧ c k a ≠ GREATER then trim c lo hi r
    else if ∃ a, hi = some a ∧ c k a ≠ LESS then trim c lo hi l
    else Bin n k v l r
/- HOL4: balanced_map$trim_help_greater -/
def trim_help_greater (c : α → κ → ordering) (lo : κ) (t : Tree α β) := trim c (some lo) none t
/- HOL4: balanced_map$trim_help_lesser -/
def trim_help_lesser (c : α → κ → ordering) (hi : κ) (t : Tree α β) := trim c none (some hi) t
/- HOL4: balanced_map$trim_help_middle -/
def trim_help_middle (c : α → κ → ordering) (lo hi : κ) (t : Tree α β) := trim c (some lo) (some hi) t
/- HOL4: balanced_map$filterLt -/
def filterLt (c : α → κ → ordering) (hi : Option κ) : Tree α β → Tree α β
  | .Tip => Tip
  | .Bin n k v l r =>
    match hi with
    | none => Bin n k v l r
    | some a => match c k a with
      | .LESS => link k v l (filterLt c hi r)
      | .EQUAL => l
      | .GREATER => filterLt c hi l
/- HOL4: balanced_map$filterLt_help -/
def filterLt_help (c : α → κ → ordering) (hi : κ) (t : Tree α β) := filterLt c (some hi) t
/- HOL4: balanced_map$filterGt -/
def filterGt (c : κ → α → ordering) (lo : Option κ) : Tree α β → Tree α β
  | .Tip => Tip
  | .Bin n k v l r =>
    match lo with
    | none => Bin n k v l r
    | some a => match c a k with
      | .LESS => link k v (filterGt c lo l) r
      | .EQUAL => r
      | .GREATER => filterGt c lo r
/- HOL4: balanced_map$filterGt_help -/
def filterGt_help (c : κ → α → ordering) (lo : κ) (t : Tree α β) := filterGt c (some lo) t
/- Shared recursion for balanced_map$hedgeUnion and balanced_map$hedgeUnionWithKey. -/
def hedge (c : C α) (f : Option (α → β → β → β)) (lo hi : Option α) : Tree α β → Tree α β → Tree α β
  | t,.Tip => t
  | .Tip,.Bin _ y b u w => link y b (filterGt c lo u) (filterLt c hi w)
  | .Bin n x a l r,.Bin m y b u w =>
    if f = none ∧ u = Tip ∧ w = Tip then insertR c y b (Bin n x a l r)
    else
      let t := Bin m y b u w
      let d := match f, lookup c x t with
        | some g, some z => g x a z
        | _,_ => a
      link x d (hedge c f lo (some x) l (trim c lo (some x) t)) (hedge c f (some x) hi r (trim c (some x) hi t))
/- HOL4: balanced_map$hedgeUnion -/
def hedgeUnion (c : C α) (lo hi : Option α) (s t : Tree α β) := hedge c none lo hi s t
/- HOL4: balanced_map$hedgeUnionWithKey -/
def hedgeUnionWithKey (c : C α) (f : α → β → β → β) (lo hi : Option α) (s t : Tree α β) :=
  hedge c (some f) lo hi s t
/- HOL4: balanced_map$union -/
def union (c : C α) (s t : Tree α β) := if s = Tip then t else hedgeUnion c none none s t
/- HOL4: balanced_map$unionWithKey -/
def unionWithKey (c : C α) (f : α → β → β → β) (s t : Tree α β) := if s = Tip then t else hedgeUnionWithKey c f none none s t
/- HOL4: balanced_map$unionWith -/
def unionWith (c : C α) (f : β → β → β) (s t : Tree α β) := unionWithKey c (fun _ => f) s t
/- HOL4: balanced_map$splitLookup -/
def splitLookup (c : κ → α → ordering) (x : κ) : Tree α β → Tree α β × Option β × Tree α β
  | .Tip => (Tip,none,Tip)
  | .Bin _ y b l r => match c x y with
    | .LESS =>
      let p := splitLookup c x l
      (p.1,p.2.1,link y b p.2.2 r)
    | .GREATER =>
      let p := splitLookup c x r
      (link y b l p.1,p.2)
    | .EQUAL => (l,some b,r)
/- HOL4: balanced_map$submap' -/
def submap' (c : α → κ → ordering) (f : β → γ → Prop) : Tree α β → Tree κ γ → Prop
  | .Tip,_ => True
  | .Bin _ x a l r,t =>
    let p := splitLookup c x t
    ∃ z, p.2.1 = some z ∧ f a z ∧ submap' c f l p.1 ∧ submap' c f r p.2.2
/- HOL4: balanced_map$isSubmapOfBy -/
def isSubmapOfBy (c : α → κ → ordering) (f : β → γ → Prop) (s : Tree α β) (t : Tree κ γ) := size s ≤ size t ∧ submap' c f s t
/- HOL4: balanced_map$isSubmapOf -/
def isSubmapOf (c : α → κ → ordering) (s : Tree α β) (t : Tree κ β) := isSubmapOfBy c Eq s t
/- HOL4: balanced_map$compare -/
def compare (c : α → κ → ordering) (f : β → γ → ordering) (s : Tree α β) (t : Tree κ γ) :=
  list_compare (fun p q => match c p.1 q.1 with
    | .EQUAL => f p.2 q.2
    | res => res) (toAscList s) (toAscList t)
/- HOL4: balanced_map$balanced_map_size -/
def balanced_map_size (f : α → Nat) (g : β → Nat) : Tree α β → Nat
  | .Tip => 0
  | .Bin n k v l r => 1 + n + f k + g v + balanced_map_size f g l + balanced_map_size f g r
end balanced_map
