import CakeML.Prelude.BalancedMap
import CakeML.Prelude.BasisSizes
import CakeML.Prelude.BasisOperations
import CakeML.Aux.M6PartD.Changes
import CakeML.Aux.M6PartD.Join

noncomputable section
open Classical
namespace mlmap
open HOL balanced_map
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: Datatype: map = Map ('a -> 'a -> ordering) (('a,'b) balanced_map) -/
structure map (α β : Type) where
  Map ::
  cmp : C α
  tree : Tree α β
  deriving Nonempty
export map (Map)
/- HOL4: ∀cmp t k. lookup (Map cmp t) k = lookup cmp k t -/
def lookup (m : map α β) (k : α) := balanced_map.lookup m.cmp k m.tree
/- HOL4: ∀cmp t k v. insert (Map cmp t) k v = Map cmp (insert cmp k v t) -/
def insert (m : map α β) (k : α) (v : β) := Map m.cmp (balanced_map.insert m.cmp k v m.tree)
/- HOL4: ∀cmp t k. delete (Map cmp t) k = Map cmp (delete cmp k t) -/
def delete [Nonempty α] [Nonempty β] (m : map α β) (k : α) := Map m.cmp (balanced_map.delete m.cmp k m.tree)
/- HOL4: ∀cmp t. null (Map cmp t) ⇔ null t -/
def null (m : map α β) := balanced_map.null m.tree
/- HOL4: ∀cmp t. size (Map cmp t) = size t -/
def size (m : map α β) := balanced_map.size m.tree
/- HOL4: ∀cmp. empty cmp = Map cmp empty -/
def empty (c : C α) : map α β := Map c Tip
/- HOL4: union (Map cmp t1) (Map v0 t2) = Map cmp (union cmp t1 t2) -/
def union (m n : map α β) := Map m.cmp (balanced_map.union m.cmp m.tree n.tree)
/- HOL4: unionWith f (Map cmp t1) (Map v0 t2) = Map cmp (unionWith cmp f t1 t2) -/
def unionWith (f : β → β → β) (m n : map α β) := Map m.cmp (balanced_map.unionWith m.cmp f m.tree n.tree)
/- HOL4: unionWithKey f (Map cmp t1) (Map v0 t2) = Map cmp (unionWithKey cmp f t1 t2) -/
def unionWithKey (f : α → β → β → β) (m n : map α β) := Map m.cmp (balanced_map.unionWithKey m.cmp f m.tree n.tree)
/- HOL4: ∀f x cmp t. foldrWithKey f x (Map cmp t) = foldrWithKey f x t -/
def foldrWithKey (f : α → β → γ → γ) (z : γ) (m : map α β) := balanced_map.foldrWithKey f z m.tree
/- HOL4: ∀p cmp t. filter p (Map cmp t) = Map cmp (filter p t) -/
def filter [Nonempty α] [Nonempty β] (p : β → Prop) (m : map α β) := Map m.cmp (balanced_map.filter p m.tree)
/- HOL4: ∀p cmp t. filterWithKey p (Map cmp t) = Map cmp (filterWithKey p t) -/
def filterWithKey [Nonempty α] [Nonempty β] (p : α → β → Prop) (m : map α β) := Map m.cmp (balanced_map.filterWithKey p m.tree)
/- HOL4: diff (Map cmp t1) (Map v0 t2) = Map cmp (filterWithKey (λk v. case lookup cmp k t2 of NONE => T | SOME v1 => F) t1) -/
def diff [Nonempty α] [Nonempty β] (m : map α β) (n : map α γ) :=
  filterWithKey (fun k _ => balanced_map.lookup m.cmp k n.tree = none) m
/- HOL4: ∀f cmp t. map f (Map cmp t) = Map cmp (map f t) -/
def mapValues (f : β → γ) (m : map α β) := Map m.cmp (balanced_map.map f m.tree)
/- HOL4: ∀f cmp t. mapWithKey f (Map cmp t) = Map cmp (mapWithKey f t) -/
def mapWithKey (f : α → β → γ) (m : map α β) := Map m.cmp (balanced_map.mapWithKey f m.tree)
/- HOL4: ∀cmp t. toAscList (Map cmp t) = toAscList t -/
def toAscList (m : map α β) := balanced_map.toAscList m.tree
/- HOL4: ∀cmp l. fromList cmp l = Map cmp (fromList cmp l) -/
def fromList (c : C α) (l : List (α × β)) := Map c (balanced_map.fromList c l)
/- HOL4: isSubmapBy f (Map cmp t1) (Map v0 t2) ⇔ isSubmapOfBy cmp f t1 t2 -/
def isSubmapBy (f : β → γ → Prop) (m : map α β) (n : map α γ) := isSubmapOfBy m.cmp f m.tree n.tree
/- HOL4: ∀m1 m2. isSubmap m1 m2 ⇔ isSubmapBy $= m1 m2 -/
def isSubmap (m n : map α β) := isSubmapBy Eq m n
/- HOL4: ∀f cmp t. all f (Map cmp t) ⇔ every f t -/
def all (p : α → β → Prop) (m : map α β) := every p m.tree
/- HOL4: ∀f cmp t. exists f (Map cmp t) ⇔ exists f t -/
def «exists» (p : α → β → Prop) (m : map α β) := balanced_map.exists p m.tree
/- HOL4: ∀k cmp t. member k (Map cmp t) ⇔ member cmp k t -/
def member (k : α) (m : map α β) := balanced_map.member m.cmp k m.tree
/- HOL4: ∀cmp k v. singleton cmp k v = Map cmp (singleton k v) -/
def singleton (c : C α) (k : α) (v : β) := Map c (balanced_map.singleton k v)
/- HOL4: compare vcmp (Map cmp m1) (Map v0 m2) = compare cmp vcmp m1 m2 -/
def compare (f : C β) (m n : map α β) := balanced_map.compare m.cmp f m.tree n.tree
/- HOL4: ∀cmp t. map_ok (Map cmp t) ⇔ invariant cmp t ∧ TotOrd cmp -/
def map_ok (m : map α β) := invariant m.cmp m.tree ∧ TotOrd m.cmp
/- HOL4: ∀cmp t. cmp_of (Map cmp t) = cmp -/
def cmp_of (m : map α β) := m.cmp
/- HOL4: (∀cmp. to_fmap (Map cmp Tip) = FEMPTY) ∧
  ∀v s r l k cmp. to_fmap (Map cmp (Bin s k v l r)) = (to_fmap (Map cmp l) ⊌ to_fmap (Map cmp r))⟨k ↦ v⟩ -/
def to_fmap (m : map α β) : fmap α β :=
  let rec go : Tree α β → fmap α β
    | .Tip => FEMPTY
    | .Bin _ k v l r => FUPDATE (FUNION (go l) (go r)) (k,v)
  go m.tree
/- HOL4: ∀f1 f2. fdiff_fdom f1 f2 = FDIFF f1 (FDOM f2) -/
def fdiff_fdom (f : fmap α β) (g : fmap α γ) := FDIFF f (FDOM g)
/- HOL4: ∀a0 a1 f. map_CASE (Map a0 a1) f = f a0 a1 -/
def map_CASE {ρ : Type} (z : map α β) (h0 : (C α) → (Tree α β) → ρ) : ρ :=
  match z with
  | .Map x0 x1 => h0 x0 x1
/- HOL4: ∀f0 f1 a0 a1. map_size f0 f1 (Map a0 a1) = 1 + balanced_map_size f0 f1 a1 -/
/- HOL4: ∀f0 f1 a0 a1. map_size f0 f1 (Map a0 a1) = 1 + balanced_map_size f0 f1 a1 -/
def map_size (f0 : α → Nat) (f1 : β → Nat) : map α β → Nat
  | .Map x0 x1 => 1 + balanced_map_size f0 f1 x1
/- HOL4: (∀a. map_ABS (map_REP a) = a) ∧ ∀r. (λx. T) r ⇔ map_REP (map_ABS r) = r -/
private structure mapBij (α β : Type) where
  abs : ((C α) × (Tree α β)) → map α β
  rep : map α β → ((C α) × (Tree α β))
  left : ∀ x, abs (rep x) = x
  right : ∀ y, rep (abs y) = y
private def mapFrom {α β : Type} : ((C α) × (Tree α β)) → map α β
  | (x0,x1) => .Map x0 x1
private def mapTo {α β : Type} : map α β → ((C α) × (Tree α β))
  | .Map x0 x1 => (x0,x1)
/- HOL4: mapMAP f (Map a0 a1) = Map a0 (balanced_mapMAP I f a1)
   mapSET (Map a0 a1) = balanced_mapSET2 a1 -/
structure Aux.MapFamily (α : Type) where
  bij : (β : Type) → mapBij α β
  natural : ∀ {β γ : Type} (f : β → γ) (c : C α) (t : Tree α β),
    let r := (bij β).rep (Map c t)
    (bij γ).abs (r.1, balanced_mapMAP id f r.2) = Map c (balanced_mapMAP id f t)
  support : ∀ {β : Type} (c : C α) (t : Tree α β),
    balanced_mapSET2 ((bij β).rep (Map c t)).2 = balanced_mapSET2 t
def Aux.mapFamily (α : Type) : Aux.MapFamily α :=
  Classical.choice ⟨{
    bij := fun _ => ⟨mapFrom, mapTo, by intro x; cases x; rfl, by intro y; cases y; rfl⟩
    natural := by intros; rfl
    support := by intros; rfl
  }⟩
private def mapChoice (α β : Type) := (Aux.mapFamily α).bij β
/- HOL4: (∀a. map_ABS (map_REP a) = a) ∧ ∀r. (λx. T) r ⇔ map_REP (map_ABS r) = r -/
def map_ABS := (mapChoice α β).abs
/- HOL4: (∀a. map_ABS (map_REP a) = a) ∧ ∀r. (λx. T) r ⇔ map_REP (map_ABS r) = r -/
def map_REP := (mapChoice α β).rep
/- HOL4: map_CONS = map_ABS -/
/- HOL4: map_CONS = map_ABS -/
def map_CONS := (mapChoice α β).abs
/- HOL4: ∀f. mapMAP f = map_ABS ∘ (I ## balanced_mapMAP I f) ∘ map_REP -/
/- HOL4: ∀f. mapMAP f = map_ABS ∘ (I ## balanced_mapMAP I f) ∘ map_REP -/
def mapMAP (f : β → γ) (m : map α β) : map α γ :=
  let r := map_REP m
  map_ABS (r.1,balanced_mapMAP id f r.2)
/- HOL4: mapSET =
  S ($UNION ∘ BIMG (K ∅) ∘ setFST)
    (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ balanced_mapSET1) (BIMG $= ∘ balanced_mapSET2)) ∘ setSND) ∘ map_REP -/
/- HOL4: mapSET =
  S ($UNION ∘ BIMG (K ∅) ∘ setFST)
    (BIMG (S ($UNION ∘ BIMG (K ∅) ∘ balanced_mapSET1) (BIMG $= ∘ balanced_mapSET2)) ∘ setSND) ∘ map_REP -/
def mapSET (m : map α β) : set β := balanced_mapSET2 (map_REP m).2
/- HOL4: mapREL = (λR x y. ∃z. (∀p. p ∈ mapSET z ⇒ R (FST p) (SND p)) ∧ mapMAP FST z = x ∧ mapMAP SND z = y) -/
/- HOL4: mapREL = (λR x y. ∃z. (∀p. p ∈ mapSET z ⇒ R (FST p) (SND p)) ∧ mapMAP FST z = x ∧ mapMAP SND z = y) -/
def mapREL (r : β → γ → Prop) (m : map α β) (n : map α γ) :=
  ∃ z : map α (β × γ), (∀ p ∈ mapSET z, r p.1 p.2) ∧ mapMAP Prod.fst z = m ∧ mapMAP Prod.snd z = n

/- HOL4: map_ok t ==>
   lookup (insert t k1 v) k2 = if k1 = k2 then SOME v else lookup t k2 -/
end mlmap

namespace Aux.M6PartD
open HOL balanced_map mlmap
variable {α β γ : Type}

theorem singInj {x y : α} (h : INSERT x EMPTY = INSERT y EMPTY) : x = y := by
  have hx : INSERT y EMPTY x := h ▸ (show INSERT x EMPTY x from Or.inl rfl)
  exact hx.resolve_right id

theorem singLook [Nonempty α] [Nonempty β] (m : fmap α β) (x : α) :
    (MAP_KEYS (fun a => INSERT a EMPTY) m).look (INSERT x EMPTY) = m.look x := by
  have inj : INJ (fun a : α => INSERT a EMPTY) (FDOM m) UNIV :=
    ⟨fun _ _ => trivial,fun _ _ _ _ => singInj⟩
  simp only [MAP_KEYS, if_pos inj]
  split
  · rename_i h
    obtain ⟨a,ha,hm⟩ := h
    have eq := singInj ha
    subst a
    have ex : ∃ a, FDOM m a ∧ INSERT a EMPTY = INSERT x EMPTY := ⟨x,hm,rfl⟩
    rw [singInj (Classical.epsilon_spec ex).2]
    cases hx : m.look x <;> simp [FDOM, FAPPLY, hx] at *
  · rename_i h
    cases hx : m.look x with
    | none => rfl
    | some y => exact False.elim (h ⟨x,rfl,by simp [FDOM,hx]⟩)

theorem otherLook [Nonempty α] [Nonempty β] (m : fmap α β) (s : set α) (h : ¬ SING s) :
    (MAP_KEYS (fun a => INSERT a EMPTY) m).look s = none := by
  have he : ¬ IMAGE (fun a : α => INSERT a EMPTY) (FDOM m) s :=
    fun ⟨a,ha,_⟩ => h ⟨a,ha⟩
  simp only [MAP_KEYS, if_neg he]

theorem mapExt {m n : fmap α β} (h : ∀ x, m.look x = n.look x) : m = n := by
  cases m
  cases n
  congr
  exact funext h

theorem mapKeysUnion [Nonempty α] [Nonempty β] (m n : fmap α β) :
    FUNION (MAP_KEYS (fun x => INSERT x EMPTY) m) (MAP_KEYS (fun x => INSERT x EMPTY) n) =
      MAP_KEYS (fun x => INSERT x EMPTY) (FUNION m n) := by
  apply mapExt
  intro s
  by_cases hs : SING s
  · obtain ⟨x,rfl⟩ := hs
    rw [singLook]
    simp only [FUNION, singLook]
  · rw [otherLook _ _ hs]
    simp only [FUNION, otherLook _ _ hs]

theorem mapKeysUpdate [Nonempty α] [Nonempty β] (m : fmap α β) (k : α) (v : β) :
    FUPDATE (MAP_KEYS (fun x => INSERT x EMPTY) m) (INSERT k EMPTY,v) =
      MAP_KEYS (fun x => INSERT x EMPTY) (FUPDATE m (k,v)) := by
  apply mapExt
  intro s
  by_cases hs : SING s
  · obtain ⟨x,rfl⟩ := hs
    rw [singLook]
    have eq : INSERT x EMPTY = INSERT k EMPTY ↔ x = k :=
      ⟨singInj,fun h => by rw [h]⟩
    simp only [FUPDATE, singLook, eq]
  · have ne : s ≠ INSERT k EMPTY := fun h => hs ⟨k,h⟩
    rw [otherLook _ _ hs]
    simp only [FUPDATE, if_neg ne, otherLook _ _ hs]

theorem ascFold (t : Tree α β) (z : List (α × β)) :
    balanced_map.foldrWithKey (fun k v l => (k,v)::l) z t = balanced_map.toAscList t ++ z := by
  induction t generalizing z with
  | Tip => rfl
  | Bin n k v l r hl hr =>
    unfold balanced_map.toAscList
    simp only [balanced_map.foldrWithKey,hl,hr,List.append_nil,List.append_assoc,List.cons_append]

theorem ascBin (n : Nat) (k : α) (v : β) (l r : Tree α β) :
    balanced_map.toAscList (Bin n k v l r) =
      balanced_map.toAscList l ++ (k,v)::balanced_map.toAscList r := by
  unfold balanced_map.toAscList
  rw [balanced_map.foldrWithKey,ascFold]
  rfl

theorem treeLook (c : C α) (hc : TotOrd c) (x : α) (y : β) (t : Tree α β)
    (h : invariant c t) :
    (balanced_map.lookup c x t = some y ↔ (x,y) ∈ balanced_map.toAscList t) ∧
    ((mlmap.to_fmap (Map c t)).look x = some y ↔ (x,y) ∈ balanced_map.toAscList t) := by
  induction t generalizing y with
  | Tip =>
    change (none = some y ↔ (x,y) ∈ []) ∧ (none = some y ↔ (x,y) ∈ [])
    simp
  | Bin n k v l r hl hr =>
    rw [invariant] at h
    obtain ⟨_,_,al,ar,il,ir⟩ := h
    have left (w : β) (hm : (x,w) ∈ balanced_map.toAscList l) : c x k = LESS :=
      (hc.2.1 _ _).mp (al _ hm)
    have right (w : β) (hm : (x,w) ∈ balanced_map.toAscList r) : c x k = GREATER :=
      (hc.2.1 _ _).mpr (ar _ hm)
    have nl (hne : c x k ≠ LESS) : (mlmap.to_fmap (Map c l)).look x = none := by
      cases e : (mlmap.to_fmap (Map c l)).look x with
      | none => rfl
      | some w => exact (hne (left w ((hl w il).2.mp e))).elim
    have nr (hne : c x k ≠ GREATER) : (mlmap.to_fmap (Map c r)).look x = none := by
      cases e : (mlmap.to_fmap (Map c r)).look x with
      | none => rfl
      | some w => exact (hne (right w ((hr w ir).2.mp e))).elim
    rw [ascBin, balanced_map.lookup]
    change _ ∧ ((FUPDATE (FUNION (mlmap.to_fmap (Map c l)) (mlmap.to_fmap (Map c r))) (k,v)).look x = some y ↔ _)
    have hx := hc.1 x k
    cases e : c x k with
    | EQUAL =>
      have ex := hx.mp e
      have na : (x,y) ∉ balanced_map.toAscList l := fun m => by have := left y m; grind
      have nb : (x,y) ∉ balanced_map.toAscList r := fun m => by have := right y m; grind
      subst k
      simp [FUPDATE, na, nb, eq_comm]
    | LESS =>
      have ne : x ≠ k := fun h => by have := hx.mpr h; grind
      have nb : (x,y) ∉ balanced_map.toAscList r := fun m => by have := right y m; grind
      have nr' := nr (by grind)
      simp only [FUPDATE, if_neg ne, FUNION, nr', List.mem_append, List.mem_cons, Prod.mk.injEq,
        ne, false_and, nb, or_false, (hl y il).1, iff_self, true_and]
      rw [← (hl y il).2]
      cases (mlmap.to_fmap (Map c l)).look x <;> simp
    | GREATER =>
      have ne : x ≠ k := fun h => by have := hx.mpr h; grind
      have na : (x,y) ∉ balanced_map.toAscList l := fun m => by have := left y m; grind
      simp [FUPDATE, FUNION, nl (by grind), na, ne, (hr y ir).1, (hr y ir).2]

theorem ascInfo (c : C α) (hc : TotOrd c) (t : Tree α β) (h : invariant c t) :
    ((balanced_map.toAscList t).map Prod.fst).Pairwise (fun a b => c a b = LESS) ∧
    (balanced_map.toAscList t).length = balanced_map.size t := by
  induction t with
  | Tip => exact ⟨.nil,rfl⟩
  | Bin n k v l r hl hr =>
    rw [invariant] at h
    obtain ⟨hs,_,al,ar,il,ir⟩ := h
    obtain ⟨pl,sl⟩ := hl il
    obtain ⟨pr,sr⟩ := hr ir
    rw [ascBin]
    constructor
    · rw [List.map_append,List.map_cons,List.pairwise_append,List.pairwise_cons]
      have left : ∀ x ∈ (balanced_map.toAscList l).map Prod.fst, c x k = LESS := by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        exact (hc.2.1 _ _).mp (al p hp)
      have right : ∀ x ∈ (balanced_map.toAscList r).map Prod.fst, c k x = LESS := by
        intro x hx
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
        exact ar p hp
      refine ⟨pl,⟨right,pr⟩,?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with e|hy
      · subst y; exact left x hx
      · exact hc.2.2 _ _ _ (left x hx) (right y hy)
    · rw [List.length_append,List.length_cons,sl,sr]
      change balanced_map.size l + (balanced_map.size r + 1) = n
      omega

theorem ascNodup (c : C α) (hc : TotOrd c) {xs : List α}
    (h : xs.Pairwise (fun a b => c a b = LESS)) : xs.Nodup :=
  h.imp (by intro x y he eq; subst y; rw [(hc.1 x x).mpr rfl] at he; contradiction)

theorem optExt {u v : Option β} (h : ∀ y, u = some y ↔ v = some y) : u = v := by
  cases u with
  | some x => exact ((h x).mp rfl).symm
  | none =>
    cases v with
    | none => rfl
    | some y => exact (h y).mpr rfl

theorem ascDom (m : mlmap.map α β) (h : map_ok m) :
    FDOM (mlmap.to_fmap m) = LIST_TO_SET ((mlmap.toAscList m).map Prod.fst) := by
  funext k
  apply propext
  constructor
  · intro hk
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hk
    exact List.mem_map.mpr ⟨(k,v),(treeLook _ h.2 k v _ h.1).2.mp hv,rfl⟩
  · intro hk
    obtain ⟨⟨x,v⟩,hm,e⟩ := List.mem_map.mp hk
    change x = k at e
    subst x
    exact Option.isSome_iff_exists.mpr ⟨v,(treeLook _ h.2 k v _ h.1).2.mpr hm⟩

section
open balanced_map
variable {c : C α} {t l r : Tree α β} {x : α} {a : β} {lo hi : Option α}

def above (c : C α) (lo : Option α) (k : α) := ∀ y, lo = some y → c y k = LESS
def below (c : C α) (hi : Option α) (k : α) := ∀ y, hi = some y → c k y = LESS
def inside (c : C α) (lo hi : Option α) (k : α) := above c lo k ∧ below c hi k

theorem lookLink (hc : TotOrd c) (x : α) (a : β)
    (hl : invariant c l) (hr : invariant c r)
    (al : every (fun k _ => c x k = GREATER) l) (ar : every (fun k _ => c x k = LESS) r) :
    invariant c (link x a l r) ∧ ∀ k, balanced_map.lookup c k (link x a l r) =
      balanced_map.lookup c k (Bin 0 x a l r) := by
  obtain ⟨ht,_,he⟩ := linked x a l r (invParts hc hl).1 (invParts hc hr).1
  have hi := nodeOK hc hl hr al ar ht he
  refine ⟨hi,fun k => optExt fun z => ?_⟩
  rw [(treeLook _ hc k z _ hi).1,he,List.mem_append,List.mem_cons,balanced_map.lookup]
  have left (h : (k,z) ∈ balanced_map.toAscList l) : c k x = LESS := (hc.2.1 _ _).mp (al _ h)
  have right (h : (k,z) ∈ balanced_map.toAscList r) : c k x = GREATER := (hc.2.1 _ _).mpr (ar _ h)
  have l1 := (treeLook _ hc k z _ hl).1
  have r1 := (treeLook _ hc k z _ hr).1
  have eq := hc.1 k x
  cases h : c k x <;> simp only [Prod.mk.injEq] <;> grind

theorem clipGt (hc : TotOrd c) (b : Option α) (h : invariant c t) :
    invariant c (filterGt c b t) ∧
    ∀ z, z ∈ balanced_map.toAscList (filterGt c b t) ↔
      z ∈ balanced_map.toAscList t ∧ above c b z.1 := by
  induction t with
  | Tip => simp [filterGt,invariant,treeTip]
  | Bin n x a l r il ir =>
    cases b with
    | none => simp [filterGt,above,h]
    | some y =>
      rw [invariant] at h
      obtain ⟨hn,hb,al,ar,hl,hr⟩ := h
      obtain ⟨ht,mem⟩ := il hl
      obtain ⟨ht',mem'⟩ := ir hr
      simp only [above,Option.some.injEq,forall_eq'] at mem mem' ⊢
      rw [filterGt,treeBin]
      have pass (z : α × β) (hz : z ∈ balanced_map.toAscList r) :
          c y x = LESS ∨ x = y → c y z.1 = LESS := by
        have hz' := ar z hz
        rintro (h|rfl)
        · exact hc.2.2 _ _ _ h hz'
        · exact hz'
      have stop (z : α × β) (hz : z ∈ balanced_map.toAscList l)
          (hy : c y z.1 = LESS) : c y x = LESS :=
        hc.2.2 _ _ _ hy ((hc.2.1 _ _).mp (al z hz))
      cases e : c y x with
      | LESS =>
        obtain ⟨hf,_,he⟩ := linked x a _ r (invParts hc ht).1 (invParts hc hr).1
        have ok := nodeOK hc ht hr (fun z hz => al z ((mem z).mp hz).1) ar hf he
        refine ⟨ok,fun z => ?_⟩
        dsimp only
        rw [he,List.mem_append,List.mem_cons,mem,List.mem_append,List.mem_cons]
        specialize pass z
        grind
      | EQUAL =>
        have eq : x = y := Eq.symm ((hc.1 _ _).mp e)
        refine ⟨hr,fun z => ?_⟩
        rw [List.mem_append,List.mem_cons]
        specialize pass z
        specialize stop z
        grind
      | GREATER =>
        refine ⟨ht',fun z => ?_⟩
        dsimp only
        rw [mem',List.mem_append,List.mem_cons]
        specialize stop z
        grind

theorem clipLt (hc : TotOrd c) (b : Option α) (h : invariant c t) :
    invariant c (filterLt c b t) ∧
    ∀ z, z ∈ balanced_map.toAscList (filterLt c b t) ↔
      z ∈ balanced_map.toAscList t ∧ below c b z.1 := by
  induction t with
  | Tip => simp [filterLt,invariant,treeTip]
  | Bin n x a l r il ir =>
    cases b with
    | none => simp [filterLt,below,h]
    | some y =>
      rw [invariant] at h
      obtain ⟨hn,hb,al,ar,hl,hr⟩ := h
      obtain ⟨ht,mem⟩ := ir hr
      obtain ⟨ht',mem'⟩ := il hl
      simp only [below,Option.some.injEq,forall_eq'] at mem mem' ⊢
      rw [filterLt,treeBin]
      have pass (z : α × β) (hz : z ∈ balanced_map.toAscList l) :
          c x y = LESS ∨ x = y → c z.1 y = LESS := by
        have hz' := (hc.2.1 _ _).mp (al z hz)
        rintro (h|rfl)
        · exact hc.2.2 _ _ _ hz' h
        · exact hz'
      have stop (z : α × β) (hz : z ∈ balanced_map.toAscList r)
          (hy : c z.1 y = LESS) : c x y = LESS :=
        hc.2.2 _ _ _ (ar z hz) hy
      cases e : c x y with
      | LESS =>
        obtain ⟨hf,_,he⟩ := linked x a l _ (invParts hc hl).1 (invParts hc ht).1
        have ok := nodeOK hc hl ht al (fun z hz => ar z ((mem z).mp hz).1) hf he
        refine ⟨ok,fun z => ?_⟩
        dsimp only
        rw [he,List.mem_append,List.mem_cons,mem,List.mem_append,List.mem_cons]
        specialize pass z
        grind
      | EQUAL =>
        have eq : x = y := ((hc.1 _ _).mp e)
        refine ⟨hl,fun z => ?_⟩
        rw [List.mem_append,List.mem_cons]
        specialize pass z
        specialize stop z
        grind
      | GREATER =>
        refine ⟨ht',fun z => ?_⟩
        dsimp only
        rw [mem',List.mem_append,List.mem_cons]
        specialize stop z
        grind

end

section
variable {c : C α} {s t l r : Tree α β} {x : α} {a : β} {lo hi : Option α}

def rootIn (c : C α) (lo hi : Option α) : Tree α β → Prop
  | .Tip => True
  | .Bin _ k _ _ _ => inside c lo hi k

theorem trimmed (hc : TotOrd c) (lo hi : Option α) (h : invariant c t) :
    invariant c (trim c lo hi t) ∧ rootIn c lo hi (trim c lo hi t) ∧
    ∀ k, inside c lo hi k → balanced_map.lookup c k (trim c lo hi t) = balanced_map.lookup c k t := by
  induction t with
  | Tip => simp [trim,invariant,rootIn]
  | Bin n x a l r il ir =>
    rw [trim]
    split
    · rename_i hn
      obtain ⟨y,hy,ne⟩ := hn
      obtain ⟨ht,hr,eq⟩ := ir h.2.2.2.2.2
      refine ⟨ht,hr,fun k hk => ?_⟩
      have lt := hk.1 y hy
      have gt : c k x = GREATER := by
        cases e : c k x with
        | GREATER => rfl
        | LESS => exact (ne ((hc.2.1 _ _).mpr (hc.2.2 _ _ _ lt e))).elim
        | EQUAL => rw [(hc.1 _ _).mp e] at lt; exact (ne ((hc.2.1 _ _).mpr lt)).elim
      rw [eq k hk]
      conv => rhs; rw [balanced_map.lookup,gt]
    split
    · rename_i hn
      obtain ⟨y,hy,ne⟩ := hn
      obtain ⟨ht,hr,eq⟩ := il h.2.2.2.2.1
      refine ⟨ht,hr,fun k hk => ?_⟩
      have lt := hk.2 y hy
      have gt : c k x = LESS := by
        cases e : c k x with
        | LESS => rfl
        | GREATER => exact (ne (hc.2.2 _ _ _ ((hc.2.1 _ _).mp e) lt)).elim
        | EQUAL => rw [(hc.1 _ _).mp e] at lt; exact (ne lt).elim
      rw [eq k hk]
      conv => rhs; rw [balanced_map.lookup,gt]
    rename_i hl hr
    exact ⟨h,⟨fun y hy => (hc.2.1 _ _).mp (Classical.byContradiction fun ne => hl ⟨y,hy,ne⟩),
      fun y hy => Classical.byContradiction fun ne => hr ⟨y,hy,ne⟩⟩,fun _ _ => rfl⟩

def blend (f : Option (α → β → β → β)) (k : α) (u v : Option β) :=
  match u with
  | none => v
  | some a => some (match f,v with | some g,some b => g k a b | _,_ => a)

theorem insertKeep (hc : TotOrd c) (k : α) (v : β) (t : Tree α β) :
    insertR c k v t = balanced_map.insert c k ((balanced_map.lookup c k t).getD v) t := by
  induction t with
  | Tip => rfl
  | Bin n x a l r il ir =>
    rw [insertR,balanced_map.lookup,balanced_map.insert]
    cases he : c k x with
    | EQUAL => rw [(hc.1 _ _).mp he]; rfl
    | LESS => rw [il]
    | GREATER => rw [ir]

end

section
variable {c : C α} {s t l r : Tree α β} {x : α} {a : β} {lo hi : Option α}

theorem hedgeOK (hc : TotOrd c) (f : Option (α → β → β → β))
    (hs : invariant c s) (ht : invariant c t)
    (bs : every (fun k _ => inside c lo hi k) s) (bt : rootIn c lo hi t) :
    invariant c (hedge c f lo hi s t) ∧ every (fun k _ => inside c lo hi k) (hedge c f lo hi s t) ∧
    ∀ k, inside c lo hi k → balanced_map.lookup c k (hedge c f lo hi s t) =
      blend f k (balanced_map.lookup c k s) (balanced_map.lookup c k t) := by
  induction s generalizing t lo hi with
  | Tip =>
    cases t with
    | Tip => exact ⟨hs,bs,fun _ _ => rfl⟩
    | Bin n x a l r =>
      change inside c lo hi x at bt
      rw [hedge]
      obtain ⟨_,_,al,ar,hl,hr⟩ := ht
      obtain ⟨il,ml⟩ := clipGt hc lo hl
      obtain ⟨ir,mr⟩ := clipLt hc hi hr
      obtain ⟨ho,he⟩ := lookLink hc x a il ir (fun z hz => al z ((ml z).mp hz).1)
        (fun z hz => ar z ((mr z).mp hz).1)
      refine ⟨ho,?_,?_⟩
      · intro z hz
        rw [(linked x a _ _ (invParts hc il).1 (invParts hc ir).1).2.2] at hz
        rcases List.mem_append.mp hz with h|h
        · obtain ⟨hz,hab⟩ := (ml z).mp h
          exact ⟨hab,fun y hy => hc.2.2 _ _ _ ((hc.2.1 _ _).mp (al z hz)) (bt.2 y hy)⟩
        rcases List.mem_cons.mp h with rfl|h
        · exact bt
        obtain ⟨hz,hbe⟩ := (mr z).mp h
        exact ⟨fun y hy => hc.2.2 _ _ _ (bt.1 y hy) (ar z hz),hbe⟩
      intro k hk
      rw [he,balanced_map.lookup,balanced_map.lookup,balanced_map.lookup]
      cases e : c k x with
      | EQUAL => rfl
      | LESS =>
        apply optExt
        intro b
        change balanced_map.lookup c k _ = _ ↔ balanced_map.lookup c k l = _
        rw [(treeLook _ hc k b _ il).1,(treeLook _ hc k b _ hl).1,ml]
        exact and_iff_left hk.1
      | GREATER =>
        apply optExt
        intro b
        change balanced_map.lookup c k _ = _ ↔ balanced_map.lookup c k r = _
        rw [(treeLook _ hc k b _ ir).1,(treeLook _ hc k b _ hr).1,mr]
        exact and_iff_left hk.2
  | Bin n x a l r il ir =>
    cases t with
    | Tip =>
      rw [hedge]
      refine ⟨hs,bs,fun k _ => ?_⟩
      rw [show balanced_map.lookup c k (Tip : Tree α β) = none from rfl]
      cases balanced_map.lookup c k (Bin n x a l r) <;> cases f <;> rfl
    | Bin m y b u w =>
      rw [hedge]
      split
      · rename_i cond
        obtain ⟨rfl,rfl,rfl⟩ := cond
        rw [insertKeep hc]
        obtain ⟨ho,_,_,hm⟩ := inserted hc y
          ((balanced_map.lookup c y (Bin n x a l r)).getD b) hs
        refine ⟨ho,?_,fun k _ => optExt fun z => ?_⟩
        · intro z hz
          rcases (hm z).mp hz with rfl|⟨_,hz⟩
          · exact bt
          exact bs z hz
        rw [(treeLook _ hc _ _ _ ho).1,hm,← (treeLook _ hc k z _ hs).1]
        have eq := hc.1 k y
        have hbin : balanced_map.lookup c k (Bin m y b Tip Tip) = if k = y then some b else none := by
          rw [balanced_map.lookup]
          cases h : c k y <;> simp [balanced_map.lookup,← eq,h]
        rw [hbin]
        by_cases h : k = y
        · subst k
          cases balanced_map.lookup c y (Bin n x a l r) <;> simp [blend,eq_comm]
        · cases balanced_map.lookup c k (Bin n x a l r) <;> simp [blend,h]
      · have bx : inside c lo hi x := bs (x,a) (by rw [treeBin]; simp)
        obtain ⟨_,_,al,ar,hl,hr⟩ := hs
        obtain ⟨tl,bl,el⟩ := trimmed hc lo (some x) ht
        obtain ⟨tr,br,er⟩ := trimmed hc (some x) hi ht
        obtain ⟨ol,pl,ql⟩ := il hl tl (fun z hz =>
          ⟨(bs z (by rw [treeBin]; simp [hz])).1,by simp [below,(hc.2.1 _ _).mp (al z hz)]⟩) bl
        obtain ⟨orr,pr,qr⟩ := ir hr tr (fun z hz =>
          ⟨by simp [above,ar z hz],(bs z (by rw [treeBin]; simp [hz])).2⟩) br
        let d := match f, balanced_map.lookup c x (Bin m y b u w) with
          | some g,some z => g x a z
          | _,_ => a
        obtain ⟨ho,eq⟩ := lookLink hc x d ol orr
          (fun z hz => (hc.2.1 _ _).mpr ((pl z hz).2 x rfl)) (fun z hz => (pr z hz).1 x rfl)
        refine ⟨ho,?_,fun k hk => ?_⟩
        · intro z hz
          dsimp only at hz
          erw [(linked x d _ _ (invParts hc ol).1 (invParts hc orr).1).2.2] at hz
          rcases List.mem_append.mp hz with h|h
          · have hz := pl z h
            exact ⟨hz.1,fun y hy => hc.2.2 _ _ _ (hz.2 x rfl) (bx.2 y hy)⟩
          rcases List.mem_cons.mp h with rfl|h
          · exact bx
          have hz := pr z h
          exact ⟨fun y hy => hc.2.2 _ _ _ (bx.1 y hy) (hz.1 x rfl),hz.2⟩
        dsimp only
        erw [eq,balanced_map.lookup]
        conv => rhs; arg 3; rw [balanced_map.lookup]
        cases e : c k x with
        | EQUAL =>
          obtain rfl := (hc.1 _ _).mp e
          rfl
        | LESS =>
          have h : inside c lo (some x) k := ⟨hk.1,by simp [below,e]⟩
          dsimp only
          rw [ql k h,el k h]
        | GREATER =>
          have h : inside c (some x) hi k := ⟨by simp [above,(hc.2.1 _ _).mp e],hk.2⟩
          dsimp only
          rw [qr k h,er k h]

end

section
variable {c : C α} {s t l r : Tree α β} {x : α} {a : β} {lo hi : Option α}

theorem combineMap (hc : TotOrd c) (f : Option (α → β → β → β))
    (hs : invariant c s) (ht : invariant c t) :
    let u := if s = Tip then t else hedge c f none none s t
    invariant c u ∧ ∀ k, (mlmap.to_fmap (Map c u)).look k =
      blend f k ((mlmap.to_fmap (Map c s)).look k) ((mlmap.to_fmap (Map c t)).look k) := by
  have look (u : Tree α β) (h : invariant c u) (k : α) :
      (mlmap.to_fmap (Map c u)).look k = balanced_map.lookup c k u :=
    optExt fun z => (treeLook _ hc k z _ h).2.trans (treeLook _ hc k z _ h).1.symm
  have all (k : α) : inside c none none k := by simp [inside,above,below]
  dsimp only
  split
  · subst s
    exact ⟨ht,fun k => rfl⟩
  · obtain ⟨hi,_,he⟩ := hedgeOK hc f hs ht (lo := none) (hi := none) (fun _ _ => all _)
      (by cases t <;> simp [rootIn,all])
    exact ⟨hi,fun k => by rw [look _ hi,look _ hs,look _ ht,he _ (all _)]⟩

end

end Aux.M6PartD

namespace mlmap
open HOL balanced_map Aux.M6PartD
variable {α β γ δ φ : Type}
set_option maxHeartbeats 4000000

theorem lookup_insert (t : map α β) (k1 k2 : α) (v : β) :
    map_ok t → lookup (insert t k1 v) k2 = if k1 = k2 then some v else lookup t k2 := by
  intro h
  obtain ⟨hi,_,_,hm⟩ := inserted h.2 k1 v h.1
  apply optExt
  intro z
  unfold lookup insert
  simp only [(treeLook _ h.2 _ _ _ hi).1,hm,Prod.mk.injEq]
  split
  · rename_i e
    subst k2
    simp [eq_comm]
  · rw [(treeLook _ h.2 _ _ _ h.1).1]
    grind

/- HOL4: map_ok t ==>
  lookup (delete t k1) k2 = if k1 = k2 then NONE else lookup t k2 -/
theorem lookup_delete [Nonempty α] [Nonempty β] (t : map α β) (k1 k2 : α) :
    map_ok t → lookup (delete t k1) k2 = if k1 = k2 then none else lookup t k2 := by
  intro h
  obtain ⟨hi,hm⟩ := removed h.2 k1 h.1
  apply optExt
  intro z
  unfold lookup delete
  simp only [(treeLook _ h.2 _ _ _ hi).1,hm]
  split
  · grind
  · rw [(treeLook _ h.2 _ _ _ h.1).1]
    grind

/- HOL4: cmp_of (insert t k v) = cmp_of t -/
theorem cmp_of_insert (t : map α β) (k : α) (v : β) : cmp_of (insert t k v) = cmp_of t := by
  rfl

/- HOL4: cmp_of (delete t k) = cmp_of t -/
theorem cmp_of_delete [Nonempty α] [Nonempty β] (t : map α β) (k : α) :
    cmp_of (delete t k) = cmp_of t := by
  rfl

/- HOL4: cmp_of (empty cmp) = cmp -/
theorem cmp_of_empty (cmp : C α) : cmp_of (empty cmp : map α β) = cmp := by
  rfl

/- HOL4: f1 = f2 <=> FLOOKUP f1 = FLOOKUP f2 -/
theorem fmap_FLOOKUP_EQ (f1 f2 : fmap α β) : f1 = f2 ↔ FLOOKUP f1 = FLOOKUP f2 := by
  exact ⟨fun h => by rw [h],fun h => mapExt (congrFun h)⟩

/- HOL4: TotOrd cmp ==> key_set cmp k = {k} -/
theorem TotOrd_key_set (cmp : C α) (k : α) : TotOrd cmp → key_set cmp k = INSERT k EMPTY := by
  intro h
  funext x
  simp [key_set, h.1, INSERT, EMPTY, eq_comm]

/- HOL4: !t cmp.
     TotOrd cmp ==>
     to_fmap cmp t = MAP_KEYS (\x. {x}) (to_fmap (Map cmp t)) -/
theorem to_fmap_thm [Nonempty α] [Nonempty β] : ∀ (t : Tree α β) (cmp : C α),
    TotOrd cmp → balanced_map.to_fmap cmp t =
      MAP_KEYS (fun x => INSERT x EMPTY) (mlmap.to_fmap (Map cmp t)) := by
  intro t cmp hc
  induction t with
  | Tip =>
    apply mapExt
    intro s
    by_cases hs : SING s
    · obtain ⟨x,rfl⟩ := hs
      rw [singLook]
      rfl
    · rw [otherLook _ _ hs]
      rfl
  | Bin n k v l r ihl ihr =>
    rw [balanced_map.to_fmap, ihl, ihr, TotOrd_key_set cmp k hc, mapKeysUnion, mapKeysUpdate]
    rfl

/- HOL4: (map_ok (empty cmp) = TotOrd cmp) /\ to_fmap (empty cmp) = FEMPTY -/
theorem empty_thm (cmp : C α) :
    (map_ok (empty cmp : map α β) ↔ TotOrd cmp) ∧
    to_fmap (empty cmp : map α γ) = FEMPTY := by
  exact ⟨⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩,rfl⟩

/- HOL4: map_ok t ⇒
    size t = FCARD (to_fmap t) -/
theorem size_thm (t : map α β) : map_ok t → size t = FCARD (to_fmap t) := by
  intro h
  obtain ⟨hp,hl⟩ := ascInfo _ h.2 _ h.1
  unfold FCARD
  rw [ascDom _ h,Aux.CARD_eq (LIST_TO_SET ((toAscList t).map Prod.fst)) _ (ascNodup _ h.2 hp) (fun _ => Iff.rfl),List.length_map]
  exact hl.symm

/- HOL4: MAP_KEYS (λx. {x}) f1 = MAP_KEYS (λx. {x}) f2 <=> (f1 = f2) -/
theorem MAP_KEYS_sing_set [Nonempty α] [Nonempty β] (f1 f2 : fmap α β) :
    MAP_KEYS (fun x => INSERT x EMPTY) f1 = MAP_KEYS (fun x => INSERT x EMPTY) f2 ↔ f1 = f2 := by
  constructor
  · intro h
    apply mapExt
    intro x
    rw [← singLook f1 x, ← singLook f2 x, h]
  · intro h
    rw [h]

/- HOL4: MAP_KEYS (λx. {x}) f |+ ({k},v) = MAP_KEYS (λx. {x}) (f |+ (k,v)) -/
theorem MAP_KEYS_sing_set_UPDATE [Nonempty α] [Nonempty β] (f : fmap α β) (k : α) (v : β) :
    FUPDATE (MAP_KEYS (fun x => INSERT x EMPTY) f) (INSERT k EMPTY, v) =
      MAP_KEYS (fun x => INSERT x EMPTY) (FUPDATE f (k, v)) := by
  exact mapKeysUpdate _ _ _

/- HOL4: MAP_KEYS (λx. {x}) f \\ {k} = MAP_KEYS (λx. {x}) (f \\ k) -/
theorem MAP_KEYS_sing_set_DOMSUB [Nonempty α] [Nonempty β] (f : fmap α β) (k : α) :
    fdomsub (MAP_KEYS (fun x => INSERT x EMPTY) f) (INSERT k EMPTY) =
      MAP_KEYS (fun x => INSERT x EMPTY) (fdomsub f k) := by
  apply mapExt
  intro s
  by_cases hs : SING s
  · obtain ⟨x,rfl⟩ := hs
    rw [singLook]
    have eq : INSERT x EMPTY = INSERT k EMPTY ↔ x = k :=
      ⟨singInj,fun h => by rw [h]⟩
    simp only [fdomsub, DRESTRICT, COMPL, singLook]
    simp only [INSERT, EMPTY, or_false] at eq ⊢
    rw [eq]
  · rw [otherLook _ _ hs]
    simp [fdomsub, DRESTRICT, otherLook _ _ hs]

/- HOL4: MAP_KEYS (λx. {x}) f1 ⊌ MAP_KEYS (λx. {x}) f2 =
   MAP_KEYS (λx. {x}) (f1 ⊌ f2) -/
theorem MAP_KEYS_sing_set_FUNION [Nonempty α] [Nonempty β] (f1 f2 : fmap α β) :
    FUNION (MAP_KEYS (fun x => INSERT x EMPTY) f1) (MAP_KEYS (fun x => INSERT x EMPTY) f2) =
      MAP_KEYS (fun x => INSERT x EMPTY) (FUNION f1 f2) := by
  exact mapKeysUnion _ _

/- HOL4: map_ok t ==>
   map_ok (insert t k v) /\
   to_fmap (insert t k v) = (to_fmap t |+ (k, v)) -/
theorem insert_thm (t : map α β) (k : α) (v : β) :
    map_ok t → map_ok (insert t k v) ∧ to_fmap (insert t k v) = FUPDATE (to_fmap t) (k, v) := by
  intro h
  obtain ⟨hi,_,_,hm⟩ := inserted h.2 k v h.1
  refine ⟨⟨hi,h.2⟩,mapExt ?_⟩
  intro x
  apply optExt
  intro y
  change (to_fmap (Map _ _)).look _ = _ ↔ _
  rw [(treeLook _ h.2 _ _ _ hi).2,hm]
  simp only [FUPDATE,Prod.mk.injEq]
  split
  · grind
  · rw [(treeLook _ h.2 _ _ _ h.1).2]
    grind

/- HOL4: map_ok t ==>
   map_ok (delete t k) /\
   to_fmap (delete t k) = (to_fmap t \\ k) -/
theorem delete_thm [Nonempty α] [Nonempty β] (t : map α β) (k : α) :
    map_ok t → map_ok (delete t k) ∧ to_fmap (delete t k) = fdomsub (to_fmap t) k := by
  intro h
  obtain ⟨hi,hm⟩ := removed h.2 k h.1
  refine ⟨⟨hi,h.2⟩,mapExt ?_⟩
  intro x
  apply optExt
  intro y
  change (to_fmap (Map _ _)).look _ = _ ↔ _
  rw [(treeLook _ h.2 _ _ _ hi).2,hm]
  simp only [fdomsub,DRESTRICT,COMPL,INSERT,EMPTY]
  split
  · rw [(treeLook _ h.2 _ _ _ h.1).2]
    grind
  · grind

/- HOL4: map_ok t1 /\ map_ok t2 /\ cmp_of t1 = cmp_of t2 ==>
   map_ok (union t1 t2) /\
   cmp_of (union t1 t2) = cmp_of t1 /\
   to_fmap (union t1 t2) = to_fmap t1 ⊌ to_fmap t2 -/
theorem union_thm (t1 t2 : map α β) :
    map_ok t1 ∧ map_ok t2 ∧ cmp_of t1 = cmp_of t2 →
    map_ok (union t1 t2) ∧ cmp_of (union t1 t2) = cmp_of t1 ∧
    to_fmap (union t1 t2) = FUNION (to_fmap t1) (to_fmap t2) := by
  rcases t1 with ⟨c,s⟩
  rcases t2 with ⟨d,t⟩
  rintro ⟨⟨hs,hc⟩,⟨ht,_⟩,e⟩
  change c = d at e
  subst d
  obtain ⟨hi,he⟩ := combineMap hc none hs ht
  refine ⟨⟨hi,hc⟩,rfl,mapExt ?_⟩
  intro k
  refine (he k).trans ?_
  simp only [FUNION]
  cases (to_fmap (Map c s)).look k <;> cases (to_fmap (Map c t)).look k <;> rfl

/- HOL4: FMERGE_WITH_KEY g (MAP_KEYS (λx. {x}) m1) (MAP_KEYS (λx. {x}) m2) =
  MAP_KEYS (λx. {x}) (FMERGE_WITH_KEY (λk x y. g {k} x y) m1 m2) -/
theorem FMERGE_WITH_KEY_MAP_KEYS [Nonempty α] [Nonempty β] (g : set α → β → β → β)
    (m1 m2 : fmap α β) :
    HOL.FMERGE_WITH_KEY g (MAP_KEYS (fun x => INSERT x EMPTY) m1) (MAP_KEYS (fun x => INSERT x EMPTY) m2) =
    MAP_KEYS (fun x => INSERT x EMPTY) (HOL.FMERGE_WITH_KEY (fun k x y => g (INSERT k EMPTY) x y) m1 m2) := by
  apply mapExt
  intro s
  by_cases hs : SING s
  · obtain ⟨x,rfl⟩ := hs
    rw [singLook]
    simp only [HOL.FMERGE_WITH_KEY, singLook]
  · rw [otherLook _ _ hs]
    simp only [HOL.FMERGE_WITH_KEY, otherLook _ _ hs]

/- HOL4: map_ok t1 ∧ map_ok t2 ∧ cmp_of t1 = cmp_of t2 ⇒
  map_ok (unionWithKey f t1 t2) ∧
  cmp_of (unionWithKey f t1 t2) = cmp_of t1 ∧
  to_fmap (unionWithKey f t1 t2) =
  FMERGE_WITH_KEY f (to_fmap t1) (to_fmap t2) -/
theorem unionWithKey_thm (t1 t2 : map α β) (f : α → β → β → β) :
    map_ok t1 ∧ map_ok t2 ∧ cmp_of t1 = cmp_of t2 →
    map_ok (unionWithKey f t1 t2) ∧ cmp_of (unionWithKey f t1 t2) = cmp_of t1 ∧
    to_fmap (unionWithKey f t1 t2) = HOL.FMERGE_WITH_KEY f (to_fmap t1) (to_fmap t2) := by
  rcases t1 with ⟨c,s⟩
  rcases t2 with ⟨d,t⟩
  rintro ⟨⟨hs,hc⟩,⟨ht,_⟩,e⟩
  change c = d at e
  subst d
  obtain ⟨hi,he⟩ := combineMap hc (some f) hs ht
  refine ⟨⟨hi,hc⟩,rfl,mapExt ?_⟩
  intro k
  refine (he k).trans ?_
  simp only [HOL.FMERGE_WITH_KEY]
  cases (to_fmap (Map c s)).look k <;> cases (to_fmap (Map c t)).look k <;> rfl

/- HOL4: unionWith f t1 t2 = unionWithKey (λk. f) t1 t2 -/
theorem unionWith_lemma (f : β → β → β) (t1 t2 : map α β) :
    unionWith f t1 t2 = unionWithKey (fun _ => f) t1 t2 := by
  rfl

/- HOL4: map_ok t1 ∧ map_ok t2 ∧ cmp_of t1 = cmp_of t2 ⇒
  map_ok (unionWith f t1 t2) ∧
  cmp_of (unionWith f t1 t2) = cmp_of t1 ∧
  to_fmap (unionWith f t1 t2) =
  FMERGE_WITH_KEY (λk x y. f x y) (to_fmap t1) (to_fmap t2) -/
theorem unionWith_thm (t1 t2 : map α β) (f : β → β → β) :
    map_ok t1 ∧ map_ok t2 ∧ cmp_of t1 = cmp_of t2 →
    map_ok (unionWith f t1 t2) ∧ cmp_of (unionWith f t1 t2) = cmp_of t1 ∧
    to_fmap (unionWith f t1 t2) = HOL.FMERGE_WITH_KEY (fun _ x y => f x y) (to_fmap t1) (to_fmap t2) := by
  rw [unionWith_lemma]
  exact unionWithKey_thm _ _ _

/- HOL4: map_ok t ⇒
    (all f t ⇔ ∀k v. lookup t k = SOME v ⇒ f k v) -/
theorem all_thm (t : map α β) (f : α → β → Prop) :
    map_ok t → (all f t ↔ ∀ k v, lookup t k = some v → f k v) := by
  intro h
  constructor
  · intro ha k v e
    exact ha (k,v) ((treeLook _ h.2 k v _ h.1).1.mp e)
  · intro ha
    rintro ⟨k,v⟩ hm
    exact ha k v ((treeLook _ h.2 k v _ h.1).1.mpr hm)

/- HOL4: map_ok t ⇒
    (exists f t ⇔ ∃k v. lookup t k = SOME v ∧ f k v) -/
theorem exists_thm (t : map α β) (f : α → β → Prop) :
    map_ok t → (mlmap.exists f t ↔ ∃ k v, lookup t k = some v ∧ f k v) := by
  intro h
  constructor
  · rintro ⟨⟨k,v⟩,hm,hf⟩
    exact ⟨k,v,(treeLook _ h.2 k v _ h.1).1.mpr hm,hf⟩
  · rintro ⟨k,v,e,hf⟩
    exact ⟨(k,v),(treeLook _ h.2 k v _ h.1).1.mp e,hf⟩

/- HOL4: (∀x. x ∈ ks ⇒ SING x) ⇒
  FDIFF (MAP_KEYS (λx. {x}) m) ks =
  MAP_KEYS (λx. {x}) (FDIFF m (BIGUNION ks)) -/
theorem FDIFF_MAP_KEYS [Nonempty α] [Nonempty β] (ks : set (set α)) (m : fmap α β) :
    (∀ x, x ∈ ks → SING x) →
    FDIFF (MAP_KEYS (fun x => INSERT x EMPTY) m) ks =
      MAP_KEYS (fun x => INSERT x EMPTY) (FDIFF m (BIGUNION ks)) := by
  intro hk
  apply mapExt
  intro s
  by_cases hs : SING s
  · obtain ⟨x,rfl⟩ := hs
    rw [singLook]
    have he : BIGUNION ks x ↔ ks (INSERT x EMPTY) := by
      constructor
      · rintro ⟨a,ha,hx⟩
        obtain ⟨y,rfl⟩ := hk a ha
        have : x = y := hx.resolve_right id
        rwa [this]
      · exact fun h => ⟨_,h,Or.inl rfl⟩
    simp only [FDIFF,DRESTRICT,COMPL,singLook,he]
  · rw [otherLook _ _ hs]
    simp [FDIFF,DRESTRICT,otherLook _ _ hs]

/- HOL4: map_ok t ⇒
    map_ok (filterWithKey f t) ∧
    to_fmap (filterWithKey f t) =
    FDIFF (to_fmap t)
          {k | (k,v) | FLOOKUP (to_fmap t) k = SOME v ∧ ¬f k v} -/
theorem filterWithKey_thm [Nonempty α] [Nonempty β] (t : map α β) (f : α → β → Prop) :
    map_ok t → map_ok (filterWithKey f t) ∧
    to_fmap (filterWithKey f t) =
      FDIFF (to_fmap t) (fun k => ∃ v, FLOOKUP (to_fmap t) k = some v ∧ ¬ f k v) := by
  intro h
  obtain ⟨ht,ho⟩ := invParts h.2 h.1
  obtain ⟨hf,he⟩ := filtered f ht
  have hi := restore h.2 hf (by rw [he]; exact ho.sublist List.filter_sublist)
  refine ⟨⟨hi,h.2⟩,mapExt ?_⟩
  intro x
  apply optExt
  intro y
  change (to_fmap (Map _ _)).look _ = _ ↔ _
  rw [(treeLook _ h.2 _ _ _ hi).2,he,List.mem_filter,← (treeLook _ h.2 _ _ _ h.1).2]
  change (to_fmap t).look x = some y ∧ _ ↔ _
  simp only [FDIFF,DRESTRICT,COMPL,FLOOKUP,decide_eq_true_eq]
  split <;> grind

/- HOL4: map_ok t ==> lookup t k = FLOOKUP (to_fmap t) k -/
theorem lookup_thm (t : map α β) (k : α) : map_ok t → lookup t k = FLOOKUP (to_fmap t) k := by
  intro h
  have eq (v : β) : lookup t k = some v ↔ FLOOKUP (to_fmap t) k = some v :=
    (treeLook _ h.2 k v _ h.1).1.trans (treeLook _ h.2 k v _ h.1).2.symm
  cases e : lookup t k with
  | some v => exact ((eq v).mp e).symm
  | none =>
    cases f : FLOOKUP (to_fmap t) k with
    | none => rfl
    | some v => exact (by have := (eq v).mpr f; grind)

/- HOL4: map_ok f1 ∧ map_ok f2 ∧ cmp_of f1 = cmp_of f2 ⇒
    map_ok (diff f1 f2) ∧
    to_fmap (diff f1 f2) =
    fdiff_fdom (to_fmap f1) (to_fmap f2) -/
theorem diff_thm [Nonempty α] [Nonempty β] (f1 : map α β) (f2 : map α γ) :
    map_ok f1 ∧ map_ok f2 ∧ cmp_of f1 = cmp_of f2 →
    map_ok (diff f1 f2) ∧ to_fmap (diff f1 f2) = fdiff_fdom (to_fmap f1) (to_fmap f2) := by
  rintro ⟨h1,h2,hc⟩
  unfold diff
  obtain ⟨ho,ht⟩ := filterWithKey_thm f1 (fun k _ => balanced_map.lookup f1.cmp k f2.tree = none) h1
  refine ⟨ho,?_⟩
  rw [ht]
  apply mapExt
  intro k
  change f1.cmp = f2.cmp at hc
  have he : balanced_map.lookup f1.cmp k f2.tree = (to_fmap f2).look k := by
    rw [hc]
    exact lookup_thm _ _ h2
  simp only [fdiff_fdom, FDIFF,DRESTRICT,COMPL,FDOM,FLOOKUP,he]
  have aux (x : Option γ) : x.isSome = true ↔ x ≠ none := by cases x <;> simp
  cases h : (to_fmap f1).look k <;> simp [aux]

/- HOL4: filter f t = filterWithKey (λk. f) t -/
theorem filter_lemma [Nonempty α] [Nonempty β] (f : β → Prop) (t : map α β) :
    filter f t = filterWithKey (fun _ => f) t := by
  rfl

/- HOL4: map_ok t ⇒
    map_ok (filter f t) ∧
    to_fmap (filter f t) =
    FDIFF (to_fmap t) {k | (k,v) | FLOOKUP (to_fmap t) k = SOME v ∧ ¬f v} -/
theorem filter_thm [Nonempty α] [Nonempty β] (t : map α β) (f : β → Prop) :
    map_ok t → map_ok (filter f t) ∧
    to_fmap (filter f t) = FDIFF (to_fmap t) (fun k => ∃ v, FLOOKUP (to_fmap t) k = some v ∧ ¬ f v) := by
  rw [filter_lemma]
  exact filterWithKey_thm _ _

/- HOL4: map_ok t ⇒
    all f (filterWithKey f t) -/
theorem filterWithKey_all [Nonempty α] [Nonempty β] (t : map α β) (f : α → β → Prop) :
    map_ok t → all f (filterWithKey f t) := by
  intro h
  obtain ⟨ho,ht⟩ := filterWithKey_thm t f h
  refine (all_thm _ f ho).mpr ?_
  intro k v hv
  rw [lookup_thm _ _ ho,ht] at hv
  simp only [FLOOKUP,FDIFF,DRESTRICT,COMPL] at hv
  split at hv
  · rename_i hn
    exact Classical.byContradiction fun hf => hn ⟨v,hv,hf⟩
  · contradiction

/- HOL4: map_ok t ⇒
   SORTED (λx y. cmp_of t x y = Less) (MAP FST (toAscList t)) ∧
   ALL_DISTINCT (MAP FST (toAscList t)) ∧
   FDOM (to_fmap t) = set (MAP FST (toAscList t)) -/
theorem MAP_FST_toAscList (t : map α β) :
    map_ok t → SORTED (fun x y => cmp_of t x y = LESS) (MAP Prod.fst (toAscList t)) ∧
    ALL_DISTINCT (MAP Prod.fst (toAscList t)) ∧
    FDOM (to_fmap t) = LIST_TO_SET (MAP Prod.fst (toAscList t)) := by
  intro h
  have hp := (ascInfo _ h.2 _ h.1).1
  refine ⟨?_,?_,ascDom _ h⟩
  · suffices ∀ xs : List α, xs.Pairwise (fun x y => cmp_of t x y = LESS) →
        SORTED (fun x y => cmp_of t x y = LESS) xs from this _ hp
    intro xs hs
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp hs
      cases xs with
      | nil => trivial
      | cons y ys => exact ⟨a y (by simp),ih b⟩
  · suffices ∀ xs : List α, xs.Nodup → ALL_DISTINCT xs from this _ (ascNodup _ h.2 hp)
    intro xs hs
    induction xs with
    | nil => trivial
    | cons x xs ih => exact ⟨(List.nodup_cons.mp hs).1,ih (List.nodup_cons.mp hs).2⟩

/- HOL4: map_ok t /\ MEM (k,v) (toAscList t) ==> FLOOKUP (to_fmap t) k = SOME v -/
theorem MEM_toAscList (t : map α β) (k : α) (v : β) :
    map_ok t ∧ MEM (k, v) (toAscList t) → FLOOKUP (to_fmap t) k = some v := by
  rintro ⟨h,hm⟩
  exact (treeLook _ h.2 k v _ h.1).2.mpr hm

end mlmap
