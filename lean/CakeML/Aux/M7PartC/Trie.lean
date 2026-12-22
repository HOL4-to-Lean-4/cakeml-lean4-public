import CakeML.Prelude.Cv

noncomputable section
open Classical
namespace Aux.M7PartC
open HOL str_trie
variable {α β : Type}
set_option maxHeartbeats 2000000

theorem ordEq {a b : char} (h : ORD a = ORD b) : a = b := by
  cases a; cases b; exact congrArg char.mk (Fin.ext h)

def atKey : str_trie α → string → Option α
  | Nothing, _ => none
  | Just y, [] => some y
  | Just _, _::_ => none
  | Branch _ _ r, [] => atKey r []
  | Branch c t r, x::xs => if x = c then atKey t xs else atKey r (x::xs)

def ordered : str_trie α → Nat → Prop
  | Branch c t r, n => n ≤ ORD c ∧ t ≠ Nothing ∧ ordered t 0 ∧ ordered r (ORD c + 1)
  | _, _ => True

theorem early {t : str_trie α} {n : Nat} (h : ordered t n)
    {x : char} (hx : ORD x < n) (s : string) : atKey t (x::s) = none := by
  induction t generalizing n with
  | Nothing | Just => rfl
  | Branch c t r _ ih =>
    obtain ⟨hc,_,_,hr⟩ := h
    have ne : x ≠ c := by intro e; subst c; omega
    simp [atKey,ne,ih hr (by omega)]

theorem makeKey (s k : string) (v : α) :
    atKey (st_make s v) k = if k = s then some v else none := by
  induction s generalizing k with
  | nil => cases k <;> simp [st_make,atKey]
  | cons x s ih =>
    cases k <;> simp [st_make,atKey,ih] <;> split <;> simp_all

theorem orderedMake (s : string) (v : α) :
    st_make s v ≠ Nothing ∧ ordered (st_make s v) 0 := by
  induction s <;> simp_all [st_make,ordered]

theorem setNil (t : str_trie α) (k : string) (v : α) :
    atKey (st_set_nil t v) k = if k = [] then some v else atKey t k := by
  induction t generalizing k <;> cases k <;> simp_all [st_set_nil,atKey]

theorem setBranch (c x : char) (t r : str_trie α) (s : string) (v : α) :
    st_set (Branch c t r) (x::s) v =
    if ORD x < ORD c then Branch x (st_make s v) (Branch c t r)
    else if ORD c < ORD x then Branch c t (st_set r (x::s) v)
    else Branch c (st_set t s v) r := by
  cases s <;> simp [st_set,st_set_cons,char_lt,char_gt,gt_iff_lt]

theorem orderedSet (t : str_trie α) (s : string) (v : α) (n : Nat)
    (h : ordered t n) (hs : ∀ c l, s = c::l → n ≤ ORD c) :
    st_set t s v ≠ Nothing ∧ ordered (st_set t s v) n := by
  induction t generalizing s n with
  | Nothing | Just =>
    cases s with
    | nil => simp [st_set,st_set_nil,ordered]
    | cons c s => simp [st_set,st_set_cons,ordered,hs c s rfl,(orderedMake s v).1,(orderedMake s v).2]
  | Branch c t r it ir =>
    obtain ⟨hc,ht,ot,or⟩ := h
    cases s with
    | nil =>
      have i := ir [] _ or (by simp)
      simp [st_set,st_set_nil,ordered,hc,ht,ot] at i ⊢
      exact i.2
    | cons x s =>
      have hx := hs x s rfl
      rw [setBranch]
      split
      · simp [ordered,hx,(orderedMake s v).1,(orderedMake s v).2,ht,ot,or]; omega
      split
      · have i := ir (x::s) _ or (by simp; omega)
        simp [ordered,hc,ht,ot,i.2]
      · have i := it s 0 ot (by simp)
        simp [ordered,hc,i.1,i.2,or]

theorem setKey (t : str_trie α) (s k : string) (v : α) {n : Nat} (h : ordered t n) :
    atKey (st_set t s v) k = if k = s then some v else atKey t k := by
  induction t generalizing s k n with
  | Nothing | Just =>
    cases s with
    | nil => exact setNil _ _ _
    | cons x s => cases k <;> simp [st_set,st_set_cons,atKey,makeKey] <;> grind
  | Branch c t r it ir =>
    cases s with
    | nil => exact setNil _ _ _
    | cons x s =>
      obtain ⟨hc,ht,ot,hr⟩ := h
      rw [setBranch]
      split
      · cases k with
        | nil => rfl
        | cons y ys =>
          have ne : x ≠ c := by intro e; subst x; omega
          by_cases he : y = x
          · subst y; simp [atKey,makeKey,ne,early hr (x := x) (by omega)]
          · simp [atKey,he]
      split
      · cases k <;> simp [atKey,ir _ _ hr] <;> grind
      · have : x = c := ordEq (by omega)
        subst x
        cases k <;> simp [atKey,it _ _ ot] <;> grind

theorem listCard {s : set α} (l : List α) (nd : l.Nodup) (hm : ∀ x, s x ↔ x ∈ l) :
    FINITE s ∧ CARD s = l.length := by
  have hf : FINITE s := by
    clear nd
    induction l generalizing s with
    | nil =>
      rw [show s = EMPTY by funext x; simp [hm,EMPTY]]
      exact .empty
    | cons x l ih =>
      rw [show s = INSERT x (fun y => y ∈ l) by funext y; simp [hm,INSERT]]
      exact .insert _ _ (ih (by simp))
  refine ⟨hf,?_⟩
  have iffNd : ∀ xs : List α, ALL_DISTINCT xs ↔ xs.Nodup := by
    intro xs; induction xs <;> simp_all [ALL_DISTINCT]
  have ex : ∃ n, ∃ xs : List α, ALL_DISTINCT xs ∧ (∀ x, s x ↔ x ∈ xs) ∧ xs.length = n :=
    ⟨_,l,(iffNd _).mpr nd,hm,rfl⟩
  unfold CARD
  rw [if_pos hf]
  obtain ⟨xs,hx,he,hlen⟩ := Classical.epsilon_spec ex
  rw [← hlen]
  have le : ∀ a b : List α, a.Nodup → a ⊆ b → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => simp
    | cons x a ih =>
      intro b ha sub
      have hb := sub (List.mem_cons_self ..)
      rw [List.nodup_cons] at ha
      have step := ih (b.erase x) ha.2 (fun y hy =>
        (List.mem_erase_of_ne (by grind : y ≠ x)).mpr (sub (List.mem_cons_of_mem _ hy)))
      rw [List.length_erase_of_mem hb] at step
      have := List.length_pos_of_mem hb
      simp; omega
  exact Nat.le_antisymm (le xs l ((iffNd _).mp hx) (fun x h => (hm x).mp ((he x).mpr h)))
    (le l xs nd (fun x h => (he x).mp ((hm x).mpr h)))

theorem domainList [Nonempty α] (m : fmap α β) :
    (SET_TO_LIST (FDOM m)).Nodup ∧ ∀ x, FDOM m x ↔ x ∈ SET_TO_LIST (FDOM m) := by
  obtain ⟨l,hl⟩ := m.finite
  have sub : ∀ ys : List α, ∃ zs : List α, zs.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ zs := by
    intro ys
    induction ys with
    | nil => exact ⟨[],by simp⟩
    | cons a ys ih =>
      obtain ⟨zs,nd,h⟩ := ih
      by_cases ha : a ∈ zs
      · exact ⟨zs,nd,by simp [h]; grind⟩
      · exact ⟨a::zs,by simp [nd,ha,h]⟩
  obtain ⟨xs,hn,he⟩ := sub (l.filter (fun x => (m.look x).isSome))
  have hm : ∀ x, FDOM m x ↔ x ∈ xs := by
    intro x
    rw [← he,List.mem_filter]
    exact ⟨fun h => ⟨hl x h,h⟩,And.right⟩
  obtain ⟨hf,hc⟩ := listCard xs hn hm
  rw [SET_TO_LIST,if_pos hf,hc]
  suffices ∀ (n : Nat) (s : set α) (ys : List α), ys.length = n → ys.Nodup →
      (∀ x, s x ↔ x ∈ ys) → (_root_.Aux.SET_TO_LIST_fuel n s).Perm ys by
    have hp := this _ _ _ rfl hn hm
    exact ⟨hp.nodup_iff.mpr hn,fun x => (hm x).trans hp.mem_iff.symm⟩
  intro n
  induction n with
  | zero => intro s ys h _ _; obtain rfl := List.length_eq_zero_iff.mp h; rfl
  | succ n ih =>
    intro s ys h nd eq
    have hs : s ≠ EMPTY := by
      rintro rfl
      cases ys with
      | nil => simp at h
      | cons a as => exact (eq a).mpr (List.mem_cons_self ..)
    have ha : CHOICE s ∈ ys := (eq _).mp ((CHOICE_pick s).property hs)
    rw [_root_.Aux.SET_TO_LIST_fuel, if_neg hs]
    refine List.Perm.trans (.cons _ (ih _ _ ?_ (nd.erase _) ?_)) (List.perm_cons_erase ha).symm
    · rw [List.length_erase_of_mem ha,h]; rfl
    · intro x
      rw [nd.mem_erase_iff]
      exact ⟨fun h => ⟨h.2,(eq _).mp h.1⟩, fun h => ⟨(eq _).mpr h.2,h.1⟩⟩

def trie [Nonempty α] (m : fmap string α) := st_sets Nothing (fmap_to_alist m)

theorem orderedSets (l : List (string × α)) : ordered (st_sets Nothing l) 0 := by
  induction l with
  | nil => trivial
  | cons hd l ih =>
    rcases hd with ⟨x,v⟩
    exact (orderedSet _ x v 0 ih (by simp)).2

theorem trieKey [Nonempty α] (m : fmap string α) (k : string) :
    atKey (trie m) k = FLOOKUP m k := by
  have all : ∀ l : List string,
      atKey (st_sets Nothing (l.map fun x => (x,FAPPLY m x))) k =
        if k ∈ l then some (FAPPLY m k) else none := by
    intro l
    induction l with
    | nil => simp [st_sets,atKey]
    | cons x l ih =>
      rw [List.map_cons,st_sets,setKey _ _ _ _ (orderedSets _),ih]
      simp; grind
  rw [trie,fmap_to_alist,all]
  simp only [← (domainList m).2]
  unfold FDOM FLOOKUP FAPPLY
  cases m.look k <;> simp

theorem flatKey {t : str_trie α} {n : Nat} (h : ordered t n) (s : string) (a : α) :
    (s,a) ∈ st_flat t ↔ atKey t s = some a := by
  induction t generalizing s n with
  | Nothing | Just => cases s <;> simp [st_flat,atKey,eq_comm]
  | Branch c t r it ir =>
    obtain ⟨_,_,ht,hr⟩ := h
    cases s with
    | nil => simp [st_flat,atKey,ir hr]
    | cons x s =>
      by_cases e : c = x
      · subst x
        simp [st_flat,atKey,it ht,ir hr,early hr (x := c) (by omega)]
      · simp [st_flat,atKey,e,Ne.symm e,ir hr]

theorem flatKeys {t : str_trie α} {n : Nat} (h : ordered t n) :
    ((st_flat t).map Prod.fst).Nodup := by
  induction t generalizing n with
  | Nothing | Just => simp [st_flat]
  | Branch c t r it ir =>
    obtain ⟨_,_,ht,hr⟩ := h
    rw [st_flat,List.map_append,List.map_map]
    change (List.map (List.cons c ∘ Prod.fst) (st_flat t) ++ _).Nodup
    rw [← List.map_map (f := Prod.fst) (g := List.cons c), List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun _ _ h e => h (List.cons.inj e).2) (it ht),ir hr,?_⟩
    rintro k hk _ hk' rfl
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨⟨_,v⟩,hv,rfl⟩ := List.mem_map.mp hk'
    have hh := (flatKey hr _ _).mp hv
    rw [early hr (by omega)] at hh
    contradiction

theorem cardFlat (f : α → cv) (t : str_trie α) :
    cv_st_card (from_str_trie f t) = cv.Num (st_flat t).length := by
  induction t <;> rw [cv_st_card] <;>
    simp_all [from_str_trie,st_flat,cv_ispair,cv_lt,cv_fst,cv_snd,c2b,cv_add,c2n]

theorem decodeTrie (f : α → cv) (g : cv → α) (h : from_to f g) (t : str_trie α) :
    to_str_trie g (from_str_trie f t) = t := by
  have hc : ∀ c, to_char (from_char c) = c := by
    rintro ⟨⟨i,hi⟩⟩
    simp [from_char,to_char,CHR,c2n,ORD,hi]
  induction t <;> simp_all [from_str_trie,to_str_trie,cv_snd,from_to]

theorem readFlat (l : List (string × α)) (s : string) (a : α) (hd : (l.map Prod.fst).Nodup) :
    FLOOKUP (alist_to_fmap l) s = some a ↔ (s,a) ∈ l := by
  induction l with
  | nil => simp [FLOOKUP,alist_to_fmap,FEMPTY]
  | cons hd' l ih =>
    obtain ⟨k,v⟩ := hd'
    simp only [List.map_cons,List.nodup_cons] at hd
    change FLOOKUP (FUPDATE (alist_to_fmap l) (k,v)) s = some a ↔ _
    by_cases h : s = k
    · subst k
      have hx : (s,a) ∉ l := fun ha => hd.1 (List.mem_map.mpr ⟨_,ha,rfl⟩)
      simp [FLOOKUP,FUPDATE,hx,eq_comm]
    · simp only [FLOOKUP,FUPDATE,if_neg h]
      rw [show (alist_to_fmap l).look s = some a ↔ _ from ih hd.2]
      simp [h]

theorem mapExt {m m' : fmap α β} (e : ∀ k, FLOOKUP m k = FLOOKUP m' k) : m = m' := by
  cases m; cases m'; congr; exact funext e

theorem roundTrie [Nonempty α] (f : α → cv) (g : cv → α) (h : from_to f g) (m : fmap string α) :
    to_string_fmap g (from_string_fmap f m) = m := by
  change alist_to_fmap (st_flat (to_str_trie g (from_str_trie f (trie m)))) = m
  rw [decodeTrie _ _ h]
  have ht : ordered (trie m) 0 := orderedSets _
  apply mapExt
  intro k
  have eq : ∀ a, FLOOKUP (alist_to_fmap (st_flat (trie m))) k = some a ↔ FLOOKUP m k = some a :=
    fun a => by rw [readFlat _ _ _ (flatKeys ht),flatKey ht,trieKey]
  cases e : FLOOKUP m k with
  | some a => exact (eq a).mpr e
  | none =>
    cases e' : FLOOKUP (alist_to_fmap (st_flat (trie m))) k with
    | none => rfl
    | some a => have := (eq a).mp e'; grind

theorem cvTest (i j : Nat) : c2b (cv_lt (.Num i) (.Num j)) ↔ i < j := by
  simp only [cv_lt,c2b]
  split <;> simp_all

theorem cvGet (f : α → cv) (t : str_trie α) (k : string) {n : Nat} (h : ordered t n) :
    cv_st_get (from_str_trie f t) (from_list from_char k) = from_option f (atKey t k) := by
  have nil : ∀ u : str_trie α, cv_st_get_nil (from_str_trie f u) = from_option f (atKey u []) := by
    intro u
    induction u <;> rw [cv_st_get_nil] <;>
      simp_all [from_str_trie,atKey,cv_ispair,cv_fst,cv_snd,cv_lt,c2b,from_option]
  induction t generalizing k n with
  | Nothing | Just =>
    cases k with
    | nil => rw [cv_st_get]; simp [from_list,cv_if,cv_ispair,c2b,nil]
    | cons x s =>
      rw [cv_st_get]
      simp [from_list,cv_if,cv_ispair,c2b,cv_fst,cv_snd]
      rw [cv_st_get_cons]
      simp [atKey,from_option,from_str_trie,cv_ispair,c2b,cv_lt,cv_fst]
  | Branch c t r it ir =>
    obtain ⟨_,_,ht,hr⟩ := h
    cases k with
    | nil => rw [cv_st_get]; simp [from_list,cv_if,cv_ispair,c2b,nil]
    | cons x s =>
      have rr := ir (x::s) hr
      rw [cv_st_get] at rr ⊢
      simp [from_list,cv_if,cv_ispair,c2b,cv_fst,cv_snd] at rr ⊢
      rw [cv_st_get_cons]
      simp only [from_str_trie,cv_ispair,cv_fst,cv_snd,from_char,cv_if,cvTest,atKey]
      change cv_st_get_cons _ (.Num (ORD x)) _ = _ at rr
      by_cases e : x = c
      · subst x; simpa [c2b] using it s ht
      by_cases lt : ORD x < ORD c
      · simp [c2b,e,lt,early hr (x := x) (by omega),from_option]
      have gt : ORD c < ORD x := by
        apply Classical.byContradiction; intro no
        exact e (ordEq (by omega))
      simp [c2b,e,lt,gt,rr]

theorem hasKey {t : str_trie α} {n : Nat} (ht : ordered t n) (ne : t ≠ Nothing) :
    ∃ s, atKey t s ≠ none := by
  induction t generalizing n with
  | Nothing => contradiction
  | Just v => exact ⟨[],by simp [atKey]⟩
  | Branch c t r it _ =>
    obtain ⟨s,h⟩ := it ht.2.2.1 ht.2.1
    exact ⟨c::s,by simp [atKey,h]⟩

theorem minKey {c : char} {t r u : str_trie α} {m n : Nat} (h : ordered (Branch c t r) m)
    (hu : ordered u n) (e : ∀ s, atKey (Branch c t r) s = atKey u s) :
    ∃ t' r', u = Branch c t' r' ∨ ∃ d, u = Branch d t' r' ∧ ORD d < ORD c := by
  obtain ⟨s,hs⟩ := hasKey h.2.2.1 h.2.1
  have he := e (c::s)
  cases u with
  | Nothing | Just => simp [atKey,hs] at he
  | Branch d a b =>
    refine ⟨a,b,?_⟩
    by_cases hd : ORD d < ORD c
    · exact .inr ⟨d,rfl,hd⟩
    by_cases eq : c = d
    · exact .inl (by rw [eq])
    have lt : ORD c < ORD d := by
      apply Classical.byContradiction; intro h; exact eq (ordEq (by omega))
    simp [atKey,eq,early hu.2.2.2 (x := c) (by omega),hs] at he

theorem trieExt {t u : str_trie α} {m n : Nat} (h : ordered t m) (hu : ordered u n)
    (e : ∀ s, atKey t s = atKey u s) : t = u := by
  induction t generalizing m n u with
  | Nothing =>
    by_cases en : u = Nothing
    · exact en.symm
    obtain ⟨s,hs⟩ := hasKey hu en
    exact False.elim (hs (e s).symm)
  | Just v =>
    cases u with
    | Nothing | Just => simpa [atKey] using e []
    | Branch d a b =>
      obtain ⟨_,_,h'⟩ := minKey hu h (fun s => (e s).symm)
      simp at h'
  | Branch c t r it ir =>
    have hm := minKey h hu e
    cases u with
    | Nothing | Just => simp at hm
    | Branch d a b =>
      have hn := minKey hu h (fun s => (e s).symm)
      simp at hm hn
      have : c = d := by grind
      subst d
      congr 1
      · exact it h.2.2.1 hu.2.2.1 (fun s => by simpa [atKey] using e (c::s))
      · apply ir h.2.2.2 hu.2.2.2
        intro s
        cases s with
        | nil => exact e []
        | cons x s =>
          by_cases he : x = c
          · subst x; rw [early h.2.2.2 (by omega),early hu.2.2.2 (by omega)]
          · simpa [atKey,he] using e (x::s)

theorem orderedTrie [Nonempty α] (m : fmap string α) : ordered (trie m) 0 := orderedSets _

theorem trieSet [Nonempty α] (m : fmap string α) (s : string) (v : α) :
    trie (FUPDATE m (s,v)) = st_set (trie m) s v := by
  apply trieExt (orderedTrie _) (orderedSet _ _ _ 0 (orderedTrie m) (by simp)).2
  intro k
  rw [trieKey,setKey _ _ _ _ (orderedTrie m),trieKey]
  simp [FUPDATE,FLOOKUP]

theorem cvMake (f : α → cv) (s : string) (v : α) :
    cv_st_make (from_list from_char s) (f v) = from_str_trie f (st_make s v) := by
  induction s <;> rw [cv_st_make] <;>
    simp_all [st_make,from_list,from_str_trie,cv_ispair,cv_fst,cv_snd,c2b]

theorem cvSet (f : α → cv) (t : str_trie α) (s : string) (v : α) :
    cv_st_set (from_str_trie f t) (from_list from_char s) (f v) = from_str_trie f (st_set t s v) := by
  have nil : ∀ a : str_trie α, cv_st_set_nil (from_str_trie f a) (f v) =
      from_str_trie f (st_set_nil a v) := by
    intro a
    induction a <;> rw [cv_st_set_nil] <;>
      simp_all [from_str_trie,st_set_nil,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
  induction t generalizing s with
  | Nothing | Just =>
    cases s with
    | nil => simp [cv_st_set,st_set,from_list,cv_if,c2b,cv_ispair,nil]
    | cons x s =>
      simp [cv_st_set,from_list,cv_if,c2b,cv_ispair,cv_fst,cv_snd]
      rw [cv_st_set_cons]
      simp [st_set,st_set_cons,from_str_trie,cv_ispair,cv_fst,cv_snd,c2b,cv_lt,cvMake]
  | Branch c t r it ir =>
    cases s with
    | nil => simp [cv_st_set,st_set,from_list,cv_if,c2b,cv_ispair,nil]
    | cons x s =>
      have rr := ir (x::s)
      have tt := it s
      simp [cv_st_set,from_list,cv_if,c2b,cv_ispair,cv_fst,cv_snd] at rr ⊢
      rw [cv_st_set_cons,setBranch]
      simp only [from_str_trie,cv_ispair,cv_fst,cv_snd,cv_if,from_char,cvTest,cvMake,cv_st_set] at tt rr ⊢
      simp only [c2b] at tt
      by_cases h : ORD x < ORD c <;> by_cases h' : ORD c < ORD x <;>
        simp [h,h',c2b,from_str_trie,from_char,tt,rr]

theorem lower {t : str_trie α} {m n : Nat} (ht : ordered t m) (le : n ≤ m) :
    ordered t n := by
  cases t with
  | Nothing | Just => trivial
  | Branch c a b => exact ⟨Nat.le_trans le ht.1, ht.2⟩

theorem mkOrdered {t r : str_trie α} {n : Nat} {c : char} (hc : n ≤ ORD c)
    (ht : ordered t 0) (hr : ordered r (ORD c + 1)) : ordered (mk_Branch c t r) n := by
  cases t with
  | Nothing => exact lower hr (by omega)
  | Just | Branch => exact ⟨hc,by simp,ht,hr⟩

theorem mkKey {r : str_trie α} (c : char) (t : str_trie α) (hr : ordered r (ORD c + 1))
    (s : string) : atKey (mk_Branch c t r) s = atKey (Branch c t r) s := by
  cases t <;> try rfl
  cases s with
  | nil => rfl
  | cons x s =>
    by_cases e : x = c
    · subst x; simp [mk_Branch,atKey,early hr (x := c) (by omega)]
    · simp [mk_Branch,atKey,e]

theorem delBranch (c x : char) (t r : str_trie α) (s : string) :
    st_del (Branch c t r) (x::s) =
    if ORD x < ORD c then Branch c t r
    else if ORD c < ORD x then Branch c t (st_del r (x::s))
    else mk_Branch c (st_del t s) r := by
  cases s <;> simp [st_del,st_del_cons,char_lt,char_gt,gt_iff_lt]

theorem delSpec (t : str_trie α) (s : string) {n : Nat} (h : ordered t n) :
    ordered (st_del t s) n ∧
    ∀ k, atKey (st_del t s) k = if k = s then none else atKey t k := by
  induction t generalizing s n with
  | Nothing | Just =>
    cases s <;> simp [st_del,st_del_nil,st_del_cons,ordered,atKey] <;> try (intro k; cases k <;> simp [atKey])
  | Branch c t r it ir =>
    obtain ⟨hc,ht,ot,hr⟩ := h
    cases s with
    | nil =>
      obtain ⟨ho,he⟩ := ir [] hr
      simp only [st_del,st_del_nil] at ho he ⊢
      exact ⟨⟨hc,ht,ot,ho⟩,fun k => by cases k <;> simp [atKey,he]⟩
    | cons x s =>
      rw [delBranch]
      split
      · refine ⟨⟨hc,ht,ot,hr⟩,fun k => ?_⟩
        split
        · subst k; exact early (t := Branch c t r) (n := ORD c) ⟨Nat.le_refl _,ht,ot,hr⟩ (by omega) _
        · rfl
      split
      · obtain ⟨ho,he⟩ := ir (x::s) hr
        refine ⟨⟨hc,ht,ot,ho⟩,fun k => ?_⟩
        cases k <;> simp [atKey,he] <;> grind
      · have : x = c := ordEq (by omega)
        subst x
        obtain ⟨ho,he⟩ := it s ot
        refine ⟨mkOrdered hc ho hr,fun k => ?_⟩
        rw [mkKey _ _ hr]
        cases k <;> simp [atKey,he] <;> grind

theorem cvBranch (f : α → cv) (c : char) (t r : str_trie α) :
    cv_mk_Branch (.Num (ORD c)) (from_str_trie f t) (from_str_trie f r) =
      from_str_trie f (mk_Branch c t r) := by
  cases t <;> simp [cv_mk_Branch,cv_if,cv_ispair,cv_lt,cv_fst,cv_snd,c2b,from_str_trie,mk_Branch,from_char]

theorem cvDel (f : α → cv) (t : str_trie α) (s : string) :
    cv_st_del (from_str_trie f t) (from_list from_char s) = from_str_trie f (st_del t s) := by
  have nil : ∀ a : str_trie α, cv_st_del_nil (from_str_trie f a) =
      from_str_trie f (st_del_nil a) := by
    intro a
    induction a <;> rw [cv_st_del_nil] <;>
      simp_all [from_str_trie,st_del_nil,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
  induction t generalizing s with
  | Nothing | Just =>
    cases s with
    | nil => simp [cv_st_del,st_del,from_list,cv_if,c2b,cv_ispair,nil]
    | cons x s =>
      simp [cv_st_del,from_list,cv_if,c2b,cv_ispair,cv_fst,cv_snd]
      rw [cv_st_del_cons]
      simp [st_del,st_del_cons,from_str_trie,cv_ispair,cv_fst,cv_snd,c2b,cv_lt]
  | Branch c t r it ir =>
    cases s with
    | nil => simp [cv_st_del,st_del,from_list,cv_if,c2b,cv_ispair,nil]
    | cons x s =>
      have rr := ir (x::s)
      have tt := it s
      simp [cv_st_del,from_list,cv_if,c2b,cv_ispair,cv_fst,cv_snd] at rr ⊢
      rw [cv_st_del_cons,delBranch]
      simp only [from_str_trie,cv_ispair,cv_fst,cv_snd,cv_if,from_char,cvTest,cv_st_del] at tt rr ⊢
      simp only [c2b] at tt
      by_cases h : ORD x < ORD c <;> by_cases h' : ORD c < ORD x <;>
        simp [h,h',c2b,from_str_trie,from_char,tt,rr,cvBranch]



theorem cvUnion (f : α → cv) (t : str_trie α) (u : str_trie α) :
    cv_st_union (from_str_trie f t) (from_str_trie f u) = from_str_trie f (st_union t u) := by
  induction t, u using st_union.induct
  case case1 u => cases u <;> rw [cv_st_union,st_union] <;>
    simp [from_str_trie,cv_ispair,cv_fst,cv_snd,cv_lt,c2b]
  case case2 t ne => cases t <;> rw [cv_st_union,st_union] <;>
    simp [from_str_trie,cv_ispair,cv_fst,cv_snd,cv_lt,c2b]
  all_goals
    rw [cv_st_union,st_union]
    simp only [from_str_trie,from_char,cv_ispair,cv_if,cv_fst,cv_snd,cvTest] at *
    simp_all only [if_pos,if_neg]
    simp_all [c2b,from_str_trie,from_char]

theorem cvInter (f : α → cv) (g : β → cv) (t : str_trie α) (u : str_trie β) :
    cv_st_inter (from_str_trie f t) (from_str_trie g u) = from_str_trie f (st_inter t u) := by
  induction t, u using st_inter.induct
  case case1 u => cases u <;> rw [cv_st_inter,st_inter] <;>
    simp [from_str_trie,cv_ispair,cv_fst,cv_snd,cv_lt,c2b]
  case case2 t ne => cases t <;> rw [cv_st_inter,st_inter] <;>
    simp [from_str_trie,cv_ispair,cv_fst,cv_snd,cv_lt,c2b]
  all_goals
    rw [cv_st_inter,st_inter]
    simp only [from_str_trie,from_char,cv_ispair,cv_if,cv_fst,cv_snd,cvTest] at *
    simp_all only [if_pos,if_neg]
    simp_all [c2b,cvBranch]

theorem unionSpec (t : str_trie α) (u : str_trie α) {n : Nat}
    (h : ordered t n) (g : ordered u n) :
    ordered (st_union t u) n ∧ ∀ k, atKey (st_union t u) k =
      (atKey t k).or (atKey u k) := by
  induction t, u using st_union.induct generalizing n with
  | case1 u => simp [st_union,atKey,g]
  | case2 t ne => cases t <;> simp [st_union,atKey,h]
  | case3 => exact ⟨by rw [st_union]; trivial,fun k => by cases k <;> rw [st_union] <;> rfl⟩
  | case4 x c a b ih =>
    obtain ⟨ho,he⟩ := ih (n := ORD c+1) (by trivial) g.2.2.2
    rw [st_union]
    refine ⟨⟨g.1,g.2.1,g.2.2.1,ho⟩,fun k => ?_⟩
    cases k <;> simp [atKey,he] <;> split <;> simp
  | case5 c a b x ih =>
    obtain ⟨ho,he⟩ := ih h.2.2.2 (by trivial)
    rw [st_union]
    refine ⟨⟨h.1,h.2.1,h.2.2.1,ho⟩,fun k => ?_⟩
    cases k <;> simp [atKey,he] <;> split <;> simp
  | case6 c a b d y z lt ih =>
    have gd : ordered (Branch d y z) (ORD c+1) := ⟨lt,g.2⟩
    obtain ⟨ho,he⟩ := ih h.2.2.2 gd
    rw [st_union,if_pos lt]
    refine ⟨⟨h.1,h.2.1,h.2.2.1,ho⟩,fun k => ?_⟩
    cases k with
    | nil => exact he []
    | cons x xs =>
      by_cases e : x = c
      · subst x
        simp only [early gd (x := c) (by omega)]
        simp [atKey]
      · simpa [atKey,e] using he (x::xs)
  | case7 c a b d y z no lt ih =>
    have hc : ordered (Branch c a b) (ORD d+1) := ⟨lt,h.2⟩
    obtain ⟨ho,he⟩ := ih hc g.2.2.2
    rw [st_union,if_neg no,if_pos lt]
    refine ⟨⟨g.1,g.2.1,g.2.2.1,ho⟩,fun k => ?_⟩
    cases k with
    | nil => exact he []
    | cons x xs =>
      by_cases e : x = d
      · subst x
        simp only [early hc (x := d) (by omega)]
        simp [atKey]
      · simpa [atKey,e] using he (x::xs)
  | case8 c a b d y z no no' ia ib =>
    have : c = d := ordEq (by omega)
    subst d
    obtain ⟨ha,ea⟩ := ia h.2.2.1 g.2.2.1
    obtain ⟨hb,eb⟩ := ib h.2.2.2 g.2.2.2
    rw [st_union,if_neg no,if_neg no]
    have ne : st_union a y ≠ Nothing := by
      obtain ⟨s,hs⟩ := hasKey h.2.2.1 h.2.1
      intro e
      have eq := ea s
      rw [e,atKey] at eq
      cases hx : atKey a s <;> simp [hx] at hs eq
    refine ⟨⟨h.1,ne,ha,hb⟩,fun k => ?_⟩
    cases k <;> simp [atKey,ea,eb] <;> split <;> simp_all

theorem interSpec (t : str_trie α) (u : str_trie β) {n : Nat}
    (h : ordered t n) (g : ordered u n) :
    ordered (st_inter t u) n ∧ ∀ k, atKey (st_inter t u) k =
      (if (atKey u k).isSome then atKey t k else none) := by
  induction t, u using st_inter.induct generalizing n with
  | case1 u => simp [st_inter,atKey,ordered]
  | case2 t ne => cases t <;> simp [st_inter,atKey,ordered]
  | case3 => exact ⟨by rw [st_inter]; trivial,fun k => by cases k <;> rw [st_inter] <;> rfl⟩
  | case4 x c a b ih =>
    obtain ⟨ho,he⟩ := ih (n := ORD c+1) (by trivial) g.2.2.2
    rw [st_inter]
    refine ⟨lower ho (Nat.le_succ_of_le g.1),fun k => ?_⟩
    cases k <;> simp [atKey,he] 
  | case5 c a b x ih =>
    obtain ⟨ho,he⟩ := ih h.2.2.2 (by trivial)
    rw [st_inter]
    refine ⟨lower ho (Nat.le_succ_of_le h.1),fun k => ?_⟩
    cases k <;> simp [atKey,he] 
  | case6 c a b d y z lt ih =>
    have gd : ordered (Branch d y z) (ORD c+1) := ⟨lt,g.2⟩
    obtain ⟨ho,he⟩ := ih h.2.2.2 gd
    rw [st_inter,if_pos lt]
    refine ⟨lower ho (Nat.le_succ_of_le h.1),fun k => ?_⟩
    cases k with
    | nil => exact he []
    | cons x xs =>
      by_cases e : x = c
      · subst x
        simp only [he,early gd (x := c) (by omega)]
        simp [atKey]
      · simpa [atKey,e] using he (x::xs)
  | case7 c a b d y z no lt ih =>
    have hc : ordered (Branch c a b) (ORD d+1) := ⟨lt,h.2⟩
    obtain ⟨ho,he⟩ := ih hc g.2.2.2
    rw [st_inter,if_neg no,if_pos lt]
    refine ⟨lower ho (Nat.le_succ_of_le g.1),fun k => ?_⟩
    cases k with
    | nil => exact he []
    | cons x xs =>
      by_cases e : x = d
      · subst x
        simp only [he,early hc (x := d) (by omega)]
        simp [atKey]
      · simpa [atKey,e] using he (x::xs)
  | case8 c a b d y z no no' ia ib =>
    have : c = d := ordEq (by omega)
    subst d
    obtain ⟨ha,ea⟩ := ia h.2.2.1 g.2.2.1
    obtain ⟨hb,eb⟩ := ib h.2.2.2 g.2.2.2
    rw [st_inter,if_neg no,if_neg no]
    refine ⟨mkOrdered h.1 ha hb,fun k => ?_⟩
    rw [mkKey _ _ hb]
    cases k <;> simp [atKey,ea,eb] <;> split <;> simp_all

end Aux.M7PartC
