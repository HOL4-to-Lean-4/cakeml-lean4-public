import CakeML.Prelude.CvInference
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace fmap_cv
open HOL
open mllist (sort)

/- HOL4: ∀f_a m.
    from_str_fmap f_a m =
    from_list (from_pair (from_list from_char) f_a) (MAP (λk. (k,m⟨k⟩)) (sort string_le (SET_TO_LIST (FDOM m)))) -/
def from_str_fmap {α : Type} [Nonempty α] (f_a : α → cv) (m : fmap (List char) α) : cv :=
  from_list (from_pair (from_list from_char) f_a)
    (MAP (fun k => (k, FAPPLY m k)) (sort string_le (SET_TO_LIST (FDOM m))))

/- HOL4: ∀t_a v. to_str_fmap t_a v = FEMPTY |++ to_list (to_pair (to_list to_char) t_a) v -/
def to_str_fmap {α : Type} [Nonempty α] (t_a : cv → α) (v : cv) : fmap (List char) α :=
  FUPDATE_LIST FEMPTY (to_list (to_pair (to_list to_char) t_a) v)

/- HOL4: (∀v k. str_insert [] k v = [(k,v)]) ∧
  ∀v rest k b a.
    str_insert ((a,b)::rest) k v =
    if string_lt a k then (a,b)::str_insert rest k v else if k = a then (k,v)::rest else (k,v)::(a,b)::rest -/
def str_insert {α : Type} : List (List char × α) → List char → α → List (List char × α)
  | [], k, v => [(k, v)]
  | (a, b) :: rest, k, v =>
    if string_lt a k then (a, b) :: str_insert rest k v else if k = a then (k, v) :: rest else (k, v) :: (a, b) :: rest

/- HOL4: ∀cv_v0 cv_v.
    cv_string_lt cv_v0 cv_v =
    (let
       cv0 = cv$Pair cv_v0 cv_v
     in
       cv_if (cv_ispair cv0)
         (cv_if (cv_ispair (cv_fst cv0))
            (cv_if (cv_ispair (cv_snd cv0))
               (cv_if (cv_lt (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0))) (cv$Num 1)
                  (cv_if (cv_eq (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
                     (cv_string_lt (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))) (cv$Num 0))) (cv$Num 0))
            (cv_if (cv_ispair (cv_snd cv0)) (cv$Num 1) (cv$Num 0))) (cv$Num 0)) -/
def cv_string_lt : cv → cv → cv
  | cv_v0, cv_v =>
    let cv0 := cv.Pair cv_v0 cv_v;
    cv_if (cv_ispair cv0)
      (cv_if (cv_ispair (cv_fst cv0))
        (cv_if (cv_ispair (cv_snd cv0))
          (cv_if (cv_lt (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0))) (cv.Num 1)
            (cv_if (cv_eq (cv_fst (cv_fst cv0)) (cv_fst (cv_snd cv0)))
              (cv_string_lt (cv_snd (cv_fst cv0)) (cv_snd (cv_snd cv0))) (cv.Num 0)))
          (cv.Num 0))
        (cv_if (cv_ispair (cv_snd cv0)) (cv.Num 1) (cv.Num 0)))
      (cv.Num 0)
  termination_by x _ => sizeOf x
  decreasing_by exact cv_snd_lt (v := _) (by assumption)

/- HOL4: ∀cv_v0 cv_v cv_k.
    cv_str_insert cv_v0 cv_k cv_v =
    cv_if (cv_ispair cv_v0)
      (cv_if (cv_ispair (cv_fst cv_v0))
         (cv_if (cv_string_lt (cv_fst (cv_fst cv_v0)) cv_k)
            (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v0)) (cv_snd (cv_fst cv_v0))) (cv_str_insert (cv_snd cv_v0) cv_k cv_v))
            (cv_if (cv_eq cv_k (cv_fst (cv_fst cv_v0))) (cv$Pair (cv$Pair cv_k cv_v) (cv_snd cv_v0))
               (cv$Pair (cv$Pair cv_k cv_v)
                  (cv$Pair (cv$Pair (cv_fst (cv_fst cv_v0)) (cv_snd (cv_fst cv_v0))) (cv_snd cv_v0))))) (cv$Num 0))
      (cv$Pair (cv$Pair cv_k cv_v) (cv$Num 0)) -/
def cv_str_insert : cv → cv → cv → cv
  | cv_v0, cv_k, cv_v =>
    cv_if (cv_ispair cv_v0)
      (cv_if (cv_ispair (cv_fst cv_v0))
        (cv_if (cv_string_lt (cv_fst (cv_fst cv_v0)) cv_k)
          (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v0)) (cv_snd (cv_fst cv_v0))) (cv_str_insert (cv_snd cv_v0) cv_k cv_v))
          (cv_if (cv_eq cv_k (cv_fst (cv_fst cv_v0))) (cv.Pair (cv.Pair cv_k cv_v) (cv_snd cv_v0))
            (cv.Pair (cv.Pair cv_k cv_v)
              (cv.Pair (cv.Pair (cv_fst (cv_fst cv_v0)) (cv_snd (cv_fst cv_v0))) (cv_snd cv_v0)))))
        (cv.Num 0))
      (cv.Pair (cv.Pair cv_k cv_v) (cv.Num 0))
  termination_by x _ _ => sizeOf x
  decreasing_by exact cv_snd_lt (by assumption)

/- HOL4: ∀m. test m = (FLOOKUP m "hi",m⟨"ho" ↦ 5⟩) -/
def test (m : fmap (List char) Nat) : Option Nat × fmap (List char) Nat :=
  (FLOOKUP m (lit "hi"), FUPDATE m (lit "ho", 5))

end fmap_cv

namespace fmap_cv
open HOL
open mllist (sort)

end fmap_cv

namespace Aux.M16PartW
open HOL mllist

theorem enumerate (s : string → Prop) (hs : FINITE s) :
    (SET_TO_LIST s).Nodup ∧ ∀ x, x ∈ SET_TO_LIST s ↔ s x := by
  obtain ⟨l, hn, hl⟩ := FINITE_list hs
  rw [SET_TO_LIST, if_pos hs, CARD_eq s l hn hl]
  generalize he : l.length = n
  clear hs
  induction n generalizing l s with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp he
    simp [SET_TO_LIST_fuel, hl, this]
  | succ n ih =>
    rw [SET_TO_LIST_fuel]
    split
    · subst s; simp [EMPTY]
    next h =>
      have hc : s (CHOICE s) := (CHOICE_pick s).property h
      have hm := (hl _).mp hc
      have rest : ∀ x, REST s x ↔ x ∈ l.erase (CHOICE s) := by
        intro x
        rw [hn.mem_erase_iff]
        simp [REST, DELETE, hl, and_comm]
      obtain ⟨nd, mem⟩ := ih (REST s) (l.erase (CHOICE s)) (hn.erase _)
        rest (by rw [List.length_erase_of_mem hm, he]; rfl)
      rw [List.nodup_cons]
      refine ⟨⟨by rw [mem]; simp [REST, DELETE], nd⟩, fun x => ?_⟩
      rw [List.mem_cons, mem]
      by_cases e : x = CHOICE s <;> simp [REST, DELETE, e, hc]

theorem domFinite {α : Type} (m : fmap string α) : FINITE (FDOM m) := by
  obtain ⟨l,h⟩ := m.finite
  apply FINITE_of_list (l.filter (fun k => (m.look k).isSome))
  intro k
  simp only [List.mem_filter, FDOM]
  exact ⟨fun a => ⟨h k a, a⟩, And.right⟩

theorem keys {α : Type} (m : fmap string α) (k : string) :
    k ∈ sort string_le (SET_TO_LIST (FDOM m)) ↔ (m.look k).isSome :=
  (sort_MEM k _ _).trans ((enumerate _ (domFinite m)).2 k)

theorem lookupFold {α : Type} [Nonempty α] (m : fmap string α) (k : string)
    (l : List string) (f : fmap string α) :
    (FUPDATE_LIST f (MAP (fun a => (a,FAPPLY m a)) l)).look k =
      if k ∈ l then some (FAPPLY m k) else f.look k := by
  induction l generalizing f with
  | nil => simp [FUPDATE_LIST, MAP]
  | cons a l ih =>
    change (FUPDATE_LIST (FUPDATE f (a,FAPPLY m a)) (MAP _ l)).look k = _
    rw [ih]
    by_cases h : k = a <;> by_cases hl : k ∈ l <;> simp [FUPDATE, h, hl] <;> simp_all

theorem decodeList {α : Type} (f : α → cv) (t : cv → α) (h : from_to f t)
    (l : List α) : to_list t (from_list f l) = l := by
  induction l <;> simp_all [from_list, to_list, from_to]

theorem decodeString (s : string) : to_list to_char (from_list from_char s) = s := by
  apply decodeList
  intro c
  simp [from_char, to_char, c2n, ORD, CHR, c.val.isLt]

theorem encodeEq (s t : string) : from_list from_char s = from_list from_char t ↔ s = t := by
  exact ⟨fun h => by simpa only [decodeString] using congrArg (to_list to_char) h, congrArg _⟩

theorem lookupCV {α : Type} [Nonempty α] (f : α → cv) (m : fmap string α)
    (k : string) (l : List string) :
    cv_ALOOKUP (from_list (from_pair (from_list from_char) f)
      (MAP (fun a => (a,FAPPLY m a)) l)) (from_list from_char k) =
      if k ∈ l then cv.Pair (.Num 1) (f (FAPPLY m k)) else cv.Num 0 := by
  induction l with
  | nil => simp [MAP, from_list, cv_ALOOKUP]
  | cons a l ih =>
    simp only [MAP, List.map_cons, from_list, from_pair, cv_ALOOKUP, encodeEq, List.mem_cons]
    by_cases e : a = k
    · simp [e]
    · simp only [if_neg e, Ne.symm e, false_or, ih]

end Aux.M16PartW

namespace fmap_cv
open HOL mllist Aux.M16PartW

/- HOL4: from_to f t ⇒ t (f x) = x -/
theorem from_to_imp {α : Type} (f : α → cv) (t : cv → α) (x : α) : from_to f t → t (f x) = x := by
  exact fun h => h x

/- HOL4: FINITE xs ⇒ ALL_DISTINCT (sort string_le (SET_TO_LIST xs)) -/
theorem ALL_DISTINCT_SORT_string_le (xs : List char → Prop) :
    FINITE xs → ALL_DISTINCT (sort string_le (SET_TO_LIST xs)) := by
  intro hs
  rw [Aux.ALL_DISTINCT_iff, (Aux.sort_perm _ _).nodup_iff]
  exact (enumerate xs hs).1

/- HOL4: SORTED string_le (sort string_le xs) -/
theorem SORT_SORTED_string_le (xs : List (List char)) : SORTED string_le (sort string_le xs) := by
  apply mllist.sort_SORTED
  constructor
  · rintro x y z (rfl | h) (rfl | g) <;> simp_all [string_le]
    exact Or.inr (Aux.PD_string_lt_trans _ _ _ h g)
  · intro x y
    rcases Aux.PD_string_lt_tri x y with h|h|h
    · exact .inl (.inr h)
    · exact .inl (.inl h)
    · exact .inr (.inr h)

/- HOL4: FEMPTY |++ MAP (λk. (k,x⟨k⟩)) (sort string_le (SET_TO_LIST (FDOM x))) = x -/
theorem fmap_eq_rep {α : Type} [Nonempty α] (x : fmap (List char) α) :
    FUPDATE_LIST FEMPTY (MAP (fun k => (k, FAPPLY x k)) (sort string_le (SET_TO_LIST (FDOM x)))) = x := by
  apply Aux.fmap_ext
  intro k
  rw [lookupFold]
  simp only [keys, FAPPLY, FEMPTY]
  cases x.look k <;> rfl

/- HOL4: from_to f_a t_a ⇒ from_to (from_str_fmap f_a) (to_str_fmap t_a) -/
theorem from_to_str_fmap {α : Type} [Nonempty α] (f_a : α → cv) (t_a : cv → α) :
    from_to f_a t_a → from_to (from_str_fmap f_a) (to_str_fmap t_a) := by
  intro h m
  unfold to_str_fmap from_str_fmap
  rw [decodeList, fmap_eq_rep]
  rintro ⟨k,v⟩
  simp [from_pair, to_pair, decodeString, h v]

/- HOL4: from_option f_a (FLOOKUP m k) = cv_ALOOKUP (from_str_fmap f_a m) (from_list from_char k) -/
theorem FLOOKUP_cv_rep {α : Type} [Nonempty α] (f_a : α → cv) (m : fmap (List char) α) (k : List char) :
    from_option f_a (FLOOKUP m k) = cv_ALOOKUP (from_str_fmap f_a m) (from_list from_char k) := by
  unfold from_str_fmap
  rw [lookupCV]
  simp only [keys, FAPPLY, FLOOKUP]
  cases m.look k <;> rfl

/- HOL4: SORTED string_le ls ∧ ALL_DISTINCT ls ⇒ SORTED string_lt ls -/
theorem SORTED_string_le_string_lt (ls : List (List char)) :
    SORTED string_le ls ∧ ALL_DISTINCT ls → SORTED string_lt ls := by
  induction ls with
  | nil => simp [SORTED]
  | cons a l ih =>
    cases l with
    | nil => simp [SORTED]
    | cons b t =>
      rintro ⟨⟨e,hs⟩, hn, hd⟩
      exact ⟨e.resolve_left (fun h => hn (by simp [h])), ih ⟨hs,hd⟩⟩

/- HOL4: FINITE s ⇒ SORTED string_lt (sort string_le (SET_TO_LIST s)) -/
theorem SORT_SORTED_string_lt (s : List char → Prop) :
    FINITE s → SORTED string_lt (sort string_le (SET_TO_LIST s)) := by
  intro hs
  exact SORTED_string_le_string_lt _ ⟨SORT_SORTED_string_le _, ALL_DISTINCT_SORT_string_le _ hs⟩

end fmap_cv

namespace Aux.M16PartW
open HOL mllist fmap_cv

theorem strict (l : List string) : SORTED string_lt l ↔ l.Pairwise string_lt := by
  induction l with
  | nil => simp [SORTED]
  | cons a l ih =>
    rw [List.pairwise_cons]
    cases l with
    | nil => simp [SORTED]
    | cons b t =>
      rw [SORTED, ih]
      constructor
      · rintro ⟨h,hs⟩
        refine ⟨fun x hx => ?_, hs⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact PD_string_lt_trans _ _ _ h ((List.pairwise_cons.mp hs).1 x hx)
      · exact fun h => ⟨h.1 b (by simp), h.2⟩

theorem strictCons {α : Type} (a : string) (b : α) (l : List (string × α)) :
    SORTED string_lt (MAP Prod.fst ((a,b)::l)) ↔
    (∀ p ∈ l, string_lt a p.1) ∧ SORTED string_lt (MAP Prod.fst l) := by
  simp [strict, MAP, List.pairwise_cons]

theorem noSmaller {α : Type} {l : List (string × α)} {a x : string} (y : α)
    (h : ∀ p ∈ l, string_lt a p.1) (hx : ¬string_lt a x) : (x,y) ∉ l :=
  fun hm => hx (h _ hm)

theorem sameEntries {α : Type} (l r : List (string × α))
    (hl : SORTED string_lt (MAP Prod.fst l)) (hr : SORTED string_lt (MAP Prod.fst r))
    (hm : ∀ x y, (x,y) ∈ l ↔ (x,y) ∈ r) : l = r := by
  induction l generalizing r with
  | nil =>
    rcases r with _ | ⟨⟨k,v⟩,r⟩
    · rfl
    · simpa using (hm k v).mpr (by simp)
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    rcases r with _ | ⟨⟨c,d⟩,r⟩
    · simpa using (hm a b).mp (by simp)
    rw [strictCons] at hl hr
    have e : (a,b) = (c,d) := by
      apply Classical.byContradiction
      intro h
      have ha := (List.mem_cons.mp ((hm a b).mp (by simp))).resolve_left h
      have hc := (List.mem_cons.mp ((hm c d).mpr (by simp))).resolve_left (Ne.symm h)
      exact PD_string_lt_asym a c (hl.1 _ hc) (hr.1 _ ha)
    cases e
    congr 1
    apply ih r hl.2 hr.2
    intro x y
    by_cases hx : x = a
    · subst x
      simp [noSmaller y hl.1 (PD_string_lt_irrefl a), noSmaller y hr.1 (PD_string_lt_irrefl a)]
    · simpa [hx] using hm x y

def entries {α : Type} [Nonempty α] (m : fmap string α) :=
  MAP (fun k => (k, FAPPLY m k)) (sort string_le (SET_TO_LIST (FDOM m)))

theorem entriesSorted {α : Type} [Nonempty α] (m : fmap string α) :
    SORTED string_lt (MAP Prod.fst (entries m)) := by
  simpa [entries, MAP, Function.comp_def] using SORT_SORTED_string_lt _ (domFinite m)

theorem entriesMem {α : Type} [Nonempty α] (m : fmap string α) (x : string) (y : α) :
    (x,y) ∈ entries m ↔ m.look x = some y := by
  simp only [entries, MAP, List.mem_map, Prod.mk.injEq, keys]
  rw [show (∃ a, (m.look a).isSome = true ∧ a = x ∧ FAPPLY m a = y) ↔
      (m.look x).isSome = true ∧ FAPPLY m x = y from
        ⟨by rintro ⟨_,h,rfl,e⟩; exact ⟨h,e⟩, fun h => ⟨x,h.1,rfl,h.2⟩⟩]
  unfold FAPPLY
  cases m.look x <;> simp

theorem ordEq (a b : char) : ORD a = ORD b ↔ a = b := by
  constructor
  · intro h
    have e : a.val = b.val := Fin.ext h
    cases a; cases b; cases e; rfl
  · exact congrArg _

theorem boolCV (P : Prop) : c2b (b2c P) ↔ P := by
  by_cases h : P <;> simp [c2b, b2c, h]

theorem stringCV (s t : string) :
    cv_string_lt (from_list from_char s) (from_list from_char t) = b2c (string_lt s t) := by
  induction s generalizing t with
  | nil => cases t <;> rw [cv_string_lt] <;>
      simp [from_list, cv_if, cv_ispair, cv_fst, cv_snd, c2b, string_lt, b2c]
  | cons a s ih =>
    cases t with
    | nil => rw [cv_string_lt]; simp [from_list, cv_if, cv_ispair, cv_fst, cv_snd, c2b, string_lt, b2c]
    | cons b t =>
      rw [cv_string_lt]
      by_cases h : ORD a < ORD b <;> by_cases e : a = b <;>
        simp [from_list, from_char, cv_if, cv_ispair, cv_lt, cv_eq, cv_fst, cv_snd,
          c2b, ih, b2c, string_lt, char_lt, h, ordEq, e]

theorem insertCV {α : Type} (f : α → cv) (l : List (string × α)) (k : string) (v : α) :
    from_list (from_pair (from_list from_char) f) (str_insert l k v) =
    cv_str_insert (from_list (from_pair (from_list from_char) f) l) (from_list from_char k) (f v) := by
  induction l with
  | nil => rw [cv_str_insert]; simp [str_insert, from_list, from_pair, cv_if, cv_ispair, c2b]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    rw [cv_str_insert, str_insert]
    simp only [from_list, from_pair, cv_if, cv_ispair, cv_fst, cv_snd, stringCV, cv_eq,
      boolCV, encodeEq]
    split <;> simp [from_list, from_pair, ih, c2b]
    split <;> simp [from_list, from_pair]

end Aux.M16PartW

namespace fmap_cv
open HOL mllist Aux.M16PartW

/- HOL4: ∀ls k v. MEM x (MAP FST (str_insert ls k v)) ⇔ x = k ∨ MEM x (MAP FST ls) -/
theorem MEM_MAP_FST_str_insert {α : Type} (x : List char) (ls : List (List char × α)) (k : List char) (v : α) :
    MEM x (MAP Prod.fst (str_insert ls k v)) = (x = k ∨ MEM x (MAP Prod.fst ls)) := by
  induction ls with
  | nil => simp [str_insert, MAP, MEM]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp only [str_insert]
    split
    · change (x ∈ a :: MAP Prod.fst (str_insert l k v)) = (x = k ∨ x ∈ a :: MAP Prod.fst l)
      unfold MEM at ih
      simp only [List.mem_cons, ih, or_left_comm]
    · split
      · subst k; simp [MAP, MEM]
      · simp [MAP, MEM]

/- HOL4: ∀ls k v. SORTED string_lt (MAP FST ls) ⇒ (MEM (x,y) (str_insert ls k v) ⇔ if x = k then y = v else MEM (x,y) ls) -/
theorem MEM_str_insert {α : Type} (x : List char) (y : α) (ls : List (List char × α)) (k : List char) (v : α) :
    SORTED string_lt (MAP Prod.fst ls) →
      MEM (x, y) (str_insert ls k v) = if x = k then y = v else MEM (x, y) ls := by
  induction ls with
  | nil => by_cases h : x = k <;> simp [str_insert, MEM, h]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    rw [strictCons]
    rintro ⟨hl,hs⟩
    rw [str_insert]
    by_cases e : x = k
    · subst x
      rw [if_pos rfl]
      split
      next h =>
        have hn : k ≠ a := by intro he; subst k; exact Aux.PD_string_lt_irrefl a h
        simpa [MEM, hn] using ih hs
      next h =>
        have hn := noSmaller y hl h
        split
        · simp [MEM, hn]
        next ne => simp [MEM, hn, ne]
    · rw [if_neg e]
      have hi := ih hs
      rw [if_neg e] at hi
      split
      · unfold MEM at *
        simp only [List.mem_cons, hi]
      · split
        · subst k; simp [MEM, e]
        · simp [MEM, e]

/- HOL4: ∀ls k v. SORTED string_lt (MAP FST ls) ⇒ SORTED string_lt (MAP FST (str_insert ls k v)) -/
theorem str_insert_string_lt {α : Type} (ls : List (List char × α)) (k : List char) (v : α) :
    SORTED string_lt (MAP Prod.fst ls) → SORTED string_lt (MAP Prod.fst (str_insert ls k v)) := by
  induction ls with
  | nil => simp [str_insert, MAP, SORTED]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    rw [strictCons]
    rintro ⟨hl,hs⟩
    rw [str_insert]
    split
    next h =>
      rw [strictCons]
      refine ⟨fun p hp => ?_, ih hs⟩
      have hm : MEM p.1 (MAP Prod.fst (str_insert l k v)) := List.mem_map_of_mem hp
      rw [MEM_MAP_FST_str_insert] at hm
      rcases hm with e|hm
      · rw [e]; exact h
      · obtain ⟨q,hq,eq⟩ := List.mem_map.mp hm
        rw [← eq]; exact hl q hq
    next h =>
      split
      · subst k; exact (strictCons _ _ _).mpr ⟨hl,hs⟩
      next ne =>
        have lt := ((Aux.PD_string_lt_tri a k).resolve_left h).resolve_left (Ne.symm ne)
        rw [strictCons, strictCons]
        refine ⟨fun p hp => ?_, hl,hs⟩
        rcases List.mem_cons.mp hp with rfl|hp
        · exact lt
        · exact Aux.PD_string_lt_trans _ _ _ lt (hl _ hp)

/- HOL4: SORTED string_lt ls ⇒ ALL_DISTINCT ls -/
theorem SORTED_string_lt_ALL_DISTINCT (ls : List (List char)) : SORTED string_lt ls → ALL_DISTINCT ls := by
  rw [strict, Aux.ALL_DISTINCT_iff]
  intro h
  change ls.Pairwise (fun a b => a ≠ b)
  apply List.Pairwise.imp _ h
  intro a b hab he
  subst a
  exact Aux.PD_string_lt_irrefl b hab

/- HOL4: from_str_fmap f_a m⟨k ↦ v⟩ = cv_str_insert (from_str_fmap f_a m) (from_list from_char k) (f_a v) -/
theorem FUPDATE_cv_rep {α : Type} [Nonempty α] (f_a : α → cv) (m : fmap (List char) α) (k : List char) (v : α) :
    from_str_fmap f_a (FUPDATE m (k, v)) = cv_str_insert (from_str_fmap f_a m) (from_list from_char k) (f_a v) := by
  have he : entries (FUPDATE m (k,v)) = str_insert (entries m) k v := by
    apply sameEntries _ _ (entriesSorted _) (str_insert_string_lt _ _ _ (entriesSorted m))
    intro x y
    change (x,y) ∈ entries _ ↔ MEM (x,y) _
    rw [entriesMem, MEM_str_insert x y _ k v (entriesSorted m)]
    by_cases h : x = k
    · simp [FUPDATE, h, eq_comm]
    · simp [FUPDATE, MEM, h, entriesMem]
  unfold from_str_fmap
  rw [← insertCV]
  exact congrArg _ he

end fmap_cv
