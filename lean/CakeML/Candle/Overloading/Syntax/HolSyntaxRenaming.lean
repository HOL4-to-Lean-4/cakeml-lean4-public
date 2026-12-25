import CakeML.Prelude.CandleLists
import CakeML.Candle.SyntaxLib.HolSyntaxLib
import CakeML.Misc.Misc

noncomputable section
open Classical
namespace Aux.M15PartB
open HOL

theorem max_eq (a b : Nat) : MAX a b = max a b := by
  unfold MAX
  split <;> omega

theorem filter_eq {α : Type} (p : α → Prop) (xs : List α) :
    FILTER p xs = xs.filter (fun x => decide (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [FILTER, h, ih]

theorem mem_filter {α : Type} (p : α → Prop) (xs : List α) (x : α) :
    x ∈ FILTER p xs ↔ x ∈ xs ∧ p x := by
  simp [filter_eq]

theorem mem_nub {α : Type} (xs : List α) (x : α) : x ∈ nub xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [nub]
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · simp only [nub, if_pos h, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx) <;> assumption
    · simp [nub, h, ih]

theorem distinct_nub {α : Type} (xs : List α) : ALL_DISTINCT (nub xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp_all [nub, ALL_DISTINCT, mem_nub]

theorem distinct_iff {α : Type} (xs : List α) : ALL_DISTINCT xs ↔ xs.Nodup := by
  induction xs with
  | nil => simp [ALL_DISTINCT]
  | cons x xs ih => simp [ALL_DISTINCT, ih]

theorem null_iff {α : Type} (xs : List α) : NULL xs ↔ xs = [] := by
  cases xs <;> simp [NULL]

theorem every_iff {α : Type} (p : α → Prop) (xs : List α) :
    EVERY p xs ↔ ∀ x ∈ xs, p x := by
  induction xs with
  | nil => simp [EVERY]
  | cons x xs ih => simp [EVERY, ih]

theorem replicate_eq {α : Type} (n : Nat) (x : α) : REPLICATE n x = List.replicate n x := by
  induction n <;> simp_all [REPLICATE, List.replicate_succ]

theorem zip_eq {α β : Type} (xs : List α) (ys : List β) : ZIP (xs, ys) = xs.zip ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [ZIP]
  | cons x xs ih => cases ys <;> simp [ZIP, ih]

theorem count_length (n : Nat) : (COUNT_LIST n).length = n := by
  induction n <;> simp_all [COUNT_LIST]

theorem mem_inter {α : Type} (xs ys : List α) (x : α) :
    x ∈ misc.list_inter xs ys ↔ x ∈ xs ∧ x ∈ ys := by
  simp [misc.list_inter, mem_filter, and_comm]

theorem zip_maps {α β : Type} (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    (ZIP (xs, ys)).map Prod.fst = xs ∧ (ZIP (xs, ys)).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [ZIP]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have ht := ih ys (by simpa using h)
      simp [ZIP, ht.1, ht.2]

theorem unique_of_distinct {α : Type} (xs : List α) (x : α)
    (hd : ALL_DISTINCT xs) (hx : x ∈ xs) : UNIQUE x xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases hd with ⟨hy, ht⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[], ys, rfl, List.not_mem_nil, hy⟩
    · obtain ⟨a, b, he, ha, hb⟩ := ih ht hx
      refine ⟨y :: a, b, ?_, ?_, hb⟩
      · simp [he]
      · simp only [List.mem_cons, not_or]
        exact ⟨fun e => hy (e ▸ hx), ha⟩

theorem max_list_bound (xs : List Nat) (x : Nat) (h : x ∈ xs) : x ≤ MAX_LIST xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [MAX_LIST, max_eq]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem count_bound (n x : Nat) (h : x ∈ COUNT_LIST n) : x < n := by
  induction n generalizing x with
  | zero => simp [COUNT_LIST] at h
  | succ n ih =>
    simp only [COUNT_LIST, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨y, hy, rfl⟩
    · omega
    · exact Nat.succ_lt_succ (ih y hy)

theorem count_distinct (n : Nat) : (COUNT_LIST n).Nodup := by
  induction n with
  | zero => simp [COUNT_LIST]
  | succ n ih =>
    rw [COUNT_LIST, List.nodup_cons]
    constructor
    · simp
    · change List.Pairwise (fun a b => a ≠ b) (List.map Nat.succ (COUNT_LIST n))
      rw [List.pairwise_map]
      exact ih.imp (fun h e => h (Nat.succ.inj e))

theorem alookup_mem {α β : Type} (xs : List (α × β)) (x : α) (y : β)
    (hd : ALL_DISTINCT (xs.map Prod.fst)) :
    ALOOKUP xs x = some y ↔ (x,y) ∈ xs := by
  induction xs with
  | nil => simp [ALOOKUP]
  | cons p xs ih =>
    rcases p with ⟨a,b⟩
    rcases hd with ⟨ha, ht⟩
    by_cases he : a = x
    · subst a
      have hn : ∀ z, (x,z) ∉ xs := by
        intro z hz
        exact ha (List.mem_map.mpr ⟨(x,z), hz, rfl⟩)
      simp [ALOOKUP, hn, eq_comm]
    · simp [ALOOKUP, he, Ne.symm he, ih ht]

end Aux.M15PartB
namespace holSyntaxRenaming
open HOL mlstring misc

/- HOL4: Definition rename_apart_by_def:
  rename_apart_by chr r c =
    let inter = nub(list_inter c r) in
    let m = SUC (MAX_LIST (MAP strlen c ++ MAP strlen r)) in
    ZIP (MAP (λn. implode $ REPLICATE (m+n) chr) (COUNT_LIST (LENGTH inter)), inter) -/
def rename_apart_by (chr : char) (r c : List mlstring) :=
  let inter := nub (list_inter c r)
  let m := (MAX_LIST (c.map strlen ++ r.map strlen)).succ
  ZIP ((COUNT_LIST inter.length).map (fun n => implode (REPLICATE (m+n) chr)), inter)

/- HOL4: Definition list_complement_def:
  list_complement a b = FILTER (λx. ~MEM x b) a -/
def list_complement {α : Type} (a b : List α) := FILTER (fun x => x ∉ b) a

/- HOL4: !l f. (!x y. f x = f y <=> x = y) ==> ALL_DISTINCT l = ALL_DISTINCT (MAP f l) -/
theorem ALL_DISTINCT_MAP_inj {α β : Type} :
    ∀ (l : List α) (f : α → β), (∀ x y, f x = f y ↔ x = y) → ALL_DISTINCT l = ALL_DISTINCT (MAP f l) := by
  intro l f h
  apply propext
  induction l with
  | nil => simp [ALL_DISTINCT]
  | cons x xs ih =>
    simp only [MAP, List.map_cons, ALL_DISTINCT, ih, List.mem_map]
    have he : (∃ a, a ∈ xs ∧ f a = f x) ↔ x ∈ xs := by
      constructor
      · rintro ⟨a, ha, e⟩; exact (h a x).mp e ▸ ha
      · intro hx; exact ⟨x, hx, rfl⟩
    exact and_congr (not_congr he).symm Iff.rfl

/- HOL4: !x y z. REPLICATE x z = REPLICATE y z <=> x = y -/
theorem REPLICATE_inj1 {α : Type} :
    ∀ x y (z : α), REPLICATE x z = REPLICATE y z ↔ x = y := by
  intro x y z
  simp [Aux.M15PartB.replicate_eq]

/- HOL4: !n m x y. REPLICATE n x = REPLICATE m y <=> n = m ∧ (0 < m ⇒ x = y) -/
theorem REPLICATE_inj {α : Type} :
    ∀ n m (x y : α), REPLICATE n x = REPLICATE m y ↔ n = m ∧ (0 < m → x = y) := by
  intro n m x y
  rw [Aux.M15PartB.replicate_eq, Aux.M15PartB.replicate_eq]
  constructor
  · intro h
    have hn : n = m := by simpa using congrArg List.length h
    refine ⟨hn, ?_⟩
    subst m
    cases n with
    | zero => simp
    | succ n => simp only [List.replicate_succ, List.cons.injEq] at h; exact fun _ => h.1
  · rintro ⟨rfl, h⟩
    cases n with
    | zero => rfl
    | succ n => rw [h (by omega)]

/- HOL4: !xs ys. MAX_LIST (xs ++ ys) = MAX (MAX_LIST xs) (MAX_LIST ys) -/
theorem MAX_LIST_APPEND :
    ∀ xs ys, MAX_LIST (xs ++ ys) = MAX (MAX_LIST xs) (MAX_LIST ys) := by
  intro xs ys
  induction xs with
  | nil => simp [MAX_LIST, Aux.M15PartB.max_eq]
  | cons x xs ih => simp_all [MAX_LIST, Aux.M15PartB.max_eq, Nat.max_assoc]

/- HOL4: !xs ys. set (list_inter xs ys) = set (list_inter ys xs) -/
theorem list_inter_set_comm {α : Type} :
    ∀ (xs ys : List α), LIST_TO_SET (list_inter xs ys) = LIST_TO_SET (list_inter ys xs) := by
  intro xs ys
  funext x
  apply propext
  simp [LIST_TO_SET, Aux.M15PartB.mem_inter, and_comm]

/- HOL4: !a b. NULL (list_inter a b) = NULL (list_inter b a) -/
theorem NULL_list_inter_COMM {α : Type} :
    ∀ (a b : List α), NULL (list_inter a b) = NULL (list_inter b a) := by
  intro a b
  apply propext
  simp only [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem, Aux.M15PartB.mem_inter]
  simp [and_comm]

/- HOL4: !P l. nub (FILTER P l) = FILTER P (nub l) -/
theorem nub_FILTER {α : Type} :
    ∀ (P : α → Prop) l, nub (FILTER P l) = FILTER P (nub l) := by
  intro p l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : p x <;> by_cases hx : x ∈ xs <;>
      simp [FILTER, nub, hp, hx, Aux.M15PartB.mem_filter, ih]

/- HOL4: !l. LENGTH (nub l) <= LENGTH l -/
theorem LENGTH_nub_LEQ {α : Type} :
    ∀ (l : List α), LENGTH (nub l) ≤ LENGTH l := by
  intro l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    change (nub xs).length ≤ xs.length at ih
    by_cases h : x ∈ xs <;> simp [nub, h, LENGTH] <;> omega

/- HOL4: !x l. MEM x l ==> UNIQUE x (nub l) -/
theorem MEM_UNIQUE_nub {α : Type} :
    ∀ (x : α) l, MEM x l → UNIQUE x (nub l) := by
  intro x l hx
  exact Aux.M15PartB.unique_of_distinct _ _ (Aux.M15PartB.distinct_nub l)
    ((Aux.M15PartB.mem_nub l x).mpr hx)

/- HOL4: !chr r c. ALL_DISTINCT (MAP SND (rename_apart_by chr r c))
  /\ ALL_DISTINCT (MAP FST (rename_apart_by chr r c)) -/
theorem rename_apart_by_ALL_DISTINCT :
    ∀ chr r c, ALL_DISTINCT (MAP Prod.snd (rename_apart_by chr r c))
    ∧ ALL_DISTINCT (MAP Prod.fst (rename_apart_by chr r c)) := by
  intro chr r c
  have hp := Aux.M15PartB.zip_maps
    ((COUNT_LIST (nub (list_inter c r)).length).map
      (fun n => implode (REPLICATE ((MAX_LIST (c.map strlen ++ r.map strlen)).succ + n) chr)))
    (nub (list_inter c r)) (by simp [Aux.M15PartB.count_length])
  constructor
  · simpa only [rename_apart_by, MAP, hp.2] using Aux.M15PartB.distinct_nub (list_inter c r)
  · simp only [rename_apart_by, MAP, hp.1, Aux.M15PartB.distinct_iff]
    change List.Pairwise (fun a b => a ≠ b) (List.map _ _)
    rw [List.pairwise_map]
    have hn := Aux.M15PartB.count_distinct (nub (list_inter c r)).length
    apply hn.imp
    intro a b hab he
    apply hab
    have he' := congrArg strlen he
    simp [strlen, Aux.M15PartB.replicate_eq] at he'
    omega

/- HOL4: !a b. SUC (MAX a b) = MAX (SUC a) (SUC b) -/
theorem SUC_MAX :
    ∀ a b, Nat.succ (MAX a b) = MAX (Nat.succ a) (Nat.succ b) := by
  intro a b
  simp [Aux.M15PartB.max_eq, Nat.succ_max_succ]

/- HOL4: !x y chr r c. MEM (y,x) (rename_apart_by chr r c) ==> (~MEM y c /\ MEM x (list_inter c r)) -/
theorem rename_apart_by_MEM :
    ∀ x y chr r c, MEM (y, x) (rename_apart_by chr r c) → (¬MEM y c ∧ MEM x (list_inter c r)) := by
  intro x y chr r c h
  have hy : MEM y (MAP Prod.fst (rename_apart_by chr r c)) := List.mem_map.mpr ⟨(y,x), h, rfl⟩
  have hx : MEM x (MAP Prod.snd (rename_apart_by chr r c)) := List.mem_map.mpr ⟨(y,x), h, rfl⟩
  constructor
  · intro hc
    have hp := Aux.M15PartB.zip_maps
      ((COUNT_LIST (nub (list_inter c r)).length).map
        (fun n => implode (REPLICATE ((MAX_LIST (c.map strlen ++ r.map strlen)).succ + n) chr)))
      (nub (list_inter c r)) (by simp [Aux.M15PartB.count_length])
    change y ∈ (ZIP (_, _)).map Prod.fst at hy
    rw [hp.1] at hy
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
    have hb := Aux.M15PartB.max_list_bound (c.map strlen ++ r.map strlen) _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_, hc, rfl⟩))
    simp only [strlen, Aux.M15PartB.replicate_eq, LENGTH, List.length_replicate] at hb
    omega
  · have hp := Aux.M15PartB.zip_maps
      ((COUNT_LIST (nub (list_inter c r)).length).map
        (fun n => implode (REPLICATE ((MAX_LIST (c.map strlen ++ r.map strlen)).succ + n) chr)))
      (nub (list_inter c r)) (by simp [Aux.M15PartB.count_length])
    change x ∈ (ZIP (_, _)).map Prod.snd at hx
    rw [hp.2] at hx
    exact (Aux.M15PartB.mem_nub _ _).mp hx

/- HOL4: !chr r c. EVERY (λx. ?n. x = implode $ REPLICATE n chr) (MAP FST (rename_apart_by chr r c)) -/
theorem rename_apart_by_chr_FST :
    ∀ chr r c, EVERY (fun x => ∃ n, x = implode (REPLICATE n chr)) (MAP Prod.fst (rename_apart_by chr r c)) := by
  intro chr r c
  rw [Aux.M15PartB.every_iff]
  have hp := Aux.M15PartB.zip_maps
    ((COUNT_LIST (nub (list_inter c r)).length).map
      (fun n => implode (REPLICATE ((MAX_LIST (c.map strlen ++ r.map strlen)).succ + n) chr)))
    (nub (list_inter c r)) (by simp [Aux.M15PartB.count_length])
  simp only [rename_apart_by, MAP, hp.1]
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨_, rfl⟩

/- HOL4: !chr r c. EVERY (λx. MAX_LIST (MAP strlen (r++c)) < strlen x) (MAP FST (rename_apart_by chr r c)) -/
theorem rename_apart_by_strlen_FST :
    ∀ chr r c, EVERY (fun x => MAX_LIST (MAP strlen (r ++ c)) < strlen x) (MAP Prod.fst (rename_apart_by chr r c)) := by
  intro chr r c
  rw [Aux.M15PartB.every_iff]
  have hp := Aux.M15PartB.zip_maps
    ((COUNT_LIST (nub (list_inter c r)).length).map
      (fun n => implode (REPLICATE ((MAX_LIST (c.map strlen ++ r.map strlen)).succ + n) chr)))
    (nub (list_inter c r)) (by simp [Aux.M15PartB.count_length])
  simp only [rename_apart_by, MAP, hp.1]
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  simp only [strlen, Aux.M15PartB.replicate_eq, LENGTH, List.length_replicate,
    List.map_append, MAX_LIST_APPEND, Aux.M15PartB.max_eq]
  omega

/- HOL4: !chr r c x. MEM x (list_inter c r) = MEM x (MAP SND (rename_apart_by chr r c)) -/
theorem rename_apart_by_MEM_SND1 :
    ∀ chr r c x, MEM x (list_inter c r) = MEM x (MAP Prod.snd (rename_apart_by chr r c)) := by
  intro chr r c x
  have hp := Aux.M15PartB.zip_maps
    ((COUNT_LIST (nub (list_inter c r)).length).map
      (fun n => implode (REPLICATE ((MAX_LIST (c.map strlen ++ r.map strlen)).succ + n) chr)))
    (nub (list_inter c r)) (by simp [Aux.M15PartB.count_length])
  apply propext
  simp [rename_apart_by, MAP, MEM, hp.2, Aux.M15PartB.mem_nub]

/- HOL4: ∀chr r c x. MEM x (r ∩ c) ⇔ MEM x (MAP SND (rename_apart_by chr r c)) -/
theorem rename_apart_by_MEM_SND :
    ∀ chr r c x, MEM x (list_inter r c) ↔ MEM x (MAP Prod.snd (rename_apart_by chr r c)) := by
  intro chr r c x
  rw [← rename_apart_by_MEM_SND1]
  simp [MEM, Aux.M15PartB.mem_inter, and_comm]

/- HOL4: !chr r c. NULL (rename_apart_by chr r c) = NULL (list_inter c r) -/
theorem rename_apart_by_NULL :
    ∀ chr r c, NULL (rename_apart_by chr r c) = NULL (list_inter c r) := by
  intro chr r c
  apply propext
  simp only [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h x hx
    have hm := (rename_apart_by_MEM_SND1 chr r c x).mp hx
    obtain ⟨p, hp, _⟩ := List.mem_map.mp hm
    exact h p hp
  · intro h p hp
    have hm : MEM p.2 (MAP Prod.snd (rename_apart_by chr r c)) := List.mem_map.mpr ⟨p, hp, rfl⟩
    exact h p.2 ((rename_apart_by_MEM_SND1 chr r c p.2).mpr hm)

/- HOL4: !chr r c. NULL (list_inter (MAP FST (rename_apart_by chr r c)) (MAP SND (rename_apart_by chr r c))) -/
theorem rename_apart_by_disj_dom_img :
    ∀ chr r c, NULL (list_inter (MAP Prod.fst (rename_apart_by chr r c)) (MAP Prod.snd (rename_apart_by chr r c))) := by
  intro chr r c
  rw [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem]
  intro x hx
  rcases (Aux.M15PartB.mem_inter _ _ _).mp hx with ⟨hf, hs⟩
  obtain ⟨⟨a,b⟩, hp, he⟩ := List.mem_map.mp hf
  obtain rfl : a = x := he
  have hn := (rename_apart_by_MEM b a chr r c hp).1
  have hm := (rename_apart_by_MEM_SND1 chr r c a).mpr hs
  exact hn ((Aux.M15PartB.mem_inter _ _ _).mp hm).1

/- HOL4: !chr r c. EVERY (UNCURRY $<>) (rename_apart_by chr r c) -/
theorem rename_apart_by_diff :
    ∀ chr r c, EVERY (UNCURRY (fun a b => a ≠ b)) (rename_apart_by chr r c) := by
  intro chr r c
  rw [Aux.M15PartB.every_iff]
  rintro ⟨a,b⟩ hp
  change a ≠ b
  have hm := rename_apart_by_MEM b a chr r c hp
  intro e
  exact hm.1 (e ▸ ((Aux.M15PartB.mem_inter _ _ _).mp hm.2).1)

/- HOL4: !chr r c. NULL (list_inter (MAP FST (rename_apart_by chr r c)) r) -/
theorem rename_apart_by_disj_img_r :
    ∀ chr r c, NULL (list_inter (MAP Prod.fst (rename_apart_by chr r c)) r) := by
  intro chr r c
  rw [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem]
  intro x hx
  rcases (Aux.M15PartB.mem_inter _ _ _).mp hx with ⟨hf, hr⟩
  have hl := (Aux.M15PartB.every_iff _ _).mp (rename_apart_by_strlen_FST chr r c) x hf
  have hb := Aux.M15PartB.max_list_bound (MAP strlen (r ++ c)) (strlen x)
    (List.mem_map.mpr ⟨x, List.mem_append_left _ hr, rfl⟩)
  omega

/- HOL4: !chr r c. NULL (list_inter (MAP FST (rename_apart_by chr r c)) c) -/
theorem rename_apart_by_disj_img_c :
    ∀ chr r c, NULL (list_inter (MAP Prod.fst (rename_apart_by chr r c)) c) := by
  intro chr r c
  rw [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem]
  intro x hx
  rcases (Aux.M15PartB.mem_inter _ _ _).mp hx with ⟨hf, hc⟩
  obtain ⟨⟨a,b⟩, hp, he⟩ := List.mem_map.mp hf
  obtain rfl : a = x := he
  exact (rename_apart_by_MEM b a chr r c hp).1 hc

/- HOL4: !x s. MEM (SWAP x) (MAP SWAP s) = MEM x s -/
theorem MEM_MAP_SWAP {α β : Type} :
    ∀ (x : α × β) s, MEM (SWAP x) (MAP SWAP s) = MEM x s := by
  intro x s
  apply propext
  change Prod.swap x ∈ List.map Prod.swap s ↔ x ∈ s
  constructor
  · rintro hx
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
    have e' : y = x := by simpa using congrArg Prod.swap e
    exact e' ▸ hy
  · exact fun h => List.mem_map.mpr ⟨x, h, rfl⟩

/- HOL4: !v x chr r c. MEM (v,x) (rename_apart_by chr r c)
    = (ALOOKUP (MAP SWAP (rename_apart_by chr r c)) x = SOME v) -/
theorem rename_apart_by_ALOOKUP :
    ∀ v x chr r c, MEM (v, x) (rename_apart_by chr r c)
      = (ALOOKUP (MAP SWAP (rename_apart_by chr r c)) x = some v) := by
  intro v x chr r c
  apply propext
  rw [Aux.M15PartB.alookup_mem]
  · exact (MEM_MAP_SWAP (v,x) _).to_iff.symm
  · simpa [MAP, SWAP, List.map_map, Function.comp_def] using
      (rename_apart_by_ALL_DISTINCT chr r c).1

/- HOL4: !x chr r c. (!v. ~MEM (v,x) (rename_apart_by chr r c))
    = (ALOOKUP (MAP SWAP (rename_apart_by chr r c)) x = NONE) -/
theorem rename_apart_by_ALOOKUP_NONE :
    ∀ x chr r c, (∀ v, ¬MEM (v, x) (rename_apart_by chr r c))
      = (ALOOKUP (MAP SWAP (rename_apart_by chr r c)) x = none) := by
  intro x chr r c
  apply propext
  simp only [rename_apart_by_ALOOKUP]
  cases ALOOKUP (MAP SWAP (rename_apart_by chr r c)) x <;> simp

/- HOL4: !chr r c1 c2. NULL (list_inter (MAP FST (rename_apart_by chr r (LIST_UNION c1 c2))) c1)
  /\ NULL (list_inter (MAP FST (rename_apart_by chr r (LIST_UNION c1 c2))) c2) -/
theorem rename_apart_by_LIST_UNION :
    ∀ chr r c1 c2, NULL (list_inter (MAP Prod.fst (rename_apart_by chr r (holSyntaxLib.LIST_UNION c1 c2))) c1)
    ∧ NULL (list_inter (MAP Prod.fst (rename_apart_by chr r (holSyntaxLib.LIST_UNION c1 c2))) c2) := by
  intro chr r c1 c2
  have h := rename_apart_by_disj_img_c chr r (holSyntaxLib.LIST_UNION c1 c2)
  rw [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem] at h
  have hm (x : mlstring) : MEM x (holSyntaxLib.LIST_UNION c1 c2) ↔ MEM x c1 ∨ MEM x c2 := by
    have he := congrFun (holSyntaxLib.MEM_LIST_UNION c1 c2) x
    exact he.to_iff
  constructor <;> rw [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem]
  · intro x hx
    rcases (Aux.M15PartB.mem_inter _ _ _).mp hx with ⟨hf,hc⟩
    exact h x ((Aux.M15PartB.mem_inter _ _ _).mpr ⟨hf, (hm x).mpr (Or.inl hc)⟩)
  · intro x hx
    rcases (Aux.M15PartB.mem_inter _ _ _).mp hx with ⟨hf,hc⟩
    exact h x ((Aux.M15PartB.mem_inter _ _ _).mpr ⟨hf, (hm x).mpr (Or.inr hc)⟩)

/- HOL4: !a b. LENGTH (list_complement a b) <= LENGTH a -/
theorem list_complement_LENGTH {α : Type} :
    ∀ (a b : List α), LENGTH (list_complement a b) ≤ LENGTH a := by
  intro a b
  unfold list_complement
  rw [Aux.M15PartB.filter_eq]
  exact List.length_filter_le _ _

/- HOL4: !a b x. MEM x (list_complement a b) = (MEM x a /\ ~MEM x b) -/
theorem list_complement_MEM {α : Type} :
    ∀ (a b : List α) x, MEM x (list_complement a b) = (MEM x a ∧ ¬MEM x b) := by
  intro a b x
  exact propext (Aux.M15PartB.mem_filter _ _ _)

/- HOL4: !f a b. list_subset (list_complement (MAP f a) (MAP f b)) (MAP f (list_complement a b)) -/
theorem list_complement_MAP {α β : Type} :
    ∀ (f : α → β) a b, list_subset (list_complement (MAP f a) (MAP f b)) (MAP f (list_complement a b)) := by
  intro f a b
  rw [list_subset, Aux.M15PartB.every_iff]
  intro x hx
  have hx := (list_complement_MEM (MAP f a) (MAP f b) x).mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx.1
  exact List.mem_map.mpr ⟨y, (list_complement_MEM a b y).mpr
    ⟨hy, fun h => hx.2 (List.mem_map.mpr ⟨y, h, rfl⟩)⟩, rfl⟩

/- HOL4: !f l. (!x y. f x = f y ==> x = y)
  ==> !x. MEM (f x) (MAP f l) = MEM x l -/
theorem MEM_f_MAP_f_INJ {α β : Type} :
    ∀ (f : α → β) l, (∀ x y, f x = f y → x = y)
    → ∀ x, MEM (f x) (MAP f l) = MEM x l := by
  intro f l h x
  apply propext
  constructor
  · intro hx
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
    exact h y x e ▸ hy
  · intro hx; exact List.mem_map.mpr ⟨x, hx, rfl⟩

/- HOL4: !f a b. (!x y. f x = f y ==> x = y) ==>
  MAP f (list_complement a b) = (list_complement (MAP f a) (MAP f b)) -/
theorem list_complement_MAP_INJ {α β : Type} :
    ∀ (f : α → β) a b, (∀ x y, f x = f y → x = y) →
    MAP f (list_complement a b) = (list_complement (MAP f a) (MAP f b)) := by
  intro f a b h
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [list_complement, FILTER, MAP, List.map_cons] at *
    have he : f x ∈ List.map f b ↔ x ∈ b := (MEM_f_MAP_f_INJ f b h x).to_iff
    simp only [he]
    split <;> simp_all

/- HOL4: !chr r rc c. NULL (list_inter (MAP SND (rename_apart_by chr (list_complement r rc) c)) rc) -/
theorem rename_apart_by_list_complement :
    ∀ chr r rc c, NULL (list_inter (MAP Prod.snd (rename_apart_by chr (list_complement r rc) c)) rc) := by
  intro chr r rc c
  rw [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem]
  intro x hx
  rcases (Aux.M15PartB.mem_inter _ _ _).mp hx with ⟨hs, hr⟩
  have hm := (rename_apart_by_MEM_SND1 chr (list_complement r rc) c x).mpr hs
  have hc := ((Aux.M15PartB.mem_inter _ _ _).mp hm).2
  exact ((list_complement_MEM r rc x).mp hc).2 hr

/- HOL4: !chr1 chr2 r1 r2 c1 c2.
  chr1 <> chr2
  ==> NULL (list_inter (MAP FST (rename_apart_by chr1 r1 c1)) (MAP FST (rename_apart_by chr2 r2 c2))) -/
theorem rename_apart_by_chrs :
    ∀ chr1 chr2 r1 r2 c1 c2,
    chr1 ≠ chr2
    → NULL (list_inter (MAP Prod.fst (rename_apart_by chr1 r1 c1)) (MAP Prod.fst (rename_apart_by chr2 r2 c2))) := by
  intro chr1 chr2 r1 r2 c1 c2 hn
  rw [Aux.M15PartB.null_iff, List.eq_nil_iff_forall_not_mem]
  intro x hx
  rcases (Aux.M15PartB.mem_inter _ _ _).mp hx with ⟨h1,h2⟩
  obtain ⟨n, e1⟩ := (Aux.M15PartB.every_iff _ _).mp (rename_apart_by_chr_FST chr1 r1 c1) x h1
  obtain ⟨m, e2⟩ := (Aux.M15PartB.every_iff _ _).mp (rename_apart_by_chr_FST chr2 r2 c2) x h2
  have hl := (Aux.M15PartB.every_iff _ _).mp (rename_apart_by_strlen_FST chr1 r1 c1) x h1
  have he : REPLICATE n chr1 = REPLICATE m chr2 := mlstring.implode.inj (e1.symm.trans e2)
  have hp := (REPLICATE_inj n m chr1 chr2).mp he
  apply hn
  apply hp.2
  rw [e1] at hl
  simp only [strlen, Aux.M15PartB.replicate_eq, LENGTH, List.length_replicate] at hl
  omega

end holSyntaxRenaming
