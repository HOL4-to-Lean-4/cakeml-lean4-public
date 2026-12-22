import CakeML.Prelude.RegexpCompiler
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mllist

noncomputable section
open Classical
namespace mlvector
open HOL regexp_compiler

/- HOL4: sub_unsafe (Vector l) n = EL n l -/
def sub_unsafe {α} [Nonempty α] := @sub α _

/- HOL4: tabulate n f = Vector (GENLIST f n) -/
def tabulate {α} (n : Nat) (f : Nat → α) := Vector (GENLIST f n)

/- HOL4: toList_aux vec n =
  if length(vec) <= n
    then []
  else sub vec n::toList_aux vec (n + 1) -/
def toList_aux {α} : vector α → Nat → List α
  | .Vector xs, n => xs.drop n

/- HOL4: toList vec = toList_aux vec 0 -/
def toList {α} (v : vector α) := toList_aux v 0

/- HOL4: update vec i x = Vector (LUPDATE x i (toList(vec))) -/
def update {α} (v : vector α) (i : Nat) (x : α) := Vector (LUPDATE x i (toList v))

/- HOL4: subvector vec off len = Vector (TAKE len (DROP off (toList vec))) -/
def subvector {α} (v : vector α) (off len : Nat) := Vector (((toList v).drop off).take len)

/- HOL4: concat l = Vector (FLAT (MAP toList l)) -/
def concat {α} (vs : List (vector α)) := Vector (vs.flatMap toList)

/- HOL4: map vec f = Vector (MAP f (toList vec)) -/
def map {α β} (v : vector α) (f : α → β) := Vector ((toList v).map f)

/- HOL4: mapi vec f = Vector (MAPi f (toList vec)) -/
def mapi {α β} (v : vector α) (f : Nat → α → β) := Vector (MAPi f (toList v))

/- HOL4: (foldli_aux f e vec n 0 = e) /\
  (foldli_aux f e vec n (SUC len) = foldli_aux f (f n (sub vec n) e) vec (n + 1) len) -/
def foldli_aux {α β} [Nonempty α] (f : Nat → α → β → β) (e : β) (v : vector α) (n : Nat) : Nat → β
  | 0 => e
  | k+1 => foldli_aux f (f n (sub v n) e) v (n + 1) k

/- HOL4: foldli f e vec = foldli_aux f e vec 0 (length vec) -/
def foldli {α β} [Nonempty α] (f : Nat → α → β → β) (e : β) (v : vector α) := foldli_aux f e v 0 (length v)

/- HOL4: (foldl_aux f e vec n 0 = e) /\
  (foldl_aux f e vec n (SUC len) = foldl_aux f (f e (sub vec n)) vec (n + 1) len) -/
def foldl_aux {α β} [Nonempty α] (f : β → α → β) (e : β) (v : vector α) (n : Nat) : Nat → β
  | 0 => e
  | k+1 => foldl_aux f (f e (sub v n)) v (n + 1) k

/- HOL4: foldl f e vec = foldl_aux f e vec 0 (length vec) -/
def foldl {α β} [Nonempty α] (f : β → α → β) (e : β) (v : vector α) := foldl_aux f e v 0 (length v)

/- HOL4: (foldri_aux f e vec 0 = e) /\
  (foldri_aux f e vec (SUC len) = foldri_aux f (f len (sub vec len) e) vec len) -/
def foldri_aux {α β} [Nonempty α] (f : Nat → α → β → β) (e : β) (v : vector α) : Nat → β
  | 0 => e
  | k+1 => foldri_aux f (f k (sub v k) e) v k

/- HOL4: foldri f e vec = foldri_aux f e vec (length vec) -/
def foldri {α β} [Nonempty α] (f : Nat → α → β → β) (e : β) (v : vector α) := foldri_aux f e v (length v)

/- HOL4: (foldr_aux f e vec 0 = e) /\
  (foldr_aux f e vec (SUC len) = foldr_aux f (f (sub vec len) e) vec len) -/
def foldr_aux {α β} [Nonempty α] (f : α → β → β) (e : β) (v : vector α) : Nat → β
  | 0 => e
  | k+1 => foldr_aux f (f (sub v k) e) v k

/- HOL4: foldr f e vec = foldr_aux f e vec (length vec) -/
def foldr {α β} [Nonempty α] (f : α → β → β) (e : β) (v : vector α) := foldr_aux f e v (length v)

/- HOL4: (findi_aux f vec n 0 = NONE) /\
  (findi_aux f vec n (SUC len) =
  if f n (sub vec n)
    then SOME(n, (sub vec n))
  else findi_aux f vec (n + 1) len) -/
def findi_aux {α} [Nonempty α] (f : Nat → α → Prop) (v : vector α) (n : Nat) : Nat → Option (Nat × α)
  | 0 => none
  | k+1 => if f n (sub v n) then some (n, sub v n) else findi_aux f v (n + 1) k

/- HOL4: findi f vec = findi_aux f vec 0 (length vec) -/
def findi {α} [Nonempty α] (f : Nat → α → Prop) (v : vector α) := findi_aux f v 0 (length v)

/- HOL4: (find_aux f vec n 0 = NONE) /\
  (find_aux f vec n (SUC len) =
  if f (sub vec n)
    then SOME(sub vec n)
  else find_aux f vec (n + 1) len) -/
def find_aux {α} [Nonempty α] (f : α → Prop) (v : vector α) (n : Nat) : Nat → Option α
  | 0 => none
  | k+1 => if f (sub v n) then some (sub v n) else find_aux f v (n + 1) k

/- HOL4: find f vec = find_aux f vec 0 (length vec) -/
def find {α} [Nonempty α] (f : α → Prop) (v : vector α) := find_aux f v 0 (length v)

/- HOL4: (exists_aux f vec n 0 = F) /\
  (exists_aux f vec n (SUC len) =
    if f (sub vec n)
      then T
    else exists_aux f vec (n + 1) len) -/
def exists_aux {α} [Nonempty α] (f : α → Prop) (v : vector α) (n : Nat) : Nat → Prop
  | 0 => False
  | k+1 => f (sub v n) ∨ exists_aux f v (n + 1) k

/- HOL4: exists f vec = exists_aux f vec 0 (length vec) -/
def «exists» {α} [Nonempty α] (f : α → Prop) (v : vector α) := exists_aux f v 0 (length v)

/- HOL4: (all_aux f vec n 0 = T) /\
  (all_aux f vec n (SUC len) =
    if f (sub vec n)
      then all_aux f vec (n + 1) len
    else F) -/
def all_aux {α} [Nonempty α] (f : α → Prop) (v : vector α) (n : Nat) : Nat → Prop
  | 0 => True
  | k+1 => f (sub v n) ∧ all_aux f v (n + 1) k

/- HOL4: all f vec = all_aux f vec 0 (length vec) -/
def all {α} [Nonempty α] (f : α → Prop) (v : vector α) := all_aux f v 0 (length v)

/- HOL4: (collate_aux f vec1 vec2 n ord 0 = ord) /\
  (collate_aux f vec1 vec2 n ord (SUC len) =
    if f (sub vec1 n) (sub vec2 n) = EQUAL
      then collate_aux f vec1 vec2 (n + 1) ord len
    else f (sub vec1 n) (sub vec2 n)) -/
def collate_aux {α β} [Nonempty α] [Nonempty β] (f : α → β → ordering) (v : vector α) (w : vector β) (n : Nat) (ord : ordering) : Nat → ordering
  | 0 => ord
  | k+1 => match f (sub v n) (sub w n) with
    | .EQUAL => collate_aux f v w (n + 1) ord k
    | o => o

/- HOL4: collate f vec1 vec2 =
  if (length vec1) < (length vec2)
    then collate_aux f vec1 vec2 0 LESS (length vec1)
  else if (length vec2) < (length vec1)
    then collate_aux f vec1 vec2 0 GREATER (length vec2)
  else collate_aux f vec1 vec2 0 EQUAL (length vec2) -/
def collate {α β} [Nonempty α] [Nonempty β] (f : α → β → ordering) (v : vector α) (w : vector β) :=
  if length v < length w then collate_aux f v w 0 .LESS (length v)
  else if length w < length v then collate_aux f v w 0 .GREATER (length w)
  else collate_aux f v w 0 .EQUAL (length w)

end mlvector

namespace Aux.M3PartD
open HOL regexp_compiler mlvector

theorem drop_step {α : Type} [Nonempty α] (v : vector α) (n : Nat) (h : n < length v) :
    DROP n (toList v) = sub v n :: DROP (n+1) (toList v) := by
  cases v with
  | Vector xs =>
    change xs.drop n = EL n xs :: xs.drop (n+1)
    change n < xs.length at h
    induction n generalizing xs with
    | zero => cases xs <;> simp_all [EL, HD]
    | succ n ih =>
      cases xs with
      | nil => simp at h
      | cons x xs => exact ih xs (by simpa using h)

theorem foldri_snoc {α β : Type} (xs : List α) (x : α) (f : Nat → α → β → β) (e : β) :
    FOLDRi f e (xs ++ [x]) = FOLDRi f (f xs.length x e) xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons y ys ih => simp [FOLDRi, ih]

theorem index_find_snd {α : Type} (p : α → Prop) (xs : List α) (i j : Nat) :
    OPTION_MAP Prod.snd (INDEX_FIND i p xs) = OPTION_MAP Prod.snd (INDEX_FIND j p xs) := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x
    · simp [INDEX_FIND, h, OPTION_MAP]
    · simpa only [INDEX_FIND, if_neg h] using ih (i+1) (j+1)

end Aux.M3PartD

namespace mlvector
open HOL regexp_compiler

/- HOL4: ∀vv. ∃l. vv = Vector l -/
theorem vector_nchotomy {α : Type} : ∀ v : vector α, ∃ l, v = regexp_compiler.Vector l := by rintro ⟨xs⟩; exact ⟨xs, rfl⟩

/- HOL4: ∀l n. sub (Vector l) n = l❲n❳ -/
theorem sub_def {α : Type} [Nonempty α] : ∀ (l : List α) n, sub (Vector l) n = EL n l := by intros; rfl

/- HOL4: ∀l. length (Vector l) = LENGTH l -/
theorem length_def {α : Type} : ∀ l : List α, length (Vector l) = LENGTH l := by intros; rfl

/- HOL4: !vec n. toList_aux vec n = case vec of Vector vs => DROP n vs -/
theorem toList_aux_thm {α : Type} : ∀ (vec : vector α) n, toList_aux vec n = (match vec with | .Vector vs => DROP n vs) := by rintro ⟨xs⟩ n; rfl

/- HOL4: !ls. toList (Vector ls) = ls -/
theorem toList_thm {α : Type} : ∀ ls : List α, toList (Vector ls) = ls := by intros; rfl

/- HOL4: LENGTH (toList vec) = length vec -/
theorem length_toList {α : Type} (vec : vector α) : LENGTH (toList vec) = length vec := by cases vec; rfl

/- HOL4: (toList l = toList l') = (l = l') -/
theorem toList_11 {α : Type} (l l' : vector α) : (toList l = toList l') ↔ l = l' := by cases l; cases l'; simp [toList, toList_aux]

/- HOL4: EL n (toList l) = sub l n -/
theorem EL_toList {α : Type} [Nonempty α] (n : Nat) (l : vector α) : EL n (toList l) = sub l n := by cases l; rfl

/- HOL4: (toList(fromList l) = l) /\ (fromList(toList v) = v) -/
theorem toList_fromList {α β : Type} (l : List α) (v : vector β) : toList (fromList l) = l ∧ fromList (toList v) = v := by cases v; exact ⟨rfl, rfl⟩

/- HOL4: !vec i x. sub (update vec i x) i = if i < length vec then x
    else sub vec i -/
theorem update_thm {α : Type} [Nonempty α] :
    ∀ (vec : vector α) i x, sub (update vec i x) i = if i < length vec then x
    else sub vec i := by 
  rintro ⟨xs⟩ i x
  change EL i (LUPDATE x i xs) = if i < xs.length then x else EL i xs
  induction xs generalizing i with
  | nil => cases i <;> simp [LUPDATE]
  | cons y ys ih => cases i <;> simp [LUPDATE, EL, HD, TL, ih]

/- HOL4: !xs n. (n < LENGTH xs) ==> (?ys z zs. (xs = ys ++ z::zs) /\ (LENGTH ys = n)) -/
theorem less_than_length_thm {α : Type} :
    ∀ (xs : List α) n, (n < LENGTH xs) → (∃ ys z zs, (xs = ys ++ (z::zs)) ∧ (LENGTH ys = n)) := by 
  intro xs n h
  induction xs generalizing n with
  | nil => simp [LENGTH] at h
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨[], x, xs, rfl, rfl⟩
    | succ n =>
      obtain ⟨ys, z, zs, rfl, rfl⟩ := ih n (Nat.lt_of_succ_lt_succ h)
      exact ⟨x::ys, z, zs, rfl, rfl⟩

/- HOL4: !f e vec n len. (n + len = length vec) ==>
    (foldli_aux f e vec n len = mllist$foldli_aux f e n (DROP n (toList vec))) -/
theorem foldli_aux_thm {α β : Type} [Nonempty α] :
    ∀ f (e : β) (vec : vector α) n len, (n + len = length vec) →
    (foldli_aux f e vec n len = mllist.foldli_aux f e n (DROP n (toList vec))) := by 
  intro f e v n k h
  induction k generalizing e n with
  | zero =>
    have hz : DROP n (toList v) = [] := List.drop_eq_nil_of_le (by simpa [← length_toList v, LENGTH] using (Nat.le_of_eq h.symm))
    rw [hz]
    rfl
  | succ k ih =>
    rw [Aux.M3PartD.drop_step v n (by omega)]
    simpa [foldli_aux, mllist.foldli_aux] using ih (f n (sub v n) e) (n+1) (by omega)

/- HOL4: !f e vec. foldli f e vec = mllist$foldli f e (toList vec) -/
theorem foldli_thm {α β : Type} [Nonempty α] :
    ∀ f (e : β) (vec : vector α), foldli f e vec = mllist.foldli f e (toList vec) := by 
  intro f e v
  simpa [foldli, mllist.foldli, DROP] using foldli_aux_thm f e v 0 (length v) (by omega)

/- HOL4: !f e vec x len. (x + len = length vec) ==>
    (foldl_aux f e vec x len = FOLDL f e (DROP x (toList vec))) -/
theorem foldl_aux_thm {α β : Type} [Nonempty α] :
    ∀ f (e : β) (vec : vector α) x len, (x + len = length vec) →
    (foldl_aux f e vec x len = FOLDL f e (DROP x (toList vec))) := by 
  intro f e v n k h
  induction k generalizing e n with
  | zero =>
    have hz : DROP n (toList v) = [] := List.drop_eq_nil_of_le (by simpa [← length_toList v, LENGTH] using (Nat.le_of_eq h.symm))
    rw [hz]
    rfl
  | succ k ih =>
    rw [Aux.M3PartD.drop_step v n (by omega)]
    simpa [foldl_aux, FOLDL] using ih (f e (sub v n)) (n+1) (by omega)

/- HOL4: !f e vec. foldl f e vec = FOLDL f e (toList vec) -/
theorem foldl_thm {α β : Type} [Nonempty α] :
    ∀ f (e : β) (vec : vector α), foldl f e vec = FOLDL f e (toList vec) := by 
  intro f e v
  simpa [foldl, DROP] using foldl_aux_thm f e v 0 (length v) (by omega)

/- HOL4: !f e vec len. len <= length vec ==>
    (foldri_aux f e vec len = FOLDRi f e (TAKE len (toList vec))) -/
theorem foldri_aux_thm {α β : Type} [Nonempty α] :
    ∀ f (e : β) (vec : vector α) len, len ≤ length vec →
    (foldri_aux f e vec len = FOLDRi f e (TAKE len (toList vec))) := by 
  intro f e v k h
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    have hk : k < (toList v).length := by change k < LENGTH (toList v); rw [length_toList]; omega
    have hs := Aux.M3PartD.drop_step v k (by omega)
    have ht := congrArg (List.take 1) hs
    have he : (toList v).take (k+1) = (toList v).take k ++ [sub v k] := by
      rw [List.take_add]
      simpa [DROP] using congrArg ((toList v).take k ++ ·) ht
    change _ = FOLDRi f e ((toList v).take (k+1))
    rw [he]
    simp [foldri_aux, ih _ (by omega), Aux.M3PartD.foldri_snoc, List.foldr_append, TAKE, Nat.min_eq_left (Nat.le_of_lt hk), FOLDR]

/- HOL4: !f e vec. foldri f e vec = FOLDRi f e (toList vec) -/
theorem foldri_thm {α β : Type} [Nonempty α] :
    ∀ f (e : β) (vec : vector α), foldri f e vec = FOLDRi f e (toList vec) := by 
  intro f e v
  simpa [foldri, TAKE, ← length_toList v, LENGTH] using foldri_aux_thm f e v (length v) (Nat.le_refl _)

/- HOL4: !f e vec len. len <= length vec ==>
    (foldr_aux f e vec len = FOLDR f e (TAKE len (toList vec))) -/
theorem foldr_aux_thm {α β : Type} [Nonempty α] :
    ∀ f (e : β) (vec : vector α) len, len ≤ length vec →
    (foldr_aux f e vec len = FOLDR f e (TAKE len (toList vec))) := by 
  intro f e v k h
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    have hk : k < (toList v).length := by change k < LENGTH (toList v); rw [length_toList]; omega
    have hs := Aux.M3PartD.drop_step v k (by omega)
    have ht := congrArg (List.take 1) hs
    have he : (toList v).take (k+1) = (toList v).take k ++ [sub v k] := by
      rw [List.take_add]
      simpa [DROP] using congrArg ((toList v).take k ++ ·) ht
    change _ = List.foldr f e ((toList v).take (k+1))
    rw [he]
    simp [foldr_aux, ih _ (by omega), Aux.M3PartD.foldri_snoc, List.foldr_append, TAKE, Nat.min_eq_left (Nat.le_of_lt hk), FOLDR]

/- HOL4: !f e vec. foldr f e vec = FOLDR f e (toList vec) -/
theorem foldr_thm {α β : Type} [Nonempty α] :
    ∀ f (e : β) (vec : vector α), foldr f e vec = FOLDR f e (toList vec) := by 
  intro f e v
  simpa [foldr, TAKE, ← length_toList v, LENGTH] using foldr_aux_thm f e v (length v) (Nat.le_refl _)

/- HOL4: !f vec n len. (n + len = length vec) ==> (find_aux f vec n len = FIND f (DROP n (toList vec))) -/
theorem find_aux_thm {α : Type} [Nonempty α] :
    ∀ f (vec : vector α) n len, (n + len = length vec) → (find_aux f vec n len = FIND f (DROP n (toList vec))) := by 
  intro f v n k h
  induction k generalizing n with
  | zero =>
    have hz : DROP n (toList v) = [] := List.drop_eq_nil_of_le (by simpa [← length_toList v, LENGTH] using (Nat.le_of_eq h.symm))
    rw [hz]
    rfl
  | succ k ih =>
    rw [Aux.M3PartD.drop_step v n (by omega)]
    rw [find_aux, FIND, INDEX_FIND]
    split <;> rename_i hp
    · simp [hp, OPTION_MAP]
    · simp [hp]; exact (ih (n+1) (by omega)).trans (Aux.M3PartD.index_find_snd f _ 0 1)

/- HOL4: !f vec. find f vec = FIND f (toList vec) -/
theorem find_thm {α : Type} [Nonempty α] :
    ∀ f (vec : vector α), find f vec = FIND f (toList vec) := by 
  intro f v
  simpa [find, DROP] using find_aux_thm f v 0 (length v) (by omega)

/- HOL4: !f vec n len.
    n + len = length vec ==>
    exists_aux f vec n len = EXISTS f (DROP n (toList vec)) -/
theorem exists_aux_thm {α : Type} [Nonempty α] :
    ∀ f (vec : vector α) n len,
    n + len = length vec →
    exists_aux f vec n len = EXISTS f (DROP n (toList vec)) := by 
  intro f v n k h
  induction k generalizing n with
  | zero =>
    have hz : DROP n (toList v) = [] := List.drop_eq_nil_of_le (by simpa [← length_toList v, LENGTH] using (Nat.le_of_eq h.symm))
    rw [hz]
    rfl
  | succ k ih =>
    rw [Aux.M3PartD.drop_step v n (by omega)]
    simpa [exists_aux, EXISTS] using congrArg (fun q => f (sub v n) ∨ q) (ih (n+1) (by omega))

/- HOL4: !f vec. exists f vec = EXISTS f (toList vec) -/
theorem exists_thm {α : Type} [Nonempty α] :
    ∀ f (vec : vector α), «exists» f vec = EXISTS f (toList vec) := by 
  intro f v
  simpa [«exists», DROP] using exists_aux_thm f v 0 (length v) (by omega)

/- HOL4: !f vec n len.
    n + len = length vec ==>
    all_aux f vec n len = EVERY f (DROP n (toList vec)) -/
theorem all_aux_thm {α : Type} [Nonempty α] :
    ∀ f (vec : vector α) n len,
    n + len = length vec →
    all_aux f vec n len = EVERY f (DROP n (toList vec)) := by 
  intro f v n k h
  induction k generalizing n with
  | zero =>
    have hz : DROP n (toList v) = [] := List.drop_eq_nil_of_le (by simpa [← length_toList v, LENGTH] using (Nat.le_of_eq h.symm))
    rw [hz]
    rfl
  | succ k ih =>
    rw [Aux.M3PartD.drop_step v n (by omega)]
    simpa [all_aux, EVERY] using congrArg (fun q => f (sub v n) ∧ q) (ih (n+1) (by omega))

/- HOL4: !f vec. all f vec = EVERY f (toList vec) -/
theorem all_thm {α : Type} [Nonempty α] :
    ∀ f (vec : vector α), all f vec = EVERY f (toList vec) := by 
  intro f v
  simpa [all, DROP] using all_aux_thm f v 0 (length v) (by omega)

/- HOL4: !f vec1 vec2 n len.
    n + len = length vec1 /\ length vec1 < length vec2 ==>
    collate_aux f vec1 vec2 n Less len =
    mllist$collate f (DROP n (toList vec1)) (DROP n (toList vec2)) -/
theorem collate_aux_less_thm {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ f (vec1 : vector α) (vec2 : vector β) n len,
    n + len = length vec1 ∧ length vec1 < length vec2 →
    collate_aux f vec1 vec2 n Less len =
    mllist.collate f (DROP n (toList vec1)) (DROP n (toList vec2)) := by 
  intro f v w n k h
  induction k generalizing n with
  | zero =>
    have hz : DROP n (toList v) = [] := List.drop_eq_nil_of_le (by
      change LENGTH (toList v) ≤ n
      rw [length_toList]
      omega)
    rw [hz, Aux.M3PartD.drop_step w n (by omega)]
    rfl
  | succ k ih =>
    rw [Aux.M3PartD.drop_step v n (by omega), Aux.M3PartD.drop_step w n (by omega)]
    cases hc : f (sub v n) (sub w n) <;>
      simp [collate_aux, mllist.collate, hc, ih (n+1) ⟨by omega, h.2⟩]

/- HOL4: !f vec1 vec2 n len.
    n + len = length vec2 /\ length vec1 = length vec2 ==>
    collate_aux f vec1 vec2 n Equal len =
    mllist$collate f (DROP n (toList vec1)) (DROP n (toList vec2)) -/
theorem collate_aux_equal_thm {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ f (vec1 : vector α) (vec2 : vector β) n len,
    n + len = length vec2 ∧ length vec1 = length vec2 →
    collate_aux f vec1 vec2 n Equal len =
    mllist.collate f (DROP n (toList vec1)) (DROP n (toList vec2)) := by 
  intro f v w n k h
  induction k generalizing n with
  | zero =>
    have hz : DROP n (toList w) = [] := List.drop_eq_nil_of_le (by
      change LENGTH (toList w) ≤ n
      rw [length_toList]
      omega)
    rw [hz, show DROP n (toList v) = [] from List.drop_eq_nil_of_le (by
      change LENGTH (toList v) ≤ n
      rw [length_toList]
      omega)]
    rfl
  | succ k ih =>
    rw [Aux.M3PartD.drop_step v n (by omega), Aux.M3PartD.drop_step w n (by omega)]
    cases hc : f (sub v n) (sub w n) <;>
      simp [collate_aux, mllist.collate, hc, ih (n+1) ⟨by omega, h.2⟩]

/- HOL4: !f vec1 vec2 n len.
    n + len = length vec2 /\ length vec2 < length vec1 ==>
    collate_aux f vec1 vec2 n Greater len =
      mllist$collate f (DROP n (toList vec1)) (DROP n (toList vec2)) -/
theorem collate_aux_greater_thm {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ f (vec1 : vector α) (vec2 : vector β) n len,
    n + len = length vec2 ∧ length vec2 < length vec1 →
    collate_aux f vec1 vec2 n Greater len =
      mllist.collate f (DROP n (toList vec1)) (DROP n (toList vec2)) := by 
  intro f v w n k h
  induction k generalizing n with
  | zero =>
    have hz : DROP n (toList w) = [] := List.drop_eq_nil_of_le (by
      change LENGTH (toList w) ≤ n
      rw [length_toList]
      omega)
    rw [hz, Aux.M3PartD.drop_step v n (by omega)]
    rfl
  | succ k ih =>
    rw [Aux.M3PartD.drop_step v n (by omega), Aux.M3PartD.drop_step w n (by omega)]
    cases hc : f (sub v n) (sub w n) <;>
      simp [collate_aux, mllist.collate, hc, ih (n+1) ⟨by omega, h.2⟩]

/- HOL4: !f vec1 vec2.
    collate f vec1 vec2 = mllist$collate f (toList vec1) (toList vec2) -/
theorem collate_thm {α β : Type} [Nonempty α] [Nonempty β] :
    ∀ f (vec1 : vector α) (vec2 : vector β),
    collate f vec1 vec2 = mllist.collate f (toList vec1) (toList vec2) := by 
  intro f v w
  unfold collate
  split
  · rename_i h
    exact collate_aux_less_thm f v w 0 _ ⟨Nat.zero_add _, h⟩
  · split
    · rename_i h
      exact collate_aux_greater_thm f v w 0 _ ⟨Nat.zero_add _, h⟩
    · exact collate_aux_equal_thm f v w 0 _ ⟨Nat.zero_add _, by omega⟩

end mlvector

end
