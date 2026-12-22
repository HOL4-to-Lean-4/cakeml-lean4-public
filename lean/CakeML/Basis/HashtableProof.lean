import CakeML.Basis.Pure.Mlmap
import CakeML.Translator.MlTranslator
import CakeML.Basis.MlbasicsProg
import CakeML.Basis.ArrayProg
import CakeML.Basis.ArrayProof
import CakeML.Basis.ListProg
import CakeML.Basis.MapProg
import CakeML.Basis.HashtableProg
import CakeML.Aux.M6PartD.Refs
import CakeML.Aux.M6PartD.Hash
import CakeML.Aux.M6PartD.Asc

noncomputable section
open Classical
namespace HashtableProof
open HOL cfHeapsBase mlstring semanticPrimitives set_sep MapProg std_prelude
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀hf length idx. hash_key_set hf length idx = {k' | hf k' MOD length = idx} -/
def hash_key_set (f : α → Nat) (n i : Nat) : set α := fun k => f k % n = i
/- HOL4: ∀b hf idx length. bucket_ok b hf idx length ⇔ ∀k v. lookup b k = SOME v ⇒ k ∈ hash_key_set hf length idx -/
def bucket_ok (m : mlmap.map α β) (f : α → Nat) (i n : Nat) := ∀ k v, mlmap.lookup m k = some v → k ∈ hash_key_set f n i
/- HOL4: ∀bs. buckets_empty bs ⇔ MAP to_fmap bs = REPLICATE (LENGTH bs) FEMPTY -/
def buckets_empty (ms : List (mlmap.map α β)) := ms.map mlmap.to_fmap = List.replicate ms.length FEMPTY
/- HOL4: ∀xs. buckets_to_fmap xs = alist_to_fmap (FLAT (MAP toAscList xs)) -/
def buckets_to_fmap (ms : List (mlmap.map α β)) := alist_to_fmap (ms.map mlmap.toAscList).flatten
/- HOL4: (∀x. list_union [x] = x) ∧ ∀x v3 v2. list_union (x::v2::v3) = union x (list_union (v2::v3)) -/
def list_union : List (mlmap.map α β) → mlmap.map α β
  | [] => Classical.choice (inferInstance : Nonempty (List (mlmap.map α β) → mlmap.map α β)) []
  | [x] => x
  | x::y::ys => mlmap.union x (list_union (y::ys))
/- HOL4: ∀bs hf. buckets_ok bs hf ⇔ ∀i. i < LENGTH bs ⇒ bucket_ok bs❲i❳ hf i (LENGTH bs) -/
def buckets_ok (ms : List (mlmap.map α β)) (f : α → Nat) := ∀ i, i < ms.length → bucket_ok (EL i ms) f i ms.length
/- HOL4: ∀a b hf cmp h vlv.
    hashtable_inv a b hf cmp h vlv ⇔
    ∃buckets.
      h = to_fmap (list_union buckets) ∧ buckets_ok buckets hf ∧ 0 ≠ LENGTH vlv ∧ LIST_REL (MAP_TYPE a b) buckets vlv ∧
      EVERY map_ok buckets ∧ EVERY (λt. cmp_of t = cmp) buckets -/
def hashtable_inv (a : α → v → Prop) (b : β → v → Prop) (f : α → Nat) (c : α → α → ordering) (h : fmap α β) (xs : List v) :=
  ∃ ms, h = mlmap.to_fmap (list_union ms) ∧ buckets_ok ms f ∧ 0 ≠ xs.length ∧ LIST_REL (MAP_TYPE a b) ms xs ∧
    (∀ m ∈ ms, mlmap.map_ok m) ∧ ∀ m ∈ ms, mlmap.cmp_of m = c
/- HOL4: ∀loc n. REF_NUM loc n = SEP_EXISTS v. loc ~~> v * &NUM n v -/
def REF_NUM (l : v) (n : Nat) : hprop := SEP_EXISTS fun x => STAR (REF l x) (cond (NUM n x))
/- HOL4: ∀loc arr content. REF_ARRAY loc arr content = loc ~~> arr * ARRAY arr content -/
def REF_ARRAY (l arr : v) (xs : List v) := STAR (REF l arr) (ARRAY arr xs)
/- HOL4: ∀a b hf cmp h v.
    HASHTABLE a b hf cmp h v =
    SEP_EXISTS ur ar hfv vlv arr cmpv heuristic_size.
      &(v = Conv hashtable_con_stamp [ur; ar; hfv; cmpv] ∧ (a --> NUM) hf hfv ∧ (a --> a --> ORDERING_TYPE) cmp cmpv ∧
       TotOrd cmp ∧ hashtable_inv a b hf cmp h vlv) * REF_NUM ur heuristic_size * REF_ARRAY ar arr vlv -/
def HASHTABLE (a : α → v → Prop) (b : β → v → Prop) (f : α → Nat) (c : α → α → ordering) (h : fmap α β) (w : v) : hprop :=
  SEP_EXISTS fun u => SEP_EXISTS fun r => SEP_EXISTS fun fv => SEP_EXISTS fun xs =>
  SEP_EXISTS fun arr => SEP_EXISTS fun cv => SEP_EXISTS fun n =>
  STAR (cond (w = Conv HashtableProg.hashtable_con_stamp [u,r,fv,cv] ∧ Arrow a NUM f fv ∧
    Arrow a (Arrow a ORDERING_TYPE) c cv ∧ TotOrd c ∧ hashtable_inv a b f c h xs))
    (STAR (REF_NUM u n) (REF_ARRAY r arr xs))


open mlmap cfApp HashtableProg Aux.M6PartD cfStore

/- HOL4: !a b n nv cmp cmpv.
    (a --> a --> ORDERING_TYPE) cmp cmpv /\
    NUM n nv ==>
      app (p:'ffi ffi_proj) Hashtable_initBuckets_v [nv; cmpv]
      emp
      (POSTv ar. SEP_EXISTS mpv. &(MAP_TYPE a b (mlmap$empty cmp) mpv) *
                                 ARRAY ar (REPLICATE n mpv)) -/
theorem hashtable_initBuckets_spec (p : ffi_proj φ) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) n nv cmp cmpv,
      Arrow a (Arrow a ORDERING_TYPE) cmp cmpv ∧ NUM n nv →
      app p Hashtable_initBuckets_v [nv, cmpv] emp
        (POSTv fun ar => SEP_EXISTS fun mpv =>
          STAR (set_sep.cond (MAP_TYPE a b (mlmap.empty cmp) mpv)) (ARRAY ar (REPLICATE n mpv))) := by
  rintro A B n nv c cv ⟨hc,hn⟩
  let mp := Conv (some (TypeStamp (mlit "Map") 10 0)) [cv,MapProg.empty_v]
  have hmp : MAP_TYPE A B (mlmap.empty c) mp := ⟨cv,MapProg.empty_v,rfl,hc,rfl⟩
  have h : app p MapProg.empty_1_v [cv] emp
      (POSTv fun z => STAR (set_sep.cond (z = mp)) emp) := by
    unfold MapProg.empty_1_v
    apply lastArg
    refine conVal (vs := [cv,MapProg.empty_v]) (st := TypeStamp (mlit "Map") 10 0) rfl rfl ?_
    exact fun _ hi => pureStar rfl hi
  unfold Hashtable_initBuckets_v
  apply recArg
  apply lastArg
  refine stepLet (call1 h rfl) ?_
  rintro _ rfl
  refine call2 (weakenV (ArrayProof.array_alloc_spec p n nv mp hn) ?_) rfl
  exact fun _ _ hi => ⟨mp,pureStar hmp hi⟩

/- HOL4: !n cmp hf. TotOrd cmp ==>
      buckets_ok (REPLICATE n (mlmap$empty cmp)) hf -/
end HashtableProof

namespace Aux.M6PartD
open HOL mlmap HashtableProof
variable {α β : Type}

theorem evIndex {p : α → Prop} [Nonempty α] {xs : List α} :
    EVERY p xs ↔ ∀ i, i < xs.length → p (EL i xs) := by
  induction xs with
  | nil => simp [EVERY]
  | cons x xs ih =>
    rw [EVERY,ih]
    constructor
    · rintro ⟨h,g⟩ (_|i) hi
      · exact h
      · exact g i (Nat.lt_of_succ_lt_succ hi)
    · intro h
      exact ⟨h 0 (Nat.zero_lt_succ _),fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩

theorem evAppend {p : α → Prop} {xs ys : List α} :
    EVERY p (xs ++ ys) ↔ EVERY p xs ∧ EVERY p ys := by
  induction xs <;> simp_all [EVERY,and_assoc]

theorem evUpd {p : α → Prop} {xs : List α} {x : α} {i : Nat}
    (h : EVERY p xs) (hx : p x) : EVERY p (LUPDATE x i xs) := by
  induction xs generalizing i with
  | nil => simp [LUPDATE,EVERY]
  | cons y ys ih =>
    cases i
    · exact ⟨hx,h.2⟩
    · exact ⟨h.1,ih h.2⟩

theorem relUpd {p : α → β → Prop} {xs : List α} {ys : List β} {x : α} {y : β} {i : Nat}
    (h : LIST_REL p xs ys) (hx : p x y) :
    LIST_REL p (LUPDATE x i xs) (LUPDATE y i ys) := by
  induction xs generalizing i ys with
  | nil => cases ys <;> simp_all [LUPDATE,LIST_REL]
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons b bs =>
      cases i
      · exact ⟨hx,h.2⟩
      · exact ⟨h.1,ih h.2⟩

theorem elUpd [Nonempty α] (xs : List α) (x : α) (i j : Nat) (h : j < xs.length) :
    EL j (LUPDATE x i xs) = if j = i then x else EL j xs := by
  induction xs generalizing i j with
  | nil => simp at h
  | cons a as ih =>
    cases i <;> cases j <;> simp [EL,HD,TL,LUPDATE]
    exact ih _ _ (Nat.lt_of_succ_lt_succ h)

theorem luLen (xs : List α) (x : α) (i : Nat) :
    (LUPDATE x i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [LUPDATE]
  | cons a as ih => cases i <;> simp [LUPDATE,ih]

theorem luOfRep [Nonempty α] (x : α) (i n : Nat) (hi : i < (REPLICATE n x).length) :
    EL i (REPLICATE n x) = x := by
  induction n generalizing i with
  | zero => simp [REPLICATE] at hi
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

end Aux.M6PartD

namespace HashtableProof
open HOL cfHeapsBase mlstring semanticPrimitives set_sep MapProg std_prelude
open ml_translator hiding Eq And
open mlmap cfApp HashtableProg Aux.M6PartD
variable {α β γ δ φ : Type}
set_option maxHeartbeats 4000000

theorem buckets_ok_empty : ∀ n (cmp : balanced_map.C α) hf, TotOrd cmp →
    buckets_ok (REPLICATE n (mlmap.empty cmp : mlmap.map α β)) hf := by
  intro n c f _ i hi
  rw [luOfRep _ _ _ hi]
  intro k v h
  contradiction

/- HOL4: !cmp h t.
    EVERY (\t. cmp_of t = cmp) (h::t) /\
    EVERY map_ok (h::t) ==>
      cmp_of (list_union (h::t)) = cmp -/
theorem list_union_cmp_of : ∀ cmp (h : mlmap.map α β) t,
    EVERY (fun m => cmp_of m = cmp) (h :: t) ∧ EVERY map_ok (h :: t) →
    cmp_of (list_union (h :: t)) = cmp := by
  rintro c h t ⟨hc,_⟩
  cases t <;> exact hc.1

/- HOL4: !cmp h t.
    EVERY (\t. cmp_of t = cmp) (h::t) /\
    EVERY map_ok (h::t) ==>
      map_ok (list_union (h::t)) -/
theorem list_union_map_ok : ∀ cmp (h : mlmap.map α β) t,
    EVERY (fun m => cmp_of m = cmp) (h :: t) ∧ EVERY map_ok (h :: t) →
    map_ok (list_union (h :: t)) := by
  intro c h t
  induction t generalizing h with
  | nil => exact fun e => e.2.1
  | cons y ys ih =>
    rintro ⟨hc,ho⟩
    have eq := list_union_cmp_of c y ys ⟨hc.2,ho.2⟩
    exact (union_thm h (list_union (y::ys)) ⟨ho.1,ih y ⟨hc.2,ho.2⟩,hc.1.trans eq.symm⟩).1

/- HOL4: !cmp.
    EVERY (\t. cmp_of t = cmp) (h::t) /\
    EVERY map_ok (h::t) ==>
      map_ok (list_union (h::t)) /\
      cmp_of (list_union (h::t)) = cmp /\
      (t = [] ==> to_fmap (list_union (h::t)) = to_fmap h ) /\
      (t <> [] ==> to_fmap (list_union (h::t)) = to_fmap h ⊌ to_fmap (list_union t)) -/
theorem list_union_thm (h : mlmap.map α β) (t : List (mlmap.map α β)) : ∀ cmp,
    EVERY (fun m => cmp_of m = cmp) (h :: t) ∧ EVERY map_ok (h :: t) →
    map_ok (list_union (h :: t)) ∧ cmp_of (list_union (h :: t)) = cmp ∧
    (t = [] → to_fmap (list_union (h :: t)) = to_fmap h) ∧
    (t ≠ [] → to_fmap (list_union (h :: t)) = FUNION (to_fmap h) (to_fmap (list_union t))) := by
  intro c he
  refine ⟨list_union_map_ok c _ _ he,list_union_cmp_of c _ _ he,?_,?_⟩
  · intro ht; subst t; rfl
  · intro ht
    cases t with
    | nil => contradiction
    | cons y ys =>
      have h' := And.intro he.1.2 he.2.2
      exact (union_thm h (list_union (y::ys)) ⟨he.2.1,list_union_map_ok c _ _ h',
        he.1.1.trans (list_union_cmp_of c _ _ h').symm⟩).2.2

/- HOL4: !cmp.
    EVERY ($=(mlmap$empty cmp)) (h::t) /\
    EVERY (\t. cmp_of t = cmp) (h::t) /\
    EVERY map_ok (h::t) ==>
      mlmap$to_fmap (list_union (h::t)) = FEMPTY -/
theorem list_union_empty_maps (h : mlmap.map α β) (t : List (mlmap.map α β)) : ∀ cmp,
    EVERY (Eq (mlmap.empty cmp)) (h :: t) ∧ EVERY (fun m => cmp_of m = cmp) (h :: t) ∧
    EVERY map_ok (h :: t) → to_fmap (list_union (h :: t)) = FEMPTY := by
  induction t generalizing h with
  | nil =>
    intro c e
    rw [list_union,← e.1.1]
    rfl
  | cons y ys ih =>
    intro c e
    rw [(list_union_thm _ _ c e.2).2.2.2 (by simp),ih y c ⟨e.1.2,e.2.1.2,e.2.2.2⟩,← e.1.1]
    rfl

/- HOL4: !m1 m2.
    map_ok m1 /\
    map_ok m2 /\
    cmp_of m1 = cmp_of m2 /\
    mlmap$lookup m1 k = NONE ==>
      mlmap$lookup m2 k = mlmap$lookup (mlmap$union m1 m2) k -/
theorem lookup_union_left_none (k : α) : ∀ m1 m2 : mlmap.map α β,
    map_ok m1 ∧ map_ok m2 ∧ cmp_of m1 = cmp_of m2 ∧ lookup m1 k = none →
    lookup m2 k = lookup (union m1 m2) k := by
  rintro a b ⟨ha,hb,hc,he⟩
  obtain ⟨hu,_,eq⟩ := union_thm a b ⟨ha,hb,hc⟩
  rw [lookup_thm _ _ ha] at he
  rw [lookup_thm _ _ hb,lookup_thm _ _ hu,eq]
  unfold FLOOKUP at *
  simp [FUNION,he]

/- HOL4: !m1 m2.
    map_ok m1 /\
    map_ok m2 /\
    cmp_of m1 = cmp_of m2 /\
    mlmap$lookup m2 k = NONE ==>
      mlmap$lookup m1 k = mlmap$lookup (mlmap$union m1 m2) k -/
theorem lookup_union_right_none (k : α) : ∀ m1 m2 : mlmap.map α β,
    map_ok m1 ∧ map_ok m2 ∧ cmp_of m1 = cmp_of m2 ∧ lookup m2 k = none →
    lookup m1 k = lookup (union m1 m2) k := by
  rintro a b ⟨ha,hb,hc,he⟩
  obtain ⟨hu,_,eq⟩ := union_thm a b ⟨ha,hb,hc⟩
  rw [lookup_thm _ _ hb] at he
  rw [lookup_thm _ _ ha,lookup_thm _ _ hu,eq]
  unfold FLOOKUP at *
  cases hx : (to_fmap a).look k <;> simp [FUNION,he,hx]

/- HOL4: !xs.
    EVERY (\m. lookup m k = NONE) xs  /\ xs <> [] /\
    EVERY map_ok xs /\
    EVERY (\t. cmp_of t = cmp) xs ==>
      lookup (list_union xs) k = NONE -/
theorem lookup_list_union_none (k : α) (cmp : balanced_map.C α) : ∀ xs : List (mlmap.map α β),
    EVERY (fun m => lookup m k = none) xs ∧ xs ≠ [] ∧ EVERY map_ok xs ∧
    EVERY (fun m => cmp_of m = cmp) xs → lookup (list_union xs) k = none := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rintro ⟨hn,_,ho,hc⟩
    cases xs with
    | nil => exact hn.1
    | cons y ys =>
      have h' := And.intro hc.2 ho.2
      rw [list_union, ← lookup_union_left_none k _ _ ⟨ho.1,list_union_map_ok cmp y ys h',
        hc.1.trans (list_union_cmp_of cmp y ys h').symm,hn.1⟩]
      exact ih ⟨hn.2,by simp,ho.2,hc.2⟩

/- HOL4: !xs ys. xs <> [] /\ ys <> [] /\
    EVERY map_ok (xs++ys) /\
    EVERY (\t. cmp_of t = cmp) (xs++ys) ==>
      mlmap$to_fmap (list_union (xs++ys)) =
      FUNION (mlmap$to_fmap (list_union xs)) (to_fmap (list_union ys)) -/
theorem to_fmap_list_union_APPEND (cmp : balanced_map.C α) : ∀ xs ys : List (mlmap.map α β),
    xs ≠ [] ∧ ys ≠ [] ∧ EVERY map_ok (xs ++ ys) ∧ EVERY (fun m => cmp_of m = cmp) (xs ++ ys) →
    to_fmap (list_union (xs ++ ys)) = FUNION (to_fmap (list_union xs)) (to_fmap (list_union ys)) := by
  intro xs ys
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rintro ⟨_,hy,ho,hc⟩
    rw [List.cons_append] at *
    rw [(list_union_thm x _ cmp ⟨hc,ho⟩).2.2.2 (by simp [hy])]
    cases xs with
    | nil => rfl
    | cons y ys' =>
      have hc' := (evAppend.mp hc.2).1
      have ho' := (evAppend.mp ho.2).1
      rw [ih ⟨by simp,hy,ho.2,hc.2⟩,
        (list_union_thm x _ cmp ⟨⟨hc.1,hc'⟩,⟨ho.1,ho'⟩⟩).2.2.2 (by simp)]
      apply mapExt
      intro k
      cases h : (to_fmap x).look k <;> simp [FUNION,h]

/- HOL4: !xs ys cmp.
    EVERY map_ok (xs++ys) /\
    EVERY (\t. cmp_of t = cmp) (xs++ys) /\
    EVERY (\m. lookup m k = NONE) xs /\ ys <> [] ==>
    lookup (list_union (xs ++ ys)) k = lookup (list_union ys) k -/
theorem lookup_list_union_append_eq_right (k : α) : ∀ (xs ys : List (mlmap.map α β)) cmp,
    EVERY map_ok (xs ++ ys) ∧ EVERY (fun m => cmp_of m = cmp) (xs ++ ys) ∧
    EVERY (fun m => lookup m k = none) xs ∧ ys ≠ [] →
    lookup (list_union (xs ++ ys)) k = lookup (list_union ys) k := by
  rintro xs ys c ⟨ho,hc,hn,he⟩
  by_cases hz : xs = []
  · simp [hz]
  have eq := to_fmap_list_union_APPEND c xs ys ⟨hz,he,ho,hc⟩
  have ok (ms : List (mlmap.map α β)) (hm : ms ≠ []) (a : EVERY map_ok ms)
      (b : EVERY (fun m => cmp_of m = c) ms) : map_ok (list_union ms) := by
    cases ms with
    | nil => contradiction
    | cons x t => exact list_union_map_ok c x t ⟨b,a⟩
  have tot := ok _ (by simp [he]) ho hc
  obtain ⟨ox,oy⟩ := evAppend.mp ho
  obtain ⟨cx,cy⟩ := evAppend.mp hc
  have h := lookup_list_union_none k c _ ⟨hn,hz,ox,cx⟩
  rw [lookup_thm _ _ (ok _ hz ox cx)] at h
  rw [lookup_thm _ _ tot,eq,lookup_thm _ _ (ok _ he oy cy)]
  unfold FLOOKUP at *
  simp [FUNION,h]

/- HOL4: !xs ys cmp.
    EVERY map_ok (xs++ys) /\
    EVERY (\t. cmp_of t = cmp) (xs++ys) /\
    EVERY (\m. lookup m k = NONE) ys /\ xs <> [] ==>
    lookup (list_union (xs ++ ys)) k = lookup (list_union xs) k -/
theorem lookup_list_union_append_eq_left (k : α) : ∀ (xs ys : List (mlmap.map α β)) cmp,
    EVERY map_ok (xs ++ ys) ∧ EVERY (fun m => cmp_of m = cmp) (xs ++ ys) ∧
    EVERY (fun m => lookup m k = none) ys ∧ xs ≠ [] →
    lookup (list_union (xs ++ ys)) k = lookup (list_union xs) k := by
  rintro xs ys c ⟨ho,hc,hn,he⟩
  by_cases hz : ys = []
  · simp [hz]
  have eq := to_fmap_list_union_APPEND c xs ys ⟨he,hz,ho,hc⟩
  have ok (ms : List (mlmap.map α β)) (hm : ms ≠ []) (a : EVERY map_ok ms)
      (b : EVERY (fun m => cmp_of m = c) ms) : map_ok (list_union ms) := by
    cases ms with
    | nil => contradiction
    | cons x t => exact list_union_map_ok c x t ⟨b,a⟩
  have tot := ok _ (by simp [he]) ho hc
  obtain ⟨ox,oy⟩ := evAppend.mp ho
  obtain ⟨cx,cy⟩ := evAppend.mp hc
  have h := lookup_list_union_none k c _ ⟨hn,hz,oy,cy⟩
  rw [lookup_thm _ _ (ok _ hz oy cy)] at h
  rw [lookup_thm _ _ tot,eq,lookup_thm _ _ (ok _ he ox cx)]
  unfold FLOOKUP at *
  cases e : (to_fmap (list_union xs)).look k <;> simp [FUNION,h,e]

/- HOL4: !xs ys cmp.
    EVERY map_ok (xs++[b]++ys) /\
    EVERY (\t. cmp_of t = cmp) (xs++[b]++ys) /\
    EVERY (\m. lookup m k = NONE) ys /\
    EVERY (\m. lookup m k = NONE) xs ==>
    lookup (list_union (xs ++ [b] ++ ys)) k = lookup b k -/
theorem lookup_list_union_append_eq_mid (k : α) (b : mlmap.map α β) :
    ∀ (xs ys : List (mlmap.map α β)) cmp,
      EVERY map_ok (xs ++ [b] ++ ys) ∧ EVERY (fun m => cmp_of m = cmp) (xs ++ [b] ++ ys) ∧
      EVERY (fun m => lookup m k = none) ys ∧ EVERY (fun m => lookup m k = none) xs →
      lookup (list_union (xs ++ [b] ++ ys)) k = lookup b k := by
  rintro xs ys c ⟨ho,hc,hy,hx⟩
  rw [lookup_list_union_append_eq_left k _ _ c ⟨ho,hc,hy,by simp⟩,
    lookup_list_union_append_eq_right k _ _ c ⟨(evAppend.mp ho).1,(evAppend.mp hc).1,hx,by simp⟩]
  rfl

/- HOL4: !(bs : ('a,'b) map list) i.
    i <> (hf k) MOD (LENGTH bs) /\
    buckets_ok bs hf /\
    i < LENGTH bs ==>
      (lookup (EL i bs) k = NONE) -/
theorem lookup_wrong_hash_none (hf : α → Nat) (k : α) : ∀ (bs : List (mlmap.map α β)) i,
    i ≠ hf k % bs.length ∧ buckets_ok bs hf ∧ i < bs.length → lookup (EL i bs) k = none := by
  rintro bs i ⟨hne,hb,hi⟩
  cases e : lookup (EL i bs) k with
  | none => rfl
  | some v => exact (hne (Eq.symm (hb i hi k v e))).elim

/- HOL4: !bs.
    0 < LENGTH bs /\
    i = (hf k) MOD (LENGTH bs) /\
    buckets_ok bs hf ==>
      EVERY (\m. lookup m k = NONE) (TAKE i bs) /\
      EVERY (\m. lookup m k = NONE) (DROP (i+1) bs) -/
theorem lookup_left_right_none (hf : α → Nat) (k : α) (i : Nat) : ∀ bs : List (mlmap.map α β),
    0 < bs.length ∧ i = hf k % bs.length ∧ buckets_ok bs hf →
    EVERY (fun m => lookup m k = none) (TAKE i bs) ∧
    EVERY (fun m => lookup m k = none) (DROP (i + 1) bs) := by
  rintro bs ⟨hp,hi,hb⟩
  constructor <;> apply evIndex.mpr <;> intro j hj
  · simp [TAKE] at hj
    rw [Aux.PD_EL_eq j _ (by simp [TAKE,hj])]
    simp only [TAKE,List.getElem_take]
    rw [← Aux.PD_EL_eq j bs (by omega)]
    exact lookup_wrong_hash_none hf k bs j ⟨by omega,hb,(by omega)⟩
  · rw [Aux.PD_EL_eq j _ hj]
    simp only [DROP,List.getElem_drop]
    simp [DROP] at hj
    rw [← Aux.PD_EL_eq (i+1+j) bs (by omega)]
    exact lookup_wrong_hash_none hf k bs _ ⟨by omega,hb,by omega⟩

/- HOL4: !bs k i cmp hf.
    bs <> [] /\
    i = hf k MOD LENGTH bs /\
    buckets_ok bs hf /\
    EVERY map_ok bs /\
    EVERY (\b. cmp_of b = cmp) bs ==>
      mlmap$lookup (list_union bs) k = mlmap$lookup (EL i bs) k -/
theorem lookup_list_union : ∀ (bs : List (mlmap.map α β)) k i cmp (hf : α → Nat),
    bs ≠ [] ∧ i = hf k % bs.length ∧ buckets_ok bs hf ∧ EVERY map_ok bs ∧
    EVERY (fun b => cmp_of b = cmp) bs → lookup (list_union bs) k = lookup (EL i bs) k := by
  rintro bs k i c hf ⟨hne,hi,hb,ho,hc⟩
  have hp : 0 < bs.length := by cases bs <;> simp_all
  have hl : i < bs.length := by rw [hi]; exact Nat.mod_lt _ hp
  have h := lookup_left_right_none hf k i bs ⟨hp,hi,hb⟩
  have eq : TAKE i bs ++ [EL i bs] ++ DROP (i+1) bs = bs := by
    rw [Aux.PD_EL_eq i bs hl,List.append_assoc]
    change bs.take i ++ bs[i] :: bs.drop (i+1) = _
    rw [← List.drop_eq_getElem_cons hl,List.take_append_drop]
  have e := lookup_list_union_append_eq_mid k (EL i bs) (TAKE i bs) (DROP (i+1) bs) c
    ⟨by rwa [eq],by rwa [eq],h.2,h.1⟩
  rwa [eq] at e

/- HOL4: (REPLICATE n e) = xs ==> EVERY ($=e) xs -/
theorem replicate_every_same (n : Nat) (e : α) (xs : List α) : REPLICATE n e = xs → EVERY (Eq e) xs := by
  rintro rfl
  induction n <;> simp_all [REPLICATE,EVERY]

/- HOL4: !cmp.
    TotOrd cmp /\
    (REPLICATE n (mlmap$empty cmp)) = xs ==>
      EVERY ($=(mlmap$empty cmp)) xs /\
      EVERY (mlmap$map_ok) xs /\
      EVERY (\t. mlmap$cmp_of t = cmp) xs -/
theorem replicate_empty_map_thm (n : Nat) (xs : List (mlmap.map α β)) : ∀ cmp,
    TotOrd cmp ∧ REPLICATE n (mlmap.empty cmp) = xs →
    EVERY (Eq (mlmap.empty cmp)) xs ∧ EVERY map_ok xs ∧ EVERY (fun t => cmp_of t = cmp) xs := by
  rintro c ⟨hc,rfl⟩
  induction n with
  | zero => exact ⟨trivial,trivial,trivial⟩
  | succ n ih => exact ⟨⟨rfl,ih.1⟩,⟨⟨trivial,hc⟩,ih.2.1⟩,⟨rfl,ih.2.2⟩⟩

/- HOL4: !a b hf hfv cmp cmpv size sizev ar.
      NUM size sizev /\
      (a --> NUM) hf hfv /\
      (a --> a --> ORDERING_TYPE) cmp cmpv /\
      TotOrd cmp ==>
      app (p:'ffi ffi_proj) Hashtable_empty_v [sizev; hfv; cmpv]
        emp
        (POSTv htv. HASHTABLE a b hf cmp FEMPTY htv) -/
theorem hashtable_empty_spec (p : ffi_proj φ) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf hfv cmp cmpv size sizev (_ar : γ),
      NUM size sizev ∧ Arrow a NUM hf hfv ∧ Arrow a (Arrow a ORDERING_TYPE) cmp cmpv ∧ TotOrd cmp →
      app p Hashtable_empty_v [sizev, hfv, cmpv] emp (POSTv fun htv => HASHTABLE a b hf cmp FEMPTY htv) := by
  rintro A B hf fv c cv n nv _ ⟨hn,hf',hc,ht⟩
  obtain rfl : nv = NUM_v n := hn
  unfold Hashtable_empty_v
  apply recArg
  apply moreArg
  apply lastArg
  refine stepLet (call2 (numLess p _ n 1) rfl) ?_
  rintro _ rfl
  let m := if n < 1 then 1 else n
  have pos : 0 < m := by unfold m; split <;> omega
  refine stepLet (J := emp) (R := fun z => z = NUM_v m) ?_ ?_
  · refine branch (P := n < 1) rfl ?_ ?_
    · intro h
      exact resultVal (x := NUM_v 1) rfl fun _ hi => pureStar (by simp [m,h]) hi
    · intro h
      exact resultVal (x := NUM_v n) rfl fun _ hi => pureStar (by simp [m,h]) hi
  rintro _ rfl
  refine bindVal (call2 (hashtable_initBuckets_spec p A B m (NUM_v m) c cv ⟨hc,rfl⟩) rfl) ?_
  intro arr
  apply splitCase
  intro mp
  apply pureCase
  intro hm
  refine bindVal (newRef arr rfl) ?_
  intro r
  refine bindVal (newRef (NUM_v 0) rfl) ?_
  intro u
  refine conVal (vs := [u,r,fv,cv]) (st := TypeStamp (mlit "Hashtable") 12 0) rfl rfl ?_
  rintro i ⟨j,k,sp,hj,hk⟩
  refine ⟨u,r,fv,REPLICATE m mp,arr,cv,0,pureStar ⟨rfl,hf',hc,ht,?_⟩
    ⟨j,k,sp,⟨_,starPure hj rfl⟩,hk⟩⟩
  let ms := REPLICATE m (mlmap.empty c : mlmap.map α β)
  refine ⟨ms,?_,buckets_ok_empty m c hf ht,by rw [repLen]; omega,relRep m hm,?_,?_⟩
  · have hlen : ms.length = m := repLen _ _
    obtain ⟨ha,hb,hd⟩ := replicate_empty_map_thm m ms c ⟨ht,rfl⟩
    cases eq : ms with
    | nil => rw [eq] at hlen; simp at hlen; omega
    | cons x xs => rw [eq] at ha hd hb; exact (list_union_empty_maps x xs c ⟨ha,hd,hb⟩).symm
  · intro x hx
    rw [memRep hx]
    exact ⟨trivial,ht⟩
  · intro x hx
    rw [memRep hx]
    rfl

/- HOL4: !buckets hf idx k v.
      EVERY map_ok buckets /\
      buckets_ok buckets hf /\
      idx = hf k MOD LENGTH buckets ==>
        buckets_ok
          (LUPDATE (mlmap$insert (EL idx buckets) k v)
            idx buckets) hf -/
theorem buckets_ok_insert : ∀ (buckets : List (mlmap.map α β)) (hf : α → Nat) idx k v,
    EVERY map_ok buckets ∧ buckets_ok buckets hf ∧ idx = hf k % buckets.length →
    buckets_ok (LUPDATE (mlmap.insert (EL idx buckets) k v) idx buckets) hf := by
  rintro bs f idx k v ⟨hs,hb,hi⟩ j hj
  rw [luLen] at hj
  unfold bucket_ok
  rw [luLen,elUpd _ _ _ _ hj]
  split
  · rename_i he
    subst j
    intro a b h
    rw [lookup_insert _ _ _ _ (evIndex.mp hs idx hj)] at h
    split at h
    · rename_i e; subst a; exact hi.symm
    · exact hb idx hj _ _ h
  · exact hb j hj

/- HOL4: !buckets hf idx k v.
      EVERY map_ok buckets /\
      buckets_ok buckets hf /\
      idx = hf k MOD LENGTH buckets ==>
        buckets_ok
          (LUPDATE (mlmap$delete (EL idx buckets) k)
            idx buckets) hf -/
theorem buckets_ok_delete [Nonempty α] [Nonempty β] : ∀ (buckets : List (mlmap.map α β)) (hf : α → Nat) idx k (_v : γ),
    EVERY map_ok buckets ∧ buckets_ok buckets hf ∧ idx = hf k % buckets.length →
    buckets_ok (LUPDATE (mlmap.delete (EL idx buckets) k) idx buckets) hf := by
  rintro bs f idx k u ⟨hs,hb,hi⟩ j hj
  rw [luLen] at hj
  unfold bucket_ok
  rw [luLen,elUpd _ _ _ _ hj]
  split
  · rename_i he
    subst j
    intro a b h
    rw [lookup_delete _ _ _ (evIndex.mp hs idx hj)] at h
    split at h
    · contradiction
    · exact hb idx hj _ _ h
  · exact hb j hj

/- HOL4: !a b (mp:('a,'b) map) k v.
      mlmap$map_ok mp ==>
        to_fmap (mlmap$insert mp k v) <> FEMPTY -/
theorem insert_not_empty : ∀ (_a : γ) (_b : δ) (mp : mlmap.map α β) k v,
    map_ok mp → to_fmap (mlmap.insert mp k v) ≠ FEMPTY := by
  intro _ _ m k v h
  rw [(mlmap.insert_thm m k v h).2]
  intro he
  have e := congrArg (fun f => FLOOKUP f k) he
  simp [FLOOKUP,FUPDATE,FEMPTY] at e

/- HOL4: LIST_REL (MAP_TYPE a b) buckets vlv /\
      MAP_TYPE a b (mlmap$insert (EL idx buckets) k v) updMap /\
      EVERY map_ok buckets /\
      idx < LENGTH buckets  ==>
        LIST_REL (MAP_TYPE a b)
          (LUPDATE (mlmap$insert (EL idx buckets) k v) idx buckets)
            (LUPDATE updMap idx vlv) -/
theorem list_rel_insert (a : α → v → Prop) (b : β → v → Prop)
    (buckets : List (mlmap.map α β)) (vlv : List v) (idx : Nat) (updMap : v) (k : α) (v : β) :
    LIST_REL (MAP_TYPE a b) buckets vlv ∧ MAP_TYPE a b (mlmap.insert (EL idx buckets) k v) updMap ∧
    EVERY map_ok buckets ∧ idx < buckets.length →
    LIST_REL (MAP_TYPE a b) (LUPDATE (mlmap.insert (EL idx buckets) k v) idx buckets) (LUPDATE updMap idx vlv) := by
  exact fun h => relUpd h.1 h.2.1

/- HOL4: LIST_REL (MAP_TYPE a b) buckets vlv /\
    MAP_TYPE a b (mlmap$delete (EL idx buckets) k) updMap /\
    EVERY map_ok buckets /\
    idx < LENGTH buckets  ==>
      LIST_REL (MAP_TYPE a b)
        (LUPDATE (mlmap$delete (EL idx buckets) k) idx buckets)
          (LUPDATE updMap idx vlv) -/
theorem list_rel_delete [Nonempty α] [Nonempty β] (a : α → v → Prop) (b : β → v → Prop)
    (buckets : List (mlmap.map α β)) (vlv : List v) (idx : Nat) (updMap : v) (k : α) :
    LIST_REL (MAP_TYPE a b) buckets vlv ∧ MAP_TYPE a b (mlmap.delete (EL idx buckets) k) updMap ∧
    EVERY map_ok buckets ∧ idx < buckets.length →
    LIST_REL (MAP_TYPE a b) (LUPDATE (mlmap.delete (EL idx buckets) k) idx buckets) (LUPDATE updMap idx vlv) := by
  exact fun h => relUpd h.1 h.2.1

/- HOL4: !buckets idx k v.
      EVERY map_ok buckets /\
      idx < LENGTH buckets  ==>
        EVERY map_ok (LUPDATE (insert (EL idx buckets) k v) idx buckets) -/
theorem every_map_ok_insert : ∀ (buckets : List (mlmap.map α β)) idx k v,
    EVERY map_ok buckets ∧ idx < buckets.length →
    EVERY map_ok (LUPDATE (mlmap.insert (EL idx buckets) k v) idx buckets) := by
  rintro bs idx k v ⟨h,hi⟩
  exact evUpd h (mlmap.insert_thm _ k v (evIndex.mp h idx hi)).1

/- HOL4: !buckets idx k v.
      EVERY map_ok buckets /\
      idx < LENGTH buckets  ==>
        EVERY map_ok (LUPDATE (mlmap$delete (EL idx buckets) k) idx buckets) -/
theorem every_map_ok_delete [Nonempty α] [Nonempty β] : ∀ (buckets : List (mlmap.map α β)) idx k (_v : γ),
    EVERY map_ok buckets ∧ idx < buckets.length →
    EVERY map_ok (LUPDATE (mlmap.delete (EL idx buckets) k) idx buckets) := by
  rintro bs idx k u ⟨h,hi⟩
  exact evUpd h (mlmap.delete_thm _ k (evIndex.mp h idx hi)).1

/- HOL4: bs <> [] /\
   buckets_ok bs hf /\
   EVERY map_ok bs /\
   EVERY (\m. cmp_of m = cmp) bs ==>
    to_fmap (list_union bs) |+ (k,v) =
      to_fmap (list_union (LUPDATE (insert (EL (hf k MOD LENGTH bs) bs) k v)
                              (hf k MOD LENGTH bs) bs)) -/
theorem list_union_lupdate_insert (bs : List (mlmap.map α β)) (hf : α → Nat)
    (cmp : balanced_map.C α) (k : α) (v : β) :
    bs ≠ [] ∧ buckets_ok bs hf ∧ EVERY map_ok bs ∧ EVERY (fun m => cmp_of m = cmp) bs →
    FUPDATE (to_fmap (list_union bs)) (k, v) =
      to_fmap (list_union (LUPDATE (mlmap.insert (EL (hf k % bs.length) bs) k v) (hf k % bs.length) bs)) := by
  rintro ⟨hne,hb,ho,hc⟩
  let i := hf k % bs.length
  have hp : 0 < bs.length := by cases bs <;> simp_all
  have hi : i < bs.length := Nat.mod_lt _ hp
  let m := mlmap.insert (EL i bs) k v
  let ys := LUPDATE m i bs
  have hl : ys.length = bs.length := luLen _ _ _
  have hne' : ys ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  have ho' : EVERY map_ok ys := every_map_ok_insert bs i k v ⟨ho,hi⟩
  have hc' : EVERY (fun t => cmp_of t = cmp) ys := evUpd hc (evIndex.mp hc i hi)
  have hb' : buckets_ok ys hf := buckets_ok_insert bs hf i k v ⟨ho,hb,rfl⟩
  have ok (xs : List (mlmap.map α β)) (hne : xs ≠ []) (ha : EVERY map_ok xs)
      (he : EVERY (fun t => cmp_of t = cmp) xs) : map_ok (list_union xs) := by
    cases xs with
    | nil => contradiction
    | cons x t => exact list_union_map_ok cmp x t ⟨he,ha⟩
  apply (fmap_FLOOKUP_EQ _ _).mpr
  funext x
  let j := hf x % bs.length
  have hj : j < bs.length := Nat.mod_lt _ hp
  have e := lookup_list_union bs x j cmp hf ⟨hne,rfl,hb,ho,hc⟩
  rw [lookup_thm _ _ (ok bs hne ho hc)] at e
  have e' := lookup_list_union ys x j cmp hf ⟨hne',by rw [hl],hb',ho',hc'⟩
  rw [lookup_thm _ _ (ok ys hne' ho' hc')] at e'
  change FLOOKUP _ _ = FLOOKUP (to_fmap (list_union ys)) x
  rw [e']
  unfold ys
  rw [elUpd _ _ _ _ hj]
  change (if x = k then some v else FLOOKUP (to_fmap (list_union bs)) x) = _
  rw [e]
  by_cases he : j = i
  · rw [if_pos he,he]
    unfold m
    rw [lookup_insert _ _ _ _ (evIndex.mp ho i hi)]
    simp [COMPL,INSERT,EMPTY,eq_comm]
  · have hx : x ≠ k := fun h => he (by unfold i j; rw [h])
    simp [COMPL,INSERT,EMPTY,hx,he]

/- HOL4: bs <> [] /\
   buckets_ok bs hf /\
   EVERY map_ok bs /\
   EVERY (\m. cmp_of m = cmp) bs ==>
    to_fmap (list_union bs) \\ k =
      to_fmap (list_union (LUPDATE (mlmap$delete
                            (EL (hf k MOD LENGTH bs) bs) k)
                              (hf k MOD LENGTH bs) bs)) -/
theorem list_union_lupdate_delete [Nonempty α] [Nonempty β] (bs : List (mlmap.map α β)) (hf : α → Nat)
    (cmp : balanced_map.C α) (k : α) :
    bs ≠ [] ∧ buckets_ok bs hf ∧ EVERY map_ok bs ∧ EVERY (fun m => cmp_of m = cmp) bs →
    fdomsub (to_fmap (list_union bs)) k =
      to_fmap (list_union (LUPDATE (mlmap.delete (EL (hf k % bs.length) bs) k) (hf k % bs.length) bs)) := by
  rintro ⟨hne,hb,ho,hc⟩
  let i := hf k % bs.length
  have hp : 0 < bs.length := by cases bs <;> simp_all
  have hi : i < bs.length := Nat.mod_lt _ hp
  let m := mlmap.delete (EL i bs) k
  let ys := LUPDATE m i bs
  have hl : ys.length = bs.length := luLen _ _ _
  have hne' : ys ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  have ho' : EVERY map_ok ys := every_map_ok_delete bs i k () ⟨ho,hi⟩
  have hc' : EVERY (fun t => cmp_of t = cmp) ys := evUpd hc (evIndex.mp hc i hi)
  have hb' : buckets_ok ys hf := buckets_ok_delete bs hf i k () ⟨ho,hb,rfl⟩
  have ok (xs : List (mlmap.map α β)) (hne : xs ≠ []) (ha : EVERY map_ok xs)
      (he : EVERY (fun t => cmp_of t = cmp) xs) : map_ok (list_union xs) := by
    cases xs with
    | nil => contradiction
    | cons x t => exact list_union_map_ok cmp x t ⟨he,ha⟩
  apply (fmap_FLOOKUP_EQ _ _).mpr
  funext x
  let j := hf x % bs.length
  have hj : j < bs.length := Nat.mod_lt _ hp
  have e := lookup_list_union bs x j cmp hf ⟨hne,rfl,hb,ho,hc⟩
  rw [lookup_thm _ _ (ok bs hne ho hc)] at e
  have e' := lookup_list_union ys x j cmp hf ⟨hne',by rw [hl],hb',ho',hc'⟩
  rw [lookup_thm _ _ (ok ys hne' ho' hc')] at e'
  change FLOOKUP _ _ = FLOOKUP (to_fmap (list_union ys)) x
  rw [e']
  unfold ys
  rw [elUpd _ _ _ _ hj]
  change (if COMPL (INSERT k EMPTY) x then FLOOKUP (to_fmap (list_union bs)) x else none) = _
  rw [e]
  by_cases he : j = i
  · rw [if_pos he,he]
    unfold m
    rw [lookup_delete _ _ _ (evIndex.mp ho i hi)]
    simp [COMPL,INSERT,EMPTY,eq_comm]
  · have hx : x ≠ k := fun h => he (by unfold i j; rw [h])
    simp [COMPL,INSERT,EMPTY,hx,he]

/- HOL4: !buckets idx k v.
      EVERY (λt. cmp_of t = cmp) buckets /\
      idx < LENGTH buckets  ==>
        EVERY (λt. cmp_of t = cmp) (LUPDATE (insert (EL idx buckets) k v) idx buckets) -/
theorem every_cmp_of_insert (cmp : balanced_map.C α) :
    ∀ (buckets : List (mlmap.map α β)) idx k v,
      EVERY (fun t => cmp_of t = cmp) buckets ∧ idx < buckets.length →
      EVERY (fun t => cmp_of t = cmp) (LUPDATE (mlmap.insert (EL idx buckets) k v) idx buckets) := by
  rintro bs idx k v ⟨h,hi⟩
  exact evUpd h (evIndex.mp h idx hi)

/- HOL4: !buckets idx k v.
    EVERY (λt. cmp_of t = cmp) buckets /\
    idx < LENGTH buckets  ==>
    EVERY (λt. cmp_of t = cmp)
      (LUPDATE (mlmap$delete
        (EL idx buckets) k) idx buckets) -/
theorem every_cmp_of_delete [Nonempty α] [Nonempty β] (cmp : balanced_map.C α) :
    ∀ (buckets : List (mlmap.map α β)) idx k (_v : γ),
      EVERY (fun t => cmp_of t = cmp) buckets ∧ idx < buckets.length →
      EVERY (fun t => cmp_of t = cmp) (LUPDATE (mlmap.delete (EL idx buckets) k) idx buckets) := by
  rintro bs idx k u ⟨h,hi⟩
  exact evUpd h (evIndex.mp h idx hi)

/- HOL4: !a b hf cmp k kv v vv htv.
      a k kv /\
      b v vv  ==>
      app (p:'ffi ffi_proj) Hashtable_staticInsert_v [htv; kv; vv]
        (HASHTABLE a b hf cmp h htv)
        (POSTv uv. &(UNIT_TYPE () uv) * HASHTABLE a b hf cmp (h|+(k,v)) htv) -/
end HashtableProof

namespace Aux.M6PartD
open HOL cfHeapsBase mlstring semanticPrimitives set_sep MapProg std_prelude cfStore
open ml_translator hiding Eq And
open HashtableProof HashtableProg cf cfApp
variable {α β φ : Type} {p : ffi_proj φ} {e : sem_env v} {a : ast.exp}
    {A : α → v → Prop} {B : β → v → Prop} {hf : α → Nat} {c : balanced_map.C α}
    {h : fmap α β} {ht : v} {Q : res → hprop}

abbrev cells (u r arr : v) (n : Nat) (xs : List v) :=
  STAR (REF u (NUM_v n)) (STAR (REF r arr) (ARRAY arr xs))

theorem unpackHT (run : ∀ u r fv xs arr cv n, ht = Conv hashtable_con_stamp [u,r,fv,cv] →
    Arrow A NUM hf fv → Arrow A (Arrow A ORDERING_TYPE) c cv → TotOrd c →
    hashtable_inv A B hf c h xs → htriple_valid p a e (cells u r arr n xs) Q) :
    htriple_valid p a e (HASHTABLE A B hf c h ht) Q := by
  rintro s i k hs ⟨u,r,fv,xs,arr,cv,n,hj⟩
  obtain ⟨_,j,sp,⟨rfl,he,hf',hc,ho,hv⟩,hj⟩ := hj
  have := (SPLIT_emp1 _ _).mp sp
  subst j
  obtain ⟨l,m,sp,⟨z,hz⟩,hm⟩ := hj
  obtain ⟨hl,hn⟩ := stripPure hz
  obtain rfl : z = NUM_v n := hn
  exact run u r fv xs arr cv n he hf' hc ho hv s i k hs ⟨l,m,sp,hl,hm⟩

theorem packHT {u r arr fv cv : v} {xs : List v} {n : Nat} {i : heap}
    (he : ht = Conv hashtable_con_stamp [u,r,fv,cv])
    (hf' : Arrow A NUM hf fv) (hc : Arrow A (Arrow A ORDERING_TYPE) c cv)
    (ho : TotOrd c) (hv : hashtable_inv A B hf c h xs)
    (hi : cells u r arr n xs i) : HASHTABLE A B hf c h ht i := by
  obtain ⟨l,m,sp,hl,hm⟩ := hi
  exact ⟨u,r,fv,xs,arr,cv,n,pureStar ⟨he,hf',hc,ho,hv⟩ ⟨l,m,sp,⟨_,starPure hl rfl⟩,hm⟩⟩

theorem freshTable {cv u r arr : v} (B : β → v → Prop) {n len : Nat} {xs : List v}
    (hc : Arrow A (Arrow A ORDERING_TYPE) c cv) (ho : TotOrd c) (pos : 0 < len) (hf : α → Nat) :
    app p Hashtable_initBuckets_v [NUM_v len,cv] (cells u r arr n xs)
      (POSTv fun dst => SEP_EXISTS fun ys => STAR (set_sep.cond (hashtable_inv A B hf c FEMPTY ys))
        (STAR (REF u (NUM_v n)) (STAR (REF r arr) (ARRAY dst ys)))) := by
  have init := hashtable_initBuckets_spec p A B len (NUM_v len) c cv ⟨hc,rfl⟩
  refine app_wgframe _ _ _ _ _ (cells u r arr n xs) _ _ init (fun _ hi => withEmp hi) ?_
  rintro z i ⟨j,k,hs,hj,hk⟩
  cases z <;> try exact False.elim hj.2
  rename_i dst
  obtain ⟨mp,l,m,sp,⟨rfl,hm⟩,ha⟩ := hj
  have := (SPLIT_emp1 _ _).mp sp
  subst m
  have hv : hashtable_inv A B hf c FEMPTY (REPLICATE len mp) := by
    let ms := REPLICATE len (mlmap.empty c : mlmap.map α β)
    refine ⟨ms,?_,buckets_ok_empty len c hf ho,by rw [repLen]; omega,relRep len hm,?_,?_⟩
    · have hlen : ms.length = len := repLen _ _
      obtain ⟨ha,hb,hd⟩ := replicate_empty_map_thm len ms c ⟨ho,rfl⟩
      cases eq : ms with
      | nil => rw [eq] at hlen; simp at hlen; omega
      | cons x xs => rw [eq] at ha hd hb; exact (list_union_empty_maps x xs c ⟨ha,hd,hb⟩).symm
    · intro x hx
      rw [memRep hx]
      exact ⟨trivial,ho⟩
    · intro x hx
      rw [memRep hx]
      rfl
  have both : STAR (ARRAY dst (REPLICATE len mp))
      (STAR (STAR (REF u (NUM_v n)) (REF r arr)) (ARRAY arr xs)) i :=
    ⟨j,k,hs,ha,Aux.M5PartD.reassocStar.mpr hk⟩
  obtain ⟨q,g,hq,hh,hg⟩ := Aux.M5PartD.reassocStar.mpr both
  rw [swapStar] at hh
  exact ⟨q,g,hq,⟨_,pureStar hv (Aux.M5PartD.reassocStar.mp hh)⟩,ARRAY arr xs,hg⟩

theorem replaceTable (p : ffi_proj φ) (u r arr dst : v) (n : Nat) (ys : List v) :
    app p mlbasicsProg.assign_v [r,dst]
      (STAR (REF u (NUM_v n)) (STAR (REF r arr) (ARRAY dst ys)))
      (POSTv fun z => STAR (set_sep.cond (UNIT_TYPE () z)) (cells u r dst n ys)) :=
  frameLeft _ (frameCall _ (setLoc p r arr dst))

theorem readArrayRef (p : ffi_proj φ) (u r arr : v) (n : Nat) (xs : List v) :
    app p mlbasicsProg.deref_v [r] (cells u r arr n xs)
      (POSTv fun z => STAR (set_sep.cond (z = arr)) (cells u r arr n xs)) :=
  frameLeft _ (frameCall _ (readLoc p r arr))

theorem lengthCall (p : ffi_proj φ) (u r arr : v) (n : Nat) (xs : List v) :
    app p ArrayProg.Array_length_v [arr] (cells u r arr n xs)
      (POSTv fun z => STAR (set_sep.cond (NUM xs.length z)) (cells u r arr n xs)) :=
  frameLeft _ (frameLeft _ (ArrayProof.array_length_spec p xs arr))

theorem readCount (p : ffi_proj φ) (u r arr : v) (n : Nat) (xs : List v) :
    app p mlbasicsProg.deref_v [u] (cells u r arr n xs)
      (POSTv fun z => STAR (set_sep.cond (z = NUM_v n)) (cells u r arr n xs)) :=
  frameCall _ (readLoc p u (NUM_v n))

theorem setCount (p : ffi_proj φ) (u r arr : v) (n m : Nat) (xs : List v) :
    app p mlbasicsProg.assign_v [u,NUM_v m] (cells u r arr n xs)
      (POSTv fun z => STAR (set_sep.cond (UNIT_TYPE () z)) (cells u r arr m xs)) :=
  frameCall _ (setLoc p u (NUM_v n) (NUM_v m))

end Aux.M6PartD

namespace HashtableProof
open HOL cfHeapsBase mlstring semanticPrimitives set_sep MapProg std_prelude
open ml_translator hiding Eq And
open mlmap cfApp HashtableProg Aux.M6PartD cfStore
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

theorem hashtable_staticInsert_spec (p : ffi_proj φ) (h : fmap α β) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf cmp k kv v vv htv,
      a k kv ∧ b v vv →
      app p Hashtable_staticInsert_v [htv, kv, vv] (HASHTABLE a b hf cmp h htv)
        (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) (HASHTABLE a b hf cmp (FUPDATE h (k, v)) htv)) := by
  rintro A B hf c k kv v vv ht ⟨hk,hv'⟩
  haveI : Nonempty α := ⟨k⟩
  haveI : Nonempty β := ⟨v⟩
  unfold Hashtable_staticInsert_v
  apply recArg
  apply moreArg
  apply lastArg
  apply unpackHT
  intro u r fv xs arr cv n he ha hc ho hv
  subst ht
  refine tableMat (u := u) (r := r) (hf := fv) (cmp := cv)
    (bs := [(mlit "cmp",cv),(mlit "hf",fv),(mlit "bucketsRef",r),(mlit "usedRef",u)]) rfl rfl rfl ?_ ?_ ?_
  · simp [ast.pats_bindings,ast.pat_bindings,ALL_DISTINCT] <;> repeat' first | constructor | (intro h; cases h)
  · intro s; simp [pmatch_list,pmatch]
  refine stepLet (call1 (readArrayRef p u r arr n xs) rfl) ?_
  intro loc hloc
  subst loc
  refine stepLet (call1 (lengthCall p u r arr n xs) rfl) ?_
  intro len hl
  obtain rfl : len = NUM_v xs.length := hl
  refine stepLet (call1 (arrowOne p _ ha hk) rfl) ?_
  intro z hz
  obtain rfl : z = NUM_v (hf k) := hz
  have old := hv
  obtain ⟨ms,he,hb,hpos,hr,hms,hcmp⟩ := hv
  have eq := relLength hr
  have ne : ms ≠ [] := fun h => by rw [h] at eq; simp at eq; omega
  have hm := everyMem.mpr hms
  have hc' := everyMem.mpr hcmp
  let i := hf k % ms.length
  have hi : i < ms.length := Nat.mod_lt _ (by omega)
  have idx : i = hf k % xs.length := by unfold i; rw [eq]
  have call := modNat p (cells u r arr n xs) (hf k) xs.length hpos
  rw [← idx] at call
  refine stepLet (call2 call rfl) ?_
  intro ix hix
  subst ix
  have sub := ArrayProof.array_sub_spec p xs arr i (NUM_v i) ⟨rfl,by omega⟩
  refine stepLet (call2 (frameLeft _ (frameLeft _ sub)) rfl) ?_
  intro bucket hbucket
  subst bucket
  have rep := relAt hr hi
  refine stepLet (call3 (arrowThree p _ (mlmap_op_v_thms A B A).2.2.2.2 rep hk hv') rfl) ?_
  intro w hw
  have upd := ArrayProof.array_update_spec p xs arr i (NUM_v i) w ⟨rfl,by omega⟩
  refine stepLet (call3 (frameLeft _ (frameLeft _ upd)) rfl) ?_
  intro _ _
  have newInv : hashtable_inv A B hf c (FUPDATE h (k,v)) (LUPDATE w i xs) := by
    refine ⟨LUPDATE (mlmap.insert (EL i ms) k v) i ms,?_,
      buckets_ok_insert ms hf i k v ⟨hm,hb,rfl⟩,by rwa [luLen],
      list_rel_insert A B ms xs i w k v ⟨hr,hw,hm,hi⟩,
      everyMem.mp (every_map_ok_insert ms i k v ⟨hm,hi⟩),
      everyMem.mp (every_cmp_of_insert c ms i k v ⟨hc',hi⟩)⟩
    rw [he]
    exact list_union_lupdate_insert ms hf c k v ⟨ne,hb,hm,hc'⟩
  refine stepLet (call1 (nullMap p _ rep) rfl) ?_
  rintro _ rfl
  refine branch (P := mlmap.null (EL i ms)) rfl ?_ ?_
  · intro _
    refine stepLet (call1 (readCount p u r arr n (LUPDATE w i xs)) rfl) ?_
    rintro _ rfl
    refine stepLet (call2 (numInc p _ n) rfl) ?_
    rintro _ rfl
    refine call2 (weakenV (setCount p u r arr n (n+1) (LUPDATE w i xs)) ?_) rfl
    rintro z j ⟨l,m,sp,hz,hi⟩
    exact ⟨l,m,sp,hz,packHT rfl ha hc ho newInv hi⟩
  · exact fun _ => tupleVal (vs := []) rfl fun _ hi => pureStar rfl (packHT rfl ha hc ho newInv hi)

/- HOL4: ∀a b l start lv.
  LIST_TYPE (PAIR_TYPE a b) l lv /\
  (!n xv. n < LENGTH l ∧ (PAIR_TYPE a b) (EL n l) xv ==>
    app p fv [xv] (eff (start+n)) (POSTv v. &UNIT_TYPE () v * (eff (start+n+1))))
  ==>
  app (p:'ffi ffi_proj) List_app_v [fv; lv] (eff start)
    (POSTv v. &UNIT_TYPE () v * (eff (start + (LENGTH l)))) -/
theorem list_app_pairs_spec [Nonempty α] [Nonempty β] (p : ffi_proj φ) (fv : v) (eff : Nat → hprop) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) (l : List (α × β)) start lv,
      LIST_TYPE (PAIR_TYPE a b) l lv ∧
      (∀ n xv, n < l.length ∧ PAIR_TYPE a b (EL n l) xv →
        app p fv [xv] (eff (start + n))
          (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (eff (start + n + 1)))) →
      app p ListProg.List_app_v [fv, lv] (eff start)
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (eff (start + l.length))) := by
  rintro A B l start lv ⟨hl,hf⟩
  induction l generalizing start lv with
  | nil =>
    obtain rfl : lv = nilVal := hl
    unfold ListProg.List_app_v
    apply recArg
    apply lastArg
    refine matchNil rfl rfl rfl ?_
    exact tupleVal (vs := []) rfl fun _ hi => pureStar rfl hi
  | cons x xs ih =>
    obtain ⟨z,t,rfl,hz,ht⟩ := hl
    unfold ListProg.List_app_v
    apply recArg
    apply lastArg
    refine matchCons (x := z) (y := t) rfl rfl rfl (by intro h; cases h) ?_
    refine stepLet (call1 (hf 0 z ⟨Nat.zero_lt_succ _,hz⟩) rfl) ?_
    intro u _
    rw [List.length_cons,show start + (xs.length + 1) = start + 1 + xs.length by omega]
    refine call2 (ih (start+1) t ht ?_) rfl
    rintro n v ⟨hn,hv⟩
    rw [show start + 1 + n = start + (n+1) by omega]
    exact hf (n+1) v ⟨Nat.succ_lt_succ hn,hv⟩

/- HOL4: n < LENGTH l ==>
    fm|++ ((TAKE (n+1) l)) =
    (fm|++ (TAKE n l)) |+ EL n l -/
theorem fupdate_list_take_el [Nonempty α] [Nonempty β] (n : Nat) (l : List (α × β)) (fm : fmap α β) :
    n < l.length → FUPDATE_LIST fm (TAKE (n + 1) l) = FUPDATE (FUPDATE_LIST fm (TAKE n l)) (EL n l) := by
  intro h
  induction l generalizing fm n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n (FUPDATE fm x) (Nat.lt_of_succ_lt_succ h)

/- HOL4: !a b hf cmp  htv l lv.
      LIST_TYPE (PAIR_TYPE a b) l lv ==>
      app (p:'ffi ffi_proj) Hashtable_insertList_v [htv;lv]
        (HASHTABLE a b hf cmp h htv)
        [HOL4 proof text removed]
          HASHTABLE a b hf cmp (h|++l) htv) -/
theorem hashtable_insertList_spec (p : ffi_proj φ) (h : fmap α β) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf cmp htv l lv,
      LIST_TYPE (PAIR_TYPE a b) l lv →
      app p Hashtable_insertList_v [htv, lv] (HASHTABLE a b hf cmp h htv)
        (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) (HASHTABLE a b hf cmp (FUPDATE_LIST h l) htv)) := by
  intro A B hf cmp htv l lv hl
  unfold Hashtable_insertList_v
  apply recArg
  apply lastArg
  apply functionLet
  have run (f : v)
      (spec : ∀ k v kv vv, A k kv → B v vv → ∀ h',
        app p f [Conv none [kv,vv]] (HASHTABLE A B hf cmp h' htv)
          (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (HASHTABLE A B hf cmp (FUPDATE h' (k,v)) htv))) :
      app p ListProg.List_app_v [f,lv] (HASHTABLE A B hf cmp h htv)
        (POSTv fun u => STAR (set_sep.cond (UNIT_TYPE () u)) (HASHTABLE A B hf cmp (FUPDATE_LIST h l) htv)) := by
    induction l generalizing h lv with
    | nil =>
      obtain rfl : lv = nilVal := hl
      unfold ListProg.List_app_v
      apply recArg
      apply lastArg
      refine matchNil rfl rfl rfl ?_
      exact tupleVal (vs := []) rfl fun _ hi => pureStar rfl hi
    | cons x xs ih =>
      obtain ⟨z,t,rfl,⟨kv,vv,rfl,hk,hv⟩,ht⟩ := hl
      unfold ListProg.List_app_v
      apply recArg
      apply lastArg
      refine matchCons (x := Conv none [kv,vv]) (y := t) rfl rfl rfl (by intro h; cases h) ?_
      refine stepLet (call1 (spec _ _ _ _ hk hv h) rfl) ?_
      intro u _
      exact call2 (ih (FUPDATE h x) t ht) rfl
  refine call2 (run _ ?_) (by rfl)
  intro k v kv vv hk hv h'
  apply lastArg
  refine pairMat (x := kv) (y := vv) rfl (by intro h; cases h) ?_
  exact call3 (hashtable_staticInsert_spec p h' A B hf cmp k kv v vv htv ⟨hk,hv⟩) rfl

/- HOL4: !bs.
    bs <> [] ==>
     FOLDR mlmap$union (mlmap$empty cmp) bs = list_union bs -/
theorem foldr_list_union_eq (cmp : balanced_map.C α) : ∀ bs : List (mlmap.map α β),
    bs ≠ [] → FOLDR union (mlmap.empty cmp) bs = list_union bs := by
  intro bs
  induction bs with
  | nil => simp
  | cons x xs ih =>
    intro _
    cases xs with
    | nil =>
      cases x with
      | Map c t =>
        cases t <;> simp [FOLDR,list_union,mlmap.union,mlmap.empty,balanced_map.union,
          balanced_map.hedgeUnion,balanced_map.hedge]
    | cons y ys =>
      change union x (FOLDR union (mlmap.empty cmp) (y::ys)) = _
      rw [ih (by simp)]
      rfl

/- HOL4: !m.
    map_ok m ==>
      FEMPTY |++ mlmap$toAscList m = to_fmap m -/
theorem fupdate_list_fempty_toAsclist_eq_to_fmap : ∀ m : mlmap.map α β,
    map_ok m → FUPDATE_LIST FEMPTY (toAscList m) = to_fmap m := by
  intro m h
  have fold (xs : List (α × β)) (hm : ∀ p ∈ xs, (to_fmap m).look p.1 = some p.2)
      (f : fmap α β) (k : α) :
      (FUPDATE_LIST f xs).look k =
        if k ∈ xs.map Prod.fst then (to_fmap m).look k else f.look k := by
    induction xs generalizing f with
    | nil => simp [FUPDATE_LIST]
    | cons p xs ih =>
      change (FUPDATE_LIST (FUPDATE f p) xs).look k = _
      rw [ih (fun q hq => hm q (by simp [hq]))]
      by_cases hk : k = p.1
      · subst k
        simp [FUPDATE,hm p (by simp)]
      · simp [FUPDATE,hk]
  apply mapExt
  intro k
  rw [fold _ (fun p hp => MEM_toAscList _ _ _ ⟨h,hp⟩)]
  split
  · rfl
  · rename_i hn
    have he := (MAP_FST_toAscList _ h).2.2
    have he' : ¬ FDOM (to_fmap m) k := by rw [he]; exact hn
    simp [FDOM] at he'
    exact he'.symm

/- HOL4: !a b hf cmp h htv.
    app (p:'ffi ffi_proj) Hashtable_toAscList_v [htv]
      (HASHTABLE a b hf cmp h htv)
      (POSTv listv. SEP_EXISTS bsalist asclist.
        &(LIST_TYPE (PAIR_TYPE a b) bsalist listv /\
          (FEMPTY |++ bsalist = h))
        * HASHTABLE a b hf cmp h htv) -/
theorem hashtable_toAscList_spec [Nonempty γ] (p : ffi_proj φ) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf cmp h htv,
      app p Hashtable_toAscList_v [htv] (HASHTABLE a b hf cmp h htv)
        (POSTv fun listv => SEP_EXISTS fun bsalist => SEP_EXISTS fun (_asclist : γ) =>
          STAR (set_sep.cond (LIST_TYPE (PAIR_TYPE a b) bsalist listv ∧ FUPDATE_LIST FEMPTY bsalist = h))
            (HASHTABLE a b hf cmp h htv)) := by
  intro A B hf c h ht
  unfold Hashtable_toAscList_v
  apply recOne
  apply unpackHT
  intro u r fv xs arr cv n he ha hc ho hv
  subst ht
  refine tableMat (u := u) (r := r) (hf := fv) (cmp := cv)
    (bs := [(mlit "cmp",cv),(mlit "bucketsRef",r)]) rfl rfl rfl ?_ ?_ ?_
  · simp [ast.pats_bindings,ast.pat_bindings,ALL_DISTINCT] <;> repeat' first | constructor | (intro h; cases h)
  · intro s; simp [pmatch_list,pmatch]
  refine stepLet (call1 (readArrayRef p u r arr n xs) rfl) ?_
  intro loc hloc
  subst loc
  let mp := Conv (some (TypeStamp (mlit "Map") 10 0)) [cv,MapProg.empty_v]
  have hmp : MAP_TYPE A B (mlmap.empty c) mp := ⟨cv,MapProg.empty_v,rfl,hc,rfl⟩
  have init : app p MapProg.empty_1_v [cv] (cells u r arr n xs)
      (POSTv fun z => STAR (set_sep.cond (z = mp)) (cells u r arr n xs)) := by
    unfold MapProg.empty_1_v
    apply lastArg
    refine conVal (vs := [cv,MapProg.empty_v]) (st := TypeStamp (mlit "Map") 10 0) rfl rfl ?_
    exact fun _ hi => pureStar rfl hi
  refine stepLet (call1 init rfl) ?_
  intro z hz
  subst z
  have old := hv
  obtain ⟨ms,he,_,hpos,hr,hms,hcmp⟩ := hv
  have ne : ms ≠ [] := by
    have eq := relLength hr
    intro h
    rw [h] at eq
    simp at eq
    omega
  have ok : map_ok (list_union ms) := by
    cases ms with
    | nil => contradiction
    | cons x xs => exact list_union_map_ok c x xs ⟨everyMem.mpr hcmp,everyMem.mpr hms⟩
  have fold := ArrayProof.array_foldr_spec p mlmap.union MapProg.union_1_v (mlmap.empty c) mp
    ms arr xs (MAP_TYPE A B) (MAP_TYPE A B) ⟨mergeArrow A B,hr,hmp⟩
  rw [foldr_list_union_eq c ms ne] at fold
  refine stepLet (call3 (frameLeft _ (frameLeft _ fold)) rfl) ?_
  intro w hw
  refine call1 (weakenV (ascMap p (cells u r arr n xs) hw) ?_) rfl
  rintro z i ⟨_,j,sp,⟨rfl,hl⟩,hi⟩
  exact ⟨toAscList (list_union ms),Classical.choice inferInstance,_,j,sp,
    ⟨rfl,hl,(fupdate_list_fempty_toAsclist_eq_to_fmap _ ok).trans he.symm⟩,packHT rfl ha hc ho old hi⟩

/- HOL4: !a b hf cmp  htv.
      app (p:'ffi ffi_proj) Hashtable_doubleCapacity_v [htv]
        (HASHTABLE a b hf cmp h htv)
        [HOL4 proof text removed]
          HASHTABLE a b hf cmp h htv) -/
theorem hashtable_doubleCapacity_spec (p : ffi_proj φ) (h : fmap α β) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf cmp htv,
      app p Hashtable_doubleCapacity_v [htv] (HASHTABLE a b hf cmp h htv)
        (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) (HASHTABLE a b hf cmp h htv)) := by
  intro A B hf c ht
  have asc := hashtable_toAscList_spec (γ := Unit) p A B hf c h ht
  unfold Hashtable_doubleCapacity_v
  apply recOne
  apply unpackHT
  intro u r fv xs arr cv n he ha hc ho hv
  subst ht
  refine tableMat (u := u) (r := r) (hf := fv) (cmp := cv)
    (bs := [(mlit "cmp",cv),(mlit "bucketsRef",r),(mlit "usedRef",u)]) rfl rfl rfl ?_ ?_ ?_
  · simp [ast.pats_bindings,ast.pat_bindings,ALL_DISTINCT] <;> repeat' first | constructor | (intro h; cases h)
  · intro s; simp [pmatch_list,pmatch]
  refine stepLet (call1 (readArrayRef p u r arr n xs) rfl) ?_
  intro loc hloc
  subst loc
  refine stepLet (call1 (lengthCall p u r arr n xs) rfl) ?_
  intro z hz
  obtain rfl : z = NUM_v xs.length := hz
  refine stepLet (call2 (timesNat p _ xs.length 2) rfl) ?_
  rintro _ rfl
  refine preH (J := HASHTABLE A B hf c h (Conv hashtable_con_stamp [u,r,fv,cv]))
    (fun _ hi => packHT rfl ha hc ho hv hi) ?_
  obtain ⟨_,_,_,pos,_⟩ := hv
  refine bindVal (call1 asc rfl) ?_
  intro lv
  apply splitCase
  intro l
  apply splitCase
  intro _
  apply pureCase
  rintro ⟨hl,eq⟩
  let len := xs.length
  have hp : 0 < len := by unfold len; omega
  apply unpackHT
  intro u' r' fv' xs arr cv' n he _ _ _ _
  cases he
  refine stepLet (call2 (setCount p u r arr n 0 xs) rfl) ?_
  intro _ _
  refine bindVal (call2 (freshTable (p := p) (u := u) (r := r) (arr := arr)
    (n := 0) (xs := xs) (len := (len*2)) B hc ho (by omega) hf) rfl) ?_
  intro dst
  apply splitCase
  intro ys
  apply pureCase
  intro newInv
  refine stepLet (call2 (replaceTable p u r arr dst 0 ys) rfl) ?_
  intro _ _
  refine preH (J := HASHTABLE A B hf c FEMPTY (Conv hashtable_con_stamp [u,r,fv,cv]))
    (fun _ hi => packHT rfl ha hc ho newInv hi) ?_
  rw [← eq]
  exact call2 (hashtable_insertList_spec p FEMPTY A B hf c _ l lv hl) rfl

/- HOL4: !a b hf cmp  htv k v kv vv.
      a k kv /\ b v vv ==>
      app (p:'ffi ffi_proj) Hashtable_insert_v [htv;kv;vv]
        (HASHTABLE a b hf cmp h htv)
        [HOL4 proof text removed]
          HASHTABLE a b hf cmp (h|+(k,v)) htv) -/
theorem hashtable_insert_spec (p : ffi_proj φ) (h : fmap α β) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf cmp htv k v kv vv,
      a k kv ∧ b v vv →
      app p Hashtable_insert_v [htv, kv, vv] (HASHTABLE a b hf cmp h htv)
        (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) (HASHTABLE a b hf cmp (FUPDATE h (k, v)) htv)) := by
  rintro A B hf c ht k v kv vv ⟨hk,hv'⟩
  have ins := hashtable_staticInsert_spec p h A B hf c k kv v vv ht ⟨hk,hv'⟩
  have dbl := hashtable_doubleCapacity_spec p h A B hf c ht
  unfold Hashtable_insert_v
  apply recArg
  apply moreArg
  apply lastArg
  apply unpackHT
  intro u r fv xs arr cv n he ha hc ho hv
  subst ht
  refine tableMat (u := u) (r := r) (hf := fv) (cmp := cv)
    (bs := [(mlit "bucketsRef",r),(mlit "usedRef",u)]) rfl rfl rfl ?_ ?_ ?_
  · simp [ast.pats_bindings,ast.pat_bindings,ALL_DISTINCT] <;> repeat' first | constructor | (intro h; cases h)
  · intro s; simp [pmatch_list,pmatch]
  refine stepLet (call1 (readArrayRef p u r arr n xs) rfl) ?_
  intro loc hloc
  subst loc
  refine stepLet (call1 (lengthCall p u r arr n xs) rfl) ?_
  intro len hl
  obtain rfl : len = NUM_v xs.length := hl
  refine stepLet (call2 (timesNat p _ 3 xs.length) rfl) ?_
  rintro _ rfl
  refine stepLet (call1 (readCount p u r arr n xs) rfl) ?_
  rintro _ rfl
  refine stepLet (call2 (timesNat p _ 4 n) rfl) ?_
  rintro _ rfl
  refine stepLet (call2 (numLess p _ (4*n) (3*xs.length)) rfl) ?_
  rintro _ rfl
  refine preH (J := HASHTABLE A B hf c h (Conv hashtable_con_stamp [u,r,fv,cv]))
    (fun _ hi => packHT rfl ha hc ho hv hi) ?_
  refine branch (P := 4*n < 3*xs.length) rfl (fun _ => call3 ins rfl) ?_
  intro _
  refine stepLet (call1 dbl rfl) ?_
  exact fun _ _ => call3 ins rfl

/- HOL4: !a b hf cmp htv k kv.
      a k kv  ==>
      app (p:'ffi ffi_proj) Hashtable_lookup_v [htv;kv]
        (HASHTABLE a b hf cmp h htv)
        (POSTv v. &(OPTION_TYPE b (FLOOKUP h k) v) *
                    HASHTABLE a b hf cmp h htv) -/
theorem hashtable_lookup_spec (p : ffi_proj φ) (h : fmap α β) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf cmp htv k kv,
      a k kv →
      app p Hashtable_lookup_v [htv, kv] (HASHTABLE a b hf cmp h htv)
        (POSTv fun u => STAR (set_sep.cond (OPTION_TYPE b (FLOOKUP h k) u)) (HASHTABLE a b hf cmp h htv)) := by
  intro A B hf c ht k kv hk
  unfold Hashtable_lookup_v
  apply recArg
  apply lastArg
  apply unpackHT
  intro u r fv xs arr cv n he ha hc ho hv
  subst ht
  refine tableMat (u := u) (r := r) (hf := fv) (cmp := cv)
    (bs := [(mlit "cmp",cv),(mlit "hf",fv),(mlit "bucketsRef",r),(mlit "usedRef",u)]) rfl rfl rfl ?_ ?_ ?_
  · simp [ast.pats_bindings,ast.pat_bindings,ALL_DISTINCT] <;> repeat' first | constructor | (intro h; cases h)
  · intro s; simp [pmatch_list,pmatch]
  refine stepLet (call1 (readArrayRef p u r arr n xs) rfl) ?_
  intro loc hloc
  subst loc
  refine stepLet (call1 (lengthCall p u r arr n xs) rfl) ?_
  intro len hl
  obtain rfl : len = NUM_v xs.length := hl
  refine stepLet (call1 (arrowOne p _ ha hk) rfl) ?_
  intro z hz
  obtain rfl : z = NUM_v (hf k) := hz
  have old := hv
  obtain ⟨ms,he,hb,hpos,hr,hms,hcmp⟩ := hv
  have eq := relLength hr
  have ne : ms ≠ [] := fun h => by rw [h] at eq; simp at eq; omega
  have hm := everyMem.mpr hms
  have hc' := everyMem.mpr hcmp
  let i := hf k % ms.length
  have hi : i < ms.length := Nat.mod_lt _ (by omega)
  have idx : i = hf k % xs.length := by unfold i; rw [eq]
  have call := modNat p (cells u r arr n xs) (hf k) xs.length hpos
  rw [← idx] at call
  refine stepLet (call2 call rfl) ?_
  intro ix hix
  subst ix
  have sub := ArrayProof.array_sub_spec p xs arr i (NUM_v i) ⟨rfl,by omega⟩
  refine stepLet (call2 (frameLeft _ (frameLeft _ sub)) rfl) ?_
  intro bucket hbucket
  subst bucket
  have rep := relAt hr hi
  have ok : map_ok (list_union ms) := by
    cases ms with
    | nil => contradiction
    | cons x xs => exact list_union_map_ok c x xs ⟨hc',hm⟩
  have hlook : FLOOKUP h k = mlmap.lookup (EL i ms) k := by
    rw [he,← lookup_thm _ k ok]
    exact lookup_list_union ms k i c hf ⟨ne,rfl,hb,hm,hc'⟩
  rw [hlook]
  refine call2 (weakenV (mapRead p _ rep hk) ?_) rfl
  rintro z j ⟨l,m,sp,hz,hi⟩
  exact ⟨l,m,sp,hz,packHT rfl ha hc ho old hi⟩

/- HOL4: !a b hf cmp k kv htv.
      a k kv ==>
      app (p:'ffi ffi_proj) Hashtable_delete_v [htv; kv]
        (HASHTABLE a b hf cmp h htv)
        (POSTv uv. &(UNIT_TYPE () uv) * HASHTABLE a b hf cmp (h \\ k) htv) -/
theorem hashtable_delete_spec (p : ffi_proj φ) (h : fmap α β) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf cmp k kv htv,
      a k kv →
      app p Hashtable_delete_v [htv, kv] (HASHTABLE a b hf cmp h htv)
        (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) (HASHTABLE a b hf cmp (fdomsub h k) htv)) := by
  intro A B hf c k kv ht hk
  haveI : Nonempty α := ⟨k⟩
  unfold Hashtable_delete_v
  apply recArg
  apply lastArg
  apply unpackHT
  intro u r fv xs arr cv n he ha hc ho hv
  subst ht
  refine tableMat (u := u) (r := r) (hf := fv) (cmp := cv)
    (bs := [(mlit "hf",fv),(mlit "bucketsRef",r),(mlit "usedRef",u)]) rfl rfl rfl ?_ ?_ ?_
  · simp [ast.pats_bindings,ast.pat_bindings,ALL_DISTINCT] <;> repeat' first | constructor | (intro h; cases h)
  · intro s; simp [pmatch_list,pmatch]
  refine stepLet (call1 (readArrayRef p u r arr n xs) rfl) ?_
  intro loc hloc
  subst loc
  refine stepLet (call1 (lengthCall p u r arr n xs) rfl) ?_
  intro len hl
  obtain rfl : len = NUM_v xs.length := hl
  refine stepLet (call1 (arrowOne p _ ha hk) rfl) ?_
  intro z hz
  obtain rfl : z = NUM_v (hf k) := hz
  have old := hv
  obtain ⟨ms,he,hb,hpos,hr,hms,hcmp⟩ := hv
  have eq := relLength hr
  have ne : ms ≠ [] := fun h => by rw [h] at eq; simp at eq; omega
  have hm := everyMem.mpr hms
  have hc' := everyMem.mpr hcmp
  let i := hf k % ms.length
  have hi : i < ms.length := Nat.mod_lt _ (by omega)
  have idx : i = hf k % xs.length := by unfold i; rw [eq]
  have call := modNat p (cells u r arr n xs) (hf k) xs.length hpos
  rw [← idx] at call
  refine stepLet (call2 call rfl) ?_
  intro ix hix
  subst ix
  have sub := ArrayProof.array_sub_spec p xs arr i (NUM_v i) ⟨rfl,by omega⟩
  refine stepLet (call2 (frameLeft _ (frameLeft _ sub)) rfl) ?_
  intro bucket hbucket
  subst bucket
  have rep := relAt hr hi
  refine stepLet (call2 (mapCut p _ rep hk) rfl) ?_
  intro w hw
  have upd := ArrayProof.array_update_spec p xs arr i (NUM_v i) w ⟨rfl,by omega⟩
  refine stepLet (call3 (frameLeft _ (frameLeft _ upd)) rfl) ?_
  intro _ _
  have newInv : hashtable_inv A B hf c (fdomsub h k) (LUPDATE w i xs) := by
    by_cases hβ : Nonempty β
    · rw [cut,dif_pos hβ] at hw
      refine ⟨LUPDATE (mlmap.delete (EL i ms) k) i ms,?_,
        buckets_ok_delete ms hf i k () ⟨hm,hb,rfl⟩,by rwa [luLen],
        list_rel_delete A B ms xs i w k ⟨hr,hw,hm,hi⟩,
        everyMem.mp (every_map_ok_delete ms i k () ⟨hm,hi⟩),
        everyMem.mp (every_cmp_of_delete c ms i k () ⟨hc',hi⟩)⟩
      rw [he]
      exact list_union_lupdate_delete ms hf c k ⟨ne,hb,hm,hc'⟩
    · rw [cut,dif_neg hβ] at hw
      have hu := relUpd (i := i) hr hw
      rw [unchanged] at hu
      rw [removeEmpty k hβ]
      exact ⟨ms,he,hb,by rwa [luLen],hu,hms,hcmp⟩
  let P := mlmap.null (EL i ms)
  let R := mlmap.null (cut (EL i ms) k)
  refine stepLet (call1 (nullMap p _ rep) rfl) ?_
  rintro _ rfl
  refine stepLet (call1 (negateCall p _ P) rfl) ?_
  rintro _ rfl
  refine stepLet (andCall (¬ P) R rfl (call1 (nullMap p _ hw) rfl)) ?_
  rintro _ rfl
  refine stepLet (andCall (¬ P ∧ R) (0 < n) rfl ?_) ?_
  · refine stepLet (call1 (readCount p u r arr n (LUPDATE w i xs)) rfl) ?_
    rintro _ rfl
    exact call2 (numLess p _ 0 n) rfl
  rintro _ rfl
  refine branch (P := (¬ P ∧ R) ∧ 0 < n) rfl ?_ ?_
  · intro hit
    cases n with
    | zero => exact (Nat.lt_irrefl _ hit.2).elim
    | succ n =>
      refine stepLet (call1 (readCount p u r arr (n+1) (LUPDATE w i xs)) rfl) ?_
      rintro _ rfl
      refine stepLet (call2 (numDec p _ n) rfl) ?_
      rintro _ rfl
      refine call2 (weakenV (setCount p u r arr (n+1) n (LUPDATE w i xs)) ?_) rfl
      rintro z j ⟨l,m,sp,hz,hi⟩
      exact ⟨l,m,sp,hz,packHT rfl ha hc ho newInv hi⟩
  · exact fun _ => tupleVal (vs := []) rfl fun _ hi => pureStar rfl (packHT rfl ha hc ho newInv hi)

/- HOL4: !a b hf cmp htv.
      app (p:'ffi ffi_proj) Hashtable_clear_v [htv]
        (HASHTABLE a b hf cmp h htv)
        (POSTv uv. &(UNIT_TYPE () uv) * HASHTABLE a b hf cmp FEMPTY htv) -/
theorem hashtable_clear_spec (p : ffi_proj φ) (h : fmap α β) :
    ∀ (a : α → v → Prop) (b : β → v → Prop) hf cmp htv,
      app p Hashtable_clear_v [htv] (HASHTABLE a b hf cmp h htv)
        (POSTv fun uv => STAR (set_sep.cond (UNIT_TYPE () uv)) (HASHTABLE a b hf cmp FEMPTY htv)) := by
  intro A B hf c ht
  unfold Hashtable_clear_v
  apply recOne
  apply unpackHT
  intro u r fv xs arr cv n he ha hc ho hv
  subst ht
  refine tableMat (u := u) (r := r) (hf := fv) (cmp := cv)
    (bs := [(mlit "cmp",cv),(mlit "bucketsRef",r),(mlit "usedRef",u)]) rfl rfl rfl ?_ ?_ ?_
  · simp [ast.pats_bindings,ast.pat_bindings,ALL_DISTINCT] <;> repeat' first | constructor | (intro h; cases h)
  · intro s; simp [pmatch_list,pmatch]
  refine stepLet (call1 (readArrayRef p u r arr n xs) rfl) ?_
  intro loc hloc
  subst loc
  refine stepLet (call1 (lengthCall p u r arr n xs) rfl) ?_
  intro z hz
  obtain rfl : z = NUM_v xs.length := hz
  obtain ⟨_,_,_,pos,_⟩ := hv
  refine bindVal (call2 (freshTable (p := p) (u := u) (r := r) (arr := arr)
    (n := n) (xs := xs) (len := xs.length) B hc ho (by omega) hf) rfl) ?_
  intro dst
  apply splitCase
  intro ys
  apply pureCase
  intro newInv
  refine stepLet (call2 (replaceTable p u r arr dst n ys) rfl) ?_
  intro _ _
  refine stepLet (call1 (readCount p u r dst n ys) rfl) ?_
  rintro _ rfl
  refine stepLet (call2 (timesNat p _ n 0) rfl) ?_
  rintro _ rfl
  refine call2 (weakenV (setCount p u r dst n (n*0) ys) ?_) rfl
  rintro z i ⟨_,j,sp,hj,hk⟩
  exact ⟨_,_,sp,hj,packHT rfl ha hc ho newInv hk⟩

end HashtableProof
