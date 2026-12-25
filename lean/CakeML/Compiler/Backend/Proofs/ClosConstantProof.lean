import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.Semantics.ClosSem

open Classical
noncomputable section
namespace clos_constantProof
end clos_constantProof
namespace Aux.M10PartC
open HOL closLang

open sptree
theorem lookupInsert {α : Type} (i j : Nat) (a : α) (s : spt α) :
    lookup j (insert i a s) = if i = j then some a else lookup j s := by
  have parity (n : Nat) : EVEN n ↔ n % 2 = 0 := by
    induction n with
    | zero => simp [EVEN]
    | succ n ih => rw [EVEN,ih]; omega
  induction i using Nat.strongRecOn generalizing s j with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      cases s <;> by_cases hj : j = 0 <;> simp [sptree.insert, lookup, hj, eq_comm]
    have step := ih ((i-1)/2) (by omega) ((j-1)/2)
    cases s <;> rw [sptree.insert] <;> simp only [hi, if_false] <;>
      split <;> simp only [lookup] <;>
      (repeat' first | rfl | rw [step] | split) <;> simp only [parity, lookup] at * <;> try omega

theorem constInd {P : const → Prop} {Q : List const → Prop}
    (hc : ∀ t cs, Q cs → P (.ConstCons t cs))
    (hi : ∀ i, P (.ConstInt i)) (hs : ∀ s, P (.ConstStr s)) (hw : ∀ w, P (.ConstWord64 w))
    (hn : Q []) (hp : ∀ x xs, P x → Q xs → Q (x::xs)) :
    (∀ x, P x) ∧ ∀ xs, Q xs := by
  have h : ∀ x, P x := const.rec (motive_1 := P) (motive_2 := Q) hc hi hs hw hn hp
  exact ⟨h,fun xs => List.rec hn (fun x xs ih => hp x xs (h x) ih) xs⟩

theorem elSuffix {α : Type} [Nonempty α] (xs ys : List α) (i : Nat) (h : i < xs.length) :
    EL i (xs ++ ys) = EL i xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n (by simpa using h)

theorem elAfter {α : Type} [Nonempty α] (xs : List α) (x : α) (ys : List α) :
    EL xs.length (xs ++ x::ys) = x := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem partMem {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp [EVERY, *]

end Aux.M10PartC
namespace clos_constantProof
open Aux.M10PartC
open HOL closLang closSem
set_option maxHeartbeats 4000000

/- HOL4: Definition make_part_def:
  make_part n p aux =
    case ALOOKUP aux p of
    | SOME k => (n,k,aux)
    | NONE => (n+1n,n,(p,n)::aux) -/
def make_part {α : Type} (n : Nat) (p : α) (a : List (α × Nat)) :=
  match ALOOKUP a p with
  | some k => (n,k,a)
  | none => (n+1,n,(p,n)::a)

abbrev Aux.Table := List (const_part × Nat)
mutual
/- HOL4: Definition parts_def:
  parts (ConstInt i) n aux = make_part n (Int i) aux ∧
  parts (ConstStr s) n aux = make_part n (Str s) aux ∧
  parts (ConstWord64 w) n aux = make_part n (W64 w) aux ∧
  parts (ConstCons t cs) n aux =
    (let (n, rs, aux) = parts_list cs n aux in
       make_part n (Con t rs) aux) ∧
  parts_list [] n aux = (n,[],aux) ∧
  parts_list (c::cs) n aux =
    let (n,r,aux) = parts c n aux in
    let (n,rs,aux) = parts_list cs n aux in
      (n,r::rs,aux) -/
def parts : const → Nat → Aux.Table → Nat × Nat × Aux.Table
  | .ConstInt i,n,a => make_part n (.Int i) a
  | .ConstStr s,n,a => make_part n (.Str s) a
  | .ConstWord64 w,n,a => make_part n (.W64 w) a
  | .ConstCons t cs,n,a =>
    let (n,rs,a) := parts_list cs n a
    make_part n (.Con t rs) a
/- HOL4: parts_list [] n aux = (n,[],aux) -/
def parts_list : List const → Nat → Aux.Table → Nat × List Nat × Aux.Table
  | [],n,a => (n,[],a)
  | c::cs,n,a =>
    let (n,r,a) := parts c n a
    let (n,rs,a) := parts_list cs n a
    (n,r::rs,a)
end
/- HOL4: Definition to_parts_def:
  to_parts (ConstInt i) = [Int i] ∧
  to_parts (ConstStr s) = [Str s] ∧
  to_parts (ConstWord64 w) = [W64 w] ∧
  to_parts (ConstCons t cs) =
    let (n, rs, aux) = parts_list cs 0 [] in
      REVERSE ((Con t rs)::MAP FST aux) -/
def to_parts : const → List const_part
  | .ConstInt i => [.Int i]
  | .ConstStr s => [.Str s]
  | .ConstWord64 w => [.W64 w]
  | .ConstCons t cs =>
    let (_,rs,a) := parts_list cs 0 []
    (Con t rs :: a.map Prod.fst).reverse
/- HOL4: Definition build_part_def:
  build_part mem (Int i) = ConstInt i ∧
  build_part mem (Str s) = ConstStr s ∧
  build_part mem (W64 w) = ConstWord64 w ∧
  build_part mem (Con t ns) = ConstCons t (MAP mem ns) -/
def build_part (m : Nat → const) : const_part → const
  | .Int i => .ConstInt i
  | .Str s => .ConstStr s
  | .W64 w => .ConstWord64 w
  | .Con t ns => .ConstCons t (ns.map m)
/- HOL4: Definition build_def:
  build mem i [] = mem (i-1) ∧
  build mem i (p::rest) = build ((i =+ build_part mem p) mem) (i+1) rest -/
def build (m : Nat → const) (i : Nat) : List const_part → const
  | [] => m (i-1)
  | p::ps => build (UPDATE i (build_part m p) m) (i+1) ps
/- HOL4: Definition build_const_def:
  build_const xs = build (λx. ConstInt 0) 0 xs -/
def build_const := build (fun _ => ConstInt 0) 0
/- HOL4: Definition build_map_def:
  build_map mem i [] = mem ∧
  build_map mem i (p::rest) = build_map ((i =+ build_part mem p) mem) (i+1) rest -/
def build_map (m : Nat → const) (i : Nat) : List const_part → Nat → const
  | [] => m
  | p::ps => build_map (UPDATE i (build_part m p) m) (i+1) ps
/- HOL4: Definition conses_ok_def:
  conses_ok aux ⇔
    (∀n. n < LENGTH aux ⇒ ∃p. EL n (REVERSE aux) = (p,n)) ∧
    ∀n rs m r. MEM (Con n rs, r) aux ∧ MEM m rs ⇒ m < r -/
def conses_ok (a : Aux.Table) :=
  (∀ n, n < a.length → ∃ p, EL n a.reverse = (p,n)) ∧
  ∀ n rs m r, (Con n rs,r) ∈ a ∧ m ∈ rs → m < r
/- HOL4: Definition update_tag_def:
  update_tag (Con t ns) = Con (clos_tag_shift t) ns ∧
  update_tag x = x -/
def update_tag : const_part → const_part
  | .Con t ns => .Con (backend_common.clos_tag_shift t) ns
  | x => x
/- HOL4: Definition good_hash_table_def:
  good_hash_table m aux =
    ∀k v. ALOOKUP aux k = SOME v ⇔
          ∃bucket. lookup (part_hash (update_tag k)) m = SOME bucket ∧
                   ALOOKUP bucket (update_tag k) = SOME v -/
def good_hash_table {α : Type} (m : spt (List (const_part × α))) (a : List (const_part × α)) :=
  ∀ k x, ALOOKUP a k = some x ↔ ∃ b, sptree.lookup (clos_to_bvl.part_hash (update_tag k)) m = some b ∧
    ALOOKUP b (update_tag k) = some x
/- HOL4: Definition build_part'_def:
  build_part' mem (Int i) = Number i ∧
  build_part' mem (Str s) = ByteVector (MAP (n2w ∘ ORD) (mlstring$explode s)) ∧
  build_part' mem (W64 w) = Word64 w ∧
  build_part' mem (Con t ns) = Block t (MAP mem ns) -/
def build_part' (m : Nat → v) : const_part → v
  | .Int i => .Number i
  | .Str s => .ByteVector ((mlstring.explode s).map (n2w ∘ ORD))
  | .W64 w => .Word64 w
  | .Con t ns => .Block t (ns.map m)
/- HOL4: Definition build'_def:
  build' mem i [] = mem (i - 1) ∧
  build' mem i (p::rest) = build' ((i =+ build_part' mem p) mem) (i + 1n) rest -/
def build' (m : Nat → v) (i : Nat) : List const_part → v
  | [] => m (i-1)
  | p::ps => build' (UPDATE i (build_part' m p) m) (i+1) ps
/- HOL4: Definition build_const'_def:
  build_const' xs = build' (λx. Number 0) 0 xs -/
def build_const' := build' (fun _ => Number 0) 0

open clos_to_bvl (add_part add_parts add_parts_list compile_const)

/- HOL4: ∀mem i xs y.
    build mem i (xs ++ [y]) =
      build (build_map mem i xs) (i + LENGTH xs) [y] -/
theorem build_mem_thm :
    ∀ mem i xs y, build mem i (xs ++ [y]) = build (build_map mem i xs) (i + List.length xs) [y] := by
  intro m i xs y
  induction xs generalizing m i with
  | nil => rfl
  | cons p xs ih =>
    rw [List.cons_append, build, build_map, ih, List.length_cons]
    rw [show i+1+xs.length = i+(xs.length+1) by omega]

/- HOL4: (∀c n aux m r res.
     parts c n aux = (m,r,res) ⇒ ∃a. res = a ++ aux) ∧
  (∀cs n aux m rs res.
     parts_list cs n aux = (m,rs,res) ⇒ ∃a. res = a ++ aux) -/
theorem parts_acc :
    (∀ c n aux m r res, parts c n aux = (m,r,res) → ∃ a, res = a ++ aux) ∧
      ∀ cs n aux m rs res, parts_list cs n aux = (m,rs,res) → ∃ a, res = a ++ aux := by
  apply constInd
  · intro t cs ih n a m r res h
    rw [parts] at h
    cases e : parts_list cs n a with
    | mk k p =>
      obtain ⟨rs,b⟩ := p
      obtain ⟨l,rfl⟩ := ih _ _ _ _ _ e
      simp only [e] at h
      unfold make_part at h
      split at h <;> cases h
      · exact ⟨l,rfl⟩
      · exact ⟨_::l,rfl⟩
  · intro i n a m r res h
    rw [parts,make_part] at h
    split at h <;> cases h <;> first | exact ⟨[],rfl⟩ | exact ⟨[_],rfl⟩
  · intro s n a m r res h
    rw [parts,make_part] at h
    split at h <;> cases h <;> first | exact ⟨[],rfl⟩ | exact ⟨[_],rfl⟩
  · intro w n a m r res h
    rw [parts,make_part] at h
    split at h <;> cases h <;> first | exact ⟨[],rfl⟩ | exact ⟨[_],rfl⟩
  · intro n a m rs res h
    rw [parts_list] at h; cases h; exact ⟨[],rfl⟩
  · intro c cs i j n a m rs res h
    rw [parts_list] at h
    obtain ⟨k,r,b,e⟩ : ∃ k r b, parts c n a = (k,r,b) := ⟨_,_,_,rfl⟩
    obtain ⟨l,ss,d,f⟩ : ∃ l ss d, parts_list cs k b = (l,ss,d) := ⟨_,_,_,rfl⟩
    simp only [e,f] at h
    cases h
    obtain ⟨u,rfl⟩ := j _ _ _ _ _ f
    obtain ⟨v,rfl⟩ := i _ _ _ _ _ e
    exact ⟨u++v,(List.append_assoc ..).symm⟩

/- HOL4: (∀n rs. x = Con n rs ⇒ EVERY (λm. m < LENGTH aux) rs) ⇒
  conses_ok aux ⇒ conses_ok ((x,LENGTH aux)::aux) -/
theorem IMP_conses_ok_CONS :
    ∀ x aux, (∀ n rs, x = Con n rs → EVERY (fun m => m < List.length aux) rs) → conses_ok aux → conses_ok ((x,List.length aux)::aux) := by
  intro x a h ha
  constructor
  · intro n hn
    rw [List.reverse_cons]
    simp only [List.length_cons] at hn
    by_cases k : n < a.length
    · rw [elSuffix _ _ _ (by simpa using k)]
      exact ha.1 n k
    · subst_vars
      have e : n = a.reverse.length := by simp; omega
      rw [e,elAfter]
      exact ⟨x,by simp⟩
  · rintro t rs m r ⟨hr,hm⟩
    rcases List.mem_cons.mp hr with he|he
    · cases he; exact (partMem _ _).mp (h _ _ rfl) m hm
    · exact ha.2 _ _ _ _ ⟨he,hm⟩

/- HOL4: ∀xs ys m n.
    build_map m n (xs ++ ys) =
    build_map (build_map m n xs) (n + LENGTH xs) ys -/
theorem build_map_APPEND :
    ∀ xs ys m n, build_map m n (xs ++ ys) = build_map (build_map m n xs) (n + List.length xs) ys := by
  intro xs ys m i
  induction xs generalizing m i with
  | nil => rfl
  | cons p xs ih =>
    rw [List.cons_append, build_map, build_map, ih, List.length_cons]
    rw [show i+1+xs.length = i+(xs.length+1) by omega]

/- HOL4: ∀l rs. LIST_REL (λc r. f r = c) l rs ⇔ l = MAP f rs -/
theorem LIST_REL_eq {α β : Type} (f : α → β) :
    ∀ l rs, LIST_REL (fun c r => f r = c) l rs ↔ l = List.map f rs := by
  intro l rs
  induction l generalizing rs with
  | nil => cases rs <;> simp [LIST_REL]
  | cons x xs ih => cases rs <;> simp [LIST_REL,ih] <;> simp [eq_comm]

/- HOL4: ∀xs m n k. k < n ⇒ build_map m n xs k = m k -/
theorem build_map_ignore :
    ∀ xs m n k, k < n → build_map m n xs k = m k := by
  intro xs m n k h
  induction xs generalizing n m with
  | nil => rfl
  | cons x xs ih =>
    rw [build_map, ih _ _ (by omega)]
    exact if_neg (by omega)

/- HOL4: ALOOKUP aux x = SOME r ∧ conses_ok aux ⇒
  ∃xs:(const_part # num) list ys:(const_part # num) list.
    MAP FST (REVERSE aux) = MAP FST (REVERSE xs) ++ [x] ++ MAP FST (REVERSE ys) ∧
    LENGTH xs = r ∧ r < LENGTH aux ∧
    (∀t ys y. x = Con t ys ∧ MEM y ys ⇒ y < r) -/
theorem ALOOKUP_conses_ok_IMP :
    ∀ aux x r, ALOOKUP aux x = some r ∧ conses_ok aux →
      ∃ xs ys : List (const_part × Nat),
      List.map Prod.fst (List.reverse aux) = List.map Prod.fst (List.reverse xs) ++ [x] ++ List.map Prod.fst (List.reverse ys) ∧ List.length xs = r ∧ r < List.length aux ∧
      ∀ t ys y, x = Con t ys ∧ MEM y ys → y < r := by
  rintro a x r ⟨h,hc⟩
  have hm : (x,r) ∈ a := by
    clear hc
    induction a with
    | nil => cases h
    | cons p a ih =>
      cases p
      rw [ALOOKUP] at h
      split at h
      · subst_vars; cases h; simp
      · exact List.mem_cons_of_mem _ (ih h)
  obtain ⟨xs,ys,e⟩ := List.append_of_mem (List.mem_reverse.mpr hm)
  have lt : xs.length < a.length := by
    have := congrArg List.length e
    simp at this; omega
  obtain ⟨p,hp⟩ := hc.1 _ lt
  rw [e,elAfter] at hp
  cases hp
  refine ⟨xs.reverse,ys.reverse,by simp [e], by simp,lt,?_⟩
  rintro t rs m ⟨rfl,hmem⟩
  exact hc.2 _ _ _ _ ⟨hm,hmem⟩

/- HOL4: make_part n p aux = (m,r,res) ∧
  ALL_DISTINCT (MAP SND aux) ∧ conses_ok aux ∧ n = LENGTH aux ∧
  EVERY (λ(p,k). k < n) aux ∧
  (∀t ns. p = Con t ns ⇒ EVERY (λk. k < n) ns) ⇒
  build_map (λx. ConstInt 0) 0 (MAP FST (REVERSE res)) r =
    build_part (build_map (λx. ConstInt 0) 0 (MAP FST (REVERSE aux))) p ∧
  n ≤ m ∧ r < m ∧ ALL_DISTINCT (MAP SND res) ∧ conses_ok res ∧
  m = LENGTH res ∧ EVERY (λ(p,k). k < m) res -/
theorem make_part_thm :
    ∀ n p aux m r res, make_part n p aux = (m,r,res) ∧ ALL_DISTINCT (List.map Prod.snd aux) ∧ conses_ok aux ∧ n = List.length aux ∧
      EVERY (fun (p,k) => k < n) aux ∧ (∀ t ns, p = Con t ns → EVERY (fun k => k < n) ns) →
      build_map (fun x => ConstInt 0) 0 (List.map Prod.fst (List.reverse res)) r =
      build_part (build_map (fun x => ConstInt 0) 0 (List.map Prod.fst (List.reverse aux))) p ∧ n ≤ m ∧ r < m ∧ ALL_DISTINCT (List.map Prod.snd res) ∧
      conses_ok res ∧ m = List.length res ∧ EVERY (fun (p,k) => k < m) res := by
  rintro n p a m r res ⟨h,hd,hc,rfl,he,hp⟩
  unfold make_part at h
  split at h
  · rename_i k hk
    cases h
    obtain ⟨xs,ys,eq,len,lt,ok⟩ := ALOOKUP_conses_ok_IMP a p r ⟨hk,hc⟩
    refine ⟨?_,Nat.le_refl _,lt,hd,hc,rfl,he⟩
    rw [eq,build_map_APPEND,build_map_APPEND]
    simp only [List.length_append,List.length_map,List.length_reverse,len,List.length_cons,
      List.length_nil,Nat.zero_add]
    rw [build_map_ignore _ _ _ _ (by omega), build_map]
    simp only [build_map, UPDATE, ite_true]
    cases p <;> try rfl
    rename_i t ns
    simp only [build_part]
    congr 1
    apply List.map_congr_left
    intro j hj
    have ltj := ok t ns j ⟨rfl,hj⟩
    rw [build_map_ignore _ _ (r+1) j (by omega)]
    simp [UPDATE, Nat.ne_of_gt ltj]
  · cases h
    refine ⟨?_, by omega, by omega, ?_, IMP_conses_ok_CONS _ _ hp hc, rfl, ?_⟩
    · rw [List.reverse_cons,List.map_append,build_map_APPEND]
      simp [build_map,UPDATE]
    · rw [partMem] at he
      simp only [List.map_cons,ALL_DISTINCT]
      refine ⟨?_,hd⟩
      intro hm
      obtain ⟨⟨x,k⟩,hx,eq⟩ := List.mem_map.mp hm
      have := he _ hx
      simp at eq this; omega
    · rw [partMem] at he ⊢
      rintro ⟨x,k⟩ hk
      rcases List.mem_cons.mp hk with h|h
      · cases h; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (he _ h)

/- HOL4: (∀c n aux m r res.
     parts c n aux = (m,r,res) ∧
     ALL_DISTINCT (MAP SND aux) ∧
     conses_ok aux ∧ n = LENGTH aux ∧
     EVERY (λ(p,k). k < n) aux ⇒
     build_map (λx. ConstInt 0) 0 (MAP FST (REVERSE res)) r = c ∧
     n ≤ m ∧ r < m ∧
     ALL_DISTINCT (MAP SND res) ∧
     conses_ok res ∧ m = LENGTH res ∧
     EVERY (λ(p,k). k < m) res) ∧
  (∀cs n aux m rs res.
     parts_list cs n aux = (m,rs,res) ∧
     ALL_DISTINCT (MAP SND aux) ∧
     conses_ok aux ∧ n = LENGTH aux ∧
     EVERY (λ(p,k). k < n) aux ⇒
     LIST_REL (λc r. build_map (λx. ConstInt 0) 0 (MAP FST (REVERSE res)) r = c) cs rs ∧
     n ≤ m ∧ ALL_DISTINCT (MAP SND res) ∧
     EVERY (λk. k < m) rs ∧
     conses_ok res ∧ m = LENGTH res ∧
     EVERY (λ(p,k). k < m) res) -/
theorem parts_thm :
    (∀ c n aux m r res,
      parts c n aux = (m,r,res) ∧ ALL_DISTINCT (List.map Prod.snd aux) ∧ conses_ok aux ∧ n = List.length aux ∧ EVERY (fun (p,k) => k < n) aux →
      build_map (fun x => ConstInt 0) 0 (List.map Prod.fst (List.reverse res)) r = c ∧ n ≤ m ∧ r < m ∧ ALL_DISTINCT (List.map Prod.snd res) ∧
      conses_ok res ∧ m = List.length res ∧ EVERY (fun (p,k) => k < m) res) ∧
      ∀ cs n aux m rs res,
      parts_list cs n aux = (m,rs,res) ∧ ALL_DISTINCT (List.map Prod.snd aux) ∧ conses_ok aux ∧ n = List.length aux ∧
      EVERY (fun (p,k) => k < n) aux →
      LIST_REL (fun c r => build_map (fun x => ConstInt 0) 0 (List.map Prod.fst (List.reverse res)) r = c) cs rs ∧ n ≤ m ∧
      ALL_DISTINCT (List.map Prod.snd res) ∧ EVERY (fun k => k < m) rs ∧ conses_ok res ∧ m = List.length res ∧ EVERY (fun (p,k) => k < m) res := by
  apply constInd
  · rintro t cs ih n a m r res ⟨h,ha⟩
    obtain ⟨l,rs,b,e⟩ : ∃ l rs b, parts_list cs n a = (l,rs,b) := ⟨_,_,_,rfl⟩
    simp only [parts,e] at h
    obtain ⟨hr,le,hd,he,hb⟩ := ih _ _ _ _ _ ⟨e,ha⟩
    obtain ⟨eq,le',rest⟩ := make_part_thm l (Con t rs) b m r res
      ⟨h,hd,hb.1,hb.2.1,hb.2.2,by rintro i ns h; cases h; exact he⟩
    rw [eq,build_part,← (LIST_REL_eq _ cs rs).mp hr]
    exact ⟨rfl,Nat.le_trans le le',rest⟩
  · rintro i n a m r res ⟨h,hd,hc,hn,he⟩
    exact make_part_thm n (.Int i) a m r res ⟨h,hd,hc,hn,he,by simp⟩
  · rintro i n a m r res ⟨h,hd,hc,hn,he⟩
    exact make_part_thm n (.Str i) a m r res ⟨h,hd,hc,hn,he,by simp⟩
  · rintro i n a m r res ⟨h,hd,hc,hn,he⟩
    exact make_part_thm n (.W64 i) a m r res ⟨h,hd,hc,hn,he,by simp⟩
  · rintro n a m rs res ⟨h,hd,hc,hn,he⟩
    rw [parts_list] at h
    cases h
    exact ⟨trivial,Nat.le_refl _,hd,trivial,hc,hn,he⟩
  · rintro c cs i j n a m rs res ⟨h,ha⟩
    obtain ⟨k,r,b,e⟩ : ∃ k r b, parts c n a = (k,r,b) := ⟨_,_,_,rfl⟩
    obtain ⟨l,ss,d,f⟩ : ∃ l ss d, parts_list cs k b = (l,ss,d) := ⟨_,_,_,rfl⟩
    simp only [parts_list,e,f] at h
    cases h
    obtain ⟨ec,nk,rk,hb⟩ := i _ _ _ _ _ ⟨e,ha⟩
    obtain ⟨es,kl,hd,he,rest⟩ := j _ _ _ _ _ ⟨f,hb⟩
    refine ⟨⟨?_,es⟩,Nat.le_trans nk kl,hd,⟨Nat.lt_of_lt_of_le rk kl,he⟩,rest⟩
    obtain ⟨xs,rfl⟩ := parts_acc.2 _ _ _ _ _ _ f
    rw [List.reverse_append,List.map_append,build_map_APPEND,build_map_ignore]
    · exact ec
    · simpa [hb.2.2.1] using rk

/- HOL4: ∀c. build_const (to_parts c) = c -/
theorem build_const_to_parts :
    ∀ c, build_const (to_parts c) = c := by
  intro c
  cases c <;> try (simp [to_parts,build_const,build,build_part,UPDATE]; done)
  rename_i t cs
  obtain ⟨n,rs,a,e⟩ : ∃ n rs a, parts_list cs 0 [] = (n,rs,a) := ⟨_,_,_,rfl⟩
  obtain ⟨hr, _⟩ := parts_thm.2 cs 0 [] n rs a
    ⟨e,trivial,by simp [conses_ok],rfl,trivial⟩
  simp only [to_parts,e,List.reverse_cons,build_const,build_mem_thm]
  simp [build,UPDATE,build_part]
  rw [(LIST_REL_eq _ _ _).mp hr, List.map_reverse]

/- HOL4: update_tag x = update_tag y ⇔ x = y -/
theorem update_tag_11 :
    ∀ x y, update_tag x = update_tag y ↔ x = y := by
  intro x y
  cases x <;> cases y <;> simp [update_tag,backend_common.clos_tag_shift]
  split <;> split <;> grind

/- HOL4: add_part n (update_tag x) m (MAP (update_tag o FST) aux) = (n1,rs,m1,acc1) ∧
  make_part n x aux = (n2,rs1,aux1) ∧
  good_hash_table m aux ⇒
  n1 = n2 ∧ rs = rs1 ∧ MAP (update_tag o FST) aux1 = acc1 ∧ good_hash_table m1 aux1 -/
theorem add_part_thm :
    ∀ n x m aux n1 rs m1 acc1 n2 rs1 aux1, add_part n (update_tag x) m (List.map (update_tag ∘ Prod.fst) aux) = (n1,rs,m1,acc1) ∧ make_part n x aux = (n2,rs1,aux1) ∧
      good_hash_table m aux →
      n1 = n2 ∧ rs = rs1 ∧ List.map (update_tag ∘ Prod.fst) aux1 = acc1 ∧ good_hash_table m1 aux1 := by
  rintro n x m a n1 r m1 a1 n2 r2 a2 ⟨h,e,g⟩
  have eq (z : const_part) (i : Nat) : ALOOKUP a z = some i ↔
      ALOOKUP ((sptree.lookup (clos_to_bvl.part_hash (update_tag z)) m).getD []) (update_tag z) = some i := by
    rw [g]
    cases sptree.lookup (clos_to_bvl.part_hash (update_tag z)) m <;> simp [ALOOKUP]
  have same : ALOOKUP ((sptree.lookup (clos_to_bvl.part_hash (update_tag x)) m).getD [])
      (update_tag x) = ALOOKUP a x := by
    cases ha : ALOOKUP a x with
    | some i => exact (eq x i).mp ha
    | none =>
      cases hb : ALOOKUP ((sptree.lookup (clos_to_bvl.part_hash (update_tag x)) m).getD []) (update_tag x) with
      | none => rfl
      | some i => rw [(eq x i).mpr hb] at ha; contradiction
  simp only [add_part,same] at h
  unfold make_part at e
  cases ha : ALOOKUP a x <;> rw [ha] at h e <;> cases h <;> cases e
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro z i
    rw [ALOOKUP, lookupInsert]
    by_cases hx : x = z
    · subst z; simp [ALOOKUP]
    · rw [if_neg hx]
      split
      · rename_i he
        rw [eq, he]
        simp [ALOOKUP, update_tag_11, hx]
      · exact g z i
  · exact ⟨rfl,rfl,rfl,g⟩

/- HOL4: (∀l n m acc n1 m1 rs m1 acc1 aux n2 rs1 aux1.
    add_parts l n m acc = (n1,rs,m1,acc1) ∧
    parts l n aux = (n2,rs1,aux1) ∧
    MAP (update_tag o FST) aux = acc ∧ good_hash_table m aux ⇒
    n1 = n2 ∧ rs = rs1 ∧ MAP (update_tag o FST) aux1 = acc1 ∧ good_hash_table m1 aux1) ∧
  (∀l n m acc n1 m1 rs m1 acc1 aux n2 rs1 aux1.
    add_parts_list l n m acc = (n1,rs,m1,acc1) ∧
    parts_list l n aux = (n2,rs1,aux1) ∧
    MAP (update_tag o FST) aux = acc ∧ good_hash_table m aux ⇒
    n1 = n2 ∧ rs = rs1 ∧ MAP (update_tag o FST) aux1 = acc1 ∧ good_hash_table m1 aux1) -/
theorem add_parts_thm {α β : Type} :
    (∀ l n m acc n1 (_m1 : α) rs m1 acc1 aux n2 rs1 aux1,
      add_parts l n m acc = (n1,rs,m1,acc1) ∧ parts l n aux = (n2,rs1,aux1) ∧ List.map (update_tag ∘ Prod.fst) aux = acc ∧
      good_hash_table m aux →
      n1 = n2 ∧ rs = rs1 ∧ List.map (update_tag ∘ Prod.fst) aux1 = acc1 ∧ good_hash_table m1 aux1) ∧
      ∀ l n m acc n1 (_m1 : β) rs m1 acc1 aux n2 rs1 aux1,
      add_parts_list l n m acc = (n1,rs,m1,acc1) ∧ parts_list l n aux = (n2,rs1,aux1) ∧ List.map (update_tag ∘ Prod.fst) aux = acc ∧
      good_hash_table m aux →
      n1 = n2 ∧ rs = rs1 ∧ List.map (update_tag ∘ Prod.fst) aux1 = acc1 ∧ good_hash_table m1 aux1 := by
  suffices main :
      (∀ c n m a, good_hash_table m a →
        let p := add_parts c n m (a.map (update_tag ∘ Prod.fst))
        let q := parts c n a
        p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ q.2.2.map (update_tag ∘ Prod.fst) = p.2.2.2 ∧
          good_hash_table p.2.2.1 q.2.2) ∧
      (∀ cs n m a, good_hash_table m a →
        let p := add_parts_list cs n m (a.map (update_tag ∘ Prod.fst))
        let q := parts_list cs n a
        p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ q.2.2.map (update_tag ∘ Prod.fst) = p.2.2.2 ∧
          good_hash_table p.2.2.1 q.2.2) by
    constructor
    · rintro c n m _ n1 _ r m1 a1 a n2 r2 a2 ⟨h,k,rfl,g⟩
      simpa only [h,k] using main.1 c n m a g
    · rintro cs n m _ n1 _ r m1 a1 a n2 r2 a2 ⟨h,k,rfl,g⟩
      simpa only [h,k] using main.2 cs n m a g
  apply constInd
  · intro t cs ih n m a g
    obtain ⟨en,er,ea,hg⟩ := ih n m a g
    simp only [add_parts,parts,en,er,← ea]
    exact add_part_thm _ (.Con t _) _ _ _ _ _ _ _ _ _ ⟨rfl,rfl,hg⟩
  · intro i n m a g
    exact add_part_thm n (.Int i) m a _ _ _ _ _ _ _ ⟨rfl,rfl,g⟩
  · intro i n m a g
    exact add_part_thm n (.Str i) m a _ _ _ _ _ _ _ ⟨rfl,rfl,g⟩
  · intro i n m a g
    exact add_part_thm n (.W64 i) m a _ _ _ _ _ _ _ ⟨rfl,rfl,g⟩
  · intro n m a g
    exact ⟨rfl,rfl,rfl,g⟩
  · intro c cs i j n m a g
    obtain ⟨en,er,ea,hg⟩ := i n m a g
    simp only [add_parts_list,parts_list,en,er,← ea]
    obtain ⟨k,l,r⟩ := j _ _ _ hg
    exact ⟨k,congrArg (List.cons _) l,r⟩

/- HOL4: (∀i. c ≠ ConstInt i) ∧ (∀t. c ≠ ConstCons t []) ⇒
  compile_const c = BlockOp (Build (MAP update_tag (to_parts c))) -/
theorem compile_const_thm :
    ∀ c, (∀ i, c ≠ ConstInt i) ∧ (∀ t, c ≠ ConstCons t []) → compile_const c = BlockOp (Build (List.map update_tag (to_parts c))) := by
  rintro c ⟨hi,ht⟩
  cases c with
  | ConstInt i => exact False.elim (hi i rfl)
  | ConstStr => rfl
  | ConstWord64 => rfl
  | ConstCons t cs =>
    cases cs with
    | nil => exact False.elim (ht t rfl)
    | cons x xs =>
      have g : good_hash_table LN ([] : Aux.Table) := by
        simp [good_hash_table, ALOOKUP, sptree.lookup]
      obtain ⟨_,hr,ha,_⟩ := (add_parts_thm (α := Unit) (β := Unit)).2 (x::xs) 0 LN []
        _ () _ _ _ [] _ _ _ ⟨rfl,rfl,rfl,g⟩
      simp only [compile_const,to_parts, List.map_reverse,List.map_cons,List.map_map,update_tag]
      exact congrArg (fun p : List Nat × List const_part =>
        BlockOp (Build (Con (backend_common.clos_tag_shift t) p.1 :: p.2).reverse))
        (congr (congrArg Prod.mk hr) ha.symm)

/- HOL4: make_const c = build_const' (to_parts c) -/
theorem make_const_thm :
    ∀ c, make_const c = build_const' (to_parts c) := by
  intro c
  have aux (xs : List const_part) (m : Nat → const) (i : Nat) :
      make_const (build m i xs) = build' (make_const ∘ m) i xs := by
    induction xs generalizing m i with
    | nil => rfl
    | cons p ps ih =>
      rw [build,build',ih]
      congr 1
      funext j
      simp only [Function.comp_apply,UPDATE]
      split <;> try rfl
      cases p <;> simp [build_part,build_part',make_const]
  exact (congrArg make_const (build_const_to_parts c)).symm.trans (by simpa [build_const,build_const',Function.comp_def,make_const] using aux (to_parts c) (fun _ => ConstInt 0) 0)

end clos_constantProof
