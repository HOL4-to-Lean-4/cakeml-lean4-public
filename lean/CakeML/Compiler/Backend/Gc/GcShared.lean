import CakeML.Prelude.FiniteMap
import CakeML.Prelude.PredSet
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.SemanticsSizes

open Classical
noncomputable section
namespace gc_shared
open HOL

/- HOL4: heap_address = Pointer num 'a | Data 'a -/
inductive heap_address (α : Type) where | Pointer : Nat → α → heap_address α | Data : α → heap_address α
/- HOL4: Pointer n a and Data a are the theory-level heap_address constructors -/
/- HOL4: gc_shared$Pointer n a -/
abbrev Pointer {α : Type} : Nat → α → heap_address α := heap_address.Pointer
/- HOL4: gc_shared$Data a -/
abbrev Data {α : Type} : α → heap_address α := heap_address.Data
instance {α : Type} [Nonempty α] : Nonempty (heap_address α) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  exact ⟨.Data a⟩

/- HOL4: heap_element = Unused num | ForwardPointer num 'a num | DataElement (('a heap_address) list) num 'b -/
inductive heap_element (α β : Type) where
  | Unused : Nat → heap_element α β
  | ForwardPointer : Nat → α → Nat → heap_element α β
  | DataElement : List (heap_address α) → Nat → β → heap_element α β
/- HOL4: Unused n, ForwardPointer n a l, and DataElement xs l b are the theory-level heap_element constructors -/
/- HOL4: gc_shared$Unused n -/
abbrev Unused {α β : Type} : Nat → heap_element α β := heap_element.Unused
/- HOL4: gc_shared$ForwardPointer n a l -/
abbrev ForwardPointer {α β : Type} : Nat → α → Nat → heap_element α β := heap_element.ForwardPointer
/- HOL4: gc_shared$DataElement xs l b -/
abbrev DataElement {α β : Type} : List (heap_address α) → Nat → β → heap_element α β := heap_element.DataElement
instance {α β : Type} : Nonempty (heap_element α β) := ⟨.Unused 0⟩

/- HOL4: heap_address_size f (Pointer n a) = 1 + (n + f a);
   heap_address_size f (Data a) = 1 + f a -/
def heap_address_size {α : Type} (f : α → Nat) : heap_address α → Nat
  | .Pointer n a => 1 + (n + f a)
  | .Data a => 1 + f a

/- HOL4: heap_address_CASE (Pointer n a) f g = f n a;
   heap_address_CASE (Data a) f g = g a -/
def heap_address_CASE {α γ : Type} (x : heap_address α)
    (f : Nat → α → γ) (g : α → γ) : γ :=
  match x with
  | .Pointer n a => f n a
  | .Data a => g a

/- HOL4: heap_element_size f0 f1 (Unused n) = 1 + n;
   heap_element_size f0 f1 (ForwardPointer n a l) = 1 + (n + (f0 a + l));
   heap_element_size f0 f1 (DataElement xs l b) =
   1 + (list_size (heap_address_size f0) xs + (l + f1 b)) -/
def heap_element_size {α β : Type} (f0 : α → Nat) (f1 : β → Nat) : heap_element α β → Nat
  | .Unused n => 1 + n
  | .ForwardPointer n a l => 1 + (n + (f0 a + l))
  | .DataElement xs l b => 1 + (HOL.list_size (heap_address_size f0) xs + (l + f1 b))

/- HOL4: heap_element_CASE applies the corresponding branch function -/
def heap_element_CASE {α β γ : Type} (x : heap_element α β)
    (f : Nat → γ) (g : Nat → α → Nat → γ) (h : List (heap_address α) → Nat → β → γ) : γ :=
  match x with
  | .Unused n => f n
  | .ForwardPointer n a l => g n a l
  | .DataElement xs l b => h xs l b

/- HOL4: heap_addressSET (Pointer n a) = {a}; heap_addressSET (Data a) = {a} -/
def heap_addressSET {α : Type} : heap_address α → HOL.set α
  | .Pointer _ a | .Data a => fun x => x = a

/- HOL4: heap_addressMAP f (Pointer n a) = Pointer n (f a);
   heap_addressMAP f (Data a) = Data (f a) -/
def heap_addressMAP {α β : Type} (f : α → β) : heap_address α → heap_address β
  | .Pointer n a => .Pointer n (f a)
  | .Data a => .Data (f a)

/- HOL4: heap_addressREL relates equal pointer indices and related payloads -/
def heap_addressREL {α β : Type} (R : α → β → Prop) (x : heap_address α) (y : heap_address β) : Prop :=
  match x, y with
  | .Pointer n a, .Pointer m b => n = m ∧ R a b
  | .Data a, .Data b => R a b
  | _, _ => False

/- HOL4: heap_elementSET1 Unused = {}; ForwardPointer = {payload};
   DataElement = BIGUNION (IMAGE heap_addressSET (set addresses)) -/
def heap_elementSET1 {α β : Type} : heap_element α β → HOL.set α
  | .Unused _ => fun _ => False
  | .ForwardPointer _ a _ => fun x => x = a
  | .DataElement xs _ _ => fun x => ∃ addr, addr ∈ xs ∧ x ∈ heap_addressSET addr

/- HOL4: heap_elementSET2 (DataElement xs l b) = {b}, and empty on other constructors -/
def heap_elementSET2 {α β : Type} : heap_element α β → HOL.set β
  | .DataElement _ _ b => fun x => x = b
  | _ => fun _ => False

/- HOL4: heap_elementMAP f g maps the first and second type parameters -/
def heap_elementMAP {α α' β β' : Type} (f : α → α') (g : β → β') : heap_element α β → heap_element α' β'
  | .Unused n => .Unused n
  | .ForwardPointer n a l => .ForwardPointer n (f a) l
  | .DataElement xs l b => .DataElement (xs.map (heap_addressMAP f)) l (g b)

def address_list_rel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: xs, b :: ys => R a b ∧ address_list_rel R xs ys
  | _, _ => False

/- HOL4: heap_elementREL relates matching constructors and their type parameters -/
def heap_elementREL {α α' β β' : Type} (R1 : α → α' → Prop) (R2 : β → β' → Prop)
    (x : heap_element α β) (y : heap_element α' β') : Prop :=
  match x, y with
  | .Unused n, .Unused m => n = m
  | .ForwardPointer n a l, .ForwardPointer m b k => n = m ∧ R1 a b ∧ l = k
  | .DataElement xs l a, .DataElement ys k b =>
      address_list_rel (heap_addressREL R1) xs ys ∧ l = k ∧ R2 a b
  | _, _ => False

/- HOL4: gc_state record with old,h1,h2,r4,r3,r2,r1,a,n,ok,heap,heap0 -/
structure gc_state (α β : Type) where
  old : List (heap_element α β)
  h1 : List (heap_element α β)
  h2 : List (heap_element α β)
  r4 : List (heap_element α β)
  r3 : List (heap_element α β)
  r2 : List (heap_element α β)
  r1 : List (heap_element α β)
  a : Nat
  n : Nat
  ok : Prop
  heap : List (heap_element α β)
  heap0 : List (heap_element α β)

/- HOL4: recordtype.gc_state field selectors -/
namespace recordtype.gc_state.seldef
/- HOL4: gc_shared$recordtype.gc_state.seldef.old -/
abbrev old {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.old
/- HOL4: gc_shared$recordtype.gc_state.seldef.h1 -/
abbrev h1 {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.h1
/- HOL4: gc_shared$recordtype.gc_state.seldef.h2 -/
abbrev h2 {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.h2
/- HOL4: gc_shared$recordtype.gc_state.seldef.r4 -/
abbrev r4 {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.r4
/- HOL4: gc_shared$recordtype.gc_state.seldef.r3 -/
abbrev r3 {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.r3
/- HOL4: gc_shared$recordtype.gc_state.seldef.r2 -/
abbrev r2 {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.r2
/- HOL4: gc_shared$recordtype.gc_state.seldef.r1 -/
abbrev r1 {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.r1
/- HOL4: gc_shared$recordtype.gc_state.seldef.a -/
abbrev a {α β : Type} : gc_state α β → Nat := gc_state.a
/- HOL4: gc_shared$recordtype.gc_state.seldef.n -/
abbrev n {α β : Type} : gc_state α β → Nat := gc_state.n
/- HOL4: gc_shared$recordtype.gc_state.seldef.ok -/
abbrev ok {α β : Type} : gc_state α β → Prop := gc_state.ok
/- HOL4: gc_shared$recordtype.gc_state.seldef.heap -/
abbrev heap {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.heap
/- HOL4: gc_shared$recordtype.gc_state.seldef.heap0 -/
abbrev heap0 {α β : Type} : gc_state α β → List (heap_element α β) := gc_state.heap0
end recordtype.gc_state.seldef

instance {α β : Type} : Nonempty (gc_state α β) := by
  exact ⟨{ old := [], h1 := [], h2 := [], r4 := [], r3 := [], r2 := [], r1 := [],
           a := 0, n := 0, ok := True, heap := [], heap0 := [] }⟩

/- HOL4: empty_state = record of empty heaps, a=n=0 and ok=T -/
def empty_state {α β : Type} : gc_state α β :=
  { old := [], h1 := [], h2 := [], r4 := [], r3 := [], r2 := [], r1 := [], a := 0, n := 0, ok := True, heap := [], heap0 := [] }

/- HOL4: el_length (Unused l) = l+1; el_length (ForwardPointer n d l) = l+1;
  el_length (DataElement xs l data) = l+1 -/
def el_length {α β : Type} : heap_element α β → Nat | .Unused l => l+1 | .ForwardPointer _ _ l => l+1 | .DataElement _ l _ => l+1
/- HOL4: heap_length heap = SUM (MAP el_length heap) -/
def heap_length {α β : Type} (heap : List (heap_element α β)) : Nat := (heap.map el_length).foldl (· + ·) 0
/- HOL4: heap_lookup equations -/
def heap_lookup {α β : Type} (a : Nat) : List (heap_element α β) → Option (heap_element α β)
  | [] => none
  | x :: xs => if a = 0 then some x else if a < el_length x then none else heap_lookup (a - el_length x) xs
/- HOL4: heap_split equations -/
def heap_split {α β : Type} (a : Nat) : List (heap_element α β) → Option (List (heap_element α β) × List (heap_element α β))
  | [] => if a = 0 then some ([],[]) else none
  | x :: xs => if a = 0 then some ([],x::xs) else if a < el_length x then none else
      match heap_split (a - el_length x) xs with | none => none | some (h1,h2) => some (x::h1,h2)
/- HOL4: heap_drop n heap = case heap_split n heap of NONE => ARB | SOME(h1,h2) => h2 -/
def heap_drop {α β : Type} (n : Nat) (heap : List (heap_element α β)) := (heap_split n heap).map Prod.snd |>.getD (HOL.ARB)
/- HOL4: heap_take n heap = case heap_split n heap of NONE => ARB | SOME(h1,h2) => h1 -/
def heap_take {α β : Type} (n : Nat) (heap : List (heap_element α β)) := (heap_split n heap).map Prod.fst |>.getD (HOL.ARB)
def heap_segment {α β : Type} (ab : Nat × Nat) (heap : List (heap_element α β)) : Option (List (heap_element α β) × List (heap_element α β) × List (heap_element α β)) :=
  let (a,b) := ab
  match heap_split a heap with
  | none => none
  | some (h1,rest) => if b < a then none else match heap_split (b - heap_length h1) rest with | none => none | some (h2,h3) => some (h1,h2,h3)
def heap_restrict {α β : Type} (start end_ : Nat) (heap : List (heap_element α β)) := (heap_segment (start,end_) heap).map (fun x => x.2.1) |>.getD []
def isDataElement {α β : Type} (x : heap_element α β) : Prop := ∃ ys l d, x = .DataElement ys l d
def isSomeDataElement {α β : Type} (x : Option (heap_element α β)) : Prop := ∃ ys l d, x = some (.DataElement ys l d)
def isSomeForwardPointer {α β : Type} (x : Option (heap_element α β)) : Prop := ∃ ptr d l, x = some (.ForwardPointer ptr d l)
def isSomeDataOrForward {α β : Type} (x : Option (heap_element α β)) : Prop := isSomeForwardPointer x ∨ isSomeDataElement x
/- HOL4: roots_ok roots heap =
    !ptr u. MEM (Pointer ptr u) roots ==> isSomeDataElement (heap_lookup ptr heap) -/
def roots_ok {α β γ : Type} (roots : List (heap_address α)) (heap : List (heap_element β γ)) : Prop := ∀ ptr u, MEM (.Pointer ptr u) roots → isSomeDataElement (heap_lookup ptr heap)
def isForwardPointer {α β : Type} : heap_element α β → Prop | .ForwardPointer _ _ _ => True | _ => False
def heap_ok {α β : Type} (heap : List (heap_element α β)) (limit : Nat) : Prop := heap_length heap = limit ∧ FILTER isForwardPointer heap = [] ∧ ∀ xs l d ptr u, MEM (.DataElement xs l d) heap → MEM (.Pointer ptr u) xs → isSomeDataElement (heap_lookup ptr heap)
def gc_forward_ptr {α β : Type} : Nat → List (heap_element α β) → Nat → α → Prop → (List (heap_element α β) × Prop)
  | _, [], _, _, _ => ([], False)
  | a, x :: xs, ptr, d, ok => if a = 0 then (.ForwardPointer ptr d (el_length x - 1) :: xs, isDataElement x ∧ ok) else if a < el_length x then (x::xs,False) else let r := gc_forward_ptr (a - el_length x) xs ptr d ok; (x :: r.1, r.2)
def heap_expand {α β : Type} (n : Nat) : List (heap_element α β) := if n = 0 then [] else [.Unused (n-1)]
def heap_map {α β : Type} (a : Nat) : List (heap_element α β) → fmap Nat Nat
  | [] => FEMPTY
  | .ForwardPointer ptr _ l :: xs => FUPDATE (heap_map (a+l+1) xs) (a,ptr)
  | x :: xs => heap_map (a + el_length x) xs
/- HOL4: heap_map1 heap = (λa. heap_map 0 heap ' a) -/
def heap_map1 {α β : Type} (heap : List (heap_element α β)) : Nat → Nat :=
  fun a => FAPPLY (heap_map 0 heap) a
def heap_addresses {α β : Type} (a : Nat) : List (heap_element α β) → HOL.set Nat
  | [] => HOL.EMPTY
  | x :: xs => HOL.INSERT a (heap_addresses (a + el_length x) xs)
def ADDR_MAP {α : Type} (f : Nat → Nat) : List (heap_address α) → List (heap_address α)
  | [] => [] | .Data x :: xs => .Data x :: ADDR_MAP f xs | .Pointer a d :: xs => .Pointer (f a) d :: ADDR_MAP f xs
def ADDR_APPLY {α : Type} (f : Nat → Nat) : heap_address α → heap_address α | .Pointer x d => .Pointer (f x) d | .Data y => .Data y
def heaps_similar {α β : Type} (heap0 heap : List (heap_element α β)) : Prop := EVERY2 (fun h0 h => if isForwardPointer h then el_length h = el_length h0 ∧ isDataElement h0 else h = h0) heap0 heap
/- HOL4: gc_related (f:num|->num) heap1 heap2 <=>
    INJ (FAPPLY f) (FDOM f) { a | isSomeDataElement (heap_lookup a heap2) } /\
    (!i. i IN FDOM f ==> isSomeDataElement (heap_lookup i heap1)) /\
    !i xs l d.
      i IN FDOM f /\ (heap_lookup i heap1 = SOME (DataElement xs l d)) ==>
      (heap_lookup (f ' i) heap2 = SOME (DataElement (ADDR_MAP (FAPPLY f) xs) l d)) /\
      !ptr u. MEM (Pointer ptr u) xs ==> ptr IN FDOM f -/
def gc_related {α β : Type} (f : fmap Nat Nat) (heap1 heap2 : List (heap_element α β)) : Prop :=
  INJ (FAPPLY f) (FDOM f) (fun a => isSomeDataElement (heap_lookup a heap2)) ∧
    (∀ i, i ∈ FDOM f → isSomeDataElement (heap_lookup i heap1)) ∧
    ∀ i xs l d, i ∈ FDOM f →
      heap_lookup i heap1 = some (.DataElement xs l d) →
        heap_lookup (FAPPLY f i) heap2 =
            some (.DataElement (ADDR_MAP (FAPPLY f) xs) l d) ∧
          ∀ ptr u, MEM (.Pointer ptr u) xs → ptr ∈ FDOM f
def gc_edge {α β : Type} (heap : List (heap_element α β)) (x y : Nat) : Prop := ∃ xs l d t, heap_lookup x heap = some (.DataElement xs l d) ∧ MEM (.Pointer y t) xs
/- HOL4: reachable_addresses roots heap y =
    ?t x. MEM (Pointer x t) roots /\ RTC (gc_edge heap) x y -/
def reachable_addresses {α β γ : Type} (roots : List (heap_address α)) (heap : List (heap_element β γ)) (y : Nat) : Prop := ∃ t x, MEM (.Pointer x t) roots ∧ RTC (gc_edge heap) x y
def heap_filter_aux {α β : Type} (n : Nat) (P : HOL.set Nat) : List (heap_element α β) → List (heap_element α β)
  | [] => [] | x :: xs => (if n ∈ P then [x] else []) ++ heap_filter_aux (n + el_length x) P xs
def heap_filter {α β : Type} (P : HOL.set Nat) (heap : List (heap_element α β)) := heap_filter_aux 0 P heap

namespace recordtype.gc_state.seldef
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with old updated_by f =
    gc_state (f l) l0 l1 l2 l3 l4 l5 n n0 b l6 l7 -/
def old_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with old := f s.old}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with h1 updated_by f =
    gc_state l (f l0) l1 l2 l3 l4 l5 n n0 b l6 l7 -/
def h1_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with h1 := f s.h1}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with h2 updated_by f =
    gc_state l l0 (f l1) l2 l3 l4 l5 n n0 b l6 l7 -/
def h2_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with h2 := f s.h2}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with r4 updated_by f =
    gc_state l l0 l1 (f l2) l3 l4 l5 n n0 b l6 l7 -/
def r4_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with r4 := f s.r4}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with r3 updated_by f =
    gc_state l l0 l1 l2 (f l3) l4 l5 n n0 b l6 l7 -/
def r3_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with r3 := f s.r3}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with r2 updated_by f =
    gc_state l l0 l1 l2 l3 (f l4) l5 n n0 b l6 l7 -/
def r2_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with r2 := f s.r2}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with r1 updated_by f =
    gc_state l l0 l1 l2 l3 l4 (f l5) n n0 b l6 l7 -/
def r1_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with r1 := f s.r1}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with a updated_by f =
    gc_state l l0 l1 l2 l3 l4 l5 (f n) n0 b l6 l7 -/
def a_fupd {α β : Type} (f : Nat → Nat) (s : gc_state α β) := {s with a := f s.a}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with n updated_by f =
    gc_state l l0 l1 l2 l3 l4 l5 n (f n0) b l6 l7 -/
def n_fupd {α β : Type} (f : Nat → Nat) (s : gc_state α β) := {s with n := f s.n}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with ok updated_by f =
    gc_state l l0 l1 l2 l3 l4 l5 n n0 (f b) l6 l7 -/
def ok_fupd {α β : Type} (f : Prop → Prop) (s : gc_state α β) := {s with ok := f s.ok}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with heap updated_by f =
    gc_state l l0 l1 l2 l3 l4 l5 n n0 b (f l6) l7 -/
def heap_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with heap := f s.heap}
/- HOL4: gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 l7 with heap0 updated_by f =
    gc_state l l0 l1 l2 l3 l4 l5 n n0 b l6 (f l7) -/
def heap0_fupd {α β : Type} (f : List (heap_element α β) → List (heap_element α β))
    (s : gc_state α β) := {s with heap0 := f s.heap0}
end recordtype.gc_state.seldef

/- HOL4: gc_shared$recordtype.gc_state -/
abbrev recordtype.gc_state {α β : Type} := @gc_state.mk α β

/- HOL4: gc_state_CASE (gc_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) f =
    f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 -/
def gc_state_CASE {α β γ : Type} (s : gc_state α β)
    (f : List (heap_element α β) → List (heap_element α β) → List (heap_element α β) →
      List (heap_element α β) → List (heap_element α β) → List (heap_element α β) →
      List (heap_element α β) → Nat → Nat → Prop → List (heap_element α β) →
      List (heap_element α β) → γ) : γ :=
  f s.old s.h1 s.h2 s.r4 s.r3 s.r2 s.r1 s.a s.n s.ok s.heap s.heap0

/- HOL4: gc_state_size f0 f1 (gc_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
    1 + (list_size (heap_element_size f0 f1) a0 +
      (list_size (heap_element_size f0 f1) a1 +
      (list_size (heap_element_size f0 f1) a2 +
      (list_size (heap_element_size f0 f1) a3 +
      (list_size (heap_element_size f0 f1) a4 +
      (list_size (heap_element_size f0 f1) a5 +
      (list_size (heap_element_size f0 f1) a6 +
      (a7 + (a8 + (bool_size a9 + (list_size (heap_element_size f0 f1) a10 +
        list_size (heap_element_size f0 f1) a11))))))))))) -/
def gc_state_size {α β : Type} (f0 : α → Nat) (f1 : β → Nat) (s : gc_state α β) : Nat :=
  let sz := HOL.list_size (heap_element_size f0 f1)
  1 + (sz s.old + (sz s.h1 + (sz s.h2 + (sz s.r4 + (sz s.r3 + (sz s.r2 +
    (sz s.r1 + (s.a + (s.n + (HOL.bool_size s.ok + (sz s.heap + sz s.heap0)))))))))))

/- HOL4: gc_stateMAP f1 f2 (gc_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
    gc_state (MAP (heap_elementMAP f1 f2) a0) (MAP (heap_elementMAP f1 f2) a1)
      (MAP (heap_elementMAP f1 f2) a2) (MAP (heap_elementMAP f1 f2) a3)
      (MAP (heap_elementMAP f1 f2) a4) (MAP (heap_elementMAP f1 f2) a5)
      (MAP (heap_elementMAP f1 f2) a6) a7 a8 a9
      (MAP (heap_elementMAP f1 f2) a10) (MAP (heap_elementMAP f1 f2) a11) -/
def gc_stateMAP {α β γ δ : Type} (f : α → γ) (g : β → δ) (s : gc_state α β) : gc_state γ δ :=
  let m := List.map (heap_elementMAP f g)
  ⟨m s.old, m s.h1, m s.h2, m s.r4, m s.r3, m s.r2, m s.r1,
    s.a, s.n, s.ok, m s.heap, m s.heap0⟩

/- HOL4: gc_stateSET1 (gc_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
    BIGUNION (IMAGE heap_elementSET1 (set a0)) ∪
    (BIGUNION (IMAGE heap_elementSET1 (set a1)) ∪
    (BIGUNION (IMAGE heap_elementSET1 (set a2)) ∪
    (BIGUNION (IMAGE heap_elementSET1 (set a3)) ∪
    (BIGUNION (IMAGE heap_elementSET1 (set a4)) ∪
    (BIGUNION (IMAGE heap_elementSET1 (set a5)) ∪
    (BIGUNION (IMAGE heap_elementSET1 (set a6)) ∪
    (BIGUNION (IMAGE heap_elementSET1 (set a10)) ∪
      BIGUNION (IMAGE heap_elementSET1 (set a11))))))))) -/
def gc_stateSET1 {α β : Type} (s : gc_state α β) : HOL.set α := fun a =>
  ∃ xs, xs ∈ [s.old, s.h1, s.h2, s.r4, s.r3, s.r2, s.r1, s.heap, s.heap0] ∧
    ∃ x, x ∈ xs ∧ heap_elementSET1 x a

/- HOL4: gc_stateSET2 (gc_state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
    BIGUNION (IMAGE heap_elementSET2 (set a0)) ∪
    (BIGUNION (IMAGE heap_elementSET2 (set a1)) ∪
    (BIGUNION (IMAGE heap_elementSET2 (set a2)) ∪
    (BIGUNION (IMAGE heap_elementSET2 (set a3)) ∪
    (BIGUNION (IMAGE heap_elementSET2 (set a4)) ∪
    (BIGUNION (IMAGE heap_elementSET2 (set a5)) ∪
    (BIGUNION (IMAGE heap_elementSET2 (set a6)) ∪
    (BIGUNION (IMAGE heap_elementSET2 (set a10)) ∪
      BIGUNION (IMAGE heap_elementSET2 (set a11))))))))) -/
def gc_stateSET2 {α β : Type} (s : gc_state α β) : HOL.set β := fun a =>
  ∃ xs, xs ∈ [s.old, s.h1, s.h2, s.r4, s.r3, s.r2, s.r1, s.heap, s.heap0] ∧
    ∃ x, x ∈ xs ∧ heap_elementSET2 x a

/- HOL4: gc_stateREL = (λR1 R2 x y.
    ∃z. (∀p. p ∈ gc_stateSET1 z ⇒ R1 (FST p) (SND p)) ∧
        (∀p. p ∈ gc_stateSET2 z ⇒ R2 (FST p) (SND p)) ∧
        gc_stateMAP FST FST z = x ∧ gc_stateMAP SND SND z = y) -/
def gc_stateREL {α β γ δ : Type} (R1 : α → γ → Prop) (R2 : β → δ → Prop)
    (x : gc_state α β) (y : gc_state γ δ) : Prop :=
  ∃ z : gc_state (α × γ) (β × δ),
    (∀ p, p ∈ gc_stateSET1 z → R1 p.1 p.2) ∧
    (∀ p, p ∈ gc_stateSET2 z → R2 p.1 p.2) ∧
    gc_stateMAP Prod.fst Prod.fst z = x ∧ gc_stateMAP Prod.snd Prod.snd z = y

namespace Aux

abbrev AddressRepr (α : Type) := Sum (Nat × α) α
def addressDecode {α : Type} : AddressRepr α → heap_address α
  | .inl (n,a) => .Pointer n a
  | .inr a => .Data a
def addressEncode {α : Type} : heap_address α → AddressRepr α
  | .Pointer n a => .inl (n,a)
  | .Data a => .inr a
def addressBijection (α : Type) : HOL.Aux.DatatypeBijection (AddressRepr α) (heap_address α) where
  abs := addressDecode
  rep := addressEncode
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by intro r; rcases r with ⟨n,a⟩ | a <;> rfl

structure AddressRepresentations where
  bij : (α : Type) → HOL.Aux.DatatypeBijection (AddressRepr α) (heap_address α)
  map_eq : ∀ (α β : Type) (f : α → β) x,
    (bij β).rep (heap_addressMAP f x) =
      addressEncode (heap_addressMAP f (addressDecode ((bij α).rep x)))
  set_eq : ∀ (α : Type) x,
    heap_addressSET (addressDecode ((bij α).rep x)) = heap_addressSET x

abbrev ElementRepr (α β : Type) :=
  Sum Nat (Sum (Nat × α × Nat) (List (heap_address α) × Nat × β))
def elementDecode {α β : Type} : ElementRepr α β → heap_element α β
  | .inl n => .Unused n
  | .inr (.inl (n,a,l)) => .ForwardPointer n a l
  | .inr (.inr (xs,l,b)) => .DataElement xs l b
def elementEncode {α β : Type} : heap_element α β → ElementRepr α β
  | .Unused n => .inl n
  | .ForwardPointer n a l => .inr (.inl (n,a,l))
  | .DataElement xs l b => .inr (.inr (xs,l,b))
def elementBijection (α β : Type) : HOL.Aux.DatatypeBijection (ElementRepr α β) (heap_element α β) where
  abs := elementDecode
  rep := elementEncode
  abs_rep := by intro x; cases x <;> rfl
  rep_abs := by
    intro r
    rcases r with n | ⟨n,a,l⟩ | ⟨xs,l,b⟩ <;> rfl

structure ElementRepresentations where
  bij : (α β : Type) → HOL.Aux.DatatypeBijection (ElementRepr α β) (heap_element α β)
  map_eq : ∀ (α β γ δ : Type) (f : α → γ) (g : β → δ) x,
    (bij γ δ).rep (heap_elementMAP f g x) =
      elementEncode (heap_elementMAP f g (elementDecode ((bij α β).rep x)))
  set1_eq : ∀ (α β : Type) x,
    heap_elementSET1 (elementDecode ((bij α β).rep x)) = heap_elementSET1 x
  set2_eq : ∀ (α β : Type) x,
    heap_elementSET2 (elementDecode ((bij α β).rep x)) = heap_elementSET2 x

abbrev StateRepr (α β : Type) :=
  List (heap_element α β) × List (heap_element α β) × List (heap_element α β) ×
  List (heap_element α β) × List (heap_element α β) × List (heap_element α β) ×
  List (heap_element α β) × Nat × Nat × Prop × List (heap_element α β) × List (heap_element α β)
def stateDecode {α β : Type} (r : StateRepr α β) : gc_state α β :=
  let (old,h1,h2,r4,r3,r2,r1,a,n,ok,heap,heap0) := r
  ⟨old,h1,h2,r4,r3,r2,r1,a,n,ok,heap,heap0⟩
def stateEncode {α β : Type} (s : gc_state α β) : StateRepr α β :=
  (s.old,s.h1,s.h2,s.r4,s.r3,s.r2,s.r1,s.a,s.n,s.ok,s.heap,s.heap0)
def stateBijection (α β : Type) : HOL.Aux.DatatypeBijection (StateRepr α β) (gc_state α β) where
  abs := stateDecode
  rep := stateEncode
  abs_rep := by intro x; rfl
  rep_abs := by intro r; rfl

structure StateRepresentations where
  bij : (α β : Type) → HOL.Aux.DatatypeBijection (StateRepr α β) (gc_state α β)
  map_eq : ∀ (α β γ δ : Type) (f : α → γ) (g : β → δ) x,
    (bij γ δ).rep (gc_stateMAP f g x) =
      stateEncode (gc_stateMAP f g (stateDecode ((bij α β).rep x)))
  set1_eq : ∀ (α β : Type) x,
    gc_stateSET1 (stateDecode ((bij α β).rep x)) = gc_stateSET1 x
  set2_eq : ∀ (α β : Type) x,
    gc_stateSET2 (stateDecode ((bij α β).rep x)) = gc_stateSET2 x

end Aux

/- HOL4: (∀a. heap_address_ABS (heap_address_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ heap_address_REP (heap_address_ABS r) = r
  heap_addressMAP f = heap_address_ABS ∘ SUM_MAP (I ## f) f ∘ heap_address_REP
  heap_addressSET =
    S ($UNION ∘ BIMG (S ($UNION ∘ BIMG (K ∅) ∘ setFST) (BIMG $= ∘ setSND)) ∘ setL)
      (BIMG $= ∘ setR) ∘ heap_address_REP -/
opaque heap_address_bij : Aux.AddressRepresentations := {
  bij := Aux.addressBijection
  map_eq := by intro α β f x; cases x <;> rfl
  set_eq := by intro α x; cases x <;> rfl
}
/- HOL4: gc_shared$heap_address_ABS -/
def heap_address_ABS {α : Type} := (heap_address_bij.bij α).abs
/- HOL4: gc_shared$heap_address_REP -/
def heap_address_REP {α : Type} := (heap_address_bij.bij α).rep
/- HOL4: heap_address_CONS = heap_address_ABS -/
abbrev heap_address_CONS {α : Type} := heap_address_ABS (α := α)

/- HOL4: (∀a. heap_element_ABS (heap_element_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ heap_element_REP (heap_element_ABS r) = r
  heap_elementMAP f1 f2 = heap_element_ABS ∘
    SUM_MAP I (SUM_MAP (I ## f1 ## I) (MAP (heap_addressMAP f1) ## I ## f2)) ∘ heap_element_REP
  heap_elementSET1 (Unused a0) = ∅ ∧ heap_elementSET1 (ForwardPointer a0 a1 a2) = {a1} ∧
    heap_elementSET1 (DataElement a0 a1 a2) = BIGUNION (IMAGE heap_addressSET (set a0))
  heap_elementSET2 (Unused a0) = ∅ ∧ heap_elementSET2 (ForwardPointer a0 a1 a2) = ∅ ∧
    heap_elementSET2 (DataElement a0 a1 a2) = {a2} -/
opaque heap_element_bij : Aux.ElementRepresentations := {
  bij := Aux.elementBijection
  map_eq := by intro α β γ δ f g x; cases x <;> rfl
  set1_eq := by intro α β x; cases x <;> rfl
  set2_eq := by intro α β x; cases x <;> rfl
}
/- HOL4: gc_shared$heap_element_ABS -/
def heap_element_ABS {α β : Type} := (heap_element_bij.bij α β).abs
/- HOL4: gc_shared$heap_element_REP -/
def heap_element_REP {α β : Type} := (heap_element_bij.bij α β).rep
/- HOL4: heap_element_CONS = heap_element_ABS -/
abbrev heap_element_CONS {α β : Type} := heap_element_ABS (α := α) (β := β)

/- HOL4: (∀a. gc_state_ABS (gc_state_REP a) = a) ∧
    ∀r. (λx. T) r ⇔ gc_state_REP (gc_state_ABS r) = r
  gc_stateMAP f1 f2 = gc_state_ABS ∘
    (MAP (heap_elementMAP f1 f2) ## MAP (heap_elementMAP f1 f2) ## MAP (heap_elementMAP f1 f2) ##
     MAP (heap_elementMAP f1 f2) ## MAP (heap_elementMAP f1 f2) ## MAP (heap_elementMAP f1 f2) ##
     MAP (heap_elementMAP f1 f2) ## I ## I ## I ## MAP (heap_elementMAP f1 f2) ##
       MAP (heap_elementMAP f1 f2)) ∘ gc_state_REP -/
opaque gc_state_bij : Aux.StateRepresentations := {
  bij := Aux.stateBijection
  map_eq := by intro α β γ δ f g x; rfl
  set1_eq := by intro α β x; rfl
  set2_eq := by intro α β x; rfl
}
/- HOL4: gc_shared$gc_state_ABS -/
def gc_state_ABS {α β : Type} := (gc_state_bij.bij α β).abs
/- HOL4: gc_shared$gc_state_REP -/
def gc_state_REP {α β : Type} := (gc_state_bij.bij α β).rep
/- HOL4: gc_state_CONS = gc_state_ABS -/
abbrev gc_state_CONS {α β : Type} := gc_state_ABS (α := α) (β := β)

/- HOL4: ∀el. el_length el ≠ 0 -/
theorem el_length_NOT_0 {α β : Type} : ∀ el : heap_element α β, el_length el ≠ 0 := by
  intro el
  cases el <;> simp [el_length]
/- HOL4: ∀el. 1 ≤ el_length el -/
theorem el_length_GT_0 {α β : Type} : ∀ el : heap_element α β, 1 ≤ el_length el := by
  intro el
  cases el <;> simp [el_length]
/- HOL4: heap_length [] = 0 -/
theorem heap_length_NIL {α β : Type} : heap_length ([] : List (heap_element α β)) = 0 := by rfl
/- HOL4: ∀heap. 0 ≤ heap_length heap -/
theorem heap_length_GTE {α β : Type} : ∀ heap : List (heap_element α β), 0 ≤ heap_length heap := by simp
/- HOL4: heap_length (xs ++ ys) = heap_length xs + heap_length ys -/
theorem heap_length_APPEND {α β : Type} (xs ys : List (heap_element α β)) : heap_length (xs ++ ys) = heap_length xs + heap_length ys := by
  simp only [heap_length, List.map_append, List.foldl_append]
  have h : ∀ (acc : Nat) (zs : List Nat), List.foldl (· + ·) acc zs = acc + List.foldl (· + ·) 0 zs := by
    intro acc zs
    induction zs generalizing acc with
    | nil => simp
    | cons z zs ih =>
      simp only [List.foldl]
      calc
        List.foldl (· + ·) (acc + z) zs = (acc + z) + List.foldl (· + ·) 0 zs := ih (acc + z)
        _ = acc + (z + List.foldl (· + ·) 0 zs) := by omega
        _ = acc + List.foldl (· + ·) (0 + z) zs := by
          simpa using congrArg (fun q => acc + q) (ih z).symm
  exact h _ _
/- HOL4: ∀heap n k. n ∈ FDOM (heap_map k heap) ⇒ k ≤ n -/
theorem IN_heap_map_IMP {α β : Type} : ∀ (heap : List (heap_element α β)) (n k : Nat), n ∈ FDOM (heap_map k heap) → k ≤ n := by
  intro heap
  induction heap with
  | nil =>
    intro n k h
    have h' : ((FEMPTY : fmap Nat Nat).look n).isSome := by simpa [FDOM, heap_map] using h
    simp [FEMPTY] at h'
  | cons e es ih =>
    intro n k h
    cases e with
    | Unused l =>
      have h' := ih n (k + l + 1) h
      omega
    | DataElement ys l d =>
      have h' := ih n (k + l + 1) h
      omega
    | ForwardPointer ptr u l =>
      unfold FDOM at h
      simp only [heap_map, FUPDATE] at h
      change (if n = k then some ptr else (heap_map (k + l + 1) es).look n).isSome at h
      by_cases hn : n = k
      · omega
      · simp [hn] at h
        have h' := ih n (k + l + 1) h
        omega
/- HOL4: heap_length ha ∉ FDOM (heap_map 0 (ha ++ DataElement ys l d::hb)) -/
theorem NOT_IN_heap_map {α β : Type} (ha hb : List (heap_element α β)) (ys : List (heap_address α)) (l : Nat) (d : β) : heap_length ha ∉ FDOM (heap_map 0 (ha ++ .DataElement ys l d :: hb)) := by
  have aux : ∀ (k : Nat) (ha : List (heap_element α β)),
      k + heap_length ha ∉ FDOM (heap_map k (ha ++ .DataElement ys l d :: hb)) := by
    intro k ha
    induction ha generalizing k with
    | nil =>
      intro h
      unfold FDOM at h
      change (heap_map (k + el_length (DataElement ys l d)) hb).look k |>.isSome at h
      have hh : k + el_length (DataElement ys l d) ≤ k := by
        apply IN_heap_map_IMP (heap := hb) (n := k) (k := k + el_length (DataElement ys l d))
        exact h
      have hp := el_length_GT_0 (DataElement ys l d)
      omega
    | cons e es ih =>
      have hlen : heap_length (e :: es) = el_length e + heap_length es := by
        simpa [heap_length] using (heap_length_APPEND [e] es)
      cases e with
      | Unused z =>
        rw [hlen]
        simp only [el_length]
        unfold FDOM
        change ¬ ((heap_map (k + z + 1) (es ++ .DataElement ys l d :: hb)).look
          (k + (z + 1 + heap_length es))).isSome
        have hi := ih (k := k + z + 1)
        unfold FDOM at hi
        change ¬ (((heap_map (k + z + 1) (es ++ .DataElement ys l d :: hb)).look
          (k + z + 1 + heap_length es)).isSome = true) at hi
        simpa [Nat.add_assoc] using hi
      | DataElement xs z b =>
        rw [hlen]
        simp only [el_length]
        unfold FDOM
        change ¬ ((heap_map (k + z + 1) (es ++ .DataElement ys l d :: hb)).look
          (k + (z + 1 + heap_length es))).isSome
        have hi := ih (k := k + z + 1)
        unfold FDOM at hi
        change ¬ (((heap_map (k + z + 1) (es ++ .DataElement ys l d :: hb)).look
          (k + z + 1 + heap_length es)).isSome = true) at hi
        simpa [Nat.add_assoc] using hi
      | ForwardPointer ptr u z =>
        rw [hlen]
        simp only [el_length]
        unfold FDOM
        rw [List.cons_append]
        simp only [heap_map, FUPDATE]
        have hk' : k + (z + 1 + heap_length es) ≠ k := by omega
        change ¬ ((if k + (z + 1 + heap_length es) = k then some ptr else
          (heap_map (k + z + 1) (es ++ .DataElement ys l d :: hb)).look
            (k + (z + 1 + heap_length es))).isSome = true)
        simp only [hk', ↓reduceIte]
        have hi := ih (k := k + z + 1)
        unfold FDOM at hi
        change ¬ (((heap_map (k + z + 1) (es ++ .DataElement ys l d :: hb)).look
          (k + z + 1 + heap_length es)).isSome = true) at hi
        simpa [Nat.add_assoc] using hi
  simpa using aux 0 ha
/- HOL4: heap_length xs ∉ FDOM (heap_map 0 xs) -/
theorem FDOM_heap_map {α β : Type} (xs : List (heap_element α β)) : heap_length xs ∉ FDOM (heap_map 0 xs) := by
  have aux : ∀ (k : Nat) (xs : List (heap_element α β)),
      k + heap_length xs ∉ FDOM (heap_map k xs) := by
    intro k xs
    induction xs generalizing k with
    | nil =>
      change ¬ ((FEMPTY : fmap Nat Nat).look k).isSome
      simp [FEMPTY]
    | cons e es ih =>
      have hlen : heap_length (e :: es) = el_length e + heap_length es := by
        simpa [heap_length] using (heap_length_APPEND [e] es)
      cases e with
      | Unused l =>
        rw [hlen]
        simp only [el_length]
        unfold FDOM
        simp only [heap_map]
        change ¬ ((heap_map (k + l + 1) es).look (k + (l + 1 + heap_length es))).isSome
        have hi := ih (k + l + 1)
        change ¬ ((heap_map (k + l + 1) es).look (k + l + 1 + heap_length es)).isSome at hi
        simpa only [Nat.add_assoc] using hi
      | DataElement ys l d =>
        rw [hlen]
        simp only [el_length]
        unfold FDOM
        simp only [heap_map]
        change ¬ ((heap_map (k + l + 1) es).look (k + (l + 1 + heap_length es))).isSome
        have hi := ih (k + l + 1)
        change ¬ ((heap_map (k + l + 1) es).look (k + l + 1 + heap_length es)).isSome at hi
        simpa only [Nat.add_assoc] using hi
      | ForwardPointer ptr u l =>
        rw [hlen]
        simp only [el_length]
        unfold FDOM
        simp only [heap_map, FUPDATE]
        have hk : k + l + 1 + heap_length es ≠ k := by omega
        have hk' : k + (l + 1 + heap_length es) ≠ k := by omega
        change ¬ ((if k + (l + 1 + heap_length es) = k then some ptr else
          (heap_map (k + l + 1) es).look (k + (l + 1 + heap_length es))).isSome = true)
        simp only [hk', ↓reduceIte]
        have hi := ih (k + l + 1)
        change ¬ ((heap_map (k + l + 1) es).look (k + l + 1 + heap_length es)).isSome at hi
        simpa only [Nat.add_assoc] using hi
  simpa using aux 0 xs
/- HOL4: ∀xs n ys. j < heap_length xs ⇒ heap_lookup j (xs ++ ys) = heap_lookup j xs -/
theorem LESS_IMP_heap_lookup {α β : Type} : ∀ (xs : List (heap_element α β)) (j : Nat) (ys : List (heap_element α β)), j < heap_length xs → heap_lookup j (xs ++ ys) = heap_lookup j xs := by
  intro xs
  induction xs with
  | nil => simp [heap_length]
  | cons e xs ih =>
    intro j ys hj
    have hlen : heap_length (e :: xs) = el_length e + heap_length xs := by
      simpa [heap_length] using (heap_length_APPEND [e] xs)
    rw [hlen] at hj
    rw [List.cons_append]
    by_cases h0 : j = 0
    · subst j; simp [heap_lookup]
    · by_cases he : j < el_length e
      · simp [heap_lookup, h0, he]
      · simp only [heap_lookup, h0, ↓reduceIte, he]
        apply ih (j - el_length e) ys
        omega
/- HOL4: ∀xs j ys. ¬(j < heap_length xs) ⇒ heap_lookup j (xs ++ ys) = heap_lookup (j − heap_length xs) ys -/
theorem NOT_LESS_IMP_heap_lookup {α β : Type} : ∀ (xs : List (heap_element α β)) (j : Nat) (ys : List (heap_element α β)), ¬ j < heap_length xs → heap_lookup j (xs ++ ys) = heap_lookup (j - heap_length xs) ys := by
  intro xs
  induction xs with
  | nil => simp [heap_length]
  | cons e xs ih =>
    intro j ys hj
    have hlen : heap_length (e :: xs) = el_length e + heap_length xs := by
      simpa [heap_length] using (heap_length_APPEND [e] xs)
    rw [hlen] at hj ⊢
    rw [List.cons_append]
    by_cases h0 : j = 0
    · subst j
      have hp := el_length_GT_0 e
      exfalso
      omega
    · by_cases he : j < el_length e
      · exfalso; apply hj; omega
      · simp only [heap_lookup, h0, ↓reduceIte, he]
        have hsub : j - (el_length e + heap_length xs) = (j - el_length e) - heap_length xs := by omega
        rw [hsub]
        apply ih (j - el_length e) ys
        intro hlt
        apply hj
        omega
/- HOL4: ∀heap n x. heap_lookup n heap = SOME x ⇒ MEM x heap -/
theorem heap_lookup_MEM {α β : Type} : ∀ (heap : List (heap_element α β)) (n : Nat) (x : heap_element α β), heap_lookup n heap = some x → MEM x heap := by
  intro heap
  induction heap with
  | nil => simp [heap_lookup]
  | cons e es ih =>
    intro n x h
    by_cases h0 : n = 0
    · subst n; simp [heap_lookup] at h; simpa [h]
    · by_cases he : n < el_length e
      · simp [heap_lookup, h0, he] at h
      · simp only [heap_lookup, h0, ↓reduceIte, he] at h
        have hm := ih (n - el_length e) x h
        exact List.mem_cons_of_mem _ hm
/- HOL4: ∀heap n x. heap_lookup n heap = SOME x ⇒ ∃ha hb. heap = ha ++ x::hb ∧ n = heap_length ha -/
theorem heap_lookup_SPLIT {α β : Type} : ∀ (heap : List (heap_element α β)) (n : Nat) (x : heap_element α β), heap_lookup n heap = some x → ∃ ha hb, heap = ha ++ x :: hb ∧ n = heap_length ha := by
  intro heap
  induction heap with
  | nil => simp [heap_lookup]
  | cons e es ih =>
    intro n x h
    by_cases h0 : n = 0
    · subst n
      simp only [heap_lookup] at h
      cases h
      exact ⟨[], es, by simp, by simp [heap_length]⟩
    · by_cases he : n < el_length e
      · simp [heap_lookup, h0, he] at h
      · simp only [heap_lookup, h0, ↓reduceIte, he] at h
        obtain ⟨ha,hb,hh,hn⟩ := ih (n - el_length e) x h
        refine ⟨e :: ha, hb, ?_, ?_⟩
        · simp [hh]
        · have hlen : heap_length (e :: ha) = el_length e + heap_length ha := by
            simpa [heap_length] using (heap_length_APPEND [e] ha)
          rw [hlen]
          omega
/- HOL4: ∀xs n. heap_lookup n xs = SOME x ⇒ n < heap_length xs -/
theorem heap_lookup_LESS {α β : Type} : ∀ (xs : List (heap_element α β)) (n : Nat) (x : heap_element α β), heap_lookup n xs = some x → n < heap_length xs := by
  intro xs
  induction xs with
  | nil => simp [heap_lookup]
  | cons e es ih =>
    intro n x h
    have hlen : heap_length (e :: es) = el_length e + heap_length es := by
      simpa [heap_length] using (heap_length_APPEND [e] es)
    rw [hlen]
    by_cases h0 : n = 0
    · have hp := el_length_GT_0 e
      omega
    · by_cases he : n < el_length e
      · omega
      · simp only [heap_lookup, h0, ↓reduceIte, he] at h
        have hh := ih (n - el_length e) x h
        omega
/- HOL4: ∀xs. heap_lookup (heap_length xs) (xs ++ x::ys) = SOME x -/
theorem heap_lookup_PREFIX {α β : Type} (xs ys : List (heap_element α β)) (x : heap_element α β) : heap_lookup (heap_length xs) (xs ++ x :: ys) = some x := by
  have h := NOT_LESS_IMP_heap_lookup xs (heap_length xs) (x :: ys) (by omega)
  simpa using h
/- HOL4: ∀xs n ys x. heap_lookup n xs = SOME x ⇒ heap_lookup n (xs ++ ys) = SOME x -/
theorem heap_lookup_EXTEND {α β : Type} : ∀ (xs : List (heap_element α β)) (n : Nat) (ys : List (heap_element α β)) (x : heap_element α β), heap_lookup n xs = some x → heap_lookup n (xs ++ ys) = some x := by
  intro xs n ys x h
  apply (LESS_IMP_heap_lookup xs n ys (heap_lookup_LESS xs n x h)).trans
  exact h
/- HOL4: heap_lookup n heap = SOME (ForwardPointer ptr u l) ⇒ FLOOKUP (heap_map 0 heap) n = SOME ptr -/
theorem heap_lookup_FLOOKUP {α β : Type} (heap : List (heap_element α β)) (n ptr : Nat) (u : α) (l : Nat) : heap_lookup n heap = some (.ForwardPointer ptr u l) → FLOOKUP (heap_map 0 heap) n = some ptr := by
  have aux : ∀ (heap : List (heap_element α β)) (k n : Nat),
      heap_lookup n heap = some (.ForwardPointer ptr u l) →
      FLOOKUP (heap_map k heap) (k + n) = some ptr := by
    intro hs
    induction hs with
    | nil => intro k n h; simp [heap_lookup] at h
    | cons e es ih =>
      intro k n h
      by_cases hn : n = 0
      · subst n
        cases e with
        | Unused z => simp [heap_lookup] at h
        | DataElement xs z d => simp [heap_lookup] at h
        | ForwardPointer p a z =>
          simp only [heap_lookup] at h
          cases h
          simp [heap_map, FLOOKUP, FUPDATE]
      · by_cases he : n < el_length e
        · simp [heap_lookup, hn, he] at h
        · simp only [heap_lookup, hn, ↓reduceIte, he] at h
          have hi := ih (n := n - el_length e) (k := k + el_length e) h
          have harith : k + n = (k + el_length e) + (n - el_length e) := by omega
          cases e with
          | ForwardPointer p a z =>
            simp only [heap_map, FLOOKUP, FUPDATE]
            have hne : k + n ≠ k := by omega
            simp [hn]
            rw [harith]
            exact hi
          | Unused z | DataElement _ _ _ =>
            rw [harith]
            exact hi
  simpa using (aux heap 0 n)
/- HOL4: ∀xs f ptr u. MEM (Pointer ptr u) (ADDR_MAP f xs) ⇒ ∃y. MEM (Pointer y u) xs ∧ f y = ptr -/
theorem MEM_ADDR_MAP {α : Type} : ∀ (xs : List (heap_address α)) (f : Nat → Nat) (ptr : Nat) (u : α), MEM (.Pointer ptr u) (ADDR_MAP f xs) → ∃ y, MEM (.Pointer y u) xs ∧ f y = ptr := by
  intro xs f ptr u h
  induction xs with
  | nil => simp [ADDR_MAP] at h
  | cons x xs ih =>
    cases x with
    | Data a =>
      simp [ADDR_MAP] at h
      rcases ih h with ⟨y, hy, he⟩
      exact ⟨y, by simp [hy], he⟩
    | Pointer n d =>
      simp only [ADDR_MAP, List.mem_cons] at h ⊢
      rcases h with h | h
      · cases h; exact ⟨n, by simp, rfl⟩
      · rcases ih h with ⟨y, hy, he⟩
        exact ⟨y, by simp [hy], he⟩
/- HOL4: ∀xs f. LENGTH xs = LENGTH (ADDR_MAP f xs) -/
theorem ADDR_MAP_LENGTH {α : Type} : ∀ (xs : List (heap_address α)) (f : Nat → Nat), LENGTH xs = LENGTH (ADDR_MAP f xs) := by
  intro xs f
  induction xs with
  | nil => simp [ADDR_MAP]
  | cons x xs ih => cases x <;> simp [ADDR_MAP, ih]
/- HOL4: ∀xs. (∀p d. MEM (Pointer p d) xs ⇒ f p = g p) ⇒ ADDR_MAP f xs = ADDR_MAP g xs -/
theorem ADDR_MAP_EQ {α : Type} : ∀ (xs : List (heap_address α)) (f g : Nat → Nat), (∀ p d, MEM (.Pointer p d) xs → f p = g p) → ADDR_MAP f xs = ADDR_MAP g xs := by
  intro xs f g h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | Data a => simp [ADDR_MAP, ih (fun p d hp => h p d (by simp [hp]))]
    | Pointer n d =>
      have hn := h n d (by simp)
      simp [ADDR_MAP, hn, ih (fun p d hp => h p d (by simp [hp]))]
/- HOL4: ∀h1 h2 f. ADDR_MAP f (h1 ++ h2) = ADDR_MAP f h1 ++ ADDR_MAP f h2 -/
theorem ADDR_MAP_APPEND {α : Type} : ∀ (h1 h2 : List (heap_address α)) (f : Nat → Nat), ADDR_MAP f (h1 ++ h2) = ADDR_MAP f h1 ++ ADDR_MAP f h2 := by
  intro h1 h2 f
  induction h1 with
  | nil => simp [ADDR_MAP]
  | cons x xs ih => cases x <;> simp [ADDR_MAP, ih]
/- HOL4: ∀heap n a c x. gc_forward_ptr n heap a d c = (x,T) ⇒ c -/
theorem gc_forward_ptr_ok {α β : Type} : ∀ (heap : List (heap_element α β)) (n a : Nat) (c : Prop) (x : List (heap_element α β)) (d : α), gc_forward_ptr n heap a d c = (x, True) → c := by
  intro heap
  induction heap with
  | nil => intro n a c x d h; simp [gc_forward_ptr] at h
  | cons e es ih =>
    intro n a c x d h
    by_cases hn : n = 0
    · subst n
      simp [gc_forward_ptr] at h
      exact h.2.2
    · by_cases hlt : n < el_length e
      · simp [gc_forward_ptr, hn, hlt] at h
      · simp [gc_forward_ptr, hn, hlt] at h
        let r := gc_forward_ptr (n - el_length e) es a d c
        have hs : r.2 := by simpa [r] using h.2
        have hr : r = (r.1, True) := Prod.ext rfl (propext ⟨fun _ => True.intro, fun _ => hs⟩)
        exact ih (n - el_length e) a c r.1 d hr
/- HOL4: ∀ha. gc_forward_ptr (heap_length ha) (ha ++ DataElement ys l d::hb) a u c = (ha ++ ForwardPointer a u l::hb,c) -/
theorem gc_forward_ptr_thm {α β : Type} (ha hb : List (heap_element α β)) (ys : List (heap_address α)) (l a : Nat) (d : β) (u : α) (c : Prop) : gc_forward_ptr (heap_length ha) (ha ++ .DataElement ys l d :: hb) a u c = (ha ++ .ForwardPointer a u l :: hb, c) := by
  induction ha with
  | nil =>
      apply Prod.ext
      · simp [heap_length, gc_forward_ptr, el_length]
      · apply propext
        simp [heap_length, gc_forward_ptr, isDataElement]
  | cons x ha ih =>
      have hp : 0 < el_length x := el_length_GT_0 x
      have hlen : heap_length (x :: ha) = el_length x + heap_length ha := by
        simpa [heap_length] using heap_length_APPEND [x] ha
      rw [hlen]
      simp only [List.cons_append]
      have hne : el_length x + heap_length ha ≠ 0 := by omega
      have hlt : ¬ el_length x + heap_length ha < el_length x := by omega
      simp only [gc_forward_ptr, hne, hlt, ↓reduceIte]
      rw [Nat.add_sub_cancel_left]
      rw [ih]
/- HOL4: ∀ha ptr. isSomeDataOrForward (heap_lookup ptr (ha ++ DataElement ys l d::hb)) ⇔ isSomeDataOrForward (heap_lookup ptr (ha ++ [ForwardPointer a u l] ++ hb)) -/
theorem isSomeDataOrForward_lemma {α β : Type} (ha hb : List (heap_element α β)) (ptr a l : Nat) (ys : List (heap_address α)) (d : β) (u : α) : isSomeDataOrForward (heap_lookup ptr (ha ++ .DataElement ys l d :: hb)) ↔ isSomeDataOrForward (heap_lookup ptr (ha ++ [.ForwardPointer a u l] ++ hb)) := by
  induction ha generalizing ptr with
  | nil =>
      by_cases hp : ptr = 0
      · subst ptr
        simp [heap_lookup, isSomeDataOrForward, isSomeDataElement, isSomeForwardPointer]
      · simp only [List.nil_append, List.cons_append]
        by_cases hlt : ptr < l + 1
        · simp [heap_lookup, hp, el_length, hlt, isSomeDataOrForward]
        · simp only [heap_lookup, hp, el_length, hlt, ↓reduceIte]
  | cons x ha ih =>
      by_cases hp : ptr = 0
      · subst ptr
        simp [heap_lookup, isSomeDataOrForward]
      · by_cases hlt : ptr < el_length x
        · simp [heap_lookup, hp, hlt, isSomeDataOrForward]
        · simp only [List.cons_append, heap_lookup, hp, hlt, ↓reduceIte]
          simpa [Nat.sub_eq] using ih (ptr := ptr - el_length x)
/- HOL4: ∀xs ptr. isSomeDataElement (heap_lookup ptr xs) ⇒ isSomeDataElement (heap_lookup ptr (xs ++ ys)) -/
theorem isSome_heap_looukp_IMP_APPEND {α β : Type} (xs ys : List (heap_element α β)) (ptr : Nat) : isSomeDataElement (heap_lookup ptr xs) → isSomeDataElement (heap_lookup ptr (xs ++ ys)) := by
  intro h
  rcases h with ⟨zs,l,d,h⟩
  refine ⟨zs,l,d, ?_⟩
  rw [LESS_IMP_heap_lookup xs ptr ys (heap_lookup_LESS xs ptr (.DataElement zs l d) h), h]
/- HOL4: ∀xs n s. heap_filter_aux n (heap_addresses n xs ∪ s) xs = xs -/
theorem heap_filter_aux_heap_addresses_UNION {α β : Type} : ∀ (xs : List (heap_element α β)) (n : Nat) (s : HOL.set Nat), heap_filter_aux n (HOL.UNION (heap_addresses n xs) s) xs = xs := by
  intro xs
  induction xs with
  | nil => intro n s; rfl
  | cons x xs ih =>
    intro n s
    simp only [heap_filter_aux, heap_addresses]
    have hn : n ∈ HOL.UNION (HOL.INSERT n (heap_addresses (n + el_length x) xs)) s := by
      change (n = n ∨ heap_addresses (n + el_length x) xs n) ∨ s n
      exact Or.inl (Or.inl rfl)
    rw [if_pos hn]
    have hset : HOL.UNION (HOL.INSERT n (heap_addresses (n + el_length x) xs)) s =
        HOL.UNION (heap_addresses (n + el_length x) xs) (HOL.INSERT n s) := by
      funext q
      simp [HOL.UNION, HOL.INSERT, or_assoc, or_comm]
    rw [hset]
    rw [ih (n := n + el_length x) (s := HOL.INSERT n s)]
    simp
/- HOL4: ∀xs ys n s. heap_filter_aux n s (xs ++ ys) = heap_filter_aux n s xs ++ heap_filter_aux (n + heap_length xs) s ys -/
theorem heap_filter_aux_APPEND {α β : Type} : ∀ (xs ys : List (heap_element α β)) (n : Nat) (s : HOL.set Nat), heap_filter_aux n s (xs ++ ys) = heap_filter_aux n s xs ++ heap_filter_aux (n + heap_length xs) s ys := by
  intro xs
  induction xs with
  | nil => intro ys n s; rfl
  | cons x xs ih =>
    intro ys n s
    rw [List.cons_append]
    simp only [heap_filter_aux]
    by_cases hn : n ∈ s
    · simp [hn]
      rw [ih]
      have hlen : heap_length (x :: xs) = el_length x + heap_length xs := by
        simpa [heap_length] using (heap_length_APPEND [x] xs)
      rw [hlen]
      simp [Nat.add_assoc]
    · simp [hn]
      rw [ih]
      have hlen : heap_length (x :: xs) = el_length x + heap_length xs := by
        simpa [heap_length] using (heap_length_APPEND [x] xs)
      rw [hlen]
      simp [Nat.add_assoc]
/- HOL4: ∀heap. heap_filter ∅ heap = [] -/
theorem heap_filter_EMPTY {α β : Type} : ∀ heap : List (heap_element α β), heap_filter (HOL.EMPTY : HOL.set Nat) heap = [] := by
  have aux : ∀ n (heap : List (heap_element α β)), heap_filter_aux n (HOL.EMPTY : HOL.set Nat) heap = [] := by
    intro n heap
    induction heap generalizing n with
    | nil => rfl
    | cons x xs ih =>
      simp only [heap_filter_aux]
      have hn : ¬ n ∈ (HOL.EMPTY : HOL.set Nat) := by intro h; exact h
      simp [hn]
      exact ih (n + el_length x)
  intro heap
  exact aux 0 heap
/- HOL4: ∀heap. heap_length (heap_filter (heap_addresses 0 heap) heap) = heap_length heap -/
theorem heap_length_heap_filter {α β : Type} : ∀ heap : List (heap_element α β), heap_length (heap_filter (heap_addresses 0 heap) heap) = heap_length heap := by
  intro heap
  rw [show heap_filter (heap_addresses 0 heap) heap = heap by
    unfold heap_filter
    have h := heap_filter_aux_heap_addresses_UNION heap 0 HOL.EMPTY
    have hs : HOL.UNION (heap_addresses 0 heap) HOL.EMPTY = heap_addresses 0 heap := by
      funext q
      simp [HOL.UNION, HOL.EMPTY]
    rw [hs] at h
    exact h]
/- HOL4: ∀n. heap_length (heap_expand n) = n -/
theorem heap_length_heap_expand {α β : Type} : ∀ n, heap_length (heap_expand (α := α) (β := β) n) = n := by
  intro n
  cases n <;> simp [heap_expand, heap_length, el_length]
/- HOL4: ∀xs n. FINITE (heap_addresses n xs) -/
theorem FINITE_heap_addresses {α β : Type} : ∀ (xs : List (heap_element α β)) (n : Nat), FINITE (heap_addresses n xs) := by
  intro xs
  induction xs with
  | nil => intro n; simpa [heap_addresses] using (FINITE.empty : FINITE (HOL.EMPTY : HOL.set Nat))
  | cons x xs ih =>
    intro n
    simp only [heap_addresses]
    exact FINITE.insert n (heap_addresses (n + el_length x) xs) (ih (n + el_length x))
/- HOL4: ∀heap n k. k ∈ heap_addresses n heap ⇒ k < n + heap_length heap -/
theorem heap_addresses_LESS_heap_length {α β : Type} : ∀ (heap : List (heap_element α β)) (n k : Nat), k ∈ heap_addresses n heap → k < n + heap_length heap := by
  intro heap
  induction heap with
  | nil => intro n k h; exact False.elim h
  | cons x xs ih =>
    intro n k h
    have hlen : heap_length (x :: xs) = el_length x + heap_length xs := by
      simpa [heap_length] using (heap_length_APPEND [x] xs)
    simp only [heap_addresses] at h
    rcases h with h | h
    · subst k; have hp := el_length_GT_0 x; omega
    · have hi := ih (n + el_length x) k h
      rw [hlen]
      omega
/- HOL4: ∀heap n k. k ∈ heap_addresses n heap ⇒ n ≤ k -/
theorem heap_addresses_LESS {α β : Type} : ∀ (heap : List (heap_element α β)) (n k : Nat), k ∈ heap_addresses n heap → n ≤ k := by
  intro heap
  induction heap with
  | nil => intro n k h; exact False.elim h
  | cons x xs ih =>
    intro n k h
    simp only [heap_addresses] at h
    rcases h with h | h
    · subst k; omega
    · have hi := ih (n + el_length x) k h
      omega
/- HOL4: ∀xs ys n. heap_addresses n (xs ++ ys) = heap_addresses n xs ∪ heap_addresses (n + heap_length xs) ys -/
theorem heap_addresses_APPEND {α β : Type} : ∀ (xs ys : List (heap_element α β)) (n : Nat), heap_addresses n (xs ++ ys) = HOL.UNION (heap_addresses n xs) (heap_addresses (n + heap_length xs) ys) := by
  intro xs
  induction xs with
  | nil => intro ys n; funext q; simp [heap_addresses, HOL.UNION, HOL.EMPTY, heap_length]
  | cons x xs ih =>
    intro ys n
    rw [List.cons_append]
    simp only [heap_addresses]
    rw [ih]
    have hlen : heap_length (x :: xs) = el_length x + heap_length xs := by
      simpa [heap_length] using (heap_length_APPEND [x] xs)
    rw [hlen]
    funext q
    simp [HOL.UNION, HOL.INSERT, Nat.add_assoc, or_assoc]
/- HOL4: ∀xs. FILTER isForwardPointer xs = [] ⇒ FILTER (λh. ¬isForwardPointer h) xs = xs -/
theorem FILTER_LEMMA {α β : Type} : ∀ xs : List (heap_element α β), FILTER isForwardPointer xs = [] → FILTER (fun h => ¬ isForwardPointer h) xs = xs := by
  intro xs
  induction xs with
  | nil => simp [FILTER]
  | cons x xs ih =>
    intro hf
    have hx : ¬ isForwardPointer x := by
      intro hp
      simp [FILTER, hp] at hf
    have htail : FILTER isForwardPointer xs = [] := by simpa [FILTER, hx] using hf
    simp [FILTER, hx, ih htail]
/- HOL4: ∀xs. FILTER isForwardPointer xs = [] ⇒ heaps_similar xs xs -/
theorem heaps_similar_REFL {α β : Type} : ∀ xs : List (heap_element α β), FILTER isForwardPointer xs = [] → heaps_similar xs xs := by
  intro xs
  induction xs with
  | nil => simp [heaps_similar, LIST_REL]
  | cons x xs ih =>
    intro hf
    have hx : ¬ isForwardPointer x := by
      intro hp
      simp [FILTER, hp] at hf
    have htail : FILTER isForwardPointer xs = [] := by simpa [FILTER, hx] using hf
    exact ⟨by simp [hx], ih htail⟩
/- HOL4: ∀xs ys. heaps_similar xs ys ⇒ heap_length xs = heap_length ys -/
theorem heaps_similar_IMP_heap_length {α β : Type} : ∀ (xs ys : List (heap_element α β)), heaps_similar xs ys → heap_length xs = heap_length ys := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys with
    | nil => rfl
    | cons y ys => simp [heaps_similar, LIST_REL] at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [heaps_similar, LIST_REL] at h
    | cons y ys =>
      simp only [heaps_similar, LIST_REL] at h
      have he : el_length x = el_length y := by
        by_cases hp : isForwardPointer y
        · simp [hp] at h
          exact h.1.1.symm
        · simp [hp] at h
          cases h.1
          rfl
      have ht := ih ys h.2
      have hlenx : heap_length (x::xs) = el_length x + heap_length xs := by
        simpa [heap_length] using heap_length_APPEND [x] xs
      have hleny : heap_length (y::ys) = el_length y + heap_length ys := by
        simpa [heap_length] using heap_length_APPEND [y] ys
      rw [hlenx, hleny, he, ht]
/- HOL4: ∀heap2. EVERY isDataElement heap2 ⇒ FILTER isForwardPointer heap2 = [] -/
theorem EVERY_isDataElement_IMP_LEMMA {α β : Type} : ∀ heap2 : List (heap_element α β), EVERY isDataElement heap2 → FILTER isForwardPointer heap2 = [] := by
  intro heap2
  induction heap2 with
  | nil => simp [FILTER]
  | cons x xs ih =>
    intro h
    have hx : isDataElement x := h.1
    have hnot : ¬ isForwardPointer x := by
      rcases hx with ⟨ys,l,d,rfl⟩
      simp [isForwardPointer]
    simp [FILTER, hnot, ih h.2]
/- HOL4: ∀xs n. CARD (heap_addresses n xs) = LENGTH xs -/
theorem CARD_heap_addresses {α β : Type} : ∀ (xs : List (heap_element α β)) (n : Nat), CARD (heap_addresses n xs) = LENGTH xs := by
  have aux : ∀ (xs : List (heap_element α β)) (n : Nat),
      ∃ l : List Nat, l.Nodup ∧ (∀ k, heap_addresses n xs k ↔ k ∈ l) ∧ l.length = xs.length := by
    intro xs
    induction xs with
    | nil =>
        intro n
        exact ⟨[], by simp, by simp [heap_addresses, HOL.EMPTY], by simp⟩
    | cons e xs ih =>
        intro n
        obtain ⟨l, hnodup, hmem, hlen⟩ := ih (n + el_length e)
        have hn : n ∉ l := by
          intro hnl
          have hm : n ∈ heap_addresses (n + el_length e) xs := hmem n |>.2 hnl
          have hh := heap_addresses_LESS xs (n + el_length e) n hm
          have hp := el_length_GT_0 e
          omega
        refine ⟨n :: l, List.nodup_cons.2 ⟨hn, hnodup⟩, ?_, ?_⟩
        · intro k
          simp only [heap_addresses, HOL.INSERT]
          rw [show k ∈ n :: l ↔ k = n ∨ k ∈ l by simp]
          rw [hmem]
        · simp [hlen]
  intro xs n
  obtain ⟨l, hnodup, hmem, hlen⟩ := aux xs n
  rw [Aux.CARD_eq (heap_addresses n xs) l hnodup hmem, hlen]
/- HOL4: ∀heap n. heap_split n heap = SOME (h1,h2) ⇒ ... -/
theorem heap_split_heap_length {α β : Type} : ∀ (heap h1 h2 : List (heap_element α β)) (a : Nat), heap_split a heap = some (h1,h2) → heap_length h1 = a ∧ heap_length (h1 ++ h2) = heap_length heap ∧ h1 ++ h2 = heap := by
  intro heap
  induction heap with
  | nil =>
      intro h1 h2 a h
      simp [heap_split] at h
      rcases h with ⟨h1eq, h2eq⟩
      subst a
      rcases h2eq with ⟨h1eq, h2eq⟩
      subst h1
      subst h2
      simp [heap_length]
  | cons x xs ih =>
      intro h1 h2 a h
      by_cases ha : a = 0
      · subst a
        simp only [heap_split] at h
        cases h
        simp [heap_length]
      · by_cases hlt : a < el_length x
        · simp [heap_split, ha, hlt] at h
        · simp only [heap_split, ha, hlt, ↓reduceIte] at h
          cases hs : heap_split (a - el_length x) xs with
          | none => simp [hs] at h
          | some q =>
            rcases q with ⟨h1', h2'⟩
            simp [hs] at h
            rcases h with ⟨h1eq, h2eq⟩
            subst h1
            subst h2
            have hi := ih h1' h2' (a - el_length x) hs
            have hlen : heap_length (x :: h1') = el_length x + heap_length h1' := by
              simpa [heap_length] using heap_length_APPEND [x] h1'
            have hall : heap_length (x :: h1' ++ h2') = heap_length (x :: xs) := by
              rw [show (x :: h1') ++ h2' = x :: (h1' ++ h2') by simp]
              rw [show heap_length (x :: (h1' ++ h2')) = el_length x + heap_length (h1' ++ h2') by
                simpa [heap_length] using heap_length_APPEND [x] (h1' ++ h2')]
              rw [show heap_length (x :: xs) = el_length x + heap_length xs by
                simpa [heap_length] using heap_length_APPEND [x] xs]
              omega
            refine ⟨?_, ?_, ?_⟩
            · rw [hlen, hi.1]
              omega
            · exact hall
            · simpa [hi.2.2]
/- HOL4: heap_split 0 h = SOME ([],h) -/
theorem heap_split_0 {α β : Type} (h : List (heap_element α β)) : heap_split 0 h = some ([],h) := by
  cases h <;> rfl
/- HOL4: ∀xs n ys. heap_map n (xs ++ ys) = heap_map n xs ⊌ heap_map (n + heap_length xs) ys -/
theorem heap_map_APPEND {α β : Type} : ∀ (xs ys : List (heap_element α β)) (n : Nat), heap_map n (xs ++ ys) = FUNION (heap_map n xs) (heap_map (n + heap_length xs) ys) := by
  intro xs
  induction xs with
  | nil => intro ys n; simp [heap_map, heap_length, FUNION, FEMPTY]
  | cons e xs ih =>
      intro ys n
      have hlen : heap_length (e :: xs) = el_length e + heap_length xs := by
        simpa [heap_length] using heap_length_APPEND [e] xs
      cases e with
      | Unused z =>
          simp only [List.cons_append, heap_map]
          simp only [el_length] at hlen ⊢
          rw [ih (ys := ys) (n := n + (z + 1))]
          rw [hlen]
          simp [Nat.add_assoc]
      | DataElement zs z d =>
          simp only [List.cons_append, heap_map]
          simp only [el_length] at hlen ⊢
          rw [ih (ys := ys) (n := n + (z + 1))]
          rw [hlen]
          simp [Nat.add_assoc]
      | ForwardPointer p u z =>
          simp only [List.cons_append, heap_map]
          simp only [el_length] at hlen ⊢
          have hmap := ih (ys := ys) (n := n + z + 1)
          have hmap' : heap_map (n + z + 1) (xs ++ ys) =
              FUNION (heap_map (n + z + 1) xs)
                (heap_map (n + z + 1 + heap_length xs) ys) := by
            simpa [Nat.add_assoc] using hmap
          rw [hmap']
          rw [hlen]
          have hext : ∀ (f g : fmap Nat Nat) (k v : Nat),
              FUNION (FUPDATE f (k,v)) g = FUPDATE (FUNION f g) (k,v) := by
            intro f g k v
            cases f
            cases g
            simp only [FUNION, FUPDATE]
            congr 1
            funext q
            by_cases hq : q = k <;> simp [hq]
          rw [hext]
          simp [Nat.add_assoc]
/- HOL4: ∀xs n. FILTER isForwardPointer xs = [] ⇒ FDOM (heap_map n xs) = ∅ -/
theorem heap_map_EMPTY {α β : Type} : ∀ (xs : List (heap_element α β)) (n : Nat), FILTER isForwardPointer xs = [] → FDOM (heap_map n xs) = HOL.EMPTY := by
  intro xs
  induction xs with
  | nil =>
      intro n h
      funext q
      simp [heap_map, FDOM, FEMPTY, HOL.EMPTY]
  | cons e xs ih =>
      intro n h
      cases e with
      | Unused z =>
          simp only [FILTER, isForwardPointer] at h
          have ht : FILTER isForwardPointer xs = [] := by simpa using h
          simp only [heap_map]
          simp only [el_length]
          rw [ih (n := n + (z + 1)) ht]
      | DataElement ys z d =>
          simp only [FILTER, isForwardPointer] at h
          have ht : FILTER isForwardPointer xs = [] := by simpa using h
          simp only [heap_map]
          simp only [el_length]
          rw [ih (n := n + (z + 1)) ht]
      | ForwardPointer p u z =>
          simp [FILTER, isForwardPointer] at h

/- HOL4: ∀xs x. MEM x xs ⇒ ∃j. heap_lookup j xs = SOME x -/
theorem MEM_IMP_heap_lookup {α β : Type} : ∀ (xs : List (heap_element α β)) (x : heap_element α β), MEM x xs → ∃ j, heap_lookup j xs = some x := by
  intro xs
  induction xs with
  | nil => simp
  | cons e xs ih =>
    intro x h
    have hor : x = e ∨ x ∈ xs := by simpa using h
    rcases hor with h | h
    · subst x
      exact ⟨0, by simp [heap_lookup]⟩
    · obtain ⟨j,hj⟩ := ih x h
      refine ⟨el_length e + j, ?_⟩
      have hp := el_length_GT_0 e
      have h0 : el_length e + j ≠ 0 := by omega
      have he : ¬ el_length e + j < el_length e := by omega
      change (if el_length e + j = 0 then some e else
        if el_length e + j < el_length e then none else
          heap_lookup ((el_length e + j) - el_length e) xs) = some x
      rw [if_neg h0, if_neg he]
      have hsub : (el_length e + j) - el_length e = j := by omega
      rw [hsub, hj]
end gc_shared

namespace Aux.M12PartG
open gc_shared HOL

theorem heap_length_cons {α β : Type} (x : heap_element α β) (xs : List (heap_element α β)) :
    heap_length (x :: xs) = el_length x + heap_length xs := by
  simpa [heap_length] using heap_length_APPEND [x] xs

theorem similar_head_length {α β : Type} (x y : heap_element α β)
    (h : if isForwardPointer y then el_length y = el_length x ∧ isDataElement x else y = x) :
    el_length x = el_length y := by
  by_cases hp : isForwardPointer y
  · have hh : el_length y = el_length x ∧ isDataElement x := by simpa [hp] using h
    exact hh.1.symm
  · have he : y = x := by simpa [hp] using h
    rw [he]

theorem filter_insert_length {α β : Type} (e : Nat) (s : HOL.set Nat)
    (he : ¬ e ∈ s) (heap : List (heap_element α β)) :
    heap_length (heap_filter (HOL.INSERT e s) heap) =
      heap_length (heap_filter (HOL.INSERT e HOL.EMPTY) heap) + heap_length (heap_filter s heap) := by
  have h : ∀ (xs : List (heap_element α β)) n,
      heap_length (heap_filter_aux n (HOL.INSERT e s) xs) =
        heap_length (heap_filter_aux n (HOL.INSERT e HOL.EMPTY) xs) +
          heap_length (heap_filter_aux n s xs) := by
    intro xs
    induction xs with
    | nil => intro n; rfl
    | cons x xs ih =>
        intro n
        have hi := ih (n + el_length x)
        by_cases hn : n = e
        · subst n
          simp only [heap_filter_aux, show e ∈ HOL.INSERT e s from Or.inl rfl,
            show e ∈ HOL.INSERT e HOL.EMPTY from Or.inl rfl, if_pos, if_neg he,
            List.nil_append, heap_length_APPEND] at *
          omega
        · have hne : ¬ n ∈ HOL.INSERT e HOL.EMPTY := by
            change ¬ (n = e ∨ False)
            simp [hn]
          have hns : (n ∈ HOL.INSERT e s) ↔ n ∈ s := by
            change (n = e ∨ s n) ↔ s n
            simp [hn]
          by_cases hs : n ∈ s <;>
            simp [heap_filter_aux, hns, hne, hs, heap_length_cons, hi, Nat.add_left_comm]
  exact h heap 0

theorem filter_singleton_lookup {α β : Type} (heap : List (heap_element α β))
    (e : Nat) (x : heap_element α β) (h : heap_lookup e heap = some x) :
    heap_filter (HOL.INSERT e HOL.EMPTY) heap = [x] := by
  have below : ∀ (xs : List (heap_element α β)) n e, e < n →
      heap_filter_aux n (HOL.INSERT e HOL.EMPTY) xs = [] := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons y ys ih =>
        intro n e h
        have hn : ¬ n ∈ HOL.INSERT e HOL.EMPTY := by
          change ¬ (n = e ∨ False)
          simp only [or_false]
          omega
        simp only [heap_filter_aux, if_neg hn, List.nil_append]
        exact ih _ _ (by omega)
  have single : ∀ (xs : List (heap_element α β)) e x n,
      heap_lookup e xs = some x →
        heap_filter_aux n (HOL.INSERT (n + e) HOL.EMPTY) xs = [x] := by
    intro xs
    induction xs with
    | nil => intro e x n h; simp [heap_lookup] at h
    | cons y ys ih =>
        intro e x n h
        have hp := el_length_GT_0 y
        by_cases he : e = 0
        · subst e
          simp only [heap_lookup, ↓reduceIte, Option.some.injEq] at h
          subst x
          have ht := below ys (n + el_length y) n (by omega)
          simp [heap_filter_aux, Nat.add_zero,
            show n ∈ HOL.INSERT n HOL.EMPTY from Or.inl rfl, ht]
        · by_cases hl : e < el_length y
          · simp [heap_lookup, he, hl] at h
          · simp only [heap_lookup, he, hl, ↓reduceIte] at h
            have hn : ¬ n ∈ HOL.INSERT (n + e) HOL.EMPTY := by
              change ¬ (n = n + e ∨ False)
              simp only [or_false]
              omega
            simp only [heap_filter_aux, if_neg hn, List.nil_append]
            have hi := ih (e - el_length y) x (n + el_length y) h
            simpa [show n + el_length y + (e - el_length y) = n + e by omega] using hi
  simpa [heap_filter] using single heap e x 0 h

theorem finite_delete {α : Type} (s : HOL.set α) (e : α) (h : FINITE s) :
    FINITE (HOL.DELETE s e) := by
  induction h with
  | empty =>
      have he : HOL.DELETE (HOL.EMPTY : HOL.set α) e = HOL.EMPTY := by
        funext x
        simp [HOL.DELETE, HOL.EMPTY]
      rw [he]
      exact FINITE.empty
  | insert x s hs ih =>
      by_cases hx : x = e
      · subst x
        have he : HOL.DELETE (HOL.INSERT e s) e = HOL.DELETE s e := by
          funext q
          simp [HOL.DELETE, HOL.INSERT]
          intro hn heq
          exact (hn heq).elim
        rw [he]
        exact ih
      · have he : HOL.DELETE (HOL.INSERT x s) e = HOL.INSERT x (HOL.DELETE s e) := by
          funext q
          apply propext
          change ((q = x ∨ s q) ∧ q ≠ e) ↔ (q = x ∨ (s q ∧ q ≠ e))
          constructor
          · rintro ⟨h | h, hn⟩
            · exact Or.inl h
            · exact Or.inr ⟨h, hn⟩
          · rintro (rfl | ⟨h, hn⟩)
            · exact ⟨Or.inl rfl, hx⟩
            · exact ⟨Or.inr h, hn⟩
        rw [he]
        exact FINITE.insert x _ ih

end Aux.M12PartG

namespace gc_shared
open HOL
/- HOL4: ∀ha heap0. heaps_similar heap0 (ha ++ DataElement ys l d::hb) ⇒ heaps_similar heap0 (ha ++ [ForwardPointer (heap_length (h1 ++ h2)) u l] ++ hb) -/
theorem heaps_similar_lemma {α β γ δ : Type} (ha hb : List (heap_element α β)) (heap0 : List (heap_element α β)) (ys : List (heap_address α)) (l : Nat) (d : β) (h1 h2 : List (heap_element γ δ)) (u : α) : heaps_similar heap0 (ha ++ .DataElement ys l d :: hb) → heaps_similar heap0 (ha ++ [.ForwardPointer (heap_length (h1 ++ h2)) u l] ++ hb) := by
  induction ha generalizing heap0 with
  | nil =>
      cases heap0 with
      | nil => simp [heaps_similar, LIST_REL]
      | cons x xs =>
          simp only [List.nil_append, List.cons_append, heaps_similar, LIST_REL]
          intro h
          have hx : heap_element.DataElement ys l d = x := by
            simpa [isForwardPointer] using h.1
          subst x
          exact ⟨by simp [isForwardPointer, el_length, isDataElement], h.2⟩
  | cons a ha ih =>
      cases heap0 with
      | nil => simp [heaps_similar, LIST_REL]
      | cons x xs =>
          intro h
          exact ⟨h.1, ih xs h.2⟩
/- HOL4: ∀h1 n h2. heap_split n (h1 ++ h2) = if ... -/
theorem heap_split_APPEND_if {α β : Type} (h1 h2 : List (heap_element α β)) (n : Nat) : heap_split n (h1 ++ h2) = if n < heap_length h1 then (heap_split n h1).map (fun q => (q.1, q.2 ++ h2)) else (heap_split (n - heap_length h1) h2).map (fun q => (h1 ++ q.1, q.2)) := by
  induction h1 generalizing n with
  | nil => simp [heap_length]
  | cons x xs ih =>
      have hlen := _root_.Aux.M12PartG.heap_length_cons x xs
      have hp := el_length_GT_0 x
      by_cases hn : n = 0
      · subst n
        have hpos : 0 < heap_length (x :: xs) := by omega
        simp [heap_split_0, hpos]
      · by_cases hl : n < el_length x
        · have hlt : n < heap_length (x :: xs) := by omega
          simp [heap_split, hn, hl, hlt]
        · have hc : (n < heap_length (x :: xs)) ↔ (n - el_length x < heap_length xs) := by omega
          have hs : n - heap_length (x :: xs) = n - el_length x - heap_length xs := by omega
          simp only [List.cons_append, heap_split, hn, hl, ↓reduceIte]
          rw [ih]
          by_cases ht : n - el_length x < heap_length xs
          · simp only [ht, hc, ↓reduceIte]
            cases hh : heap_split (n - el_length x) xs <;> simp [hh]
          · simp only [ht, hc, ↓reduceIte, hs]
            cases hh : heap_split (n - el_length x - heap_length xs) h2 <;> simp [hh]
/- HOL4: heaps_similar heap0 heap1 ∧ isSomeDataElement (heap_lookup ptr heap0) ⇒ isSomeDataOrForward (heap_lookup ptr heap1) -/
theorem heap_similar_Data_IMP_DataOrForward {α β : Type} : ∀ (heap0 heap1 : List (heap_element α β)) (ptr : Nat), heaps_similar heap0 heap1 ∧ isSomeDataElement (heap_lookup ptr heap0) → isSomeDataOrForward (heap_lookup ptr heap1) := by
  intro heap0
  induction heap0 with
  | nil => intro heap1 ptr h; simpa [heap_lookup, isSomeDataElement] using h.2
  | cons x xs ih =>
      intro heap1 ptr h
      cases heap1 with
      | nil => simp [heaps_similar, LIST_REL] at h
      | cons y ys =>
          have he := _root_.Aux.M12PartG.similar_head_length x y h.1.1
          by_cases hp : ptr = 0
          · subst ptr
            rcases h.2 with ⟨vs, l, d, hx⟩
            simp only [heap_lookup, ↓reduceIte, Option.some.injEq] at hx
            subst x
            by_cases hf : isForwardPointer y
            · cases y with
              | Unused n => simp [isForwardPointer] at hf
              | DataElement vs l d => simp [isForwardPointer] at hf
              | ForwardPointer p u l =>
                  exact Or.inl ⟨p, u, l, by simp [heap_lookup]⟩
            · have hy : y = .DataElement vs l d := by simpa [hf] using h.1.1
              subst y
              exact Or.inr ⟨vs, l, d, by simp [heap_lookup]⟩
          · by_cases hl : ptr < el_length x
            · simp [isSomeDataElement, heap_lookup, hp, hl] at h
            · have hly : ¬ ptr < el_length y := by omega
              have ht : isSomeDataElement (heap_lookup (ptr - el_length x) xs) := by
                simpa [heap_lookup, hp, hl] using h.2
              simpa [heap_lookup, hp, hly, he] using ih ys (ptr - el_length x) ⟨h.1.2, ht⟩
/- HOL4: heaps_similar heap0 (ha ++ DataElement ys l d::hb) ⇒ ∃ha0 hb0. heap0 = ha0 ++ DataElement ys l d::hb0 ∧ heap_length ha = heap_length ha0 -/
theorem heap_similar_Data_IMP {α β : Type} (heap0 ha hb : List (heap_element α β)) (ys : List (heap_address α)) (l : Nat) (d : β) : heaps_similar heap0 (ha ++ .DataElement ys l d :: hb) → ∃ ha0 hb0, heap0 = ha0 ++ .DataElement ys l d :: hb0 ∧ heap_length ha = heap_length ha0 := by
  induction ha generalizing heap0 with
  | nil =>
      cases heap0 with
      | nil => simp [heaps_similar, LIST_REL]
      | cons x xs =>
          intro h
          have hx : heap_element.DataElement ys l d = x := by
            simpa [isForwardPointer] using h.1
          subst x
          exact ⟨[], xs, rfl, rfl⟩
  | cons y ha ih =>
      cases heap0 with
      | nil => simp [heaps_similar, LIST_REL]
      | cons x xs =>
          intro h
          obtain ⟨ha0, hb0, hs, hl⟩ := ih xs h.2
          have he := _root_.Aux.M12PartG.similar_head_length x y h.1
          refine ⟨x :: ha0, hb0, by simp [hs], ?_⟩
          simp only [_root_.Aux.M12PartG.heap_length_cons, hl, he]
/- HOL4: ∀heap a b h1 h2 h3. heap_segment (a,b) heap = SOME (h1,h2,h3) ⇒ ... -/
theorem heap_segment_IMP {α β : Type} : ∀ (heap : List (heap_element α β)) (a b : Nat) (h1 h2 h3 : List (heap_element α β)), heap_segment (a,b) heap = some (h1,h2,h3) → h1 ++ h2 ++ h3 = heap ∧ heap_length h1 = a ∧ heap_length (h1 ++ h2) = b ∧ heap_length h3 = heap_length heap - b := by
  intro heap a b h1 h2 h3 h
  unfold heap_segment at h
  cases hs : heap_split a heap with
  | none => simp [hs] at h
  | some q =>
      rcases q with ⟨p, rest⟩
      by_cases hba : b < a
      · simp [hs, hba] at h
      · simp only [hs, hba, ↓reduceIte] at h
        cases ht : heap_split (b - heap_length p) rest with
        | none => simp [ht] at h
        | some q =>
            rcases q with ⟨q, r⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have hp := heap_split_heap_length heap p rest a hs
            have hq := heap_split_heap_length rest q r (b - heap_length p) ht
            have hall : p ++ q ++ r = heap := by
              rw [List.append_assoc, hq.2.2, hp.2.2]
            have hlen := congrArg heap_length hall
            simp only [heap_length_APPEND] at hlen ⊢
            exact ⟨hall, hp.1, by omega, by omega⟩
/- HOL4: ∀s t f heap heap2. BIJ f s t ∧ FINITE s ∧ FINITE t ∧ (...) ⇒ heap_length (heap_filter t heap2) = heap_length (heap_filter s heap) -/
theorem heap_length_heap_filter_eq {α β γ : Type} : ∀ (s t : HOL.set Nat) (f : Nat → Nat) (heap : List (heap_element α β)) (heap2 : List (heap_element γ β)), BIJ f s t ∧ FINITE s ∧ FINITE t ∧ (∀ i, i ∈ s → ∃ xs xs2 l d, heap_lookup i heap = some (.DataElement xs l d) ∧ heap_lookup (f i) heap2 = some (.DataElement xs2 l d)) → heap_length (heap_filter t heap2) = heap_length (heap_filter s heap) := by
  intro s t f heap heap2 h
  rcases h with ⟨hb, hs, ht, hd⟩
  induction hs generalizing t with
  | empty =>
      have he : t = HOL.EMPTY := by
        funext q
        apply propext
        constructor
        · intro hq
          obtain ⟨i, hi, _⟩ := hb.2.2 q hq
          exact hi.elim
        · exact False.elim
      rw [he, heap_filter_EMPTY, heap_filter_EMPTY]
      rfl
  | insert e s hs ih =>
      by_cases he : e ∈ s
      · have heq : HOL.INSERT e s = s := by
          funext q
          apply propext
          change (q = e ∨ s q) ↔ s q
          exact ⟨fun h => h.elim (fun h => h ▸ he) id, Or.inr⟩
        rw [heq] at hb hd ⊢
        exact ih t hb ht hd
      · let t' := HOL.DELETE t (f e)
        have hbij : BIJ f s t' := by
          have hmap : ∀ x, s x → t' (f x) := by
            intro x hx
            refine ⟨hb.1.1 x (Or.inr hx), ?_⟩
            intro heq
            have hxe := hb.1.2 x e (Or.inr hx) (Or.inl rfl) heq
            exact he (hxe ▸ hx)
          refine ⟨⟨hmap, fun x y hx hy hxy => hb.1.2 x y (Or.inr hx) (Or.inr hy) hxy⟩,
            hmap, ?_⟩
          intro y hy
          obtain ⟨x, hx, hxy⟩ := hb.2.2 y hy.1
          rcases hx with hx | hx
          · subst x
            exact (hy.2 hxy.symm).elim
          · exact ⟨x, hx, hxy⟩
        have hte : ¬ f e ∈ t' := fun h => h.2 rfl
        have hteq : t = HOL.INSERT (f e) t' := by
          funext q
          apply propext
          change t q ↔ (q = f e ∨ (t q ∧ q ≠ f e))
          constructor
          · intro hq
            by_cases hqe : q = f e
            · exact Or.inl hqe
            · exact Or.inr ⟨hq, hqe⟩
          · rintro (rfl | hq)
            · exact hb.1.1 e (Or.inl rfl)
            · exact hq.1
        have hi := ih t' hbij (_root_.Aux.M12PartG.finite_delete t (f e) ht)
          (fun i hi => hd i (Or.inr hi))
        obtain ⟨xs, xs2, l, d, hl, hr⟩ := hd e (Or.inl rfl)
        rw [hteq, _root_.Aux.M12PartG.filter_insert_length (f e) t' hte,
          _root_.Aux.M12PartG.filter_insert_length e s he,
          _root_.Aux.M12PartG.filter_singleton_lookup heap e _ hl,
          _root_.Aux.M12PartG.filter_singleton_lookup heap2 (f e) _ hr, hi]
        rfl
/- HOL4: ∀heap. ~(e IN s) ==> heap_length (heap_filter (e INSERT s) heap) = heap_length (heap_filter {e} heap) + heap_length (heap_filter s heap) -/
theorem heap_length_heap_filter_INSERT {α β : Type} (e : Nat) (s : HOL.set Nat) : ∀ heap : List (heap_element α β), ¬ e ∈ s → heap_length (heap_filter (HOL.INSERT e s) heap) = heap_length (heap_filter (HOL.INSERT e HOL.EMPTY) heap) + heap_length (heap_filter s heap) := by
  intro heap he
  exact _root_.Aux.M12PartG.filter_insert_length e s he heap
/- HOL4: ∀heap n. 0 < n ==> heap_filter_aux n {0} heap = [] -/
theorem heap_filter_aux_SING_ZERO {α β : Type} : ∀ (heap : List (heap_element α β)) (n : Nat), 0 < n → heap_filter_aux n (HOL.INSERT 0 HOL.EMPTY) heap = [] := by
  intro heap
  induction heap with
  | nil => simp [heap_filter_aux]
  | cons x xs ih =>
    intro n hn
    have hmem : ¬ n ∈ (HOL.INSERT 0 HOL.EMPTY : HOL.set Nat) := by
      change ¬ (n = 0 ∨ False)
      intro h
      cases h with
      | inl h0 => exact (Nat.ne_of_gt hn) h0
      | inr hf => exact hf.elim
    simp [heap_filter_aux, hmem, ih (n + el_length x) (by omega)]
/- HOL4: ∀heap e x. heap_lookup e heap = SOME x ==> heap_filter {e} heap = [x] -/
theorem heap_lookup_IMP_heap_filter {α β : Type} : ∀ (heap : List (heap_element α β)) (e : Nat) (x : heap_element α β), heap_lookup e heap = some x → heap_filter (HOL.INSERT e HOL.EMPTY) heap = [x] := by
  intro heap e x h
  exact _root_.Aux.M12PartG.filter_singleton_lookup heap e x h
/- HOL4: ∀n heap x. heap_length (heap_filter_aux n (x UNION heap_addresses n heap) heap) = heap_length heap -/
theorem heap_length_heap_filter_aux {α β : Type} : ∀ (n : Nat) (heap : List (heap_element α β)) (x : HOL.set Nat), heap_length (heap_filter_aux n (HOL.UNION x (heap_addresses n heap)) heap) = heap_length heap := by
  intro n heap x
  have hc : HOL.UNION x (heap_addresses n heap) = HOL.UNION (heap_addresses n heap) x := by
    funext q
    exact propext (Or.comm)
  rw [hc, heap_filter_aux_heap_addresses_UNION]

end gc_shared
