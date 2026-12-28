import CakeML.Compiler.Backend.Gc.GenGcDefs
import CakeML.Prelude.RichList
import CakeML.Replay.GenGcProofs1

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace gen_gc
open HOL
open gc_shared (ADDR_APPLY ADDR_MAP DataElement ForwardPointer Pointer el_length empty_state gc_forward_ptr gc_related gc_state heap_address heap_addresses heap_element heap_expand heap_filter heap_length heap_lookup heap_map heap_map1 heap_ok heaps_similar isDataElement isForwardPointer isSomeDataElement isSomeDataOrForward reachable_addresses roots_ok)

/- HOL4: ∀x x' state state'.
    gc_move conf state x = (x',state') ⇒
    state.h1 = state'.h1 ∧ state.r3 = state'.r3 ∧ state.r2 = state'.r2 ∧ state.r1 = state'.r1 ∧ state.h2 ≼ state'.h2 ∧ IS_SUFFIX state'.r4 state.r4 -/
theorem gc_move_IMP {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf β) (x : heap_address α) (x' : heap_address α) (state : gc_state α β) (state' : gc_state α β) :
    gc_move conf state x = (x', state') →
      gc_state.h1 state = gc_state.h1 state' ∧
        gc_state.r3 state = gc_state.r3 state' ∧
          gc_state.r2 state = gc_state.r2 state' ∧
            gc_state.r1 state = gc_state.r1 state' ∧
              isPREFIX (gc_state.h2 state) (gc_state.h2 state') ∧ IS_SUFFIX (gc_state.r4 state') (gc_state.r4 state) := by replayed

/- HOL4: ∀xs xs' state state'.
    gc_move_list conf state xs = (xs',state') ⇒
    state.h1 = state'.h1 ∧ state.r3 = state'.r3 ∧ state.r2 = state'.r2 ∧ state.r1 = state'.r1 ∧ state.h2 ≼ state'.h2 ∧
    IS_SUFFIX state'.r4 state.r4 -/
theorem gc_move_list_IMP {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') →
      gc_state.h1 state = gc_state.h1 state' ∧
        gc_state.r3 state = gc_state.r3 state' ∧
          gc_state.r2 state = gc_state.r2 state' ∧
            gc_state.r1 state = gc_state.r1 state' ∧
              isPREFIX (gc_state.h2 state) (gc_state.h2 state') ∧ IS_SUFFIX (gc_state.r4 state') (gc_state.r4 state) := by replayed

/- HOL4: ∀ptr. heap_map 0 (ha ⧺ ForwardPointer ptr a l::hb) = (heap_map 0 (ha ⧺ DataElement ys l d::hb))⟨heap_length ha ↦ ptr⟩ -/
theorem heap_map_ForwardPointer_lemma {β α : Type} [Nonempty β] [Nonempty α] (ha : List (heap_element α β)) (a : α) (l : Nat) (hb : List (heap_element α β)) (ys : List (heap_address α)) (d : β) (ptr : Nat) :
    heap_map 0 (APPEND ha (heap_element.ForwardPointer ptr a l :: hb)) =
      FUPDATE (heap_map 0 (APPEND ha (heap_element.DataElement ys l d :: hb))) (heap_length ha, ptr) := by replayed

/- HOL4: ∀ha ptr. isSomeDataOrForward (heap_lookup ptr (ha ⧺ DataElement ys l d::hb)) ⇔ isSomeDataOrForward (heap_lookup ptr (ha ⧺ ForwardPointer a u l::hb)) -/
theorem isSomeDataOrForward_lemma {β α : Type} [Nonempty β] [Nonempty α] (ys : List (heap_address α)) (l : Nat) (d : β) (hb : List (heap_element α β)) (a : Nat) (u : α) (ha : List (heap_element α β)) (ptr : Nat) :
    isSomeDataOrForward (heap_lookup ptr (APPEND ha (heap_element.DataElement ys l d :: hb))) =
      isSomeDataOrForward (heap_lookup ptr (APPEND ha (heap_element.ForwardPointer a u l :: hb))) := by replayed

/- HOL4: ∀xs n. n + heap_length xs ∉ heap_addresses n xs -/
theorem NOT_IN_heap_addresses {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (n : Nat) :
    ¬IN (n + heap_length xs) (heap_addresses n xs) := by
  intro h
  exact Nat.lt_irrefl _ (gc_shared.heap_addresses_LESS_heap_length xs n _ h)

/- HOL4: ∀xs m n. m < n ⇒ m ∉ heap_addresses n xs -/
theorem NOT_IN_heap_addresses_less {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (m : Nat) (n : Nat) :
    m < n → ¬IN m (heap_addresses n xs) := by replayed

/- HOL4: ∀xs m n p. heap_length xs + p ≤ m ⇒ m ∉ heap_addresses p xs -/
theorem NOT_IN_heap_addresses_gt {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (m : Nat) (n : γ) (p : Nat) :
    heap_length xs + p ≤ m → ¬IN m (heap_addresses p xs) := by replayed

/- HOL4: ∀x xs. heap_length (x::xs) = el_length x + heap_length xs -/
theorem heap_length_CONS {β α : Type} [Nonempty β] [Nonempty α] (x : heap_element α β) (xs : List (heap_element α β)) :
    heap_length (x :: xs) = el_length x + heap_length xs := by replayed

/- HOL4: ∀xs x ys l. heap_length xs = l ⇒ heap_lookup l (xs ++ x::ys) = SOME x -/
theorem heap_lookup_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (x : heap_element α β) (ys : List (heap_element α β)) (l : Nat) :
    heap_length xs = l → heap_lookup l (APPEND xs (x :: ys)) = some x := by replayed

/- HOL4: ∀j xs ys.
    heap_lookup j (xs ++ ys) = if j < heap_length xs then heap_lookup j xs else heap_lookup (j − heap_length xs) ys -/
theorem heap_lookup_APPEND {α β : Type} [Nonempty α] [Nonempty β] (j : Nat) (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    heap_lookup j (APPEND xs ys) = if j < heap_length xs then heap_lookup j xs else heap_lookup (j - heap_length xs) ys := by replayed

/- HOL4: ∀b1 b2 x1 x2 y1 y2. (b1 ⇔ b2) ∧ (b1 ⇒ x1 = x2) ∧ (¬b1 ⇒ y1 = y2) ⇒ (if b1 then x1 else y1) = if b2 then x2 else y2 -/
theorem IMP_if_equal {α : Type} [Nonempty α] (b1 : Prop) (b2 : Prop) (x1 : α) (x2 : α) (y1 : α) (y2 : α) :
    b1 = b2 ∧ (b1 → x1 = x2) ∧ (¬b1 → y1 = y2) → (if b1 then x1 else y1) = if b2 then x2 else y2 := by replayed

/- HOL4: ∀l. heap_length (heap_expand l) = l -/
theorem heap_length_heap_expand {β α : Type} [Nonempty β] [Nonempty α] (l : Nat) :
    heap_length (heap_expand l : List (heap_element α β)) = l := by replayed

/- HOL4: ∀xs. (∀p d. MEM (Pointer p d) xs ⇒ f p = g p) ⇒ ADDR_MAP f xs = ADDR_MAP g xs -/
theorem ADDR_MAP_EQ {α : Type} [Nonempty α] (f : Nat → Nat) (g : Nat → Nat) (xs : List (heap_address α)) :
    (∀ (p : Nat) (d : α), MEM (heap_address.Pointer p d) xs → f p = g p) → ADDR_MAP f xs = ADDR_MAP g xs := by replayed

/- HOL4: ∀ha heap0 hb ptr ys l d a l. heaps_similar heap0 (ha ⧺ [DataElement ys l d] ⧺ hb) ⇒ heaps_similar heap0 (ha ⧺ [ForwardPointer ptr a l] ⧺ hb) -/
theorem heaps_similar_lemma {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (ha : List (heap_element α β)) (heap0 : List (heap_element α β)) (hb : List (heap_element α β)) (ptr : Nat) (ys : List (heap_address α)) (l : γ) (d : β) (a : α) :
    ∀ (l : Nat),
      heaps_similar heap0 (APPEND (APPEND ha [heap_element.DataElement ys l d]) hb) →
        heaps_similar heap0 (APPEND (APPEND ha [heap_element.ForwardPointer ptr a l]) hb) := by
  intro k
  induction ha generalizing heap0 with
  | nil =>
    cases heap0 with
    | nil => simp [heaps_similar, EVERY2, LIST_REL, APPEND]
    | cons h t =>
      simp only [heaps_similar, EVERY2, APPEND, List.nil_append, List.cons_append,
        LIST_REL, isForwardPointer, if_false, if_true]
      rintro ⟨rfl, ht⟩
      exact ⟨⟨rfl, ys, k, d, rfl⟩, ht⟩
  | cons h t ih =>
    cases heap0 with
    | nil => simp [heaps_similar, EVERY2, LIST_REL, APPEND]
    | cons x xs =>
      simp only [heaps_similar, EVERY2, APPEND, List.cons_append, LIST_REL]
      exact fun ⟨hx, ht⟩ => ⟨hx, ih xs ht⟩

/- HOL4: ∀x state.
    gc_inv conf state heap0 roots0 ∧
    (∀ptr u. x = Pointer ptr u ⇒ isSomeDataOrForward (heap_lookup ptr state.heap) ∧ reachable_addresses roots0 heap0 ptr) ⇒
    ∃state'.
      gc_move conf state x = (ADDR_APPLY (heap_map1 state'.heap) x,state') ∧
      (∀ptr u. x = Pointer ptr u ⇒ ptr ∈ FDOM (heap_map 0 state'.heap)) ∧
      (∀ptr. isSomeDataOrForward (heap_lookup ptr state.heap) ⇔ isSomeDataOrForward (heap_lookup ptr state'.heap)) ∧
      heap_map 0 state.heap ⊑ heap_map 0 state'.heap ∧ gc_inv conf state' heap0 roots0 -/
theorem gc_move_thm {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (x : heap_address α) (state : gc_state α β) :
    (gc_inv conf state heap0 roots0 ∧
        ∀ (ptr : Nat) (u : α),
          x = heap_address.Pointer ptr u →
            isSomeDataOrForward (heap_lookup ptr (gc_state.heap state)) ∧ reachable_addresses roots0 heap0 ptr) →
      ∃ state',
        gc_move conf state x = (ADDR_APPLY (heap_map1 (gc_state.heap state')) x, state') ∧
          (∀ (ptr : Nat) (u : α), x = heap_address.Pointer ptr u → IN ptr (FDOM (heap_map 0 (gc_state.heap state')))) ∧
            (∀ (ptr : Nat),
                isSomeDataOrForward (heap_lookup ptr (gc_state.heap state)) =
                  isSomeDataOrForward (heap_lookup ptr (gc_state.heap state'))) ∧
              SUBMAP (heap_map 0 (gc_state.heap state)) (heap_map 0 (gc_state.heap state')) ∧
                gc_inv conf state' heap0 roots0 := by replayed

/- HOL4: gc_move conf state y =
  (let
     (y',state') = gc_move conf (state with <|h2 := []; r4 := []|>) y
   in
     (y',state' with <|h2 := state.h2 ++ state'.h2; r4 := state'.r4 ++ state.r4|>)) -/
theorem gc_move_ALT {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (state : gc_state α β) (y : heap_address α) :
    gc_move conf state y =
      let (y', state') := gc_move conf { state with h2 := [], r4 := [] } y;
      (y',
        { state' with
          h2 := APPEND (gc_state.h2 state) (gc_state.h2 state'),
          r4 := APPEND (gc_state.r4 state') (gc_state.r4 state) }) := by replayed

/- HOL4: ∀xs state.
    gc_inv conf state heap0 roots0 ∧ (∀ptr u. MEM (Pointer ptr u) xs ⇒ isSomeDataOrForward (heap_lookup ptr state.heap) ∧ reachable_addresses roots0 heap0 ptr) ⇒
    ∃state'.
      gc_move_list conf state xs = (ADDR_MAP (heap_map1 state'.heap) xs,state') ∧ (∀ptr u. MEM (Pointer ptr u) xs ⇒ ptr ∈ FDOM (heap_map 0 state'.heap)) ∧
      (∀ptr. isSomeDataOrForward (heap_lookup ptr state.heap) ⇔ isSomeDataOrForward (heap_lookup ptr state'.heap)) ∧
      heap_map 0 state.heap ⊑ heap_map 0 state'.heap ∧ gc_inv conf state' heap0 roots0 -/
theorem gc_move_list_thm {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf β) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (xs : List (heap_address α)) (state : gc_state α β) :
    (gc_inv conf state heap0 roots0 ∧
        ∀ (ptr : Nat) (u : α),
          MEM (heap_address.Pointer ptr u) xs →
            isSomeDataOrForward (heap_lookup ptr (gc_state.heap state)) ∧ reachable_addresses roots0 heap0 ptr) →
      ∃ state',
        gc_move_list conf state xs = (ADDR_MAP (heap_map1 (gc_state.heap state')) xs, state') ∧
          (∀ (ptr : Nat) (u : α),
              MEM (heap_address.Pointer ptr u) xs → IN ptr (FDOM (heap_map 0 (gc_state.heap state')))) ∧
            (∀ (ptr : Nat),
                isSomeDataOrForward (heap_lookup ptr (gc_state.heap state)) =
                  isSomeDataOrForward (heap_lookup ptr (gc_state.heap state'))) ∧
              SUBMAP (heap_map 0 (gc_state.heap state)) (heap_map 0 (gc_state.heap state')) ∧
                gc_inv conf state' heap0 roots0 := by replayed

/- HOL4: ∀ys state.
    gc_move_list conf state ys =
    (let
       (ys',state') = gc_move_list conf (state with <|h2 := []; r4 := []|>) ys
     in
       (ys',state' with <|h2 := state.h2 ++ state'.h2; r4 := state'.r4 ++ state.r4|>)) -/
theorem gc_move_list_ALT {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (ys : List (heap_address α)) (state : gc_state α β) :
    gc_move_list conf state ys =
      let (ys', state') := gc_move_list conf { state with h2 := [], r4 := [] } ys;
      (ys',
        { state' with
          h2 := APPEND (gc_state.h2 state) (gc_state.h2 state'),
          r4 := APPEND (gc_state.r4 state') (gc_state.r4 state) }) := by replayed

/- HOL4: ∀ys state. gc_move_list conf state ys = (ys',state') ⇒ ∃h2' r4'. state'.h2 = state.h2 ⧺ h2' ∧ state'.r4 = r4' ⧺ state.r4 -/
theorem gc_move_list_APPEND_lemma {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf β) (ys' : List (heap_address α)) (state' : gc_state α β) (ys : List (heap_address α)) (state : gc_state α β) :
    gc_move_list conf state ys = (ys', state') →
      ∃ h2' r4', gc_state.h2 state' = APPEND (gc_state.h2 state) h2' ∧ gc_state.r4 state' = APPEND r4' (gc_state.r4 state) := by
  induction ys generalizing state ys' state' with
  | nil =>
    simp only [gc_move_list, Prod.mk.injEq]
    rintro ⟨_, rfl⟩
    exact ⟨[], [], (List.append_nil _).symm, rfl⟩
  | cons x xs ih =>
    obtain ⟨y, s, he⟩ := show ∃ y s, gc_move conf state x = (y,s) from ⟨_,_,rfl⟩
    have hs : ∃ a b, s.h2 = APPEND state.h2 a ∧ s.r4 = APPEND b state.r4 := by
      cases x <;> simp only [gc_move] at he
      all_goals
        repeat' first | split at he | (simp only [Prod.mk.injEq] at he; obtain ⟨_, rfl⟩ := he)
      all_goals
        first
        | exact ⟨[], [], (List.append_nil _).symm, rfl⟩
        | exact ⟨[_], [], rfl, rfl⟩
        | exact ⟨[], [_], (List.append_nil _).symm, rfl⟩
    obtain ⟨a,b,ha,hb⟩ := hs
    obtain ⟨zs, t, ht⟩ := show ∃ zs t, gc_move_list conf s xs = (zs,t) from ⟨_,_,rfl⟩
    simp only [gc_move_list, he, ht, Prod.mk.injEq]
    rintro ⟨_, rfl⟩
    obtain ⟨c,d,hc,hd⟩ := ih zs t s ht
    exact ⟨a ++ c, d ++ b, by simp [hc, ha, APPEND], by simp [hd, hb, APPEND]⟩

/- HOL4: ∀xs ys n. heap_addresses n (xs ⧺ ys) = heap_addresses n xs ∪ heap_addresses (n + heap_length xs) ys -/
theorem heap_addresses_APPEND {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (ys : List (heap_element α β)) (n : Nat) :
    heap_addresses n (APPEND xs ys) = UNION (heap_addresses n xs) (heap_addresses (n + heap_length xs) ys) := by replayed

/- HOL4: ∀xs ys n j. j ∈ heap_addresses n (xs ⧺ ys) ⇒ j ∈ heap_addresses n xs ∨ j ∈ heap_addresses (n + heap_length xs) ys -/
theorem heap_addresses_APPEND_IN {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (ys : List (heap_element α β)) (n : Nat) (j : Nat) :
    IN j (heap_addresses n (APPEND xs ys)) → IN j (heap_addresses n xs) ∨ IN j (heap_addresses (n + heap_length xs) ys) := by
  rw [APPEND, gc_shared.heap_addresses_APPEND]
  exact fun h => h

/- HOL4: ∀ys xs j. heap_length (xs ⧺ ys) ≤ j + heap_length ys ⇒ heap_lookup j (xs ⧺ ys) = heap_lookup (j − heap_length xs) ys -/
theorem GREATER_IMP_heap_lookup {β α : Type} [Nonempty β] [Nonempty α] (ys : List (heap_element α β)) (xs : List (heap_element α β)) (j : Nat) :
    heap_length (APPEND xs ys) ≤ j + heap_length ys → heap_lookup j (APPEND xs ys) = heap_lookup (j - heap_length xs) ys := by
  intro h
  rw [APPEND, gc_shared.heap_length_APPEND] at h
  exact gc_shared.NOT_LESS_IMP_heap_lookup xs j ys (by omega)

/- HOL4: ∀x n y. heap_lookup n x = SOME y ⇒ MEM y x -/
theorem heap_lookup_IMP_MEM {α β : Type} [Nonempty α] [Nonempty β] (x : List (heap_element α β)) (n : Nat) (y : heap_element α β) :
    heap_lookup n x = some y → MEM y x := by replayed

/- HOL4: ∀h1 h2 ptr. heaps_similar h1 h2 ∧ isSomeDataElement (heap_lookup ptr h1) ⇒ isSomeDataOrForward (heap_lookup ptr h2) -/
theorem heaps_similar_lemma_2 {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (ptr : Nat) :
    heaps_similar h1 h2 ∧ isSomeDataElement (heap_lookup ptr h1) → isSomeDataOrForward (heap_lookup ptr h2) := by replayed

/- HOL4: ∀s h j. BIJ (heap_map1 h) (FDOM (heap_map 0 h)) s ∧ j ∈ s ⇒ ∃i. FLOOKUP (heap_map 0 h) i = SOME j -/
theorem BIJ_IMP_FLOOKUP_SOME {α β : Type} [Nonempty α] [Nonempty β] (s : Nat → Prop) (h : List (heap_element α β)) (j : Nat) :
    BIJ (heap_map1 h) (FDOM (heap_map 0 h)) s ∧ IN j s → ∃ i, FLOOKUP (heap_map 0 h) i = some j := by replayed

/- HOL4: ∀xs n x j. heap_lookup j xs = SOME x ⇒ n + j ∈ heap_addresses n xs -/
theorem heap_lookup_IMP_heap_addresses_GEN {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (n : Nat) (x : heap_element α β) (j : Nat) :
    heap_lookup j xs = some x → IN (n + j) (heap_addresses n xs) := by replayed

/- HOL4: ∀state xs l d ptr u.
    gc_inv conf state heap0 roots0 ∧ (MEM (DataElement xs l d) state.h2 ∨ MEM (DataElement xs l d) state.r2) ∧ MEM (Pointer ptr u) xs ⇒
    isSomeDataOrForward (heap_lookup ptr state.heap) -/
theorem pointers_ok {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf β) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (state : gc_state α β) (xs : List (heap_address α)) (l : Nat) (d : β) (ptr : Nat) (u : α) :
    gc_inv conf state heap0 roots0 ∧
        (MEM (heap_element.DataElement xs l d) (gc_state.h2 state) ∨
            MEM (heap_element.DataElement xs l d) (gc_state.r2 state)) ∧
          MEM (heap_address.Pointer ptr u) xs →
      isSomeDataOrForward (heap_lookup ptr (gc_state.heap state)) := by replayed

/- HOL4: ∀i ptr u xs l d.
    reachable_addresses roots0 heap0 i ∧ MEM (Pointer ptr u) xs ∧ heap_lookup i heap0 = SOME (DataElement xs l d) ⇒
    reachable_addresses roots0 heap0 ptr -/
theorem IMP_reachable_addresses {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (roots0 : List (heap_address γ)) (heap0 : List (heap_element α β)) (i : Nat) (ptr : Nat) (u : α) (xs : List (heap_address α)) (l : Nat) (d : β) :
    reachable_addresses roots0 heap0 i ∧
        MEM (heap_address.Pointer ptr u) xs ∧ heap_lookup i heap0 = some (heap_element.DataElement xs l d) →
      reachable_addresses roots0 heap0 ptr := by replayed

/- HOL4: ∀conf state.
    gc_inv conf state heap0 roots0 ∧ state.r3 = [] ∧ state.r2 = [] ⇒
    ∃state'.
      gc_move_data conf state = state' ∧ heap_map 0 state.heap ⊑ heap_map 0 state'.heap ∧
      gc_inv conf state' heap0 roots0 ∧ state'.h2 = [] ∧ state'.r3 = [] ∧ state'.r2 = [] -/
theorem gc_move_data_thm {α β : Type} [Nonempty α] [Nonempty β] (heap0 : List (heap_element β α)) (roots0 : List (heap_address β)) (conf : gen_gc_conf α) (state : gc_state β α) :
    gc_inv conf state heap0 roots0 ∧ gc_state.r3 state = [] ∧ gc_state.r2 state = [] →
      ∃ state',
        gc_move_data conf state = state' ∧
          SUBMAP (heap_map 0 (gc_state.heap state)) (heap_map 0 (gc_state.heap state')) ∧
            gc_inv conf state' heap0 roots0 ∧ gc_state.h2 state' = [] ∧ gc_state.r3 state' = [] ∧ gc_state.r2 state' = [] := by replayed

/- HOL4: ∀state l n b xs' t state'.
    gc_inv conf state heap0 roots0 ∧ state.r2 = DataElement l n b::t ∧ gc_move_list conf state l = (xs',state') ∧
    (∀ptr u.
       MEM (Pointer ptr u) l ⇒ isSomeDataOrForward (heap_lookup ptr state.heap) ∧ reachable_addresses roots0 heap0 ptr) ⇒
    gc_inv conf (state' with <|r3 := state'.r3 ++ [DataElement xs' n b]; r2 := t|>) heap0 roots0 -/
theorem gc_move_refs_lemma {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (state : gc_state α β) (l : List (heap_address α)) (n : Nat) (b : β) (xs' : List (heap_address α)) (t : List (heap_element α β)) (state' : gc_state α β) :
    (gc_inv conf state heap0 roots0 ∧
        gc_state.r2 state = heap_element.DataElement l n b :: t ∧
          gc_move_list conf state l = (xs', state') ∧
            ∀ (ptr : Nat) (u : α),
              MEM (heap_address.Pointer ptr u) l →
                isSomeDataOrForward (heap_lookup ptr (gc_state.heap state)) ∧ reachable_addresses roots0 heap0 ptr) →
      gc_inv conf { state' with r3 := APPEND (gc_state.r3 state') [heap_element.DataElement xs' n b], r2 := t } heap0
        roots0 := by replayed

/- HOL4: ∀conf state.
    gc_inv conf state heap0 roots0 ⇒
    ∃state'.
      gc_move_refs conf state = state' ∧ heap_map 0 state.heap ⊑ heap_map 0 state'.heap ∧
      gc_inv conf state' heap0 roots0 ∧ state'.r3 = [] ∧ state'.r2 = [] ∧
      (0 < heap_length state.r3 ⇒ heap_length state.r1 < heap_length state'.r1) -/
theorem gc_move_refs_thm {α β : Type} [Nonempty α] [Nonempty β] (heap0 : List (heap_element β α)) (roots0 : List (heap_address β)) (conf : gen_gc_conf α) (state : gc_state β α) :
    gc_inv conf state heap0 roots0 →
      ∃ state',
        gc_move_refs conf state = state' ∧
          SUBMAP (heap_map 0 (gc_state.heap state)) (heap_map 0 (gc_state.heap state')) ∧
            gc_inv conf state' heap0 roots0 ∧
              gc_state.r3 state' = [] ∧
                gc_state.r2 state' = [] ∧
                  (0 < heap_length (gc_state.r3 state) →
                    heap_length (gc_state.r1 state) < heap_length (gc_state.r1 state')) := by replayed

/- HOL4: ∀conf state state' xs ys.
    gc_move_list conf state xs = (ys,state') ⇒ heap_length state.h1 ≤ heap_length state'.h1 ∧ heap_length state.r1 ≤ heap_length state'.r1 -/
theorem gc_move_list_heap_length {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state : gc_state β α) (state' : gc_state β α) (xs : List (heap_address β)) (ys : List (heap_address β)) :
    gc_move_list conf state xs = (ys, state') →
      heap_length (gc_state.h1 state) ≤ heap_length (gc_state.h1 state') ∧
        heap_length (gc_state.r1 state) ≤ heap_length (gc_state.r1 state') := by replayed

/- HOL4: ∀conf state state'. Abbrev (state' = gc_move_data conf state) ⇒ heap_length state.h1 ≤ heap_length state'.h1 ∧ heap_length state.r1 ≤ heap_length state'.r1 -/
theorem gc_move_data_heap_length {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state : gc_state β α) (state' : gc_state β α) :
    Abbrev (state' = gc_move_data conf state) →
      heap_length (gc_state.h1 state) ≤ heap_length (gc_state.h1 state') ∧
        heap_length (gc_state.r1 state) ≤ heap_length (gc_state.r1 state') := by replayed

/- HOL4: ∀conf state state'. gc_move_refs conf state = state' ⇒ heap_length state.h1 ≤ heap_length state'.h1 ∧ heap_length state.r1 ≤ heap_length state'.r1 -/
theorem gc_move_refs_heap_length {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state : gc_state β α) (state' : gc_state β α) :
    gc_move_refs conf state = state' →
      heap_length (gc_state.h1 state) ≤ heap_length (gc_state.h1 state') ∧
        heap_length (gc_state.r1 state) ≤ heap_length (gc_state.r1 state') := by replayed

/- HOL4: ∀conf state h t.
    gc_inv conf state heap0 roots0 ∧ state.r2 = [] ∧ state.r4 = h::t ∧ state.r3 = [] ⇒ gc_inv conf (state with <|r2 := h::t; r4 := []|>) heap0 roots0 -/
theorem gc_move_loop_gc_inv {β α : Type} [Nonempty β] [Nonempty α] (heap0 : List (heap_element β α)) (roots0 : List (heap_address β)) (conf : gen_gc_conf α) (state : gc_state β α) (h : heap_element β α) (t : List (heap_element β α)) :
    gc_inv conf state heap0 roots0 ∧ gc_state.r2 state = [] ∧ gc_state.r4 state = h :: t ∧ gc_state.r3 state = [] →
      gc_inv conf { state with r4 := [], r2 := h :: t } heap0 roots0 := by replayed

/- HOL4: gc_inv conf state heap roots0 ∧ state.r4 = DataElement l n b::t ∧ MEM (Pointer ptr u) l ⇒ reachable_addresses roots0 heap ptr -/
theorem reachable_addresses_gc_inv_r4 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state : gc_state β α) (heap : List (heap_element β α)) (roots0 : List (heap_address β)) (l : List (heap_address β)) (n : Nat) (b : α) (t : List (heap_element β α)) (ptr : Nat) (u : β) :
    gc_inv conf state heap roots0 ∧
        gc_state.r4 state = heap_element.DataElement l n b :: t ∧ MEM (heap_address.Pointer ptr u) l →
      reachable_addresses roots0 heap ptr := by replayed

/- HOL4: ∀conf state clock.
    conf.limit ≤ clock + heap_length state.h1 + heap_length state.r1 ∧ state.r2 = [] ∧ state.r3 = [] ∧
    gc_inv conf state heap roots0 ⇒
    ∃state'.
      gc_move_loop conf state clock = state' ∧ heap_map 0 state.heap ⊑ heap_map 0 state'.heap ∧
      gc_inv conf state' heap roots0 ∧ state'.h2 = [] ∧ state'.r4 = [] ∧ state'.r3 = [] ∧ state'.r2 = [] -/
theorem gc_move_loop_thm {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element β α)) (roots0 : List (heap_address β)) (conf : gen_gc_conf α) (state : gc_state β α) (clock : Nat) :
    gen_gc_conf.limit conf ≤ clock + heap_length (gc_state.h1 state) + heap_length (gc_state.r1 state) ∧
        gc_state.r2 state = [] ∧ gc_state.r3 state = [] ∧ gc_inv conf state heap roots0 →
      ∃ state',
        gc_move_loop conf state clock = state' ∧
          SUBMAP (heap_map 0 (gc_state.heap state)) (heap_map 0 (gc_state.heap state')) ∧
            gc_inv conf state' heap roots0 ∧
              gc_state.h2 state' = [] ∧ gc_state.r4 state' = [] ∧ gc_state.r3 state' = [] ∧ gc_state.r2 state' = [] := by replayed

/- HOL4: heap_ok heap conf.limit ⇒
  gc_inv conf (empty_state with <|heap := heap; n := conf.limit; ok := (heap_length heap = conf.limit)|>) heap roots -/
theorem gc_inv_init {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (conf : gen_gc_conf β) (roots : List (heap_address α)) :
    heap_ok heap (gen_gc_conf.limit conf) →
      gc_inv conf
        { empty_state with n := gen_gc_conf.limit conf, ok := heap_length heap = gen_gc_conf.limit conf, heap := heap }
        heap roots := by replayed

/- HOL4: ∀conf roots heap.
    roots_ok roots heap ∧ heap_ok heap conf.limit ⇒
    ∃state.
      gen_gc conf (roots,heap) = (ADDR_MAP (heap_map1 state.heap) roots,state) ∧
      (∀ptr u. MEM (Pointer ptr u) roots ⇒ ptr ∈ FDOM (heap_map 0 state.heap)) ∧ gc_inv conf state heap roots ∧
      state.h2 = [] ∧ state.r4 = [] ∧ state.r3 = [] ∧ state.r2 = [] -/
theorem gen_gc_thm {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (roots : List (heap_address β)) (heap : List (heap_element β α)) :
    roots_ok roots heap ∧ heap_ok heap (gen_gc_conf.limit conf) →
      ∃ state,
        gen_gc conf (roots, heap) = (ADDR_MAP (heap_map1 (gc_state.heap state)) roots, state) ∧
          (∀ (ptr : Nat) (u : β),
              MEM (heap_address.Pointer ptr u) roots → IN ptr (FDOM (heap_map 0 (gc_state.heap state)))) ∧
            gc_inv conf state heap roots ∧
              gc_state.h2 state = [] ∧ gc_state.r4 state = [] ∧ gc_state.r3 state = [] ∧ gc_state.r2 state = [] := by replayed

/- HOL4: ∀xs j ys. j < heap_length xs ⇒ heap_lookup j (xs ++ ys) = heap_lookup j xs -/
theorem LESS_IMP_heap_lookup {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (j : Nat) (ys : List (heap_element α β)) :
    j < heap_length xs → heap_lookup j (APPEND xs ys) = heap_lookup j xs := by replayed

/- HOL4: ∀xs x j. heap_lookup j xs = SOME x ⇒ j ∈ heap_addresses 0 xs -/
theorem heap_lookup_IMP_heap_addresses {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (x : heap_element α β) (j : Nat) :
    heap_lookup j xs = some x → IN j (heap_addresses 0 xs) := by replayed

/- HOL4: ∀xs n ys d d1. heap_lookup n xs = SOME d ∧ heap_lookup n (xs ⧺ ys) = SOME d1 ⇒ d1 = d -/
theorem heap_lookup_AND_APPEND_IMP {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (n : Nat) (ys : List (heap_element α β)) (d : heap_element α β) (d1 : heap_element α β) :
    heap_lookup n xs = some d ∧ heap_lookup n (APPEND xs ys) = some d1 → d1 = d := by
  rintro ⟨hx, hxy⟩
  exact Option.some.inj (hxy.symm.trans (gc_shared.heap_lookup_EXTEND xs n ys d hx))

/- HOL4: ∀n xs ys d d1. heap_lookup n ys = SOME d ∧ heap_lookup (heap_length xs + n) (xs ⧺ ys) = SOME d1 ⇒ d1 = d -/
theorem heap_lookup_AND_PREPEND_IMP {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (xs : List (heap_element α β)) (ys : List (heap_element α β)) (d : heap_element α β) (d1 : heap_element α β) :
    heap_lookup n ys = some d ∧ heap_lookup (heap_length xs + n) (APPEND xs ys) = some d1 → d1 = d := by
  rintro ⟨hy, hxy⟩
  rw [APPEND, gc_shared.NOT_LESS_IMP_heap_lookup xs _ ys (by omega),
    Nat.add_sub_cancel_left, hy] at hxy
  exact Option.some.inj hxy.symm

/- HOL4: ∀n. ¬MEM (DataElement xs l d) (heap_expand n) -/
theorem MEM_heap_expand_FALSE {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_address α)) (l : Nat) (d : β) (n : Nat) :
    ¬MEM (heap_element.DataElement xs l d) (heap_expand n) := by replayed

/- HOL4: ∀n. FILTER isForwardPointer (heap_expand n) = [] -/
theorem FILTER_isForward_heap_expand_lemma {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) :
    (FILTER isForwardPointer (heap_expand n) : List (heap_element α β)) = [] := by replayed

/- HOL4: heap_lookup j ys = SOME z ⇒ heap_lookup (j + heap_length [x]) (x::ys) = SOME z -/
theorem heap_lookup_CONS_IMP {β α : Type} [Nonempty β] [Nonempty α] (j : Nat) (ys : List (heap_element α β)) (z : heap_element α β) (x : heap_element α β) :
    heap_lookup j ys = some z → heap_lookup (j + heap_length [x]) (x :: ys) = some z := by replayed

/- HOL4: ∀xs j ys z. heap_lookup j ys = SOME z ⇒ heap_lookup (heap_length xs + j) (xs ⧺ ys) = SOME z -/
theorem heap_lookup_PREPEND_EXTEND {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (j : Nat) (ys : List (heap_element α β)) (z : heap_element α β) :
    heap_lookup j ys = some z → heap_lookup (heap_length xs + j) (APPEND xs ys) = some z := by replayed

/- HOL4: ∀conf roots heap.
    roots_ok roots heap ∧ heap_ok heap conf.limit ⇒
    ∃state roots' heap'.
      heap' = state.h1 ++ heap_expand state.n ++ state.r1 ∧ gen_gc conf (roots,heap) = (roots',state) ∧ state.ok ∧
      state.a = heap_length state.h1 ∧ roots_ok roots' heap' ∧ heap_ok heap' conf.limit -/
theorem gen_gc_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) :
    roots_ok roots heap ∧ heap_ok heap (gen_gc_conf.limit conf) →
      ∃ state roots' heap',
        heap' = APPEND (APPEND (gc_state.h1 state) (heap_expand (gc_state.n state))) (gc_state.r1 state) ∧
          gen_gc conf (roots, heap) = (roots', state) ∧
            gc_state.ok state ∧
              gc_state.a state = heap_length (gc_state.h1 state) ∧
                roots_ok roots' heap' ∧ heap_ok heap' (gen_gc_conf.limit conf) := by replayed

/- HOL4: ∀heap n k. n ∈ heap_addresses k heap ⇒ k ≤ n ∧ n < k + heap_length heap -/
theorem IN_heap_addresses_LESS {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (n : Nat) (k : Nat) :
    IN n (heap_addresses k heap) → k ≤ n ∧ n < k + heap_length heap := by replayed

/- HOL4: ∀xs n ys x. heap_lookup n xs = SOME x ⇒ heap_lookup n (xs ++ ys) = SOME x -/
theorem heap_lookup_EXTEND {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (n : Nat) (ys : List (heap_element α β)) (x : heap_element α β) :
    heap_lookup n xs = some x → heap_lookup n (APPEND xs ys) = some x := by replayed

/- HOL4: ∀conf roots heap.
    roots_ok roots heap ∧ heap_ok heap conf.limit ⇒
    ∃state f.
      gen_gc conf (roots,heap) = (ADDR_MAP (FAPPLY f) roots,state) ∧ FDOM f = reachable_addresses roots heap ∧
      FRANGE f = {a | isSomeDataElement (heap_lookup a (state.h1 ++ heap_expand state.n ++ state.r1))} ∧
      heap_length (state.h1 ++ state.r1) = heap_length (heap_filter (FDOM f) heap) ∧
      gc_related f heap (state.h1 ++ heap_expand state.n ++ state.r1) ∧ EVERY isDataElement (state.h1 ++ state.r1) -/
theorem gen_gc_related {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) :
    roots_ok roots heap ∧ heap_ok heap (gen_gc_conf.limit conf) →
      ∃ state f,
        gen_gc conf (roots, heap) = (ADDR_MAP (FAPPLY f) roots, state) ∧
          FDOM f = reachable_addresses roots heap ∧
            (FRANGE f =
                GSPEC fun a =>
                  (a,
                    isSomeDataElement
                      (heap_lookup a
                        (APPEND (APPEND (gc_state.h1 state) (heap_expand (gc_state.n state))) (gc_state.r1 state))))) ∧
              heap_length (APPEND (gc_state.h1 state) (gc_state.r1 state)) = heap_length (heap_filter (FDOM f) heap) ∧
                gc_related f heap
                    (APPEND (APPEND (gc_state.h1 state) (heap_expand (gc_state.n state))) (gc_state.r1 state)) ∧
                  EVERY isDataElement (APPEND (gc_state.h1 state) (gc_state.r1 state)) := by replayed

/- HOL4: ∀heap n a d c x. gc_forward_ptr n heap a d c = (x,T) ⇒ c -/
theorem gc_forward_ptr_ok {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (n : Nat) (a : Nat) (d : α) (c : Prop) (x : List (heap_element α β)) :
    gc_forward_ptr n heap a d c = (x, True) → c := by replayed

/- HOL4: gc_move conf state x = (x',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (state : gc_state α β) (x : heap_address α) (x' : heap_address α) (state' : gc_state α β) :
    gc_move conf state x = (x', state') ∧ gc_state.ok state' → gc_state.ok state := by replayed

/- HOL4: ∀xs xs' state state'. gc_move_list conf state xs = (xs',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_list_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') ∧ gc_state.ok state' → gc_state.ok state := by replayed

/- HOL4: ∀conf s. (gc_move_data conf s).ok ⇒ s.ok -/
theorem gc_move_data_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (s : gc_state β α) :
    gc_state.ok (gc_move_data conf s) → gc_state.ok s := by replayed

/- HOL4: ∀conf s. (gc_move_data conf s).ok ⇒ (gc_move_data conf s).h2 = [] -/
theorem gc_move_data_h2 {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (s : gc_state β α) :
    gc_state.ok (gc_move_data conf s) → gc_state.h2 (gc_move_data conf s) = [] := by replayed

/- HOL4: ∀conf s. (gc_move_refs conf s).ok ⇒ s.ok -/
theorem gc_move_refs_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (s : gc_state β α) :
    gc_state.ok (gc_move_refs conf s) → gc_state.ok s := by replayed

/- HOL4: ∀conf s c. (gc_move_loop conf s c).ok ⇒ s.ok -/
theorem gc_move_loop_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (s : gc_state β α) (c : Nat) :
    gc_state.ok (gc_move_loop conf s c) → gc_state.ok s := by replayed

/- HOL4: ∀xs xs' state state'. gc_move_list conf state xs = (xs',state') ⇒ LENGTH xs' = LENGTH xs -/
theorem gc_move_list_length {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') → LENGTH xs' = LENGTH xs := by replayed

/- HOL4: gen_gc c (xs,heap) = (ys,s) ⇒ LENGTH ys = LENGTH xs -/
theorem gen_gc_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_conf β) (xs : List (heap_address α)) (heap : List (heap_element α β)) (ys : List (heap_address α)) (s : gc_state α β) :
    gen_gc c (xs, heap) = (ys, s) → LENGTH ys = LENGTH xs := by replayed

/- HOL4: gen_gc c (xs,heap) = (ys,s1) ∧ s1.ok ∧ roots_ok xs heap ∧ heap_ok heap c.limit ⇒ s1.a = heap_length s1.h1 -/
theorem gen_gc_a {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_conf β) (xs : List (heap_address α)) (heap : List (heap_element α β)) (ys : List (heap_address α)) (s1 : gc_state α β) :
    gen_gc c (xs, heap) = (ys, s1) ∧ gc_state.ok s1 ∧ roots_ok xs heap ∧ heap_ok heap (gen_gc_conf.limit c) →
      gc_state.a s1 = heap_length (gc_state.h1 s1) := by replayed

end gen_gc
