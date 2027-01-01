import CakeML.Compiler.Backend.Gc.GenGcDefs
import CakeML.Prelude.RichList
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors gc_shared finite_map words integer_word
hol4_simps gc_shared.heap_length_NIL gc_shared.heap_split_0

namespace gen_gc
open HOL
open gc_shared (ADDR_APPLY ADDR_MAP el_length empty_state gc_forward_ptr gc_related gc_state heap_address heap_addresses heap_element heap_expand heap_filter heap_length heap_lookup heap_map heap_map1 heap_ok heaps_similar isDataElement isForwardPointer isSomeDataElement isSomeDataOrForward reachable_addresses roots_ok)
open gc_shared.heap_element (DataElement ForwardPointer Unused)
open gc_shared.heap_address (Pointer Data)

/- HOL4: ∀x x' state state'.
    gc_move conf state x = (x',state') ⇒
    state.h1 = state'.h1 ∧ state.r3 = state'.r3 ∧ state.r2 = state'.r2 ∧ state.r1 = state'.r1 ∧ state.h2 ≼ state'.h2 ∧ IS_SUFFIX state'.r4 state.r4 -/
theorem gc_move_IMP {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf β) (x : heap_address α) (x' : heap_address α) (state : gc_state α β) (state' : gc_state α β) :
    gc_move conf state x = (x', state') →
      gc_state.h1 state = gc_state.h1 state' ∧
        gc_state.r3 state = gc_state.r3 state' ∧
          gc_state.r2 state = gc_state.r2 state' ∧
            gc_state.r1 state = gc_state.r1 state' ∧
              isPREFIX (gc_state.h2 state) (gc_state.h2 state') ∧ IS_SUFFIX (gc_state.r4 state') (gc_state.r4 state) := by
  hol4 ⟨x x' state state'⟩ (Cases
  \\ fs [gc_move_def]
  \\ Cases_on (heap_lookup n state.heap)
  \\ fs [gc_state_component_equality]
  \\ Cases_on x
  \\ fs [gc_state_component_equality]
  \\ CASE_TAC
  \\ pairarg_tac
  \\ fs []
  \\ rw_ [IS_SUFFIX_compute])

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
              isPREFIX (gc_state.h2 state) (gc_state.h2 state') ∧ IS_SUFFIX (gc_state.r4 state') (gc_state.r4 state) := by
  hol4 ⟨xs xs' state state'⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ (strip_tac
      \\ strip_tac
      \\ strip_tac
      \\ strip_tac
      \\ strip_tac)
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rpt rveq
  \\ drule gc_move_IMP
  \\ strip_tac
  \\ fs [IS_SUFFIX_compute]
  \\ metis_tac [IS_PREFIX_TRANS])

/- HOL4: ∀ptr. heap_map 0 (ha ⧺ ForwardPointer ptr a l::hb) = (heap_map 0 (ha ⧺ DataElement ys l d::hb))⟨heap_length ha ↦ ptr⟩ -/
theorem heap_map_ForwardPointer_lemma {β α : Type} [Nonempty β] [Nonempty α] (ha : List (heap_element α β)) (a : α) (l : Nat) (hb : List (heap_element α β)) (ys : List (heap_address α)) (d : β) (ptr : Nat) :
    heap_map 0 (APPEND ha (heap_element.ForwardPointer ptr a l :: hb)) =
      FUPDATE (heap_map 0 (APPEND ha (heap_element.DataElement ys l d :: hb))) (heap_length ha, ptr) := by
  hol4 ⟨ptr⟩ (strip_tac
  \\ fs [heap_map_APPEND, heap_map_def]
  \\ fs [heap_length_def, el_length_def]
  \\ fs [heap_map_def, SUM_APPEND]
  \\ fs [GSYM fmap_EQ_THM, heap_map_APPEND]
  \\ fs [EXTENSION]
  \\ strip_tac
  >- metis_tac []
  \\ fs [FUNION_DEF, FAPPLY_FUPDATE_THM]
  \\ strip_tac
  \\ Cases_on (x = SUM (MAP el_length ha))
  \\ fs []
  \\ fs [GSYM heap_length_def]
  \\ fs [FDOM_heap_map])

/- HOL4: ∀ha ptr. isSomeDataOrForward (heap_lookup ptr (ha ⧺ DataElement ys l d::hb)) ⇔ isSomeDataOrForward (heap_lookup ptr (ha ⧺ ForwardPointer a u l::hb)) -/
theorem isSomeDataOrForward_lemma {β α : Type} [Nonempty β] [Nonempty α] (ys : List (heap_address α)) (l : Nat) (d : β) (hb : List (heap_element α β)) (a : Nat) (u : α) (ha : List (heap_element α β)) (ptr : Nat) :
    isSomeDataOrForward (heap_lookup ptr (APPEND ha (heap_element.DataElement ys l d :: hb))) =
      isSomeDataOrForward (heap_lookup ptr (APPEND ha (heap_element.ForwardPointer a u l :: hb))) := by
  hol4 ⟨ha ptr⟩ (Induct
  \\ fs [APPEND, heap_lookup_def]
  \\ rw_ []
  \\ fs []
  \\ EVAL_TAC
  \\ fs [el_length_def])

/- HOL4: ∀xs n. n + heap_length xs ∉ heap_addresses n xs -/
theorem NOT_IN_heap_addresses {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (n : Nat) :
    ¬IN (n + heap_length xs) (heap_addresses n xs) := by
  intro h
  exact Nat.lt_irrefl _ (gc_shared.heap_addresses_LESS_heap_length xs n _ h)

/- HOL4: ∀xs m n. m < n ⇒ m ∉ heap_addresses n xs -/
theorem NOT_IN_heap_addresses_less {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (m : Nat) (n : Nat) :
    m < n → ¬IN m (heap_addresses n xs) := by
  hol4 ⟨xs m n⟩ (Induct
  \\ rw_ []
  \\ fs [heap_addresses_def])

/- HOL4: ∀xs m n p. heap_length xs + p ≤ m ⇒ m ∉ heap_addresses p xs -/
theorem NOT_IN_heap_addresses_gt {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (m : Nat) (n : γ) (p : Nat) :
    heap_length xs + p ≤ m → ¬IN m (heap_addresses p xs) := by
  hol4 ⟨xs m n p⟩ (Induct
  \\ rw_ []
  \\ fs [heap_addresses_def]
  \\ fs [heap_length_def]
  \\ qsuff_tac (p < m)
  >- decide_tac
  \\ hol_have (1 ≤ el_length h) by_ fs [el_length_GT_0]
  \\ decide_tac)

/- HOL4: ∀x xs. heap_length (x::xs) = el_length x + heap_length xs -/
theorem heap_length_CONS {β α : Type} [Nonempty β] [Nonempty α] (x : heap_element α β) (xs : List (heap_element α β)) :
    heap_length (x :: xs) = el_length x + heap_length xs := by
  hol4 ⟨x xs⟩ (fs [heap_length_def])

/- HOL4: ∀xs x ys l. heap_length xs = l ⇒ heap_lookup l (xs ++ x::ys) = SOME x -/
theorem heap_lookup_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (x : heap_element α β) (ys : List (heap_element α β)) (l : Nat) :
    heap_length xs = l → heap_lookup l (APPEND xs (x :: ys)) = some x := by
  hol4 ⟨xs x ys l⟩ (Induct
  >- fs [heap_length_def, heap_lookup_def]
  \\ fs [heap_length_CONS]
  \\ fs [heap_lookup_def, el_length_NOT_0])

/- HOL4: ∀j xs ys.
    heap_lookup j (xs ++ ys) = if j < heap_length xs then heap_lookup j xs else heap_lookup (j − heap_length xs) ys -/
theorem heap_lookup_APPEND {α β : Type} [Nonempty α] [Nonempty β] (j : Nat) (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    heap_lookup j (APPEND xs ys) = if j < heap_length xs then heap_lookup j xs else heap_lookup (j - heap_length xs) ys := by
  hol4 ⟨j xs ys⟩ (Induct_on xs
  \\ fs [heap_length_def, heap_lookup_def]
  \\ rpt strip_tac
  \\ CASE_TAC
  \\ fs []
  >- (rw_ []
      \\ fs [el_length_NOT_0])
  \\ CASE_TAC
  \\ fs []
  \\ CASE_TAC
  \\ fs [])

/- HOL4: ∀b1 b2 x1 x2 y1 y2. (b1 ⇔ b2) ∧ (b1 ⇒ x1 = x2) ∧ (¬b1 ⇒ y1 = y2) ⇒ (if b1 then x1 else y1) = if b2 then x2 else y2 -/
theorem IMP_if_equal {α : Type} [Nonempty α] (b1 : Prop) (b2 : Prop) (x1 : α) (x2 : α) (y1 : α) (y2 : α) :
    b1 = b2 ∧ (b1 → x1 = x2) ∧ (¬b1 → y1 = y2) → (if b1 then x1 else y1) = if b2 then x2 else y2 := by
  hol4 ⟨b1 b2 x1 x2 y1 y2⟩ (rw_ [])

/- HOL4: ∀l. heap_length (heap_expand l) = l -/
theorem heap_length_heap_expand {β α : Type} [Nonempty β] [Nonempty α] (l : Nat) :
    heap_length (heap_expand l : List (heap_element α β)) = l := by
  hol4 ⟨l⟩ (simp_ [heap_length_def, heap_expand_def]
  \\ Cases
  \\ simp_ []
  \\ simp_ [el_length_def])

/- HOL4: ∀xs. (∀p d. MEM (Pointer p d) xs ⇒ f p = g p) ⇒ ADDR_MAP f xs = ADDR_MAP g xs -/
theorem ADDR_MAP_EQ {α : Type} [Nonempty α] (f : Nat → Nat) (g : Nat → Nat) (xs : List (heap_address α)) :
    (∀ (p : Nat) (d : α), MEM (heap_address.Pointer p d) xs → f p = g p) → ADDR_MAP f xs = ADDR_MAP g xs := by
  hol4 ⟨xs⟩ (Induct
  \\ TRY (Cases_on h)
  \\ fs [ADDR_MAP_def]
  \\ metis_tac [])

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
set_option maxHeartbeats 2000000 in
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
                gc_inv conf state' heap0 roots0 := by
  hol4 ⟨x state⟩ (Cases_on x
  \\ simp_ [gc_move_def, ADDR_APPLY_def]
  \\ simp_ [Once isSomeDataOrForward_def]
  \\ rpt strip_tac
  \\ fs [isSomeForwardPointer_def]
  >- (imp_res_tac heap_lookup_FLOOKUP
      \\ fs [FLOOKUP_DEF, heap_map1_def, ADDR_APPLY_def])
  \\ fs [isSomeDataElement_def]
  \\ imp_res_tac heap_lookup_SPLIT
  \\ fs []
  \\ fs [gc_forward_ptr_thm]
  \\ simp_ [heap_map1_def]
  \\ Cases_on (conf.isRef d)
  >- (simp_ []
      \\ qabbrev_tac r = (state.a + (state.n - (l + 1)))
      \\ qabbrev_tac rheap = (state.r4 ++ state.r3 ++ state.r2 ++ state.r1)
      \\ qabbrev_tac lheap = (state.h1 ++ state.h2)
      \\ hol_have (heap_map 0 (ha ++ ForwardPointer r a l :: hb) = FUPDATE (heap_map 0 (ha ++ DataElement ys l d :: hb)) (heap_length ha, r)) by_ simp_ [heap_map_ForwardPointer_lemma]
      \\ hol_have (l + 1 ≤ state.n) by_
           (fs [gc_inv_def]
            \\ qpat_x_assum (bbb = state.n) mp_tac
            \\ simp_ [FILTER_APPEND, heap_length_APPEND, isForwardPointer_def, heap_length_def, el_length_def, SUM_APPEND])
      \\ hol_have (¬IN (heap_length ha) (FDOM (heap_map 0 (ha ++ DataElement ys l d :: hb)))) by_ fs [NOT_IN_heap_map]
      \\ rpt strip_tac
      >- fs []
      >- fs []
      >- (mp_tac_spec isSomeDataOrForward_lemma [ys, l, d, hb, r, a, ha, ptr] mp_tac
          \\ simp_ [isSomeDataOrForward_def, isSomeForwardPointer_def, isSomeDataElement_def])
      >- (fs [SUBMAP_DEF, FAPPLY_FUPDATE_THM]
          \\ rw_ []
          \\ fs [])
      \\ fs [gc_inv_def]
      \\ rpt strip_tac
      >- (unabbrev_all_tac
          \\ fs [heap_length_CONS, heap_length_APPEND, el_length_def]
          \\ decide_tac)
      >- (qpat_x_assum (bbb = state.n) mp_tac
          \\ simp_ [FILTER_APPEND, heap_length_APPEND, isForwardPointer_def, heap_length_def, el_length_def, SUM_APPEND])
      >- (qpat_x_assum (bbb = conf.limit) mp_tac
          \\ once_rewrite_tac [CONS_APPEND]
          \\ simp_ [heap_length_APPEND]
          \\ simp_ [heap_length_def, el_length_def])
      >- (mp_tac_spec heaps_similar_lemma [ha, heap0, hb, r, ys, d, a, l] mp_tac
          \\ fs [])
      >- fs [isDataElement_def]
      >- (unabbrev_all_tac
          \\ metis_tac [MEM_APPEND])
      >- (unabbrev_all_tac
          \\ metis_tac [MEM_APPEND])
      >- (qabbrev_tac heap' = (ha ++ DataElement ys l d :: hb)
          \\ hol_have (¬IN r (heap_addresses 0 lheap)) by_
               (unabbrev_all_tac
                \\ qpat_x_assum (bbb = state.a) (gsym assume_tac)
                \\ simp_ []
                \\ hol_have (heap_length (state.h1 ++ state.h2) + 0 ≤ heap_length (state.h1 ++ state.h2) + (state.n - (l + 1))) by_ decide_tac
                \\ imp_res_tac NOT_IN_heap_addresses_gt
                \\ fs []
                \\ trace_state)
          \\ hol_have (¬IN r (heap_addresses (state.a + state.n) rheap)) by_
               (match_mp_tac NOT_IN_heap_addresses_less
                \\ unabbrev_all_tac
                \\ decide_tac)
          \\ hol_have (heap_addresses r (DataElement ys l d :: rheap) = INSERT r (heap_addresses (state.a + state.n) rheap)) by_
               (hol_have (r + (l + 1) = state.a + state.n) by_
                  (unabbrev_all_tac
                   \\ decide_tac)
                \\ fs [heap_addresses_def, el_length_def])
          \\ hol_have (UNION (heap_addresses 0 lheap) (INSERT r (heap_addresses (state.a + state.n) rheap)) = INSERT r (UNION (heap_addresses 0 lheap) (heap_addresses (state.a + state.n) rheap))) by_
               (fs [EXTENSION]
                \\ metis_tac [])
          \\ hol_have (heap_map1 (ha ++ ForwardPointer r a l :: hb) = UPDATE (heap_length ha) r (heap_map1 heap')) by_
               (fs [FUN_EQ_THM, heap_map1_def, APPLY_UPDATE_THM, FAPPLY_FUPDATE_THM]
                \\ rw_ [])
          \\ fs []
          \\ match_mp_tac BIJ_UPDATE
          \\ unabbrev heap'
          \\ fs [IN_UNION])
      \\ Cases_on (i = heap_length ha)
      \\ qabbrev_tac state' = ({ state with r4 := DataElement ys l d :: state.r4, n := state.n - (l + 1), ok := True, heap := ha ++ ForwardPointer r a l :: hb })
      >- (hol_have (j = r) by_ (fs [])
          \\ fs []
          \\ hol_have (¬is_final conf state' r) by_
               (simp_ [is_final_def]
                \\ unabbrev_all_tac
                \\ simp_ [gc_state_component_equality]
                \\ rpt strip_tac
                \\ fs [heap_length_CONS, heap_length_APPEND, el_length_def]
                \\ decide_tac)
          \\ fs []
          \\ hol_have (heap_lookup (heap_length ha) heap0 = some (DataElement ys l d)) by_
               (imp_res_tac heap_similar_Data_IMP
                \\ fs []
                \\ fs [heap_lookup_PREFIX])
          \\ fs []
          \\ hol_have (heap_length (lheap ++ heap_expand (state.n - (l + 1))) = r) by_
               (unabbrev_all_tac
                \\ fs [heap_length_APPEND, heap_length_heap_expand])
          \\ mp_tac_spec heap_lookup_LENGTH [(lheap ++ heap_expand (state.n - (l + 1))), (DataElement ys l d), rheap, r] mp_tac
          \\ unabbrev_all_tac
          \\ rewrite_tac [List.append_assoc, List.cons_append]
          \\ strip_tac
          \\ fs [])
      \\ hol_have (FLOOKUP (heap_map 0 (ha ++ DataElement ys l d :: hb)) i = some j) by_ fs []
      \\ qpat_x_assum (∀ i j, bbb) (qspecl_then [i, j] mp_tac)
      \\ fs []
      \\ strip_tac
      \\ fs []
      \\ qpat_x_assum (BIJ a1 b1 c1) kall_tac
      \\ hol_have (heap_lookup j (lheap ++ heap_expand state.n ++ state.r4 ++ state.r3 ++ state.r2 ++ state.r1) = heap_lookup j (lheap ++ heap_expand (state.n - (l + 1)) ++ DataElement ys l d :: state.r4 ++ state.r3 ++ state.r2 ++ state.r1)) by_
           (qpat_x_assum (heap_lookup j bbb = ccc) mp_tac
            \\ rewrite_tac [List.append_assoc]
            \\ simp_ [heap_lookup_APPEND, heap_length_APPEND, heap_length_heap_expand]
            \\ Cases_on (j < heap_length lheap)
            >- (hol_have (j < state.a ∧ j < state.a + state.n ∧ j < r) by_
                  (unabbrev r
                   \\ decide_tac)
                \\ simp_ [])
            \\ Cases_on (j - heap_length lheap < state.n)
            >- (fs [heap_expand_def, heap_lookup_def])
            \\ hol_have (¬j < state.a + state.n ∧ ¬j < r ∧ ¬j - r = 0 ∧ ¬j - r < l + 1 ∧ j - r - (l + 1) = j - (state.a + state.n)) by_
                 (unabbrev r
                  \\ decide_tac)
            \\ simp_ [heap_lookup_def, el_length_def]
            \\ trace_state)
      \\ hol_have (is_final conf state j = is_final conf state' j) by_
           (hol_have (state.a + (state.n - (l + 1)) + heap_length (DataElement ys l d :: state.r4) = state.a + state.n + heap_length state.r4) by_
              (simp_ [heap_length_CONS, el_length_def]
               \\ decide_tac)
            \\ unabbrev_all_tac
            \\ simp_ [is_final_def]
            \\ trace_state)
      \\ pop_assum (gsym assume_tac)
      \\ qpat_x_assum (heap_lookup j bbb = heap_lookup j ccc) (gsym assume_tac)
      \\ fs []
      \\ Cases_on (is_final conf state j)
      \\ fs []
      \\ rpt strip_tac
      >- (match_mp_tac ADDR_MAP_EQ
          \\ rpt strip_tac
          \\ res_tac
          \\ hol_have (FDOM (heap_map 0 (ha ++ DataElement ys l d :: hb)) p) by_ fs []
          \\ hol_have (¬heap_length ha = p) by_
               (strip_tac
                \\ fs [])
          \\ simp_ [heap_map1_def, FAPPLY_FUPDATE_THM]
          \\ trace_state)
      \\ metis_tac [])
  \\ simp_ []
  \\ qabbrev_tac rheap = (state.r4 ++ state.r3 ++ state.r2 ++ state.r1)
  \\ qabbrev_tac lheap = (state.h1 ++ state.h2)
  \\ hol_have (heap_map 0 (ha ++ ForwardPointer state.a a l :: hb) = FUPDATE (heap_map 0 (ha ++ DataElement ys l d :: hb)) (heap_length ha, state.a)) by_
       (mp_tac_spec heap_map_ForwardPointer_lemma [ha, a, l, hb, ys, d, state.a] mp_tac
        \\ fs [])
  \\ hol_have (l + 1 ≤ state.n) by_
       (fs [gc_inv_def]
        \\ qpat_x_assum (bbb = state.n) mp_tac
        \\ simp_ [FILTER_APPEND, heap_length_APPEND, isForwardPointer_def, heap_length_def, el_length_def, SUM_APPEND])
  \\ hol_have (¬IN (heap_length ha) (FDOM (heap_map 0 (ha ++ DataElement ys l d :: hb)))) by_ fs [NOT_IN_heap_map]
  \\ rpt strip_tac
  >- fs []
  >- fs []
  >- (mp_tac_spec isSomeDataOrForward_lemma [ys, l, d, hb, state.a, a, ha, ptr] mp_tac
      \\ simp_ [isSomeDataOrForward_def, isSomeForwardPointer_def, isSomeDataElement_def])
  >- (fs [SUBMAP_DEF, FAPPLY_FUPDATE_THM]
      \\ rw_ []
      \\ fs [])
  \\ fs [gc_inv_def]
  \\ rpt strip_tac
  >- (fs [heap_length_APPEND, heap_length_CONS, el_length_def]
      \\ decide_tac)
  >- decide_tac
  >- (qpat_x_assum (bbb = state.n) mp_tac
      \\ simp_ [FILTER_APPEND, heap_length_APPEND, isForwardPointer_def, heap_length_def, el_length_def, SUM_APPEND])
  >- (qpat_x_assum (bbb = conf.limit) mp_tac
      \\ once_rewrite_tac [CONS_APPEND]
      \\ simp_ [heap_length_APPEND]
      \\ simp_ [heap_length_def, el_length_def])
  >- (mp_tac_spec heaps_similar_lemma [ha, heap0, hb, state.a, ys, d, a, l] mp_tac
      \\ fs [])
  >- fs [isDataElement_def]
  >- (unabbrev_all_tac
      \\ metis_tac [MEM_APPEND])
  >- (qabbrev_tac heap' = (ha ++ DataElement ys l d :: hb)
      \\ hol_have (¬IN state.a (heap_addresses 0 lheap)) by_
           (mp_tac_spec NOT_IN_heap_addresses [lheap, 0] mp_tac
            \\ fs [])
      \\ hol_have (¬IN state.a (heap_addresses (state.a + state.n) rheap)) by_
           (match_mp_tac NOT_IN_heap_addresses_less
            \\ decide_tac)
      \\ hol_have (state.a + l + 1 + (state.n - (l + 1)) = state.a + state.n) by_ decide_tac
      \\ hol_have (UNION (heap_addresses 0 (lheap ++ [DataElement ys l d])) (heap_addresses (state.a + state.n) rheap) = INSERT state.a (UNION (heap_addresses 0 lheap) (heap_addresses (state.a + state.n) rheap))) by_
           (fs [heap_addresses_APPEND, heap_addresses_def]
            \\ fs [EXTENSION]
            \\ metis_tac [])
      \\ hol_have (heap_map1 (ha ++ ForwardPointer state.a a l :: hb) = UPDATE (heap_length ha) state.a (heap_map1 heap')) by_
           (fs [FUN_EQ_THM, heap_map1_def, APPLY_UPDATE_THM, FAPPLY_FUPDATE_THM]
            \\ rw_ [])
      \\ fs []
      \\ match_mp_tac BIJ_UPDATE
      \\ unabbrev heap'
      \\ fs [IN_UNION])
  \\ Cases_on (i = heap_length ha)
  \\ qabbrev_tac state' = ({ state with h2 := state.h2 ++ [DataElement ys l d], a := state.a + l + 1, n := state.n - (l + 1), ok := True, heap := ha ++ ForwardPointer state.a a l :: hb })
  >- (hol_have (j = state.a) by_ (fs [])
      \\ fs []
      \\ hol_have (¬is_final conf state' state.a) by_
           (simp_ [is_final_def]
            \\ unabbrev_all_tac
            \\ simp_ [gc_state_component_equality]
            \\ rpt strip_tac
            \\ fs [heap_length_CONS, heap_length_APPEND, el_length_def]
            \\ decide_tac)
      \\ fs []
      \\ hol_have (heap_lookup (heap_length ha) heap0 = some (DataElement ys l d)) by_
           (imp_res_tac heap_similar_Data_IMP
            \\ fs []
            \\ fs [heap_lookup_PREFIX])
      \\ fs []
      \\ mp_tac_spec heap_lookup_LENGTH [lheap, (DataElement ys l d), (heap_expand (state.n - (l + 1)) ++ rheap), state.a] mp_tac
      \\ fs []
      \\ unabbrev_all_tac
      \\ rewrite_tac [List.append_assoc, List.cons_append]
      \\ strip_tac
      \\ fs [])
  \\ hol_have (FLOOKUP (heap_map 0 (ha ++ DataElement ys l d :: hb)) i = some j) by_ fs []
  \\ qpat_x_assum (∀ i j, bbb) (qspecl_then [i, j] mp_tac)
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ qpat_x_assum (BIJ a1 b1 c1) kall_tac
  \\ hol_have (heap_lookup j (lheap ++ heap_expand state.n ++ state.r4 ++ state.r3 ++ state.r2 ++ state.r1) = heap_lookup j (lheap ++ DataElement ys l d :: heap_expand (state.n - (l + 1)) ++ state.r4 ++ state.r3 ++ state.r2 ++ state.r1)) by_
       (qpat_x_assum (heap_lookup j bbb = ccc) mp_tac
        \\ rewrite_tac [List.append_assoc, List.cons_append]
        \\ simp_ [heap_lookup_APPEND, heap_length_APPEND, heap_length_heap_expand]
        \\ Cases_on (j < heap_length lheap)
        >- (hol_have (j < state.a ∧ j < state.a + state.n) by_ decide_tac
            \\ simp_ [])
        \\ Cases_on (j - heap_length lheap < state.n)
        >- (fs [heap_expand_def, heap_lookup_def])
        \\ hol_have (¬j < state.a + state.n ∧ ¬j < state.a ∧ ¬j - state.a = 0 ∧ ¬j - state.a < l + 1 ∧ ¬j - state.a - (l + 1) < state.n - (l + 1) ∧ j - state.a - (l + 1) - (state.n - (l + 1)) = j - (state.a + state.n)) by_ decide_tac
        \\ simp_ [heap_lookup_def, el_length_def, heap_lookup_APPEND, heap_length_heap_expand]
        \\ trace_state)
  \\ hol_have (is_final conf state j = is_final conf state' j) by_
       (hol_have (state.a + l + 1 + (state.n - (l + 1)) = state.a + state.n) by_ decide_tac
        \\ unabbrev_all_tac
        \\ simp_ [is_final_def]
        \\ trace_state)
  \\ pop_assum (gsym assume_tac)
  \\ qpat_x_assum (heap_lookup j bbb = heap_lookup j ccc) (gsym assume_tac)
  \\ fs []
  \\ Cases_on (is_final conf state j)
  \\ fs []
  \\ rpt strip_tac
  >- (match_mp_tac ADDR_MAP_EQ
      \\ rpt strip_tac
      \\ res_tac
      \\ hol_have (FDOM (heap_map 0 (ha ++ DataElement ys l d :: hb)) p) by_ fs []
      \\ hol_have (¬heap_length ha = p) by_
           (strip_tac
            \\ fs [])
      \\ simp_ [heap_map1_def, FAPPLY_FUPDATE_THM])
  \\ metis_tac [])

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
          r4 := APPEND (gc_state.r4 state') (gc_state.r4 state) }) := by
  hol4 ⟨⟩ (reverse (Cases_on y)
  \\ fs [gc_move_def]
  \\ every_case_tac
  \\ fs [gc_state_component_equality]
  \\ pairarg_tac
  \\ fs []
  \\ fs [gc_state_component_equality])

/- HOL4: ∀xs state.
    gc_inv conf state heap0 roots0 ∧ (∀ptr u. MEM (Pointer ptr u) xs ⇒ isSomeDataOrForward (heap_lookup ptr state.heap) ∧ reachable_addresses roots0 heap0 ptr) ⇒
    ∃state'.
      gc_move_list conf state xs = (ADDR_MAP (heap_map1 state'.heap) xs,state') ∧ (∀ptr u. MEM (Pointer ptr u) xs ⇒ ptr ∈ FDOM (heap_map 0 state'.heap)) ∧
      (∀ptr. isSomeDataOrForward (heap_lookup ptr state.heap) ⇔ isSomeDataOrForward (heap_lookup ptr state'.heap)) ∧
      heap_map 0 state.heap ⊑ heap_map 0 state'.heap ∧ gc_inv conf state' heap0 roots0 -/
set_option maxHeartbeats 2000000 in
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
                gc_inv conf state' heap0 roots0 := by
  hol4 ⟨xs state⟩ (Induct
  >- fs [gc_move_list_def, ADDR_MAP_def, MEM, SUBMAP_REFL]
  \\ fs [MEM, gc_move_list_def]
  \\ rpt strip_tac
  \\ mp_tac_spec gc_move_thm [conf, heap0, roots0, h, state] mp_tac
  \\ hol_have (∀ ptr u, h = Pointer ptr u → isSomeDataOrForward (heap_lookup ptr state.heap) ∧ reachable_addresses roots0 heap0 ptr) by_ metis_tac []
  \\ rpt strip_tac
  \\ rfs []
  \\ first_x_assum (qspecl_then [state'] mp_tac)
  \\ rpt strip_tac
  \\ rfs []
  \\ hol_have (∀ ptr u, MEM (Pointer ptr u) xs → isSomeDataOrForward (heap_lookup ptr state'.heap) ∧ reachable_addresses roots0 heap0 ptr) by_
       (rpt strip_tac
        \\ metis_tac [])
  \\ res_tac
  \\ qexists_tac (state'')
  \\ rpt strip_tac
  >- (Cases_on h
      \\ fs [ADDR_APPLY_def, ADDR_MAP_def, SUBMAP_DEF, heap_map1_def])
  \\ fs [SUBMAP_DEF, heap_map1_def]
  \\ metis_tac [])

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
          r4 := APPEND (gc_state.r4 state') (gc_state.r4 state) }) := by
  hol4 ⟨ys state⟩ (Induct
  >- fs [gc_move_list_def, gc_state_component_equality]
  \\ rpt strip_tac
  \\ rewrite_tac [gc_move_list_def]
  \\ mp_tac_spec gc_move_ALT [conf, state, h] mp_tac
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ strip_tac
  \\ rveq
  \\ first_x_assum (also (qspecl_then [state'] mp_tac) (qspecl_then [{ state' with h2 := state.h2 ++ state'.h2, r4 := state'.r4 ++ state.r4 }] mp_tac))
  \\ fs []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rpt strip_tac
  \\ rveq
  \\ fs [])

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
    heap_addresses n (APPEND xs ys) = UNION (heap_addresses n xs) (heap_addresses (n + heap_length xs) ys) := by
  hol4 ⟨xs ys n⟩ (Induct
  \\ fs [APPEND, heap_addresses_def, heap_length_def]
  \\ fs [EXTENSION, DISJ_ASSOC, ADD_ASSOC])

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
    heap_lookup n x = some y → MEM y x := by
  hol4 ⟨x n y⟩ (Induct
  \\ once_rewrite_tac [heap_lookup_def]
  \\ fs []
  \\ rw_ []
  \\ res_tac
  \\ fs [])

/- HOL4: ∀h1 h2 ptr. heaps_similar h1 h2 ∧ isSomeDataElement (heap_lookup ptr h1) ⇒ isSomeDataOrForward (heap_lookup ptr h2) -/
theorem heaps_similar_lemma_2 {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (ptr : Nat) :
    heaps_similar h1 h2 ∧ isSomeDataElement (heap_lookup ptr h1) → isSomeDataOrForward (heap_lookup ptr h2) := by
  hol4 ⟨h1 h2 ptr⟩ (Induct
  >- fs [heap_lookup_def, isSomeDataElement_def]
  \\ rpt gen_tac
  \\ Cases_on h2
  \\ fs [heap_lookup_def, heaps_similar_def]
  \\ rpt strip_tac
  \\ every_case_tac
  \\ fs [isSomeDataOrForward_def, isSomeDataElement_def, isSomeForwardPointer_def]
  \\ rveq
  >- (Cases_on h'
      \\ fs [isForwardPointer_def])
  \\ metis_tac [])

/- HOL4: ∀s h j. BIJ (heap_map1 h) (FDOM (heap_map 0 h)) s ∧ j ∈ s ⇒ ∃i. FLOOKUP (heap_map 0 h) i = SOME j -/
theorem BIJ_IMP_FLOOKUP_SOME {α β : Type} [Nonempty α] [Nonempty β] (s : Nat → Prop) (h : List (heap_element α β)) (j : Nat) :
    BIJ (heap_map1 h) (FDOM (heap_map 0 h)) s ∧ IN j s → ∃ i, FLOOKUP (heap_map 0 h) i = some j := by
  hol4 ⟨s h j⟩ (fs [heap_map1_def, BIJ_DEF, SURJ_DEF, FLOOKUP_DEF])

/- HOL4: ∀xs n x j. heap_lookup j xs = SOME x ⇒ n + j ∈ heap_addresses n xs -/
theorem heap_lookup_IMP_heap_addresses_GEN {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (n : Nat) (x : heap_element α β) (j : Nat) :
    heap_lookup j xs = some x → IN (n + j) (heap_addresses n xs) := by
  hol4 ⟨xs n x j⟩ (Induct
  \\ fs [MEM, heap_lookup_def, heap_addresses_def]
  \\ rw_ []
  \\ res_tac
  \\ pop_assum (qspecl_then [(n + el_length h)] mp_tac)
  \\ hol_have (n + el_length h + (j - el_length h) = n + j) by_ decide_tac
  \\ metis_tac [])

/- HOL4: ∀state xs l d ptr u.
    gc_inv conf state heap0 roots0 ∧ (MEM (DataElement xs l d) state.h2 ∨ MEM (DataElement xs l d) state.r2) ∧ MEM (Pointer ptr u) xs ⇒
    isSomeDataOrForward (heap_lookup ptr state.heap) -/
set_option maxHeartbeats 2000000 in
theorem pointers_ok {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf β) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (state : gc_state α β) (xs : List (heap_address α)) (l : Nat) (d : β) (ptr : Nat) (u : α) :
    gc_inv conf state heap0 roots0 ∧
        (MEM (heap_element.DataElement xs l d) (gc_state.h2 state) ∨
            MEM (heap_element.DataElement xs l d) (gc_state.r2 state)) ∧
          MEM (heap_address.Pointer ptr u) xs →
      isSomeDataOrForward (heap_lookup ptr (gc_state.heap state)) := by
  hol4 ⟨state xs l d ptr u⟩ (once_rewrite_tac [or_iff_not_imp_left]
  \\ fs [gc_inv_def]
  \\ rpt strip_tac
  \\ qabbrev_tac heap1 = ((state.h1 ++ state.h2 ++ heap_expand state.n ++ state.r4 ++ state.r3 ++ state.r2 ++ state.r1))
  \\ hol_have (∃ j, ¬is_final conf state j ∧ (heap_lookup j heap1 = some (DataElement xs l d)) ∧ IN j (UNION (heap_addresses (heap_length state.h1) state.h2) (heap_addresses (state.a + state.n + heap_length state.r4 + heap_length state.r3) state.r2))) by_
       (Cases_on (MEM (DataElement xs l d) state.h2)
        \\ fs []
        >- (drule MEM_IMP_heap_lookup
            \\ strip_tac
            \\ drule heap_lookup_IMP_heap_addresses_GEN
            \\ strip_tac
            \\ qexists_tac (heap_length state.h1 + j)
            \\ fs []
            \\ unabbrev heap1
            \\ fs [GSYM APPEND_ASSOC]
            \\ imp_res_tac heap_lookup_LESS
            \\ ((pop_mp)
                \\ (pop_mp))
            \\ rewrite_tac [heap_lookup_APPEND]
            \\ simp_ []
            \\ fs [heap_length_APPEND]
            \\ strip_tac
            \\ strip_tac
            \\ hol_have (heap_length state.h1 + j < state.a) by_ decide_tac
            \\ fs [is_final_def, heap_length_APPEND, heap_length_heap_expand])
        >- (drule MEM_IMP_heap_lookup
            \\ strip_tac
            \\ drule heap_lookup_IMP_heap_addresses_GEN
            \\ strip_tac
            \\ qexists_tac (state.a + state.n + heap_length state.r4 + heap_length state.r3 + j)
            \\ fs []
            \\ unabbrev heap1
            \\ fs [APPEND_ASSOC]
            \\ imp_res_tac heap_lookup_LESS
            \\ ((pop_mp)
                \\ (pop_mp))
            \\ once_rewrite_tac [heap_lookup_APPEND]
            \\ fs [heap_length_heap_expand, heap_length_APPEND]
            \\ once_rewrite_tac [heap_lookup_APPEND]
            \\ fs [heap_length_heap_expand, heap_length_APPEND]
            \\ fs [is_final_def, heap_length_APPEND]))
  \\ hol_have (∃ i, FLOOKUP (heap_map 0 state.heap) i = some j) by_
       (match_mp_tac BIJ_IMP_FLOOKUP_SOME
        \\ asm_exists_tac
        \\ fs [heap_addresses_APPEND, heap_length_APPEND])
  \\ first_x_assum drule
  \\ fs []
  \\ strip_tac
  \\ fs [heap_ok_def]
  \\ hol_have (isSomeDataElement (heap_lookup ptr heap0)) by_ metis_tac [heap_lookup_IMP_MEM]
  \\ imp_res_tac heaps_similar_lemma_2
  \\ fs [])

/- HOL4: ∀i ptr u xs l d.
    reachable_addresses roots0 heap0 i ∧ MEM (Pointer ptr u) xs ∧ heap_lookup i heap0 = SOME (DataElement xs l d) ⇒
    reachable_addresses roots0 heap0 ptr -/
theorem IMP_reachable_addresses {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (roots0 : List (heap_address γ)) (heap0 : List (heap_element α β)) (i : Nat) (ptr : Nat) (u : α) (xs : List (heap_address α)) (l : Nat) (d : β) :
    reachable_addresses roots0 heap0 i ∧
        MEM (heap_address.Pointer ptr u) xs ∧ heap_lookup i heap0 = some (heap_element.DataElement xs l d) →
      reachable_addresses roots0 heap0 ptr := by
  hol4 ⟨i ptr u xs l d⟩ (fs [reachable_addresses_def]
  \\ rw_ []
  \\ asm_exists_tac
  \\ fs []
  \\ once_rewrite_tac [RTC_CASES_RTC_TWICE]
  \\ asm_exists_tac
  \\ fs []
  \\ match_mp_tac RTC_SINGLE
  \\ fs [gc_edge_def]
  \\ asm_exists_tac
  \\ fs [])

/- HOL4: ∀conf state.
    gc_inv conf state heap0 roots0 ∧ state.r3 = [] ∧ state.r2 = [] ⇒
    ∃state'.
      gc_move_data conf state = state' ∧ heap_map 0 state.heap ⊑ heap_map 0 state'.heap ∧
      gc_inv conf state' heap0 roots0 ∧ state'.h2 = [] ∧ state'.r3 = [] ∧ state'.r2 = [] -/
set_option maxHeartbeats 2000000 in
theorem gc_move_data_thm {α β : Type} [Nonempty α] [Nonempty β] (heap0 : List (heap_element β α)) (roots0 : List (heap_address β)) (conf : gen_gc_conf α) (state : gc_state β α) :
    gc_inv conf state heap0 roots0 ∧ gc_state.r3 state = [] ∧ gc_state.r2 state = [] →
      ∃ state',
        gc_move_data conf state = state' ∧
          SUBMAP (heap_map 0 (gc_state.heap state)) (heap_map 0 (gc_state.heap state')) ∧
            gc_inv conf state' heap0 roots0 ∧ gc_state.h2 state' = [] ∧ gc_state.r3 state' = [] ∧ gc_state.r2 state' = [] := by
  hol4 ⟨conf state⟩ (recInduct gc_move_data_ind
  >- (rpt gen_tac
      \\ rpt strip_tac
      \\ once_rewrite_tac [gc_move_data_def]
      \\ fs [SUBMAP_REFL])
  >- (rpt gen_tac
      \\ rpt strip_tac
      \\ hol_have False by_ (fs [gc_inv_def]
                             \\ fs [heap_length_APPEND]
                             \\ fs [heap_length_def]
                             \\ TRY decide_tac))
  >- (rpt gen_tac
      \\ strip_tac
      \\ rpt gen_tac
      \\ (strip_tac
          \\ strip_tac
          \\ strip_tac
          \\ strip_tac
          \\ strip_tac)
      \\ once_rewrite_tac [gc_move_data_def]
      \\ fs []
      \\ pairarg_tac
      \\ fs []
      \\ rveq
      \\ hol_have (state'.r3 = [] ∧ state'.r2 = []) by_
           (drule gc_move_list_IMP
            \\ strip_tac
            \\ gvs [])
      \\ qpat_x_assum (_ → _) mp_tac
      \\ hol_have (∀ ptr u, MEM (Pointer ptr u) xs → isSomeDataOrForward (heap_lookup ptr x.heap) ∧ reachable_addresses roots0 heap0 ptr) by_
           (drule pointers_ok
            \\ rw_ []
            \\ fs []
            \\ conj_tac
            >- metis_tac []
            \\ rpt strip_tac
            \\ qpat_x_assum (∀ x1 x2 x3, bbb) kall_tac
            \\ fs [gc_inv_def]
            \\ hol_have (∃ i, FLOOKUP (heap_map 0 x.heap) i = some (heap_length x.h1)) by_
                 (match_mp_tac BIJ_IMP_FLOOKUP_SOME
                  \\ asm_exists_tac
                  \\ fs [heap_addresses_APPEND,heap_length_APPEND,heap_addresses_def])
            \\ first_x_assum drule
            \\ hol_have (¬(is_final conf x (heap_length x.h1))) by_
                 (fs [is_final_def,heap_length_APPEND]
                  \\ fs [heap_length_def,el_length_def]
                  \\ TRY decide_tac)
            \\ fs []
            \\ strip_tac
            \\ match_mp_tac IMP_reachable_addresses
            \\ asm_exists_tac
            \\ fs []
            \\ fs [GSYM APPEND_ASSOC]
            \\ fs [heap_lookup_APPEND,heap_length_def,el_length_def,SUM,MAP]
            \\ rfs [heap_lookup_def]
            \\ rveq
            \\ fs []
            \\ asm_exists_tac
            \\ fs [])
      \\ reverse impl_tac
      >- (fs []
          \\ strip_tac
          \\ qsuff_tac (SUBMAP (heap_map 0 x.heap) (heap_map 0 state'.heap))
          >- (strip_tac
              \\ fs []
              \\ metis_tac [SUBMAP_TRANS])
          \\ mp_tac_spec gc_move_list_thm [conf, heap0, roots0, xs, x] mp_tac
          \\ impl_tac
          >- fs []
          \\ strip_tac
          \\ fs [])
      \\ fs []
      \\ mp_tac_spec gc_move_list_thm [conf, heap0, roots0, xs, x] mp_tac
      \\ impl_tac
      >- fs []
      \\ qpat_x_assum (gc_inv conf _ heap0 roots0) kall_tac
      \\ strip_tac
      \\ fs []
      \\ drule gc_move_list_IMP
      \\ strip_tac
      \\ fs [gc_inv_def]
      \\ hol_have (∃ t', state'.h2 = DataElement xs l d :: t') by_
           (rfs []
            \\ Cases_on state'.h2
            \\ fs []
            \\ fs [])
      \\ fs []
      \\ rpt strip_tac
      \\ TRY (fs []
              \\ fail)
      >- (fs [heap_length_APPEND,heap_length_def,el_length_def]
          \\ TRY decide_tac)
      >- fs [isDataElement_def]
      >- metis_tac []
      >- metis_tac []
      >- (qpat_x_assum (BIJ _ _ _) mp_tac
          \\ simp_ []
          \\ once_rewrite_tac [CONS_APPEND]
          \\ simp_ [heap_addresses_APPEND,heap_addresses_def,heap_length_APPEND,heap_length_def,el_length_def])
      \\ hol_have (state'.a = heap_length state'.h1 + (l + 1 + heap_length t')) by_
           (fs [heap_length_APPEND,heap_length_def,el_length_def]
            \\ TRY decide_tac)
      \\ qabbrev_tac state'' = ({ state' with h1 := state'.h1 ++ [DataElement xs' l d], h2 := t', r3 := [], r2 := [], ok := True })
      \\ qpat_x_assum (∀ i j, bbb) (qspecl_then [i,j] assume_tac)
      \\ rfs []
      \\ Cases_on (j = heap_length state'.h1)
      >- (hol_have (is_final conf state'' j) by_
            (unabbrev state''
             \\ fs [is_final_def,heap_length_APPEND]
             \\ fs [heap_length_def,el_length_def,SUM_APPEND]
             \\ TRY decide_tac)
          \\ hol_have (¬(is_final conf state' j)) by_
               (fs [is_final_def,heap_length_APPEND]
                \\ fs [heap_length_def,el_length_def,SUM_APPEND]
                \\ TRY decide_tac)
          \\ qpat_x_assum (heap_lookup _ (_ ++ _) = _) mp_tac
          \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND]
          \\ simp_ [heap_lookup_PREFIX]
          \\ strip_tac
          \\ fs [])
      \\ qpat_x_assum (heap_lookup j _ = _) mp_tac
      \\ hol_have (heap_length [DataElement xs' l d] = heap_length [DataElement xs l d]) by_ (simp_ [heap_length_def,el_length_def])
      \\ rewrite_tac [GSYM APPEND_ASSOC, APPEND]
      \\ Cases_on (j < heap_length state'.h1)
      >- (simp_ [heap_lookup_APPEND]
          \\ strip_tac
          \\ hol_have (is_final conf state'' j = is_final conf state' j) by_
               (unabbrev state''
                \\ fs [is_final_def,heap_length_APPEND]
                \\ fs [heap_length_def,el_length_def,SUM_APPEND]
                \\ TRY decide_tac)
          \\ fs []
          \\ fs [])
      \\ hol_have (j - heap_length state'.h1 ≠ 0) by_ decide_tac
      \\ simp_ [heap_lookup_APPEND,heap_lookup_def,el_length_def]
      \\ strip_tac
      \\ hol_have (is_final conf state'' j = is_final conf state' j) by_
           (unabbrev state''
            \\ fs [is_final_def,heap_length_APPEND]
            \\ fs [heap_length_def,el_length_def,SUM_APPEND]
            \\ TRY decide_tac)
      \\ fs []
      \\ fs [])
  >- (rpt gen_tac
      \\ rpt strip_tac
      \\ Cases_on h
      \\ fs [gc_inv_def,isDataElement_def]
      \\ qpat_x_assum (∀ d, bbb → ¬a = d) (qspecl_then [a] mp_tac)
      \\ fs []))

/- HOL4: ∀state l n b xs' t state'.
    gc_inv conf state heap0 roots0 ∧ state.r2 = DataElement l n b::t ∧ gc_move_list conf state l = (xs',state') ∧
    (∀ptr u.
       MEM (Pointer ptr u) l ⇒ isSomeDataOrForward (heap_lookup ptr state.heap) ∧ reachable_addresses roots0 heap0 ptr) ⇒
    gc_inv conf (state' with <|r3 := state'.r3 ++ [DataElement xs' n b]; r2 := t|>) heap0 roots0 -/
set_option maxHeartbeats 2000000 in
theorem gc_move_refs_lemma {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (state : gc_state α β) (l : List (heap_address α)) (n : Nat) (b : β) (xs' : List (heap_address α)) (t : List (heap_element α β)) (state' : gc_state α β) :
    (gc_inv conf state heap0 roots0 ∧
        gc_state.r2 state = heap_element.DataElement l n b :: t ∧
          gc_move_list conf state l = (xs', state') ∧
            ∀ (ptr : Nat) (u : α),
              MEM (heap_address.Pointer ptr u) l →
                isSomeDataOrForward (heap_lookup ptr (gc_state.heap state)) ∧ reachable_addresses roots0 heap0 ptr) →
      gc_inv conf { state' with r3 := APPEND (gc_state.r3 state') [heap_element.DataElement xs' n b], r2 := t } heap0
        roots0 := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec gc_move_list_thm [conf, heap0, roots0, l, state] mp_tac
  \\ impl_tac
  >- fs []
  \\ strip_tac
  \\ qpat_x_assum (gc_inv conf state heap0 roots0) kall_tac
  \\ drule gc_move_list_IMP
  \\ strip_tac
  \\ fs []
  \\ fs [gc_inv_def]
  \\ rfs []
  \\ rpt strip_tac
  \\ TRY (fs []
          \\ fail)
  >- fs [heap_length_APPEND,heap_length_def,el_length_def]
  >- fs [isDataElement_def]
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- (qpat_x_assum (BIJ _ _ _) mp_tac
      \\ hol_have (heap_length [DataElement (ADDR_MAP (heap_map1 state'.heap) l) n b] = heap_length [DataElement l n b]) by_ (simp_ [heap_length_def,el_length_def])
      \\ once_rewrite_tac [CONS_APPEND]
      \\ simp_ [heap_addresses_APPEND,heap_length_APPEND]
      \\ simp_ [heap_addresses_def,heap_length_def,el_length_def])
  \\ hol_have (state'.a = heap_length state'.h1 + heap_length state'.h2) by_ (fs [heap_length_APPEND])
  \\ qabbrev_tac state'' = ({ state' with r3 := state'.r3 ++ [DataElement xs' n b], r2 := t, ok := True })
  \\ qpat_x_assum (∀ i j, bbb) (qspecl_then [i,j] assume_tac)
  \\ rfs []
  \\ Cases_on (j = heap_length (state'.h1 ++ state'.h2 ++ heap_expand state'.n ++ state'.r4 ++ state'.r3))
  >- (hol_have (is_final conf state'' j) by_
        (unabbrev_all_tac
         \\ simp_ [is_final_def,heap_length_APPEND,heap_length_heap_expand]
         \\ fs [heap_length_def,el_length_def,SUM_APPEND]
         \\ TRY decide_tac)
      \\ hol_have (¬(is_final conf state' j)) by_
           (simp_ [is_final_def,heap_length_APPEND,heap_length_heap_expand]
            \\ strip_tac
            \\ simp_ [heap_length_def,el_length_def]
            \\ TRY decide_tac)
      \\ qpat_x_assum (heap_lookup _ (_ ++ _) = _) mp_tac
      \\ qabbrev_tac pre = (state'.h1 ++ state'.h2 ++ heap_expand state'.n ++ state'.r4 ++ state'.r3)
      \\ simp_ [GSYM APPEND_ASSOC, APPEND, heap_lookup_PREFIX]
      \\ strip_tac
      \\ fs [])
  \\ qpat_x_assum (heap_lookup j _ = _) mp_tac
  \\ hol_have (heap_length [DataElement (ADDR_MAP (heap_map1 state'.heap) l) n b] = heap_length [DataElement l n b]) by_ (simp_ [heap_length_def,el_length_def])
  \\ qabbrev_tac pre = (state'.h1 ++ state'.h2 ++ heap_expand state'.n ++ state'.r4 ++ state'.r3)
  \\ simp_ [GSYM APPEND_ASSOC, APPEND]
  \\ Cases_on (j < heap_length pre)
  >- (simp_ [heap_lookup_APPEND]
      \\ strip_tac
      \\ hol_have (is_final conf state'' j = is_final conf state' j) by_
           (unabbrev_all_tac
            \\ fs [is_final_def,heap_length_heap_expand,heap_length_APPEND]
            \\ fs [heap_length_def,el_length_def,SUM_APPEND]
            \\ TRY decide_tac)
      \\ fs []
      \\ fs [])
  \\ hol_have (j - heap_length pre ≠ 0) by_ decide_tac
  \\ simp_ [heap_lookup_APPEND,heap_lookup_def,el_length_def]
  \\ strip_tac
  \\ hol_have (is_final conf state'' j = is_final conf state' j) by_
       (unabbrev_all_tac
        \\ fs [is_final_def,heap_length_heap_expand,heap_length_APPEND]
        \\ fs [heap_length_def,el_length_def,SUM_APPEND]
        \\ TRY decide_tac)
  \\ fs []
  \\ fs [])

/- HOL4: ∀conf state.
    gc_inv conf state heap0 roots0 ⇒
    ∃state'.
      gc_move_refs conf state = state' ∧ heap_map 0 state.heap ⊑ heap_map 0 state'.heap ∧
      gc_inv conf state' heap0 roots0 ∧ state'.r3 = [] ∧ state'.r2 = [] ∧
      (0 < heap_length state.r3 ⇒ heap_length state.r1 < heap_length state'.r1) -/
set_option maxHeartbeats 2000000 in
theorem gc_move_refs_thm {α β : Type} [Nonempty α] [Nonempty β] (heap0 : List (heap_element β α)) (roots0 : List (heap_address β)) (conf : gen_gc_conf α) (state : gc_state β α) :
    gc_inv conf state heap0 roots0 →
      ∃ state',
        gc_move_refs conf state = state' ∧
          SUBMAP (heap_map 0 (gc_state.heap state)) (heap_map 0 (gc_state.heap state')) ∧
            gc_inv conf state' heap0 roots0 ∧
              gc_state.r3 state' = [] ∧
                gc_state.r2 state' = [] ∧
                  (0 < heap_length (gc_state.r3 state) →
                    heap_length (gc_state.r1 state) < heap_length (gc_state.r1 state')) := by
  hol4 ⟨conf state⟩ (recInduct gc_move_refs_ind
  >- (rpt gen_tac
      \\ rpt strip_tac
      \\ once_rewrite_tac [gc_move_refs_eqn]
      \\ fs []
      \\ fs [gc_inv_def]
      \\ reverse strip_tac
      >- fs [heap_length_APPEND]
      \\ strip_tac
      >- metis_tac []
      \\ rpt strip_tac
      \\ qpat_x_assum (∀ i j, bbb) (qspecl_then [i,j] mp_tac)
      \\ fs []
      \\ strip_tac
      \\ fs []
      \\ hol_have (is_final conf { x with r3 := [], r2 := [], r1 := x.r3 ++ x.r1, ok := True } j = is_final conf x j) by_ (simp_ [is_final_def,heap_length_def,el_length_def])
      \\ fs []
      \\ fs [])
  >- (rpt gen_tac
      \\ strip_tac
      \\ rpt gen_tac
      \\ (strip_tac
          \\ strip_tac
          \\ strip_tac
          \\ strip_tac)
      \\ once_rewrite_tac [gc_move_refs_eqn]
      \\ fs []
      \\ pop_mp
      \\ strip_tac
      \\ qpat_x_assum (_ → _) mp_tac
      \\ hol_have (∀ ptr u, MEM (Pointer ptr u) xs → isSomeDataOrForward (heap_lookup ptr x.heap) ∧ reachable_addresses roots0 heap0 ptr) by_
           (drule pointers_ok
            \\ rw_ []
            \\ fs []
            \\ conj_tac
            >- metis_tac []
            \\ rpt strip_tac
            \\ qpat_x_assum (∀ x1 x2 x3, bbb) kall_tac
            \\ fs [gc_inv_def]
            \\ hol_have (∃ i, FLOOKUP (heap_map 0 x.heap) i = some (x.a + x.n + heap_length (x.r4 ++ x.r3))) by_
                 (match_mp_tac BIJ_IMP_FLOOKUP_SOME
                  \\ asm_exists_tac
                  \\ fs [heap_addresses_APPEND,heap_length_APPEND,heap_addresses_def])
            \\ first_x_assum drule
            \\ qabbrev_tac kk = (x.a + x.n + heap_length (x.r4 ++ x.r3))
            \\ hol_have (¬(is_final conf x kk)) by_
                 (unabbrev kk
                  \\ fs [is_final_def,heap_length_APPEND]
                  \\ fs [heap_length_def,el_length_def])
            \\ fs []
            \\ strip_tac
            \\ match_mp_tac IMP_reachable_addresses
            \\ asm_exists_tac
            \\ fs []
            \\ fs [GSYM APPEND_ASSOC,heap_length_APPEND]
            \\ unabbrev kk
            \\ fs [heap_lookup_APPEND,heap_length_def,el_length_def,SUM,MAP]
            \\ fs [GSYM heap_length_def,heap_length_heap_expand]
            \\ (pop_mp
                \\ pop_mp)
            \\ fs []
            \\ rfs [heap_lookup_def]
            \\ rveq
            \\ fs []
            \\ rw_ []
            \\ asm_exists_tac
            \\ fs [])
      \\ reverse impl_tac
      >- (fs []
          \\ hol_have (0 < heap_length (state.r3 ++ [DataElement xs' l d])) by_ fs [heap_length_APPEND,heap_length_def,el_length_def]
          \\ fs []
          \\ qsuff_tac (SUBMAP (heap_map 0 x.heap) (heap_map 0 state.heap) ∧ (0 < heap_length x.r3 → heap_length x.r1 ≤ heap_length state.r1))
          >- ((strip_tac
               \\ strip_tac)
              \\ strip_tac
              >- metis_tac [SUBMAP_TRANS]
              \\ strip_tac
              \\ fs [])
          \\ reverse strip_tac
          >- (strip_tac
              \\ drule gc_move_list_IMP
              \\ strip_tac
              \\ fs [])
          \\ mp_tac_spec gc_move_list_thm [conf, heap0, roots0, xs, x] mp_tac
          \\ impl_tac
          >- fs []
          \\ strip_tac
          \\ fs [])
      \\ fs []
      \\ drule gc_move_refs_lemma
      \\ (disch_then drule
          \\ disch_then drule
          \\ disch_then drule)
      \\ fs [])
  >- (rpt gen_tac
      \\ rpt strip_tac
      \\ Cases_on ref
      \\ fs [gc_inv_def,isDataElement_def]))

/- HOL4: ∀conf state state' xs ys.
    gc_move_list conf state xs = (ys,state') ⇒ heap_length state.h1 ≤ heap_length state'.h1 ∧ heap_length state.r1 ≤ heap_length state'.r1 -/
theorem gc_move_list_heap_length {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state : gc_state β α) (state' : gc_state β α) (xs : List (heap_address β)) (ys : List (heap_address β)) :
    gc_move_list conf state xs = (ys, state') →
      heap_length (gc_state.h1 state) ≤ heap_length (gc_state.h1 state') ∧
        heap_length (gc_state.r1 state) ≤ heap_length (gc_state.r1 state') := by
  hol4 ⟨conf state state' xs ys⟩ ((strip_tac
   \\ strip_tac
   \\ strip_tac
   \\ strip_tac
   \\ strip_tac
   \\ strip_tac)
  \\ drule gc_move_list_IMP
  \\ fs [])

/- HOL4: ∀conf state state'. Abbrev (state' = gc_move_data conf state) ⇒ heap_length state.h1 ≤ heap_length state'.h1 ∧ heap_length state.r1 ≤ heap_length state'.r1 -/
theorem gc_move_data_heap_length {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state : gc_state β α) (state' : gc_state β α) :
    Abbrev (state' = gc_move_data conf state) →
      heap_length (gc_state.h1 state) ≤ heap_length (gc_state.h1 state') ∧
        heap_length (gc_state.r1 state) ≤ heap_length (gc_state.r1 state') := by
  hol4 ⟨conf state state'⟩ (rewrite_tac [marker.Abbrev_def]
  \\ recInduct gc_move_data_ind
  \\ rpt gen_tac
  \\ rpt strip_tac
  \\ gvs []
  \\ once_rewrite_tac [gc_move_data_def]
  \\ every_case_tac
  \\ fs []
  \\ imp_res_tac gc_move_list_IMP
  \\ gvs [heap_length_APPEND])

/- HOL4: ∀conf state state'. gc_move_refs conf state = state' ⇒ heap_length state.h1 ≤ heap_length state'.h1 ∧ heap_length state.r1 ≤ heap_length state'.r1 -/
theorem gc_move_refs_heap_length {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state : gc_state β α) (state' : gc_state β α) :
    gc_move_refs conf state = state' →
      heap_length (gc_state.h1 state) ≤ heap_length (gc_state.h1 state') ∧
        heap_length (gc_state.r1 state) ≤ heap_length (gc_state.r1 state') := by
  hol4 ⟨conf state state'⟩ (recInduct gc_move_refs_ind
  \\ rpt gen_tac
  \\ rpt strip_tac
  \\ gvs []
  \\ once_rewrite_tac [gc_move_refs_def]
  \\ every_case_tac
  \\ fs []
  \\ imp_res_tac gc_move_list_IMP
  \\ gvs [heap_length_APPEND])

/- HOL4: ∀conf state h t.
    gc_inv conf state heap0 roots0 ∧ state.r2 = [] ∧ state.r4 = h::t ∧ state.r3 = [] ⇒ gc_inv conf (state with <|r2 := h::t; r4 := []|>) heap0 roots0 -/
theorem gc_move_loop_gc_inv {β α : Type} [Nonempty β] [Nonempty α] (heap0 : List (heap_element β α)) (roots0 : List (heap_address β)) (conf : gen_gc_conf α) (state : gc_state β α) (h : heap_element β α) (t : List (heap_element β α)) :
    gc_inv conf state heap0 roots0 ∧ gc_state.r2 state = [] ∧ gc_state.r4 state = h :: t ∧ gc_state.r3 state = [] →
      gc_inv conf { state with r4 := [], r2 := h :: t } heap0 roots0 := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [gc_inv_def]
  \\ strip_tac
  >- fs []
  \\ rpt (pop_assum mp_tac)
  \\ once_rewrite_tac [CONS_APPEND]
  \\ rewrite_tac [APPEND_ASSOC]
  \\ rpt strip_tac
  \\ TRY (fs []
          \\ fail)
  \\ qpat_x_assum (∀ i j, bbb) (qspecl_then [i,j] mp_tac)
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ hol_have (is_final conf state j = is_final conf { state with r4 := [], r2 := h::t } j) by_ (fs [is_final_def,heap_length_def])
  \\ fs []
  \\ fs [])

/- HOL4: gc_inv conf state heap roots0 ∧ state.r4 = DataElement l n b::t ∧ MEM (Pointer ptr u) l ⇒ reachable_addresses roots0 heap ptr -/
theorem reachable_addresses_gc_inv_r4 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state : gc_state β α) (heap : List (heap_element β α)) (roots0 : List (heap_address β)) (l : List (heap_address β)) (n : Nat) (b : α) (t : List (heap_element β α)) (ptr : Nat) (u : β) :
    gc_inv conf state heap roots0 ∧
        gc_state.r4 state = heap_element.DataElement l n b :: t ∧ MEM (heap_address.Pointer ptr u) l →
      reachable_addresses roots0 heap ptr := by
  hol4 ⟨⟩ (rw_ [gc_inv_def]
  \\ fs []
  \\ hol_have (∃ i, FLOOKUP (heap_map 0 state.heap) i = some (state.a + state.n)) by_
       (fs [FLOOKUP_DEF, BIJ_DEF, SURJ_DEF, heap_map1_def]
        \\ first_x_assum match_mp_tac
        \\ fs [heap_addresses_APPEND, heap_addresses_def])
  \\ first_x_assum drule
  \\ hol_have (¬(is_final conf state (state.a + state.n))) by_
       (fs [is_final_def, heap_length_APPEND]
        \\ fs [heap_length_def, el_length_def])
  \\ fs []
  \\ strip_tac
  \\ match_mp_tac IMP_reachable_addresses
  \\ asm_exists_tac
  \\ fs []
  \\ fs [GSYM APPEND_ASSOC, heap_length_APPEND]
  \\ fs [heap_lookup_APPEND, heap_length_def, el_length_def, SUM, MAP]
  \\ fs [GSYM heap_length_def, heap_length_heap_expand]
  \\ ((pop_mp)
      \\ (pop_mp))
  \\ fs []
  \\ rfs [heap_lookup_def]
  \\ rveq
  \\ fs []
  \\ rw_ []
  \\ asm_exists_tac
  \\ fs [])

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
              gc_state.h2 state' = [] ∧ gc_state.r4 state' = [] ∧ gc_state.r3 state' = [] ∧ gc_state.r2 state' = [] := by
  hol4 ⟨conf state clock⟩ (recInduct gc_move_loop_ind
  >- (rpt gen_tac
      \\ rpt strip_tac
      \\ once_rewrite_tac [gc_move_loop_def]
      \\ fs [SUBMAP_REFL])
  >- (rpt gen_tac
      \\ strip_tac
      \\ rpt gen_tac
      \\ rpt strip_tac
      \\ hol_have False by_ (fs [gc_inv_def]
                             \\ fs [heap_length_APPEND,heap_length_CONS]
                             \\ mp_tac_spec el_length_GT_0 [h] mp_tac
                             \\ TRY decide_tac))
  >- (rpt gen_tac
      \\ strip_tac
      \\ rpt gen_tac
      \\ (strip_tac
          \\ strip_tac
          \\ strip_tac
          \\ strip_tac)
      \\ once_rewrite_tac [gc_move_loop_def]
      \\ fs []
      \\ qpat_x_assum (_ → _) mp_tac
      \\ reverse impl_tac
      >- (rpt strip_tac
          \\ fs []
          \\ qsuff_tac (SUBMAP (heap_map 0 state.heap) (heap_map 0 (gc_move_data conf state).heap))
          >- metis_tac [SUBMAP_TRANS]
          \\ mp_tac_spec gc_move_data_thm [heap, roots0, conf, state] mp_tac
          \\ impl_tac
          >- fs []
          \\ rpt strip_tac
          \\ fs [])
      \\ mp_tac_spec gc_move_data_thm [heap, roots0, conf, state] mp_tac
      \\ impl_tac
      >- fs []
      \\ rpt strip_tac
      \\ rveq
      \\ fs []
      \\ hol_have (isDataElement h ∧ ¬(conf.limit < heap_length (state.h1 ++ h::h2))) by_
           (fs [gc_inv_def]
            \\ fs [heap_length_APPEND]
            \\ TRY decide_tac)
      \\ hol_have (heap_length state.h1 < heap_length (gc_move_data conf state).h1 ∧ heap_length state.r1 ≤ heap_length (gc_move_data conf state).r1) by_
           (hol_have (∀ s : gc_state β α, heap_length state.h1 < heap_length s.h1 ∧ heap_length state.r1 ≤ heap_length s.r1 → heap_length state.h1 < heap_length (gc_move_data conf s).h1 ∧ heap_length state.r1 ≤ heap_length (gc_move_data conf s).r1) by_
              (gen_tac
               \\ strip_tac
               \\ mp_tac_spec gc_move_data_heap_length [conf, s, gc_move_data conf s] mp_tac
               \\ simp_ [marker.Abbrev_def]
               \\ strip_tac
               \\ decide_tac)
            \\ once_rewrite_tac [gc_move_data_def]
            \\ Cases_on h
            \\ fs [isDataElement_def]
            \\ pairarg_tac
            \\ fs []
            \\ qpat_x_assum (∀ s, bbb) match_mp_tac
            \\ drule gc_move_list_heap_length
            \\ fs []
            \\ fs [heap_length_APPEND]
            \\ fs [heap_length_def,el_length_def]
            \\ qabbrev_tac state1 = ({ state' with r3 := state'.r3 ++ [DataElement xs' n a], r2 := h2 })
            \\ hol_have (gc_inv conf state1 heap roots0) by_
                 (unabbrev state1
                  \\ mp_tac_spec gc_move_refs_lemma [conf, heap, roots0, ({ state with r4 := [], r2 := DataElement l n a :: h2 }), l, n, a, xs', h2, state'] mp_tac
                  \\ impl_tac
                  >- (fs []
                      \\ rpt gen_tac
                      \\ strip_tac
                      \\ conj_tac
                      >- (mp_tac_spec pointers_ok [conf, heap, roots0, ({ state with r4 := [], r2 := DataElement l n a :: h2 }), l, n, a, ptr, u] mp_tac
                          \\ fs [])
                      \\ mp_tac_spec reachable_addresses_gc_inv_r4 [conf, state, heap, roots0, l, n, a, h2, ptr, u] mp_tac
                      \\ fs [])
                  \\ fs [])
            \\ mp_tac_spec gc_move_refs_thm [heap, roots0, conf, state1] mp_tac
            \\ impl_tac
            >- fs []
            \\ rpt strip_tac
            \\ drule gc_move_list_IMP
            \\ strip_tac
            \\ unabbrev state1
            \\ fs [heap_length_APPEND]
            \\ fs [heap_length_def,el_length_def])
      \\ decide_tac)
  >- (rpt gen_tac
      \\ rpt strip_tac
      \\ hol_have False by_ (fs [gc_inv_def]
                             \\ fs [heap_length_APPEND,heap_length_CONS]
                             \\ mp_tac_spec el_length_GT_0 [h] mp_tac
                             \\ TRY decide_tac))
  >- (rpt gen_tac
      \\ strip_tac
      \\ (strip_tac
          \\ strip_tac
          \\ strip_tac)
      \\ once_rewrite_tac [gc_move_loop_def]
      \\ fs []
      \\ hol_have (gc_inv conf { state with r4 := [], r2 := h::h2 } heap roots0) by_
           (mp_tac_spec gc_move_loop_gc_inv [heap, roots0, conf, state, h, h2] mp_tac
            \\ fs [])
      \\ qpat_x_assum (_ → _) mp_tac
      \\ reverse impl_tac
      >- (rpt strip_tac
          \\ fs []
          \\ hol_have (SUBMAP (heap_map 0 state.heap) (heap_map 0 (gc_move_refs conf { state with r4 := [], r2 := h::h2 }).heap)) by_
               (mp_tac_spec gc_move_refs_thm [heap, roots0, conf, ({ state with r4 := [], r2 := h::h2 })] mp_tac
                \\ impl_tac
                >- fs []
                \\ rpt strip_tac
                \\ fs [])
          \\ metis_tac [SUBMAP_TRANS])
      \\ mp_tac_spec gc_move_refs_thm [heap, roots0, conf, ({ state with r4 := [], r2 := h::h2 })] mp_tac
      \\ impl_tac
      >- fs []
      \\ rpt strip_tac
      \\ rveq
      \\ fs []
      \\ hol_have (heap_length state.h1 ≤ heap_length (gc_move_refs conf { state with r4 := [], r2 := h::h2 }).h1 ∧ heap_length state.r1 < heap_length (gc_move_refs conf { state with r4 := [], r2 := h::h2 }).r1) by_
           (conj_tac
            >- (mp_tac_spec gc_move_refs_heap_length [conf, ({ state with r4 := [], r2 := h::h2 }), gc_move_refs conf ({ state with r4 := [], r2 := h::h2 })] mp_tac
                \\ fs [])
            \\ hol_have (isDataElement h) by_ fs [gc_inv_def]
            \\ once_rewrite_tac [gc_move_refs_eqn]
            \\ Cases_on h
            \\ fs [isDataElement_def]
            \\ pairarg_tac
            \\ fs []
            \\ qabbrev_tac state1 = ({ state' with r3 := state'.r3 ++ [DataElement xs' n a], r2 := h2 })
            \\ hol_have (gc_inv conf state1 heap roots0) by_
                 (unabbrev state1
                  \\ mp_tac_spec gc_move_refs_lemma [conf, heap, roots0, ({ state with r4 := [], r2 := DataElement l n a :: h2 }), l, n, a, xs', h2, state'] mp_tac
                  \\ impl_tac
                  >- (fs []
                      \\ rpt gen_tac
                      \\ strip_tac
                      \\ conj_tac
                      >- (mp_tac_spec pointers_ok [conf, heap, roots0, ({ state with r4 := [], r2 := DataElement l n a :: h2 }), l, n, a, ptr, u] mp_tac
                          \\ fs [])
                      \\ mp_tac_spec reachable_addresses_gc_inv_r4 [conf, state, heap, roots0, l, n, a, h2, ptr, u] mp_tac
                      \\ fs [])
                  \\ fs [])
            \\ mp_tac_spec gc_move_refs_thm [heap, roots0, conf, state1] mp_tac
            \\ impl_tac
            >- fs []
            \\ rpt strip_tac
            \\ drule gc_move_list_IMP
            \\ strip_tac
            \\ unabbrev state1
            \\ fs [heap_length_APPEND]
            \\ fs [heap_length_def,el_length_def])
      \\ decide_tac))

/- HOL4: heap_ok heap conf.limit ⇒
  gc_inv conf (empty_state with <|heap := heap; n := conf.limit; ok := (heap_length heap = conf.limit)|>) heap roots -/
theorem gc_inv_init {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (conf : gen_gc_conf β) (roots : List (heap_address α)) :
    heap_ok heap (gen_gc_conf.limit conf) →
      gc_inv conf
        { empty_state with n := gen_gc_conf.limit conf, ok := heap_length heap = gen_gc_conf.limit conf, heap := heap }
        heap roots := by
  hol4 ⟨⟩ (fs [heap_ok_def, gc_inv_def, empty_state_def]
  \\ rpt strip_tac
  >- fs [FILTER_LEMMA]
  >- res_tac
  >- fs [heaps_similar_REFL]
  >- (imp_res_tac heap_map_EMPTY
      \\ rw_ [heap_addresses_def, BIJ_DEF, INJ_DEF, SURJ_DEF])
  \\ fs [heap_expand_def]
  \\ rw_ [heap_lookup_def]
  \\ imp_res_tac heap_map_EMPTY
  \\ fs [FLOOKUP_DEF])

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
              gc_state.h2 state = [] ∧ gc_state.r4 state = [] ∧ gc_state.r3 state = [] ∧ gc_state.r2 state = [] := by
  hol4 ⟨conf roots heap⟩ (rpt strip_tac
  \\ mp_tac_spec gc_inv_init [heap, conf, roots] mp_tac
  \\ impl_tac
  >- fs []
  \\ strip_tac
  \\ fs [gen_gc_def]
  \\ pairarg_tac
  \\ fs []
  \\ drule gc_move_list_thm
  \\ disch_then (qspecl_then [roots] mp_tac)
  \\ impl_tac
  >- (fs [roots_ok_def, isSomeDataOrForward_def, reachable_addresses_def]
      \\ rpt strip_tac
      \\ res_tac
      \\ fs []
      \\ asm_exists_tac
      \\ fs [])
  \\ strip_tac
  \\ fs []
  \\ rveq
  \\ fs []
  \\ mp_tac_spec gc_move_loop_thm [heap, roots, conf, state, (gen_gc_conf.limit conf)] mp_tac
  \\ drule gc_move_list_IMP
  \\ simp_ [empty_state_def]
  \\ strip_tac
  \\ impl_tac
  >- fs []
  \\ strip_tac
  \\ fs []
  \\ strip_tac
  >- (qsuff_tac (ADDR_MAP (heap_map1 state.heap) roots = ADDR_MAP (heap_map1 (gc_move_loop conf state conf.limit).heap) roots)
      >- metis_tac []
      \\ match_mp_tac ADDR_MAP_EQ
      \\ rpt strip_tac
      \\ fs [heap_map1_def, SUBMAP_DEF]
      \\ metis_tac [])
  \\ fs [heap_map1_def, SUBMAP_DEF]
  \\ metis_tac [])

/- HOL4: ∀xs j ys. j < heap_length xs ⇒ heap_lookup j (xs ++ ys) = heap_lookup j xs -/
theorem LESS_IMP_heap_lookup {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (j : Nat) (ys : List (heap_element α β)) :
    j < heap_length xs → heap_lookup j (APPEND xs ys) = heap_lookup j xs := by
  hol4 ⟨xs j ys⟩ (Induct
  \\ fs [heap_length_def, heap_lookup_def]
  \\ rw_ []
  \\ hol_have (j - el_length h < SUM (MAP el_length xs)) by_ decide_tac
  \\ fs [])

/- HOL4: ∀xs x j. heap_lookup j xs = SOME x ⇒ j ∈ heap_addresses 0 xs -/
theorem heap_lookup_IMP_heap_addresses {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (x : heap_element α β) (j : Nat) :
    heap_lookup j xs = some x → IN j (heap_addresses 0 xs) := by
  hol4 ⟨⟩ (strip_tac
  \\ drule heap_lookup_IMP_heap_addresses_GEN
  \\ disch_then (qspecl_then [0] mp_tac)
  \\ simp_ [])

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
    ¬MEM (heap_element.DataElement xs l d) (heap_expand n) := by
  hol4 ⟨n⟩ (Cases
  \\ fs [MEM, heap_expand_def])

/- HOL4: ∀n. FILTER isForwardPointer (heap_expand n) = [] -/
theorem FILTER_isForward_heap_expand_lemma {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) :
    (FILTER isForwardPointer (heap_expand n) : List (heap_element α β)) = [] := by
  hol4 ⟨n⟩ (fs [FILTER, heap_expand_def, isForwardPointer_def]
  \\ Cases
  \\ fs [isForwardPointer_def])

/- HOL4: heap_lookup j ys = SOME z ⇒ heap_lookup (j + heap_length [x]) (x::ys) = SOME z -/
theorem heap_lookup_CONS_IMP {β α : Type} [Nonempty β] [Nonempty α] (j : Nat) (ys : List (heap_element α β)) (z : heap_element α β) (x : heap_element α β) :
    heap_lookup j ys = some z → heap_lookup (j + heap_length [x]) (x :: ys) = some z := by
  hol4 ⟨⟩ (fs [heap_lookup_def]
  \\ strip_tac
  \\ CASE_TAC
  >- (Cases_on x
      \\ fs [heap_length_def, el_length_def])
  \\ CASE_TAC
  \\ fs [heap_length_def, el_length_def])

/- HOL4: ∀xs j ys z. heap_lookup j ys = SOME z ⇒ heap_lookup (heap_length xs + j) (xs ⧺ ys) = SOME z -/
theorem heap_lookup_PREPEND_EXTEND {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (j : Nat) (ys : List (heap_element α β)) (z : heap_element α β) :
    heap_lookup j ys = some z → heap_lookup (heap_length xs + j) (APPEND xs ys) = some z := by
  hol4 ⟨xs j ys z⟩ (match_mp_tac SNOC_INDUCT
  \\ strip_tac
  >- fs [heap_length_def]
  \\ fs [SNOC_APPEND]
  \\ fs [heap_length_APPEND]
  \\ (strip_tac
      \\ strip_tac)
  \\ rpt gen_tac
  \\ fs []
  \\ pop_assum (qspecl_then [(j + heap_length [x]), ([x]++ys)] assume_tac)
  \\ strip_tac
  \\ qsuff_tac (heap_lookup (j + heap_length [x]) ([x] ++ ys) = some z)
  >- fs []
  \\ fs [APPEND]
  \\ fs [heap_lookup_CONS_IMP])

/- HOL4: ∀conf roots heap.
    roots_ok roots heap ∧ heap_ok heap conf.limit ⇒
    ∃state roots' heap'.
      heap' = state.h1 ++ heap_expand state.n ++ state.r1 ∧ gen_gc conf (roots,heap) = (roots',state) ∧ state.ok ∧
      state.a = heap_length state.h1 ∧ roots_ok roots' heap' ∧ heap_ok heap' conf.limit -/
set_option maxHeartbeats 2000000 in
theorem gen_gc_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) :
    roots_ok roots heap ∧ heap_ok heap (gen_gc_conf.limit conf) →
      ∃ state roots' heap',
        heap' = APPEND (APPEND (gc_state.h1 state) (heap_expand (gc_state.n state))) (gc_state.r1 state) ∧
          gen_gc conf (roots, heap) = (roots', state) ∧
            gc_state.ok state ∧
              gc_state.a state = heap_length (gc_state.h1 state) ∧
                roots_ok roots' heap' ∧ heap_ok heap' (gen_gc_conf.limit conf) := by
  hol4 ⟨conf roots heap⟩ (rpt strip_tac
  \\ drule gen_gc_thm
  \\ disch_then drule
  \\ strip_tac
  \\ fs [gc_inv_def]
  \\ rpt strip_tac
  >- (fs [roots_ok_def, isSomeDataElement_def]
      \\ rpt strip_tac
      \\ fs [heap_map1_def]
      \\ imp_res_tac MEM_ADDR_MAP
      \\ res_tac
      \\ (hol_have (FLOOKUP (heap_map 0 state.heap) y = some ptr) by_ fs [FLOOKUP_DEF])
      \\ metis_tac [])
  \\ fs [heap_ok_def]
  \\ simp_ [heap_length_APPEND]
  \\ fs [heap_length_heap_expand]
  \\ strip_tac
  >- (fs [FILTER_APPEND]
      \\ fs [FILTER_isForward_heap_expand_lemma]
      \\ fs [EVERY_isDataElement_IMP_LEMMA])
  \\ hol_have (heap_length (state.h1 ++ heap_expand state.n) = state.a + state.n) by_ fs [heap_length_APPEND, heap_length_heap_expand]
  \\ rpt strip_tac
  >- (hol_have (∃ j, heap_lookup j state.h1 = some (DataElement xs l d)) by_ metis_tac [MEM_IMP_heap_lookup, MEM_APPEND]
      \\ hol_have (∃ i, (FLOOKUP (heap_map 0 state.heap) i = some j)) by_
           (drule heap_lookup_IMP_heap_addresses
            \\ fs [BIJ_DEF, SURJ_DEF, heap_map1_def, FLOOKUP_DEF])
      \\ drule heap_lookup_EXTEND
      \\ disch_then (qspecl_then [(heap_expand state.n ++ state.r1)] assume_tac)
      \\ fs []
      \\ res_tac
      \\ rveq
      \\ hol_have (is_final conf state j) by_
           (simp_ [is_final_def]
            \\ imp_res_tac heap_lookup_LESS
            \\ fs [])
      \\ fs []
      \\ rveq
      \\ subst_vars
      \\ drule MEM_ADDR_MAP
      \\ strip_tac
      \\ fs [heap_map1_def, FLOOKUP_DEF]
      \\ res_tac
      \\ rfs []
      \\ rveq
      \\ res_tac
      \\ fs [isSomeDataElement_def])
  >- fs [MEM_heap_expand_FALSE]
  \\ hol_have (∃ j, heap_lookup j state.r1 = some (DataElement xs l d)) by_ metis_tac [MEM_IMP_heap_lookup, MEM_APPEND]
  \\ hol_have (∃ i, (FLOOKUP (heap_map 0 state.heap) i = some (state.a + state.n + j))) by_
       (drule heap_lookup_IMP_heap_addresses_GEN
        \\ disch_then (qspecl_then [(state.a + state.n)] assume_tac)
        \\ fs [BIJ_DEF, SURJ_DEF, heap_map1_def, FLOOKUP_DEF])
  \\ drule heap_lookup_PREPEND_EXTEND
  \\ disch_then (qspecl_then [(state.h1 ++ heap_expand state.n)] mp_tac)
  \\ strip_tac
  \\ rfs []
  \\ res_tac
  \\ rveq
  \\ hol_have (is_final conf state (state.a + state.n + j)) by_ simp_ [is_final_def, heap_length_def]
  \\ fs []
  \\ rveq
  \\ subst_vars
  \\ drule MEM_ADDR_MAP
  \\ strip_tac
  \\ fs [heap_map1_def, FLOOKUP_DEF]
  \\ res_tac
  \\ rfs []
  \\ rveq
  \\ res_tac
  \\ fs [isSomeDataElement_def])

/- HOL4: ∀heap n k. n ∈ heap_addresses k heap ⇒ k ≤ n ∧ n < k + heap_length heap -/
theorem IN_heap_addresses_LESS {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (n : Nat) (k : Nat) :
    IN n (heap_addresses k heap) → k ≤ n ∧ n < k + heap_length heap := by
  hol4 ⟨heap n k⟩ (Induct
  \\ fs [heap_addresses_def, heap_length_def]
  \\ rpt strip_tac
  \\ rpt rveq
  \\ res_tac
  \\ with_thm el_length_NOT_0 (qspecl_then [h] assume_tac)
  \\ decide_tac)

/- HOL4: ∀xs n ys x. heap_lookup n xs = SOME x ⇒ heap_lookup n (xs ++ ys) = SOME x -/
theorem heap_lookup_EXTEND {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (n : Nat) (ys : List (heap_element α β)) (x : heap_element α β) :
    heap_lookup n xs = some x → heap_lookup n (APPEND xs ys) = some x := by
  hol4 ⟨xs n ys x⟩ (Induct
  \\ fs [heap_lookup_def]
  \\ rw_ [])

/- HOL4: ∀conf roots heap.
    roots_ok roots heap ∧ heap_ok heap conf.limit ⇒
    ∃state f.
      gen_gc conf (roots,heap) = (ADDR_MAP (FAPPLY f) roots,state) ∧ FDOM f = reachable_addresses roots heap ∧
      FRANGE f = {a | isSomeDataElement (heap_lookup a (state.h1 ++ heap_expand state.n ++ state.r1))} ∧
      heap_length (state.h1 ++ state.r1) = heap_length (heap_filter (FDOM f) heap) ∧
      gc_related f heap (state.h1 ++ heap_expand state.n ++ state.r1) ∧ EVERY isDataElement (state.h1 ++ state.r1) -/
set_option maxHeartbeats 2000000 in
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
                  EVERY isDataElement (APPEND (gc_state.h1 state) (gc_state.r1 state)) := by
  hol4 ⟨conf roots heap⟩ (rpt strip_tac
  \\ mp_tac_spec gen_gc_thm [conf, roots, heap] mp_tac
  \\ simp_ []
  \\ strip_tac
  \\ fs []
  \\ qexists_tac (heap_map 0 state.heap)
  \\ hol_have (FAPPLY (heap_map 0 state.heap) = heap_map1 state.heap) by_ fs [heap_map1_def, FUN_EQ_THM]
  \\ fs []
  \\ fs [gc_related_def, gc_inv_def, BIJ_DEF]
  \\ conj_asm1_tac
  >- (fs [EXTENSION]
      \\ rpt strip_tac
      \\ rw_ []
      \\ eq_tac
      \\ rw_ []
      >- (fs [FLOOKUP_DEF]
          \\ metis_tac [])
      \\ fs [reachable_addresses_def]
      \\ hol_have (IN x' (FDOM (heap_map 0 state.heap))) by_ res_tac
      \\ pop_mp
      \\ pop_mp
      \\ qspec_tac (x, x)
      \\ qspec_tac (x', x')
      \\ ho_match_mp_tac RTC_INDUCT
      \\ fs []
      \\ rw_ []
      \\ first_x_assum match_mp_tac
      \\ fs [FLOOKUP_DEF]
      \\ fs [gc_edge_def]
      \\ qpat_x_assum (∀ i, FDOM (heap_map 0 state.heap) i → bbb) drule
      \\ fs []
      \\ strip_tac
      \\ first_x_assum irule
      \\ conj_tac
      >- metis_tac []
      \\ hol_have (IN (heap_map1 state.heap x'') (UNION (heap_addresses 0 state.h1) (heap_addresses (state.a + state.n) state.r1))) by_ fs [INJ_DEF]
      \\ fs []
      \\ pop_mp
      \\ strip_tac
      \\ drule IN_heap_addresses_LESS
      \\ simp_ [is_final_def]
      \\ fs [heap_length_def]
      \\ decide_tac)
  \\ strip_tac
  >- (pop_assum kall_tac
      \\ fs [FRANGE_DEF, EXTENSION]
      \\ qpat_x_assum (FAPPLY (heap_map 0 state.heap) = bbb) (gsym assume_tac)
      \\ fs [isSomeDataElement_def]
      \\ rw_ []
      \\ eq_tac
      \\ rw_ []
      >- (fs [FLOOKUP_DEF]
          \\ res_tac
          \\ fs []
          \\ fs [])
      \\ fs [SURJ_DEF]
      \\ first_x_assum match_mp_tac
      \\ imp_res_tac heap_lookup_IMP_heap_addresses
      \\ pop_mp
      \\ once_rewrite_tac [GSYM APPEND_ASSOC]
      \\ simp_ [Once heap_addresses_APPEND]
      \\ Cases_on (IN x (heap_addresses 0 state.h1))
      \\ simp_ []
      \\ simp_ [Once heap_addresses_APPEND, heap_length_heap_expand]
      \\ strip_tac
      \\ fs []
      \\ drule IN_heap_addresses_LESS
      \\ strip_tac
      \\ qpat_x_assum (heap_lookup x _ = some _) mp_tac
      \\ once_rewrite_tac [GSYM APPEND_ASSOC]
      \\ simp_ [heap_lookup_APPEND, heap_length_heap_expand]
      \\ fs [heap_length_heap_expand, heap_length_APPEND]
      \\ fs [heap_expand_def, heap_lookup_def])
  \\ strip_tac
  >- (qsuff_tac (heap_length (state.h1 ++ state.r1) = heap_length (heap_filter (UNION (heap_addresses 0 state.h1) (heap_addresses (state.a + state.n) state.r1)) (state.h1 ++ heap_expand state.n ++ state.r1)))
      >- (fs []
          \\ strip_tac
          \\ match_mp_tac heap_length_heap_filter_eq
          \\ fs [FLOOKUP_DEF, BIJ_DEF]
          \\ asm_exists_tac
          \\ fs []
          \\ TRY (metis_tac [FDOM_FINITE])
          \\ TRY (match_mp_tac Hol4Base.FINITE_sub
                  \\ qexists_tac (heap_addresses 0 (state.h1 ++ heap_expand state.n ++ state.r1))
                  \\ conj_tac
                  >- fs [FINITE_heap_addresses]
                  \\ rw_ [SUBSET_DEF]
                  \\ fs [heap_addresses_APPEND, heap_length_APPEND, heap_length_heap_expand])
          \\ rw_ []
          \\ res_tac
          \\ fs []
          \\ fs [])
      \\ qpat_x_assum (heap_length state.h1 = state.a) (gsym assume_tac)
      \\ fs []
      \\ fs [heap_filter_def]
      \\ rewrite_tac [GSYM APPEND_ASSOC]
      \\ rewrite_tac [heap_filter_aux_APPEND, ADD_CLAUSES, heap_filter_aux_heap_addresses_UNION]
      \\ fs [heap_length_heap_expand]
      \\ rewrite_tac [heap_filter_aux_APPEND, ADD_CLAUSES, heap_filter_aux_heap_addresses_UNION]
      \\ fs [heap_length_APPEND]
      \\ rw_ [heap_expand_def]
      \\ fs [gc_shared.heap_filter_aux]
      >- (once_rewrite_tac [UNION_COMM]
          \\ rewrite_tac [heap_filter_aux_heap_addresses_UNION]
          \\ fs [heap_length_def]
          \\ decide_tac)
      \\ once_rewrite_tac [UNION_COMM]
      \\ rewrite_tac [heap_filter_aux_heap_addresses_UNION]
      \\ fs []
      \\ rw_ []
      >- (hol_have (IN (heap_length state.h1) (heap_addresses (heap_length state.h1 + state.n) state.r1) ∨ IN (heap_length state.h1) (heap_addresses 0 state.h1)) by_
            (pop_mp
             \\ exact id)
          \\ pop_mp
          \\ strip_tac
          \\ drule IN_heap_addresses_LESS
          \\ decide_tac)
      \\ fs [heap_length_def])
  \\ pop_assum kall_tac
  \\ rpt strip_tac
  >- (fs [INJ_DEF]
      \\ rpt strip_tac
      \\ hol_have (FLOOKUP (heap_map 0 state.heap) x = some (heap_map1 state.heap x)) by_ fs [FLOOKUP_DEF]
      \\ res_tac
      \\ fs []
      \\ fs [isSomeDataElement_def])
  >- (hol_have (FLOOKUP (heap_map 0 state.heap) i = some (heap_map1 state.heap i)) by_ fs [FLOOKUP_DEF]
      \\ res_tac
      \\ fs []
      \\ fs []
      \\ fs [isSomeDataElement_def])
  >- (hol_have (FLOOKUP (heap_map 0 state.heap) i = some (heap_map1 state.heap i)) by_ fs [FLOOKUP_DEF]
      \\ res_tac
      \\ fs []
      \\ fs []
      \\ hol_have (is_final conf state (heap_map1 state.heap i)) by_
           (hol_have (IN (heap_map1 state.heap i) (UNION (heap_addresses 0 state.h1) (heap_addresses (state.a + state.n) state.r1))) by_
              (qpat_x_assum (INJ _ _ _) mp_tac
               \\ simp_ [INJ_DEF]
               \\ strip_tac
               \\ first_x_assum match_mp_tac
               \\ fs [])
            \\ pop_mp
            \\ simp_ [IN_UNION, is_final_def]
            \\ strip_tac
            \\ imp_res_tac IN_heap_addresses_LESS
            \\ fs [heap_length_def]
            \\ decide_tac)
      \\ fs [])
  \\ hol_have (FLOOKUP (heap_map 0 state.heap) i = some (heap_map1 state.heap i)) by_ fs [FLOOKUP_DEF]
  \\ res_tac
  \\ fs []
  \\ fs []
  \\ rveq
  \\ fs []
  \\ hol_have (is_final conf state (heap_map1 state.heap i)) by_
       (hol_have (IN (heap_map1 state.heap i) (UNION (heap_addresses 0 state.h1) (heap_addresses (state.a + state.n) state.r1))) by_
          (qpat_x_assum (INJ _ _ _) mp_tac
           \\ simp_ [INJ_DEF]
           \\ strip_tac
           \\ first_x_assum match_mp_tac
           \\ fs [])
        \\ pop_mp
        \\ simp_ [IN_UNION, is_final_def]
        \\ strip_tac
        \\ imp_res_tac IN_heap_addresses_LESS
        \\ fs [heap_length_def]
        \\ decide_tac)
  \\ fs []
  \\ rveq
  \\ fs []
  \\ res_tac
  \\ fs [])

/- HOL4: ∀heap n a d c x. gc_forward_ptr n heap a d c = (x,T) ⇒ c -/
theorem gc_forward_ptr_ok {α β : Type} [Nonempty α] [Nonempty β] (heap : List (heap_element α β)) (n : Nat) (a : Nat) (d : α) (c : Prop) (x : List (heap_element α β)) :
    gc_forward_ptr n heap a d c = (x, True) → c := by
  hol4 ⟨⟩ (Cases_on c
  \\ fs []
  \\ qspec_tac (x, x)
  \\ qspec_tac (n, n)
  \\ Induct_on heap
  \\ simp_ [Once gc_forward_ptr_def]
  \\ rpt strip_tac
  \\ every_case_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rfs [])

/- HOL4: gc_move conf state x = (x',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (state : gc_state α β) (x : heap_address α) (x' : heap_address α) (state' : gc_state α β) :
    gc_move conf state x = (x', state') ∧ gc_state.ok state' → gc_state.ok state := by
  hol4 ⟨⟩ (Cases_on x
  \\ fs [gc_move_def]
  \\ Cases_on (heap_lookup n state.heap)
  \\ fs []
  \\ rpt strip_tac
  \\ fs [gc_state_component_equality]
  \\ Cases_on x
  \\ fs [gc_state_component_equality]
  \\ pairarg_tac
  \\ Cases_on (conf.isRef b)
  \\ fs []
  \\ TRY pairarg_tac
  \\ fs [gc_state_component_equality]
  \\ rpt rveq
  \\ imp_res_tac gc_forward_ptr_ok)

/- HOL4: ∀xs xs' state state'. gc_move_list conf state xs = (xs',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_list_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') ∧ gc_state.ok state' → gc_state.ok state := by
  hol4 ⟨xs xs' state state'⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ res_tac
  \\ fs []
  \\ imp_res_tac gc_move_ok)

/- HOL4: ∀conf s. (gc_move_data conf s).ok ⇒ s.ok -/
theorem gc_move_data_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (s : gc_state β α) :
    gc_state.ok (gc_move_data conf s) → gc_state.ok s := by
  hol4 ⟨conf s⟩ (recInduct gc_move_data_ind
  \\ rw_ []
  \\ pop_mp
  \\ once_rewrite_tac [gc_move_data_def]
  \\ rpt (CASE_TAC
          \\ simp_ [])
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ res_tac
  \\ imp_res_tac gc_move_list_ok)

/- HOL4: ∀conf s. (gc_move_data conf s).ok ⇒ (gc_move_data conf s).h2 = [] -/
theorem gc_move_data_h2 {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (s : gc_state β α) :
    gc_state.ok (gc_move_data conf s) → gc_state.h2 (gc_move_data conf s) = [] := by
  hol4 ⟨conf s⟩ (recInduct gc_move_data_ind
  \\ rw_ []
  \\ pop_mp
  \\ once_rewrite_tac [gc_move_data_def]
  \\ rpt (CASE_TAC
          \\ simp_ [])
  \\ simp_ []
  \\ ((pop_mp)
      \\ (pop_mp))
  \\ simp_ [APPEND, GSYM APPEND_ASSOC]
  \\ pairarg_tac
  \\ fs []
  \\ rpt strip_tac
  \\ res_tac)

/- HOL4: ∀conf s. (gc_move_refs conf s).ok ⇒ s.ok -/
theorem gc_move_refs_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (s : gc_state β α) :
    gc_state.ok (gc_move_refs conf s) → gc_state.ok s := by
  hol4 ⟨conf s⟩ (recInduct gc_move_refs_ind
  \\ rw_ []
  \\ pop_mp
  \\ once_rewrite_tac [gc_move_refs_def]
  \\ rpt (CASE_TAC
          \\ simp_ [])
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ res_tac
  \\ imp_res_tac gc_move_list_ok)

/- HOL4: ∀conf s c. (gc_move_loop conf s c).ok ⇒ s.ok -/
theorem gc_move_loop_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf α) (s : gc_state β α) (c : Nat) :
    gc_state.ok (gc_move_loop conf s c) → gc_state.ok s := by
  hol4 ⟨conf s c⟩ (recInduct gc_move_loop_ind
  \\ rw_ []
  \\ pop_mp
  \\ once_rewrite_tac [gc_move_loop_def]
  \\ every_case_tac
  \\ fs []
  \\ strip_tac
  \\ res_tac
  \\ imp_res_tac gc_move_refs_ok
  \\ imp_res_tac gc_move_data_ok
  \\ fs [])

/- HOL4: ∀xs xs' state state'. gc_move_list conf state xs = (xs',state') ⇒ LENGTH xs' = LENGTH xs -/
theorem gc_move_list_length {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') → LENGTH xs' = LENGTH xs := by
  hol4 ⟨xs xs' state state'⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ res_tac
  \\ fs [])

/- HOL4: gen_gc c (xs,heap) = (ys,s) ⇒ LENGTH ys = LENGTH xs -/
theorem gen_gc_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_conf β) (xs : List (heap_address α)) (heap : List (heap_element α β)) (ys : List (heap_address α)) (s : gc_state α β) :
    gen_gc c (xs, heap) = (ys, s) → LENGTH ys = LENGTH xs := by
  hol4 ⟨⟩ (fs [gen_gc_def]
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ imp_res_tac gc_move_list_length
  \\ rw_ []
  \\ fs [])

/- HOL4: gen_gc c (xs,heap) = (ys,s1) ∧ s1.ok ∧ roots_ok xs heap ∧ heap_ok heap c.limit ⇒ s1.a = heap_length s1.h1 -/
theorem gen_gc_a {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_conf β) (xs : List (heap_address α)) (heap : List (heap_element α β)) (ys : List (heap_address α)) (s1 : gc_state α β) :
    gen_gc c (xs, heap) = (ys, s1) ∧ gc_state.ok s1 ∧ roots_ok xs heap ∧ heap_ok heap (gen_gc_conf.limit c) →
      gc_state.a s1 = heap_length (gc_state.h1 s1) := by
  hol4 ⟨⟩ (strip_tac
  \\ imp_res_tac gen_gc_thm
  \\ fs []
  \\ rveq
  \\ fs []
  \\ fs [gc_inv_def])

end gen_gc
