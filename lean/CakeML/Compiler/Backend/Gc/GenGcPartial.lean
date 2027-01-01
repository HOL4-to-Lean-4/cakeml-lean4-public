import CakeML.Compiler.Backend.Gc.GenGcPartialDefs
import CakeML.Compiler.Backend.Gc.GenGc
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option maxHeartbeats 4000000
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors gc_shared gen_gc finite_map words integer_word
hol4_simps gc_shared.heap_length_NIL gc_shared.heap_split_0

namespace gen_gc_partial
open HOL
open gc_shared (ADDR_APPLY ADDR_MAP el_length empty_state gc_forward_ptr gc_related gc_state heap_address heap_addresses heap_element heap_expand heap_filter heap_length heap_lookup heap_map heap_map1 heap_ok heap_restrict heap_segment heap_split heaps_similar isDataElement isForwardPointer isSomeDataElement isSomeDataOrForward reachable_addresses roots_ok)
open gc_shared.heap_element (DataElement ForwardPointer Unused)
open gc_shared.heap_address (Pointer Data)
open gen_gc (gc_move gc_move_data gc_move_list gen_gc gen_gc_conf)

instance {α β : Type} [Nonempty α] : Nonempty (data_sort α β) := ⟨.Protected (Classical.choice inferInstance)⟩

/- HOL4: ∀x x' state state1.
    gc_move conf state x = (x',state1) ⇒
    state1.old = state.old ∧ state1.h1 = state.h1 ∧ state1.r4 = state.r4 ∧ state1.r3 = state.r3 ∧ state1.r2 = state.r2 ∧
    state1.r1 = state.r1 -/
theorem gc_move_IMP {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (x : heap_address α) (x' : heap_address α) (state : gc_state α β) (state1 : gc_state α β) :
    gc_move conf state x = (x', state1) →
      gc_state.old state1 = gc_state.old state ∧
        gc_state.h1 state1 = gc_state.h1 state ∧
          gc_state.r4 state1 = gc_state.r4 state ∧
            gc_state.r3 state1 = gc_state.r3 state ∧
              gc_state.r2 state1 = gc_state.r2 state ∧ gc_state.r1 state1 = gc_state.r1 state := by
  hol4 ⟨x x' state state1⟩ (Cases
  \\ fs [gc_move_def]
  \\ (strip_tac
      \\ strip_tac
      \\ strip_tac)
  \\ CASE_TAC
  >- fs [gc_state_component_equality]
  \\ strip_tac
  \\ fs []
  \\ Cases_on (heap_lookup n state.heap)
  \\ fs [gc_state_component_equality]
  \\ Cases_on x
  \\ fs [gc_state_component_equality]
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ fs [gc_state_component_equality])

/- HOL4: ∀xs xs' state state1.
    gc_move_list conf state xs = (xs',state1) ⇒
    LENGTH xs = LENGTH xs' ∧ state1.old = state.old ∧ state1.h1 = state.h1 ∧ state1.r4 = state.r4 ∧
    state1.r3 = state.r3 ∧ state1.r2 = state.r2 ∧ state1.r1 = state.r1 -/
theorem gc_move_list_IMP {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state1 : gc_state α β) :
    gc_move_list conf state xs = (xs', state1) →
      LENGTH xs = LENGTH xs' ∧
        gc_state.old state1 = gc_state.old state ∧
          gc_state.h1 state1 = gc_state.h1 state ∧
            gc_state.r4 state1 = gc_state.r4 state ∧
              gc_state.r3 state1 = gc_state.r3 state ∧
                gc_state.r2 state1 = gc_state.r2 state ∧ gc_state.r1 state1 = gc_state.r1 state := by
  hol4 ⟨xs xs' state state1⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ (strip_tac
      \\ strip_tac
      \\ strip_tac
      \\ strip_tac
      \\ strip_tac)
  \\ pairarg_tac
  \\ Cases_on xs'
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rpt rveq
  \\ drule gc_move_IMP
  \\ metis_tac [])

/- HOL4: ∀conf state state1.
    gc_move_data conf state = state1 ⇒
    state1.old = state.old ∧ state1.r1 = state.r1 ∧ state1.r2 = state.r2 ∧ state1.r3 = state.r3 ∧ state1.r4 = state.r4 -/
theorem gc_move_data_IMP {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf α) (state : gc_state β α) (state1 : gc_state β α) :
    gc_move_data conf state = state1 →
      gc_state.old state1 = gc_state.old state ∧
        gc_state.r1 state1 = gc_state.r1 state ∧
          gc_state.r2 state1 = gc_state.r2 state ∧
            gc_state.r3 state1 = gc_state.r3 state ∧ gc_state.r4 state1 = gc_state.r4 state := by
  hol4 ⟨conf state state1⟩ (recInduct gc_move_data_ind
  \\ rpt gen_tac
  \\ strip_tac
  \\ once_rewrite_tac [gc_move_data_def]
  \\ CASE_TAC
  \\ CASE_TAC
  \\ fs []
  \\ CASE_TAC
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rfs []
  \\ drule gc_move_list_IMP
  \\ strip_tac
  \\ fs [])

/- HOL4: ∀conf state refs state1 refs1.
    gc_move_ref_list conf state refs = (refs1,state1) ⇒
    state1.old = state.old ∧ state1.r1 = state.r1 ∧ state1.r2 = state.r2 ∧ heap_length refs = heap_length refs1 ∧
    ∀ptr. isSomeDataElement (heap_lookup ptr refs) ⇒ isSomeDataElement (heap_lookup ptr refs1) -/
theorem gc_move_ref_list_IMP {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (state : gc_state β α) (refs : List (heap_element β γ)) (state1 : gc_state β α) (refs1 : List (heap_element β γ)) :
    gc_move_ref_list conf state refs = (refs1, state1) →
      gc_state.old state1 = gc_state.old state ∧
        gc_state.r1 state1 = gc_state.r1 state ∧
          gc_state.r2 state1 = gc_state.r2 state ∧
            heap_length refs = heap_length refs1 ∧
              ∀ (ptr : Nat), isSomeDataElement (heap_lookup ptr refs) → isSomeDataElement (heap_lookup ptr refs1) := by
  hol4 ⟨conf state refs state1 refs1⟩ (recInduct gc_move_ref_list_ind
  \\ once_rewrite_tac [gc_move_ref_list_def]
  \\ fs []
  \\ rpt gen_tac
  \\ strip_tac
  \\ rpt gen_tac
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ drule gc_move_list_IMP
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ fs [heap_length_def, el_length_def]
  \\ simp_ [heap_lookup_def]
  \\ strip_tac
  \\ CASE_TAC
  \\ fs []
  >- simp_ [isSomeDataElement_def]
  \\ CASE_TAC
  \\ fs [el_length_def])

/- HOL4: ∀roots heap roots1 state1 heap_old heap_current heap_refs.
    partial_gc conf (roots,heap) = (roots1,state1) ∧ heap_segment (conf.gen_start,conf.refs_start) heap = SOME (heap_old,heap_current,heap_refs) ⇒
    state1.old = heap_old ∧ heap_length state1.r1 = heap_length heap_refs ∧ LENGTH roots = LENGTH roots1 ∧
    ∀ptr. isSomeDataElement (heap_lookup ptr heap_refs) ⇒ isSomeDataElement (heap_lookup ptr state1.r1) -/
theorem partial_gc_IMP {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) (heap_old : List (heap_element α β)) (heap_current : List (heap_element α β)) (heap_refs : List (heap_element α β)) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap =
          some (heap_old, heap_current, heap_refs) →
      gc_state.old state1 = heap_old ∧
        heap_length (gc_state.r1 state1) = heap_length heap_refs ∧
          LENGTH roots = LENGTH roots1 ∧
            ∀ (ptr : Nat),
              isSomeDataElement (heap_lookup ptr heap_refs) → isSomeDataElement (heap_lookup ptr (gc_state.r1 state1)) := by
  rintro ⟨hrun, hseg⟩
  let initial : gc_state α β :=
    { gc_shared.empty_state with
      old := heap_old, r2 := heap_refs, a := conf.gen_start
      n := heap_length heap_current, heap := heap }
  rcases hm : gc_move_list conf initial roots with ⟨rs, s⟩
  rcases hr : gc_move_ref_list conf s heap_refs with ⟨refs, t⟩
  simp only [partial_gc, hseg] at hrun
  rw [hm] at hrun
  simp only [hr, Prod.mk.injEq] at hrun
  obtain ⟨rfl, hd⟩ := hrun
  obtain ⟨hlen, hs, _⟩ := gc_move_list_IMP conf roots rs initial s hm
  obtain ⟨ht, _, _, href, hlookup⟩ := gc_move_ref_list_IMP conf s heap_refs t refs hr
  obtain ⟨ho, h1, _⟩ := gc_move_data_IMP conf { t with r2 := [], r1 := refs } state1 hd
  change state1.old = t.old at ho
  change state1.r1 = refs at h1
  rw [h1]
  exact ⟨ho.trans (ht.trans hs), href.symm, hlen, hlookup⟩

/- HOL4: ∀xs. heap_length (to_gen_heap_list conf xs) = heap_length xs -/
theorem to_gen_heap_list_heap_length {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) :
    heap_length (to_gen_heap_list conf xs) = heap_length xs := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [to_gen_heap_list_def]
  \\ Cases
  \\ fs [heap_length_def, to_gen_heap_element_def, el_length_def])

/- HOL4: ∀xs ys. has_old_ptr conf (xs ⧺ ys) = has_old_ptr conf xs ∪ has_old_ptr conf ys -/
theorem has_old_ptr_APPEND {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    has_old_ptr conf (APPEND xs ys) = UNION (has_old_ptr conf xs) (has_old_ptr conf ys) := by
  hol4 ⟨xs ys⟩ (fs [EXTENSION, IN_UNION]
  \\ fs [IN_DEF, has_old_ptr_def]
  \\ rw_ []
  \\ eq_tac
  \\ rw_ []
  \\ metis_tac [])

/- HOL4: has_old_ptr conf [DataElement xs x1 x2] = all_old_ptrs conf xs -/
theorem has_old_ptr_simp {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf α) (xs : List (heap_address β)) (x1 : Nat) (x2 : γ) :
    has_old_ptr conf [heap_element.DataElement xs x1 x2] = all_old_ptrs conf xs := by
  hol4 ⟨⟩ (fs [has_old_ptr_def, FUN_EQ_THM, all_old_ptrs_def])
attribute [hol_ss] has_old_ptr_simp

/- HOL4: ∀h2. heap_length (to_gen_heap_list conf h2) = heap_length h2 -/
theorem heap_length_to_gen_heap_list {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (h2 : List (heap_element α β)) :
    heap_length (to_gen_heap_list conf h2) = heap_length h2 := by
  hol4 ⟨h2⟩ (rewrite_tac [to_gen_heap_list_def]
  \\ Induct
  \\ fs [heap_length_def]
  \\ Cases
  \\ fs [to_gen_heap_element_def]
  \\ fs [el_length_def])
attribute [hol_ss] heap_length_to_gen_heap_list

/- HOL4: ∀x. el_length x ≠ 0 -/
theorem el_length_not_zero {α β : Type} [Nonempty α] [Nonempty β] (x : heap_element α β) : ¬el_length x = 0 := by
  hol4 ⟨x⟩ (Cases
  \\ EVAL_TAC
  \\ fs [])
attribute [hol_ss] el_length_not_zero

/- HOL4: ∀h1 h2. heap_split (heap_length h1) (h1 ++ h2) = SOME (h1,h2) -/
theorem heap_split_length {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_split (heap_length h1) (APPEND h1 h2) = some (h1, h2) := by
  hol4 ⟨h1 h2⟩ (Induct
  >- (fs [heap_length_def, heap_split_def]
      \\ Cases_on h2
      \\ fs [heap_split_def])
  \\ fs [heap_length_def]
  \\ fs [GSYM heap_length_def]
  \\ fs [heap_split_def]
  \\ Cases
  \\ fs [el_length_def])

/- HOL4: heap_segment (heap_length h1,heap_length h1 + heap_length h2) (h1 ⧺ h2 ⧺ h3) = SOME (h1,h2,h3) -/
theorem heap_segment_length {β α : Type} [Nonempty β] [Nonempty α] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (h3 : List (heap_element α β)) :
    heap_segment (heap_length h1, heap_length h1 + heap_length h2) (APPEND (APPEND h1 h2) h3) = some (h1, h2, h3) := by
  hol4 ⟨⟩ (fs [heap_segment_def]
  \\ rewrite_tac [heap_split_length, GSYM APPEND_ASSOC]
  \\ fs [heap_split_length])

/- HOL4: ∀ptr ptr' state state' ptr1' state1'.
    gc_move conf state ptr = (ptr',state') ∧ (∀ptr' u. ptr = Pointer ptr' u ⇒ ptr' < heap_length state.heap) ∧ heap_length state.heap = conf.limit ∧
    sim_inv conf heap0 state ∧ gc_move (to_gen_conf conf) (to_gen_state conf state) (to_gen_heap_address conf ptr) = (ptr1',state1') ∧ state1'.ok ⇒
    sim_inv conf heap0 state' ∧ (ptr1',state1') = (to_gen_heap_address conf ptr',to_gen_state conf state') ∧ all_old_ptrs conf [ptr'] ⊆ all_old_ptrs conf [ptr] -/
theorem gc_move_simulation {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (heap0 : List (heap_element α β)) (ptr : heap_address α) (ptr' : heap_address α) (state : gc_state α β) (state' : gc_state α β) (ptr1' : heap_address (data_sort (heap_address α) α)) (state1' : gc_state (data_sort (heap_address α) α) β) :
    gc_move conf state ptr = (ptr', state') ∧
        (∀ (ptr' : Nat) (u : α), ptr = heap_address.Pointer ptr' u → ptr' < heap_length (gc_state.heap state)) ∧
          heap_length (gc_state.heap state) = gen_gc_partial_conf.limit conf ∧
            sim_inv conf heap0 state ∧
              gen_gc.gc_move (to_gen_conf conf) (to_gen_state conf state) (to_gen_heap_address conf ptr) =
                  (ptr1', state1') ∧
                gc_state.ok state1' →
      sim_inv conf heap0 state' ∧
        (ptr1', state1') = (to_gen_heap_address conf ptr', to_gen_state conf state') ∧
          SUBSET (all_old_ptrs conf [ptr']) (all_old_ptrs conf [ptr]) := by
  hol4 ⟨ptr ptr' state state' ptr1' state1'⟩ (Cases_on ptr
  \\ fs [sim_inv_def]
  \\ rpt gen_tac
  \\ strip_tac
  \\ fs [to_gen_heap_address_def]
  >- (Cases_on (n < conf.gen_start)
      \\ fs []
      >- (fs [gc_move_def, gen_gc.gc_move_def]
          \\ rveq
          \\ hol_have (conf.gen_start ≤ conf.limit) by_
               (fs [gen_inv_def]
                \\ decide_tac)
          \\ fs [to_gen_heap_address_def, to_gen_state_def]
          \\ gvs [to_gen_heap_address_def, to_gen_state_def, SUBSET_DEF]
          \\ simp_ []
          \\ metis_tac [])
      \\ Cases_on (conf.refs_start ≤ n)
      \\ fs []
      >- (fs [gc_move_def, gen_gc.gc_move_def]
          \\ rveq
          \\ fs [to_gen_heap_address_def]
          \\ fs [to_gen_state_def]
          \\ gvs [to_gen_heap_address_def, to_gen_state_def, SUBSET_DEF]
          \\ simp_ []
          \\ metis_tac [])
      \\ qpat_x_assum (gen_inv conf state.heap) mp_tac
      \\ rewrite_tac [gen_inv_def]
      \\ strip_tac
      \\ drule heap_segment_IMP
      \\ strip_tac
      \\ hol_have ((to_gen_state conf state).heap = MAP (to_gen_heap_element conf) heap_current) by_ (simp_ [to_gen_state_def, to_gen_heap_def, to_gen_heap_list_def, heap_restrict_def])
      \\ hol_have (heap_lookup n state.heap = heap_lookup (n - conf.gen_start) heap_current) by_
           (qpat_x_assum (_ ++ _ ++ _ = state.heap) (gsym assume_tac)
            \\ simp_ [heap_lookup_APPEND, heap_length_APPEND])
      \\ hol_have (∀ (e : heap_element α β), el_length (to_gen_heap_element conf e) = el_length e) by_
           (Cases
            \\ simp_ [to_gen_heap_element_def, el_length_def])
      \\ hol_have (∀ (ys : List (heap_element α β)) (i : Nat), heap_lookup i (MAP (to_gen_heap_element conf) ys) = match heap_lookup i ys with | none => none | some y => some (to_gen_heap_element conf y)) by_
           (Induct
            \\ fs [heap_lookup_def, MAP]
            \\ rw_ []
            \\ fs [])
      \\ qpat_x_assum (gen_gc.gc_move _ _ _ = _) mp_tac
      \\ qpat_x_assum (gc_move conf state _ = _) mp_tac
      \\ simp_ [gc_move_def, gen_gc.gc_move_def]
      \\ Cases_on (heap_lookup (n - conf.gen_start) heap_current)
      \\ simp_ []
      >- (strip_tac
          \\ strip_tac
          \\ rveq
          \\ fs [])
      \\ Cases_on x
      \\ simp_ [to_gen_heap_element_def]
      >- (strip_tac
          \\ strip_tac
          \\ rveq
          \\ fs [])
      >- (strip_tac
          \\ strip_tac
          \\ rveq
          \\ hol_have (MEM (heap_element.ForwardPointer n' a' n'') state'.heap) by_
               (mp_tac_spec gen_gc.heap_lookup_IMP_MEM [state'.heap, n, heap_element.ForwardPointer n' a' n''] mp_tac
                \\ simp_ [])
          \\ hol_have (conf.gen_start ≤ n' ∧ n' < conf.refs_start) by_
               (first_x_assum match_mp_tac
                \\ qexistsl_tac [a', n'']
                \\ simp_ [])
          \\ hol_have (¬(n' < conf.gen_start) ∧ ¬(conf.refs_start ≤ n')) by_ decide_tac
          \\ hol_have (SUBSET (all_old_ptrs conf [Pointer n' a]) (all_old_ptrs conf [Pointer n a])) by_
               (rewrite_tac [SUBSET_DEF, IN_DEF, all_old_ptrs_def, MEM]
                \\ rpt strip_tac
                \\ fs []
                \\ rveq
                \\ decide_tac)
          \\ simp_ [to_gen_heap_address_def]
          \\ metis_tac [])
      \\ hol_have (MEM (heap_element.DataElement l n' b) heap_current) by_
           (mp_tac_spec gen_gc.heap_lookup_IMP_MEM [heap_current, n - conf.gen_start, heap_element.DataElement l n' b] mp_tac
            \\ simp_ [])
      \\ hol_have (¬conf.isRef b) by_ (qpat_x_assum (EVERY _ heap_current) mp_tac
                                       \\ simp_ [EVERY_MEM]
                                       \\ strip_tac
                                       \\ first_x_assum drule
                                       \\ simp_ [heap_element_is_ref_def])
      \\ mp_tac_spec heap_lookup_SPLIT [heap_current, n - conf.gen_start, heap_element.DataElement l n' b] mp_tac
      \\ impl_tac
      >- simp_ []
      \\ strip_tac
      \\ hol_have (n = heap_length (heap_old ++ ha)) by_
           (simp_ [heap_length_APPEND]
            \\ decide_tac)
      \\ hol_have (state.heap = (heap_old ++ ha) ++ heap_element.DataElement l n' b :: (hb ++ heap_refs)) by_
           (qpat_x_assum (_ ++ _ ++ _ = state.heap) mp_tac
            \\ simp_ [APPEND, APPEND_ASSOC])
      \\ hol_have (gc_forward_ptr n state.heap state.a a (state.ok ∧ n' + 1 ≤ state.n) = ((heap_old ++ ha) ++ heap_element.ForwardPointer state.a a n' :: (hb ++ heap_refs), state.ok ∧ n' + 1 ≤ state.n)) by_
           (mp_tac_spec gc_forward_ptr_thm [heap_old ++ ha, hb ++ heap_refs, l, n', state.a, b, a, state.ok ∧ n' + 1 ≤ state.n] mp_tac
            \\ simp_ [])
      \\ hol_have (heap_length (MAP (to_gen_heap_element conf) ha) = n - conf.gen_start) by_
           (mp_tac_spec heap_length_to_gen_heap_list [conf, ha] mp_tac
            \\ simp_ [to_gen_heap_list_def, MAP]
            \\ strip_tac
            \\ decide_tac)
      \\ hol_have (gc_forward_ptr (n - conf.gen_start) (MAP (to_gen_heap_element conf) heap_current) (state.a - conf.gen_start) (data_sort.Real a) (state.ok ∧ n' + 1 ≤ state.n) = (MAP (to_gen_heap_element conf) ha ++ heap_element.ForwardPointer (state.a - conf.gen_start) (data_sort.Real a) n' :: MAP (to_gen_heap_element conf) hb, state.ok ∧ n' + 1 ≤ state.n)) by_
           (mp_tac_spec gc_forward_ptr_thm [MAP (to_gen_heap_element conf) ha, MAP (to_gen_heap_element conf) hb, MAP (to_gen_heap_address conf) l, n', state.a - conf.gen_start, b, data_sort.Real a, state.ok ∧ n' + 1 ≤ state.n] mp_tac
            \\ simp_ [List.map_append, List.map_cons, MAP, to_gen_heap_element_def])
      \\ hol_have ((to_gen_conf conf).isRef b = false) by_ (simp_ [to_gen_conf_def])
      \\ hol_have (conf.isRef b = false) by_ (simp_ [])
      \\ hol_have ((to_gen_state conf state).a = state.a - conf.gen_start ∧ (to_gen_state conf state).n = state.n ∧ (to_gen_state conf state).ok = state.ok) by_ (simp_ [to_gen_state_def])
      \\ hol_have ((to_gen_state conf state).a + ((to_gen_state conf state).n - (n' + 1)) = (to_gen_state conf state).a + ((to_gen_state conf state).n - (n' + 1))) by_ (simp_ [])
      \\ gvs []
      \\ strip_tac
      \\ strip_tac
      \\ subst_vars
      \\ hol_have (state.ok ∧ n' + 1 ≤ state.n) by_ (gvs [])
      \\ hol_have (heap_length (ha ++ heap_element.ForwardPointer state.a a n' :: hb) = heap_length (ha ++ heap_element.DataElement l n' b :: hb)) by_ (simp_ [heap_length_APPEND, heap_length_def, el_length_def, MAP, SUM])
      \\ hol_have (heap_length heap_old = conf.gen_start) by_ (metis_tac [])
      \\ hol_have (heap_length heap_old + heap_length (ha ++ heap_element.DataElement l n' b :: hb) = conf.refs_start) by_
           (qpat_x_assum (heap_length (_ ++ _ ++ _ :: _) = conf.refs_start) mp_tac
            \\ simp_ [heap_length_APPEND])
      \\ hol_have (heap_segment (heap_length heap_old, heap_length heap_old + heap_length (ha ++ heap_element.ForwardPointer state.a a n' :: hb)) (heap_old ++ ha ++ heap_element.ForwardPointer state.a a n' :: (hb ++ heap_refs)) = some (heap_old, (ha ++ heap_element.ForwardPointer state.a a n' :: hb), heap_refs)) by_
           (mp_tac_spec heap_segment_length [heap_old, (ha ++ heap_element.ForwardPointer state.a a n' :: hb), heap_refs] mp_tac
            \\ rewrite_tac [HOL.APPEND.eq_def, List.append_assoc, List.cons_append]
            \\ simp_ [])
      \\ hol_have (conf.gen_start + heap_length (ha ++ heap_element.DataElement l n' b :: hb) = conf.refs_start) by_ (decide_tac)
      \\ hol_have (heap_segment (conf.gen_start, conf.refs_start) (heap_old ++ ha ++ heap_element.ForwardPointer state.a a n' :: (hb ++ heap_refs)) = some (heap_old, (ha ++ heap_element.ForwardPointer state.a a n' :: hb), heap_refs)) by_ (metis_tac [])
      \\ hol_have (∀ x, MEM x heap_old ∨ MEM x ha ∨ MEM x hb ∨ MEM x heap_refs ∨ x = heap_element.DataElement l n' b → MEM x state.heap) by_
           (qpat_x_assum (state.heap = _) mp_tac
            \\ simp_ [MEM_APPEND, MEM, List.mem_append, List.mem_cons]
            \\ strip_tac
            \\ rpt strip_tac
            \\ simp_ [])
      \\ hol_have (conf.gen_start ≤ state.a ∧ state.a < conf.refs_start) by_ (decide_tac)
      \\ simp_ []
      \\ rpt conj_tac
      >- simp_ [heap_element_is_ref_def]
      >- (metis_tac [])
      >- (metis_tac [])
      >- (decide_tac)
      >- (decide_tac)
      >- (qpat_x_assum (conf.gen_start + _ + _ = _) mp_tac
          \\ simp_ [heap_length_APPEND, heap_length_def, el_length_def, MAP, SUM]
          \\ decide_tac)
      >- (hol_have (∀ (l1 l2 : List (heap_element α β)), (∀ xs (l : Nat) (d : β), MEM (heap_element.DataElement xs l d) l1 → MEM (heap_element.DataElement xs l d) l2) → SUBSET (has_old_ptr conf l1) (has_old_ptr conf l2)) by_
            (rpt gen_tac
             \\ simp_ [SUBSET_DEF, IN_DEF, has_old_ptr_def]
             \\ rpt strip_tac
             \\ metis_tac [])
          \\ hol_have (SUBSET (has_old_ptr conf (heap_old ++ ha ++ heap_element.ForwardPointer state.a a n' :: (hb ++ heap_refs) ++ state.h1 ++ state.h2 ++ heap_element.DataElement l n' b :: state.r1)) (has_old_ptr conf (heap_old ++ ha ++ heap_element.DataElement l n' b :: (hb ++ heap_refs) ++ state.h1 ++ state.h2 ++ state.r1))) by_
               (first_x_assum match_mp_tac
                \\ simp_ [MEM_APPEND, MEM, List.mem_append, List.mem_cons]
                \\ rpt strip_tac
                \\ simp_ [])
          \\ metis_tac [SUBSET_TRANS])
      >- (simp_ [to_gen_state_def, to_gen_heap_def, to_gen_heap_list_def, List.map_append, List.map_cons, MAP, to_gen_heap_element_def]
          \\ hol_have (heap_restrict conf.gen_start conf.refs_start (heap_old ++ ha ++ heap_element.ForwardPointer state.a a n' :: (hb ++ heap_refs)) = ha ++ heap_element.ForwardPointer state.a a n' :: hb) by_
               (rewrite_tac [heap_restrict_def]
                \\ fs [])
          \\ simp_ [List.map_append, List.map_cons, MAP, to_gen_heap_element_def]
          \\ decide_tac)
      >- (rewrite_tac [SUBSET_DEF, IN_DEF, all_old_ptrs_def, MEM]
          \\ rpt strip_tac
          \\ fs []
          \\ rveq
          \\ decide_tac))
  \\ fs [gc_move_def, gen_gc.gc_move_def]
  \\ rveq
  \\ fs [to_gen_heap_address_def]
  \\ TRY (gvs []
          \\ metis_tac []))

/- HOL4: ∀n h m a ok h' ok'. gc_forward_ptr n h m a ok = (h',ok') ⇒ heap_length h = heap_length h' -/
theorem gc_forward_ptr_heap_length {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (h : List (heap_element α β)) (m : Nat) (a : α) (ok : Prop) (h' : List (heap_element α β)) (ok' : Prop) :
    gc_forward_ptr n h m a ok = (h', ok') → heap_length h = heap_length h' := by
  hol4 ⟨n h m a ok h' ok'⟩ (Induct_on h
  \\ rpt strip_tac
  \\ qpat_x_assum (gc_forward_ptr _ _ _ _ _ = _) (gsym assume_tac)
  \\ fs [gc_forward_ptr_def, heap_length_def]
  \\ every_case_tac
  \\ fs [el_length_def]
  \\ Cases_on (gc_forward_ptr (n - el_length h') h m a ok)
  \\ fs []
  \\ metis_tac [])

/- HOL4: gc_move conf state h = (x,state') ⇒ heap_length state.heap = heap_length state'.heap -/
theorem gc_move_heap_length {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (state : gc_state α β) (h : heap_address α) (x : heap_address α) (state' : gc_state α β) :
    gc_move conf state h = (x, state') → heap_length (gc_state.heap state) = heap_length (gc_state.heap state') := by
  hol4 ⟨⟩ (Cases_on h
  \\ rpt strip_tac
  \\ first_x_assum (gsym assume_tac)
  \\ fs [gc_move_def]
  \\ every_case_tac
  \\ fs [pair.ELIM_UNCURRY]
  \\ rfs []
  \\ metis_tac [pair_CASES, gc_forward_ptr_heap_length, FST])

/- HOL4: ∀h x state state'. gc_move_list conf state h = (x,state') ⇒ heap_length state.heap = heap_length state'.heap -/
theorem gc_move_list_heap_length {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (h : List (heap_address α)) (x : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state h = (x, state') → heap_length (gc_state.heap state) = heap_length (gc_state.heap state') := by
  hol4 ⟨h x state state'⟩ (Induct_on h
  \\ rpt strip_tac
  \\ first_x_assum (gsym assume_tac)
  \\ fs [gc_move_list_def]
  \\ ((pairarg_tac
       \\ fs [])
      \\ (pairarg_tac
          \\ fs []))
  \\ metis_tac [gc_move_heap_length])

/- HOL4: ∀h x state state'. gc_move_ref_list conf state h = (x,state') ⇒ heap_length state.heap = heap_length state'.heap -/
theorem gc_move_ref_list_heap_length {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (h : List (heap_element α β)) (x : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state h = (x, state') → heap_length (gc_state.heap state) = heap_length (gc_state.heap state') := by
  hol4 ⟨h x state state'⟩ (Induct_on h
  \\ rpt strip_tac
  \\ first_x_assum (gsym assume_tac)
  \\ fs [gc_move_ref_list_def]
  \\ Cases_on h'
  \\ fs [gc_move_ref_list_def]
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ metis_tac [gc_move_list_heap_length])

/- HOL4: gc_move conf state x = (x',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_ok' {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (state : gc_state α β) (x : heap_address α) (x' : heap_address α) (state' : gc_state α β) :
    gc_move conf state x = (x', state') ∧ gc_state.ok state' → gc_state.ok state := by
  hol4 ⟨⟩ (Cases_on x
  \\ fs [gc_move_def]
  \\ every_case_tac
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ rveq
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rveq
  \\ fs []
  \\ rveq
  \\ fs []
  \\ imp_res_tac gc_forward_ptr_ok)

/- HOL4: gc_move conf state x = (x',state') ∧ state'.ok ∧ (∀ptr' u. x = Pointer ptr' u ⇒ ptr' < heap_length state.heap) ⇒
  state.ok -/
theorem gc_move_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (state : gc_state α β) (x : heap_address α) (x' : heap_address α) (state' : gc_state α β) :
    (gc_move conf state x = (x', state') ∧
        gc_state.ok state' ∧
          ∀ (ptr' : Nat) (u : α), x = heap_address.Pointer ptr' u → ptr' < heap_length (gc_state.heap state)) →
      gc_state.ok state := by
  hol4 ⟨⟩ (rw_ []
  \\ imp_res_tac gc_move_ok')

/- HOL4: ∀xs xs' state state'. gc_move_list conf state xs = (xs',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_list_ok' {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') ∧ gc_state.ok state' → gc_state.ok state := by
  hol4 ⟨xs xs' state state'⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ res_tac
  \\ imp_res_tac gc_move_ok')

/- HOL4: ∀xs xs' state state'.
    gc_move_list conf state xs = (xs',state') ∧ state'.ok ∧
    (∀ptr' u. MEM (Pointer ptr' u) xs ⇒ ptr' < heap_length state.heap) ⇒
    state.ok -/
theorem gc_move_list_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    (gc_move_list conf state xs = (xs', state') ∧
        gc_state.ok state' ∧
          ∀ (ptr' : Nat) (u : α),
            MEM (heap_address.Pointer ptr' u) xs → ptr' < heap_length (gc_state.heap state)) →
      gc_state.ok state := by
  hol4 ⟨xs xs' state state'⟩ (rw_ []
  \\ imp_res_tac gc_move_list_ok')

/- HOL4: ∀xs xs' state state'. gc_move_ref_list conf state xs = (xs',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_ref_list_ok' {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (xs' : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state xs = (xs', state') ∧ gc_state.ok state' → gc_state.ok state := by
  hol4 ⟨xs xs' state state'⟩ (Induct
  \\ fs [gc_move_ref_list_def]
  \\ Cases
  \\ fs [gc_move_ref_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ res_tac
  \\ imp_res_tac gc_move_list_ok')

/- HOL4: ∀conf state state'. gc_move_data conf state = state' ∧ state'.ok ⇒ state.ok -/
theorem gc_move_data_ok' {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf α) (state : gc_state β α) (state' : gc_state β α) :
    gc_move_data conf state = state' ∧ gc_state.ok state' → gc_state.ok state := by
  hol4 ⟨conf state state'⟩ (recInduct gc_move_data_ind
  \\ rpt strip_tac
  \\ pop_mp
  \\ qpat_x_assum (gc_move_data _ _ = _) mp_tac
  \\ once_rewrite_tac [gc_move_data_def]
  \\ rpt (CASE_TAC
          \\ simp_ [])
  \\ TRY (strip_tac
          \\ rveq
          \\ fs []
          \\ fail)
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ strip_tac
  \\ res_tac
  \\ imp_res_tac gc_move_list_ok'
  \\ rveq
  \\ res_tac
  \\ fs [])

/- HOL4: ∀ptr ptr' state state' ptr1' state1'.
    gc_move_list conf state ptr = (ptr',state') ∧ sim_inv conf heap0 state ∧ (∀ptr' u. MEM (Pointer ptr' u) ptr ⇒ ptr' < heap_length state.heap) ∧
    heap_length state.heap = conf.limit ∧ gc_move_list (to_gen_conf conf) (to_gen_state conf state) (MAP (to_gen_heap_address conf) ptr) = (ptr1',state1') ∧
    state1'.ok ⇒
    sim_inv conf heap0 state' ∧ (ptr1',state1') = (MAP (to_gen_heap_address conf) ptr',to_gen_state conf state') ∧
    all_old_ptrs conf ptr' ⊆ all_old_ptrs conf ptr -/
theorem gc_move_list_simulation {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (heap0 : List (heap_element α β)) (ptr : List (heap_address α)) (ptr' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) (ptr1' : List (heap_address (data_sort (heap_address α) α))) (state1' : gc_state (data_sort (heap_address α) α) β) :
    gc_move_list conf state ptr = (ptr', state') ∧
        sim_inv conf heap0 state ∧
          (∀ (ptr' : Nat) (u : α),
              MEM (heap_address.Pointer ptr' u) ptr → ptr' < heap_length (gc_state.heap state)) ∧
            heap_length (gc_state.heap state) = gen_gc_partial_conf.limit conf ∧
              gen_gc.gc_move_list (to_gen_conf conf) (to_gen_state conf state) (MAP (to_gen_heap_address conf) ptr) =
                  (ptr1', state1') ∧
                gc_state.ok state1' →
      sim_inv conf heap0 state' ∧
        (ptr1', state1') = (MAP (to_gen_heap_address conf) ptr', to_gen_state conf state') ∧
          SUBSET (all_old_ptrs conf ptr') (all_old_ptrs conf ptr) := by
  hol4 ⟨ptr ptr' state state' ptr1' state1'⟩ (Induct_on ptr
  >- (rpt gen_tac
      \\ strip_tac
      \\ fs [gc_move_list_def, gen_gc.gc_move_list_def, MAP]
      \\ rveq
      \\ fs [MAP, gc_move_list_def, gen_gc.gc_move_list_def])
  \\ rpt gen_tac
  \\ rewrite_tac [gc_move_list_def, gen_gc.gc_move_list_def, MAP]
  \\ rpt pairarg_tac
  \\ strip_tac
  \\ qpat_x_assum (gen_gc.gc_move_list _ _ _ = _) mp_tac
  \\ simp_ [gen_gc.gc_move_list_def, MAP]
  \\ rpt pairarg_tac
  \\ strip_tac
  \\ rveq
  \\ imp_res_tac gen_gc.gc_move_list_ok
  \\ hol_have (∀ (p : Nat) (u : α), h = heap_address.Pointer p u → p < heap_length state.heap) by_
       (rpt strip_tac
        \\ qpat_x_assum (∀ a b, MEM _ _ → _) match_mp_tac
        \\ qexistsl_tac [u]
        \\ fs [MEM])
  \\ mp_tac_spec gc_move_simulation [conf, heap0, h, x, state, state'', x', state''''] mp_tac
  \\ impl_tac
  >- (simp_ []
      \\ metis_tac [])
  \\ strip_tac
  \\ rveq
  \\ first_x_assum (qspecl_then [xs, state'', state''', xs', state'''''] mp_tac)
  \\ hol_have (heap_length state''.heap = conf.limit) by_
       (mp_tac_spec gc_move_heap_length [conf, state, h, x, state''] mp_tac
        \\ simp_ [])
  \\ hol_have (∀ (p : Nat) (u : α), MEM (Pointer p u) ptr → p < conf.limit) by_
       (rpt strip_tac
        \\ qpat_x_assum (∀ a b, MEM _ _ → a < heap_length state.heap) (qspecl_then [p, u] mp_tac)
        \\ simp_ [MEM])
  \\ impl_tac
  >- simp_ []
  \\ strip_tac
  \\ rveq
  \\ conj_tac
  >- simp_ []
  \\ conj_tac
  >- simp_ [MAP]
  \\ qpat_x_assum (SUBSET _ (all_old_ptrs conf [h])) mp_tac
  \\ qpat_x_assum (SUBSET _ (all_old_ptrs conf ptr)) mp_tac
  \\ rpt (pop_assum kall_tac)
  \\ fs [SUBSET_DEF, IN_DEF, all_old_ptrs_def, MEM]
  \\ rpt strip_tac
  \\ TRY (qpat_x_assum (∀ a, (∃ b, Pointer a b ∈ xs) ∧ _ → _) (qspecl_then [x'] mp_tac)
          \\ impl_tac
          >- (conj_tac
              >- (qexistsl_tac [x'']
                  \\ simp_ [])
              \\ simp_ [])
          \\ strip_tac
          \\ metis_tac []
          \\ fail)
  \\ qpat_x_assum (∀ a, (∃ b, Pointer a b = x) ∧ _ → _) (qspecl_then [x'] mp_tac)
  \\ impl_tac
  >- (conj_tac
      >- (qexistsl_tac [x'']
          \\ simp_ [])
      \\ simp_ [])
  \\ strip_tac
  \\ metis_tac [])

/- HOL4: ∀conf state0 xs ys roots' state'.
    gc_move_list conf state0 (xs ⧺ ys) = (roots',state') ⇒
    ∃roots1 roots2 state1. gc_move_list conf state0 xs = (roots1,state1) ∧ gc_move_list conf state1 ys = (roots2,state') ∧ roots' = roots1 ⧺ roots2 -/
theorem gc_move_list_APPEND {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state0 : gc_state β α) (xs : List (heap_address β)) (ys : List (heap_address β)) (roots' : List (heap_address β)) (state' : gc_state β α) :
    gen_gc.gc_move_list conf state0 (APPEND xs ys) = (roots', state') →
      ∃ roots1 roots2 state1,
        gen_gc.gc_move_list conf state0 xs = (roots1, state1) ∧
          gen_gc.gc_move_list conf state1 ys = (roots2, state') ∧ roots' = APPEND roots1 roots2 := by
  hol4 ⟨conf state0 xs ys roots' state'⟩ (Induct_on xs
  \\ fs [gen_gc.gc_move_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ res_tac
  \\ fs []
  \\ rveq
  \\ fs [])

/- HOL4: heap_restrict gen_start refs_start [] = [] -/
theorem heap_restrict_NIL {α β : Type} [Nonempty α] [Nonempty β] (gen_start : Nat) (refs_start : Nat) :
    (heap_restrict gen_start refs_start [] : List (heap_element α β)) = [] := by
  hol4 ⟨⟩ (rewrite_tac [heap_restrict_def]
  \\ fs [heap_segment_def]
  \\ fs [heap_split_def]
  \\ every_case_tac
  \\ fs []
  \\ fs [heap_split_def]
  \\ rveq
  \\ fs [])
attribute [hol_ss] heap_restrict_NIL

/- HOL4: to_gen_heap conf [] = [] -/
theorem to_gen_heap_NIL {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) :
    (to_gen_heap conf [] : List (heap_element (data_sort (heap_address α) α) β)) = [] := by
  hol4 ⟨⟩ (rewrite_tac [to_gen_heap_def]
  \\ fs [heap_restrict_def, to_gen_heap_list_def, heap_segment_def, heap_split_def]
  \\ every_case_tac
  \\ fs [])

/- HOL4: to_gen_heap_list conf [] = [] -/
theorem to_gen_heap_list_NIL {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) :
    (to_gen_heap_list conf [] : List (heap_element (data_sort (heap_address α) α) β)) = [] := by
  hol4 ⟨⟩ (rewrite_tac [to_gen_heap_list_def]
  \\ fs [])
attribute [hol_ss] to_gen_heap_list_NIL

/- HOL4: ∀refs state conf. (gc_move_data conf (state with r1 := refs)).r1 = refs -/
theorem gc_move_data_r1 {β α : Type} [Nonempty β] [Nonempty α] (refs : List (heap_element α β)) (state : gc_state α β) (conf : gen_gc_partial_conf β) :
    gc_state.r1 (gc_move_data conf { state with r1 := refs }) = refs := by
  hol4 ⟨refs state conf⟩ (rpt gen_tac
  \\ mp_tac_spec gc_move_data_IMP [conf, { state with r1 := refs }, gc_move_data conf { state with r1 := refs }] mp_tac
  \\ fs [])

/- HOL4: ∀conf state refs0 heap0 state1 state1' refs1 refs1'.
    gc_move_ref_list conf state refs0 = (refs1,state1) ∧
    gc_move_list (to_gen_conf conf) (to_gen_state conf state) (refs_to_roots conf refs0) = (refs1',state1') ∧ state1'.ok ∧ sim_inv conf heap0 state ∧
    (∀ptrs l d ptr' u. MEM (Pointer ptr' u) ptrs ∧ MEM (DataElement ptrs l d) refs0 ⇒ ptr' < heap_length state.heap) ∧ heap_length state.heap = conf.limit ∧
    EVERY isDataElement refs0 ⇒
    sim_inv conf heap0 state1 ∧ refs1' = refs_to_roots conf refs1 ∧ state1' = to_gen_state conf state1 ∧ has_old_ptr conf refs1 ⊆ has_old_ptr conf refs0 -/
theorem gc_move_ref_list_simulation {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (state : gc_state β α) (refs0 : List (heap_element β α)) (heap0 : List (heap_element β α)) (state1 : gc_state β α) (state1' : gc_state (data_sort (heap_address β) β) α) (refs1 : List (heap_element β α)) (refs1' : List (heap_address (data_sort (heap_address β) β))) :
    gc_move_ref_list conf state refs0 = (refs1, state1) ∧
        gen_gc.gc_move_list (to_gen_conf conf) (to_gen_state conf state) (refs_to_roots conf refs0) = (refs1', state1') ∧
          gc_state.ok state1' ∧
            sim_inv conf heap0 state ∧
              (∀ (ptrs : List (heap_address β)) (l : Nat) (d : α) (ptr' : Nat) (u : β),
                  MEM (heap_address.Pointer ptr' u) ptrs ∧
                      MEM (heap_element.DataElement ptrs l d) refs0 →
                    ptr' < heap_length (gc_state.heap state)) ∧
                heap_length (gc_state.heap state) = gen_gc_partial_conf.limit conf ∧ EVERY isDataElement refs0 →
      sim_inv conf heap0 state1 ∧
        refs1' = refs_to_roots conf refs1 ∧
          state1' = to_gen_state conf state1 ∧ SUBSET (has_old_ptr conf refs1) (has_old_ptr conf refs0) := by
  hol4 ⟨conf state refs0 heap0 state1 state1' refs1 refs1'⟩ (recInduct gc_move_ref_list_ind
  \\ strip_tac
  >- (rpt gen_tac
      \\ once_rewrite_tac [gc_move_ref_list_def]
      \\ simp_ [refs_to_roots_def]
      \\ once_rewrite_tac [gen_gc.gc_move_list_def]
      \\ strip_tac
      \\ rveq
      \\ simp_ [refs_to_roots_def]
      \\ fs [])
  >- (hol_have (∀ (a b c e : Nat → Prop), SUBSET a b → SUBSET c e → SUBSET (UNION a c) (UNION b e)) by_
        (rewrite_tac [SUBSET_DEF, IN_UNION]
         \\ metis_tac [])
      \\ hol_have (∀ (ys : List (heap_address β)) (t : List (heap_element β α)) (l : Nat) (d : α), has_old_ptr conf (DataElement ys l d :: t) = UNION (all_old_ptrs conf ys) (has_old_ptr conf t)) by_
           (rpt gen_tac
            \\ mp_tac_spec has_old_ptr_APPEND [conf, [heap_element.DataElement ys l d], t] mp_tac
            \\ simp_ [APPEND, has_old_ptr_simp])
      \\ rpt gen_tac
      \\ strip_tac
      \\ rpt gen_tac
      \\ strip_tac
      \\ disch_then assume_tac
      \\ rpt gen_tac
      \\ once_rewrite_tac [gc_move_ref_list_def]
      \\ simp_ []
      \\ rpt (pairarg_tac
              \\ simp_ [])
      \\ strip_tac
      \\ rveq
      \\ qpat_x_assum (_ = (refs1',state1')) mp_tac
      \\ simp_ [refs_to_roots_def]
      \\ strip_tac
      \\ drule gc_move_list_APPEND
      \\ strip_tac
      \\ rveq
      \\ imp_res_tac gen_gc.gc_move_list_ok
      \\ drule gc_move_list_heap_length
      \\ strip_tac
      \\ hol_have ((∀ ptr' u, MEM (Pointer ptr' u) ptrs → ptr' < conf.limit)) by_ metis_tac []
      \\ mp_tac_spec gc_move_list_simulation [conf, heap0, ptrs, xs', state, state', roots1, state1''] mp_tac
      \\ impl_tac
      >- simp_ []
      \\ strip_tac
      \\ rveq
      \\ hol_have (heap_length state'.heap = conf.limit) by_ metis_tac []
      \\ hol_have (∀ (ps : List (heap_address β)) (l1 : Nat) (d1 : α) (ptr' : Nat) (u : β), Pointer ptr' u ∈ ps ∧ DataElement ps l1 d1 ∈ xs → ptr' < conf.limit) by_
           (rpt gen_tac
            \\ strip_tac
            \\ qpat_x_assum (∀ p1 l1 d1 p2 u2, bbb → p2 < heap_length state.heap) (qspecl_then [ps, l1, d1, ptr', u] mp_tac)
            \\ impl_tac
            >- metis_tac []
            \\ metis_tac [])
      \\ hol_have (gc_move_ref_list conf state' xs = (xs'', state1) ∧ gen_gc.gc_move_list (to_gen_conf conf) (to_gen_state conf state') (refs_to_roots conf xs) = (roots2, state1') ∧ state1'.ok ∧ sim_inv conf heap0 state' ∧ (∀ (ps : List (heap_address β)) (l1 : Nat) (d1 : α) (ptr' : Nat) (u : β), Pointer ptr' u ∈ ps ∧ DataElement ps l1 d1 ∈ xs → ptr' < heap_length state'.heap) ∧ heap_length state'.heap = conf.limit ∧ EVERY isDataElement xs) by_
           (simp_ []
            \\ metis_tac [])
      \\ (first_x_assum (qspecl_then [heap0, state1, state1', xs'', roots2] mp_tac)
          \\ impl_tac
          >- metis_tac []
          \\ strip_tac)
      \\ (first_x_assum (qspecl_then [heap0, state1, state1', xs'', roots2] mp_tac)
          \\ impl_tac
          >- metis_tac []
          \\ strip_tac)
      \\ (first_x_assum (qspecl_then [heap0, state1, state1', xs'', roots2] mp_tac)
          \\ impl_tac
          >- metis_tac []
          \\ strip_tac)
      \\ (first_x_assum (qspecl_then [heap0, state1, state1', xs'', roots2] mp_tac)
          \\ impl_tac
          >- metis_tac []
          \\ strip_tac)
      \\ hol_have (SUBSET (UNION (all_old_ptrs conf xs') (has_old_ptr conf xs'')) (UNION (all_old_ptrs conf ptrs) (has_old_ptr conf xs))) by_ metis_tac []
      \\ hol_have (SUBSET (has_old_ptr conf (heap_element.DataElement xs' l d :: xs'')) (has_old_ptr conf (heap_element.DataElement ptrs l d :: xs))) by_ metis_tac []
      \\ metis_tac [refs_to_roots_def])
  \\ rpt strip_tac
  \\ fs [EVERY_DEF, isDataElement_def])

/- HOL4: ∀s0 xs ys s1. gc_move_list conf s0 xs = (ys,s1) ⇒ s1.r1 = s0.r1 -/
theorem gc_move_list_r1 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (s0 : gc_state α β) (xs : List (heap_address α)) (ys : List (heap_address α)) (s1 : gc_state α β) :
    gc_move_list conf s0 xs = (ys, s1) → gc_state.r1 s1 = gc_state.r1 s0 := by
  have hm (s : gc_state α β) (x : heap_address α) :
      (gc_move conf s x).2.r1 = s.r1 := by
    cases x with
    | Data => rfl
    | Pointer =>
      simp only [gc_move]
      repeat' split
      all_goals rfl
  have hl : ∀ s : gc_state α β, (gc_move_list conf s xs).2.r1 = s.r1 := by
    induction xs with
    | nil => intro s; rfl
    | cons x xs ih =>
      intro s
      exact (ih _).trans (hm s x)
  intro h
  simpa only [h] using hl s0

/- HOL4: gc_move_data conf (state' with r1 := refs') = state1 ⇒ state1.r1 = refs' -/
theorem gc_move_data_r1_2 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (refs' : List (heap_element α β)) (state' : gc_state α β) (state1 : gc_state α β) :
    gc_move_data conf { state' with r1 := refs' } = state1 → gc_state.r1 state1 = refs' := by
  hol4 ⟨⟩ (strip_tac
  \\ drule gc_move_data_IMP
  \\ strip_tac
  \\ fs [])

/- HOL4: ∀h. el_length (to_gen_heap_element conf h) = el_length h -/
theorem el_length_to_gen_heap_element {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (h : heap_element α β) :
    el_length (to_gen_heap_element conf h) = el_length h := by
  hol4 ⟨h⟩ (Cases_on h
  \\ fs [to_gen_heap_element_def, el_length_def])
attribute [hol_ss] el_length_to_gen_heap_element

/- HOL4: ∀x y. to_gen_heap_address conf x = to_gen_heap_address conf y ⇒ x = y -/
theorem to_gen_heap_address_11 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (x : heap_address α) (y : heap_address α) :
    to_gen_heap_address conf x = to_gen_heap_address conf y → x = y := by
  hol4 ⟨x y⟩ (Cases
  \\ Cases_on y
  \\ fs [to_gen_heap_address_def]
  \\ rw_ []
  \\ fs [])

/- HOL4: ∀x y. MAP (to_gen_heap_address conf) x = MAP (to_gen_heap_address conf) y ⇔ x = y -/
theorem MAP_to_gen_heap_address_11 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (x : List (heap_address α)) (y : List (heap_address α)) :
    (MAP (to_gen_heap_address conf) x = MAP (to_gen_heap_address conf) y) = (x = y) := by
  hol4 ⟨x y⟩ (Induct
  \\ Cases_on y
  \\ fs []
  \\ rw_ []
  \\ fs []
  \\ metis_tac [to_gen_heap_address_11])

/- HOL4: ∀x a ptr d ok x' ok'.
    gc_forward_ptr a x ptr d ok = (x',ok') ⇒ (MEM (DataElement xs l dd) x ⇔ MEM (DataElement xs l dd) x' ∨ heap_lookup a x = SOME (DataElement xs l dd)) -/
theorem gc_forward_ptr_data_pres {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_address α)) (l : Nat) (dd : β) (x : List (heap_element α β)) (a : Nat) (ptr : Nat) (d : α) (ok : Prop) (x' : List (heap_element α β)) (ok' : Prop) :
    gc_forward_ptr a x ptr d ok = (x', ok') →
      MEM (heap_element.DataElement xs l dd) x =
        (MEM (heap_element.DataElement xs l dd) x' ∨
          heap_lookup a x = some (heap_element.DataElement xs l dd)) := by
  hol4 ⟨x a ptr d ok x' ok'⟩ (Induct
  \\ rw_ [gc_forward_ptr_def]
  \\ rpt strip_tac
  \\ fs [heap_lookup_def]
  >- metis_tac []
  \\ pairarg_tac
  \\ fs []
  \\ qpat_x_assum (_::_ = _) (gsym assume_tac)
  \\ fs []
  \\ metis_tac [])

/- HOL4: gc_move conf state x = (x1,state1) ⇒ (MEM (DataElement xs l dd) (state1.heap ⧺ state1.h2) ⇔ MEM (DataElement xs l dd) (state.heap ⧺ state.h2)) -/
theorem gc_move_data_pres {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (state : gc_state α β) (x : heap_address α) (x1 : heap_address α) (state1 : gc_state α β) (xs : List (heap_address α)) (l : Nat) (dd : β) :
    gc_move conf state x = (x1, state1) →
      MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state1) (gc_state.h2 state1)) =
        MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state) (gc_state.h2 state)) := by
  hol4 ⟨⟩ (Cases_on x
  \\ rw_ [gc_move_def]
  \\ rpt strip_tac
  \\ fs []
  \\ every_case_tac
  \\ fs []
  \\ TRY (pairarg_tac
          \\ fs [])
  \\ qpat_x_assum (_ = state1) (gsym assume_tac)
  \\ fs []
  \\ drule gc_forward_ptr_data_pres
  \\ strip_tac
  \\ fs []
  \\ metis_tac [])

/- HOL4: ∀x conf state x1 state1 xs l dd.
    gc_move_list conf state x = (x1,state1) ⇒ (MEM (DataElement xs l dd) (state1.heap ⧺ state1.h2) ⇔ MEM (DataElement xs l dd) (state.heap ⧺ state.h2)) -/
theorem gc_move_list_data_pres {β α : Type} [Nonempty β] [Nonempty α] (x : List (heap_address α)) (conf : gen_gc_partial_conf β) (state : gc_state α β) (x1 : List (heap_address α)) (state1 : gc_state α β) (xs : List (heap_address α)) (l : Nat) (dd : β) :
    gc_move_list conf state x = (x1, state1) →
      MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state1) (gc_state.h2 state1)) =
        MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state) (gc_state.h2 state)) := by
  hol4 ⟨x conf state x1 state1 xs l dd⟩ (Induct_on x
  \\ rw_ [gc_move_list_def]
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ qpat_x_assum (_ = state1) (gsym assume_tac)
  \\ fs []
  \\ drule gc_move_data_pres
  \\ strip_tac
  \\ fs []
  \\ metis_tac [])

/- HOL4: ∀x conf state x1 state1 xs l dd.
    gc_move_ref_list conf state x = (x1,state1) ⇒ (MEM (DataElement xs l dd) (state1.heap ⧺ state1.h2) ⇔ MEM (DataElement xs l dd) (state.heap ⧺ state.h2)) -/
theorem gc_move_ref_list_data_pres {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (x : List (heap_element α β)) (conf : gen_gc_partial_conf γ) (state : gc_state α γ) (x1 : List (heap_element α β)) (state1 : gc_state α γ) (xs : List (heap_address α)) (l : Nat) (dd : γ) :
    gc_move_ref_list conf state x = (x1, state1) →
      MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state1) (gc_state.h2 state1)) =
        MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state) (gc_state.h2 state)) := by
  hol4 ⟨x conf state x1 state1 xs l dd⟩ (Induct_on x
  \\ rw_ [gc_move_ref_list_def]
  \\ fs []
  \\ Induct_on h
  \\ rw_ [gc_move_ref_list_def]
  \\ rpt strip_tac
  \\ fs []
  \\ gvs []
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ fs []
  \\ drule gc_move_list_data_pres
  \\ strip_tac
  \\ fs []
  \\ metis_tac [])

/- HOL4: ∀conf state heap0 state' ptr1' state1'.
    gc_move_data conf state = state' ∧ sim_inv conf heap0 state ∧
    (∀ptrs l d ptr' u. MEM (Pointer ptr' u) ptrs ∧ MEM (DataElement ptrs l d) (state.h2 ⧺ state.heap) ⇒ ptr' < heap_length state.heap) ∧
    heap_length state.heap = conf.limit ∧ gc_move_data (to_gen_conf conf) (to_gen_state conf state) = state1' ∧ state1'.ok ⇒
    sim_inv conf heap0 state' ∧ state1' = to_gen_state conf state' -/
theorem gc_move_data_simulation {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (state : gc_state β α) (heap0 : List (heap_element β α)) (state' : gc_state β α) (ptr1' : γ) (state1' : gc_state (data_sort (heap_address β) β) α) :
    gc_move_data conf state = state' ∧
        sim_inv conf heap0 state ∧
          (∀ (ptrs : List (heap_address β)) (l : Nat) (d : α) (ptr' : Nat) (u : β),
              MEM (heap_address.Pointer ptr' u) ptrs ∧
                  MEM (heap_element.DataElement ptrs l d) (APPEND (gc_state.h2 state) (gc_state.heap state)) →
                ptr' < heap_length (gc_state.heap state)) ∧
            heap_length (gc_state.heap state) = gen_gc_partial_conf.limit conf ∧
              gen_gc.gc_move_data (to_gen_conf conf) (to_gen_state conf state) = state1' ∧ gc_state.ok state1' →
      sim_inv conf heap0 state' ∧ state1' = to_gen_state conf state' := by
  hol4 ⟨conf state heap0 state' ptr1' state1'⟩ (recInduct gc_move_data_ind
  >- (rpt gen_tac
      \\ strip_tac
      \\ rpt gen_tac
      \\ once_rewrite_tac [gc_move_data_def, gen_gc.gc_move_data_def]
      \\ fs [to_gen_state_def, to_gen_heap_list_def]
      \\ strip_tac
      \\ rveq
      \\ fs []
      \\ pairarg_tac
      \\ fs []
      \\ rveq
      \\ Cases_on (state'.h2)
      >- (imp_res_tac gen_gc.gc_move_data_ok
          \\ fs [to_gen_state_def, to_gen_heap_list_def, MAP])
      \\ Cases_on h
      \\ imp_res_tac gen_gc.gc_move_data_ok
      \\ fs [to_gen_state_def, to_gen_heap_list_def, MAP, to_gen_heap_element_def, MAP_to_gen_heap_address_11, HD, TL]
      \\ rveq
      \\ fs []
      \\ hol_have (heap_length state'.heap = conf.limit) by_
           (drule gc_move_list_heap_length
            \\ strip_tac
            \\ fs [])
      \\ hol_have (sim_inv conf heap0 { state' with h1 := state'.h1 ++ [DataElement xs' l d], h2 := t, ok := True } ∧ (∀ (ptrs : List (heap_address β)) (l1 : Nat) (d1 : α) (ptr' : Nat) (u : β), Pointer ptr' u ∈ ptrs ∧ (DataElement ptrs l1 d1 ∈ t ∨ DataElement ptrs l1 d1 ∈ state'.heap) → ptr' < heap_length state'.heap) ∧ heap_length state'.heap = conf.limit) by_
           (conj_tac
            >- (fs [sim_inv_def]
                \\ fs [has_old_ptr_APPEND, heap_length_APPEND, heap_length_def, el_length_def]
                \\ hol_have (∀ (ys : List (heap_address β)), has_old_ptr conf (DataElement ys l d :: t) = UNION (all_old_ptrs conf ys) (has_old_ptr conf t)) by_
                     (gen_tac
                      \\ mp_tac_spec has_old_ptr_APPEND [conf, [heap_element.DataElement ys l d], t] mp_tac
                      \\ simp_ [APPEND, has_old_ptr_simp])
                \\ metis_tac [SUBSET_TRANS])
            \\ fs []
            \\ rpt strip_tac
            \\ drule gc_move_list_data_pres
            \\ strip_tac
            \\ first_x_assum (qspecl_then [ptrs, l1, d1] assume_tac)
            \\ fs [MEM_APPEND]
            \\ first_x_assum match_mp_tac
            \\ metis_tac [])
      \\ conj_tac
      >- metis_tac []
      \\ metis_tac [])
  >- (rpt gen_tac
      \\ strip_tac
      \\ strip_tac
      \\ rpt gen_tac
      \\ strip_tac
      \\ fs [sim_inv_def, gen_inv_def]
      \\ rfs []
      \\ decide_tac)
  >- (rpt gen_tac
      \\ strip_tac
      \\ rpt gen_tac
      \\ strip_tac
      \\ strip_tac
      \\ strip_tac
      \\ disch_then assume_tac
      \\ rpt gen_tac
      \\ once_rewrite_tac [gc_move_data_def, gen_gc.gc_move_data_def]
      \\ fs []
      \\ strip_tac
      \\ rveq
      \\ fs [to_gen_state_def]
      \\ hol_have (∀ ys : List (heap_element β α), heap_length (to_gen_heap_list conf ys) = heap_length ys) by_ simp_ [heap_length_to_gen_heap_list]
      \\ hol_have (¬((to_gen_conf conf).limit < heap_length (to_gen_heap_list conf x.h1 ++ to_gen_heap_list conf (DataElement xs l d :: h2)))) by_
           (fs [sim_inv_def, gen_inv_def, to_gen_conf_def, heap_length_APPEND]
            \\ decide_tac)
      \\ fs [to_gen_heap_list_def, MAP, to_gen_heap_element_def]
      \\ qpat_x_assum (bbb = state1') mp_tac
      \\ pairarg_tac
      \\ fs []
      \\ strip_tac
      \\ rveq
      \\ imp_res_tac gen_gc.gc_move_data_ok
      \\ fs []
      \\ mp_tac_spec gc_move_list_simulation [conf, heap0, xs, xs', x, state', xs'', state'''] mp_tac
      \\ impl_tac
      >- (fs [to_gen_state_def, to_gen_heap_list_def, to_gen_heap_element_def, MAP]
          \\ conj_tac
          >- (rpt strip_tac
              \\ first_x_assum match_mp_tac
              \\ metis_tac [])
          \\ qpat_x_assum (bbb = state1') (gsym assume_tac)
          \\ fs []
          \\ imp_res_tac gen_gc.gc_move_data_ok
          \\ fs [])
      \\ strip_tac
      \\ rveq
      \\ fs []
      \\ pairarg_tac
      \\ fs []
      \\ rveq
      \\ Cases_on (state'.h2)
      >- (imp_res_tac gen_gc.gc_move_data_ok
          \\ fs [to_gen_state_def, to_gen_heap_list_def, MAP])
      \\ Cases_on h
      \\ imp_res_tac gen_gc.gc_move_data_ok
      \\ fs [to_gen_state_def, to_gen_heap_list_def, MAP, to_gen_heap_element_def, MAP_to_gen_heap_address_11, HD, TL]
      \\ rveq
      \\ fs []
      \\ hol_have (heap_length state'.heap = conf.limit) by_
           (drule gc_move_list_heap_length
            \\ strip_tac
            \\ fs [])
      \\ hol_have (sim_inv conf heap0 { state' with h1 := state'.h1 ++ [DataElement xs' l d], h2 := t, ok := True } ∧ (∀ (ptrs : List (heap_address β)) (l1 : Nat) (d1 : α) (ptr' : Nat) (u : β), Pointer ptr' u ∈ ptrs ∧ (DataElement ptrs l1 d1 ∈ t ∨ DataElement ptrs l1 d1 ∈ state'.heap) → ptr' < heap_length state'.heap) ∧ heap_length state'.heap = conf.limit) by_
           (conj_tac
            >- (fs [sim_inv_def]
                \\ fs [has_old_ptr_APPEND, heap_length_APPEND, heap_length_def, el_length_def]
                \\ hol_have (∀ (ys : List (heap_address β)), has_old_ptr conf (DataElement ys l d :: t) = UNION (all_old_ptrs conf ys) (has_old_ptr conf t)) by_
                     (gen_tac
                      \\ mp_tac_spec has_old_ptr_APPEND [conf, [heap_element.DataElement ys l d], t] mp_tac
                      \\ simp_ [APPEND, has_old_ptr_simp])
                \\ metis_tac [SUBSET_TRANS])
            \\ fs []
            \\ rpt strip_tac
            \\ drule gc_move_list_data_pres
            \\ strip_tac
            \\ first_x_assum (qspecl_then [ptrs, l1, d1] assume_tac)
            \\ fs [MEM_APPEND]
            \\ first_x_assum match_mp_tac
            \\ metis_tac [])
      \\ conj_tac
      >- metis_tac []
      \\ metis_tac [])
  \\ rpt gen_tac
  \\ strip_tac
  \\ strip_tac
  \\ strip_tac
  \\ strip_tac
  \\ rpt gen_tac
  \\ once_rewrite_tac [gc_move_data_def, gen_gc.gc_move_data_def]
  \\ Cases_on h
  \\ fs [to_gen_state_def, to_gen_heap_list_def, to_gen_heap_element_def, MAP]
  \\ strip_tac
  \\ rveq
  \\ fs [])

/- HOL4: ∀l. gc_move conf (state with r1 := refs) l = (let (xs,s) = gc_move conf state l in (xs,s with r1 := refs)) -/
theorem gc_move_with_refs {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (refs : List (heap_element α β)) (state : gc_state α β) (l : heap_address α) :
    gc_move conf { state with r1 := refs } l =
      let (xs, s) := gc_move conf state l;
      (xs, { s with r1 := refs }) := by
  cases l with
  | Data => rfl
  | Pointer =>
    simp only [gc_move]
    repeat' split
    all_goals rfl

/- HOL4: ∀l. gc_move conf (state with <|r2 := []; r1 := refs|>) l = (let (xs,s) = gc_move conf state l in (xs,s with <|r2 := []; r1 := refs|>)) -/
theorem gc_move_with_refs' {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (refs : List (heap_element α β)) (state : gc_state α β) (l : heap_address α) :
    gc_move conf { state with r2 := [], r1 := refs } l =
      let (xs, s) := gc_move conf state l;
      (xs, { s with r2 := [], r1 := refs }) := by
  hol4 ⟨l⟩ (Cases
  \\ fs [gc_move_def]
  \\ rpt (fs []
          \\ CASE_TAC)
  \\ ((pairarg_tac
       \\ fs [])
      \\ (pairarg_tac
          \\ fs [])))

/- HOL4: ∀l state. gc_move_list conf (state with r1 := refs) l = (let (xs,s) = gc_move_list conf state l in (xs,s with r1 := refs)) -/
theorem gc_move_list_with_refs {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (refs : List (heap_element α β)) (l : List (heap_address α)) (state : gc_state α β) :
    gc_move_list conf { state with r1 := refs } l =
      let (xs, s) := gc_move_list conf state l;
      (xs, { s with r1 := refs }) := by
  induction l generalizing state with
  | nil => rfl
  | cons x xs ih =>
    simp only [gc_move_list, gc_move_with_refs]
    cases gc_move conf state x with
    | mk y s =>
      simp only [ih]

/- HOL4: ∀l state. gc_move_list conf (state with <|r2 := []; r1 := refs|>) l = (let (xs,s) = gc_move_list conf state l in (xs,s with <|r2 := []; r1 := refs|>)) -/
theorem gc_move_list_with_refs' {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (refs : List (heap_element α β)) (l : List (heap_address α)) (state : gc_state α β) :
    gc_move_list conf { state with r2 := [], r1 := refs } l =
      let (xs, s) := gc_move_list conf state l;
      (xs, { s with r2 := [], r1 := refs }) := by
  hol4 ⟨l state⟩ (Induct
  \\ fs [gc_move_list_def, gc_move_with_refs']
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ fs []
  \\ rveq
  \\ rfs []
  \\ fs [])

/- HOL4: ∀conf state refs. gc_move_data conf (state with r1 := refs) = gc_move_data conf state with r1 := refs -/
theorem gc_move_data_with_refs {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (state : gc_state β α) (refs : List (heap_element β α)) :
    gc_move_data conf { state with r1 := refs } = { gc_move_data conf state with r1 := refs } := by
  induction state using gc_move_data.induct conf <;>
    unfold gc_move_data <;>
    simp_all only [↓reduceDIte, ↓reduceIte]
  rename_i s tail xs l d ys t h1 h2 ok hl hs hh h ih
  rw [← hh, gc_move_list_with_refs conf refs xs s, hs]
  exact ih

/- HOL4: ∀conf state refs. gc_move_data conf (state with <|r2 := []; r1 := refs|>) = gc_move_data conf state with <|r2 := []; r1 := refs|> -/
theorem gc_move_data_with_refs' {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (state : gc_state β α) (refs : List (heap_element β α)) :
    gc_move_data conf { state with r2 := [], r1 := refs } = { gc_move_data conf state with r2 := [], r1 := refs } := by
  hol4 ⟨conf state refs⟩ (recInduct gc_move_data_ind
  \\ rpt strip_tac
  \\ rewrite [gc_move_data.eq_def conf { x with r2 := [], r1 := refs }, gc_move_data.eq_def conf x]
  \\ simp_ [gc_move_list_with_refs']
  \\ rpt (CASE_TAC
          \\ simp_ [])
  \\ mp_tac_spec gc_move_list_with_refs' [conf, refs, xs, x] mp_tac
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ gvs []
  \\ qpat_x_assum (gc_move_list _ _ _ = (_, s)) kall_tac
  \\ qpat_x_assum (_ = (xs'', _)) mp_tac
  \\ qpat_x_assum (gc_move_list _ _ _ = (_, _)) mp_tac
  \\ refine (fun e2 e1 => (?_ : _ → _) (Eq.trans (Eq.symm e2) e1))
  \\ simp_ [Prod.mk.injEq]
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ first_x_assum (qspecl_then [refs] mp_tac)
  \\ simp_ [])

/- HOL4: ∀conf state. (gc_move_data conf state).ok ⇒ (gc_move_data conf state).h2 = [] -/
theorem gc_move_data_h2 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (state : gc_state β α) :
    gc_state.ok (gc_move_data conf state) → gc_state.h2 (gc_move_data conf state) = [] := by
  hol4 ⟨conf state⟩ (recInduct gc_move_data_ind
  \\ rpt gen_tac
  \\ strip_tac
  \\ once_rewrite_tac [gc_move_data_def]
  \\ every_case_tac
  \\ fs []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ fs [])

/- HOL4: ∀h x state state'. gc_move_ref_list conf state h = (x,state') ⇒ heap_length state.heap = heap_length state'.heap -/
theorem gc_move_ref_list_heap_length_2 {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (h : List (heap_element α β)) (x : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state h = (x, state') → heap_length (gc_state.heap state) = heap_length (gc_state.heap state') := by
  hol4 ⟨⟩ (metis_tac [gc_move_ref_list_heap_length])

/- HOL4: (gc_move_data conf state).r1 = state.r1 -/
theorem gc_move_data_r1_3 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (state : gc_state α β) :
    gc_state.r1 (gc_move_data conf state) = gc_state.r1 state := by
  hol4 ⟨conf state⟩ (mp_tac_spec gc_move_data_IMP [conf, state, gc_move_data conf state] mp_tac
  \\ fs [])

/- HOL4: ∀conf roots heap0 roots1 state1 heap0_old heap0_current heap0_refs new_roots new_state.
    partial_gc conf (roots,heap0) = (roots1,state1) ∧ heap_gen_ok heap0 conf ∧ conf.gen_start ≤ conf.refs_start ∧ conf.refs_start ≤ conf.limit ∧
    heap_segment (conf.gen_start,conf.refs_start) heap0 = SOME (heap0_old,heap0_current,heap0_refs) ∧
    EVERY (λe. ¬heap_element_is_ref conf e) (heap0_old ⧺ heap0_current) ∧ EVERY isDataElement heap0_refs ∧ roots_ok roots heap0 ∧
    gen_gc (to_gen_conf conf) (to_gen_roots conf roots ⧺ refs_to_roots conf heap0_refs,to_gen_heap_list conf heap0_current) = (new_roots,new_state) ∧
    heap_ok heap0 conf.limit ∧ new_state.ok ⇒
    new_roots = to_gen_roots conf roots1 ⧺ refs_to_roots conf state1.r1 ∧ new_state = to_gen_state conf state1 ∧ sim_inv conf heap0 state1 ∧ state1.h2 = [] ∧
    state1.ok -/
theorem partial_gc_simulation {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (roots : List (heap_address β)) (heap0 : List (heap_element β α)) (roots1 : List (heap_address β)) (state1 : gc_state β α) (heap0_old : List (heap_element β α)) (heap0_current : List (heap_element β α)) (heap0_refs : List (heap_element β α)) (new_roots : List (heap_address (data_sort (heap_address β) β))) (new_state : gc_state (data_sort (heap_address β) β) α) :
    partial_gc conf (roots, heap0) = (roots1, state1) ∧
        heap_gen_ok heap0 conf ∧
          gen_gc_partial_conf.gen_start conf ≤ gen_gc_partial_conf.refs_start conf ∧
            gen_gc_partial_conf.refs_start conf ≤ gen_gc_partial_conf.limit conf ∧
              heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap0 =
                  some (heap0_old, heap0_current, heap0_refs) ∧
                EVERY (fun e => ¬heap_element_is_ref conf e) (APPEND heap0_old heap0_current) ∧
                  EVERY isDataElement heap0_refs ∧
                    roots_ok roots heap0 ∧
                      gen_gc (to_gen_conf conf)
                            (APPEND (to_gen_roots conf roots) (refs_to_roots conf heap0_refs),
                              to_gen_heap_list conf heap0_current) =
                          (new_roots, new_state) ∧
                        heap_ok heap0 (gen_gc_partial_conf.limit conf) ∧ gc_state.ok new_state →
      new_roots = APPEND (to_gen_roots conf roots1) (refs_to_roots conf (gc_state.r1 state1)) ∧
        new_state = to_gen_state conf state1 ∧ sim_inv conf heap0 state1 ∧ gc_state.h2 state1 = [] ∧ gc_state.ok state1 := by
  hol4 ⟨conf roots heap0 roots1 state1 heap0_old heap0_current heap0_refs new_roots new_state⟩ (rpt gen_tac
  \\ strip_tac
  \\ hol_have (∀ (sd : gc_state β α) (r : List (heap_element β α)) (H : List (heap_element β α)), sim_inv conf H sd → SUBSET (has_old_ptr conf r) (has_old_ptr conf H) → to_gen_state conf { sd with r2 := [], r1 := r } = to_gen_state conf sd ∧ sim_inv conf H { sd with r2 := [], r1 := r }) by_
       (rpt gen_tac
        \\ strip_tac
        \\ strip_tac
        \\ conj_tac
        >- simp_ [to_gen_state_def]
        \\ qpat_x_assum (sim_inv _ _ _) mp_tac
        \\ qpat_x_assum (SUBSET _ _) mp_tac
        \\ simp_ [sim_inv_def, has_old_ptr_APPEND, SUBSET_DEF, IN_UNION]
        \\ strip_tac
        \\ strip_tac
        \\ fs []
        \\ rpt strip_tac
        \\ metis_tac [])
  \\ fs [gen_gc.gen_gc_def]
  \\ pairarg_tac
  \\ fs []
  \\ fs [partial_gc_def]
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ drule heap_segment_IMP
  \\ strip_tac
  \\ hol_have (heap_length heap0 = conf.limit) by_
       (qpat_x_assum (heap_ok _ _) mp_tac
        \\ simp_ [heap_ok_def]
        \\ strip_tac)
  \\ hol_have (conf.gen_start + heap_length heap0_current = conf.refs_start) by_ (fs [heap_length_APPEND])
  \\ hol_have (∀ n (a : β) d, ¬MEM (heap_element.ForwardPointer n a d) heap0) by_
       (rpt strip_tac
        \\ fs [heap_ok_def, FILTER_EQ_NIL, EVERY_MEM]
        \\ res_tac
        \\ fs [isForwardPointer_def])
  \\ hol_have (gen_inv conf heap0) by_
       (simp_ [gen_inv_def]
        \\ qpat_x_assum (heap_gen_ok _ _) mp_tac
        \\ simp_ [heap_gen_ok_def]
        \\ strip_tac
        \\ gvs []
        \\ metis_tac [])
  \\ hol_have (sim_inv conf heap0 { empty_state with old := heap0_old, r2 := heap0_refs, a := conf.gen_start, n := heap_length heap0_current, heap := heap0 }) by_
       (simp_ [sim_inv_def, empty_state_def]
        \\ gvs [])
  \\ hol_have ((to_gen_conf conf).limit = heap_length heap0_current) by_
       (simp_ [to_gen_conf_def]
        \\ decide_tac)
  \\ hol_have (heap_length (to_gen_heap_list conf heap0_current) = heap_length heap0_current) by_
       (mp_tac_spec heap_length_to_gen_heap_list [conf, heap0_current] mp_tac
        \\ simp_ [])
  \\ hol_have (heap_restrict conf.gen_start conf.refs_start heap0 = heap0_current) by_
       (rewrite_tac [heap_restrict_def]
        \\ fs [])
  \\ hol_have (gen_gc.gc_move_list (to_gen_conf conf) (to_gen_state conf { empty_state with old := heap0_old, r2 := heap0_refs, a := conf.gen_start, n := heap_length heap0_current, heap := heap0 }) (APPEND (to_gen_roots conf roots) (refs_to_roots conf heap0_refs)) = (new_roots, state)) by_ (fs [to_gen_state_def, empty_state_def, to_gen_heap_def, heap_restrict_NIL, to_gen_heap_NIL, to_gen_heap_list_NIL, MAP, List.map_nil])
  \\ mp_tac_spec gc_move_list_APPEND [(to_gen_conf conf), (to_gen_state conf { empty_state with old := heap0_old, r2 := heap0_refs, a := conf.gen_start, n := heap_length heap0_current, heap := heap0 }), (to_gen_roots conf roots), (refs_to_roots conf heap0_refs), new_roots, state] mp_tac
  \\ impl_tac
  >- metis_tac []
  \\ strip_tac
  \\ rveq
  \\ hol_have (state.ok) by_ (metis_tac [gen_gc.gc_move_loop_ok])
  \\ hol_have (state1'.ok) by_ (metis_tac [gen_gc.gc_move_list_ok])
  \\ hol_have (∀ (p : Nat) (u : β), MEM (heap_address.Pointer p u) roots → p < heap_length (heap0_old ++ heap0_current ++ heap0_refs)) by_
       (rpt strip_tac
        \\ qpat_x_assum (roots_ok _ _) mp_tac
        \\ simp_ [roots_ok_def]
        \\ strip_tac
        \\ first_x_assum drule
        \\ simp_ [isSomeDataElement_def]
        \\ rpt strip_tac
        \\ imp_res_tac heap_lookup_LESS)
  \\ mp_tac_spec gc_move_list_simulation [conf, (heap0_old ++ heap0_current ++ heap0_refs), roots, roots'', { empty_state with old := heap0_old, r2 := heap0_refs, a := conf.gen_start, n := heap_length heap0_current, heap := (heap0_old ++ heap0_current ++ heap0_refs) }, state', roots1', state1'] mp_tac
  \\ impl_tac
  >- (fs [to_gen_roots_def])
  \\ strip_tac
  \\ hol_have (roots1' = MAP (to_gen_heap_address conf) roots'' ∧ state1' = to_gen_state conf state') by_ (fs [])
  \\ hol_have (heap_length state'.heap = conf.limit) by_
       (imp_res_tac gc_move_list_heap_length
        \\ fs [])
  \\ hol_have (∀ (ptrs : List (heap_address β)) (l : Nat) (d : α) (p : Nat) (u : β), MEM (heap_address.Pointer p u) ptrs ∧ MEM (heap_element.DataElement ptrs l d) heap0_refs → p < heap_length state'.heap) by_
       (rpt strip_tac
        \\ hol_have (MEM (heap_element.DataElement ptrs l d) (heap0_old ++ heap0_current ++ heap0_refs)) by_ (simp_ [MEM_APPEND, List.mem_append])
        \\ hol_have (isSomeDataElement (heap_lookup p (heap0_old ++ heap0_current ++ heap0_refs))) by_
             (qpat_x_assum (heap_ok _ _) mp_tac
              \\ simp_ [heap_ok_def]
              \\ metis_tac [])
        \\ qpat_x_assum (isSomeDataElement _) mp_tac
        \\ simp_ [isSomeDataElement_def]
        \\ rpt strip_tac
        \\ imp_res_tac heap_lookup_LESS
        \\ fs [])
  \\ mp_tac_spec gc_move_ref_list_simulation [conf, state', heap0_refs, (heap0_old ++ heap0_current ++ heap0_refs), state'', state, refs', roots2] mp_tac
  \\ impl_tac
  >- (fs [])
  \\ strip_tac
  \\ rveq
  \\ hol_have (SUBSET (has_old_ptr conf refs') (has_old_ptr conf (heap0_old ++ heap0_current ++ heap0_refs))) by_
       (qpat_x_assum (SUBSET (has_old_ptr conf refs') _) mp_tac
        \\ simp_ [has_old_ptr_APPEND, SUBSET_DEF, IN_UNION]
        \\ metis_tac [])
  \\ hol_have (heap_length state''.heap = conf.limit) by_
       (imp_res_tac gc_move_ref_list_heap_length
        \\ fs [])
  \\ hol_have (∀ (ptrs : List (heap_address β)) (l : Nat) (d : α) (p : Nat) (u : β), MEM (heap_address.Pointer p u) ptrs ∧ MEM (heap_element.DataElement ptrs l d) (APPEND state''.h2 state''.heap) → p < heap_length state''.heap) by_
       (rpt strip_tac
        \\ hol_have (MEM (heap_element.DataElement ptrs l d) (heap0_old ++ heap0_current ++ heap0_refs)) by_
             (mp_tac_spec gc_move_list_data_pres [roots, conf, ({ empty_state with old := heap0_old, r2 := heap0_refs, a := conf.gen_start, n := heap_length heap0_current, heap := (heap0_old ++ heap0_current ++ heap0_refs) }), roots'', state', ptrs, l, d] mp_tac
              \\ impl_tac
              >- fs []
              \\ mp_tac_spec gc_move_ref_list_data_pres [heap0_refs, conf, state', refs', state'', ptrs, l, d] mp_tac
              \\ impl_tac
              >- fs []
              \\ qpat_x_assum (MEM _ (APPEND state''.h2 state''.heap)) mp_tac
              \\ simp_ [HOL.APPEND.eq_def, MEM_APPEND, List.mem_append, empty_state_def, MEM]
              \\ metis_tac [])
        \\ hol_have (isSomeDataElement (heap_lookup p (heap0_old ++ heap0_current ++ heap0_refs))) by_
             (qpat_x_assum (heap_ok _ _) mp_tac
              \\ simp_ [heap_ok_def]
              \\ metis_tac [])
        \\ qpat_x_assum (isSomeDataElement _) mp_tac
        \\ simp_ [isSomeDataElement_def]
        \\ rpt strip_tac
        \\ imp_res_tac heap_lookup_LESS
        \\ fs [])
  \\ hol_have (sim_inv conf (heap0_old ++ heap0_current ++ heap0_refs) (gc_move_data conf state'') ∧ gen_gc.gc_move_loop (to_gen_conf conf) (to_gen_state conf state'') (to_gen_conf conf).limit = to_gen_state conf (gc_move_data conf state'')) by_
       (qpat_x_assum (gc_state.ok (gen_gc.gc_move_loop _ _ _)) mp_tac
        \\ once_rewrite_tac [gen_gc.gc_move_loop_def]
        \\ Cases_on state''.h2
        >- (once_rewrite_tac [gc_move_data_def]
            \\ simp_ [to_gen_state_def, to_gen_heap_list_def, MAP]
            \\ fs [])
        \\ hol_have ((to_gen_state conf state'').r4 = [] ∧ (to_gen_state conf state'').h2 = to_gen_heap_list conf state''.h2) by_ (simp_ [to_gen_state_def])
        \\ fs [to_gen_heap_list_def, MAP]
        \\ Cases_on ((to_gen_conf conf).limit = 0)
        \\ fs []
        \\ strip_tac
        \\ hol_have (gc_state.ok (gen_gc.gc_move_data (to_gen_conf conf) (to_gen_state conf state''))) by_ (metis_tac [gen_gc.gc_move_loop_ok])
        \\ hol_have (gc_state.h2 (gen_gc.gc_move_data (to_gen_conf conf) (to_gen_state conf state'')) = []) by_ (metis_tac [gen_gc.gc_move_data_h2])
        \\ mp_tac_spec gc_move_data_simulation [conf, state'', (heap0_old ++ heap0_current ++ heap0_refs)] mp_tac
        \\ disch_then (qspecl_then [(gc_move_data conf state''), (gen_gc.gc_move_data (to_gen_conf conf) (to_gen_state conf state''))] mp_tac)
        \\ impl_tac
        >- (fs [])
        \\ strip_tac
        \\ hol_have ((to_gen_state conf (gc_move_data conf state'')).r4 = []) by_ (simp_ [to_gen_state_def])
        \\ once_rewrite_tac [gen_gc.gc_move_loop_def]
        \\ fs [])
  \\ hol_have (gc_state.ok (to_gen_state conf (gc_move_data conf state''))) by_
       (qpat_x_assum (gc_state.ok (gen_gc.gc_move_loop _ _ _)) mp_tac
        \\ fs [])
  \\ hol_have (gc_state.ok (gc_move_data conf state'')) by_
       (qpat_x_assum (gc_state.ok (to_gen_state conf (gc_move_data conf state''))) mp_tac
        \\ simp_ [to_gen_state_def])
  \\ hol_have (gc_state.h2 (gc_move_data conf state'') = []) by_ (metis_tac [gc_move_data_h2])
  \\ hol_have (to_gen_state conf { gc_move_data conf state'' with r2 := [], r1 := refs' } = to_gen_state conf (gc_move_data conf state'')) by_ (simp_ [to_gen_state_def])
  \\ rewrite_tac [gc_move_data_with_refs']
  \\ qpat_x_assum (∀ sd r H, sim_inv _ _ _ → _) (qspecl_then [(gc_move_data conf state''), refs', (heap0_old ++ heap0_current ++ heap0_refs)] mp_tac)
  \\ impl_tac
  >- decide_tac
  \\ impl_tac
  >- decide_tac
  \\ strip_tac
  \\ conj_tac
  >- (simp_ [to_gen_roots_def])
  \\ conj_tac
  >- (metis_tac [])
  \\ conj_tac
  >- decide_tac
  \\ conj_tac
  >- decide_tac
  \\ decide_tac)

/- HOL4: ∀heap conf. FINITE (f_old_ptrs conf heap) -/
theorem f_old_ptrs_finite {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element α β)) (conf : gen_gc_partial_conf γ) :
    FINITE (f_old_ptrs conf heap) := by
  hol4 ⟨heap conf⟩ (rpt strip_tac
  \\ match_mp_tac SUBSET_FINITE
  \\ qexists_tac (GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap)))
  \\ reverse conj_tac
  >- fs [f_old_ptrs_def, SUBSET_DEF]
  \\ qspec_tac (heap, heap)
  \\ match_mp_tac SNOC_INDUCT
  \\ conj_tac
  >- (hol_have ((GSPEC fun a => (a, isSomeDataElement (heap_lookup a ([] : List (heap_element α β))))) = EMPTY) by_ (fs [EXTENSION, heap_lookup_def, isSomeDataElement_def])
      \\ fs [])
  \\ rw_ []
  \\ reverse (sg (∃ y, FINITE y ∧ ((GSPEC fun a => (a, isSomeDataElement (heap_lookup a (SNOC x l)))) = UNION y (GSPEC fun a => (a, isSomeDataElement (heap_lookup a l))))))
  >- fs []
  \\ fs [SNOC_APPEND]
  \\ fs [heap_lookup_APPEND]
  \\ Cases_on x
  \\ TRY (qexists_tac (EMPTY)
          \\ fs []
          \\ fs [EXTENSION, heap_lookup_def]
          \\ rw_ [isSomeDataElement_def]
          \\ CCONTR_TAC
          \\ fs []
          \\ imp_res_tac heap_lookup_LESS
          \\ fs []
          \\ fail)
  \\ qexists_tac (INSERT (heap_length l) EMPTY)
  \\ fs []
  \\ fs [EXTENSION]
  \\ rw_ []
  \\ Cases_on (x = heap_length l)
  \\ fs []
  \\ fs [heap_lookup_def, isSomeDataElement_def]
  \\ CCONTR_TAC
  \\ fs []
  \\ imp_res_tac heap_lookup_LESS
  \\ hol_have (¬∃ ys l2 d, heap_lookup x l = some (DataElement ys l2 d)) by_
       (strip_tac
        \\ imp_res_tac heap_lookup_LESS
        \\ decide_tac)
  \\ hol_have (¬(x - heap_length l = 0)) by_ decide_tac
  \\ fs [])
attribute [hol_ss] f_old_ptrs_finite

/- HOL4: ∀heap conf. FINITE {a | isSomeDataElement (heap_lookup a heap) ∧ (a < conf.gen_start ∨ conf.refs_start ≤ a)} -/
theorem f_old_ptrs_finite_open {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element α β)) (conf : gen_gc_partial_conf γ) :
    FINITE
      (GSPEC fun a =>
        (a,
          isSomeDataElement (heap_lookup a heap) ∧
            (a < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ a))) := by
  hol4 ⟨heap conf⟩ (rpt strip_tac
  \\ mp_tac_spec f_old_ptrs_finite [heap, conf] mp_tac
  \\ fs [f_old_ptrs_def])

/- HOL4: ∀a c b d. a ⧺ b = c ⧺ d ∧ LENGTH a = LENGTH c ⇒ a = c ∧ b = d -/
theorem APPEND_LENGTH_IMP {α : Type} [Nonempty α] (a : List α) (c : List α) (b : List α) (d : List α) :
    APPEND a b = APPEND c d ∧ LENGTH a = LENGTH c → a = c ∧ b = d := by
  hol4 ⟨a c b d⟩ (Induct
  >- (Cases
      \\ fs [])
  \\ strip_tac
  \\ Cases
  \\ fs []
  \\ rpt strip_tac
  \\ res_tac)

/- HOL4: ∀left right heap. roots_ok (left ⧺ right) heap ⇒ roots_ok left heap ∧ roots_ok right heap -/
theorem roots_ok_APPEND {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (left : List (heap_address α)) (right : List (heap_address α)) (heap : List (heap_element β γ)) :
    roots_ok (APPEND left right) heap → roots_ok left heap ∧ roots_ok right heap := by
  hol4 ⟨left right heap⟩ (fs [roots_ok_def]
  \\ rpt strip_tac
  \\ res_tac)

/- HOL4: ∀h t. roots_ok (h::t) heap ⇒ roots_ok t heap -/
theorem roots_ok_CONS {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (heap : List (heap_element β γ)) (h : heap_address α) (t : List (heap_address α)) :
    roots_ok (h :: t) heap → roots_ok t heap := by
  hol4 ⟨h t⟩ (fs [roots_ok_def]
  \\ metis_tac [])

/- HOL4: ∀n heap. isSomeDataElement (heap_lookup n (to_gen_heap_list conf heap)) ⇔ isSomeDataElement (heap_lookup n heap) -/
theorem isSomeDataElement_to_gen_heap_list {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (n : Nat) (heap : List (heap_element α β)) :
    isSomeDataElement (heap_lookup n (to_gen_heap_list conf heap)) = isSomeDataElement (heap_lookup n heap) := by
  hol4 ⟨n heap⟩ (rewrite_tac [to_gen_heap_list_def]
  \\ Induct_on heap
  >- fs [heap_lookup_def, isSomeDataElement_def]
  \\ Cases
  \\ strip_tac
  \\ rpt (fs [heap_lookup_def, to_gen_heap_element_def]
          \\ CASE_TAC
          >- fs [isSomeDataElement_def]
          \\ simp_ []
          \\ CASE_TAC
          \\ fs [el_length_def]
          \\ fs [isSomeDataElement_def]))
attribute [hol_ss] isSomeDataElement_to_gen_heap_list

/- HOL4: ∀n heap.
    isSomeDataElement (heap_lookup n (MAP (to_gen_heap_element conf) heap)) ⇔ isSomeDataElement (heap_lookup n heap) -/
theorem isSomeDataElement_to_gen_heap_element {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (n : Nat) (heap : List (heap_element α β)) :
    isSomeDataElement (heap_lookup n (MAP (to_gen_heap_element conf) heap)) = isSomeDataElement (heap_lookup n heap) := by
  hol4 ⟨n heap⟩ (Induct_on heap
  >- fs [heap_lookup_def, isSomeDataElement_def]
  \\ fs [heap_lookup_def, el_length_to_gen_heap_element]
  \\ rw_ []
  \\ Cases_on h
  \\ fs [to_gen_heap_element_def, isSomeDataElement_def])

/- HOL4: ∀heap_refs.
    MEM (Pointer ptr u) (refs_to_roots conf heap_refs) ⇒
    ∃xs l d ptr' u'.
      MEM (DataElement xs l d) heap_refs ∧ MEM (Pointer ptr' u') xs ∧ ptr = ptr' − conf.gen_start ∧ u = Real u' ∧ conf.gen_start ≤ ptr' ∧ ptr' < conf.refs_start -/
theorem MEM_refs_to_roots_IMP_MEM {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (ptr : Nat) (u : data_sort (heap_address α) α) (conf : gen_gc_partial_conf γ) (heap_refs : List (heap_element α β)) :
    MEM (heap_address.Pointer ptr u) (refs_to_roots conf heap_refs) →
      ∃ xs l d ptr' u',
        MEM (heap_element.DataElement xs l d) heap_refs ∧
          MEM (heap_address.Pointer ptr' u') xs ∧
            ptr = ptr' - gen_gc_partial_conf.gen_start conf ∧
              u = data_sort.Real u' ∧
                gen_gc_partial_conf.gen_start conf ≤ ptr' ∧ ptr' < gen_gc_partial_conf.refs_start conf := by
  hol4 ⟨heap_refs⟩ (Induct
  \\ fs [refs_to_roots_def]
  \\ Cases
  \\ fs [refs_to_roots_def]
  \\ reverse strip_tac
  \\ TRY (res_tac
          \\ fs []
          \\ metis_tac []
          \\ fail)
  \\ qexists_tac (l)
  \\ fs []
  \\ qpat_x_assum (to_gen_heap_address _ _ = _) mp_tac
  \\ Cases_on a
  \\ fs [to_gen_heap_address_def]
  \\ every_case_tac
  \\ fs []
  \\ rpt strip_tac
  \\ rveq
  \\ metis_tac [])

/- HOL4: ∀roots.
    MEM (Pointer ptr u) (to_gen_roots conf roots) ⇒
    ∃ptr' u'. MEM (Pointer ptr' u') roots ∧ ptr = ptr' − conf.gen_start ∧ u = Real u' ∧ conf.gen_start ≤ ptr' ∧ ptr' < conf.refs_start -/
theorem MEM_to_gen_roots_IMP_MEM {β α : Type} [Nonempty β] [Nonempty α] (ptr : Nat) (u : data_sort (heap_address α) α) (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) :
    MEM (heap_address.Pointer ptr u) (to_gen_roots conf roots) →
      ∃ ptr' u',
        MEM (heap_address.Pointer ptr' u') roots ∧
          ptr = ptr' - gen_gc_partial_conf.gen_start conf ∧
            u = data_sort.Real u' ∧ gen_gc_partial_conf.gen_start conf ≤ ptr' ∧ ptr' < gen_gc_partial_conf.refs_start conf := by
  hol4 ⟨roots⟩ (Induct
  \\ fs [to_gen_roots_def]
  \\ Cases
  \\ fs [to_gen_heap_address_def]
  \\ CASE_TAC
  \\ fs []
  >- metis_tac []
  \\ CASE_TAC
  \\ fs []
  >- metis_tac []
  \\ reverse strip_tac
  \\ rveq
  >- metis_tac []
  \\ qexists_tac (n)
  \\ qexists_tac (a)
  \\ strip_tac
  \\ fs [])

/- HOL4: ∀roots heap heap_old heap_current heap_refs conf.
    roots_ok roots heap ∧ heap_ok heap conf.limit ∧ heap_segment (conf.gen_start,conf.refs_start) heap = SOME (heap_old,heap_current,heap_refs) ∧
    conf.gen_start ≤ conf.refs_start ⇒
    roots_ok (to_gen_roots conf roots ⧺ refs_to_roots conf heap_refs) (MAP (to_gen_heap_element conf) heap_current) -/
theorem roots_ok_simulation {β α : Type} [Nonempty β] [Nonempty α] (roots : List (heap_address α)) (heap : List (heap_element α β)) (heap_old : List (heap_element α β)) (heap_current : List (heap_element α β)) (heap_refs : List (heap_element α β)) (conf : gen_gc_partial_conf β) :
    roots_ok roots heap ∧
        heap_ok heap (gen_gc_partial_conf.limit conf) ∧
          heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap =
              some (heap_old, heap_current, heap_refs) ∧
            gen_gc_partial_conf.gen_start conf ≤ gen_gc_partial_conf.refs_start conf →
      roots_ok (APPEND (to_gen_roots conf roots) (refs_to_roots conf heap_refs))
        (MAP (to_gen_heap_element conf) heap_current) := by
  hol4 ⟨roots heap heap_old heap_current heap_refs conf⟩ (rpt strip_tac
  \\ drule heap_segment_IMP
  \\ simp_ []
  \\ strip_tac
  \\ rveq
  \\ simp_ [roots_ok_def]
  \\ rpt strip_tac
  >- (fs [roots_ok_def]
      \\ drule MEM_to_gen_roots_IMP_MEM
      \\ strip_tac
      \\ rveq
      \\ first_x_assum drule
      \\ rewrite_tac [heap_lookup_APPEND]
      \\ fs []
      \\ simp_ [isSomeDataElement_to_gen_heap_element])
  \\ drule MEM_refs_to_roots_IMP_MEM
  \\ strip_tac
  \\ rveq
  \\ fs [heap_ok_def]
  \\ hol_have (isSomeDataElement (heap_lookup ptr' (heap_old ++ heap_current ++ heap_refs))) by_
       (fs []
        \\ first_x_assum match_mp_tac
        \\ qexistsl_tac [xs, l, d, u']
        \\ fs [])
  \\ pop_mp
  \\ rewrite_tac [heap_lookup_APPEND]
  \\ fs []
  \\ simp_ [isSomeDataElement_to_gen_heap_element])

/- HOL4: ∀h2. heap_length (MAP (to_gen_heap_element conf) h2) = heap_length h2 -/
theorem heap_length_to_gen_heap_element {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (h2 : List (heap_element α β)) :
    heap_length (MAP (to_gen_heap_element conf) h2) = heap_length h2 := by
  hol4 ⟨h2⟩ (Induct
  \\ fs [heap_length_def, el_length_to_gen_heap_element])

/- HOL4: ∀heap_current xs l d ptr u.
    MEM (DataElement xs l d) (MAP (to_gen_heap_element conf) heap_current) ∧ MEM (Pointer ptr u) xs ⇒
    ∃xs' u' ptr'.
      MEM (DataElement xs' l d) heap_current ∧ MEM (Pointer ptr' u') xs' ∧ xs = MAP (to_gen_heap_address conf) xs' ∧ ptr = ptr' − conf.gen_start ∧ u = Real u' ∧
      ptr' < conf.refs_start ∧ conf.gen_start ≤ ptr' -/
theorem MEM_to_gen_heap_IMP_MEM {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (heap_current : List (heap_element α β)) (xs : List (heap_address (data_sort (heap_address α) α))) (l : Nat) (d : β) (ptr : Nat) (u : data_sort (heap_address α) α) :
    MEM (heap_element.DataElement xs l d) (MAP (to_gen_heap_element conf) heap_current) ∧
        MEM (heap_address.Pointer ptr u) xs →
      ∃ xs' u' ptr',
        MEM (heap_element.DataElement xs' l d) heap_current ∧
          MEM (heap_address.Pointer ptr' u') xs' ∧
            xs = MAP (to_gen_heap_address conf) xs' ∧
              ptr = ptr' - gen_gc_partial_conf.gen_start conf ∧
                u = data_sort.Real u' ∧
                  ptr' < gen_gc_partial_conf.refs_start conf ∧ gen_gc_partial_conf.gen_start conf ≤ ptr' := by
  hol4 ⟨heap_current xs l d ptr u⟩ (Induct
  >- fs []
  \\ Cases
  \\ rpt gen_tac
  \\ rewrite_tac [List.map_cons, List.mem_cons]
  \\ reverse strip_tac
  \\ TRY (res_tac
          \\ fs []
          \\ metis_tac []
          \\ fail)
  \\ fs [to_gen_heap_element_def]
  \\ qpat_x_assum (to_gen_heap_address _ _ = _) mp_tac
  \\ Cases_on a
  \\ fs [to_gen_heap_address_def]
  \\ every_case_tac
  \\ fs []
  \\ rpt strip_tac
  \\ rveq
  \\ metis_tac [])

/- HOL4: ∀heap heap_old heap_current heap_refs conf.
    heap_ok heap conf.limit ∧ heap_segment (conf.gen_start,conf.refs_start) heap = SOME (heap_old,heap_current,heap_refs) ∧ conf.gen_start ≤ conf.refs_start ∧
    conf.refs_start ≤ conf.limit ⇒
    heap_ok (MAP (to_gen_heap_element conf) heap_current) (to_gen_conf conf).limit -/
theorem heap_ok_simulation {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (heap_old : List (heap_element α β)) (heap_current : List (heap_element α β)) (heap_refs : List (heap_element α β)) (conf : gen_gc_partial_conf β) :
    heap_ok heap (gen_gc_partial_conf.limit conf) ∧
        heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap =
            some (heap_old, heap_current, heap_refs) ∧
          gen_gc_partial_conf.gen_start conf ≤ gen_gc_partial_conf.refs_start conf ∧
            gen_gc_partial_conf.refs_start conf ≤ gen_gc_partial_conf.limit conf →
      heap_ok (MAP (to_gen_heap_element conf) heap_current) (gen_gc_conf.limit (to_gen_conf conf)) := by
  hol4 ⟨heap heap_old heap_current heap_refs conf⟩ (rpt strip_tac
  \\ drule heap_segment_IMP
  \\ simp_ []
  \\ strip_tac
  \\ gvs []
  \\ fs [heap_ok_def]
  \\ fs [to_gen_conf_def]
  \\ rpt strip_tac
  >- (fs [heap_length_APPEND]
      \\ mp_tac_spec heap_length_to_gen_heap_list [conf, heap_current] mp_tac
      \\ simp_ [to_gen_heap_list_def, MAP]
      \\ decide_tac)
  >- (fs [FILTER_APPEND]
      \\ qpat_x_assum (FILTER _ heap_current = []) mp_tac
      \\ qspec_tac (heap_current, heaps)
      \\ Induct
      \\ fs []
      \\ Cases
      \\ fs [isForwardPointer_def, to_gen_heap_element_def])
  \\ mp_tac_spec MEM_to_gen_heap_IMP_MEM [conf, heap_current, xs, l, d, ptr, u] mp_tac
  \\ impl_tac
  >- (fs [MEM_MAP]
      \\ metis_tac [])
  \\ strip_tac
  \\ rveq
  \\ hol_have (isSomeDataElement (heap_lookup ptr' (heap_old ++ heap_current ++ heap_refs))) by_
       (first_x_assum match_mp_tac
        \\ qexistsl_tac [xs', l, d, u']
        \\ fs [])
  \\ pop_mp
  \\ rewrite_tac [Once heap_lookup_APPEND]
  \\ rewrite_tac [Once heap_lookup_APPEND]
  \\ fs [heap_length_APPEND]
  \\ simp_ [isSomeDataElement_to_gen_heap_element])

/- HOL4: (∀i. i ∈ FDOM f ⇒ isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) ⇒
  (x ∈ FDOM (new_f f conf heap) ⇔
   if x < conf.gen_start ∨ conf.refs_start ≤ x then isSomeDataElement (heap_lookup x heap) else x ∈ IMAGE ($+ conf.gen_start) (FDOM f)) -/
theorem new_f_FDOM {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (f : fmap Nat Nat) (conf : gen_gc_partial_conf γ) (heap : List (heap_element α β)) (x : Nat) :
    (∀ (i : Nat), IN i (FDOM f) → isSomeDataElement (heap_lookup (i + gen_gc_partial_conf.gen_start conf) heap)) →
      IN x (FDOM (new_f f conf heap)) =
        if x < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ x then
          isSomeDataElement (heap_lookup x heap)
        else IN x (IMAGE (HAdd.hAdd (gen_gc_partial_conf.gen_start conf)) (FDOM f)) := by
  hol4 ⟨⟩ (strip_tac
  \\ fs [new_f_def, FUNION_DEF, FDOM_FUN_FMAP, IMAGE_FINITE, f_old_ptrs_finite]
  \\ simp_ [f_old_ptrs_def]
  \\ reverse CASE_TAC
  >- simp_ []
  \\ rpt strip_tac
  \\ rveq
  \\ res_tac
  \\ fs [ADD_COMM])

/- HOL4: x ∈ FDOM (new_f f conf heap) ∧ (∀i. i ∈ FDOM f ⇒ isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) ⇒
  (new_f f conf heap)⟨x⟩ = if x < conf.gen_start ∨ conf.refs_start ≤ x then x else conf.gen_start + f⟨x − conf.gen_start⟩ -/
theorem new_f_FAPPLY {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (x : Nat) (f : fmap Nat Nat) (conf : gen_gc_partial_conf α) (heap : List (heap_element β γ)) :
    (IN x (FDOM (new_f f conf heap)) ∧
        ∀ (i : Nat), IN i (FDOM f) → isSomeDataElement (heap_lookup (i + gen_gc_partial_conf.gen_start conf) heap)) →
      FAPPLY (new_f f conf heap) x =
        if x < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ x then x
        else gen_gc_partial_conf.gen_start conf + FAPPLY f (x - gen_gc_partial_conf.gen_start conf) := by
  hol4 ⟨⟩ (strip_tac
  \\ drule new_f_FDOM
  \\ simp_ []
  \\ strip_tac
  \\ simp_ [new_f_def]
  \\ CASE_TAC
  >- (fs [FUNION_DEF, f_old_ptrs_def, FDOM_FUN_FMAP, FUN_FMAP_DEF, f_old_ptrs_finite_open, IMAGE_FINITE]
      \\ fs [FUN_FMAP_DEF, f_old_ptrs_finite_open])
  \\ fs [FUNION_DEF, f_old_ptrs_def, FDOM_FUN_FMAP, FUN_FMAP_DEF, f_old_ptrs_finite_open, IMAGE_FINITE]
  \\ fs [FUN_FMAP_DEF, IMAGE_FINITE])

/- HOL4: ¬isSomeDataElement (heap_lookup x (heap_expand n)) -/
theorem isSomeDataElement_heap_lookup_heap_expand {α β : Type} [Nonempty α] [Nonempty β] (x : Nat) (n : Nat) :
    ¬isSomeDataElement (heap_lookup x (heap_expand n) : Option (heap_element α β)) := by
  hol4 ⟨⟩ (rewrite_tac [heap_expand_def]
  \\ Cases_on n
  \\ fs []
  \\ fs [heap_lookup_def, isSomeDataElement_def])
attribute [hol_ss] isSomeDataElement_heap_lookup_heap_expand

/- HOL4: ∀i ys.
    partial_gc conf (roots,heap) = (roots1,state1) ∧ gen_inv conf heap ∧ heap_lookup i heap = SOME (DataElement xs l d) ∧ i < conf.gen_start ⇒
    heap_lookup i (state1.old ⧺ ys) = SOME (DataElement xs l d) -/
theorem heap_lookup_old_IMP {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) (xs : List (heap_address α)) (l : Nat) (d : β) (i : Nat) (ys : List (heap_element α β)) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        gen_inv conf heap ∧
          heap_lookup i heap = some (heap_element.DataElement xs l d) ∧ i < gen_gc_partial_conf.gen_start conf →
      heap_lookup i (APPEND (gc_state.old state1) ys) = some (heap_element.DataElement xs l d) := by
  hol4 ⟨i ys⟩ (fs []
  \\ rpt strip_tac
  \\ fs [gen_inv_def]
  \\ drule partial_gc_IMP
  \\ fs []
  \\ strip_tac
  \\ drule heap_segment_IMP
  \\ fs []
  \\ strip_tac
  \\ qpat_x_assum (_ = heap) (gsym assume_tac)
  \\ qpat_x_assum (_ = conf.gen_start) (gsym assume_tac)
  \\ fs []
  \\ rewrite_tac [GSYM APPEND_ASSOC]
  \\ drule LESS_IMP_heap_lookup
  \\ disch_then (qspecl_then [heap_current ++ heap_refs] assume_tac)
  \\ fs []
  \\ drule LESS_IMP_heap_lookup
  \\ rewrite_tac [GSYM APPEND_ASSOC]
  \\ metis_tac [])

/- HOL4: ∀ys.
    partial_gc conf (roots,heap) = (roots1,state1) ∧ gen_inv conf heap ∧ isSomeDataElement (heap_lookup x heap) ∧ x < conf.gen_start ⇒
    isSomeDataElement (heap_lookup x (state1.old ⧺ ys)) -/
theorem heap_lookup_old_IMP_ALT {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) (x : Nat) (ys : List (heap_element α β)) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        gen_inv conf heap ∧ isSomeDataElement (heap_lookup x heap) ∧ x < gen_gc_partial_conf.gen_start conf →
      isSomeDataElement (heap_lookup x (APPEND (gc_state.old state1) ys)) := by
  hol4 ⟨ys⟩ (metis_tac [isSomeDataElement_def, heap_lookup_old_IMP])

/- HOL4: ∀x. partial_gc conf (roots,heap) = (roots1,state1) ∧ gen_inv conf heap ∧ heap_lookup x heap = SOME (DataElement xs l d) ∧
      heap_length (state1.old ⧺ state1.h1 ⧺ heap_expand state1.n) = conf.refs_start ∧ conf.refs_start ≤ x ⇒
      ∃xs1. heap_lookup x (state1.old ⧺ state1.h1 ⧺ heap_expand state1.n ⧺ state1.r1) = SOME (DataElement xs1 l d) -/
theorem heap_lookup_refs_IMP {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) (xs : List (heap_address α)) (l : Nat) (d : β) (x : Nat) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        gen_inv conf heap ∧
          heap_lookup x heap = some (heap_element.DataElement xs l d) ∧
            heap_length (APPEND (APPEND (gc_state.old state1) (gc_state.h1 state1)) (heap_expand (gc_state.n state1))) =
                gen_gc_partial_conf.refs_start conf ∧
              gen_gc_partial_conf.refs_start conf ≤ x →
      ∃ xs1,
        heap_lookup x
            (APPEND (APPEND (APPEND (gc_state.old state1) (gc_state.h1 state1)) (heap_expand (gc_state.n state1)))
              (gc_state.r1 state1)) =
          some (heap_element.DataElement xs1 l d) := by
  hol4 ⟨x⟩ (rpt strip_tac
  \\ fs [gen_inv_def]
  \\ drule heap_segment_IMP
  \\ simp_ []
  \\ strip_tac
  \\ gvs []
  \\ fs [partial_gc_def]
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ drule gc_move_list_IMP
  \\ strip_tac
  \\ qpat_x_assum (heap_lookup _ _ = _) mp_tac
  \\ hol_have (heap_length (heap_old ++ heap_current) = conf.refs_start) by_ simp_ [heap_length_APPEND]
  \\ once_rewrite_tac [heap_lookup_APPEND]
  \\ fs []
  \\ once_rewrite_tac [heap_lookup_APPEND]
  \\ fs []
  \\ qpat_x_assum (gc_move_ref_list _ _ _ = _) mp_tac
  \\ drule gc_move_data_IMP
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ qspec_tac (x - conf.refs_start, ptr)
  \\ qspec_tac (state, state)
  \\ qspec_tac (state', state')
  \\ qspec_tac (refs', refs')
  \\ qspec_tac (heap_refs, heap_refs)
  \\ Induct
  >- simp_ [gc_move_ref_list_def]
  \\ Cases
  \\ simp_ [gc_move_ref_list_def]
  \\ rpt gen_tac
  \\ pairarg_tac
  \\ simp_ []
  \\ pairarg_tac
  \\ simp_ []
  \\ strip_tac
  \\ gvs [heap_lookup_def]
  \\ CASE_TAC
  \\ fs []
  \\ simp_ [el_length_def]
  \\ simp_ [heap_lookup_def]
  \\ strip_tac
  \\ qpat_x_assum (∀ refs state state' ptr, _ → __) drule
  \\ fs [])

/- HOL4: partial_gc conf (roots,heap) = (roots1,state1) ∧ gen_inv conf heap ∧ isSomeDataElement (heap_lookup x heap) ∧
  heap_length (state1.old ⧺ state1.h1 ⧺ heap_expand state1.n) = conf.refs_start ∧ conf.refs_start ≤ x ⇒
  isSomeDataElement (heap_lookup x (state1.old ⧺ state1.h1 ⧺ heap_expand state1.n ⧺ state1.r1)) -/
theorem heap_lookup_refs_IMP_ALT {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) (x : Nat) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        gen_inv conf heap ∧
          isSomeDataElement (heap_lookup x heap) ∧
            heap_length (APPEND (APPEND (gc_state.old state1) (gc_state.h1 state1)) (heap_expand (gc_state.n state1))) =
                gen_gc_partial_conf.refs_start conf ∧
              gen_gc_partial_conf.refs_start conf ≤ x →
      isSomeDataElement
        (heap_lookup x
          (APPEND (APPEND (APPEND (gc_state.old state1) (gc_state.h1 state1)) (heap_expand (gc_state.n state1)))
            (gc_state.r1 state1))) := by
  hol4 ⟨⟩ (metis_tac [isSomeDataElement_def, heap_lookup_refs_IMP])

/- HOL4: (∀x u. MEM (Pointer x u) xs ⇒ x = f x) ⇒ xs = ADDR_MAP f xs -/
theorem ADDR_MAP_ID {α : Type} [Nonempty α] (xs : List (heap_address α)) (f : Nat → Nat) :
    (∀ (x : Nat) (u : α), MEM (heap_address.Pointer x u) xs → x = f x) → xs = ADDR_MAP f xs := by
  hol4 ⟨⟩ (Induct_on xs
  \\ fs [ADDR_MAP_def]
  \\ Cases
  \\ fs [ADDR_MAP_def]
  \\ strip_tac
  \\ conj_tac
  >- (first_x_assum (qspecl_then [n, a] match_mp_tac)
      \\ fs [])
  \\ first_x_assum match_mp_tac
  \\ rpt strip_tac
  \\ first_x_assum match_mp_tac
  \\ fs [])

/- HOL4: ∀n m i x. heap_segment (n,m) heap = SOME (heap_old,heap_current,heap_refs) ∧ n ≤ m ∧ i < n ∧ heap_lookup i heap = SOME x ⇒ MEM x heap_old -/
theorem MEM_heap_old {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (heap_old : List (heap_element α β)) (heap_current : List (heap_element α β)) (heap_refs : List (heap_element α β)) (n : Nat) (m : Nat) (i : Nat) (x : heap_element α β) :
    heap_segment (n, m) heap = some (heap_old, heap_current, heap_refs) ∧ n ≤ m ∧ i < n ∧ heap_lookup i heap = some x →
      MEM x heap_old := by
  hol4 ⟨n m i x⟩ (rpt strip_tac
  \\ drule heap_segment_IMP
  \\ rpt strip_tac
  \\ mp_tac_spec LESS_IMP_heap_lookup [heap_old, i, APPEND heap_current heap_refs] mp_tac
  \\ fs []
  \\ metis_tac [heap_lookup_IMP_MEM, GSYM APPEND_ASSOC])

/- HOL4: ∀xs. FILTER isForwardPointer (to_gen_heap_list conf xs) = [] ⇒ FILTER isForwardPointer xs = [] -/
theorem FILTER_isForward_to_gen {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) :
    FILTER isForwardPointer (to_gen_heap_list conf xs) = [] → FILTER isForwardPointer xs = [] := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [to_gen_heap_list_def]
  \\ Cases
  \\ fs [to_gen_heap_element_def, isForwardPointer_def])

/- HOL4: ∀xs ptr conf ys l d. heap_lookup ptr (to_gen_heap_list conf xs) = SOME (DataElement ys l d) ⇒ isSomeDataElement (heap_lookup ptr xs) -/
theorem isSomeData_to_gen_heap_IMP {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (ptr : Nat) (conf : gen_gc_partial_conf γ) (ys : List (heap_address (data_sort (heap_address α) α))) (l : Nat) (d : β) :
    heap_lookup ptr (to_gen_heap_list conf xs) = some (heap_element.DataElement ys l d) →
      isSomeDataElement (heap_lookup ptr xs) := by
  hol4 ⟨xs ptr conf ys l d⟩ (Induct
  \\ fs [to_gen_heap_list_def, heap_lookup_def]
  \\ Cases
  \\ fs [to_gen_heap_element_def]
  \\ rpt gen_tac
  >- (CASE_TAC
      \\ fs [el_length_def]
      \\ strip_tac
      \\ metis_tac [])
  >- (CASE_TAC
      \\ fs [el_length_def]
      \\ strip_tac
      \\ metis_tac [])
  \\ CASE_TAC
  \\ fs [el_length_def]
  >- simp_ [isSomeDataElement_def]
  \\ strip_tac
  \\ metis_tac [])

/- HOL4: ∀xs ys. refs_to_roots conf (xs ⧺ ys) = refs_to_roots conf xs ⧺ refs_to_roots conf ys -/
theorem refs_to_roots_APPEND {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    refs_to_roots conf (APPEND xs ys) = APPEND (refs_to_roots conf xs) (refs_to_roots conf ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [APPEND, refs_to_roots, ih]

/- HOL4: ∀refs refs1 state1 state. gc_move_ref_list conf state refs = (refs1,state1) ∧ FILTER isForwardPointer refs = [] ⇒ FILTER isForwardPointer refs1 = [] -/
theorem gc_move_refs_isForwardPointer {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (refs : List (heap_element α β)) (refs1 : List (heap_element α β)) (state1 : gc_state α γ) (state : gc_state α γ) :
    gc_move_ref_list conf state refs = (refs1, state1) ∧ FILTER isForwardPointer refs = [] →
      FILTER isForwardPointer refs1 = [] := by
  hol4 ⟨refs refs1 state1 state⟩ (Induct
  >- (rpt strip_tac
      \\ fs [gc_move_ref_list_def]
      \\ rveq
      \\ fs [])
  \\ Cases
  \\ fs [gc_move_ref_list_def]
  \\ fs [isForwardPointer_def]
  \\ strip_tac
  \\ rveq
  \\ rpt strip_tac
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rveq
  \\ simp_ [FILTER]
  \\ fs [isForwardPointer_def]
  \\ res_tac)

/- HOL4: el_length (to_gen_heap_element conf h) = el_length h -/
theorem el_length_to_gen_heap_element_2 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (h : heap_element α β) :
    el_length (to_gen_heap_element conf h) = el_length h := by
  hol4 ⟨⟩ (Cases_on h
  \\ fs [to_gen_heap_element_def, el_length_def])

/- HOL4: ∀xs n. isSomeDataElement (heap_lookup n (MAP (to_gen_heap_element conf) xs)) ⇒ isSomeDataElement (heap_lookup n xs) -/
theorem to_gen_heap_element_isSomeData {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (xs : List (heap_element α β)) (n : Nat) :
    isSomeDataElement (heap_lookup n (MAP (to_gen_heap_element conf) xs)) → isSomeDataElement (heap_lookup n xs) := by
  induction xs generalizing n with
  | nil => simp [MAP, heap_lookup, isSomeDataElement]
  | cons x xs ih =>
    have hl : el_length (to_gen_heap_element conf x) = el_length x := by
      cases x <;> rfl
    simp only [MAP, List.map_cons, heap_lookup, hl]
    by_cases hn : n = 0
    · cases x <;> simp [hn, isSomeDataElement, to_gen_heap_element]
    · rw [if_neg hn, if_neg hn]
      split
      · simp [isSomeDataElement]
      · exact ih _

/- HOL4: ∀xs n. ¬(n < heap_length xs) ⇒ ¬isSomeDataElement (heap_lookup n xs) -/
theorem heap_lookup_GT_FALSE {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (n : Nat) :
    ¬n < heap_length xs → ¬isSomeDataElement (heap_lookup n xs) := by
  hol4 ⟨xs n⟩ (Induct
  >- (fs [heap_lookup_def, isSomeDataElement_def])
  \\ fs [heap_lookup_def, heap_length_def]
  \\ rpt gen_tac
  \\ CASE_TAC
  \\ fs []
  \\ metis_tac [el_length_NOT_0])

/- HOL4: ∀heap_current i. isSomeDataElement (heap_lookup i (MAP (to_gen_heap_element conf) heap_current)) ⇔ isSomeDataElement (heap_lookup i heap_current) -/
theorem heap_lookup_to_gen_heap_element {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (heap_current : List (heap_element α β)) (i : Nat) :
    isSomeDataElement (heap_lookup i (MAP (to_gen_heap_element conf) heap_current)) =
      isSomeDataElement (heap_lookup i heap_current) := by
  hol4 ⟨heap_current i⟩ (Induct
  >- fs [heap_lookup_def, isSomeDataElement_def]
  \\ fs [heap_lookup_def, el_length_to_gen_heap_element]
  \\ rw_ []
  \\ Cases_on h
  \\ fs [to_gen_heap_element_def, isSomeDataElement_def])

/- HOL4: ∀roots'.
    partial_gc conf (roots,heap) = (roots1,state1) ∧ gen_gc (to_gen_conf conf) (gen_roots,gen_heap) = (roots',to_gen_state conf state1) ∧
    heap_segment (conf.gen_start,conf.refs_start) heap = SOME (heap_old,heap_current,heap_refs) ∧ conf.gen_start ≤ conf.refs_start ∧
    conf.refs_start ≤ conf.limit ∧ roots_ok gen_roots gen_heap ∧ heap_ok gen_heap (to_gen_conf conf).limit ⇒
    heap_length (state1.old ⧺ state1.h1 ⧺ heap_expand state1.n) = conf.refs_start -/
theorem partial_gc_heap_length_lemma {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) (gen_roots : List (heap_address (data_sort (heap_address α) α))) (gen_heap : List (heap_element (data_sort (heap_address α) α) β)) (heap_old : List (heap_element α β)) (heap_current : List (heap_element α β)) (heap_refs : List (heap_element α β)) (roots' : List (heap_address (data_sort (heap_address α) α))) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        gen_gc (to_gen_conf conf) (gen_roots, gen_heap) = (roots', to_gen_state conf state1) ∧
          heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap =
              some (heap_old, heap_current, heap_refs) ∧
            gen_gc_partial_conf.gen_start conf ≤ gen_gc_partial_conf.refs_start conf ∧
              gen_gc_partial_conf.refs_start conf ≤ gen_gc_partial_conf.limit conf ∧
                roots_ok gen_roots gen_heap ∧ heap_ok gen_heap (gen_gc_conf.limit (to_gen_conf conf)) →
      heap_length (APPEND (APPEND (gc_state.old state1) (gc_state.h1 state1)) (heap_expand (gc_state.n state1))) =
        gen_gc_partial_conf.refs_start conf := by
  hol4 ⟨roots'⟩ (rpt strip_tac
  \\ rewrite_tac [GSYM APPEND_ASSOC]
  \\ once_rewrite_tac [heap_length_APPEND]
  \\ fs [partial_gc_def]
  \\ rfs []
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ drule gc_move_data_IMP
  \\ strip_tac
  \\ fs []
  \\ drule gc_move_ref_list_IMP
  \\ strip_tac
  \\ fs []
  \\ drule gc_move_list_IMP
  \\ strip_tac
  \\ fs []
  \\ drule gen_gc_thm
  \\ disch_then drule
  \\ strip_tac
  \\ rveq
  \\ hol_have (state'' = to_gen_state conf state1) by_ fs []
  \\ drule heap_segment_IMP
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ hol_have (heap_length (state1.h1 ++ heap_expand state1.n) = heap_length (to_gen_heap_list conf state1.h1 ++ heap_expand state1.n)) by_
       (fs [heap_length_APPEND]
        \\ fs [heap_length_heap_expand, heap_length_to_gen_heap_list])
  \\ hol_have (heap_length (to_gen_heap_list conf state1.h1 ++ heap_expand state1.n) = conf.refs_start - conf.gen_start) by_
       (fs [gen_gc.gc_inv_def]
        \\ fs [to_gen_state_def, to_gen_conf_def, empty_state_def]
        \\ fs [heap_length_APPEND, heap_length_heap_expand])
  \\ rveq
  \\ fs [])

/- HOL4: ∀refs ptr state state1 refs1.
    gc_move_ref_list conf state refs = (refs1,state1) ∧ isSomeDataElement (heap_lookup ptr refs) ⇒ isSomeDataElement (heap_lookup ptr refs1) -/
theorem gc_move_ref_list_isSomeDataElement {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (refs : List (heap_element α β)) (ptr : Nat) (state : gc_state α γ) (state1 : gc_state α γ) (refs1 : List (heap_element α β)) :
    gc_move_ref_list conf state refs = (refs1, state1) ∧ isSomeDataElement (heap_lookup ptr refs) →
      isSomeDataElement (heap_lookup ptr refs1) := by
  induction refs generalizing ptr state state1 refs1 with
  | nil => simp [heap_lookup, isSomeDataElement]
  | cons x xs ih =>
    cases x with
    | Unused | ForwardPointer =>
      simp only [gc_move_ref_list, Prod.mk.injEq]
      rintro ⟨⟨rfl, _⟩, h⟩
      exact h
    | DataElement ps l d =>
      cases hm : gc_move_list conf state ps with
      | mk qs s =>
        cases hr : gc_move_ref_list conf s xs with
        | mk ys t =>
          simp only [gc_move_ref_list, hm, hr, Prod.mk.injEq]
          rintro ⟨⟨rfl, _⟩, h⟩
          simp only [heap_lookup, el_length] at h ⊢
          by_cases hp : ptr = 0
          · exact ⟨qs, l, d, if_pos hp⟩
          · rw [if_neg hp] at h ⊢
            split at h <;> rename_i hl
            · rw [if_pos hl]
              exact h
            · rw [if_neg hl]
              exact ih _ s t ys ⟨hr, h⟩

/- HOL4: ∀ys ptr.
    MEM (Pointer ptr u) ys ∧ conf.gen_start ≤ ptr ∧ ptr < conf.refs_start ⇒ MEM (Pointer (ptr − conf.gen_start) (Real u)) (MAP (to_gen_heap_address conf) ys) -/
theorem ptr_Real_lemma {β α : Type} [Nonempty β] [Nonempty α] (u : α) (conf : gen_gc_partial_conf β) (ys : List (heap_address α)) (ptr : Nat) :
    MEM (heap_address.Pointer ptr u) ys ∧
        gen_gc_partial_conf.gen_start conf ≤ ptr ∧ ptr < gen_gc_partial_conf.refs_start conf →
      MEM (heap_address.Pointer (ptr - gen_gc_partial_conf.gen_start conf) (data_sort.Real u)) (MAP (to_gen_heap_address conf) ys) := by
  rintro ⟨hm, hlo, hhi⟩
  exact List.mem_map.mpr ⟨_, hm, by
    simp [to_gen_heap_address, Nat.not_lt.mpr hlo, Nat.not_le.mpr hhi]⟩

/- HOL4: ∀ptr heap state1 heap_current heap_refs.
    partial_gc conf (roots,heap) = (roots1,state1) ∧ heap_segment (conf.gen_start,conf.refs_start) heap = SOME (state1.old,heap_current,heap_refs) ∧
    isSomeDataElement (heap_lookup ptr heap_refs) ⇒
    isSomeDataElement (heap_lookup ptr state1.r1) -/
theorem partial_gc_refs_isSomeDataElement_isSomeDataElement {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (roots1 : List (heap_address α)) (ptr : Nat) (heap : List (heap_element α β)) (state1 : gc_state α β) (heap_current : List (heap_element α β)) (heap_refs : List (heap_element α β)) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap =
            some (gc_state.old state1, heap_current, heap_refs) ∧
          isSomeDataElement (heap_lookup ptr heap_refs) →
      isSomeDataElement (heap_lookup ptr (gc_state.r1 state1)) := by
  rintro ⟨h, hseg, hp⟩
  generalize state1.old = old at hseg
  simp only [partial_gc, hseg] at h
  generalize gc_move_list conf _ roots = rs at h
  obtain ⟨roots', s⟩ := rs
  cases hr : gc_move_ref_list conf s heap_refs with
  | mk refs t =>
    simp only [hr, Prod.mk.injEq] at h
    rw [← h.2]
    have he := gc_move_data_with_refs conf { t with r2 := [] } refs
    have hr1 : (gc_move_data conf { t with r2 := [], r1 := refs }).r1 = refs :=
      congrArg gc_state.r1 he
    rw [hr1]
    exact gc_move_ref_list_isSomeDataElement conf heap_refs ptr s t refs ⟨hr, hp⟩

/- HOL4: ∀heap ptr.
    isSomeDataElement (heap_lookup ptr (to_gen_heap_list conf heap ⧺ heap_expand state1.n)) ⇒ isSomeDataElement (heap_lookup ptr (heap ⧺ heap_expand state1.n)) -/
theorem isSomeData_to_gen_heap_IMP_isSomeData {ε δ γ β α : Type} [Nonempty ε] [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (state1 : gc_state δ ε) (heap : List (heap_element α β)) (ptr : Nat) :
    isSomeDataElement (heap_lookup ptr (APPEND (to_gen_heap_list conf heap) (heap_expand (gc_state.n state1)))) →
      isSomeDataElement (heap_lookup ptr (APPEND heap (heap_expand (gc_state.n state1)))) := by
  hol4 ⟨heap ptr⟩ (Induct
  \\ fs [heap_lookup_def, to_gen_heap_list_def, el_length_to_gen_heap_element]
  >- (fs [heap_expand_def]
      \\ every_case_tac
      \\ fs [heap_lookup_def, isSomeDataElement_def]
      \\ rw_ []
      \\ every_case_tac
      \\ fs []
      \\ Cases_on h
      \\ fs [to_gen_heap_element_def])
  \\ Cases
  \\ rpt gen_tac
  \\ CASE_TAC
  \\ fs [to_gen_heap_element_def, isSomeDataElement_def]
  \\ CASE_TAC
  \\ fs [isSomeDataElement_def])

/- HOL4: ∀state1 conf refs.
    MEM (DataElement xs l d) refs ∧ MEM (Pointer ptr u) xs ∧ roots_ok (refs_to_roots conf refs) (to_gen_heap_list conf state1.h1 ⧺ heap_expand state1.n) ∧
    ptr < conf.refs_start ∧ ¬(ptr < conf.gen_start) ⇒
    isSomeDataElement (heap_lookup (ptr − conf.gen_start) (state1.h1 ⧺ heap_expand state1.n)) -/
theorem refs_root_IMP_isSomeData {δ γ β α : Type} [Nonempty δ] [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List (heap_address γ)) (l : Nat) (d : δ) (ptr : Nat) (u : γ) (state1 : gc_state α β) (conf : gen_gc_partial_conf β) (refs : List (heap_element γ δ)) :
    MEM (heap_element.DataElement xs l d) refs ∧
        MEM (heap_address.Pointer ptr u) xs ∧
          roots_ok (refs_to_roots conf refs)
              (APPEND (to_gen_heap_list conf (gc_state.h1 state1)) (heap_expand (gc_state.n state1))) ∧
            ptr < gen_gc_partial_conf.refs_start conf ∧ ¬ptr < gen_gc_partial_conf.gen_start conf →
      isSomeDataElement
        (heap_lookup (ptr - gen_gc_partial_conf.gen_start conf)
          (APPEND (gc_state.h1 state1) (heap_expand (gc_state.n state1)))) := by
  hol4 ⟨state1 conf refs⟩ ((gen_tac
   \\ gen_tac)
  \\ Induct
  \\ fs []
  \\ Cases
  \\ fs [refs_to_roots_def]
  \\ reverse strip_tac
  \\ rveq
  \\ fs []
  >- (drule roots_ok_APPEND
      \\ strip_tac
      \\ fs [])
  \\ qpat_x_assum (MEM _ _) mp_tac
  \\ simp_ [MEM_SPLIT]
  \\ strip_tac
  \\ rveq
  \\ fs [MAP]
  \\ qpat_x_assum (roots_ok _ _) mp_tac
  \\ rewrite_tac [GSYM APPEND_ASSOC]
  \\ strip_tac
  \\ drule roots_ok_APPEND
  \\ strip_tac
  \\ drule roots_ok_APPEND
  \\ strip_tac
  \\ qpat_x_assum (roots_ok (_ :: _) _) mp_tac
  \\ simp_ [roots_ok_def]
  \\ simp_ [to_gen_heap_address_def]
  \\ strip_tac
  \\ mp_tac_spec isSomeData_to_gen_heap_IMP_isSomeData [conf, state1, state1.h1, ptr - conf.gen_start] mp_tac
  \\ fs [])

/- HOL4: ∀roots heap_refs f roots1 r1 conf.
    ADDR_MAP (FAPPLY f) (to_gen_roots conf roots ⧺ refs_to_roots conf heap_refs) = to_gen_roots conf roots1 ⧺ refs_to_roots conf r1 ∧
    LENGTH roots = LENGTH roots1 ⇒
    ADDR_MAP (FAPPLY f) (to_gen_roots conf roots) = to_gen_roots conf roots1 ∧ ADDR_MAP (FAPPLY f) (refs_to_roots conf heap_refs) = refs_to_roots conf r1 -/
theorem ADDR_MAP_APPEND_LENGTH_IMP {β α : Type} [Nonempty β] [Nonempty α] (roots : List (heap_address α)) (heap_refs : List (heap_element α β)) (f : fmap Nat Nat) (roots1 : List (heap_address α)) (r1 : List (heap_element α β)) (conf : gen_gc_partial_conf β) :
    ADDR_MAP (FAPPLY f) (APPEND (to_gen_roots conf roots) (refs_to_roots conf heap_refs)) =
          APPEND (to_gen_roots conf roots1) (refs_to_roots conf r1) ∧
        LENGTH roots = LENGTH roots1 →
      ADDR_MAP (FAPPLY f) (to_gen_roots conf roots) = to_gen_roots conf roots1 ∧
        ADDR_MAP (FAPPLY f) (refs_to_roots conf heap_refs) = refs_to_roots conf r1 := by
  hol4 ⟨roots heap_refs f roots1 r1 conf⟩ (Induct
  \\ rpt gen_tac
  >- (simp_ [to_gen_roots_def]
      \\ simp_ [ADDR_MAP_def]
      \\ Cases_on roots1
      \\ fs [])
  \\ fs [to_gen_roots_def]
  \\ Cases_on roots1
  \\ fs []
  \\ strip_tac
  \\ Cases_on h
  \\ fs [to_gen_heap_address_def]
  >- (CASE_TAC
      \\ fs [ADDR_MAP_def]
      >- (first_x_assum drule
          \\ fs [])
      \\ CASE_TAC
      \\ fs [ADDR_MAP_def]
      \\ first_x_assum drule
      \\ fs [])
  \\ fs [ADDR_MAP_def]
  \\ first_x_assum drule
  \\ fs [])

/- HOL4: ∀h1 x xs state1 heap conf.
    heap_lookup x (MAP (to_gen_heap_element conf) h1 ⧺ heap_expand state1.n) = SOME (DataElement (ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) xs)) l d) ∧
    (∀u ptr. MEM (Pointer ptr u) xs ⇒ isSomeDataElement (heap_lookup ptr heap)) ∧
    (∀ptr u. MEM (Pointer ptr u) (MAP (to_gen_heap_address conf) xs) ⇒ ptr ∈ FDOM f) ⇒
    heap_lookup x (h1 ⧺ heap_expand state1.n ⧺ state1.r1) = SOME (DataElement (ADDR_MAP (FAPPLY (new_f f conf heap)) xs) l d) -/
theorem heap_lookup_by_f_isSomeData_lemma {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (f : fmap Nat Nat) (l : Nat) (d : β) (h1 : List (heap_element α β)) (x : Nat) (xs : List (heap_address α)) (state1 : gc_state α β) (heap : List (heap_element α β)) (conf : gen_gc_partial_conf γ) :
    (heap_lookup x (APPEND (MAP (to_gen_heap_element conf) h1) (heap_expand (gc_state.n state1))) =
          some (heap_element.DataElement (ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) xs)) l d) ∧
        (∀ (u : α) (ptr : Nat),
            MEM (heap_address.Pointer ptr u) xs → isSomeDataElement (heap_lookup ptr heap)) ∧
          ∀ (ptr : Nat) (u : data_sort (heap_address α) α),
            MEM (heap_address.Pointer ptr u) (MAP (to_gen_heap_address conf) xs) → IN ptr (FDOM f)) →
      heap_lookup x (APPEND (APPEND h1 (heap_expand (gc_state.n state1))) (gc_state.r1 state1)) =
        some (heap_element.DataElement (ADDR_MAP (FAPPLY (new_f f conf heap)) xs) l d) := by
  hol4 ⟨h1 x xs state1 heap conf⟩ (Induct
  >- (rpt strip_tac
      \\ fs [MAP]
      \\ Cases_on (state1.n)
      \\ fs [heap_expand_def, heap_lookup_def])
  \\ rpt gen_tac
  \\ fs [MAP]
  \\ fs [heap_lookup_def]
  \\ reverse CASE_TAC
  \\ fs []
  >- (rpt strip_tac
      \\ fs [el_length_to_gen_heap_element]
      \\ first_x_assum match_mp_tac
      \\ fs [])
  \\ qpat_x_assum (∀ x, _) kall_tac
  \\ Cases_on h
  \\ fs [to_gen_heap_element_def]
  \\ rw_ []
  \\ ((pop_mp)
      \\ (pop_mp)
      \\ (pop_mp))
  \\ qspec_tac (l', left)
  \\ qspec_tac (xs, right)
  \\ Induct
  \\ fs []
  >- (Cases
      \\ fs [ADDR_MAP_def, MAP, to_gen_heap_address_def])
  \\ hol_have (∀ p, (p < conf.gen_start ∨ conf.refs_start ≤ p) → isSomeDataElement (heap_lookup p heap) → FAPPLY (new_f f conf heap) p = p) by_
       (rpt strip_tac
        \\ simp_ [new_f_def]
        \\ fs [FUNION_DEF, FUN_FMAP_DEF, f_old_ptrs_finite]
        \\ fs [f_old_ptrs_def])
  \\ hol_have (∀ p, conf.gen_start ≤ p → p < conf.refs_start → IN (p - conf.gen_start) (FDOM f) → FAPPLY (new_f f conf heap) p = conf.gen_start + FAPPLY f (p - conf.gen_start)) by_
       (rpt strip_tac
        \\ hol_have (IN p (IMAGE (HAdd.hAdd conf.gen_start) (FDOM f))) by_
             (fs []
              \\ qexists_tac (p - conf.gen_start)
              \\ fs [])
        \\ simp_ [new_f_def]
        \\ fs [FUNION_DEF, FUN_FMAP_DEF, f_old_ptrs_finite]
        \\ fs [f_old_ptrs_def])
  \\ Cases_on left
  >- (Cases_on h
      \\ fs [to_gen_heap_address_def, ADDR_MAP_def]
      \\ rpt CASE_TAC
      \\ fs [ADDR_MAP_def])
  \\ fs [MAP]
  \\ Cases_on h'
  \\ Cases_on h
  \\ fs [to_gen_heap_address_def]
  \\ rpt CASE_TAC
  \\ fs [ADDR_MAP_def]
  \\ rpt strip_tac
  >- (hol_have (FAPPLY (new_f f conf heap) n'' = n'') by_
        (first_x_assum match_mp_tac
         \\ fs []
         \\ first_x_assum (qspecl_then [a', n''] mp_tac)
         \\ fs [])
      \\ fs [])
  >- (first_x_assum match_mp_tac
      \\ fs []
      \\ rpt strip_tac
      \\ first_x_assum match_mp_tac
      \\ TRY (qexists_tac u)
      \\ fs [])
  >- (hol_have (FAPPLY (new_f f conf heap) n'' = n'') by_
        (first_x_assum match_mp_tac
         \\ fs []
         \\ first_x_assum (qspecl_then [a', n''] mp_tac)
         \\ fs [])
      \\ fs [])
  >- (first_x_assum match_mp_tac
      \\ fs []
      \\ rpt strip_tac
      \\ first_x_assum match_mp_tac
      \\ TRY (qexists_tac u)
      \\ fs [])
  >- (hol_have (FDOM f (n'' - conf.gen_start)) by_
        (first_x_assum match_mp_tac
         \\ qexists_tac (data_sort.Real a')
         \\ fs [])
      \\ hol_have (FAPPLY (new_f f conf heap) n'' = conf.gen_start + FAPPLY f (n'' - conf.gen_start)) by_
           (first_x_assum match_mp_tac
            \\ fs [])
      \\ fs []
      \\ decide_tac)
  >- (first_x_assum match_mp_tac
      \\ fs []
      \\ rpt strip_tac
      \\ first_x_assum match_mp_tac
      \\ TRY (qexists_tac u)
      \\ fs [])
  \\ first_x_assum match_mp_tac
  \\ fs []
  \\ rpt strip_tac
  \\ first_x_assum match_mp_tac
  \\ TRY (qexists_tac u)
  \\ fs [])

/- HOL4: ∀xs. LENGTH (ADDR_MAP f xs) = LENGTH xs -/
theorem LENGTH_ADDR_MAP {α : Type} [Nonempty α] (f : Nat → Nat) (xs : List (heap_address α)) :
    LENGTH (ADDR_MAP f xs) = LENGTH xs := by
  hol4 ⟨xs⟩ (Induct
  \\ fs [LENGTH, ADDR_MAP_def]
  \\ Cases
  \\ fs [LENGTH, ADDR_MAP_def])

/- HOL4: ∀h1 h2 n.
    LIST_REL (similar_data conf) h1 h2 ∧ heap_lookup n h1 = SOME (DataElement xs1 l d) ∧ ADDR_MAP (FAPPLY f) (refs_to_roots conf h1) = refs_to_roots conf h2 ⇒
    ∃xs2. heap_lookup n h2 = SOME (DataElement xs2 l d) ∧ ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) xs1) = MAP (to_gen_heap_address conf) xs2 -/
theorem heap_lookup_similar_data_IMP {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (xs1 : List (heap_address α)) (l : Nat) (d : β) (f : fmap Nat Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (n : Nat) :
    LIST_REL (similar_data conf) h1 h2 ∧
        heap_lookup n h1 = some (heap_element.DataElement xs1 l d) ∧
          ADDR_MAP (FAPPLY f) (refs_to_roots conf h1) = refs_to_roots conf h2 →
      ∃ xs2,
        heap_lookup n h2 = some (heap_element.DataElement xs2 l d) ∧
          ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) xs1) = MAP (to_gen_heap_address conf) xs2 := by
  hol4 ⟨h1 h2 n⟩ (Induct
  >- fs [heap_lookup_def]
  \\ fs [heap_lookup_def, PULL_EXISTS]
  \\ rpt gen_tac
  \\ Cases_on h2
  >- fs [LIST_REL_def]
  \\ Cases_on (n = 0)
  \\ fs []
  >- (strip_tac
      \\ rveq
      \\ Cases_on h'
      \\ fs [similar_data_def]
      \\ rveq
      \\ fs [refs_to_roots_def, ADDR_MAP_APPEND]
      \\ imp_res_tac LIST_REL_LENGTH
      \\ fs []
      \\ hol_have (∀ (a c b e : List (heap_address (data_sort (heap_address α) α))), LENGTH a = LENGTH c → a ++ b = c ++ e → a = c ∧ b = e) by_
           (Induct
            \\ Cases_on c
            \\ fs [LENGTH]
            \\ metis_tac [])
      \\ hol_have (LENGTH (ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) xs1)) = LENGTH (MAP (to_gen_heap_address conf) l')) by_ simp_ [LENGTH_ADDR_MAP, LENGTH]
      \\ simp_ [heap_lookup_def]
      \\ metis_tac [])
  \\ Cases_on h
  \\ Cases_on h'
  \\ fs [similar_data_def]
  \\ strip_tac
  \\ rveq
  \\ simp_ [heap_lookup_def]
  \\ fs [el_length_def]
  \\ first_x_assum match_mp_tac
  \\ fs []
  \\ fs [refs_to_roots_def, ADDR_MAP_APPEND]
  \\ imp_res_tac LIST_REL_LENGTH
  \\ fs []
  \\ hol_have (∀ (a c b e : List (heap_address (data_sort (heap_address α) α))), LENGTH a = LENGTH c → a ++ b = c ++ e → a = c ∧ b = e) by_
       (Induct
        \\ Cases_on c
        \\ fs [LENGTH]
        \\ metis_tac [])
  \\ hol_have (LENGTH (ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) l')) = LENGTH (MAP (to_gen_heap_address conf) l'')) by_ simp_ [LENGTH_ADDR_MAP, LENGTH]
  \\ metis_tac [])

/- HOL4: n ∈ FDOM (new_f f conf heap) ∧ (∀i. i ∈ FDOM f ⇒ isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) ∧ (n < conf.gen_start ∨ conf.refs_start ≤ n) ⇒
  (new_f f conf heap)⟨n⟩ = n -/
theorem new_f_old_parts {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (n : Nat) (f : fmap Nat Nat) (conf : gen_gc_partial_conf α) (heap : List (heap_element β γ)) :
    IN n (FDOM (new_f f conf heap)) ∧
        (∀ (i : Nat), IN i (FDOM f) → isSomeDataElement (heap_lookup (i + gen_gc_partial_conf.gen_start conf) heap)) ∧
          (n < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ n) →
      FAPPLY (new_f f conf heap) n = n := by
  hol4 ⟨⟩ (fs [new_f_FAPPLY])

/- HOL4: ∀xs state1 ys state2. gc_move_list conf state1 xs = (ys,state2) ⇒ LIST_REL (similar_ptr conf) xs ys -/
theorem gc_move_list_similar {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (state1 : gc_state α β) (ys : List (heap_address α)) (state2 : gc_state α β) :
    gc_move_list conf state1 xs = (ys, state2) → LIST_REL (similar_ptr conf) xs ys := by
  hol4 ⟨xs state1 ys state2⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ fs []
  \\ res_tac
  \\ fs []
  \\ Cases_on h
  \\ fs [gc_move_def]
  \\ every_case_tac
  \\ fs []
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ fs []
  \\ fs [similar_ptr_def])

/- HOL4: ∀heap_refs state refs' state' conf. gc_move_ref_list conf state heap_refs = (refs',state') ⇒ LIST_REL (similar_data conf) heap_refs refs' -/
theorem gc_move_ref_list_similar {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (heap_refs : List (heap_element α β)) (state : gc_state α γ) (refs' : List (heap_element α β)) (state' : gc_state α γ) (conf : gen_gc_partial_conf γ) :
    gc_move_ref_list conf state heap_refs = (refs', state') → LIST_REL (similar_data conf) heap_refs refs' := by
  hol4 ⟨heap_refs state refs' state' conf⟩ (Induct
  \\ fs [gc_move_ref_list_def]
  \\ Cases
  \\ fs [gc_move_ref_list_def, similar_data_def]
  \\ TRY (rw_ []
          \\ match_mp_tac EVERY2_refl
          \\ fs []
          \\ Cases
          \\ fs [similar_data_def]
          \\ rw_ []
          \\ match_mp_tac EVERY2_refl
          \\ fs []
          \\ Cases
          \\ fs [similar_ptr_def]
          \\ fail)
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ fs []
  \\ res_tac
  \\ fs []
  \\ fs [similar_data_def]
  \\ imp_res_tac gc_move_list_similar
  \\ fs []
  \\ gvs [similar_data_def])

/- HOL4: heap_ok heap conf.limit ∧ heap_gen_ok heap conf ⇒ gen_inv conf heap -/
theorem IMP_gen_inv {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (conf : gen_gc_partial_conf β) :
    heap_ok heap (gen_gc_partial_conf.limit conf) ∧ heap_gen_ok heap conf → gen_inv conf heap := by
  hol4 ⟨⟩ (fs [gen_inv_def, heap_gen_ok_def]
  \\ strip_tac
  \\ fs []
  \\ qpat_x_assum (some _ = _) (gsym assume_tac)
  \\ fs []
  \\ fs [EVERY_MEM]
  \\ rpt strip_tac
  >- (Cases_on e
      \\ fs [heap_element_is_ref_def]
      \\ res_tac)
  >- (Cases_on e
      \\ fs [heap_element_is_ref_def]
      \\ res_tac)
  >- (fs [heap_ok_def, FILTER_EQ_NIL]
      \\ fs [EVERY_MEM]
      \\ res_tac
      \\ fs [isForwardPointer_def])
  >- (fs [heap_ok_def, FILTER_EQ_NIL]
      \\ fs [EVERY_MEM]
      \\ res_tac
      \\ fs [isForwardPointer_def])
  \\ first_x_assum match_mp_tac
  \\ asm_exists_tac
  \\ fs []
  \\ asm_exists_tac
  \\ fs [])

/- HOL4: (a step of partial_gc_related) -/
theorem MEM_refs_to_roots {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (l : Nat) (d : β) (p : Nat) (u : α) (hs : List (heap_element α β)) :
    MEM (DataElement xs l d) hs ∧ MEM (Pointer p u) xs ∧ conf.gen_start ≤ p ∧ p < conf.refs_start →
      MEM (Pointer (p - conf.gen_start) (data_sort.Real u)) (refs_to_roots conf hs) := by
  hol4 ⟨hs⟩ (Induct
  \\ fs [refs_to_roots_def]
  \\ rpt gen_tac
  \\ strip_tac
  \\ rpt strip_tac
  \\ Cases_on h
  \\ fs [refs_to_roots_def, MEM_MAP]
  \\ disj1_tac
  \\ qexists_tac (heap_address.Pointer p u)
  \\ fs [to_gen_heap_address_def])

/- HOL4: (a step of partial_gc_related) -/
theorem partial_gc_similar {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (roots q : List (heap_address α)) (heap heap_old heap_current heap_refs : List (heap_element α β)) (r : gc_state α β) :
    partial_gc conf (roots, heap) = (q, r) ∧ heap_segment (conf.gen_start, conf.refs_start) heap = some (heap_old, heap_current, heap_refs) →
      LIST_REL (similar_data conf) heap_refs r.r1 := by
  hol4 ⟨⟩ (strip_tac
  \\ fs [partial_gc_def]
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ imp_res_tac gc_move_data_r1
  \\ fs []
  \\ imp_res_tac gc_move_ref_list_similar
  \\ rveq
  \\ fs [gc_move_data_with_refs', gc_move_data_r1])

/- HOL4: (a step of partial_gc_related) -/
theorem ADDR_MAP_new_f {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (f : fmap Nat Nat) (heap : List (heap_element α β)) :
    (∀ i, IN i (FDOM f) → isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) →
      ∀ (ys zs : List (heap_address α)), (∀ ptr u, MEM (Pointer ptr u) ys → ptr ∈ FDOM (new_f f conf heap)) ∧
          ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) ys) = MAP (to_gen_heap_address conf) zs →
        ADDR_MAP (FAPPLY (new_f f conf heap)) ys = zs := by
  hol4 ⟨⟩ (strip_tac
  \\ Induct
  >- (rpt gen_tac
      \\ Cases_on zs
      \\ fs [ADDR_MAP_def])
  \\ rpt gen_tac
  \\ Cases_on zs
  >- (Cases_on h
      \\ fs [to_gen_heap_address_def, ADDR_MAP_def])
  \\ reverse (Cases_on h)
  >- (Cases_on h'
      >- (Cases_on (n < conf.gen_start)
          \\ Cases_on (conf.refs_start ≤ n)
          \\ fs [to_gen_heap_address_def, ADDR_MAP_def])
      \\ fs [to_gen_heap_address_def, ADDR_MAP_def]
      \\ strip_tac
      \\ first_x_assum match_mp_tac
      \\ fs [])
  \\ reverse (Cases_on h')
  >- (Cases_on (n < conf.gen_start)
      \\ Cases_on (conf.refs_start ≤ n)
      \\ fs [to_gen_heap_address_def, ADDR_MAP_def])
  \\ fs [to_gen_heap_address_def, ADDR_MAP_def]
  \\ strip_tac
  \\ hol_have (n ∈ FDOM (new_f f conf heap)) by_
       (first_x_assum (qspecl_then [n, a] mp_tac)
        \\ fs [])
  \\ hol_have (FAPPLY (new_f f conf heap) n = if n < conf.gen_start ∨ conf.refs_start ≤ n then n else conf.gen_start + FAPPLY f (n - conf.gen_start)) by_
       (match_mp_tac new_f_FAPPLY
        \\ fs [])
  \\ Cases_on (n < conf.gen_start)
  \\ Cases_on (conf.refs_start ≤ n)
  \\ fs [ADDR_MAP_def]
  \\ Cases_on (n' < conf.gen_start)
  \\ Cases_on (conf.refs_start ≤ n')
  \\ fs [ADDR_MAP_def]
  \\ rveq
  \\ fs []
  \\ first_x_assum match_mp_tac
  \\ fs [])

/- HOL4: (the last part of partial_gc_related) -/
theorem partial_gc_related_REL {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (roots q : List (heap_address α)) (heap heap_old heap_current heap_refs : List (heap_element α β)) (r : gc_state α β) (f : fmap Nat Nat)
    (gen_roots : List (heap_address (data_sort (heap_address α) α))) (gen_heap : List (heap_element (data_sort (heap_address α) α) β)) :
    partial_gc conf (roots, heap) = (q, r) ∧ roots_ok roots heap ∧ heap_ok heap conf.limit ∧ heap_gen_ok heap conf ∧ conf.gen_start ≤ conf.refs_start ∧ conf.refs_start ≤ conf.limit ∧
      heap_segment (conf.gen_start, conf.refs_start) heap = some (heap_old, heap_current, heap_refs) ∧
      EVERY (fun e => ¬heap_element_is_ref conf e) heap_old ∧ EVERY (fun e => ¬heap_element_is_ref conf e) heap_current ∧ EVERY isDataElement heap_refs ∧ EVERY isDataElement heap_old ∧
      (∀ xs l d ptr u, DataElement xs l d ∈ heap_old ∧ Pointer ptr u ∈ xs → ptr < conf.gen_start ∨ conf.refs_start ≤ ptr) ∧
      r.ok ∧ r.h2 = [] ∧ r.old = heap_old ∧ heap_length r.r1 = heap_length heap - conf.refs_start ∧ LENGTH roots = LENGTH q ∧
      (∀ ptr, isSomeDataElement (heap_lookup ptr heap_refs) → isSomeDataElement (heap_lookup ptr r.r1)) ∧
      heap_old ++ heap_current ++ heap_refs = heap ∧ heap_length heap_old = conf.gen_start ∧ heap_length (heap_old ++ heap_current) = conf.refs_start ∧
      heap_length heap_refs = heap_length heap - conf.refs_start ∧ heap_length (heap_old ++ r.h1 ++ heap_expand r.n) = conf.refs_start ∧
      (∀ ptr, ptr < conf.gen_start ∨ conf.refs_start ≤ ptr → isSomeDataElement (heap_lookup ptr heap) → isSomeDataElement (heap_lookup ptr (heap_old ++ r.h1 ++ heap_expand r.n ++ r.r1))) ∧
      (∀ ptr, conf.gen_start ≤ ptr → ptr < conf.refs_start → isSomeDataElement (heap_lookup (ptr - conf.gen_start) (r.h1 ++ heap_expand r.n)) →
        isSomeDataElement (heap_lookup ptr (heap_old ++ r.h1 ++ heap_expand r.n ++ r.r1))) ∧
      to_gen_roots conf roots ++ refs_to_roots conf heap_refs = gen_roots ∧ MAP (to_gen_heap_element conf) heap_current = gen_heap ∧
      heap_ok gen_heap (to_gen_conf conf).limit ∧ roots_ok gen_roots gen_heap ∧
      gc_related f gen_heap ((to_gen_state conf r).h1 ++ heap_expand (to_gen_state conf r).n ++ (to_gen_state conf r).r1) ∧
      (∀ ptr u, MEM (Pointer ptr u) gen_roots → IN ptr (FDOM f)) ∧
      to_gen_roots conf q = ADDR_MAP (FAPPLY f) (to_gen_roots conf roots) ∧ refs_to_roots conf r.r1 = ADDR_MAP (FAPPLY f) (refs_to_roots conf heap_refs) ∧
      (∀ i, IN i (FDOM f) → isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) →
    gc_related (new_f f conf heap) heap (heap_old ++ r.h1 ++ heap_expand r.n ++ r.r1) := by
  hol4 ⟨⟩ (strip_tac
  \\ fs [gc_related_def]
  \\ conj_tac
  >- (fs [INJ_DEF]
      \\ conj_tac
      >- (rw_ []
          \\ mp_tac_spec new_f_FDOM [f, conf, r.old ++ heap_current ++ heap_refs, x] mp_tac
          \\ impl_tac
          >- (rpt strip_tac
              \\ res_tac)
          \\ mp_tac_spec new_f_FAPPLY [x, f, conf, r.old ++ heap_current ++ heap_refs] mp_tac
          \\ impl_tac
          >- (conj_tac
              >- (fs [])
              \\ rpt strip_tac
              \\ res_tac)
          \\ rpt strip_tac
          \\ Cases_on (x < conf.gen_start ∨ conf.refs_start ≤ x)
          \\ fs []
          \\ hol_have (x - conf.gen_start = x') by_ (decide_tac)
          \\ fs [to_gen_state_def]
          \\ hol_have (isSomeDataElement (heap_lookup (FAPPLY f x') (to_gen_heap_list conf r.h1 ++ heap_expand r.n))) by_ (res_tac)
          \\ drule isSomeData_to_gen_heap_IMP_isSomeData
          \\ strip_tac
          \\ hol_have (FAPPLY f x' < heap_length (r.h1 ++ heap_expand r.n)) by_
               (fs [isSomeDataElement_def]
                \\ imp_res_tac gc_shared.heap_lookup_LESS)
          \\ qpat_x_assum (∀ ptr, conf.gen_start ≤ ptr → _) match_mp_tac
          \\ qpat_x_assum (heap_length (r.old ++ r.h1 ++ heap_expand r.n) = _) mp_tac
          \\ qpat_x_assum (FAPPLY f x' < _) mp_tac
          \\ qpat_x_assum (heap_length r.old = _) mp_tac
          \\ rewrite_tac [gc_shared.heap_length_APPEND]
          \\ decide_tac)
      \\ rw_ []
      \\ hol_have (∀ z, FDOM f z → conf.gen_start + FAPPLY f z < conf.refs_start) by_
           (rpt strip_tac
            \\ fs [to_gen_state_def]
            \\ hol_have (isSomeDataElement (heap_lookup (FAPPLY f z) (to_gen_heap_list conf r.h1 ++ heap_expand r.n))) by_ (res_tac)
            \\ drule isSomeData_to_gen_heap_IMP_isSomeData
            \\ strip_tac
            \\ hol_have (FAPPLY f z < heap_length (r.h1 ++ heap_expand r.n)) by_
                 (fs [isSomeDataElement_def]
                  \\ imp_res_tac gc_shared.heap_lookup_LESS)
            \\ qpat_x_assum (heap_length (r.old ++ r.h1 ++ heap_expand r.n) = _) mp_tac
            \\ qpat_x_assum (FAPPLY f z < _) mp_tac
            \\ qpat_x_assum (heap_length r.old = _) mp_tac
            \\ rewrite_tac [gc_shared.heap_length_APPEND]
            \\ decide_tac)
      \\ mp_tac_spec new_f_FDOM [f, conf, r.old ++ heap_current ++ heap_refs, x] mp_tac
      \\ impl_tac
      >- (rpt strip_tac
          \\ res_tac)
      \\ mp_tac_spec new_f_FDOM [f, conf, r.old ++ heap_current ++ heap_refs, y] mp_tac
      \\ impl_tac
      >- (rpt strip_tac
          \\ res_tac)
      \\ mp_tac_spec new_f_FAPPLY [x, f, conf, r.old ++ heap_current ++ heap_refs] mp_tac
      \\ impl_tac
      >- (conj_tac
          >- (fs [])
          \\ rpt strip_tac
          \\ res_tac)
      \\ mp_tac_spec new_f_FAPPLY [y, f, conf, r.old ++ heap_current ++ heap_refs] mp_tac
      \\ impl_tac
      >- (conj_tac
          >- (fs [])
          \\ rpt strip_tac
          \\ res_tac)
      \\ rpt strip_tac
      \\ Cases_on (x < conf.gen_start ∨ conf.refs_start ≤ x)
      \\ Cases_on (y < conf.gen_start ∨ conf.refs_start ≤ y)
      \\ fs []
      \\ gvs []
      \\ res_tac
      \\ decide_tac)
  \\ conj_tac
  >- (rw_ [new_f_FDOM]
      \\ hol_have (FDOM (new_f f conf (r.old ++ heap_current ++ heap_refs)) i) by_ (fs [])
      \\ mp_tac_spec new_f_FDOM [f, conf, r.old ++ heap_current ++ heap_refs, i] mp_tac
      \\ impl_tac
      >- (rpt strip_tac
          \\ res_tac)
      \\ strip_tac
      \\ Cases_on (i < conf.gen_start ∨ conf.refs_start ≤ i)
      \\ fs []
      \\ metis_tac [ADD_COMM])
  \\ rpt gen_tac
  \\ Cases_on (i < conf.gen_start)
  >- (strip_tac
      \\ strip_tac
      \\ qpat_x_assum (INJ _ _ _) kall_tac
      \\ qpat_x_assum (∀ (i : Nat) xs l d, _) kall_tac
      \\ qpat_x_assum (∀ ptr, conf.gen_start ≤ ptr → _) kall_tac
      \\ hol_have (gen_inv conf heap) by_
           (match_mp_tac IMP_gen_inv
            \\ fs [])
      \\ hol_have (MEM (heap_element.DataElement xs l d) heap_old) by_
           (mp_tac_spec MEM_heap_old [heap, heap_old, heap_current, heap_refs, conf.gen_start, conf.refs_start, i, heap_element.DataElement xs l d] mp_tac
            \\ fs [])
      \\ hol_have (∀ (ptr : Nat) (u : α), MEM (heap_address.Pointer ptr u) xs → IN ptr (FDOM (new_f f conf heap)) ∧ FAPPLY (new_f f conf heap) ptr = ptr) by_
           (rpt gen_tac
            \\ strip_tac
            \\ hol_have (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr) by_
                 (first_x_assum (qspecl_then [xs, l, d, ptr, u] mp_tac)
                  \\ fs [])
            \\ hol_have (MEM (heap_element.DataElement xs l d) heap) by_ (imp_res_tac gc_shared.heap_lookup_IMP_MEM)
            \\ hol_have (isSomeDataElement (heap_lookup ptr heap)) by_
                 (qpat_x_assum (heap_ok heap _) mp_tac
                  \\ simp_ [heap_ok_def]
                  \\ strip_tac
                  \\ res_tac)
            \\ hol_have (IN ptr (FDOM (new_f f conf heap))) by_
                 (mp_tac_spec new_f_FDOM [f, conf, heap, ptr] mp_tac
                  \\ impl_tac
                  >- fs []
                  \\ fs [])
            \\ mp_tac_spec new_f_FAPPLY [ptr, f, conf, heap] mp_tac
            \\ impl_tac
            >- fs []
            \\ fs [])
      \\ mp_tac_spec new_f_FAPPLY [i, f, conf, heap] mp_tac
      \\ impl_tac
      >- fs []
      \\ fs []
      \\ strip_tac
      \\ conj_tac
      >- (hol_have (xs = ADDR_MAP (FAPPLY (new_f f conf heap)) xs) by_
            (match_mp_tac ADDR_MAP_ID
             \\ rpt strip_tac
             \\ res_tac
             \\ fs [])
          \\ qpat_x_assum (xs = _) (gsym assume_tac)
          \\ fs []
          \\ mp_tac_spec heap_lookup_old_IMP [conf, roots, heap, q, r, xs, l, d, i, r.h1 ++ heap_expand r.n ++ r.r1] mp_tac
          \\ impl_tac
          >- fs []
          \\ rewrite_tac [HOL.APPEND.eq_def, List.append_assoc]
          \\ fs [])
      \\ rpt strip_tac
      \\ res_tac
      \\ fs [])
  \\ Cases_on (conf.refs_start ≤ i)
  >- (strip_tac
      \\ strip_tac
      \\ qpat_x_assum (INJ _ _ _) kall_tac
      \\ qpat_x_assum (∀ (i : Nat) (xs : List (heap_address (data_sort (heap_address α) α))) (l : Nat) (d : β), _) kall_tac
      \\ qpat_x_assum (∀ (i : Nat), i ∈ FDOM f → isSomeDataElement (heap_lookup i gen_heap)) kall_tac
      \\ qpat_x_assum (heap_ok gen_heap _) kall_tac
      \\ qpat_x_assum (roots_ok gen_roots gen_heap) kall_tac
      \\ qpat_x_assum (roots_ok roots heap) kall_tac
      \\ qpat_x_assum (heap_gen_ok heap conf) kall_tac
      \\ qpat_x_assum (EVERY _ heap_old) kall_tac
      \\ qpat_x_assum (EVERY _ heap_current) kall_tac
      \\ qpat_x_assum (EVERY _ heap_refs) kall_tac
      \\ qpat_x_assum (EVERY _ heap_old) kall_tac
      \\ qpat_x_assum (∀ (xs : List (heap_address α)) (l : Nat) (d : β) (ptr : Nat) (u : α), DataElement xs l d ∈ heap_old ∧ _ → _) kall_tac
      \\ qpat_x_assum (∀ (ptr : Nat), isSomeDataElement (heap_lookup ptr heap_refs) → _) kall_tac
      \\ qpat_x_assum (∀ (ptr : Nat), ptr < conf.gen_start ∨ conf.refs_start ≤ ptr → _) kall_tac
      \\ qpat_x_assum (∀ (ptr : Nat), conf.gen_start ≤ ptr → _) kall_tac
      \\ qpat_x_assum (to_gen_roots conf q = _) kall_tac
      \\ hol_have (heap_lookup (i - conf.refs_start) heap_refs = some (DataElement xs l d)) by_
           (hol_have (heap_lookup i (heap_old ++ heap_current ++ heap_refs) = some (DataElement xs l d)) by_ (fs [])
            \\ pop_mp
            \\ once_rewrite_tac [heap_lookup_APPEND]
            \\ simp_ [])
      \\ mp_tac_spec partial_gc_similar [conf, roots, q, heap, heap_old, heap_current, heap_refs, r] mp_tac
      \\ impl_tac
      >- fs []
      \\ strip_tac
      \\ mp_tac_spec heap_lookup_similar_data_IMP [conf, xs, l, d, f, heap_refs, r.r1, i - conf.refs_start] mp_tac
      \\ impl_tac
      >- fs []
      \\ strip_tac
      \\ hol_have (FAPPLY (new_f f conf heap) i = i) by_
           (match_mp_tac new_f_old_parts
            \\ fs [])
      \\ hol_have (∀ (ptr : Nat) (u : α), Pointer ptr u ∈ xs → ptr ∈ FDOM (new_f f conf heap)) by_
           (rpt strip_tac
            \\ mp_tac_spec new_f_FDOM [f, conf, heap, ptr] mp_tac
            \\ impl_tac
            >- fs []
            \\ strip_tac
            \\ Cases_on (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr)
            \\ fs [IN_DEF]
            >- (qpat_x_assum (heap_ok heap conf.limit) mp_tac
                \\ simp_ [heap_ok_def]
                \\ strip_tac
                \\ imp_res_tac heap_lookup_IMP_MEM
                \\ res_tac
                \\ fs [IN_DEF])
            \\ hol_have (FDOM f (ptr - conf.gen_start)) by_
                 (qpat_x_assum (∀ (ptr : Nat) (u : data_sort (heap_address α) α), _) match_mp_tac
                  \\ qexists_tac (data_sort.Real u)
                  \\ imp_res_tac heap_lookup_IMP_MEM
                  \\ mp_tac_spec MEM_refs_to_roots [conf, xs, l, d, ptr, u, heap_refs] mp_tac
                  \\ fs [])
            \\ hol_have (∃ x, ptr = conf.gen_start + x ∧ FDOM f x) by_
                 (qexists_tac (ptr - conf.gen_start)
                  \\ fs [])
            \\ fs [IN_DEF]
            \\ metis_tac [])
      \\ once_rewrite_tac [heap_lookup_APPEND]
      \\ fs []
      \\ hol_have (ADDR_MAP (FAPPLY (new_f f conf heap)) xs = xs2) by_
           (match_mp_tac ADDR_MAP_new_f
            \\ fs [])
      \\ fs [])
  \\ strip_tac
  \\ strip_tac
  \\ qpat_x_assum (INJ _ _ _) kall_tac
  \\ qpat_x_assum (∀ ptr u, MEM _ gen_roots → _) kall_tac
  \\ qpat_x_assum (∀ ptr, conf.gen_start ≤ ptr → _) kall_tac
  \\ mp_tac_spec new_f_FAPPLY [i, f, conf, heap] mp_tac
  \\ impl_tac
  >- fs []
  \\ mp_tac_spec new_f_FDOM [f, conf, heap, i] mp_tac
  \\ impl_tac
  >- fs []
  \\ fs [IN_DEF]
  \\ strip_tac
  \\ strip_tac
  \\ hol_have (∃ x, i = conf.gen_start + x ∧ IN x (FDOM f)) by_
       (qpat_x_assum (_ ↔ _) mp_tac
        \\ fs [IN_DEF, Membership.mem])
  \\ fs []
  \\ rveq
  \\ hol_have (isSomeDataElement (heap_lookup x gen_heap)) by_
       (first_x_assum match_mp_tac
        \\ fs [])
  \\ hol_have (x < heap_length heap_current) by_
       (mp_tac_spec heap_lookup_GT_FALSE [heap_current, x] mp_tac
        \\ qpat_x_assum (MAP _ heap_current = gen_heap) (gsym assume_tac)
        \\ fs [heap_lookup_to_gen_heap_element])
  \\ hol_have (heap_lookup x heap_current = some (heap_element.DataElement xs l d)) by_
       (hol_have (heap_lookup (conf.gen_start + x) (heap_old ++ heap_current ++ heap_refs) = some (heap_element.DataElement xs l d)) by_ (fs [])
        \\ pop_assum mp_tac
        \\ once_rewrite_tac [heap_lookup_APPEND]
        \\ once_rewrite_tac [heap_lookup_APPEND]
        \\ fs [heap_length_APPEND])
  \\ hol_have (∀ (hs : List (heap_element α β)) (n : Nat), heap_lookup n hs = some (heap_element.DataElement xs l d) → heap_lookup n (MAP (to_gen_heap_element conf) hs) = some (heap_element.DataElement (MAP (to_gen_heap_address conf) xs) l d)) by_
       (Induct
        >- fs [heap_lookup_def]
        \\ rpt gen_tac
        \\ fs [MAP, heap_lookup_def, el_length_to_gen_heap_element]
        \\ Cases_on (n = 0)
        >- (fs []
            \\ strip_tac
            \\ fs [to_gen_heap_element_def])
        \\ fs [])
  \\ hol_have (heap_lookup x (MAP (to_gen_heap_element conf) heap_current) = some (heap_element.DataElement (MAP (to_gen_heap_address conf) xs) l d)) by_
       (first_x_assum match_mp_tac
        \\ fs [])
  \\ qpat_x_assum (∀ (i : Nat) xs l d, _) (qspecl_then [x, MAP (to_gen_heap_address conf) xs, l, d] mp_tac)
  \\ impl_tac
  >- (qpat_x_assum (MAP _ heap_current = gen_heap) (gsym assume_tac)
      \\ fs [])
  \\ hol_have ((to_gen_state conf r).h1 = MAP (to_gen_heap_element conf) r.h1 ∧ (to_gen_state conf r).n = r.n ∧ (to_gen_state conf r).r1 = []) by_ (fs [to_gen_state_def, to_gen_heap_list_def, empty_state_def])
  \\ fs []
  \\ strip_tac
  \\ hol_have (∀ (u : α) (ptr : Nat), MEM (heap_address.Pointer ptr u) xs → isSomeDataElement (heap_lookup ptr heap)) by_
       (rpt strip_tac
        \\ hol_have (MEM (heap_element.DataElement xs l d) heap) by_ (imp_res_tac gc_shared.heap_lookup_IMP_MEM)
        \\ qpat_x_assum (heap_ok heap _) mp_tac
        \\ simp_ [heap_ok_def]
        \\ strip_tac
        \\ res_tac)
  \\ conj_tac
  >- (mp_tac_spec heap_lookup_by_f_isSomeData_lemma [f, l, d, r.h1, FAPPLY f x, xs, r, heap, conf] mp_tac
      \\ impl_tac
      >- (fs [MEM_MAP]
          \\ rpt strip_tac
          \\ first_x_assum match_mp_tac
          \\ asm_exists_tac
          \\ fs [])
      \\ rewrite_tac [HOL.APPEND.eq_def]
      \\ strip_tac
      \\ hol_have (heap_lookup (conf.gen_start + FAPPLY f x) (heap_old ++ r.h1 ++ heap_expand r.n ++ r.r1) = heap_lookup (FAPPLY f x) (r.h1 ++ heap_expand r.n ++ r.r1)) by_
           (rewrite_tac [List.append_assoc]
            \\ once_rewrite_tac [heap_lookup_APPEND]
            \\ fs [])
      \\ fs [])
  \\ rpt strip_tac
  \\ mp_tac_spec new_f_FDOM [f, conf, heap, ptr] mp_tac
  \\ impl_tac
  >- fs []
  \\ fs []
  \\ strip_tac
  \\ Cases_on (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr)
  >- (res_tac
      \\ fs [])
  \\ hol_have (IN (ptr - conf.gen_start) (FDOM f)) by_
       (first_x_assum match_mp_tac
        \\ qexists_tac (data_sort.Real u)
        \\ qexists_tac (heap_address.Pointer ptr u)
        \\ hol_have (¬ptr < conf.gen_start ∧ ¬conf.refs_start ≤ ptr) by_ (fs [])
        \\ fs [to_gen_heap_address_def])
  \\ qpat_x_assum (_ ↔ _) mp_tac
  \\ fs [IN_DEF, Membership.mem]
  \\ strip_tac
  \\ qexists_tac (ptr - conf.gen_start)
  \\ fs [])

/- HOL4: roots_ok roots heap ∧ heap_ok heap conf.limit ∧ heap_gen_ok heap conf ⇒
  ∃state f.
    partial_gc conf (roots,heap) = (ADDR_MAP (FAPPLY f) roots,state) ∧
    (∀ptr u. MEM (Pointer ptr u) roots ⇒ ptr ∈ FDOM f) ∧
    heap_ok (state.old ++ state.h1 ++ heap_expand state.n ++ state.r1) conf.limit ∧
    gc_related f heap (state.old ++ state.h1 ++ heap_expand state.n ++ state.r1) ∧ state.ok -/
theorem partial_gc_related {α β : Type} [Nonempty α] [Nonempty β] (roots : List (heap_address α)) (heap : List (heap_element α β)) (conf : gen_gc_partial_conf β) :
    roots_ok roots heap ∧ heap_ok heap (gen_gc_partial_conf.limit conf) ∧ heap_gen_ok heap conf →
      ∃ state f,
        partial_gc conf (roots, heap) = (ADDR_MAP (FAPPLY f) roots, state) ∧
          (∀ (ptr : Nat) (u : α), MEM (heap_address.Pointer ptr u) roots → IN ptr (FDOM f)) ∧
            heap_ok
                (APPEND (APPEND (APPEND (gc_state.old state) (gc_state.h1 state)) (heap_expand (gc_state.n state)))
                  (gc_state.r1 state))
                (gen_gc_partial_conf.limit conf) ∧
              gc_related f heap
                  (APPEND (APPEND (APPEND (gc_state.old state) (gc_state.h1 state)) (heap_expand (gc_state.n state)))
                    (gc_state.r1 state)) ∧
                gc_state.ok state := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ hol_have (gen_inv conf heap) by_
       (match_mp_tac IMP_gen_inv
        \\ fs [])
  \\ fs [gen_inv_def]
  \\ Cases_on (partial_gc conf (roots, heap))
  \\ fs []
  \\ mp_tac_spec heap_ok_simulation [heap, heap_old, heap_current, heap_refs, conf] mp_tac
  \\ fs []
  \\ strip_tac
  \\ mp_tac_spec roots_ok_simulation [roots, heap, heap_old, heap_current, heap_refs, conf] mp_tac
  \\ fs []
  \\ strip_tac
  \\ Cases_on (gen_gc (to_gen_conf conf) (APPEND (to_gen_roots conf roots) (refs_to_roots conf heap_refs), to_gen_heap_list conf heap_current))
  \\ mp_tac_spec partial_gc_simulation [conf, roots, heap, q, r, heap_old, heap_current, heap_refs, q', r'] mp_tac
  \\ fs []
  \\ impl_tac
  >- (mp_tac_spec gen_gc.gen_gc_ok [to_gen_conf conf, APPEND (to_gen_roots conf roots) (refs_to_roots conf heap_refs), to_gen_heap_list conf heap_current] mp_tac
      \\ fs [to_gen_heap_list_def])
  \\ strip_tac
  \\ mp_tac_spec partial_gc_IMP [conf, roots, heap, q, r, heap_old, heap_current, heap_refs] mp_tac
  \\ fs []
  \\ strip_tac
  \\ mp_tac_spec gc_shared.heap_segment_IMP [heap, conf.gen_start, conf.refs_start, heap_old, heap_current, heap_refs] mp_tac
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ hol_have (heap_length (APPEND (APPEND r.old r.h1) (heap_expand r.n)) = conf.refs_start) by_
       (fs [sim_inv_def, heap_length_APPEND, heap_length_heap_expand]
        \\ rfs [])
  \\ hol_have (∀ ptr, (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr) → isSomeDataElement (heap_lookup ptr heap) → isSomeDataElement (heap_lookup ptr (APPEND (APPEND (APPEND r.old r.h1) (heap_expand r.n)) r.r1))) by_
       (rpt gen_tac
        \\ strip_tac
        \\ Cases_on (ptr < conf.gen_start)
        >- (strip_tac
            \\ hol_have (heap_lookup ptr heap = heap_lookup ptr heap_old) by_
                 (qsuff_tac (heap_lookup ptr (APPEND (APPEND heap_old heap_current) heap_refs) = heap_lookup ptr heap_old)
                  >- fs []
                  \\ rewrite_tac [GSYM APPEND_ASSOC]
                  \\ once_rewrite_tac [heap_lookup_APPEND]
                  \\ fs [])
            \\ rewrite_tac [GSYM APPEND_ASSOC]
            \\ once_rewrite_tac [heap_lookup_APPEND]
            \\ fs [])
        \\ hol_have (heap_lookup ptr heap = heap_lookup (ptr - conf.refs_start) heap_refs) by_
             (qsuff_tac (heap_lookup ptr (APPEND (APPEND heap_old heap_current) heap_refs) = heap_lookup (ptr - conf.refs_start) heap_refs)
              >- fs []
              \\ once_rewrite_tac [heap_lookup_APPEND]
              \\ fs []
              \\ CASE_TAC
              >- decide_tac
              \\ fs [])
        \\ once_rewrite_tac [heap_lookup_APPEND]
        \\ fs []
        \\ CASE_TAC
        >- decide_tac
        \\ fs [])
  \\ hol_have (∀ xs l d ptr u, (MEM (DataElement xs l d) r.h1 ∨ MEM (DataElement xs l d) r.r1) ∧ MEM (Pointer ptr u) xs ∧ (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr) → isSomeDataElement (heap_lookup ptr (APPEND (APPEND (APPEND r.old r.h1) (heap_expand r.n)) r.r1))) by_
       (rpt strip_tac
        \\ hol_have (has_old_ptr conf (APPEND (APPEND heap_old heap_current) heap_refs) ptr) by_
             (fs [sim_inv_def, SUBSET_DEF, IN_DEF]
              \\ first_x_assum match_mp_tac
              \\ fs [has_old_ptr_def, IN_DEF]
              \\ metis_tac [])
        \\ pop_assum mp_tac
        \\ fs [has_old_ptr_def]
        \\ strip_tac
        \\ qpat_x_assum (∀ ptr, _ → isSomeDataElement (heap_lookup ptr heap) → _) match_mp_tac
        \\ fs []
        \\ qpat_x_assum (heap_ok _ conf.limit) mp_tac
        \\ simp_ [heap_ok_def]
        \\ strip_tac
        \\ first_x_assum match_mp_tac
        \\ metis_tac [])
  \\ hol_have (∀ ptr, conf.gen_start ≤ ptr → ptr < conf.refs_start → isSomeDataElement (heap_lookup (ptr - conf.gen_start) (APPEND r.h1 (heap_expand r.n))) → isSomeDataElement (heap_lookup ptr (APPEND (APPEND (APPEND r.old r.h1) (heap_expand r.n)) r.r1))) by_
       (rpt strip_tac
        \\ hol_have (conf.gen_start + heap_length (APPEND r.h1 (heap_expand r.n)) = conf.refs_start) by_
             (fs [heap_length_APPEND]
              \\ decide_tac)
        \\ rewrite_tac [GSYM APPEND_ASSOC]
        \\ once_rewrite_tac [heap_lookup_APPEND]
        \\ CASE_TAC
        >- (fs []
            \\ decide_tac)
        \\ fs []
        \\ rewrite_tac [APPEND_ASSOC]
        \\ once_rewrite_tac [heap_lookup_APPEND]
        \\ CASE_TAC
        >- fs []
        \\ decide_tac)
  \\ qabbrev_tac gen_roots = (APPEND (to_gen_roots conf roots) (refs_to_roots conf heap_refs))
  \\ qabbrev_tac gen_heap = (MAP (to_gen_heap_element conf) heap_current)
  \\ fs [to_gen_heap_list_def]
  \\ mp_tac_spec gen_gc.gen_gc_related [to_gen_conf conf, gen_roots, gen_heap] mp_tac
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ rveq
  \\ hol_have (∀ ptr u, MEM (Pointer ptr u) gen_roots → IN ptr (FDOM f)) by_
       (rpt strip_tac
        \\ fs [reachable_addresses_def, IN_DEF]
        \\ qexists_tac u
        \\ qexists_tac ptr
        \\ fs [RTC_REFL])
  \\ qexists_tac (new_f f conf heap)
  \\ hol_have (to_gen_roots conf q = ADDR_MAP (FAPPLY f) (to_gen_roots conf roots) ∧ refs_to_roots conf r.r1 = ADDR_MAP (FAPPLY f) (refs_to_roots conf heap_refs)) by_
       (match_mp_tac APPEND_LENGTH_IMP
        \\ qpat_x_assum (to_gen_roots conf q ++ _ = _) mp_tac
        \\ unabbrev gen_roots
        \\ fs [LENGTH_ADDR_MAP, to_gen_roots_def, ADDR_MAP_APPEND])
  \\ hol_have (∀ i, IN i (FDOM f) → isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) by_
       (rpt strip_tac
        \\ hol_have (isSomeDataElement (heap_lookup i gen_heap)) by_
             (fs [gc_related_def]
              \\ res_tac)
        \\ qsuff_tac (isSomeDataElement (heap_lookup (i + conf.gen_start) (APPEND (APPEND heap_old heap_current) heap_refs)))
        >- fs []
        \\ rewrite_tac [GSYM APPEND_ASSOC]
        \\ once_rewrite_tac [heap_lookup_APPEND]
        \\ CASE_TAC
        >- decide_tac
        \\ fs []
        \\ once_rewrite_tac [heap_lookup_APPEND]
        \\ qpat_x_assum (isSomeDataElement (heap_lookup i _)) mp_tac
        \\ TRY (unabbrev gen_heap)
        \\ Cases_on (i < heap_length heap_current)
        \\ fs [heap_lookup_to_gen_heap_element, heap_lookup_GT_FALSE])
  \\ conj_tac
  >- (hol_have (heap_lookup 0 (APPEND (APPEND [DataElement q 0 (ARB : β)] (heap_expand r.n)) r.r1) = some (DataElement (ADDR_MAP (FAPPLY (new_f f conf heap)) roots) 0 ARB)) by_
        (match_mp_tac heap_lookup_by_f_isSomeData_lemma
         \\ qpat_x_assum (to_gen_roots conf q = _) mp_tac
         \\ fs [heap_lookup_def, to_gen_heap_element_def, to_gen_roots_def]
         \\ strip_tac
         \\ conj_tac
         >- (fs [roots_ok_def]
             \\ metis_tac [])
         \\ rpt strip_tac
         \\ qpat_x_assum (∀ ptr u, MEM (Pointer ptr u) gen_roots → _) match_mp_tac
         \\ qexists_tac u
         \\ unabbrev gen_roots
         \\ fs [to_gen_roots_def, MEM_APPEND, MEM_MAP]
         \\ disj1_tac
         \\ metis_tac [])
      \\ fs [heap_lookup_def])
  \\ conj_tac
  >- (rpt strip_tac
      \\ mp_tac_spec new_f_FDOM [f, conf, heap, ptr] mp_tac
      \\ fs []
      \\ strip_tac
      \\ CASE_TAC
      >- (fs [roots_ok_def]
          \\ res_tac)
      \\ qexists_tac (ptr - conf.gen_start)
      \\ conj_tac
      >- (fs []
          \\ decide_tac)
      \\ first_x_assum match_mp_tac
      \\ qexists_tac (data_sort.Real u)
      \\ unabbrev gen_roots
      \\ fs [to_gen_roots_def, MEM_APPEND, MEM_MAP]
      \\ disj1_tac
      \\ qexists_tac (Pointer ptr u)
      \\ fs [to_gen_heap_address_def])
  \\ hol_have (heap_ok (APPEND (APPEND (APPEND heap_old r.h1) (heap_expand r.n)) r.r1) conf.limit) by_
       (mp_tac_spec gen_gc.gen_gc_ok [to_gen_conf conf, gen_roots, gen_heap] mp_tac
        \\ fs []
        \\ strip_tac
        \\ pop_assum mp_tac
        \\ simp_ [to_gen_state_def, to_gen_heap_list_def, to_gen_conf_def]
        \\ simp_ [heap_ok_def]
        \\ strip_tac
        \\ conj_tac
        >- (qpat_x_assum (heap_ok heap _) mp_tac
            \\ simp_ [heap_ok_def]
            \\ strip_tac
            \\ fs [heap_length_APPEND]
            \\ decide_tac)
        \\ conj_tac
        >- (hol_have (FILTER isForwardPointer (APPEND (APPEND heap_old heap_current) heap_refs) = []) by_ (fs [heap_ok_def])
            \\ pop_assum mp_tac
            \\ rewrite_tac [FILTER_APPEND, APPEND_eq_NIL]
            \\ strip_tac
            \\ hol_have (FILTER isForwardPointer r.h1 = []) by_
                 (mp_tac_spec FILTER_isForward_to_gen [conf, r.h1] mp_tac
                  \\ fs [to_gen_heap_list_def])
            \\ hol_have (FILTER isForwardPointer (heap_expand r.n : List (heap_element α β)) = []) by_
                 (simp_ [heap_expand_def]
                  \\ CASE_TAC
                  \\ fs [isForwardPointer_def])
            \\ hol_have (FILTER isForwardPointer r.r1 = []) by_
                 (qpat_x_assum (partial_gc _ _ = _) mp_tac
                  \\ simp_ [partial_gc_def]
                  \\ fs []
                  \\ pairarg_tac
                  \\ fs []
                  \\ pairarg_tac
                  \\ fs []
                  \\ strip_tac
                  \\ drule gc_move_data_IMP
                  \\ strip_tac
                  \\ drule gc_move_refs_isForwardPointer
                  \\ fs []
                  \\ strip_tac
                  \\ fs [])
            \\ simp_ [FILTER_APPEND]
            \\ fs [])
        \\ rpt strip_tac
        >- (hol_have (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr) by_
              (qpat_x_assum (∀ xs l d ptr u, _ ∈ heap_old ∧ _ → _) (qspecl_then [xs, l, d, ptr, u] mp_tac)
               \\ fs [])
            \\ qpat_x_assum (∀ ptr, _ → isSomeDataElement (heap_lookup ptr heap) → _) (qspecl_then [ptr] mp_tac)
            \\ impl_tac
            >- fs []
            \\ impl_tac
            >- (hol_have (MEM (DataElement xs l d) heap) by_ (metis_tac [MEM_APPEND])
                \\ qpat_x_assum (heap_ok heap _) mp_tac
                \\ simp_ [heap_ok_def]
                \\ strip_tac
                \\ first_x_assum (qspecl_then [xs, l, d, ptr, u] mp_tac)
                \\ fs [])
            \\ fs [])
        >- (Cases_on (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr)
            >- (qpat_x_assum (∀ xs l d ptr u, (MEM _ r.h1 ∨ _) ∧ _ → _) match_mp_tac
                \\ qexists_tac xs
                \\ qexists_tac l
                \\ qexists_tac d
                \\ qexists_tac u
                \\ fs [])
            \\ qpat_x_assum (∀ ptr, conf.gen_start ≤ ptr → _) match_mp_tac
            \\ hol_have (conf.gen_start ≤ ptr ∧ ptr < conf.refs_start) by_ (fs [])
            \\ fs []
            \\ mp_tac_spec isSomeData_to_gen_heap_IMP_isSomeData [conf, r, r.h1, ptr - conf.gen_start] mp_tac
            \\ impl_tac
            >- (simp_ [to_gen_heap_list_def]
                \\ first_x_assum (qspecl_then [MAP (to_gen_heap_address conf) xs, l, d, ptr - conf.gen_start, data_sort.Real u] mp_tac)
                \\ impl_tac
                >- (disj1_tac
                    \\ qexists_tac (DataElement xs l d)
                    \\ fs [to_gen_heap_element_def])
                \\ impl_tac
                >- (fs [MEM_MAP]
                    \\ qexists_tac (Pointer ptr u)
                    \\ fs [to_gen_heap_address_def])
                \\ fs [])
            \\ fs [])
        >- (fs [heap_expand_def])
        \\ Cases_on (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr)
        >- (qpat_x_assum (∀ xs l d ptr u, (MEM _ r.h1 ∨ _) ∧ _ → _) match_mp_tac
            \\ metis_tac [])
        \\ qpat_x_assum (∀ ptr, conf.gen_start ≤ ptr → _) match_mp_tac
        \\ hol_have (conf.gen_start ≤ ptr ∧ ptr < conf.refs_start) by_ (fs [])
        \\ fs []
        \\ mp_tac_spec roots_ok_APPEND [to_gen_roots conf q, refs_to_roots conf r.r1, APPEND (MAP (to_gen_heap_element conf) r.h1) (heap_expand r.n)] mp_tac
        \\ impl_tac
        >- (fs [to_gen_state_def, to_gen_heap_list_def])
        \\ strip_tac
        \\ mp_tac_spec refs_root_IMP_isSomeData [xs, l, d, ptr, u, r, conf, r.r1] mp_tac
        \\ fs [to_gen_heap_list_def])
  \\ conj_tac
  >- fs []
  \\ mp_tac_spec partial_gc_related_REL [conf, roots, q, heap, heap_old, heap_current, heap_refs, r, f, gen_roots, gen_heap] mp_tac
  \\ impl_tac
  >- (fs [Abbrev_def]
      \\ metis_tac [])
  \\ fs [])

/- HOL4: ∀xs xs' state state'. gc_move_list conf state xs = (xs',state') ⇒ LENGTH xs' = LENGTH xs -/
theorem gc_move_list_length {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') → LENGTH xs' = LENGTH xs := by
  hol4 ⟨xs xs' state state'⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ res_tac
  \\ fs [])

/- HOL4: ∀xs xs' state state'. gc_move_ref_list conf state xs = (xs',state') ⇒ LENGTH xs' = LENGTH xs -/
theorem gc_move_ref_list_length {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (xs' : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state xs = (xs', state') → LENGTH xs' = LENGTH xs := by
  hol4 ⟨xs xs' state state'⟩ (Induct
  >- fs [gc_move_ref_list_def]
  \\ Cases
  \\ fs [gc_move_ref_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ res_tac
  \\ fs [])

/- HOL4: ∀xs xs' state state'. gc_move_ref_list conf state xs = (xs',state') ⇒ heap_length xs' = heap_length xs -/
theorem gc_move_ref_list_heap_length' {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (xs' : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state xs = (xs', state') → heap_length xs' = heap_length xs := by
  hol4 ⟨xs xs' state state'⟩ (Induct
  >- fs [gc_move_ref_list_def]
  \\ Cases
  \\ fs [gc_move_ref_list_def]
  \\ rw_ []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ gvs []
  \\ res_tac
  \\ fs [heap_length_def, el_length_def])

/- HOL4: simple_rel c x x -/
theorem simple_rel_refl {β α : Type} [Nonempty β] [Nonempty α] (c : gen_gc_partial_conf α) (x : gc_state β α) :
    simple_rel c x x := by
  hol4 ⟨⟩ (fs [simple_rel_def])

/- HOL4: simple_rel c x1 x2 ∧ simple_rel c x2 x3 ⇒ simple_rel c x1 x3 -/
theorem simple_rel_trans {β α : Type} [Nonempty β] [Nonempty α] (c : gen_gc_partial_conf α) (x1 : gc_state β α) (x2 : gc_state β α) (x3 : gc_state β α) :
    simple_rel c x1 x2 ∧ simple_rel c x2 x3 → simple_rel c x1 x3 := by
  hol4 ⟨⟩ (fs [simple_rel_def])

/- HOL4: ∀hs n x a heap n1. gc_forward_ptr n hs x a T = (heap,T) ∧ heap_lookup n1 heap = SOME (DataElement xs l' d) ⇒ heap_lookup n1 hs = SOME (DataElement xs l' d) -/
theorem gc_forward_ptr_lookup_DataElement {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_address α)) (l' : Nat) (d : β) (hs : List (heap_element α β)) (n : Nat) (x : Nat) (a : α) (heap : List (heap_element α β)) (n1 : Nat) :
    gc_forward_ptr n hs x a True = (heap, True) ∧ heap_lookup n1 heap = some (heap_element.DataElement xs l' d) →
      heap_lookup n1 hs = some (heap_element.DataElement xs l' d) := by
  hol4 ⟨hs n x a heap n1⟩ (Induct
  \\ fs [gc_forward_ptr_def]
  \\ rpt gen_tac
  \\ CASE_TAC
  \\ fs []
  >- (rw_ []
      \\ fs [heap_lookup_def]
      \\ rw_ []
      \\ fs []
      \\ fs [el_length_def]
      \\ hol_have (0 < el_length h) by_
           (Cases_on h
            \\ fs [el_length_def])
      \\ fs [])
  \\ CASE_TAC
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ fs [heap_lookup_def]
  \\ rw_ []
  \\ fs []
  \\ TRY (first_x_assum match_mp_tac
          \\ fs []
          \\ asm_exists_tac
          \\ fs []
          \\ fail)
  \\ TRY (Cases_on (n1 = 0))
  \\ fs [heap_lookup_def])

/- HOL4: ∀x0 n a1 a x1 heap1.
    gc_forward_ptr n (x0 ⧺ x1) a1 a T = (heap1,T) ⇒
    if n < heap_length x0 then ∃y0. gc_forward_ptr n x0 a1 a T = (y0,T) ∧ heap1 = y0 ⧺ x1
    else ∃y1. gc_forward_ptr (n − heap_length x0) x1 a1 a T = (y1,T) ∧ heap1 = x0 ⧺ y1 -/
theorem gc_forward_ptr_APPEND {β α : Type} [Nonempty β] [Nonempty α] (x0 : List (heap_element α β)) (n : Nat) (a1 : Nat) (a : α) (x1 : List (heap_element α β)) (heap1 : List (heap_element α β)) :
    gc_forward_ptr n (APPEND x0 x1) a1 a True = (heap1, True) →
      if n < heap_length x0 then ∃ y0, gc_forward_ptr n x0 a1 a True = (y0, True) ∧ heap1 = APPEND y0 x1
      else ∃ y1, gc_forward_ptr (n - heap_length x0) x1 a1 a True = (y1, True) ∧ heap1 = APPEND x0 y1 := by
  hol4 ⟨x0 n a1 a x1 heap1⟩ (Induct
  \\ fs [gc_forward_ptr_def]
  \\ rpt gen_tac
  \\ Cases_on (n = 0)
  \\ fs []
  >- (Cases_on h
      \\ fs [heap_length_def, el_length_def])
  \\ CASE_TAC
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ first_x_assum drule
  \\ fs [heap_length_def]
  \\ Cases_on (n < SUM (MAP el_length x0) + el_length h)
  \\ fs []
  \\ strip_tac
  \\ fs [])

/- HOL4: gc_forward_ptr n (x0 ⧺ x1 ⧺ x2) a1 a T = (heap1,T) ∧ heap_length x0 ≤ n ∧ n < heap_length (x0 ⧺ x1) ⇒ ∃y. heap1 = x0 ⧺ y ⧺ x2 ∧ heap_length y = heap_length x1 -/
theorem gc_forward_ptr_APPEND_APPEND {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (x0 : List (heap_element α β)) (x1 : List (heap_element α β)) (x2 : List (heap_element α β)) (a1 : Nat) (a : α) (heap1 : List (heap_element α β)) :
    gc_forward_ptr n (APPEND (APPEND x0 x1) x2) a1 a True = (heap1, True) ∧
        heap_length x0 ≤ n ∧ n < heap_length (APPEND x0 x1) →
      ∃ y, heap1 = APPEND (APPEND x0 y) x2 ∧ heap_length y = heap_length x1 := by
  hol4 ⟨⟩ (strip_tac
  \\ drule gc_forward_ptr_APPEND
  \\ fs [heap_length_APPEND]
  \\ strip_tac
  \\ rveq
  \\ drule gc_forward_ptr_APPEND
  \\ fs []
  \\ strip_tac
  \\ rveq
  \\ imp_res_tac gc_forward_ptr_heap_length
  \\ fs [heap_length_APPEND])

/- HOL4: heap_segment (k,l) heap = SOME (x0,x1,x2) ∧ gc_forward_ptr n heap a1 a T = (heap1,T) ∧ k ≤ n ∧ n < l ⇒ ∃y. heap_segment (k,l) heap1 = SOME (x0,y,x2) -/
theorem heap_segment_gc_forward_ptr {β α : Type} [Nonempty β] [Nonempty α] (k : Nat) (l : Nat) (heap : List (heap_element α β)) (x0 : List (heap_element α β)) (x1 : List (heap_element α β)) (x2 : List (heap_element α β)) (n : Nat) (a1 : Nat) (a : α) (heap1 : List (heap_element α β)) :
    heap_segment (k, l) heap = some (x0, x1, x2) ∧ gc_forward_ptr n heap a1 a True = (heap1, True) ∧ k ≤ n ∧ n < l →
      ∃ y, heap_segment (k, l) heap1 = some (x0, y, x2) := by
  hol4 ⟨⟩ (strip_tac
  \\ drule heap_segment_IMP
  \\ strip_tac
  \\ mp_tac_spec gc_forward_ptr_APPEND_APPEND [n, x0, x1, x2, a1, a, heap1] mp_tac
  \\ fs []
  \\ strip_tac
  \\ qexists_tac (y)
  \\ mp_tac_spec heap_length_APPEND [x0, x1] mp_tac
  \\ strip_tac
  \\ hol_have (l - k = heap_length y) by_ decide_tac
  \\ hol_have (¬l < k) by_ decide_tac
  \\ hol_have (heap_split k (APPEND x0 (APPEND y x2)) = some (x0, APPEND y x2)) by_ (metis_tac [heap_split_length])
  \\ hol_have (heap_split (l - k) (APPEND y x2) = some (y, x2)) by_ (metis_tac [heap_split_length])
  \\ hol_have (heap1 = APPEND x0 (APPEND y x2)) by_ (fs [APPEND_ASSOC])
  \\ simp_ [heap_segment_def]
  \\ fs [])

/- HOL4: ∀xs xs' s1 s2. gc_move c s1 xs = (xs',s2) ∧ s2.ok ⇒ simple_rel c s1 s2 -/
theorem gc_move_inv {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_partial_conf β) (xs : heap_address α) (xs' : heap_address α) (s1 : gc_state α β) (s2 : gc_state α β) :
    gc_move c s1 xs = (xs', s2) ∧ gc_state.ok s2 → simple_rel c s1 s2 := by
  hol4 ⟨xs xs' s1 s2⟩ (Cases
  \\ fs [gc_move_def, simple_rel_def]
  \\ rpt gen_tac
  \\ every_case_tac
  \\ fs []
  \\ strip_tac
  \\ gvs []
  \\ TRY (fs [has_bad_ref_def, balanced_state_def]
          \\ fail)
  \\ pairarg_tac
  \\ fs []
  \\ rveq
  \\ fs []
  \\ rfs []
  \\ imp_res_tac gc_forward_ptr_ok
  \\ fs []
  \\ fs [heap_length_APPEND, heap_length_heap_expand]
  \\ fs [heap_length_def, el_length_def]
  \\ rpt (conj_tac
          >- (drule heap_lookup_SPLIT
              \\ strip_tac
              \\ fs []
              \\ fs [GSYM APPEND_ASSOC, APPEND]
              \\ fs [gc_forward_ptr_thm]
              \\ gvs []
              \\ fs [FILTER_APPEND, isDataElement_def, el_length_def, SUM_APPEND, isForwardPointer_def]
              \\ TRY (fs [GSYM heap_length_def, heap_length_heap_expand])))
  \\ conj_tac
  >- (fs [balanced_state_def, heap_length_def, SUM_APPEND, el_length_def]
      \\ rw_ []
      \\ conj_tac
      >- (drule heap_lookup_SPLIT
          \\ strip_tac
          \\ fs []
          \\ fs [GSYM APPEND_ASSOC, APPEND]
          \\ fs [gc_forward_ptr_thm]
          \\ gvs []
          \\ fs [balanced_state_def, heap_length_def, SUM_APPEND, el_length_def, FILTER_APPEND, isDataElement_def, isForwardPointer_def])
      \\ pop_mp
      \\ CASE_TAC
      \\ fs [GSYM NOT_LESS]
      \\ fs [NOT_LESS]
      \\ drule heap_segment_gc_forward_ptr
      \\ disch_then drule
      \\ fs []
      \\ strip_tac
      \\ fs [])
  \\ fs [has_bad_ref_def]
  \\ strip_tac
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  \\ CCONTR_TAC
  \\ fs [GSYM IMP_DISJ_THM]
  \\ pop_assum drule
  \\ fs []
  \\ drule gc_forward_ptr_lookup_DataElement
  \\ disch_then drule
  \\ fs [])

/- HOL4: ∀xs xs' s1 s2. gc_move_list c s1 xs = (xs',s2) ∧ s2.ok ⇒ simple_rel c s1 s2 -/
theorem gc_move_list_inv {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (s1 : gc_state α β) (s2 : gc_state α β) :
    gc_move_list c s1 xs = (xs', s2) ∧ gc_state.ok s2 → simple_rel c s1 s2 := by
  hol4 ⟨xs xs' s1 s2⟩ (Induct
  >- (fs [gc_move_list_def, simple_rel_def])
  \\ fs [gc_move_list_def]
  \\ rpt gen_tac
  \\ every_case_tac
  \\ fs []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ strip_tac
  \\ rveq
  \\ imp_res_tac gc_move_list_ok'
  \\ drule gc_move_inv
  \\ fs []
  \\ strip_tac
  \\ res_tac
  \\ fs []
  \\ imp_res_tac simple_rel_trans)

/- HOL4: ∀xs xs' s1 s2. gc_move_ref_list c s1 xs = (xs',s2) ∧ s2.ok ⇒ simple_rel c s1 s2 -/
theorem gc_move_ref_list_inv {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (xs' : List (heap_element α β)) (s1 : gc_state α γ) (s2 : gc_state α γ) :
    gc_move_ref_list c s1 xs = (xs', s2) ∧ gc_state.ok s2 → simple_rel c s1 s2 := by
  hol4 ⟨xs xs' s1 s2⟩ (Induct
  >- (fs [gc_move_ref_list_def, simple_rel_def])
  \\ fs [gc_move_ref_list_def]
  \\ rpt gen_tac
  \\ every_case_tac
  \\ fs []
  \\ Cases_on h
  \\ fs [gc_move_ref_list_def]
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rveq
  \\ imp_res_tac gc_move_ref_list_ok'
  \\ drule gc_move_list_inv
  \\ fs []
  \\ strip_tac
  \\ res_tac
  \\ fs []
  \\ imp_res_tac simple_rel_trans)

/- HOL4: ∀c s1 s2. gc_move_data c s1 = s2 ∧ s2.ok ⇒ simple_rel c s1 s2 -/
theorem gc_move_data_inv {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_partial_conf α) (s1 : gc_state β α) (s2 : gc_state β α) :
    gc_move_data c s1 = s2 ∧ gc_state.ok s2 → simple_rel c s1 s2 := by
  hol4 ⟨c s1 s2⟩ (recInduct gc_move_data_ind
  \\ rpt strip_tac
  \\ pop_mp
  \\ qpat_x_assum (gc_move_data _ _ = _) mp_tac
  \\ once_rewrite_tac [gc_move_data_def]
  \\ rpt (CASE_TAC
          \\ simp_ [])
  \\ TRY (strip_tac
          \\ gvs []
          \\ gvs [simple_rel_refl]
          \\ fail)
  \\ pairarg_tac
  \\ fs []
  \\ strip_tac
  \\ strip_tac
  \\ imp_res_tac gc_move_data_ok'
  \\ rveq
  \\ res_tac
  \\ fs []
  \\ drule gc_move_list_inv
  \\ strip_tac
  \\ gvs []
  \\ hol_have (∀ (s : gc_state β α) (ys zs : List (heap_address β)) (k : Nat) (e : α), s.ok → ¬s.h2 = [] → HD s.h2 = heap_element.DataElement ys k e → simple_rel c s { s with h1 := s.h1 ++ [heap_element.DataElement zs k e], h2 := TL s.h2, ok := True }) by_
       (rpt (qpat_x_assum (simple_rel _ _ _) kall_tac)
        \\ rpt strip_tac
        \\ Cases_on (s.h2)
        \\ gvs []
        \\ fs [simple_rel_def]
        \\ fs [heap_length_def, el_length_def, SUM_APPEND, isDataElement_def]
        \\ fs [GSYM heap_length_def, heap_length_heap_expand]
        \\ rpt conj_tac
        \\ simp_ [balanced_state_def, has_bad_ref_def]
        \\ fs [heap_length_def, el_length_def, SUM_APPEND, heap_length_APPEND]
        \\ rpt strip_tac
        \\ rveq
        \\ TRY (disj1_tac
                \\ qexists_tac (xs)
                \\ qexists_tac (l)
                \\ qexists_tac (d)
                \\ fs []
                \\ fail)
        \\ TRY (disj1_tac
                \\ qexists_tac (ys)
                \\ qexists_tac (l)
                \\ qexists_tac (d)
                \\ fs []
                \\ fail)
        \\ TRY (disj2_tac
                \\ qexists_tac (xs)
                \\ qexists_tac (l)
                \\ qexists_tac (d)
                \\ qexists_tac (n)
                \\ fs []
                \\ fail))
  \\ metis_tac [simple_rel_trans])

/- HOL4: ∀xs ys.
    LIST_REL (similar_data cc) xs ys ⇒
    heap_length xs = heap_length ys ∧ heap_length (FILTER isDataElement xs) = heap_length (FILTER isDataElement ys) -/
theorem LIST_REL_similar_data_IMP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (cc : γ) (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    LIST_REL (similar_data cc) xs ys →
      heap_length xs = heap_length ys ∧ heap_length (FILTER isDataElement xs) = heap_length (FILTER isDataElement ys) := by
  hol4 ⟨xs ys⟩ (Induct
  \\ Cases_on ys
  \\ fs [heap_length_def]
  \\ rw_ []
  \\ res_tac
  \\ fs []
  \\ Cases_on h
  \\ Cases_on h'
  \\ fs [similar_data_def, isDataElement_def]
  \\ rveq
  \\ fs []
  \\ fs [el_length_def])

/- HOL4: partial_gc c (roots,heap) = (roots1,state1) ∧ state1.ok ⇒
  state1.a = c.gen_start + heap_length state1.h1 ∧ LENGTH roots1 = LENGTH roots ∧ heap_length state1.old = c.gen_start ∧
  heap_length (state1.old ++ state1.h1 ++ heap_expand state1.n) = c.refs_start ∧
  (FILTER isForwardPointer heap = [] ⇒
   heap_length (FILTER isDataElement (state1.old ++ state1.h1 ++ state1.r1)) ≤ heap_length (FILTER isDataElement heap)) ∧
  EVERY isDataElement state1.h1 ∧
  ∃curr refs.
    heap_segment (c.gen_start,c.refs_start) heap = SOME (state1.old,curr,refs) ∧
    LIST_REL (similar_data c) refs state1.r1 ∧
    ∀xs l d. MEM (DataElement xs l d) state1.h1 ∧ c.isRef d ⇒ ∃xs l d. MEM (DataElement xs l d) curr ∧ c.isRef d -/
theorem partial_gc_IMP_2 {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) :
    partial_gc c (roots, heap) = (roots1, state1) ∧ gc_state.ok state1 →
      gc_state.a state1 = gen_gc_partial_conf.gen_start c + heap_length (gc_state.h1 state1) ∧
        LENGTH roots1 = LENGTH roots ∧
          heap_length (gc_state.old state1) = gen_gc_partial_conf.gen_start c ∧
            heap_length (APPEND (APPEND (gc_state.old state1) (gc_state.h1 state1)) (heap_expand (gc_state.n state1))) =
                gen_gc_partial_conf.refs_start c ∧
              (FILTER isForwardPointer heap = [] →
                  heap_length
                      (FILTER isDataElement
                        (APPEND (APPEND (gc_state.old state1) (gc_state.h1 state1)) (gc_state.r1 state1))) ≤
                    heap_length (FILTER isDataElement heap)) ∧
                EVERY isDataElement (gc_state.h1 state1) ∧
                  ∃ curr refs,
                    heap_segment (gen_gc_partial_conf.gen_start c, gen_gc_partial_conf.refs_start c) heap =
                        some (gc_state.old state1, curr, refs) ∧
                      LIST_REL (similar_data c) refs (gc_state.r1 state1) ∧
                        ∀ (xs : List (heap_address α)) (l : Nat) (d : β),
                          MEM (heap_element.DataElement xs l d) (gc_state.h1 state1) ∧
                              gen_gc_partial_conf.isRef c d →
                            ∃ xs l d,
                              MEM (heap_element.DataElement xs l d) curr ∧ gen_gc_partial_conf.isRef c d := by
  hol4 ⟨⟩ (fs [partial_gc_def]
  \\ CASE_TAC
  \\ fs []
  >- (strip_tac
      \\ gvs [])
  \\ CASE_TAC
  \\ CASE_TAC
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ drule gc_move_data_IMP
  \\ strip_tac
  \\ fs []
  \\ drule gc_move_ref_list_similar
  \\ strip_tac
  \\ drule gc_move_list_length
  \\ strip_tac
  \\ imp_res_tac gc_move_data_inv
  \\ imp_res_tac gc_move_data_ok'
  \\ fs []
  \\ imp_res_tac gc_move_ref_list_inv
  \\ imp_res_tac gc_move_ref_list_ok'
  \\ fs []
  \\ imp_res_tac gc_move_list_inv
  \\ fs []
  \\ drule gc_move_list_IMP
  \\ strip_tac
  \\ drule gc_move_ref_list_IMP
  \\ strip_tac
  \\ fs [empty_state_def]
  \\ hol_have (simple_rel c state' { state' with r2 := [], r1 := refs' }) by_
       (simp_ [simple_rel_def, has_bad_ref_def, balanced_state_def]
        \\ drule LIST_REL_similar_data_IMP
        \\ fs [])
  \\ rfs []
  \\ hol_have (simple_rel c state state1) by_
       (match_mp_tac simple_rel_trans
        \\ qexists_tac (state')
        \\ fs []
        \\ match_mp_tac simple_rel_trans
        \\ qexists_tac ({ state' with r2 := [], r1 := refs' })
        \\ rfs [])
  \\ qpat_x_assum (simple_rel c state' _) kall_tac
  \\ qpat_x_assum (simple_rel c state state') kall_tac
  \\ pop_mp
  \\ qpat_x_assum (simple_rel c _ state) mp_tac
  \\ rpt (qpat_x_assum (simple_rel _ _ _) kall_tac)
  \\ rpt strip_tac
  \\ hol_have (state1.h2 = []) by_ (metis_tac [gc_move_data_h2])
  >- (fs [simple_rel_def])
  >- (imp_res_tac heap_segment_IMP
      \\ fs [])
  >- (fs [simple_rel_def]
      \\ imp_res_tac heap_segment_IMP
      \\ fs [heap_length_def, SUM_APPEND]
      \\ fs [GSYM heap_length_def, heap_length_heap_expand]
      \\ omega)
  >- (qpat_x_assum (simple_rel c state state1) mp_tac
      \\ qpat_x_assum (simple_rel c _ state) mp_tac
      \\ simp_ [simple_rel_def]
      \\ rpt strip_tac
      \\ hol_have (balanced_state c state1) by_
           (first_x_assum match_mp_tac
            \\ first_x_assum match_mp_tac
            \\ simp_ [balanced_state_def, empty_state_def, FILTER_APPEND])
      \\ fs [balanced_state_def]
      \\ every_case_tac
      \\ fs []
      \\ imp_res_tac heap_segment_IMP
      \\ hol_have (∀ ys : List (heap_element α β), EVERY isDataElement ys → FILTER isDataElement ys = ys) by_
           (Induct
            \\ fs [])
      \\ hol_have (FILTER isDataElement state1.h1 = state1.h1) by_
           (first_x_assum match_mp_tac
            \\ fs [])
      \\ qpat_x_assum (_ = state1.heap) mp_tac
      \\ refine (fun e => ?_)
      \\ rewrite [← e]
      \\ rewrite_tac [FILTER_APPEND, heap_length_APPEND]
      \\ fs []
      \\ TRY (omega))
  >- (fs [simple_rel_def])
  \\ hol_have (has_bad_ref c state1) by_
       (simp_ [has_bad_ref_def]
        \\ disj1_tac
        \\ qexists_tac (xs)
        \\ qexists_tac (l)
        \\ qexists_tac (d)
        \\ fs [])
  \\ qpat_x_assum (simple_rel c state state1) mp_tac
  \\ qpat_x_assum (simple_rel c _ state) mp_tac
  \\ simp_ [simple_rel_def]
  \\ rpt strip_tac
  \\ res_tac
  \\ qpat_x_assum (has_bad_ref c _) mp_tac
  \\ simp_ [has_bad_ref_def, empty_state_def]
  \\ strip_tac
  \\ imp_res_tac heap_segment_IMP
  \\ gvs []
  \\ hol_have (¬n < heap_length state.old) by_ (omega)
  \\ qpat_x_assum (heap_lookup _ _ = _) mp_tac
  \\ once_rewrite_tac [heap_lookup_APPEND]
  \\ simp_ []
  \\ once_rewrite_tac [heap_lookup_APPEND]
  \\ simp_ []
  \\ strip_tac
  \\ imp_res_tac heap_lookup_MEM
  \\ asm_exists_tac
  \\ fs [])

end gen_gc_partial
