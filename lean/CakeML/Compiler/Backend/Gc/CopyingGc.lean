import CakeML.Compiler.Backend.Gc.CopyingGcDefs
import CakeML.Hol4.Facts

noncomputable section
open Classical
set_option linter.unusedVariables false

open scoped Hol4
set_option Elab.async false  -- the commands keep notes about the proof they are in
hol4_ancestors gc_shared finite_map words integer_word
hol4_simps gc_shared.heap_length_NIL gc_shared.heap_split_0

namespace copying_gc
open HOL
open gc_shared (el_length isForwardPointer ADDR_APPLY ADDR_MAP gc_related heap_address heap_addresses heap_element heap_expand heap_filter heap_length heap_lookup heap_map heap_map1 heap_ok isDataElement isSomeDataElement isSomeDataOrForward reachable_addresses roots_ok)
open gc_shared.heap_element (DataElement ForwardPointer)
open gc_shared.heap_address (Pointer)

/- HOL4: the defining equations, with one clause for `h::h2` -/
theorem gc_move_loop_def {α β : Type} [Nonempty α] :
    (∀ (h1 : List (heap_element α β)) a n heap c limit, gc_move_loop (h1, [], a, n, heap, c, limit) = (h1, a, n, heap, c)) ∧
    ∀ (h1 : List (heap_element α β)) h h2 a n heap c limit,
      gc_move_loop (h1, h :: h2, a, n, heap, c, limit) =
        if limit < heap_length (h1 ++ h :: h2) then (h1, a, n, heap, False)
        else match h with
          | .DataElement xs l d =>
            let (xs, h2, a, n, heap, c) := gc_move_list (xs, h :: h2, a, n, heap, c, limit)
            gc_move_loop (h1 ++ [.DataElement xs l d], TL h2, a, n, heap, c ∧ ¬h2 = [] ∧ HD h2 = h, limit)
          | _ => (h1, a, n, heap, False) :=
  ⟨fun _ _ _ _ _ _ => gc_move_loop.eq_def _, fun _ h _ _ _ _ _ _ => by rw [gc_move_loop.eq_def]; cases h <;> rfl⟩

/- HOL4: ∀heap k. n < k ⇒ DRESTRICT (heap_map k heap) (COMPL {n}) = heap_map k heap -/
theorem DRESTRICT_heap_map {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (heap : List (heap_element α β)) (k : Nat) :
    n < k → DRESTRICT (heap_map k heap) (COMPL (INSERT n EMPTY)) = heap_map k heap := by
  intro h
  have hn : ¬FDOM (heap_map k heap) n :=
    fun hm => Nat.not_le_of_lt h (gc_shared.IN_heap_map_IMP heap n k hm)
  have hext : ∀ f g : fmap Nat Nat, (∀ i, f.look i = g.look i) → f = g := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ hfg
    have he : f = g := funext hfg
    cases he
    rfl
  apply hext
  intro i
  by_cases hi : i = n
  · subst i
    cases he : (heap_map k heap).look n <;> simp [FDOM, he, DRESTRICT, COMPL, INSERT] at hn ⊢
  · simp [DRESTRICT, COMPL, INSERT, EMPTY, hi]

/- HOL4: ∀heap n. MEM (ForwardPointer ptr d l) heap ⇒ ptr ∈ FRANGE (heap_map n heap) -/
theorem IN_FRANGE {β α : Type} [Nonempty β] [Nonempty α] (ptr : Nat) (d : α) (l : Nat) (heap : List (heap_element α β)) (n : Nat) :
    MEM (heap_element.ForwardPointer ptr d l) heap → IN ptr (FRANGE (heap_map n heap)) := by
  induction heap generalizing n with
  | nil => simp [MEM]
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨n, by simp [heap_map, FUPDATE, FDOM], by simp [heap_map, FUPDATE, FAPPLY]⟩
    cases x with
    | ForwardPointer p u len =>
      obtain ⟨i, hi, hv⟩ := ih (n + len + 1) ht
      have hle := gc_shared.IN_heap_map_IMP xs i (n + len + 1) hi
      have hne : i ≠ n := by omega
      refine ⟨i, ?_, ?_⟩
      · simpa [heap_map, FDOM, FUPDATE, hne] using hi
      · simpa [heap_map, FAPPLY, FUPDATE, hne] using hv
    | Unused _ | DataElement _ _ _ =>
      simp only [heap_map]
      exact ih _ ht

/- HOL4: ∀xs n x. heap_addresses n (xs ⧺ [x]) = heap_addresses n xs ∪ {heap_length xs + n} -/
theorem heap_addresses_SNOC {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (n : Nat) (x : heap_element α β) :
    heap_addresses n (APPEND xs [x]) = UNION (heap_addresses n xs) (INSERT (heap_length xs + n) EMPTY) := by
  hol4 ⟨xs n x⟩ (Induct
  \\ fs [heap_addresses_def, APPEND, heap_length_def]
  \\ fs [EXTENSION]
  \\ rpt strip_tac
  \\ fs [ADD_COMM, DISJ_ASSOC])

/- HOL4: ∀xs n. n + heap_length xs ∉ heap_addresses n xs -/
theorem NOT_IN_heap_addresses_aux {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (n : Nat) :
    ¬IN (n + heap_length xs) (heap_addresses n xs) := by
  hol4 ⟨xs n⟩ (Induct
  \\ fs [heap_addresses_def, heap_length_def]
  \\ Cases
  \\ fs [el_length_def]
  \\ rpt strip_tac
  \\ fs [ADD_ASSOC]
  \\ metis_tac [])

/- HOL4: ∀xs. heap_length xs ∉ heap_addresses 0 xs -/
theorem NOT_IN_heap_addresses {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) :
    ¬IN (heap_length xs) (heap_addresses 0 xs) := by
  simpa using NOT_IN_heap_addresses_aux xs 0

/- HOL4: gc_inv (h1,h2,a,n,heap,c,limit) heap0 roots0 ∧ (∀ptr u. x = Pointer ptr u ⇒ isSomeDataOrForward (heap_lookup ptr heap) ∧ reachable_addresses roots0 heap0 ptr) ⇒
  ∃x3 h23 a3 n3 heap3 c3.
    gc_move (x,h2,a,n,heap,c,limit) = (ADDR_APPLY (heap_map1 heap3) x,h23,a3,n3,heap3,c3) ∧ (∀ptr u. x = Pointer ptr u ⇒ ptr ∈ FDOM (heap_map 0 heap3)) ∧
    (∀ptr. isSomeDataOrForward (heap_lookup ptr heap) ⇔ isSomeDataOrForward (heap_lookup ptr heap3)) ∧ heap_map 0 heap ⊑ heap_map 0 heap3 ∧
    gc_inv (h1,h23,a3,n3,heap3,c3,limit) heap0 roots0 -/
theorem gc_move_thm {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (x : heap_address α) :
    (gc_inv (h1, h2, a, n, heap, c, limit) heap0 roots0 ∧
        ∀ (ptr : Nat) (u : α),
          x = heap_address.Pointer ptr u →
            isSomeDataOrForward (heap_lookup ptr heap) ∧ reachable_addresses roots0 heap0 ptr) →
      ∃ (x3 : γ),
        ∃ (h23 : List (heap_element α β)),
          ∃ (a3 : Nat),
            ∃ (n3 : Nat),
              ∃ (heap3 : List (heap_element α β)),
                ∃ (c3 : Prop),
                  gc_move (x, h2, a, n, heap, c, limit) = (ADDR_APPLY (heap_map1 heap3) x, h23, a3, n3, heap3, c3) ∧
                    (∀ (ptr : Nat) (u : α), x = heap_address.Pointer ptr u → IN ptr (FDOM (heap_map (0 : Nat) heap3))) ∧
                      (∀ (ptr : Nat),
                          isSomeDataOrForward (heap_lookup ptr heap) = isSomeDataOrForward (heap_lookup ptr heap3)) ∧
                        SUBMAP (heap_map (0 : Nat) heap) (heap_map (0 : Nat) heap3) ∧
                          gc_inv (h1, h23, a3, n3, heap3, c3, limit) heap0 roots0 := by
  hol4 ⟨⟩ (Cases_on x
  \\ simp_ [gc_move_def, ADDR_APPLY_def]
  \\ simp_ [Once isSomeDataOrForward_def]
  \\ rpt strip_tac
  \\ fs [isSomeForwardPointer_def]
  >- (fs [ADDR_APPLY_def]
      \\ imp_res_tac heap_lookup_FLOOKUP
      \\ fs [FLOOKUP_DEF, heap_map1_def])
  \\ fs [isSomeDataElement_def]
  \\ imp_res_tac heap_lookup_SPLIT
  \\ fs []
  \\ fs [gc_forward_ptr_thm]
  \\ hol_have (heap_map 0 (ha ++ [ForwardPointer a a' l] ++ hb) = FUPDATE (heap_map 0 (ha ++ DataElement ys l d::hb)) (heap_length ha, a)) by_
       (simp_ [APPEND_NIL, APPEND_ASSOC]
        \\ fs [heap_map_APPEND]
        \\ fs [heap_length_def, el_length_def]
        \\ fs [heap_map_def, el_length_def, SUM_APPEND]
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
  \\ hol_have (¬IN (heap_length ha) (FDOM (heap_map 0 (ha ++ DataElement ys l d::hb)))) by_ fs [NOT_IN_heap_map]
  \\ strip_tac
  >- (fs [heap_map1_def])
  \\ strip_tac
  >- (fs [])
  \\ strip_tac
  >- metis_tac [isSomeDataOrForward_lemma]
  \\ strip_tac
  >- (fs [SUBMAP_DEF, FAPPLY_FUPDATE_THM]
      \\ rw_ []
      \\ fs [])
  \\ fs [gc_inv_def, heap_map1_def]
  \\ qabbrev_tac ff = (heap_map 0 (ha ++ DataElement ys l d::hb))
  \\ rpt (strip_tac
          >- (fs [heap_length_def, FILTER_APPEND, FILTER_APPEND, isForwardPointer_def, SUM_APPEND, el_length_def]
              \\ decide_tac))
  \\ strip_tac
  >- (metis_tac [heaps_similar_lemma])
  \\ strip_tac
  >- (fs [EVERY_APPEND]
      \\ EVAL_TAC
      \\ fs [])
  \\ fs [APPEND_ASSOC, heap_addresses_SNOC]
  \\ fs [FDOM_FUPDATE]
  \\ strip_tac
  >- (hol_have (UNION (heap_addresses 0 (h1 ++ h2)) (INSERT (heap_length (h1 ++ h2)) EMPTY) = INSERT (heap_length (h1 ++ h2)) (heap_addresses 0 (h1 ++ h2))) by_
        (fs [EXTENSION]
         \\ metis_tac [])
      \\ hol_have (¬IN (heap_length (h1 ++ h2)) (heap_addresses 0 (h1 ++ h2))) by_ fs [NOT_IN_heap_addresses]
      \\ imp_res_tac BIJ_UPDATE
      \\ hol_have ((fun a' => FAPPLY (FUPDATE ff (heap_length ha, heap_length (h1 ++ h2))) a') = UPDATE (heap_length ha) (heap_length (h1 ++ h2)) (fun a => FAPPLY ff a)) by_
           (fs [FUN_EQ_THM, APPLY_UPDATE_THM, FAPPLY_FUPDATE_THM]
            \\ rw_ [])
      \\ fs [])
  \\ (strip_tac
      \\ strip_tac
      \\ strip_tac)
  \\ Cases_on (i = heap_length ha)
  >- (hol_have (j = heap_length (h1 ++ h2)) by_ fs [FLOOKUP_DEF, FAPPLY_FUPDATE_THM]
      \\ fs []
      \\ hol_have (heap_lookup (heap_length ha) heap0 = some (DataElement ys l d)) by_
           (imp_res_tac heap_similar_Data_IMP
            \\ fs [heap_lookup_PREFIX])
      \\ fs [heap_lookup_PREFIX]
      \\ hol_have (¬(heap_length (h1 ++ h2) < heap_length h1)) by_
           (fs [heap_length_def, SUM_APPEND]
            \\ decide_tac)
      \\ fs [])
  \\ hol_have (FLOOKUP ff i = some j) by_ fs [FLOOKUP_DEF, FAPPLY_FUPDATE_THM]
  \\ qpat_x_assum (∀ i j, bbb) (qspecl_then [i, j] mp_tac)
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ imp_res_tac heap_lookup_EXTEND
  \\ fs []
  \\ rw_ []
  \\ fs []
  \\ res_tac
  \\ fs []
  \\ match_mp_tac ADDR_MAP_EQ
  \\ fs [FAPPLY_FUPDATE_THM]
  \\ metis_tac [])

/- HOL4: ∀xs h2 a n heap c.
    gc_inv (h1,h2,a,n,heap,c,limit) heap0 roots0 ∧
    (∀ptr u. MEM (Pointer ptr u) xs ⇒ isSomeDataOrForward (heap_lookup ptr heap) ∧ reachable_addresses roots0 heap0 ptr) ⇒
    ∃h23 a3 n3 heap3 c3.
      gc_move_list (xs,h2,a,n,heap,c,limit) = (ADDR_MAP (heap_map1 heap3) xs,h23,a3,n3,heap3,c3) ∧
      (∀ptr u. MEM (Pointer ptr u) xs ⇒ ptr ∈ FDOM (heap_map 0 heap3)) ∧
      (∀ptr. isSomeDataOrForward (heap_lookup ptr heap) ⇔ isSomeDataOrForward (heap_lookup ptr heap3)) ∧ heap_map 0 heap ⊑ heap_map 0 heap3 ∧
      gc_inv (h1,h23,a3,n3,heap3,c3,limit) heap0 roots0 -/
theorem gc_move_list_thm {β α : Type} [Nonempty β] [Nonempty α] (h1 : List (heap_element α β)) (limit : Nat) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (xs : List (heap_address α)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) :
    (gc_inv (h1, h2, a, n, heap, c, limit) heap0 roots0 ∧
        ∀ (ptr : Nat) (u : α),
          MEM (heap_address.Pointer ptr u) xs →
            isSomeDataOrForward (heap_lookup ptr heap) ∧ reachable_addresses roots0 heap0 ptr) →
      ∃ h23 a3 n3 heap3 c3,
        gc_move_list (xs, h2, a, n, heap, c, limit) = (ADDR_MAP (heap_map1 heap3) xs, h23, a3, n3, heap3, c3) ∧
          (∀ (ptr : Nat) (u : α), MEM (heap_address.Pointer ptr u) xs → IN ptr (FDOM (heap_map 0 heap3))) ∧
            (∀ (ptr : Nat), isSomeDataOrForward (heap_lookup ptr heap) = isSomeDataOrForward (heap_lookup ptr heap3)) ∧
              SUBMAP (heap_map 0 heap) (heap_map 0 heap3) ∧ gc_inv (h1, h23, a3, n3, heap3, c3, limit) heap0 roots0 := by
  hol4 ⟨xs h2 a n heap c⟩ (Induct
  >- (fs [gc_move_list_def, ADDR_MAP_def, MEM, SUBMAP_REFL])
  \\ fs [MEM, gc_move_list_def]
  \\ rpt strip_tac
  \\ mp_tac_spec gc_move_thm [h1, h2, a, n, heap, c, limit, heap0, roots0, h] mp_tac
  \\ fs []
  \\ impl_tac
  >- (rw_ []
      \\ fs [])
  \\ strip_tac
  \\ fs []
  \\ first_x_assum (qspecl_then [h23, a3, n3, heap3, c3] mp_tac)
  \\ impl_tac
  >- (rw_ []
      \\ fs []
      \\ metis_tac [])
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ imp_res_tac SUBMAP_TRANS
  \\ fs []
  \\ strip_tac
  >- (Cases_on h
      \\ fs [ADDR_APPLY_def, ADDR_MAP_def]
      \\ fs [heap_map1_def, SUBMAP_DEF])
  \\ fs [SUBMAP_DEF]
  \\ metis_tac [])

/- HOL4: gc_move (ys,xs,a,n,heap,c,limit) = (let (ys,xs1,x) = gc_move (ys,[],a,n,heap,c,limit) in (ys,xs ++ xs1,x)) -/
theorem gc_move_ALT {α β : Type} [Nonempty α] [Nonempty β] (ys : heap_address α) (xs : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) :
    gc_move (ys, xs, a, n, heap, c, limit) =
      let (ys, (xs1, x)) := gc_move (ys, [], a, n, heap, c, limit);
      (ys, APPEND xs xs1, x) := by
  hol4 ⟨⟩ (Cases_on ys
  \\ simp_ [gc_move_def]
  \\ rpt strip_tac
  \\ Cases_on (heap_lookup n' heap)
  \\ simp_ []
  \\ Cases_on x
  \\ simp_ [])

/- HOL4: ∀ys xs a n heap c limit ys3 xs3 a3 n3 heap3 c3.
    gc_move_list (ys,xs,a,n,heap,c,limit) = (let (ys,xs1,x) = gc_move_list (ys,[],a,n,heap,c,limit) in (ys,xs ++ xs1,x)) -/
theorem gc_move_list_ALT {α β γ δ ε φ ζ η : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty φ] [Nonempty ζ] [Nonempty η] (ys : List (heap_address α)) (xs : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (ys3 : γ) (xs3 : δ) (a3 : ε) (n3 : φ) (heap3 : ζ) (c3 : η) :
    gc_move_list (ys, xs, a, n, heap, c, limit) =
      let (ys, (xs1, x)) := gc_move_list (ys, [], a, n, heap, c, limit);
      (ys, APPEND xs xs1, x) := by
  hol4 ⟨ys xs a n heap c limit⟩ (Induct
  \\ simp_tac [gc_move_list_def, APPEND_NIL]
  \\ rpt strip_tac
  \\ once_rewrite_tac [gc_move_ALT]
  \\ pop_assum rewrite_with
  \\ rpt (pairarg_tac
          \\ fs [APPEND_ASSOC]))

/- HOL4: ∀ys xs a n heap c limit ys3 xs3 a3 n3 heap3 c3. gc_move_list (ys,xs,a,n,heap,c,limit) = (ys3,xs3,a3,n3,heap3,c3) ⇒ ∃xs1. xs3 = xs ⧺ xs1 -/
theorem gc_move_list_APPEND_lemma {β α : Type} [Nonempty β] [Nonempty α] (ys : List (heap_address α)) (xs : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (ys3 : List (heap_address α)) (xs3 : List (heap_element α β)) (a3 : Nat) (n3 : Nat) (heap3 : List (heap_element α β)) (c3 : Prop) :
    gc_move_list (ys, xs, a, n, heap, c, limit) = (ys3, xs3, a3, n3, heap3, c3) → ∃ xs1, xs3 = APPEND xs xs1 := by
  hol4 ⟨ys xs a n heap c limit ys3 xs3 a3 n3 heap3 c3⟩ (rpt strip_tac
  \\ pop_mp
  \\ once_rewrite_tac [gc_move_list_ALT]
  \\ fs []
  \\ metis_tac [])

/- HOL4: ∀h1 h2 a n heap c.
    gc_inv (h1,h2,a,n,heap,c,limit) heap0 roots0 ⇒
    ∃h13 a3 n3 heap3 c3.
      gc_move_loop (h1,h2,a,n,heap,c,limit) = (h13,a3,n3,heap3,c3) ∧ heap_map 0 heap ⊑ heap_map 0 heap3 ∧ gc_inv (h13,[],a3,n3,heap3,c3,limit) heap0 roots0 -/
set_option maxHeartbeats 1000000 in
theorem gc_move_loop_thm {β α : Type} [Nonempty β] [Nonempty α] (limit : Nat) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) :
    gc_inv (h1, h2, a, n, heap, c, limit) heap0 roots0 →
      ∃ h13 a3 n3 heap3 c3,
        gc_move_loop (h1, h2, a, n, heap, c, limit) = (h13, a3, n3, heap3, c3) ∧
          SUBMAP (heap_map 0 heap) (heap_map 0 heap3) ∧ gc_inv (h13, [], a3, n3, heap3, c3, limit) heap0 roots0 := by
  hol4 ⟨h1 h2 a n heap c⟩ (completeInduct_on (limit - heap_length h1)
  \\ rpt strip_tac
  \\ fs [PULL_FORALL]
  \\ Cases_on h2
  \\ fs [gc_move_loop_def, SUBMAP_REFL]
  \\ hol_have (isDataElement h) by_ fs [gc_inv_def]
  \\ fs [isDataElement_def]
  \\ hol_have (¬(limit ≤ heap_length h1)) by_
       (fs [gc_inv_def, heap_length_def, SUM_APPEND]
        \\ fs [el_length_def]
        \\ decide_tac)
  \\ hol_have (¬(limit < heap_length (h1 ++ DataElement ys l d::t))) by_
       (fs [gc_inv_def, heap_length_def, SUM_APPEND]
        \\ fs [el_length_def]
        \\ decide_tac)
  \\ fs []
  \\ mp_tac_spec gc_move_list_thm [h1, limit, heap0, roots0, ys, DataElement ys l d::t, a, n, heap, c] mp_tac
  \\ impl_tac
  >- (conj_tac
      \\ fs []
      \\ rpt strip_tac
      \\ qpat_x_assum (∀ x1 x2 x3, bbb) kall_tac
      \\ fs [gc_inv_def]
      \\ hol_have (∃ i, FLOOKUP (heap_map 0 heap) i = some (heap_length h1)) by_
           (fs [FLOOKUP_DEF, BIJ_DEF, SURJ_DEF, heap_map1_def]
            \\ qpat_x_assum (∀ xx, bbb) match_mp_tac
            \\ fs [heap_addresses_APPEND, heap_addresses_def])
      \\ res_tac
      \\ hol_have (¬(heap_length h1 < heap_length h1)) by_ decide_tac
      \\ imp_res_tac NOT_LESS_IMP_heap_lookup
      \\ fs [heap_lookup_def]
      \\ fs [heap_ok_def]
      \\ imp_res_tac heap_lookup_MEM
      \\ res_tac
      \\ imp_res_tac heap_similar_Data_IMP_DataOrForward
      \\ rveq
      \\ fs [reachable_addresses_def]
      \\ asm_exists_tac
      \\ fs []
      \\ once_rewrite_tac [RTC_CASES_RTC_TWICE]
      \\ asm_exists_tac
      \\ fs []
      \\ match_mp_tac RTC_SINGLE
      \\ fs [gc_edge_def]
      \\ asm_exists_tac
      \\ fs [])
  \\ fs []
  \\ strip_tac
  \\ fs [LET_DEF]
  \\ imp_res_tac gc_move_list_APPEND_lemma
  \\ fs []
  \\ fs [AND_IMP_INTRO]
  \\ qpat_x_assum (∀ limit h1 h2, bbb) (qspecl_then [limit, h1 ++ [DataElement (ADDR_MAP (heap_map1 heap3) ys) l d], t ++ xs1, a3, n3, heap3, c3] mp_tac)
  \\ fs []
  \\ reverse impl_tac
  >- (rpt strip_tac
      \\ fs []
      \\ imp_res_tac SUBMAP_TRANS)
  \\ strip_tac
  >- (fs [heap_length_def, el_length_def, SUM_APPEND]
      \\ decide_tac)
  \\ fs [gc_inv_def, EVERY_DEF, EVERY_APPEND]
  \\ fs [GSYM APPEND_ASSOC, APPEND]
  \\ strip_tac
  >- (fs [heap_length_def, SUM_APPEND, el_length_def])
  \\ strip_tac
  >- (fs [isDataElement_def])
  \\ strip_tac
  >- (fs [heap_addresses_APPEND, heap_addresses_def, el_length_def])
  \\ rpt strip_tac
  \\ qpat_x_assum (∀ i j, FLOOKUP (heap_map 0 heap3) i = some j → bbb) (qspecl_then [i, j] mp_tac)
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ Cases_on (j < heap_length h1)
  >- (imp_res_tac LESS_IMP_heap_lookup
      \\ fs []
      \\ fs [heap_length_def, SUM_APPEND]
      \\ rw_ []
      \\ res_tac
      \\ hol_have (False) by_ decide_tac)
  \\ imp_res_tac NOT_LESS_IMP_heap_lookup
  \\ fs []
  \\ fs [heap_lookup_def]
  \\ Cases_on (j ≤ heap_length h1)
  \\ fs []
  >- (fs [heap_length_APPEND]
      \\ rw_ []
      \\ fs [heap_length_def, el_length_def]
      \\ res_tac
      \\ hol_have (False) by_ decide_tac)
  \\ fs [el_length_def]
  \\ hol_have (0 < l+1) by_ decide_tac
  \\ fs []
  \\ Cases_on (j < heap_length h1 + (l + 1))
  \\ fs []
  \\ fs [heap_length_APPEND]
  \\ fs [heap_length_def, el_length_def])

/- HOL4: gc_inv ([],[],0,limit,heap,T,limit) heap roots ⇔ heap_ok heap limit -/
theorem gc_inv_init {β α : Type} [Nonempty β] [Nonempty α] (limit : Nat) (heap : List (heap_element α β)) (roots : List (heap_address α)) :
    gc_inv ([], [], 0, limit, heap, True, limit) heap roots = heap_ok heap limit := by
  hol4 ⟨⟩ (fs [gc_inv_def]
  \\ Cases_on (heap_ok heap limit)
  \\ fs [heap_addresses_def, heap_length_def]
  \\ fs [heap_ok_def]
  \\ imp_res_tac FILTER_LEMMA
  \\ fs [heap_length_def]
  \\ fs [heaps_similar_REFL, heap_map_EMPTY, FLOOKUP_DEF]
  \\ fs [BIJ_DEF, INJ_DEF, SURJ_DEF])

/- HOL4: roots_ok roots heap ∧ heap_ok heap limit ⇒
  ∃heap2 a2 heap3.
    full_gc (roots,heap,limit) = (ADDR_MAP (heap_map1 heap3) roots,heap2,a2,T) ∧
    (∀ptr u. MEM (Pointer ptr u) roots ⇒ ptr ∈ FDOM (heap_map 0 heap3)) ∧
    gc_inv (heap2,[],a2,limit − a2,heap3,T,limit) heap roots -/
theorem full_gc_thm {α β : Type} [Nonempty α] [Nonempty β] (roots : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) :
    roots_ok roots heap ∧ heap_ok heap limit →
      ∃ heap2 a2 heap3,
        full_gc (roots, heap, limit) = (ADDR_MAP (heap_map1 heap3) roots, heap2, a2, True) ∧
          (∀ (ptr : Nat) (u : α),
              MEM (heap_address.Pointer ptr u) roots → IN ptr (FDOM (heap_map 0 heap3))) ∧
            gc_inv (heap2, [], a2, limit - a2, heap3, True, limit) heap roots := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ fs [full_gc_def]
  \\ mp_tac_spec gc_move_list_thm [[], limit, heap, roots, roots, [], 0, limit, heap, True] mp_tac
  \\ fs [gc_inv_init]
  \\ impl_tac
  >- (fs [roots_ok_def]
      \\ rpt strip_tac
      \\ res_tac
      \\ fs [isSomeDataOrForward_def, isSomeDataElement_def]
      \\ fs [reachable_addresses_def]
      \\ asm_exists_tac
      \\ fs [])
  \\ strip_tac
  \\ fs []
  \\ mp_tac_spec gc_move_loop_thm [limit, heap, roots, [], h23, a3, n3, heap3, c3] mp_tac
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ qexists_tac heap3'
  \\ fs []
  \\ hol_have c3' by_ fs [gc_inv_def]
  \\ fs []
  \\ hol_have (n3' = limit - a3') by_
       (fs [gc_inv_def]
        \\ decide_tac)
  \\ hol_have (∀ ptr u, MEM (Pointer ptr u) roots → IN ptr (FDOM (heap_map 0 heap3'))) by_
       (fs [SUBMAP_DEF, heap_map1_def]
        \\ metis_tac [])
  \\ fs []
  \\ reverse (rpt strip_tac)
  >- metis_tac []
  >- (fs [gc_inv_def, APPEND_NIL])
  >- (fs [heap_ok_def])
  >- (fs [gc_inv_def, APPEND_NIL])
  >- (fs [gc_inv_def, APPEND_NIL])
  \\ match_mp_tac ADDR_MAP_EQ
  \\ fs []
  \\ rpt strip_tac
  \\ res_tac
  \\ fs [SUBMAP_DEF, heap_map1_def])

/- HOL4: ∀xs n x j. heap_lookup j xs = SOME x ⇒ n + j ∈ heap_addresses n xs -/
theorem heap_lookup_IMP_heap_addresses_aux {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (n : Nat) (x : heap_element α β) (j : Nat) :
    heap_lookup j xs = some x → IN (n + j) (heap_addresses n xs) := by
  hol4 ⟨xs n x j⟩ (Induct
  \\ fs [heap_lookup_def, heap_addresses_def]
  \\ rw_ []
  \\ res_tac
  \\ pop_assum (qspecl_then [(n + el_length h)] mp_tac)
  \\ hol_have (n + el_length h + (j - el_length h) = n + j) by_ decide_tac
  \\ metis_tac [])

/- HOL4: ∀xs x j. heap_lookup j xs = SOME x ⇒ j ∈ heap_addresses 0 xs -/
theorem heap_lookup_IMP_heap_addresses {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_element α β)) (x : heap_element α β) (j : Nat) :
    heap_lookup j xs = some x → IN j (heap_addresses 0 xs) := by
  simpa using heap_lookup_IMP_heap_addresses_aux xs 0 x j

/- HOL4: roots_ok roots heap ∧ heap_ok heap limit ⇒
  ∃roots2 heap2 a2. full_gc (roots,heap,limit) = (roots2,heap2,heap_length heap2,T) -/
theorem full_gc_LENGTH {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (roots : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) :
    roots_ok roots heap ∧ heap_ok heap limit →
      ∃ (roots2 : List (heap_address α)),
        ∃ (heap2 : List (heap_element α β)),
          ∃ (a2 : γ), full_gc (roots, heap, limit) = (roots2, heap2, heap_length heap2, True) := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac full_gc_thm
  \\ fs []
  \\ rpt strip_tac
  \\ fs [gc_inv_def, APPEND_NIL])

/- HOL4: roots_ok roots heap ∧ heap_ok heap limit ⇒
  ∃roots2 heap2 a2.
    full_gc (roots,heap,limit) = (roots2,heap2,a2,T) ∧ a2 ≤ limit ∧
    roots_ok roots2 (heap2 ++ heap_expand (limit − a2)) ∧ heap_ok (heap2 ++ heap_expand (limit − a2)) limit -/
theorem full_gc_ok {α β : Type} [Nonempty α] [Nonempty β] (roots : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) :
    roots_ok roots heap ∧ heap_ok heap limit →
      ∃ roots2 heap2 a2,
        full_gc (roots, heap, limit) = (roots2, heap2, a2, True) ∧
          a2 ≤ limit ∧
            roots_ok roots2 (APPEND heap2 (heap_expand (limit - a2))) ∧
              heap_ok (APPEND heap2 (heap_expand (limit - a2))) limit := by
  hol4 ⟨⟩ (rpt strip_tac
  \\ mp_tac_spec full_gc_thm [roots, heap, limit] mp_tac
  \\ fs []
  \\ strip_tac
  \\ fs []
  \\ fs [gc_inv_def]
  \\ fs [APPEND_NIL]
  \\ strip_tac
  >- decide_tac
  \\ simp_ [roots_ok_def, heap_ok_def]
  \\ rpt strip_tac
  >- (imp_res_tac MEM_ADDR_MAP
      \\ res_tac
      \\ fs [heap_map1_def]
      \\ hol_have (FLOOKUP (heap_map 0 heap3) y = some ptr) by_ fs [FLOOKUP_DEF]
      \\ res_tac
      \\ fs [isSomeDataElement_def]
      \\ imp_res_tac heap_lookup_EXTEND
      \\ fs [])
  >- (fs [heap_length_APPEND, heap_length_heap_expand]
      \\ decide_tac)
  >- (fs [FILTER_APPEND, EVERY_isDataElement_IMP_LEMMA, APPEND]
      \\ Cases_on ((heap_length (FILTER (fun h => ¬isForwardPointer h) heap3)))
      \\ fs [heap_expand_def, isForwardPointer_def])
  >- (Cases_on ((heap_length (FILTER (fun h => ¬isForwardPointer h) heap3)))
      \\ fs [heap_expand_def, isForwardPointer_def])
  >- (hol_have (∃ j, heap_lookup j heap2 = some (DataElement xs l d)) by_ metis_tac [MEM_IMP_heap_lookup]
      \\ hol_have (∃ i, (FLOOKUP (heap_map 0 heap3) i = some j)) by_
           (imp_res_tac heap_lookup_IMP_heap_addresses
            \\ fs [BIJ_DEF, SURJ_DEF, heap_map1_def, FLOOKUP_DEF]
            \\ res_tac
            \\ fs [])
      \\ res_tac
      \\ pop_mp
      \\ pop_assum kall_tac
      \\ pop_mp
      \\ fs []
      \\ strip_tac
      \\ hol_have (j < heap_length heap2) by_ (imp_res_tac heap_lookup_LESS)
      \\ fs []
      \\ strip_tac
      \\ imp_res_tac MEM_ADDR_MAP
      \\ hol_have (IN y (FDOM (heap_map 0 heap3))) by_ res_tac
      \\ hol_have ((FLOOKUP (heap_map 0 heap3) y = some (heap_map1 heap3 y))) by_ fs [FLOOKUP_DEF, heap_map1_def]
      \\ pop_mp
      \\ fs []
      \\ strip_tac
      \\ qpat_x_assum (∀ i j, bbb) (qspecl_then [y, ptr] mp_tac)
      \\ fs []
      \\ strip_tac
      \\ match_mp_tac isSome_heap_looukp_IMP_APPEND
      \\ fs []
      \\ fs [isSomeDataElement_def])
  \\ Cases_on ((heap_length (FILTER (fun h => ¬isForwardPointer h) heap3)))
  \\ fs [heap_expand_def, isForwardPointer_def])

/- HOL4: roots_ok roots heap ∧ heap_ok heap limit ⇒
  ∃heap2 a2 f.
    full_gc (roots,heap,limit) = (ADDR_MAP (FAPPLY f) roots,heap2,a2,T) ∧ FDOM f = reachable_addresses roots heap ∧
    FRANGE f = {a | isSomeDataElement (heap_lookup a heap2)} ∧
    heap_length heap2 = heap_length (heap_filter (FDOM f) heap) ∧
    gc_related f heap (heap2 ++ heap_expand (limit − a2)) ∧ EVERY isDataElement heap2 -/
theorem full_gc_related {α β : Type} [Nonempty α] [Nonempty β] (roots : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) :
    roots_ok roots heap ∧ heap_ok heap limit →
      ∃ heap2 a2 f,
        full_gc (roots, heap, limit) = (ADDR_MAP (FAPPLY f) roots, heap2, a2, True) ∧
          FDOM f = reachable_addresses roots heap ∧
            (FRANGE f = GSPEC fun a => (a, isSomeDataElement (heap_lookup a heap2))) ∧
              heap_length heap2 = heap_length (heap_filter (FDOM f) heap) ∧
                gc_related f heap (APPEND heap2 (heap_expand (limit - a2))) ∧ EVERY isDataElement heap2 := by
  hol4 ⟨⟩ (strip_tac
  \\ mp_tac_spec full_gc_thm [roots, heap, limit] mp_tac
  \\ simp_ []
  \\ rpt strip_tac
  \\ fs []
  \\ qexists_tac (heap_map 0 heap3)
  \\ hol_have (FAPPLY (heap_map 0 heap3) = heap_map1 heap3) by_ fs [heap_map1_def, FUN_EQ_THM]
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
      \\ hol_have (IN x' (FDOM (heap_map 0 heap3))) by_ res_tac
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
      \\ qpat_x_assum (∀ i, FDOM (heap_map 0 heap3) i → bbb) drule
      \\ fs []
      \\ strip_tac
      \\ first_x_assum irule
      \\ conj_tac
      >- metis_tac []
      \\ fs [heap_map1_def, INJ_DEF, SURJ_DEF]
      \\ res_tac
      \\ imp_res_tac heap_addresses_LESS_heap_length
      \\ fs [])
  \\ strip_tac
  >- (pop_assum kall_tac
      \\ fs [FRANGE_DEF, EXTENSION]
      \\ qpat_x_assum (FAPPLY (heap_map 0 heap3) = bbb) (gsym assume_tac)
      \\ fs [isSomeDataElement_def]
      \\ rw_ []
      \\ eq_tac
      \\ rw_ []
      >- (fs [FLOOKUP_DEF]
          \\ res_tac
          \\ fs [])
      \\ fs [SURJ_DEF]
      \\ first_x_assum match_mp_tac
      \\ imp_res_tac heap_lookup_IMP_heap_addresses)
  \\ strip_tac
  >- (simp_ [Once (GSYM heap_length_heap_filter)]
      \\ match_mp_tac heap_length_heap_filter_eq
      \\ fs [FLOOKUP_DEF, BIJ_DEF]
      \\ asm_exists_tac
      \\ fs []
      \\ fs [FINITE_heap_addresses]
      >- metis_tac [FDOM_FINITE]
      \\ rw_ []
      \\ res_tac
      \\ fs [])
  \\ strip_tac
  >- (fs [INJ_DEF]
      \\ rpt strip_tac
      \\ hol_have (FLOOKUP (heap_map 0 heap3) x = some (heap_map1 heap3 x)) by_ fs [FLOOKUP_DEF]
      \\ res_tac
      \\ fs []
      \\ imp_res_tac heap_lookup_LESS
      \\ imp_res_tac heap_lookup_EXTEND
      \\ fs []
      \\ fs [isSomeDataElement_def])
  \\ (strip_tac
      \\ strip_tac
      \\ strip_tac)
  >- (hol_have (FLOOKUP (heap_map 0 heap3) i = some (heap_map1 heap3 i)) by_ fs [FLOOKUP_DEF]
      \\ res_tac
      \\ fs []
      \\ fs [isSomeDataElement_def])
  \\ (strip_tac
      \\ strip_tac
      \\ strip_tac)
  \\ hol_have (FLOOKUP (heap_map 0 heap3) i = some (heap_map1 heap3 i)) by_ fs [FLOOKUP_DEF]
  \\ res_tac
  \\ fs [APPEND_NIL]
  \\ imp_res_tac heap_lookup_LESS
  \\ imp_res_tac heap_lookup_EXTEND
  \\ fs []
  \\ rpt strip_tac
  \\ fs []
  \\ res_tac)

/- HOL4: gc_move (x,h2,a,n,heap,c,limit) = (x',h2',a',n',heap',T) ⇒ c ∧ (a = b + heap_length h2 ⇒ a' = b + heap_length h2') -/
theorem gc_move_ok {α β : Type} [Nonempty α] [Nonempty β] (x : heap_address α) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (x' : heap_address α) (h2' : List (heap_element α β)) (a' : Nat) (n' : Nat) (heap' : List (heap_element α β)) (b : Nat) :
    gc_move (x, h2, a, n, heap, c, limit) = (x', h2', a', n', heap', True) →
      c ∧ (a = b + heap_length h2 → a' = b + heap_length h2') := by
  hol4 ⟨⟩ (Cases_on x
  \\ fs [gc_move_def]
  \\ Cases_on (heap_lookup n'' heap)
  \\ fs []
  \\ Cases_on x
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rpt strip_tac
  \\ imp_res_tac gc_forward_ptr_ok
  \\ fs [heap_length_APPEND, heap_length_def, el_length_def, ADD_ASSOC]
  \\ gvs [])

/- HOL4: ∀xs h2 a n heap c limit xs' h2' a' n' heap' c'.
    gc_move_list (xs,h2,a,n,heap,c,limit) = (xs',h2',a',n',heap',T) ⇒
    c ∧ (a = b + heap_length h2 ⇒ a' = b + heap_length h2') -/
theorem gc_move_list_ok {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : Nat) (xs : List (heap_address α)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (xs' : List (heap_address α)) (h2' : List (heap_element α β)) (a' : Nat) (n' : Nat) (heap' : List (heap_element α β)) (c' : γ) :
    gc_move_list (xs, h2, a, n, heap, c, limit) = (xs', h2', a', n', heap', True) →
      c ∧ (a = b + heap_length h2 → a' = b + heap_length h2') := by
  hol4 ⟨xs h2 a n heap c limit xs' h2' a' n' heap' c'⟩ (Induct
  \\ simp_tac [gc_move_list_def]
  \\ rpt strip_tac
  \\ pairarg_tac
  \\ pairarg_tac
  \\ rveq
  \\ res_tac
  \\ qpat_x_assum (∀ h2 a, bbb) kall_tac
  \\ metis_tac [gc_move_ok])

/- HOL4: gc_move_loop (h1,h2,a,n,heap,c,limit) = (h1',a',n',heap',T) ⇒ c -/
theorem gc_move_loop_ok {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (h1' : List (heap_element α β)) (a' : Nat) (n' : Nat) (heap' : List (heap_element α β)) :
    gc_move_loop (h1, h2, a, n, heap, c, limit) = (h1', a', n', heap', True) → c := by
  hol4 ⟨h1 h2 a n heap c limit h1' a' n' heap'⟩ (recInduct gc_move_loop_ind
  \\ rpt strip_tac
  \\ fs [gc_move_loop_def]
  \\ every_case_tac
  \\ fs []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ res_tac
  \\ imp_res_tac gc_move_list_ok
  \\ fs [])

/- HOL4: ∀l5 h a n heap c k xs ys a1 xs1 heap1 c1.
    gc_move_list (l5,h,a,n,heap,c,k) = (xs,ys,a1,xs1,heap1,c1) ⇒ LENGTH xs = LENGTH l5 -/
theorem gc_move_list_IMP_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (l5 : List (heap_address α)) (h : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (k : Nat) (xs : List (heap_address α)) (ys : List (heap_element α β)) (a1 : Nat) (xs1 : Nat) (heap1 : List (heap_element α β)) (c1 : Prop) :
    gc_move_list (l5, h, a, n, heap, c, k) = (xs, ys, a1, xs1, heap1, c1) → LENGTH xs = LENGTH l5 := by
  hol4 ⟨l5 h a n heap c k xs ys a1 xs1 heap1 c1⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ rw_ []
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rw_ []
  \\ res_tac
  \\ fs [])

/- HOL4: full_gc (xs,heap,limit) = (roots2,heap2,h,T) ⇒ LENGTH roots2 = LENGTH xs -/
theorem full_gc_IMP_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) (roots2 : List (heap_address α)) (heap2 : List (heap_element α β)) (h : Nat) :
    full_gc (xs, heap, limit) = (roots2, heap2, h, True) → LENGTH roots2 = LENGTH xs := by
  hol4 ⟨⟩ (fs [full_gc_def]
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rw_ []
  \\ imp_res_tac gc_move_list_IMP_LENGTH
  \\ fs [])

/- HOL4: ∀l5 h a n heap c k xs ys a1 xs1 heap1 c1.
    EVERY isDataElement h ∧ gc_move (l5,h,a,n,heap,c,k) = (xs,ys,a1,xs1,heap1,c1) ⇒ EVERY isDataElement ys -/
theorem gc_move_IMP_isDataElement {α β : Type} [Nonempty α] [Nonempty β] (l5 : heap_address α) (h : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (k : Nat) (xs : heap_address α) (ys : List (heap_element α β)) (a1 : Nat) (xs1 : Nat) (heap1 : List (heap_element α β)) (c1 : Prop) :
    EVERY isDataElement h ∧ gc_move (l5, h, a, n, heap, c, k) = (xs, ys, a1, xs1, heap1, c1) → EVERY isDataElement ys := by
  hol4 ⟨l5 h a n heap c k xs ys a1 xs1 heap1 c1⟩ (Cases
  \\ fs [gc_move_def]
  \\ rw_ []
  \\ every_case_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rw_ []
  \\ fs [isDataElement_def])

/- HOL4: ∀l5 h a n heap c k xs ys a1 xs1 heap1 c1.
    EVERY isDataElement h ∧ gc_move_list (l5,h,a,n,heap,c,k) = (xs,ys,a1,xs1,heap1,c1) ⇒ EVERY isDataElement ys -/
theorem gc_move_list_IMP_isDataElement {α β : Type} [Nonempty α] [Nonempty β] (l5 : List (heap_address α)) (h : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (k : Nat) (xs : List (heap_address α)) (ys : List (heap_element α β)) (a1 : Nat) (xs1 : Nat) (heap1 : List (heap_element α β)) (c1 : Prop) :
    EVERY isDataElement h ∧ gc_move_list (l5, h, a, n, heap, c, k) = (xs, ys, a1, xs1, heap1, c1) → EVERY isDataElement ys := by
  hol4 ⟨l5 h a n heap c k xs ys a1 xs1 heap1 c1⟩ (Induct
  \\ fs [gc_move_list_def]
  \\ rw_ []
  \\ pairarg_tac
  \\ fs []
  \\ pairarg_tac
  \\ fs []
  \\ rw_ []
  \\ imp_res_tac gc_move_IMP_isDataElement
  \\ res_tac
  \\ fs [])

/- HOL4: ∀h1 h2 a n heap c limit h1' a' n' heap' c'.
    EVERY isDataElement h1 ∧ EVERY isDataElement h2 ∧ gc_move_loop (h1,h2,a,n,heap,c,limit) = (h1',a',n',heap',T) ⇒
    EVERY isDataElement h1' -/
theorem gc_move_loop_IMP_isDataElement {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (h1' : List (heap_element α β)) (a' : Nat) (n' : Nat) (heap' : List (heap_element α β)) (c' : γ) :
    EVERY isDataElement h1 ∧
        EVERY isDataElement h2 ∧ gc_move_loop (h1, h2, a, n, heap, c, limit) = (h1', a', n', heap', True) →
      EVERY isDataElement h1' := by
  hol4 ⟨h1 h2 a n heap c limit h1' a' n' heap' c'⟩ (recInduct gc_move_loop_ind
  \\ rw_ []
  \\ fs [gc_move_loop_def]
  \\ every_case_tac
  \\ fs []
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ rfs []
  \\ fs [isDataElement_def]
  \\ imp_res_tac gc_move_loop_ok
  \\ fs []
  \\ imp_res_tac gc_move_list_IMP_isDataElement
  \\ fs []
  \\ Cases_on h2''
  \\ fs [isDataElement_def])

/- HOL4: full_gc (roots,heap,limit) = (roots1,heap1,a,T) ⇒ EVERY isDataElement heap1 -/
theorem full_gc_IMP_isDataElement {α β : Type} [Nonempty α] [Nonempty β] (roots : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) (roots1 : List (heap_address α)) (heap1 : List (heap_element α β)) (a : Nat) :
    full_gc (roots, heap, limit) = (roots1, heap1, a, True) → EVERY isDataElement heap1 := by
  hol4 ⟨⟩ (fs [full_gc_def]
  \\ rpt (pairarg_tac
          \\ fs [])
  \\ strip_tac
  \\ rveq
  \\ fs []
  \\ imp_res_tac gc_move_list_IMP_isDataElement
  \\ metis_tac [gc_move_list_IMP_isDataElement, gc_move_loop_IMP_isDataElement, EVERY_DEF])

end copying_gc
