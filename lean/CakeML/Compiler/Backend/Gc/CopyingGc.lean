import CakeML.Compiler.Backend.Gc.CopyingGcDefs
import CakeML.Replay.CopyingGcProofs0

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace copying_gc
open HOL
open gc_shared (ADDR_APPLY ADDR_MAP ForwardPointer Pointer gc_related heap_address heap_addresses heap_element heap_expand heap_filter heap_length heap_lookup heap_map heap_map1 heap_ok isDataElement isSomeDataElement isSomeDataOrForward reachable_addresses roots_ok)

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
    heap_addresses n (APPEND xs [x]) = UNION (heap_addresses n xs) (INSERT (heap_length xs + n) EMPTY) := by replayed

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
                          gc_inv (h1, h23, a3, n3, heap3, c3, limit) heap0 roots0 := by replayed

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
              SUBMAP (heap_map 0 heap) (heap_map 0 heap3) ∧ gc_inv (h1, h23, a3, n3, heap3, c3, limit) heap0 roots0 := by replayed

/- HOL4: gc_move (ys,xs,a,n,heap,c,limit) = (let (ys,xs1,x) = gc_move (ys,[],a,n,heap,c,limit) in (ys,xs ++ xs1,x)) -/
theorem gc_move_ALT {α β : Type} [Nonempty α] [Nonempty β] (ys : heap_address α) (xs : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) :
    gc_move (ys, xs, a, n, heap, c, limit) =
      let (ys, (xs1, x)) := gc_move (ys, [], a, n, heap, c, limit);
      (ys, APPEND xs xs1, x) := by replayed

/- HOL4: ∀ys xs a n heap c limit ys3 xs3 a3 n3 heap3 c3.
    gc_move_list (ys,xs,a,n,heap,c,limit) = (let (ys,xs1,x) = gc_move_list (ys,[],a,n,heap,c,limit) in (ys,xs ++ xs1,x)) -/
theorem gc_move_list_ALT {α β γ δ ε φ ζ η : Type} [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] [Nonempty ε] [Nonempty φ] [Nonempty ζ] [Nonempty η] (ys : List (heap_address α)) (xs : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (ys3 : γ) (xs3 : δ) (a3 : ε) (n3 : φ) (heap3 : ζ) (c3 : η) :
    gc_move_list (ys, xs, a, n, heap, c, limit) =
      let (ys, (xs1, x)) := gc_move_list (ys, [], a, n, heap, c, limit);
      (ys, APPEND xs xs1, x) := by replayed

/- HOL4: ∀ys xs a n heap c limit ys3 xs3 a3 n3 heap3 c3. gc_move_list (ys,xs,a,n,heap,c,limit) = (ys3,xs3,a3,n3,heap3,c3) ⇒ ∃xs1. xs3 = xs ⧺ xs1 -/
theorem gc_move_list_APPEND_lemma {β α : Type} [Nonempty β] [Nonempty α] (ys : List (heap_address α)) (xs : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (ys3 : List (heap_address α)) (xs3 : List (heap_element α β)) (a3 : Nat) (n3 : Nat) (heap3 : List (heap_element α β)) (c3 : Prop) :
    gc_move_list (ys, xs, a, n, heap, c, limit) = (ys3, xs3, a3, n3, heap3, c3) → ∃ xs1, xs3 = APPEND xs xs1 := by replayed

/- HOL4: ∀h1 h2 a n heap c.
    gc_inv (h1,h2,a,n,heap,c,limit) heap0 roots0 ⇒
    ∃h13 a3 n3 heap3 c3.
      gc_move_loop (h1,h2,a,n,heap,c,limit) = (h13,a3,n3,heap3,c3) ∧ heap_map 0 heap ⊑ heap_map 0 heap3 ∧ gc_inv (h13,[],a3,n3,heap3,c3,limit) heap0 roots0 -/
theorem gc_move_loop_thm {β α : Type} [Nonempty β] [Nonempty α] (limit : Nat) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) :
    gc_inv (h1, h2, a, n, heap, c, limit) heap0 roots0 →
      ∃ h13 a3 n3 heap3 c3,
        gc_move_loop (h1, h2, a, n, heap, c, limit) = (h13, a3, n3, heap3, c3) ∧
          SUBMAP (heap_map 0 heap) (heap_map 0 heap3) ∧ gc_inv (h13, [], a3, n3, heap3, c3, limit) heap0 roots0 := by replayed

/- HOL4: gc_inv ([],[],0,limit,heap,T,limit) heap roots ⇔ heap_ok heap limit -/
theorem gc_inv_init {β α : Type} [Nonempty β] [Nonempty α] (limit : Nat) (heap : List (heap_element α β)) (roots : List (heap_address α)) :
    gc_inv ([], [], 0, limit, heap, True, limit) heap roots = heap_ok heap limit := by replayed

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
            gc_inv (heap2, [], a2, limit - a2, heap3, True, limit) heap roots := by replayed

/- HOL4: roots_ok roots heap ∧ heap_ok heap limit ⇒
  ∃roots2 heap2 a2. full_gc (roots,heap,limit) = (roots2,heap2,heap_length heap2,T) -/
theorem full_gc_LENGTH {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (roots : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) :
    roots_ok roots heap ∧ heap_ok heap limit →
      ∃ (roots2 : List (heap_address α)),
        ∃ (heap2 : List (heap_element α β)),
          ∃ (a2 : γ), full_gc (roots, heap, limit) = (roots2, heap2, heap_length heap2, True) := by replayed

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
              heap_ok (APPEND heap2 (heap_expand (limit - a2))) limit := by replayed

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
                gc_related f heap (APPEND heap2 (heap_expand (limit - a2))) ∧ EVERY isDataElement heap2 := by replayed

/- HOL4: gc_move (x,h2,a,n,heap,c,limit) = (x',h2',a',n',heap',T) ⇒ c ∧ (a = b + heap_length h2 ⇒ a' = b + heap_length h2') -/
theorem gc_move_ok {α β : Type} [Nonempty α] [Nonempty β] (x : heap_address α) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (x' : heap_address α) (h2' : List (heap_element α β)) (a' : Nat) (n' : Nat) (heap' : List (heap_element α β)) (b : Nat) :
    gc_move (x, h2, a, n, heap, c, limit) = (x', h2', a', n', heap', True) →
      c ∧ (a = b + heap_length h2 → a' = b + heap_length h2') := by replayed

/- HOL4: ∀xs h2 a n heap c limit xs' h2' a' n' heap' c'.
    gc_move_list (xs,h2,a,n,heap,c,limit) = (xs',h2',a',n',heap',T) ⇒
    c ∧ (a = b + heap_length h2 ⇒ a' = b + heap_length h2') -/
theorem gc_move_list_ok {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (b : Nat) (xs : List (heap_address α)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (xs' : List (heap_address α)) (h2' : List (heap_element α β)) (a' : Nat) (n' : Nat) (heap' : List (heap_element α β)) (c' : γ) :
    gc_move_list (xs, h2, a, n, heap, c, limit) = (xs', h2', a', n', heap', True) →
      c ∧ (a = b + heap_length h2 → a' = b + heap_length h2') := by replayed

/- HOL4: gc_move_loop (h1,h2,a,n,heap,c,limit) = (h1',a',n',heap',T) ⇒ c -/
theorem gc_move_loop_ok {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (h1' : List (heap_element α β)) (a' : Nat) (n' : Nat) (heap' : List (heap_element α β)) :
    gc_move_loop (h1, h2, a, n, heap, c, limit) = (h1', a', n', heap', True) → c := by replayed

/- HOL4: ∀l5 h a n heap c k xs ys a1 xs1 heap1 c1.
    gc_move_list (l5,h,a,n,heap,c,k) = (xs,ys,a1,xs1,heap1,c1) ⇒ LENGTH xs = LENGTH l5 -/
theorem gc_move_list_IMP_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (l5 : List (heap_address α)) (h : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (k : Nat) (xs : List (heap_address α)) (ys : List (heap_element α β)) (a1 : Nat) (xs1 : Nat) (heap1 : List (heap_element α β)) (c1 : Prop) :
    gc_move_list (l5, h, a, n, heap, c, k) = (xs, ys, a1, xs1, heap1, c1) → LENGTH xs = LENGTH l5 := by replayed

/- HOL4: full_gc (xs,heap,limit) = (roots2,heap2,h,T) ⇒ LENGTH roots2 = LENGTH xs -/
theorem full_gc_IMP_LENGTH {α β : Type} [Nonempty α] [Nonempty β] (xs : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) (roots2 : List (heap_address α)) (heap2 : List (heap_element α β)) (h : Nat) :
    full_gc (xs, heap, limit) = (roots2, heap2, h, True) → LENGTH roots2 = LENGTH xs := by replayed

/- HOL4: ∀l5 h a n heap c k xs ys a1 xs1 heap1 c1.
    EVERY isDataElement h ∧ gc_move (l5,h,a,n,heap,c,k) = (xs,ys,a1,xs1,heap1,c1) ⇒ EVERY isDataElement ys -/
theorem gc_move_IMP_isDataElement {α β : Type} [Nonempty α] [Nonempty β] (l5 : heap_address α) (h : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (k : Nat) (xs : heap_address α) (ys : List (heap_element α β)) (a1 : Nat) (xs1 : Nat) (heap1 : List (heap_element α β)) (c1 : Prop) :
    EVERY isDataElement h ∧ gc_move (l5, h, a, n, heap, c, k) = (xs, ys, a1, xs1, heap1, c1) → EVERY isDataElement ys := by replayed

/- HOL4: ∀l5 h a n heap c k xs ys a1 xs1 heap1 c1.
    EVERY isDataElement h ∧ gc_move_list (l5,h,a,n,heap,c,k) = (xs,ys,a1,xs1,heap1,c1) ⇒ EVERY isDataElement ys -/
theorem gc_move_list_IMP_isDataElement {α β : Type} [Nonempty α] [Nonempty β] (l5 : List (heap_address α)) (h : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (k : Nat) (xs : List (heap_address α)) (ys : List (heap_element α β)) (a1 : Nat) (xs1 : Nat) (heap1 : List (heap_element α β)) (c1 : Prop) :
    EVERY isDataElement h ∧ gc_move_list (l5, h, a, n, heap, c, k) = (xs, ys, a1, xs1, heap1, c1) → EVERY isDataElement ys := by replayed

/- HOL4: ∀h1 h2 a n heap c limit h1' a' n' heap' c'.
    EVERY isDataElement h1 ∧ EVERY isDataElement h2 ∧ gc_move_loop (h1,h2,a,n,heap,c,limit) = (h1',a',n',heap',T) ⇒
    EVERY isDataElement h1' -/
theorem gc_move_loop_IMP_isDataElement {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (a : Nat) (n : Nat) (heap : List (heap_element α β)) (c : Prop) (limit : Nat) (h1' : List (heap_element α β)) (a' : Nat) (n' : Nat) (heap' : List (heap_element α β)) (c' : γ) :
    EVERY isDataElement h1 ∧
        EVERY isDataElement h2 ∧ gc_move_loop (h1, h2, a, n, heap, c, limit) = (h1', a', n', heap', True) →
      EVERY isDataElement h1' := by replayed

/- HOL4: full_gc (roots,heap,limit) = (roots1,heap1,a,T) ⇒ EVERY isDataElement heap1 -/
theorem full_gc_IMP_isDataElement {α β : Type} [Nonempty α] [Nonempty β] (roots : List (heap_address α)) (heap : List (heap_element α β)) (limit : Nat) (roots1 : List (heap_address α)) (heap1 : List (heap_element α β)) (a : Nat) :
    full_gc (roots, heap, limit) = (roots1, heap1, a, True) → EVERY isDataElement heap1 := by replayed

end copying_gc
