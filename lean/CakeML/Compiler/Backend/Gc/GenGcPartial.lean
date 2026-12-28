import CakeML.Compiler.Backend.Gc.GenGcPartialDefs
import CakeML.Replay.GenGcPartialProofs1

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace gen_gc_partial
open HOL
open gc_shared (ADDR_MAP DataElement Pointer el_length gc_forward_ptr gc_related gc_state heap_address heap_element heap_expand heap_length heap_lookup heap_ok heap_restrict heap_segment heap_split isDataElement isForwardPointer isSomeDataElement roots_ok)
open gen_gc (gc_move gc_move_data gc_move_list gen_gc gen_gc_conf)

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
              gc_state.r2 state1 = gc_state.r2 state ∧ gc_state.r1 state1 = gc_state.r1 state := by replayed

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
                gc_state.r2 state1 = gc_state.r2 state ∧ gc_state.r1 state1 = gc_state.r1 state := by replayed

/- HOL4: ∀conf state state1.
    gc_move_data conf state = state1 ⇒
    state1.old = state.old ∧ state1.r1 = state.r1 ∧ state1.r2 = state.r2 ∧ state1.r3 = state.r3 ∧ state1.r4 = state.r4 -/
theorem gc_move_data_IMP {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf α) (state : gc_state β α) (state1 : gc_state β α) :
    gc_move_data conf state = state1 →
      gc_state.old state1 = gc_state.old state ∧
        gc_state.r1 state1 = gc_state.r1 state ∧
          gc_state.r2 state1 = gc_state.r2 state ∧
            gc_state.r3 state1 = gc_state.r3 state ∧ gc_state.r4 state1 = gc_state.r4 state := by replayed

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
              ∀ (ptr : Nat), isSomeDataElement (heap_lookup ptr refs) → isSomeDataElement (heap_lookup ptr refs1) := by replayed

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
    heap_length (to_gen_heap_list conf xs) = heap_length xs := by replayed

/- HOL4: ∀xs ys. has_old_ptr conf (xs ⧺ ys) = has_old_ptr conf xs ∪ has_old_ptr conf ys -/
theorem has_old_ptr_APPEND {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    has_old_ptr conf (APPEND xs ys) = UNION (has_old_ptr conf xs) (has_old_ptr conf ys) := by replayed

/- HOL4: has_old_ptr conf [DataElement xs x1 x2] = all_old_ptrs conf xs -/
theorem has_old_ptr_simp {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf α) (xs : List (heap_address β)) (x1 : Nat) (x2 : γ) :
    has_old_ptr conf [heap_element.DataElement xs x1 x2] = all_old_ptrs conf xs := by replayed

/- HOL4: ∀h2. heap_length (to_gen_heap_list conf h2) = heap_length h2 -/
theorem heap_length_to_gen_heap_list {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (h2 : List (heap_element α β)) :
    heap_length (to_gen_heap_list conf h2) = heap_length h2 := by replayed

/- HOL4: ∀x. el_length x ≠ 0 -/
theorem el_length_not_zero {α β : Type} [Nonempty α] [Nonempty β] (x : heap_element α β) : ¬el_length x = 0 := by replayed

/- HOL4: ∀h1 h2. heap_split (heap_length h1) (h1 ++ h2) = SOME (h1,h2) -/
theorem heap_split_length {α β : Type} [Nonempty α] [Nonempty β] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) :
    heap_split (heap_length h1) (APPEND h1 h2) = some (h1, h2) := by replayed

/- HOL4: heap_segment (heap_length h1,heap_length h1 + heap_length h2) (h1 ⧺ h2 ⧺ h3) = SOME (h1,h2,h3) -/
theorem heap_segment_length {β α : Type} [Nonempty β] [Nonempty α] (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (h3 : List (heap_element α β)) :
    heap_segment (heap_length h1, heap_length h1 + heap_length h2) (APPEND (APPEND h1 h2) h3) = some (h1, h2, h3) := by replayed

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
          SUBSET (all_old_ptrs conf [ptr']) (all_old_ptrs conf [ptr]) := by replayed

/- HOL4: ∀n h m a ok h' ok'. gc_forward_ptr n h m a ok = (h',ok') ⇒ heap_length h = heap_length h' -/
theorem gc_forward_ptr_heap_length {α β : Type} [Nonempty α] [Nonempty β] (n : Nat) (h : List (heap_element α β)) (m : Nat) (a : α) (ok : Prop) (h' : List (heap_element α β)) (ok' : Prop) :
    gc_forward_ptr n h m a ok = (h', ok') → heap_length h = heap_length h' := by replayed

/- HOL4: gc_move conf state h = (x,state') ⇒ heap_length state.heap = heap_length state'.heap -/
theorem gc_move_heap_length {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (state : gc_state α β) (h : heap_address α) (x : heap_address α) (state' : gc_state α β) :
    gc_move conf state h = (x, state') → heap_length (gc_state.heap state) = heap_length (gc_state.heap state') := by replayed

/- HOL4: ∀h x state state'. gc_move_list conf state h = (x,state') ⇒ heap_length state.heap = heap_length state'.heap -/
theorem gc_move_list_heap_length {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (h : List (heap_address α)) (x : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state h = (x, state') → heap_length (gc_state.heap state) = heap_length (gc_state.heap state') := by replayed

/- HOL4: ∀h x state state'. gc_move_ref_list conf state h = (x,state') ⇒ heap_length state.heap = heap_length state'.heap -/
theorem gc_move_ref_list_heap_length {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (h : List (heap_element α β)) (x : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state h = (x, state') → heap_length (gc_state.heap state) = heap_length (gc_state.heap state') := by replayed

/- HOL4: gc_move conf state x = (x',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_ok' {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (state : gc_state α β) (x : heap_address α) (x' : heap_address α) (state' : gc_state α β) :
    gc_move conf state x = (x', state') ∧ gc_state.ok state' → gc_state.ok state := by replayed

/- HOL4: gc_move conf state x = (x',state') ∧ state'.ok ∧ (∀ptr' u. x = Pointer ptr' u ⇒ ptr' < heap_length state.heap) ⇒
  state.ok -/
theorem gc_move_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (state : gc_state α β) (x : heap_address α) (x' : heap_address α) (state' : gc_state α β) :
    (gc_move conf state x = (x', state') ∧
        gc_state.ok state' ∧
          ∀ (ptr' : Nat) (u : α), x = heap_address.Pointer ptr' u → ptr' < heap_length (gc_state.heap state)) →
      gc_state.ok state := by replayed

/- HOL4: ∀xs xs' state state'. gc_move_list conf state xs = (xs',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_list_ok' {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') ∧ gc_state.ok state' → gc_state.ok state := by replayed

/- HOL4: ∀xs xs' state state'.
    gc_move_list conf state xs = (xs',state') ∧ state'.ok ∧
    (∀ptr' u. MEM (Pointer ptr' u) xs ⇒ ptr' < heap_length state.heap) ⇒
    state.ok -/
theorem gc_move_list_ok {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    (gc_move_list conf state xs = (xs', state') ∧
        gc_state.ok state' ∧
          ∀ (ptr' : Nat) (u : α),
            MEM (heap_address.Pointer ptr' u) xs → ptr' < heap_length (gc_state.heap state)) →
      gc_state.ok state := by replayed

/- HOL4: ∀xs xs' state state'. gc_move_ref_list conf state xs = (xs',state') ∧ state'.ok ⇒ state.ok -/
theorem gc_move_ref_list_ok' {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (xs' : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state xs = (xs', state') ∧ gc_state.ok state' → gc_state.ok state := by replayed

/- HOL4: ∀conf state state'. gc_move_data conf state = state' ∧ state'.ok ⇒ state.ok -/
theorem gc_move_data_ok' {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf α) (state : gc_state β α) (state' : gc_state β α) :
    gc_move_data conf state = state' ∧ gc_state.ok state' → gc_state.ok state := by replayed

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
          SUBSET (all_old_ptrs conf ptr') (all_old_ptrs conf ptr) := by replayed

/- HOL4: ∀conf state0 xs ys roots' state'.
    gc_move_list conf state0 (xs ⧺ ys) = (roots',state') ⇒
    ∃roots1 roots2 state1. gc_move_list conf state0 xs = (roots1,state1) ∧ gc_move_list conf state1 ys = (roots2,state') ∧ roots' = roots1 ⧺ roots2 -/
theorem gc_move_list_APPEND {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_conf α) (state0 : gc_state β α) (xs : List (heap_address β)) (ys : List (heap_address β)) (roots' : List (heap_address β)) (state' : gc_state β α) :
    gen_gc.gc_move_list conf state0 (APPEND xs ys) = (roots', state') →
      ∃ roots1 roots2 state1,
        gen_gc.gc_move_list conf state0 xs = (roots1, state1) ∧
          gen_gc.gc_move_list conf state1 ys = (roots2, state') ∧ roots' = APPEND roots1 roots2 := by replayed

/- HOL4: heap_restrict gen_start refs_start [] = [] -/
theorem heap_restrict_NIL {α β : Type} [Nonempty α] [Nonempty β] (gen_start : Nat) (refs_start : Nat) :
    (heap_restrict gen_start refs_start [] : List (heap_element α β)) = [] := by replayed

/- HOL4: to_gen_heap conf [] = [] -/
theorem to_gen_heap_NIL {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) :
    (to_gen_heap conf [] : List (heap_element (data_sort (heap_address α) α) β)) = [] := by replayed

/- HOL4: to_gen_heap_list conf [] = [] -/
theorem to_gen_heap_list_NIL {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) :
    (to_gen_heap_list conf [] : List (heap_element (data_sort (heap_address α) α) β)) = [] := by replayed

/- HOL4: ∀refs state conf. (gc_move_data conf (state with r1 := refs)).r1 = refs -/
theorem gc_move_data_r1 {β α : Type} [Nonempty β] [Nonempty α] (refs : List (heap_element α β)) (state : gc_state α β) (conf : gen_gc_partial_conf β) :
    gc_state.r1 (gc_move_data conf { state with r1 := refs }) = refs := by replayed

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
          state1' = to_gen_state conf state1 ∧ SUBSET (has_old_ptr conf refs1) (has_old_ptr conf refs0) := by replayed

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
    gc_move_data conf { state' with r1 := refs' } = state1 → gc_state.r1 state1 = refs' := by replayed

/- HOL4: ∀h. el_length (to_gen_heap_element conf h) = el_length h -/
theorem el_length_to_gen_heap_element {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (h : heap_element α β) :
    el_length (to_gen_heap_element conf h) = el_length h := by replayed

/- HOL4: ∀x y. to_gen_heap_address conf x = to_gen_heap_address conf y ⇒ x = y -/
theorem to_gen_heap_address_11 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (x : heap_address α) (y : heap_address α) :
    to_gen_heap_address conf x = to_gen_heap_address conf y → x = y := by replayed

/- HOL4: ∀x y. MAP (to_gen_heap_address conf) x = MAP (to_gen_heap_address conf) y ⇔ x = y -/
theorem MAP_to_gen_heap_address_11 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (x : List (heap_address α)) (y : List (heap_address α)) :
    (MAP (to_gen_heap_address conf) x = MAP (to_gen_heap_address conf) y) = (x = y) := by replayed

/- HOL4: ∀x a ptr d ok x' ok'.
    gc_forward_ptr a x ptr d ok = (x',ok') ⇒ (MEM (DataElement xs l dd) x ⇔ MEM (DataElement xs l dd) x' ∨ heap_lookup a x = SOME (DataElement xs l dd)) -/
theorem gc_forward_ptr_data_pres {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_address α)) (l : Nat) (dd : β) (x : List (heap_element α β)) (a : Nat) (ptr : Nat) (d : α) (ok : Prop) (x' : List (heap_element α β)) (ok' : Prop) :
    gc_forward_ptr a x ptr d ok = (x', ok') →
      MEM (heap_element.DataElement xs l dd) x =
        (MEM (heap_element.DataElement xs l dd) x' ∨
          heap_lookup a x = some (heap_element.DataElement xs l dd)) := by replayed

/- HOL4: gc_move conf state x = (x1,state1) ⇒ (MEM (DataElement xs l dd) (state1.heap ⧺ state1.h2) ⇔ MEM (DataElement xs l dd) (state.heap ⧺ state.h2)) -/
theorem gc_move_data_pres {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (state : gc_state α β) (x : heap_address α) (x1 : heap_address α) (state1 : gc_state α β) (xs : List (heap_address α)) (l : Nat) (dd : β) :
    gc_move conf state x = (x1, state1) →
      MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state1) (gc_state.h2 state1)) =
        MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state) (gc_state.h2 state)) := by replayed

/- HOL4: ∀x conf state x1 state1 xs l dd.
    gc_move_list conf state x = (x1,state1) ⇒ (MEM (DataElement xs l dd) (state1.heap ⧺ state1.h2) ⇔ MEM (DataElement xs l dd) (state.heap ⧺ state.h2)) -/
theorem gc_move_list_data_pres {β α : Type} [Nonempty β] [Nonempty α] (x : List (heap_address α)) (conf : gen_gc_partial_conf β) (state : gc_state α β) (x1 : List (heap_address α)) (state1 : gc_state α β) (xs : List (heap_address α)) (l : Nat) (dd : β) :
    gc_move_list conf state x = (x1, state1) →
      MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state1) (gc_state.h2 state1)) =
        MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state) (gc_state.h2 state)) := by replayed

/- HOL4: ∀x conf state x1 state1 xs l dd.
    gc_move_ref_list conf state x = (x1,state1) ⇒ (MEM (DataElement xs l dd) (state1.heap ⧺ state1.h2) ⇔ MEM (DataElement xs l dd) (state.heap ⧺ state.h2)) -/
theorem gc_move_ref_list_data_pres {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (x : List (heap_element α β)) (conf : gen_gc_partial_conf γ) (state : gc_state α γ) (x1 : List (heap_element α β)) (state1 : gc_state α γ) (xs : List (heap_address α)) (l : Nat) (dd : γ) :
    gc_move_ref_list conf state x = (x1, state1) →
      MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state1) (gc_state.h2 state1)) =
        MEM (heap_element.DataElement xs l dd) (APPEND (gc_state.heap state) (gc_state.h2 state)) := by replayed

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
      sim_inv conf heap0 state' ∧ state1' = to_gen_state conf state' := by replayed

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
      (xs, { s with r2 := [], r1 := refs }) := by replayed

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
      (xs, { s with r2 := [], r1 := refs }) := by replayed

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
    gc_move_data conf { state with r2 := [], r1 := refs } = { gc_move_data conf state with r2 := [], r1 := refs } := by replayed

/- HOL4: ∀conf state. (gc_move_data conf state).ok ⇒ (gc_move_data conf state).h2 = [] -/
theorem gc_move_data_h2 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf α) (state : gc_state β α) :
    gc_state.ok (gc_move_data conf state) → gc_state.h2 (gc_move_data conf state) = [] := by replayed

/- HOL4: ∀h x state state'. gc_move_ref_list conf state h = (x,state') ⇒ heap_length state.heap = heap_length state'.heap -/
theorem gc_move_ref_list_heap_length_2 {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (h : List (heap_element α β)) (x : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state h = (x, state') → heap_length (gc_state.heap state) = heap_length (gc_state.heap state') := by replayed

/- HOL4: (gc_move_data conf state).r1 = state.r1 -/
theorem gc_move_data_r1_3 {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (state : gc_state α β) :
    gc_state.r1 (gc_move_data conf state) = gc_state.r1 state := by replayed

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
        new_state = to_gen_state conf state1 ∧ sim_inv conf heap0 state1 ∧ gc_state.h2 state1 = [] ∧ gc_state.ok state1 := by replayed

/- HOL4: ∀heap conf. FINITE (f_old_ptrs conf heap) -/
theorem f_old_ptrs_finite {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element α β)) (conf : gen_gc_partial_conf γ) :
    FINITE (f_old_ptrs conf heap) := by replayed

/- HOL4: ∀heap conf. FINITE {a | isSomeDataElement (heap_lookup a heap) ∧ (a < conf.gen_start ∨ conf.refs_start ≤ a)} -/
theorem f_old_ptrs_finite_open {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (heap : List (heap_element α β)) (conf : gen_gc_partial_conf γ) :
    FINITE
      (GSPEC fun a =>
        (a,
          isSomeDataElement (heap_lookup a heap) ∧
            (a < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ a))) := by replayed

/- HOL4: ∀a c b d. a ⧺ b = c ⧺ d ∧ LENGTH a = LENGTH c ⇒ a = c ∧ b = d -/
theorem APPEND_LENGTH_IMP {α : Type} [Nonempty α] (a : List α) (c : List α) (b : List α) (d : List α) :
    APPEND a b = APPEND c d ∧ LENGTH a = LENGTH c → a = c ∧ b = d := by replayed

/- HOL4: ∀left right heap. roots_ok (left ⧺ right) heap ⇒ roots_ok left heap ∧ roots_ok right heap -/
theorem roots_ok_APPEND {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (left : List (heap_address α)) (right : List (heap_address α)) (heap : List (heap_element β γ)) :
    roots_ok (APPEND left right) heap → roots_ok left heap ∧ roots_ok right heap := by replayed

/- HOL4: ∀h t. roots_ok (h::t) heap ⇒ roots_ok t heap -/
theorem roots_ok_CONS {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (heap : List (heap_element β γ)) (h : heap_address α) (t : List (heap_address α)) :
    roots_ok (h :: t) heap → roots_ok t heap := by replayed

/- HOL4: ∀n heap. isSomeDataElement (heap_lookup n (to_gen_heap_list conf heap)) ⇔ isSomeDataElement (heap_lookup n heap) -/
theorem isSomeDataElement_to_gen_heap_list {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (n : Nat) (heap : List (heap_element α β)) :
    isSomeDataElement (heap_lookup n (to_gen_heap_list conf heap)) = isSomeDataElement (heap_lookup n heap) := by replayed

/- HOL4: ∀n heap.
    isSomeDataElement (heap_lookup n (MAP (to_gen_heap_element conf) heap)) ⇔ isSomeDataElement (heap_lookup n heap) -/
theorem isSomeDataElement_to_gen_heap_element {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (n : Nat) (heap : List (heap_element α β)) :
    isSomeDataElement (heap_lookup n (MAP (to_gen_heap_element conf) heap)) = isSomeDataElement (heap_lookup n heap) := by replayed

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
                gen_gc_partial_conf.gen_start conf ≤ ptr' ∧ ptr' < gen_gc_partial_conf.refs_start conf := by replayed

/- HOL4: ∀roots.
    MEM (Pointer ptr u) (to_gen_roots conf roots) ⇒
    ∃ptr' u'. MEM (Pointer ptr' u') roots ∧ ptr = ptr' − conf.gen_start ∧ u = Real u' ∧ conf.gen_start ≤ ptr' ∧ ptr' < conf.refs_start -/
theorem MEM_to_gen_roots_IMP_MEM {β α : Type} [Nonempty β] [Nonempty α] (ptr : Nat) (u : data_sort (heap_address α) α) (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) :
    MEM (heap_address.Pointer ptr u) (to_gen_roots conf roots) →
      ∃ ptr' u',
        MEM (heap_address.Pointer ptr' u') roots ∧
          ptr = ptr' - gen_gc_partial_conf.gen_start conf ∧
            u = data_sort.Real u' ∧ gen_gc_partial_conf.gen_start conf ≤ ptr' ∧ ptr' < gen_gc_partial_conf.refs_start conf := by replayed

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
        (MAP (to_gen_heap_element conf) heap_current) := by replayed

/- HOL4: ∀h2. heap_length (MAP (to_gen_heap_element conf) h2) = heap_length h2 -/
theorem heap_length_to_gen_heap_element {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (h2 : List (heap_element α β)) :
    heap_length (MAP (to_gen_heap_element conf) h2) = heap_length h2 := by replayed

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
                  ptr' < gen_gc_partial_conf.refs_start conf ∧ gen_gc_partial_conf.gen_start conf ≤ ptr' := by replayed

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
      heap_ok (MAP (to_gen_heap_element conf) heap_current) (gen_gc_conf.limit (to_gen_conf conf)) := by replayed

/- HOL4: (∀i. i ∈ FDOM f ⇒ isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) ⇒
  (x ∈ FDOM (new_f f conf heap) ⇔
   if x < conf.gen_start ∨ conf.refs_start ≤ x then isSomeDataElement (heap_lookup x heap) else x ∈ IMAGE ($+ conf.gen_start) (FDOM f)) -/
theorem new_f_FDOM {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (f : fmap Nat Nat) (conf : gen_gc_partial_conf γ) (heap : List (heap_element α β)) (x : Nat) :
    (∀ (i : Nat), IN i (FDOM f) → isSomeDataElement (heap_lookup (i + gen_gc_partial_conf.gen_start conf) heap)) →
      IN x (FDOM (new_f f conf heap)) =
        if x < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ x then
          isSomeDataElement (heap_lookup x heap)
        else IN x (IMAGE (HAdd.hAdd (gen_gc_partial_conf.gen_start conf)) (FDOM f)) := by replayed

/- HOL4: x ∈ FDOM (new_f f conf heap) ∧ (∀i. i ∈ FDOM f ⇒ isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) ⇒
  (new_f f conf heap)⟨x⟩ = if x < conf.gen_start ∨ conf.refs_start ≤ x then x else conf.gen_start + f⟨x − conf.gen_start⟩ -/
theorem new_f_FAPPLY {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (x : Nat) (f : fmap Nat Nat) (conf : gen_gc_partial_conf α) (heap : List (heap_element β γ)) :
    (IN x (FDOM (new_f f conf heap)) ∧
        ∀ (i : Nat), IN i (FDOM f) → isSomeDataElement (heap_lookup (i + gen_gc_partial_conf.gen_start conf) heap)) →
      FAPPLY (new_f f conf heap) x =
        if x < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ x then x
        else gen_gc_partial_conf.gen_start conf + FAPPLY f (x - gen_gc_partial_conf.gen_start conf) := by replayed

/- HOL4: ¬isSomeDataElement (heap_lookup x (heap_expand n)) -/
theorem isSomeDataElement_heap_lookup_heap_expand {α β : Type} [Nonempty α] [Nonempty β] (x : Nat) (n : Nat) :
    ¬isSomeDataElement (heap_lookup x (heap_expand n) : Option (heap_element α β)) := by replayed

/- HOL4: ∀i ys.
    partial_gc conf (roots,heap) = (roots1,state1) ∧ gen_inv conf heap ∧ heap_lookup i heap = SOME (DataElement xs l d) ∧ i < conf.gen_start ⇒
    heap_lookup i (state1.old ⧺ ys) = SOME (DataElement xs l d) -/
theorem heap_lookup_old_IMP {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) (xs : List (heap_address α)) (l : Nat) (d : β) (i : Nat) (ys : List (heap_element α β)) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        gen_inv conf heap ∧
          heap_lookup i heap = some (heap_element.DataElement xs l d) ∧ i < gen_gc_partial_conf.gen_start conf →
      heap_lookup i (APPEND (gc_state.old state1) ys) = some (heap_element.DataElement xs l d) := by replayed

/- HOL4: ∀ys.
    partial_gc conf (roots,heap) = (roots1,state1) ∧ gen_inv conf heap ∧ isSomeDataElement (heap_lookup x heap) ∧ x < conf.gen_start ⇒
    isSomeDataElement (heap_lookup x (state1.old ⧺ ys)) -/
theorem heap_lookup_old_IMP_ALT {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) (heap : List (heap_element α β)) (roots1 : List (heap_address α)) (state1 : gc_state α β) (x : Nat) (ys : List (heap_element α β)) :
    partial_gc conf (roots, heap) = (roots1, state1) ∧
        gen_inv conf heap ∧ isSomeDataElement (heap_lookup x heap) ∧ x < gen_gc_partial_conf.gen_start conf →
      isSomeDataElement (heap_lookup x (APPEND (gc_state.old state1) ys)) := by replayed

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
          some (heap_element.DataElement xs1 l d) := by replayed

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
            (gc_state.r1 state1))) := by replayed

/- HOL4: (∀x u. MEM (Pointer x u) xs ⇒ x = f x) ⇒ xs = ADDR_MAP f xs -/
theorem ADDR_MAP_ID {α : Type} [Nonempty α] (xs : List (heap_address α)) (f : Nat → Nat) :
    (∀ (x : Nat) (u : α), MEM (heap_address.Pointer x u) xs → x = f x) → xs = ADDR_MAP f xs := by replayed

/- HOL4: ∀n m i x. heap_segment (n,m) heap = SOME (heap_old,heap_current,heap_refs) ∧ n ≤ m ∧ i < n ∧ heap_lookup i heap = SOME x ⇒ MEM x heap_old -/
theorem MEM_heap_old {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (heap_old : List (heap_element α β)) (heap_current : List (heap_element α β)) (heap_refs : List (heap_element α β)) (n : Nat) (m : Nat) (i : Nat) (x : heap_element α β) :
    heap_segment (n, m) heap = some (heap_old, heap_current, heap_refs) ∧ n ≤ m ∧ i < n ∧ heap_lookup i heap = some x →
      MEM x heap_old := by replayed

/- HOL4: ∀xs. FILTER isForwardPointer (to_gen_heap_list conf xs) = [] ⇒ FILTER isForwardPointer xs = [] -/
theorem FILTER_isForward_to_gen {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) :
    FILTER isForwardPointer (to_gen_heap_list conf xs) = [] → FILTER isForwardPointer xs = [] := by replayed

/- HOL4: ∀xs ptr conf ys l d. heap_lookup ptr (to_gen_heap_list conf xs) = SOME (DataElement ys l d) ⇒ isSomeDataElement (heap_lookup ptr xs) -/
theorem isSomeData_to_gen_heap_IMP {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (xs : List (heap_element α β)) (ptr : Nat) (conf : gen_gc_partial_conf γ) (ys : List (heap_address (data_sort (heap_address α) α))) (l : Nat) (d : β) :
    heap_lookup ptr (to_gen_heap_list conf xs) = some (heap_element.DataElement ys l d) →
      isSomeDataElement (heap_lookup ptr xs) := by replayed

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
      FILTER isForwardPointer refs1 = [] := by replayed

/- HOL4: el_length (to_gen_heap_element conf h) = el_length h -/
theorem el_length_to_gen_heap_element_2 {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (h : heap_element α β) :
    el_length (to_gen_heap_element conf h) = el_length h := by replayed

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
    ¬n < heap_length xs → ¬isSomeDataElement (heap_lookup n xs) := by replayed

/- HOL4: ∀heap_current i. isSomeDataElement (heap_lookup i (MAP (to_gen_heap_element conf) heap_current)) ⇔ isSomeDataElement (heap_lookup i heap_current) -/
theorem heap_lookup_to_gen_heap_element {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (heap_current : List (heap_element α β)) (i : Nat) :
    isSomeDataElement (heap_lookup i (MAP (to_gen_heap_element conf) heap_current)) =
      isSomeDataElement (heap_lookup i heap_current) := by replayed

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
        gen_gc_partial_conf.refs_start conf := by replayed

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
      isSomeDataElement (heap_lookup ptr (APPEND heap (heap_expand (gc_state.n state1)))) := by replayed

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
          (APPEND (gc_state.h1 state1) (heap_expand (gc_state.n state1)))) := by replayed

/- HOL4: ∀roots heap_refs f roots1 r1 conf.
    ADDR_MAP (FAPPLY f) (to_gen_roots conf roots ⧺ refs_to_roots conf heap_refs) = to_gen_roots conf roots1 ⧺ refs_to_roots conf r1 ∧
    LENGTH roots = LENGTH roots1 ⇒
    ADDR_MAP (FAPPLY f) (to_gen_roots conf roots) = to_gen_roots conf roots1 ∧ ADDR_MAP (FAPPLY f) (refs_to_roots conf heap_refs) = refs_to_roots conf r1 -/
theorem ADDR_MAP_APPEND_LENGTH_IMP {β α : Type} [Nonempty β] [Nonempty α] (roots : List (heap_address α)) (heap_refs : List (heap_element α β)) (f : fmap Nat Nat) (roots1 : List (heap_address α)) (r1 : List (heap_element α β)) (conf : gen_gc_partial_conf β) :
    ADDR_MAP (FAPPLY f) (APPEND (to_gen_roots conf roots) (refs_to_roots conf heap_refs)) =
          APPEND (to_gen_roots conf roots1) (refs_to_roots conf r1) ∧
        LENGTH roots = LENGTH roots1 →
      ADDR_MAP (FAPPLY f) (to_gen_roots conf roots) = to_gen_roots conf roots1 ∧
        ADDR_MAP (FAPPLY f) (refs_to_roots conf heap_refs) = refs_to_roots conf r1 := by replayed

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
        some (heap_element.DataElement (ADDR_MAP (FAPPLY (new_f f conf heap)) xs) l d) := by replayed

/- HOL4: ∀xs. LENGTH (ADDR_MAP f xs) = LENGTH xs -/
theorem LENGTH_ADDR_MAP {α : Type} [Nonempty α] (f : Nat → Nat) (xs : List (heap_address α)) :
    LENGTH (ADDR_MAP f xs) = LENGTH xs := by replayed

/- HOL4: ∀h1 h2 n.
    LIST_REL (similar_data conf) h1 h2 ∧ heap_lookup n h1 = SOME (DataElement xs1 l d) ∧ ADDR_MAP (FAPPLY f) (refs_to_roots conf h1) = refs_to_roots conf h2 ⇒
    ∃xs2. heap_lookup n h2 = SOME (DataElement xs2 l d) ∧ ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) xs1) = MAP (to_gen_heap_address conf) xs2 -/
theorem heap_lookup_similar_data_IMP {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf γ) (xs1 : List (heap_address α)) (l : Nat) (d : β) (f : fmap Nat Nat) (h1 : List (heap_element α β)) (h2 : List (heap_element α β)) (n : Nat) :
    LIST_REL (similar_data conf) h1 h2 ∧
        heap_lookup n h1 = some (heap_element.DataElement xs1 l d) ∧
          ADDR_MAP (FAPPLY f) (refs_to_roots conf h1) = refs_to_roots conf h2 →
      ∃ xs2,
        heap_lookup n h2 = some (heap_element.DataElement xs2 l d) ∧
          ADDR_MAP (FAPPLY f) (MAP (to_gen_heap_address conf) xs1) = MAP (to_gen_heap_address conf) xs2 := by replayed

/- HOL4: n ∈ FDOM (new_f f conf heap) ∧ (∀i. i ∈ FDOM f ⇒ isSomeDataElement (heap_lookup (i + conf.gen_start) heap)) ∧ (n < conf.gen_start ∨ conf.refs_start ≤ n) ⇒
  (new_f f conf heap)⟨n⟩ = n -/
theorem new_f_old_parts {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (n : Nat) (f : fmap Nat Nat) (conf : gen_gc_partial_conf α) (heap : List (heap_element β γ)) :
    IN n (FDOM (new_f f conf heap)) ∧
        (∀ (i : Nat), IN i (FDOM f) → isSomeDataElement (heap_lookup (i + gen_gc_partial_conf.gen_start conf) heap)) ∧
          (n < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ n) →
      FAPPLY (new_f f conf heap) n = n := by replayed

/- HOL4: ∀xs state1 ys state2. gc_move_list conf state1 xs = (ys,state2) ⇒ LIST_REL (similar_ptr conf) xs ys -/
theorem gc_move_list_similar {β α : Type} [Nonempty β] [Nonempty α] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (state1 : gc_state α β) (ys : List (heap_address α)) (state2 : gc_state α β) :
    gc_move_list conf state1 xs = (ys, state2) → LIST_REL (similar_ptr conf) xs ys := by replayed

/- HOL4: ∀heap_refs state refs' state' conf. gc_move_ref_list conf state heap_refs = (refs',state') ⇒ LIST_REL (similar_data conf) heap_refs refs' -/
theorem gc_move_ref_list_similar {γ β α : Type} [Nonempty γ] [Nonempty β] [Nonempty α] (heap_refs : List (heap_element α β)) (state : gc_state α γ) (refs' : List (heap_element α β)) (state' : gc_state α γ) (conf : gen_gc_partial_conf γ) :
    gc_move_ref_list conf state heap_refs = (refs', state') → LIST_REL (similar_data conf) heap_refs refs' := by replayed

/- HOL4: heap_ok heap conf.limit ∧ heap_gen_ok heap conf ⇒ gen_inv conf heap -/
theorem IMP_gen_inv {β α : Type} [Nonempty β] [Nonempty α] (heap : List (heap_element α β)) (conf : gen_gc_partial_conf β) :
    heap_ok heap (gen_gc_partial_conf.limit conf) ∧ heap_gen_ok heap conf → gen_inv conf heap := by replayed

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
                gc_state.ok state := by replayed

/- HOL4: ∀xs xs' state state'. gc_move_list conf state xs = (xs',state') ⇒ LENGTH xs' = LENGTH xs -/
theorem gc_move_list_length {α β : Type} [Nonempty α] [Nonempty β] (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (state : gc_state α β) (state' : gc_state α β) :
    gc_move_list conf state xs = (xs', state') → LENGTH xs' = LENGTH xs := by replayed

/- HOL4: ∀xs xs' state state'. gc_move_ref_list conf state xs = (xs',state') ⇒ LENGTH xs' = LENGTH xs -/
theorem gc_move_ref_list_length {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (xs' : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state xs = (xs', state') → LENGTH xs' = LENGTH xs := by replayed

/- HOL4: ∀xs xs' state state'. gc_move_ref_list conf state xs = (xs',state') ⇒ heap_length xs' = heap_length xs -/
theorem gc_move_ref_list_heap_length' {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (conf : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (xs' : List (heap_element α β)) (state : gc_state α γ) (state' : gc_state α γ) :
    gc_move_ref_list conf state xs = (xs', state') → heap_length xs' = heap_length xs := by replayed

/- HOL4: simple_rel c x x -/
theorem simple_rel_refl {β α : Type} [Nonempty β] [Nonempty α] (c : gen_gc_partial_conf α) (x : gc_state β α) :
    simple_rel c x x := by replayed

/- HOL4: simple_rel c x1 x2 ∧ simple_rel c x2 x3 ⇒ simple_rel c x1 x3 -/
theorem simple_rel_trans {β α : Type} [Nonempty β] [Nonempty α] (c : gen_gc_partial_conf α) (x1 : gc_state β α) (x2 : gc_state β α) (x3 : gc_state β α) :
    simple_rel c x1 x2 ∧ simple_rel c x2 x3 → simple_rel c x1 x3 := by replayed

/- HOL4: ∀hs n x a heap n1. gc_forward_ptr n hs x a T = (heap,T) ∧ heap_lookup n1 heap = SOME (DataElement xs l' d) ⇒ heap_lookup n1 hs = SOME (DataElement xs l' d) -/
theorem gc_forward_ptr_lookup_DataElement {β α : Type} [Nonempty β] [Nonempty α] (xs : List (heap_address α)) (l' : Nat) (d : β) (hs : List (heap_element α β)) (n : Nat) (x : Nat) (a : α) (heap : List (heap_element α β)) (n1 : Nat) :
    gc_forward_ptr n hs x a True = (heap, True) ∧ heap_lookup n1 heap = some (heap_element.DataElement xs l' d) →
      heap_lookup n1 hs = some (heap_element.DataElement xs l' d) := by replayed

/- HOL4: ∀x0 n a1 a x1 heap1.
    gc_forward_ptr n (x0 ⧺ x1) a1 a T = (heap1,T) ⇒
    if n < heap_length x0 then ∃y0. gc_forward_ptr n x0 a1 a T = (y0,T) ∧ heap1 = y0 ⧺ x1
    else ∃y1. gc_forward_ptr (n − heap_length x0) x1 a1 a T = (y1,T) ∧ heap1 = x0 ⧺ y1 -/
theorem gc_forward_ptr_APPEND {β α : Type} [Nonempty β] [Nonempty α] (x0 : List (heap_element α β)) (n : Nat) (a1 : Nat) (a : α) (x1 : List (heap_element α β)) (heap1 : List (heap_element α β)) :
    gc_forward_ptr n (APPEND x0 x1) a1 a True = (heap1, True) →
      if n < heap_length x0 then ∃ y0, gc_forward_ptr n x0 a1 a True = (y0, True) ∧ heap1 = APPEND y0 x1
      else ∃ y1, gc_forward_ptr (n - heap_length x0) x1 a1 a True = (y1, True) ∧ heap1 = APPEND x0 y1 := by replayed

/- HOL4: gc_forward_ptr n (x0 ⧺ x1 ⧺ x2) a1 a T = (heap1,T) ∧ heap_length x0 ≤ n ∧ n < heap_length (x0 ⧺ x1) ⇒ ∃y. heap1 = x0 ⧺ y ⧺ x2 ∧ heap_length y = heap_length x1 -/
theorem gc_forward_ptr_APPEND_APPEND {β α : Type} [Nonempty β] [Nonempty α] (n : Nat) (x0 : List (heap_element α β)) (x1 : List (heap_element α β)) (x2 : List (heap_element α β)) (a1 : Nat) (a : α) (heap1 : List (heap_element α β)) :
    gc_forward_ptr n (APPEND (APPEND x0 x1) x2) a1 a True = (heap1, True) ∧
        heap_length x0 ≤ n ∧ n < heap_length (APPEND x0 x1) →
      ∃ y, heap1 = APPEND (APPEND x0 y) x2 ∧ heap_length y = heap_length x1 := by replayed

/- HOL4: heap_segment (k,l) heap = SOME (x0,x1,x2) ∧ gc_forward_ptr n heap a1 a T = (heap1,T) ∧ k ≤ n ∧ n < l ⇒ ∃y. heap_segment (k,l) heap1 = SOME (x0,y,x2) -/
theorem heap_segment_gc_forward_ptr {β α : Type} [Nonempty β] [Nonempty α] (k : Nat) (l : Nat) (heap : List (heap_element α β)) (x0 : List (heap_element α β)) (x1 : List (heap_element α β)) (x2 : List (heap_element α β)) (n : Nat) (a1 : Nat) (a : α) (heap1 : List (heap_element α β)) :
    heap_segment (k, l) heap = some (x0, x1, x2) ∧ gc_forward_ptr n heap a1 a True = (heap1, True) ∧ k ≤ n ∧ n < l →
      ∃ y, heap_segment (k, l) heap1 = some (x0, y, x2) := by replayed

/- HOL4: ∀xs xs' s1 s2. gc_move c s1 xs = (xs',s2) ∧ s2.ok ⇒ simple_rel c s1 s2 -/
theorem gc_move_inv {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_partial_conf β) (xs : heap_address α) (xs' : heap_address α) (s1 : gc_state α β) (s2 : gc_state α β) :
    gc_move c s1 xs = (xs', s2) ∧ gc_state.ok s2 → simple_rel c s1 s2 := by replayed

/- HOL4: ∀xs xs' s1 s2. gc_move_list c s1 xs = (xs',s2) ∧ s2.ok ⇒ simple_rel c s1 s2 -/
theorem gc_move_list_inv {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_partial_conf β) (xs : List (heap_address α)) (xs' : List (heap_address α)) (s1 : gc_state α β) (s2 : gc_state α β) :
    gc_move_list c s1 xs = (xs', s2) ∧ gc_state.ok s2 → simple_rel c s1 s2 := by replayed

/- HOL4: ∀xs xs' s1 s2. gc_move_ref_list c s1 xs = (xs',s2) ∧ s2.ok ⇒ simple_rel c s1 s2 -/
theorem gc_move_ref_list_inv {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (c : gen_gc_partial_conf γ) (xs : List (heap_element α β)) (xs' : List (heap_element α β)) (s1 : gc_state α γ) (s2 : gc_state α γ) :
    gc_move_ref_list c s1 xs = (xs', s2) ∧ gc_state.ok s2 → simple_rel c s1 s2 := by replayed

/- HOL4: ∀c s1 s2. gc_move_data c s1 = s2 ∧ s2.ok ⇒ simple_rel c s1 s2 -/
theorem gc_move_data_inv {α β : Type} [Nonempty α] [Nonempty β] (c : gen_gc_partial_conf α) (s1 : gc_state β α) (s2 : gc_state β α) :
    gc_move_data c s1 = s2 ∧ gc_state.ok s2 → simple_rel c s1 s2 := by replayed

/- HOL4: ∀xs ys.
    LIST_REL (similar_data cc) xs ys ⇒
    heap_length xs = heap_length ys ∧ heap_length (FILTER isDataElement xs) = heap_length (FILTER isDataElement ys) -/
theorem LIST_REL_similar_data_IMP {α β γ : Type} [Nonempty α] [Nonempty β] [Nonempty γ] (cc : γ) (xs : List (heap_element α β)) (ys : List (heap_element α β)) :
    LIST_REL (similar_data cc) xs ys →
      heap_length xs = heap_length ys ∧ heap_length (FILTER isDataElement xs) = heap_length (FILTER isDataElement ys) := by replayed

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
                              MEM (heap_element.DataElement xs l d) curr ∧ gen_gc_partial_conf.isRef c d := by replayed

end gen_gc_partial
