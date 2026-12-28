import CakeML.Compiler.Backend.Gc.GcShared
import CakeML.Prelude.M16Library

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace copying_gc
open HOL
open gc_shared (ADDR_MAP Data DataElement Pointer gc_forward_ptr heap_address heap_addresses heap_element heap_length heap_lookup heap_map heap_map1 heap_ok heaps_similar isDataElement isForwardPointer reachable_addresses)

/- HOL4: gc_move (Data d,h2,a,n,heap,c,limit) = (Data d,h2,a,n,heap,c) ∧
  gc_move (Pointer ptr d,h2,a,n,heap,c,limit) =
  case heap_lookup ptr heap of
    NONE => (ARB,h2,a,n,heap,F)
  | SOME (Unused v9) => (ARB,h2,a,n,heap,F)
  | SOME (ForwardPointer v10 v11 v12) => (Pointer v10 d,h2,a,n,heap,c)
  | SOME (DataElement xs l dd) =>
    (let
       c = (c ∧ l + 1 ≤ n ∧ a + n = limit);
       n = n − (l + 1);
       h2 = h2 ++ [DataElement xs l dd];
       (heap,c) = gc_forward_ptr ptr heap a d c
     in
       (Pointer a d,h2,a + (l + 1),n,heap,c)) -/
def gc_move {α β : Type} [Nonempty α] : heap_address α × List (heap_element α β) × Nat × Nat × List (heap_element α β) × Prop × Nat → heap_address α × List (heap_element α β) × Nat × Nat × List (heap_element α β) × Prop
  | (heap_address.Data d, h2, a, n, heap, c, limit) => (heap_address.Data d, h2, a, n, heap, c)
  | (heap_address.Pointer ptr d, h2, a, n, heap, c, limit) =>
    match heap_lookup ptr heap with
    | none => (ARB, h2, a, n, heap, False)
    | some v1 =>
      match v1 with
      | .Unused _ => (ARB, h2, a, n, heap, False)
      | .ForwardPointer v10 _ _ => (heap_address.Pointer v10 d, h2, a, n, heap, c)
      | .DataElement xs l dd =>
        let c := c ∧ l + 1 ≤ n ∧ a + n = limit;
        let n := n - (l + 1);
        let h2 := APPEND h2 [heap_element.DataElement xs l dd];
        let (heap, c) := gc_forward_ptr ptr heap a d c;
        (heap_address.Pointer a d, h2, a + (l + 1), n, heap, c)

/- HOL4: (∀n limit heap h2 c a. gc_move_list ([],h2,a,n,heap,c,limit) = ([],h2,a,n,heap,c)) ∧
  ∀xs x n limit heap h2 c a.
    gc_move_list (x::xs,h2,a,n,heap,c,limit) =
    (let
       (x',h2',a',n',heap',c') = gc_move (x,h2,a,n,heap,c,limit);
       (xs',h2'',a'',n'',heap'',c'') = gc_move_list (xs,h2',a',n',heap',c',limit)
     in
       (x'::xs',h2'',a'',n'',heap'',c'')) -/
def gc_move_list {α β : Type} [Nonempty α] : List (heap_address α) × List (heap_element α β) × Nat × Nat × List (heap_element α β) × Prop × Nat → List (heap_address α) × List (heap_element α β) × Nat × Nat × List (heap_element α β) × Prop
  | ([], h2, a, n, heap, c, limit) => ([], h2, a, n, heap, c)
  | (x :: xs, h2, a, n, heap, c, limit) =>
    let (x', (h2', (a', (n', (heap', c'))))) := gc_move (x, h2, a, n, heap, c, limit);
    let (xs', (h2'', (a'', (n'', (heap'', c''))))) := gc_move_list (xs, h2', a', n', heap', c', limit);
    (x' :: xs', h2'', a'', n'', heap'', c'')
  termination_by x => sizeOf x.1
  decreasing_by all_goals hol_decreasing

/- HOL4: (∀n limit heap h1 c a. gc_move_loop (h1,[],a,n,heap,c,limit) = (h1,a,n,heap,c)) ∧
  ∀n limit heap h2 h1 h c a.
    gc_move_loop (h1,h::h2,a,n,heap,c,limit) =
    if limit < heap_length (h1 ++ h::h2) then (h1,a,n,heap,F)
    else
      case h of
        Unused v7 => (h1,a,n,heap,F)
      | ForwardPointer v8 v9 v10 => (h1,a,n,heap,F)
      | DataElement xs l d =>
        (let
           (xs',h2',a',n',heap',c') = gc_move_list (xs,h::h2,a,n,heap,c,limit);
           c'' = (c' ∧ h2' ≠ [] ∧ HD h2' = h);
           h2'' = TL h2';
           h1' = h1 ++ [DataElement xs' l d]
         in
           gc_move_loop (h1',h2'',a',n',heap',c'',limit)) -/
theorem gc_move_loopAux_sum : ∀ (l : List Nat) (a : Nat), l.foldl (fun x y => x + y) a = a + l.foldl (fun x y => x + y) 0
  | [], a => rfl
  | x :: l, a => by
    have h1 := gc_move_loopAux_sum l (a + x); have h2 := gc_move_loopAux_sum l (0 + x)
    show l.foldl (fun x y => x + y) (a + x) = a + l.foldl (fun x y => x + y) (0 + x); omega

theorem gc_move_loopAux_cons {α β : Type} (x : heap_element α β) (xs : List (heap_element α β)) :
    heap_length (x :: xs) = gc_shared.el_length x + heap_length xs := by
  have h := gc_move_loopAux_sum (xs.map gc_shared.el_length) (0 + gc_shared.el_length x)
  rw [Nat.zero_add] at h; exact (congrArg (List.foldl _ · _) (Nat.zero_add _)).trans h

theorem gc_move_loopAux_length {α β : Type} (xs ys : List (heap_element α β)) : heap_length (APPEND xs ys) = heap_length xs + heap_length ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    have h : heap_length (APPEND (x :: xs) ys) = gc_shared.el_length x + heap_length (APPEND xs ys) := gc_move_loopAux_cons x _
    rw [h, ih, gc_move_loopAux_cons]; omega

theorem gc_move_loopAux_pos {α β : Type} (x : heap_element α β) (xs : List (heap_element α β)) : heap_length xs < heap_length (x :: xs) := by
  rw [gc_move_loopAux_cons]; have : 0 < gc_shared.el_length x := by cases x <;> exact Nat.succ_pos _
  omega

theorem gc_move_loopAux_step {α β : Type} (h1 h2 : List (heap_element α β)) (h : heap_element α β) (xs : List (heap_address α)) (l : Nat) (d : β) (limit : Nat)
    (hl : ¬limit < heap_length (APPEND h1 (h :: h2))) :
    limit - heap_length (APPEND h1 [heap_element.DataElement xs l d]) < limit - heap_length h1 := by
  have k1 := gc_move_loopAux_length h1 [heap_element.DataElement xs l d]
  have k2 := gc_move_loopAux_pos (heap_element.DataElement xs l d) ([] : List (heap_element α β))
  have k3 := gc_move_loopAux_length h1 (h :: h2)
  have k4 := gc_move_loopAux_pos h h2
  omega
def gc_move_loop {α β : Type} [Nonempty α] : List (heap_element α β) × List (heap_element α β) × Nat × Nat × List (heap_element α β) × Prop × Nat → List (heap_element α β) × Nat × Nat × List (heap_element α β) × Prop
  | (h1, [], a, n, heap, c, limit) => (h1, a, n, heap, c)
  | (h1, h :: h2, a, n, heap, c, limit) =>
    if limit < heap_length (APPEND h1 (h :: h2)) then (h1, a, n, heap, False)
    else
      match h with
      | .DataElement xs l d =>
        let (xs', (h2', (a', (n', (heap', c'))))) := gc_move_list (xs, h :: h2, a, n, heap, c, limit);
        let c'' := c' ∧ ¬h2' = [] ∧ HD h2' = h;
        let h2'' := TL h2';
        let h1' := APPEND h1 [heap_element.DataElement xs' l d];
        gc_move_loop (h1', h2'', a', n', heap', c'', limit)
      | _ => (h1, a, n, heap, False)
  termination_by x => x.2.2.2.2.2.2 - heap_length x.1
  decreasing_by exact gc_move_loopAux_step _ _ _ _ _ _ _ ‹_›

/- HOL4: ∀roots heap limit.
    full_gc (roots,heap,limit) =
    (let
       c0 = (heap_length heap = limit);
       (roots,h2,a,n,heap,c) = gc_move_list (roots,[],0,limit,heap,T,limit);
       (heap,a,n,temp,c) = gc_move_loop ([],h2,a,n,heap,c,limit);
       c = (c ∧ a = heap_length heap ∧ heap_length temp = limit ∧ c0 ∧ n = limit − a ∧ a ≤ limit)
     in
       (roots,heap,a,c)) -/
def full_gc {α β : Type} [Nonempty α] : List (heap_address α) × List (heap_element α β) × Nat → List (heap_address α) × List (heap_element α β) × Nat × Prop
  | (roots, heap, limit) =>
    let c0 := heap_length heap = limit;
    let (roots, (h2, (a, (n, (heap, c))))) := gc_move_list (roots, [], 0, limit, heap, True, limit);
    let (heap, (a, (n, (temp, c)))) := gc_move_loop ([], h2, a, n, heap, c, limit);
    let c := c ∧ a = heap_length heap ∧ heap_length temp = limit ∧ c0 ∧ n = limit - a ∧ a ≤ limit;
    (roots, heap, a, c)

/- HOL4: ∀h1 h2 a n heap c limit heap0 roots0.
    gc_inv (h1,h2,a,n,heap,c,limit) heap0 roots0 ⇔
    a + n = limit ∧ a = heap_length (h1 ++ h2) ∧ n = heap_length (FILTER (λh. ¬isForwardPointer h) heap) ∧ c ∧
    heap_length heap = limit ∧ heap_ok heap0 limit ∧ heaps_similar heap0 heap ∧ EVERY isDataElement h1 ∧
    EVERY isDataElement h2 ∧ BIJ (heap_map1 heap) (FDOM (heap_map 0 heap)) (heap_addresses 0 (h1 ++ h2)) ∧
    ∀i j.
      FLOOKUP (heap_map 0 heap) i = SOME j ⇒
      ∃xs l d.
        heap_lookup i heap0 = SOME (DataElement xs l d) ∧
        heap_lookup j (h1 ++ h2) =
        SOME (DataElement (if j < heap_length h1 then ADDR_MAP (heap_map1 heap) xs else xs) l d) ∧
        reachable_addresses roots0 heap0 i ∧
        ∀ptr d. MEM (Pointer ptr d) xs ∧ j < heap_length h1 ⇒ ptr ∈ FDOM (heap_map 0 heap) -/
def gc_inv {α β : Type} : List (heap_element α β) × List (heap_element α β) × Nat × Nat × List (heap_element α β) × Prop × Nat → List (heap_element α β) → List (heap_address α) → Prop
  | (h1, h2, a, n, heap, c, limit), heap0, roots0 =>
    a + n = limit ∧
      a = heap_length (APPEND h1 h2) ∧
        n = heap_length (FILTER (fun h => ¬isForwardPointer h) heap) ∧
          c ∧
            heap_length heap = limit ∧
              heap_ok heap0 limit ∧
                heaps_similar heap0 heap ∧
                  EVERY isDataElement h1 ∧
                    EVERY isDataElement h2 ∧
                      BIJ (heap_map1 heap) (FDOM (heap_map 0 heap)) (heap_addresses 0 (APPEND h1 h2)) ∧
                        ∀ (i j : Nat),
                          FLOOKUP (heap_map 0 heap) i = some j →
                            ∃ xs l d,
                              heap_lookup i heap0 = some (heap_element.DataElement xs l d) ∧
                                heap_lookup j (APPEND h1 h2) =
                                    some
                                      (heap_element.DataElement
                                        (if j < heap_length h1 then ADDR_MAP (heap_map1 heap) xs else xs) l d) ∧
                                  reachable_addresses roots0 heap0 i ∧
                                    ∀ (ptr : Nat) (d : α),
                                      MEM (heap_address.Pointer ptr d) xs ∧ j < heap_length h1 →
                                        IN ptr (FDOM (heap_map 0 heap))

end copying_gc
