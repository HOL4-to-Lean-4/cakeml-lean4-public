import CakeML.Compiler.Backend.Gc.GenGcDefs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace gen_gc_partial
open HOL
open gc_shared (Data DataElement ForwardPointer Pointer Unused empty_state gc_forward_ptr gc_state heap_address heap_element heap_expand heap_length heap_lookup heap_restrict heap_segment isDataElement isForwardPointer isSomeDataElement)
open gen_gc (gen_gc_conf)

structure gen_gc_partial_conf (α : Type) where
  limit : Nat
  isRef : α → Prop
  gen_start : Nat
  refs_start : Nat
  deriving Inhabited

/- HOL4: (∀conf state d. gc_move conf state (Data d) = (Data d,state)) ∧
  ∀conf state ptr d.
    gc_move conf state (Pointer ptr d) =
    (let
       ok = (state.ok ∧ ptr < heap_length state.heap)
     in
       if ptr < conf.gen_start ∨ conf.refs_start ≤ ptr then (Pointer ptr d,state with ok := ok)
       else
         case heap_lookup ptr state.heap of
           NONE => (Pointer ptr d,state with ok := F)
         | SOME (Unused v9) => (Pointer ptr d,state with ok := F)
         | SOME (ForwardPointer v10 v11 v12) => (Pointer v10 d,state)
         | SOME (DataElement xs l dd) =>
           (let
              ok = (ok ∧ l + 1 ≤ state.n ∧ ¬conf.isRef dd);
              n = state.n − (l + 1);
              h2 = state.h2 ++ [DataElement xs l dd];
              (heap,ok) = gc_forward_ptr ptr state.heap state.a d ok;
              a = state.a + l + 1
            in
              (Pointer state.a d,state with <|h2 := h2; n := n; a := a; heap := heap; ok := ok|>))) -/
def gc_move {α β : Type} : gen_gc_partial_conf β → gc_state α β → heap_address α → heap_address α × gc_state α β
  | conf, state, heap_address.Data d => (heap_address.Data d, state)
  | conf, state, heap_address.Pointer ptr d =>
    let ok := gc_state.ok state ∧ ptr < heap_length (gc_state.heap state);
    if ptr < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ ptr then
      (heap_address.Pointer ptr d, { state with ok := ok })
    else
      match heap_lookup ptr (gc_state.heap state) with
      | none => (heap_address.Pointer ptr d, { state with ok := False })
      | some v1 =>
        match v1 with
        | .Unused _ => (heap_address.Pointer ptr d, { state with ok := False })
        | .ForwardPointer v10 _ _ => (heap_address.Pointer v10 d, state)
        | .DataElement xs l dd =>
          let ok := ok ∧ l + 1 ≤ gc_state.n state ∧ ¬gen_gc_partial_conf.isRef conf dd;
          let n := gc_state.n state - (l + 1);
          let h2 := APPEND (gc_state.h2 state) [heap_element.DataElement xs l dd];
          let (heap, ok) := gc_forward_ptr ptr (gc_state.heap state) (gc_state.a state) d ok;
          let a := gc_state.a state + l + 1;
          (heap_address.Pointer (gc_state.a state) d, { state with h2 := h2, a := a, n := n, ok := ok, heap := heap })

/- HOL4: (∀conf state. gc_move_list conf state [] = ([],state)) ∧
  ∀conf state x xs.
    gc_move_list conf state (x::xs) =
    (let (x,state) = gc_move conf state x; (xs,state) = gc_move_list conf state xs in (x::xs,state)) -/
def gc_move_list {α β : Type} : gen_gc_partial_conf β → gc_state α β → List (heap_address α) → List (heap_address α) × gc_state α β
  | conf, state, [] => ([], state)
  | conf, state, x :: xs =>
    let (x, state) := gc_move conf state x;
    let (xs, state) := gc_move_list conf state xs;
    (x :: xs, state)

/- HOL4: ∀state conf.
    gc_move_data conf state =
    case state.h2 of
      [] => state
    | h::h2 =>
      if conf.limit < heap_length (state.h1 ++ h::h2) then state with ok := F
      else
        case h of
          Unused v7 => state with ok := F
        | ForwardPointer v8 v9 v10 => state with ok := F
        | DataElement xs l d =>
          (let
             (xs',state') = gc_move_list conf state xs;
             h1 = state'.h1 ++ [DataElement xs' l d];
             h2' = TL state'.h2;
             ok = (state'.ok ∧ state'.h2 ≠ [] ∧ HD state'.h2 = h)
           in
             gc_move_data conf (state' with <|h1 := h1; h2 := h2'; ok := ok|>)) -/
theorem gc_move_dataAux_sum : ∀ (l : List Nat) (a : Nat), l.foldl (fun x y => x + y) a = a + l.foldl (fun x y => x + y) 0
  | [], a => rfl
  | x :: l, a => by
    have h1 := gc_move_dataAux_sum l (a + x); have h2 := gc_move_dataAux_sum l (0 + x)
    show l.foldl (fun x y => x + y) (a + x) = a + l.foldl (fun x y => x + y) (0 + x); omega

theorem gc_move_dataAux_cons {α β : Type} (x : heap_element α β) (xs : List (heap_element α β)) :
    heap_length (x :: xs) = gc_shared.el_length x + heap_length xs := by
  have h := gc_move_dataAux_sum (xs.map gc_shared.el_length) (0 + gc_shared.el_length x)
  rw [Nat.zero_add] at h; exact (congrArg (List.foldl _ · _) (Nat.zero_add _)).trans h

theorem gc_move_dataAux_length {α β : Type} (xs ys : List (heap_element α β)) : heap_length (APPEND xs ys) = heap_length xs + heap_length ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    have h : heap_length (APPEND (x :: xs) ys) = gc_shared.el_length x + heap_length (APPEND xs ys) := gc_move_dataAux_cons x _
    rw [h, ih, gc_move_dataAux_cons]; omega

theorem gc_move_dataAux_pos {α β : Type} (x : heap_element α β) (xs : List (heap_element α β)) : heap_length xs < heap_length (x :: xs) := by
  rw [gc_move_dataAux_cons]; have : 0 < gc_shared.el_length x := by cases x <;> exact Nat.succ_pos _
  omega

theorem gc_move_dataAux_h1 {α β : Type} (conf : gen_gc_partial_conf β) (state : gc_state α β) (x : heap_address α) :
    (gc_move conf state x).2.h1 = state.h1 := by
  cases x with
  | Data => rfl
  | Pointer ptr d =>
    simp only [gc_move]
    repeat' split
    all_goals rfl

theorem gc_move_dataAux_list {α β : Type} (conf : gen_gc_partial_conf β) (xs : List (heap_address α)) :
    ∀ state : gc_state α β, (gc_move_list conf state xs).2.h1 = state.h1 := by
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih => intro state; exact (ih _).trans (gc_move_dataAux_h1 conf state x)
def gc_move_data {α β : Type} (conf : gen_gc_partial_conf β) (state : gc_state α β) : gc_state α β :=
  match gc_state.h2 state with
  | [] => state
  | h :: h2 =>
    if hl : gen_gc_partial_conf.limit conf < heap_length (APPEND (gc_state.h1 state) (h :: h2)) then { state with ok := False }
    else
      match h with
      | .DataElement xs l d =>
        match hs : gc_move_list conf state xs with
        | (xs', state') =>
          let h1 := APPEND (gc_state.h1 state') [heap_element.DataElement xs' l d];
          let h2' := TL (gc_state.h2 state');
          let ok := gc_state.ok state' ∧ ¬gc_state.h2 state' = [] ∧ HD (gc_state.h2 state') = h;
          gc_move_data conf { state' with h1 := h1, h2 := h2', ok := ok }
      | _ => { state with ok := False }
termination_by gen_gc_partial_conf.limit conf - heap_length (gc_state.h1 state)
decreasing_by
  have hk := gc_move_dataAux_list conf xs state
  rw [hs] at hk
  have h3 := gc_move_dataAux_length (gc_state.h1 state') [heap_element.DataElement xs' l d]
  have h4 := gc_move_dataAux_pos (heap_element.DataElement xs' l d) ([] : List (heap_element α β))
  have h5 := gc_move_dataAux_pos h h2
  have h6 := gc_move_dataAux_length (gc_state.h1 state) (h :: h2)
  have h7 := gc_move_dataAux_pos (heap_element.DataElement xs l d) h2
  have h8 := gc_move_dataAux_length (gc_state.h1 state) (heap_element.DataElement xs l d :: h2)
  try dsimp only at hk h3 h4 hl ⊢
  rw [hk] at h3 ⊢
  omega

/- HOL4: (∀state conf. gc_move_ref_list conf state [] = ([],state)) ∧
  (∀xs state ptrs l d conf.
     gc_move_ref_list conf state (DataElement ptrs l d::xs) =
     (let
        (ptrs',state') = gc_move_list conf state ptrs;
        (xs',state'') = gc_move_ref_list conf state' xs
      in
        (DataElement ptrs' l d::xs',state''))) ∧
  (∀xs v6 state conf. gc_move_ref_list conf state (Unused v6::xs) = (Unused v6::xs,state with ok := F)) ∧
  ∀xs v9 v8 v7 state conf.
    gc_move_ref_list conf state (ForwardPointer v7 v8 v9::xs) = (ForwardPointer v7 v8 v9::xs,state with ok := F) -/
def gc_move_ref_list {α β γ : Type} : gen_gc_partial_conf γ → gc_state α γ → List (heap_element α β) → List (heap_element α β) × gc_state α γ
  | conf, state, [] => ([], state)
  | conf, state, heap_element.DataElement ptrs l d :: xs =>
    let (ptrs', state') := gc_move_list conf state ptrs;
    let (xs', state'') := gc_move_ref_list conf state' xs;
    (heap_element.DataElement ptrs' l d :: xs', state'')
  | conf, state, heap_element.Unused v6 :: xs => (heap_element.Unused v6 :: xs, { state with ok := False })
  | conf, state, heap_element.ForwardPointer v7 v8 v9 :: xs =>
    (heap_element.ForwardPointer v7 v8 v9 :: xs, { state with ok := False })

/- HOL4: ∀conf roots heap.
    partial_gc conf (roots,heap) =
    case heap_segment (conf.gen_start,conf.refs_start) heap of
      NONE => (roots,empty_state with ok := F)
    | SOME (old,current,refs) =>
      (let
         n = heap_length current;
         state = empty_state with <|heap := heap; old := old; r2 := refs; a := conf.gen_start; n := n|>;
         (roots,state) = gc_move_list conf state roots;
         (refs',state) = gc_move_ref_list conf state refs;
         state = gc_move_data conf (state with <|r1 := refs'; r2 := []|>)
       in
         (roots,state)) -/
def partial_gc {α β : Type} : gen_gc_partial_conf β → List (heap_address α) × List (heap_element α β) → List (heap_address α) × gc_state α β
  | conf, (roots, heap) =>
    match heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap with
    | none => (roots, { empty_state with ok := False })
    | some v =>
      match v with
      | (old, v2) =>
        match v2 with
        | (current, refs) =>
          let n := heap_length current;
          let state :=
            { empty_state with old := old, r2 := refs, a := gen_gc_partial_conf.gen_start conf, n := n, heap := heap };
          let (roots, state) := gc_move_list conf state roots;
          let (refs', state) := gc_move_ref_list conf state refs;
          let state := gc_move_data conf { state with r2 := [], r1 := refs' };
          (roots, state)

/- HOL4: (similar_ptr conf (Pointer p1 d1) (Pointer p2 d2) ⇔ d2 = d1) ∧
  (similar_ptr conf (Pointer v4 v5) (Data v12) ⇔ Pointer v4 v5 = Data v12) ∧
  (similar_ptr conf (Data v6) x2 ⇔ Data v6 = x2) -/
def similar_ptr {β : Type} : α → heap_address β → heap_address β → Prop
  | conf, heap_address.Pointer p1 d1, heap_address.Pointer p2 d2 => d2 = d1
  | conf, heap_address.Pointer v4 v5, heap_address.Data v12 =>
    heap_address.Pointer v4 v5 = heap_address.Data v12
  | conf, heap_address.Data v6, x2 => heap_address.Data v6 = x2

/- HOL4: (similar_data conf (DataElement xs1 l1 d1) (DataElement xs2 l2 d2) ⇔
   l2 = l1 ∧ d2 = d1 ∧ LIST_REL (similar_ptr conf) xs1 xs2) ∧ (similar_data conf (Unused v4) y ⇔ Unused v4 = y) ∧
  (similar_data conf (ForwardPointer v5 v6 v7) y ⇔ ForwardPointer v5 v6 v7 = y) ∧
  (similar_data conf (DataElement v8 v9 v10) (Unused v18) ⇔ DataElement v8 v9 v10 = Unused v18) ∧
  (similar_data conf (DataElement v8 v9 v10) (ForwardPointer v19 v20 v21) ⇔
   DataElement v8 v9 v10 = ForwardPointer v19 v20 v21) -/
def similar_data {α β γ : Type} : α → heap_element β γ → heap_element β γ → Prop
  | conf, heap_element.DataElement xs1 l1 d1, heap_element.DataElement xs2 l2 d2 =>
    l2 = l1 ∧ d2 = d1 ∧ LIST_REL (similar_ptr conf) xs1 xs2
  | conf, heap_element.Unused v4, y => heap_element.Unused v4 = y
  | conf, heap_element.ForwardPointer v5 v6 v7, y => heap_element.ForwardPointer v5 v6 v7 = y
  | conf, heap_element.DataElement v8 v9 v10, heap_element.Unused v18 =>
    heap_element.DataElement v8 v9 v10 = heap_element.Unused v18
  | conf, heap_element.DataElement v8 v9 v10, heap_element.ForwardPointer v19 v20 v21 =>
    heap_element.DataElement v8 v9 v10 = heap_element.ForwardPointer v19 v20 v21

/- HOL4: ∀heap conf.
    heap_gen_ok heap conf ⇔
    ∃old current refs.
      conf.gen_start ≤ conf.refs_start ∧ conf.refs_start ≤ conf.limit ∧ EVERY isDataElement old ∧
      EVERY isDataElement refs ∧ SOME (old,current,refs) = heap_segment (conf.gen_start,conf.refs_start) heap ∧
      (∀ptr xs l d u.
         MEM (DataElement xs l d) old ∧ MEM (Pointer ptr u) xs ⇒ ptr < conf.gen_start ∨ conf.refs_start ≤ ptr) ∧
      (∀xs l d. MEM (DataElement xs l d) old ⇒ ¬conf.isRef d) ∧
      (∀xs l d. MEM (DataElement xs l d) current ⇒ ¬conf.isRef d) ∧
      ∀xs l d. MEM (DataElement xs l d) refs ⇒ conf.isRef d -/
def heap_gen_ok {α β : Type} (heap : List (heap_element α β)) (conf : gen_gc_partial_conf β) : Prop :=
  ∃ old current refs,
    gen_gc_partial_conf.gen_start conf ≤ gen_gc_partial_conf.refs_start conf ∧
      gen_gc_partial_conf.refs_start conf ≤ gen_gc_partial_conf.limit conf ∧
        EVERY isDataElement old ∧
          EVERY isDataElement refs ∧
            some (old, current, refs) =
                heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap ∧
              (∀ (ptr : Nat) (xs : List (heap_address α)) (l : Nat) (d : β) (u : α),
                  MEM (heap_element.DataElement xs l d) old ∧
                      MEM (heap_address.Pointer ptr u) xs →
                    ptr < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ ptr) ∧
                (∀ (xs : List (heap_address α)) (l : Nat) (d : β),
                    MEM (heap_element.DataElement xs l d) old → ¬gen_gc_partial_conf.isRef conf d) ∧
                  (∀ (xs : List (heap_address α)) (l : Nat) (d : β),
                      MEM (heap_element.DataElement xs l d) current → ¬gen_gc_partial_conf.isRef conf d) ∧
                    ∀ (xs : List (heap_address α)) (l : Nat) (d : β),
                      MEM (heap_element.DataElement xs l d) refs → gen_gc_partial_conf.isRef conf d

inductive data_sort (α β : Type) where
  | Protected (_ : α)
  | Real (_ : β)
  deriving Inhabited

/- HOL4: (∀conf a. to_gen_heap_address conf (Data a) = Data (Real a)) ∧
  ∀conf ptr a.
    to_gen_heap_address conf (Pointer ptr a) =
    if ptr < conf.gen_start then Data (Protected (Pointer ptr a))
    else if conf.refs_start ≤ ptr then Data (Protected (Pointer ptr a))
    else Pointer (ptr − conf.gen_start) (Real a) -/
def to_gen_heap_address {α β : Type} : gen_gc_partial_conf β → heap_address α → heap_address (data_sort (heap_address α) α)
  | conf, heap_address.Data a => heap_address.Data (data_sort.Real a)
  | conf, heap_address.Pointer ptr a =>
    if ptr < gen_gc_partial_conf.gen_start conf then heap_address.Data (data_sort.Protected (heap_address.Pointer ptr a))
    else
      if gen_gc_partial_conf.refs_start conf ≤ ptr then
        heap_address.Data (data_sort.Protected (heap_address.Pointer ptr a))
      else heap_address.Pointer (ptr - gen_gc_partial_conf.gen_start conf) (data_sort.Real a)

/- HOL4: ∀conf.
    to_gen_conf conf = <|limit := conf.limit − conf.gen_start − (conf.limit − conf.refs_start); isRef := conf.isRef|> -/
def to_gen_conf {α : Type} (conf : gen_gc_partial_conf α) : gen_gc_conf α :=
  { limit := gen_gc_partial_conf.limit conf - gen_gc_partial_conf.gen_start conf - (gen_gc_partial_conf.limit conf - gen_gc_partial_conf.refs_start conf)
    isRef := gen_gc_partial_conf.isRef conf }

/- HOL4: (∀conf n. to_gen_heap_element conf (Unused n) = Unused n) ∧
  (∀conf ptr a l. to_gen_heap_element conf (ForwardPointer ptr a l) = ForwardPointer (ptr − conf.gen_start) (Real a) l) ∧
  ∀conf ptrs l d.
    to_gen_heap_element conf (DataElement ptrs l d) = DataElement (MAP (to_gen_heap_address conf) ptrs) l d -/
def to_gen_heap_element {α β γ : Type} : gen_gc_partial_conf γ → heap_element α β → heap_element (data_sort (heap_address α) α) β
  | conf, heap_element.Unused n => heap_element.Unused n
  | conf, heap_element.ForwardPointer ptr a l =>
    heap_element.ForwardPointer (ptr - gen_gc_partial_conf.gen_start conf) (data_sort.Real a) l
  | conf, heap_element.DataElement ptrs l d =>
    heap_element.DataElement (MAP (to_gen_heap_address conf) ptrs) l d

/- HOL4: ∀conf heap. to_gen_heap_list conf heap = MAP (to_gen_heap_element conf) heap -/
def to_gen_heap_list {α β γ : Type} (conf : gen_gc_partial_conf γ) (heap : List (heap_element α β)) : List (heap_element (data_sort (heap_address α) α) β) :=
  MAP (to_gen_heap_element conf) heap

/- HOL4: ∀conf heap. to_gen_heap conf heap = to_gen_heap_list conf (heap_restrict conf.gen_start conf.refs_start heap) -/
def to_gen_heap {α β γ : Type} (conf : gen_gc_partial_conf γ) (heap : List (heap_element α β)) : List (heap_element (data_sort (heap_address α) α) β) :=
  to_gen_heap_list conf (heap_restrict (gen_gc_partial_conf.gen_start conf) (gen_gc_partial_conf.refs_start conf) heap)

/- HOL4: ∀conf state.
    to_gen_state conf state =
    empty_state with
    <|h1 := to_gen_heap_list conf state.h1; h2 := to_gen_heap_list conf state.h2; r4 := []; r3 := []; r2 := [];
      r1 := []; a := state.a − conf.gen_start; n := state.n; ok := state.ok; heap := to_gen_heap conf state.heap;
      heap0 := to_gen_heap conf state.heap0|> -/
def to_gen_state {α β γ : Type} (conf : gen_gc_partial_conf γ) (state : gc_state α β) : gc_state (data_sort (heap_address α) α) β :=
  { empty_state with
    h1 := to_gen_heap_list conf (gc_state.h1 state), h2 := to_gen_heap_list conf (gc_state.h2 state),
    r4 := [], r3 := [], r2 := [], r1 := [], a := gc_state.a state - gen_gc_partial_conf.gen_start conf,
    n := gc_state.n state, ok := gc_state.ok state, heap := to_gen_heap conf (gc_state.heap state),
    heap0 := to_gen_heap conf (gc_state.heap0 state) }

/- HOL4: ∀conf roots. to_gen_roots conf roots = MAP (to_gen_heap_address conf) roots -/
def to_gen_roots {α β : Type} (conf : gen_gc_partial_conf β) (roots : List (heap_address α)) : List (heap_address (data_sort (heap_address α) α)) :=
  MAP (to_gen_heap_address conf) roots

/- HOL4: (∀conf. refs_to_roots conf [] = []) ∧
  (∀v1 v0 refs ptrs conf.
     refs_to_roots conf (DataElement ptrs v0 v1::refs) = MAP (to_gen_heap_address conf) ptrs ++ refs_to_roots conf refs) ∧
  (∀v6 refs conf. refs_to_roots conf (Unused v6::refs) = refs_to_roots conf refs) ∧
  ∀v9 v8 v7 refs conf. refs_to_roots conf (ForwardPointer v7 v8 v9::refs) = refs_to_roots conf refs -/
def refs_to_roots {α β γ : Type} : gen_gc_partial_conf β → List (heap_element α γ) → List (heap_address (data_sort (heap_address α) α))
  | conf, [] => []
  | conf, heap_element.DataElement ptrs v0 v1 :: refs =>
    APPEND (MAP (to_gen_heap_address conf) ptrs) (refs_to_roots conf refs)
  | conf, heap_element.Unused v6 :: refs => refs_to_roots conf refs
  | conf, heap_element.ForwardPointer v7 v8 v9 :: refs => refs_to_roots conf refs

/- HOL4: (heap_element_is_ref conf (DataElement xs l d) ⇔ conf.isRef d) ∧ (heap_element_is_ref conf (Unused v2) ⇔ F) ∧
  (heap_element_is_ref conf (ForwardPointer v3 v4 v5) ⇔ F) -/
def heap_element_is_ref {α β : Type} : gen_gc_partial_conf α → heap_element β α → Prop
  | conf, heap_element.DataElement xs l d => gen_gc_partial_conf.isRef conf d
  | conf, heap_element.Unused v2 => False
  | conf, heap_element.ForwardPointer v3 v4 v5 => False

/- HOL4: ∀conf heap.
    gen_inv conf heap ⇔
    conf.gen_start ≤ conf.refs_start ∧ conf.refs_start ≤ conf.limit ∧
    ∃heap_old heap_current heap_refs.
      heap_segment (conf.gen_start,conf.refs_start) heap = SOME (heap_old,heap_current,heap_refs) ∧
      EVERY (λe. ¬heap_element_is_ref conf e) heap_old ∧ EVERY (λe. ¬heap_element_is_ref conf e) heap_current ∧
      EVERY isDataElement heap_refs ∧
      (∀n a d. MEM (ForwardPointer n a d) heap ⇒ conf.gen_start ≤ n ∧ n < conf.refs_start) ∧
      EVERY isDataElement heap_old ∧
      ∀xs l d ptr u.
        MEM (DataElement xs l d) heap_old ∧ MEM (Pointer ptr u) xs ⇒ ptr < conf.gen_start ∨ conf.refs_start ≤ ptr -/
def gen_inv {α β : Type} (conf : gen_gc_partial_conf β) (heap : List (heap_element α β)) : Prop :=
  gen_gc_partial_conf.gen_start conf ≤ gen_gc_partial_conf.refs_start conf ∧
    gen_gc_partial_conf.refs_start conf ≤ gen_gc_partial_conf.limit conf ∧
      ∃ heap_old heap_current heap_refs,
        heap_segment (gen_gc_partial_conf.gen_start conf, gen_gc_partial_conf.refs_start conf) heap =
            some (heap_old, heap_current, heap_refs) ∧
          EVERY (fun e => ¬heap_element_is_ref conf e) heap_old ∧
            EVERY (fun e => ¬heap_element_is_ref conf e) heap_current ∧
              EVERY isDataElement heap_refs ∧
                (∀ (n : Nat) (a : α) (d : Nat),
                    MEM (heap_element.ForwardPointer n a d) heap →
                      gen_gc_partial_conf.gen_start conf ≤ n ∧ n < gen_gc_partial_conf.refs_start conf) ∧
                  EVERY isDataElement heap_old ∧
                    ∀ (xs : List (heap_address α)) (l : Nat) (d : β) (ptr : Nat) (u : α),
                      MEM (heap_element.DataElement xs l d) heap_old ∧
                          MEM (heap_address.Pointer ptr u) xs →
                        ptr < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ ptr

/- HOL4: ∀conf hs ptr.
    has_old_ptr conf hs ptr ⇔
    ∃xs l d u. MEM (DataElement xs l d) hs ∧ MEM (Pointer ptr u) xs ∧ (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr) -/
def has_old_ptr {α β γ : Type} (conf : gen_gc_partial_conf α) (hs : List (heap_element β γ)) (ptr : Nat) : Prop :=
  ∃ xs l d u,
    MEM (heap_element.DataElement xs l d) hs ∧
      MEM (heap_address.Pointer ptr u) xs ∧
        (ptr < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ ptr)

/- HOL4: ∀conf xs ptr. all_old_ptrs conf xs ptr ⇔ ∃u. MEM (Pointer ptr u) xs ∧ (ptr < conf.gen_start ∨ conf.refs_start ≤ ptr) -/
def all_old_ptrs {α β : Type} (conf : gen_gc_partial_conf α) (xs : List (heap_address β)) (ptr : Nat) : Prop :=
  ∃ u,
    MEM (heap_address.Pointer ptr u) xs ∧
      (ptr < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ ptr)

/- HOL4: ∀conf heap0 state.
    sim_inv conf heap0 state ⇔
    gen_inv conf state.heap ∧ conf.gen_start ≤ state.a ∧ state.a + state.n ≤ conf.refs_start ∧
    conf.gen_start + heap_length (state.h1 ++ state.h2) + state.n = conf.refs_start ∧
    (conf.refs_start ≤ conf.gen_start ⇒ state.h1 = [] ∧ state.h2 = []) ∧
    has_old_ptr conf (state.heap ++ state.h1 ++ state.h2 ++ state.r1) ⊆ has_old_ptr conf heap0 -/
def sim_inv {α β : Type} (conf : gen_gc_partial_conf β) (heap0 : List (heap_element α β)) (state : gc_state α β) : Prop :=
  gen_inv conf (gc_state.heap state) ∧
    gen_gc_partial_conf.gen_start conf ≤ gc_state.a state ∧
      gc_state.a state + gc_state.n state ≤ gen_gc_partial_conf.refs_start conf ∧
        gen_gc_partial_conf.gen_start conf + heap_length (APPEND (gc_state.h1 state) (gc_state.h2 state)) +
              gc_state.n state =
            gen_gc_partial_conf.refs_start conf ∧
          (gen_gc_partial_conf.refs_start conf ≤ gen_gc_partial_conf.gen_start conf →
              gc_state.h1 state = [] ∧ gc_state.h2 state = []) ∧
            SUBSET
              (has_old_ptr conf
                (APPEND (APPEND (APPEND (gc_state.heap state) (gc_state.h1 state)) (gc_state.h2 state))
                  (gc_state.r1 state)))
              (has_old_ptr conf heap0)

/- HOL4: ∀conf heap.
    f_old_ptrs conf heap = {a | isSomeDataElement (heap_lookup a heap) ∧ (a < conf.gen_start ∨ conf.refs_start ≤ a)} -/
def f_old_ptrs {α β γ : Type} (conf : gen_gc_partial_conf α) (heap : List (heap_element β γ)) : Nat → Prop :=
  GSPEC fun a =>
    (a,
      isSomeDataElement (heap_lookup a heap) ∧
        (a < gen_gc_partial_conf.gen_start conf ∨ gen_gc_partial_conf.refs_start conf ≤ a))

/- HOL4: ∀f conf heap.
    new_f f conf heap =
    FUN_FMAP I (f_old_ptrs conf heap) ⊌
    FUN_FMAP (λa. conf.gen_start + f⟨a − conf.gen_start⟩) (IMAGE ($+ conf.gen_start) (FDOM f)) -/
def new_f {α β γ : Type} (f : fmap Nat Nat) (conf : gen_gc_partial_conf α) (heap : List (heap_element β γ)) : fmap Nat Nat :=
  FUNION (FUN_FMAP I (f_old_ptrs conf heap))
    (FUN_FMAP (fun a => gen_gc_partial_conf.gen_start conf + FAPPLY f (a - gen_gc_partial_conf.gen_start conf))
      (IMAGE (HAdd.hAdd (gen_gc_partial_conf.gen_start conf)) (FDOM f)))

/- HOL4: ∀c s.
    has_bad_ref c s ⇔
    (∃xs l d. MEM (DataElement xs l d) (s.h1 ++ s.h2) ∧ c.isRef d) ∨
    ∃xs l d n. c.gen_start ≤ n ∧ n < c.refs_start ∧ heap_lookup n s.heap = SOME (DataElement xs l d) ∧ c.isRef d -/
def has_bad_ref {α β : Type} (c : gen_gc_partial_conf α) (s : gc_state β α) : Prop :=
  (∃ xs l d,
      MEM (heap_element.DataElement xs l d) (APPEND (gc_state.h1 s) (gc_state.h2 s)) ∧
        gen_gc_partial_conf.isRef c d) ∨
    ∃ xs l d n,
      gen_gc_partial_conf.gen_start c ≤ n ∧
        n < gen_gc_partial_conf.refs_start c ∧
          heap_lookup n (gc_state.heap s) = some (heap_element.DataElement xs l d) ∧ gen_gc_partial_conf.isRef c d

/- HOL4: ∀c s.
    balanced_state c s ⇔
    heap_length (FILTER isForwardPointer s.heap) = heap_length s.h1 + heap_length s.h2 ∧
    case heap_segment (c.gen_start,c.refs_start) s.heap of
      NONE => F
    | SOME (old,curr,refs) =>
      heap_length (FILTER isDataElement s.r1) + heap_length (FILTER isDataElement s.r2) +
      heap_length (FILTER isDataElement s.old) ≤
      heap_length (FILTER isDataElement old) + heap_length (FILTER isDataElement refs) -/
def balanced_state {α β γ : Type} (c : gen_gc_partial_conf α) (s : gc_state β γ) : Prop :=
  heap_length (FILTER isForwardPointer (gc_state.heap s)) = heap_length (gc_state.h1 s) + heap_length (gc_state.h2 s) ∧
    match heap_segment (gen_gc_partial_conf.gen_start c, gen_gc_partial_conf.refs_start c) (gc_state.heap s) with
    | none => False
    | some v =>
      match v with
      | (old, v2) =>
        match v2 with
        | (_, refs) =>
          heap_length (FILTER isDataElement (gc_state.r1 s)) + heap_length (FILTER isDataElement (gc_state.r2 s)) +
              heap_length (FILTER isDataElement (gc_state.old s)) ≤
            heap_length (FILTER isDataElement old) + heap_length (FILTER isDataElement refs)

/- HOL4: ∀c s1 s2.
    simple_rel c s1 s2 ⇔
    s2.old = s1.old ∧
    heap_length (s2.h1 ++ s2.h2 ++ heap_expand s2.n) = heap_length (s1.h1 ++ s1.h2 ++ heap_expand s1.n) ∧
    (s1.a = c.gen_start + heap_length s1.h1 + heap_length s1.h2 ⇒
     s2.a = c.gen_start + heap_length s2.h1 + heap_length s2.h2) ∧
    (EVERY isDataElement s1.h1 ⇒ EVERY isDataElement s2.h1) ∧
    heap_length (FILTER isDataElement s1.heap ++ s1.h1 ++ s1.h2) =
    heap_length (FILTER isDataElement s2.heap ++ s2.h1 ++ s2.h2) ∧
    heap_length (FILTER isForwardPointer s1.heap) + heap_length (FILTER isDataElement s1.heap) =
    heap_length (FILTER isForwardPointer s2.heap) + heap_length (FILTER isDataElement s2.heap) ∧
    (balanced_state c s1 ⇒ balanced_state c s2) ∧ (has_bad_ref c s2 ⇒ has_bad_ref c s1) -/
def simple_rel {α β : Type} (c : gen_gc_partial_conf α) (s1 : gc_state β α) (s2 : gc_state β α) : Prop :=
  gc_state.old s2 = gc_state.old s1 ∧
    heap_length (APPEND (APPEND (gc_state.h1 s2) (gc_state.h2 s2)) (heap_expand (gc_state.n s2))) =
        heap_length (APPEND (APPEND (gc_state.h1 s1) (gc_state.h2 s1)) (heap_expand (gc_state.n s1))) ∧
      (gc_state.a s1 = gen_gc_partial_conf.gen_start c + heap_length (gc_state.h1 s1) + heap_length (gc_state.h2 s1) →
          gc_state.a s2 =
            gen_gc_partial_conf.gen_start c + heap_length (gc_state.h1 s2) + heap_length (gc_state.h2 s2)) ∧
        (EVERY isDataElement (gc_state.h1 s1) → EVERY isDataElement (gc_state.h1 s2)) ∧
          heap_length (APPEND (APPEND (FILTER isDataElement (gc_state.heap s1)) (gc_state.h1 s1)) (gc_state.h2 s1)) =
              heap_length
                (APPEND (APPEND (FILTER isDataElement (gc_state.heap s2)) (gc_state.h1 s2)) (gc_state.h2 s2)) ∧
            heap_length (FILTER isForwardPointer (gc_state.heap s1)) +
                  heap_length (FILTER isDataElement (gc_state.heap s1)) =
                heap_length (FILTER isForwardPointer (gc_state.heap s2)) +
                  heap_length (FILTER isDataElement (gc_state.heap s2)) ∧
              (balanced_state c s1 → balanced_state c s2) ∧ (has_bad_ref c s2 → has_bad_ref c s1)

/- HOL4: RootsRefs [] [] ∧
  (∀ptrs m b refs roots ptr a.
     RootsRefs (DataElement ptrs m b::refs) roots ⇒
     RootsRefs (DataElement (Pointer ptr a::ptrs) m b::refs) (Pointer ptr a::roots)) ∧
  (∀ptrs m b refs roots a.
     RootsRefs (DataElement ptrs m b::refs) roots ⇒ RootsRefs (DataElement (Data a::ptrs) m b::refs) (Data a::roots)) ∧
  (∀refs roots m b. RootsRefs refs roots ⇒ RootsRefs (DataElement [] m b::refs) roots) ∧
  (∀refs roots n. RootsRefs refs roots ⇒ RootsRefs (Unused n::refs) roots) ∧
  ∀_0 _1 _2 refs roots. RootsRefs refs roots ⇒ RootsRefs (ForwardPointer _0 _1 _2::refs) roots -/
inductive RootsRefs : {α β : Type} → List (heap_element α β) → List (heap_address α) → Prop where
  | rule1 : RootsRefs ([] : List (heap_element α β)) []
  | rule2 : ∀ (ptrs : List (heap_address α)) (m : Nat) (b : β) (refs : List (heap_element α β)) (roots : List (heap_address α))
        (ptr : Nat) (a : α),
        RootsRefs (heap_element.DataElement ptrs m b :: refs) roots →
          RootsRefs (heap_element.DataElement (heap_address.Pointer ptr a :: ptrs) m b :: refs)
            (heap_address.Pointer ptr a :: roots)
  | rule3 : ∀ (ptrs : List (heap_address α)) (m : Nat) (b : β) (refs : List (heap_element α β)) (roots : List (heap_address α))
        (a : α),
        RootsRefs (heap_element.DataElement ptrs m b :: refs) roots →
          RootsRefs (heap_element.DataElement (heap_address.Data a :: ptrs) m b :: refs) (heap_address.Data a :: roots)
  | rule4 : ∀ (refs : List (heap_element α β)) (roots : List (heap_address α)) (m : Nat) (b : β),
        RootsRefs refs roots → RootsRefs (heap_element.DataElement [] m b :: refs) roots
  | rule5 : ∀ (refs : List (heap_element α β)) (roots : List (heap_address α)) (n : Nat),
        RootsRefs refs roots → RootsRefs (heap_element.Unused n :: refs) roots
  | rule6 : ∀ (_0 : Nat) (_1 : α) (_2 : Nat) (refs : List (heap_element α β)) (roots : List (heap_address α)),
        RootsRefs refs roots → RootsRefs (heap_element.ForwardPointer _0 _1 _2 :: refs) roots

end gen_gc_partial
