import CakeML.Compiler.Backend.Gc.GcShared

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace gen_gc
open HOL
open gc_shared (ADDR_MAP Data DataElement Pointer empty_state gc_forward_ptr gc_state heap_address heap_addresses heap_element heap_expand heap_length heap_lookup heap_map heap_map1 heap_ok heaps_similar isDataElement isForwardPointer reachable_addresses)

structure gen_gc_conf (α : Type) where
  limit : Nat
  isRef : α → Prop
  deriving Inhabited

/- HOL4: (∀conf state d. gc_move conf state (Data d) = (Data d,state)) ∧
  ∀conf state ptr d.
    gc_move conf state (Pointer ptr d) =
    case heap_lookup ptr state.heap of
      NONE => (Pointer ptr d,state with ok := F)
    | SOME (Unused v9) => (Pointer ptr d,state with ok := F)
    | SOME (ForwardPointer v10 v11 v12) => (Pointer v10 d,state)
    | SOME (DataElement xs l dd) =>
      (let
         ok = (state.ok ∧ l + 1 ≤ state.n);
         n = state.n − (l + 1)
       in
         if conf.isRef dd then
           (let
              r4 = DataElement xs l dd::state.r4;
              (heap,ok) = gc_forward_ptr ptr state.heap (state.a + n) d ok
            in
              (Pointer (state.a + n) d,state with <|r4 := r4; n := n; heap := heap; ok := ok|>))
         else
           (let
              h2 = state.h2 ++ [DataElement xs l dd];
              (heap,ok) = gc_forward_ptr ptr state.heap state.a d ok;
              a = state.a + l + 1
            in
              (Pointer state.a d,state with <|h2 := h2; n := n; a := a; heap := heap; ok := ok|>))) -/
def gc_move {α β : Type} : gen_gc_conf β → gc_state α β → heap_address α → heap_address α × gc_state α β
  | conf, state, heap_address.Data d => (heap_address.Data d, state)
  | conf, state, heap_address.Pointer ptr d =>
    match heap_lookup ptr (gc_state.heap state) with
    | none => (heap_address.Pointer ptr d, { state with ok := False })
    | some v1 =>
      match v1 with
      | .Unused _ => (heap_address.Pointer ptr d, { state with ok := False })
      | .ForwardPointer v10 _ _ => (heap_address.Pointer v10 d, state)
      | .DataElement xs l dd =>
        let ok := gc_state.ok state ∧ l + 1 ≤ gc_state.n state;
        let n := gc_state.n state - (l + 1);
        if gen_gc_conf.isRef conf dd then
          let r4 := heap_element.DataElement xs l dd :: gc_state.r4 state;
          let (heap, ok) := gc_forward_ptr ptr (gc_state.heap state) (gc_state.a state + n) d ok;
          (heap_address.Pointer (gc_state.a state + n) d, { state with r4 := r4, n := n, ok := ok, heap := heap })
        else
          let h2 := APPEND (gc_state.h2 state) [heap_element.DataElement xs l dd];
          let (heap, ok) := gc_forward_ptr ptr (gc_state.heap state) (gc_state.a state) d ok;
          let a := gc_state.a state + l + 1;
          (heap_address.Pointer (gc_state.a state) d, { state with h2 := h2, a := a, n := n, ok := ok, heap := heap })

/- HOL4: (∀conf state. gc_move_list conf state [] = ([],state)) ∧
  ∀conf state x xs.
    gc_move_list conf state (x::xs) =
    (let (x,state) = gc_move conf state x; (xs,state) = gc_move_list conf state xs in (x::xs,state)) -/
def gc_move_list {α β : Type} : gen_gc_conf β → gc_state α β → List (heap_address α) → List (heap_address α) × gc_state α β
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

theorem gc_move_dataAux_h1 {α β : Type} (conf : gen_gc_conf β) (state : gc_state α β) (x : heap_address α) :
    (gc_move conf state x).2.h1 = state.h1 := by
  cases x with
  | Data => rfl
  | Pointer ptr d =>
    simp only [gc_move]
    repeat' split
    all_goals rfl

theorem gc_move_dataAux_list {α β : Type} (conf : gen_gc_conf β) (xs : List (heap_address α)) :
    ∀ state : gc_state α β, (gc_move_list conf state xs).2.h1 = state.h1 := by
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih => intro state; exact (ih _).trans (gc_move_dataAux_h1 conf state x)
def gc_move_data {α β : Type} (conf : gen_gc_conf β) (state : gc_state α β) : gc_state α β :=
  match gc_state.h2 state with
  | [] => state
  | h :: h2 =>
    if hl : gen_gc_conf.limit conf < heap_length (APPEND (gc_state.h1 state) (h :: h2)) then { state with ok := False }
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
termination_by gen_gc_conf.limit conf - heap_length (gc_state.h1 state)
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

/- HOL4: ∀state conf.
    gc_move_refs conf state =
    case state.r2 of
      [] => state with <|r3 := []; r1 := state.r3 ++ state.r1|>
    | Unused v7::v1 => state with ok := F
    | ForwardPointer v8 v9 v10::v1 => state with ok := F
    | DataElement xs l d::v1 =>
      (let
         (xs',state') = gc_move_list conf state xs;
         r3 = state'.r3 ++ [DataElement xs' l d]
       in
         gc_move_refs conf (state' with <|r2 := v1; r3 := r3|>)) -/
def gc_move_refs {α β : Type} (conf : gen_gc_conf β) (state : gc_state α β) : gc_state α β :=
  match hr : gc_state.r2 state with
  | [] => { state with r3 := [], r1 := APPEND (gc_state.r3 state) (gc_state.r1 state) }
  | ref :: r2 =>
    match ref with
    | .DataElement xs l d =>
      let (xs', state') := gc_move_list conf state xs;
      let r3 := APPEND (gc_state.r3 state') [heap_element.DataElement xs' l d];
      gc_move_refs conf { state' with r2 := r2, r3 := r3 }
    | _ => { state with ok := False }
termination_by heap_length (gc_state.r2 state)
decreasing_by rw [hr]; exact gc_move_dataAux_pos _ _

/-- HOL4's equation -/
theorem gc_move_refs_eqn {α β : Type} : ∀ (state : gc_state α β) (conf : gen_gc_conf β), gc_move_refs conf state =
  match gc_state.r2 state with
  | [] => { state with r3 := [], r1 := APPEND (gc_state.r3 state) (gc_state.r1 state) }
  | ref :: r2 =>
    match ref with
    | .DataElement xs l d =>
      let (xs', state') := gc_move_list conf state xs;
      let r3 := APPEND (gc_state.r3 state') [heap_element.DataElement xs' l d];
      gc_move_refs conf { state' with r3 := r3, r2 := r2 }
    | _ => { state with ok := False } := by
  intro state conf
  rcases state with ⟨_, _, _, _, _, r2, _, _, _, _, _, _⟩
  rw [gc_move_refs]
  rcases r2 with _ | ⟨ref, r2⟩
  · rfl
  · cases ref <;> rfl

/- HOL4: ∀state conf clock.
    gc_move_loop conf state clock =
    case state.r4 of
      [] =>
        (case state.h2 of
           [] => state
         | h::h2 =>
           (let
              state' = gc_move_data conf state
            in
              if clock = 0 then state' with ok := F else gc_move_loop conf state' (clock − 1)))
    | h::r4 =>
      (let
         state' = gc_move_refs conf (state with <|r2 := state.r4; r4 := []|>)
       in
         if clock = 0 then state' with ok := F else gc_move_loop conf state' (clock − 1)) -/
def gc_move_loop {α β : Type} (conf : gen_gc_conf β) (state : gc_state α β) (clock : Nat) : gc_state α β :=
  match gc_state.r4 state with
  | [] =>
    (match gc_state.h2 state with
    | [] => state
    | _ :: _ =>
      let state' := gc_move_data conf state;
      if clock = 0 then { state' with ok := False } else gc_move_loop conf state' (clock - 1))
  | _ :: _ =>
    let state' := gc_move_refs conf { state with r4 := [], r2 := gc_state.r4 state };
    if clock = 0 then { state' with ok := False } else gc_move_loop conf state' (clock - 1)

/- HOL4: ∀conf roots heap.
    gen_gc conf (roots,heap) =
    (let
       state = empty_state with <|heap := heap; n := conf.limit; ok := (heap_length heap = conf.limit)|>;
       (roots,state) = gc_move_list conf state roots;
       state = gc_move_loop conf state conf.limit
     in
       (roots,state)) -/
def gen_gc {α β : Type} : gen_gc_conf β → List (heap_address α) × List (heap_element α β) → List (heap_address α) × gc_state α β
  | conf, (roots, heap) =>
    let state :=
      { empty_state with n := gen_gc_conf.limit conf, ok := heap_length heap = gen_gc_conf.limit conf, heap := heap };
    let (roots, state) := gc_move_list conf state roots;
    let state := gc_move_loop conf state (gen_gc_conf.limit conf);
    (roots, state)

/- HOL4: ∀conf state ptr.
    is_final conf state ptr ⇔
    (let
       h1end = heap_length state.h1;
       r3start = state.a + state.n + heap_length state.r4;
       r3end = r3start + heap_length state.r3;
       r1start = r3end + heap_length state.r2
     in
       ptr < h1end ∨ r1start ≤ ptr ∨ r3start ≤ ptr ∧ ptr < r3end) -/
def is_final {β γ : Type} (conf : α) (state : gc_state β γ) (ptr : Nat) : Prop :=
  let h1end := heap_length (gc_state.h1 state);
  let r3start := gc_state.a state + gc_state.n state + heap_length (gc_state.r4 state);
  let r3end := r3start + heap_length (gc_state.r3 state);
  let r1start := r3end + heap_length (gc_state.r2 state);
  ptr < h1end ∨ r1start ≤ ptr ∨ r3start ≤ ptr ∧ ptr < r3end

/- HOL4: ∀conf state heap0 roots0.
    gc_inv conf state heap0 roots0 ⇔
    (let
       heap' = state.h1 ++ state.h2 ++ heap_expand state.n ++ state.r4 ++ state.r3 ++ state.r2 ++ state.r1
     in
       heap_length (state.h1 ++ state.h2) = state.a ∧
       state.a + state.n + heap_length (state.r4 ++ state.r3 ++ state.r2 ++ state.r1) = conf.limit ∧
       heap_length (FILTER (λh. ¬isForwardPointer h) state.heap) = state.n ∧ heap_length state.heap = conf.limit ∧
       state.ok ∧ heap_ok heap0 conf.limit ∧ heaps_similar heap0 state.heap ∧ EVERY isDataElement state.h1 ∧
       EVERY isDataElement state.h2 ∧ EVERY isDataElement state.r1 ∧ EVERY isDataElement state.r2 ∧
       EVERY isDataElement state.r3 ∧ EVERY isDataElement state.r4 ∧
       (∀x l d. MEM (DataElement x l d) (state.r4 ++ state.r3 ++ state.r2 ++ state.r1) ⇒ conf.isRef d) ∧
       BIJ (heap_map1 state.heap) (FDOM (heap_map 0 state.heap))
         (heap_addresses 0 (state.h1 ++ state.h2) ∪
          heap_addresses (state.a + state.n) (state.r4 ++ state.r3 ++ state.r2 ++ state.r1)) ∧
       ∀i j.
         FLOOKUP (heap_map 0 state.heap) i = SOME j ⇒
         ∃xs l d.
           heap_lookup i heap0 = SOME (DataElement xs l d) ∧
           heap_lookup j heap' =
           SOME (DataElement (if is_final conf state j then ADDR_MAP (heap_map1 state.heap) xs else xs) l d) ∧
           reachable_addresses roots0 heap0 i ∧
           ∀ptr d. MEM (Pointer ptr d) xs ∧ is_final conf state j ⇒ ptr ∈ FDOM (heap_map 0 state.heap)) -/
def gc_inv {α β : Type} (conf : gen_gc_conf β) (state : gc_state α β) (heap0 : List (heap_element α β)) (roots0 : List (heap_address α)) : Prop :=
  let heap' :=
    APPEND
      (APPEND
        (APPEND
          (APPEND (APPEND (APPEND (gc_state.h1 state) (gc_state.h2 state)) (heap_expand (gc_state.n state)))
            (gc_state.r4 state))
          (gc_state.r3 state))
        (gc_state.r2 state))
      (gc_state.r1 state);
  heap_length (APPEND (gc_state.h1 state) (gc_state.h2 state)) = gc_state.a state ∧
    gc_state.a state + gc_state.n state +
          heap_length
            (APPEND (APPEND (APPEND (gc_state.r4 state) (gc_state.r3 state)) (gc_state.r2 state)) (gc_state.r1 state)) =
        gen_gc_conf.limit conf ∧
      heap_length (FILTER (fun h => ¬isForwardPointer h) (gc_state.heap state)) = gc_state.n state ∧
        heap_length (gc_state.heap state) = gen_gc_conf.limit conf ∧
          gc_state.ok state ∧
            heap_ok heap0 (gen_gc_conf.limit conf) ∧
              heaps_similar heap0 (gc_state.heap state) ∧
                EVERY isDataElement (gc_state.h1 state) ∧
                  EVERY isDataElement (gc_state.h2 state) ∧
                    EVERY isDataElement (gc_state.r1 state) ∧
                      EVERY isDataElement (gc_state.r2 state) ∧
                        EVERY isDataElement (gc_state.r3 state) ∧
                          EVERY isDataElement (gc_state.r4 state) ∧
                            (∀ (x : List (heap_address α)) (l : Nat) (d : β),
                                IN (heap_element.DataElement x l d)
                                    (LIST_TO_SET
                                      (APPEND
                                        (APPEND (APPEND (gc_state.r4 state) (gc_state.r3 state)) (gc_state.r2 state))
                                        (gc_state.r1 state))) →
                                  gen_gc_conf.isRef conf d) ∧
                              BIJ (heap_map1 (gc_state.heap state)) (FDOM (heap_map 0 (gc_state.heap state)))
                                  (UNION (heap_addresses 0 (APPEND (gc_state.h1 state) (gc_state.h2 state)))
                                    (heap_addresses (gc_state.a state + gc_state.n state)
                                      (APPEND
                                        (APPEND (APPEND (gc_state.r4 state) (gc_state.r3 state)) (gc_state.r2 state))
                                        (gc_state.r1 state)))) ∧
                                ∀ (i j : Nat),
                                  FLOOKUP (heap_map 0 (gc_state.heap state)) i = some j →
                                    ∃ xs l d,
                                      heap_lookup i heap0 = some (heap_element.DataElement xs l d) ∧
                                        heap_lookup j heap' =
                                            some
                                              (heap_element.DataElement
                                                (if is_final conf state j then
                                                  ADDR_MAP (heap_map1 (gc_state.heap state)) xs
                                                else xs)
                                                l d) ∧
                                          reachable_addresses roots0 heap0 i ∧
                                            ∀ (ptr : Nat) (d : α),
                                              MEM (heap_address.Pointer ptr d) xs ∧ is_final conf state j →
                                                IN ptr (FDOM (heap_map 0 (gc_state.heap state)))

end gen_gc
