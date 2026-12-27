import CakeML.Aux.M20PartE.Multi
noncomputable section
namespace Aux.M20PartE
open Classical HOL stackSem stackLang asm stack_alloc backend_common
open wordSem (word_loc Word)
open word_gcFunctions
open data_to_word (config shift_length small_shift_length)
variable {α C F : Type} {s t u : state α C F} {p q : prog}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048


variable {aw : arch_width} {conf : config} {g : Bool} {h h1 h2 : Heap α}
    {w : word α} {init used stk rest out dst : List (word_loc α)}

def rootCode (aw : arch_width) (p : prog) :=
  While NotTest 9 (Reg 9) (list_Seq [move 0 9,sub_1_inst 9,add_bytes_in_word_inst aw 8,
    mapCode aw p,StackLoadAny 9 8])

def RootRun (s : state α C F) (g : Bool) (aw : arch_width) (p : prog)
    (stk : List (word_loc α)) (h : Heap α) (dst : List (word_loc α)) (h' : Heap α) :=
  stk ≠ [] ∧ (s.use_stack = true → ∀ init used, s.stack_space = init.length →
    Room α ((init ++ used) ++ stk).length → ∀ x r7,
    ∃ y r d, Run (extra (atStack s init used stk g h x r7) (HD stk)) (rootCode aw p)
      (extra (frame {s with stack := (init ++ used) ++ dst} g h' y r d) (Word (n2w 0))))

theorem rootZero : RootRun s g aw p [Word (n2w 0)] h [Word (n2w 0)] h := by
  refine ⟨by simp,?_⟩
  intro hu init used hsp hr x r7
  exact ⟨x,r7,Word (offset α used.length),stop (testSelf (x := n2w 0)
    (by simp [extra,set_var,get_var,lookUpd,HD])) (not_not.mpr rfl)⟩

theorem rootStep (hp : Params α aw conf) (hw : w ≠ n2w 0)
    (hl : stk.length = out.length + rest.length)
    (hm : MapRun s g aw p w stk h out rest h1)
    (ih : RootRun s g aw p rest h1 dst h2) :
    RootRun s g aw p (Word w :: stk) h ((Word w :: out) ++ dst) h2 := by
  refine ⟨by simp,?_⟩
  intro hu init used hsp hr x r7
  have h1r : Room α ((init ++ (used ++ [Word w])) ++ stk).length := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr
  obtain ⟨y,r,d,hb⟩ := hm hu init (used ++ [Word w]) hsp h1r {x with r0 := Word w} r7 w rfl hw
  have h2r : Room α ((init ++ ((used ++ [Word w]) ++ out)) ++ rest).length := by
    simpa only [List.length_append,hl,Nat.add_assoc] using h1r
  obtain ⟨z,r',d',hz⟩ := ih.2 hu init ((used ++ [Word w]) ++ out) hsp h2r y r
  have e : (init ++ ((used ++ [Word w]) ++ out)) ++ dst = (init ++ used) ++ ((Word w :: out) ++ dst) := by
    simp [List.append_assoc]
  rw [e] at hz
  refine ⟨z,r',d',step (testSelf (x := w) (by simp [extra,set_var,get_var,lookUpd,HD])) hw ?_ hz⟩
  simp only [list_Seq]
  refine seq (mov (x := Word w) (by simp [extra,set_var,get_var,lookUpd,HD])) ?_
  refine seq (subOne (x := w) (by simp [HD,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine seq (bump (x := offset α used.length) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hp.width) ?_
  have before : ∀ (t : state α C F), t = extra (atStack s init (used ++ [Word w]) stk g h
      {x with r0 := Word w} r7) (Word (w-1)) →
      Run t (mapCode aw p) (extra (atStack s init ((used ++ [Word w]) ++ out) rest g h1 y r) d) := by
    rintro _ rfl
    exact hb
  refine seq (before _ ?_) ?_
  · simp (disch := decide) only [List.length_append,List.length_cons,List.length_nil,offStep,List.append_assoc,List.cons_append,List.nil_append,HD,set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
    rfl
  cases rest with
  | nil => exact False.elim (ih.1 rfl)
  | cons a as =>
    refine finish (stackRead (init := init) (used := (used ++ [Word w]) ++ out) (a := a) (stk := as)
      (r := 9) (arch aw hp.width).2.2 rfl hsp h2r hu (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
    simp (disch := decide) only [HD,set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]

theorem rootExec {x : Scratch α} {r7 : word_loc α}
    (f : Fit s g h x r7 (Word (offset α used.length))) (h9 : get_var 9 s = some (HD stk))
    (hs : s.stack = (init ++ used) ++ stk) (hu : s.use_stack = true)
    (hp : s.stack_space = init.length) (hr : Room α s.stack.length)
    (b : RootRun s g aw p stk h dst h1) :
    ∃ y r d, Run s (rootCode aw p) (extra (frame {s with stack := (init ++ used) ++ dst} g h1 y r d) (Word (n2w 0))) := by
  rw [hs] at hr
  obtain ⟨y,r,d,he⟩ := b.2 hu init used hp hr x r7
  rw [extraInit f hs h9] at he
  exact ⟨y,r,d,he⟩


variable {curr : word α}
theorem word_gc_moveRoots (b : Base s aw conf curr)
    (bm : word α × List (word_loc α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → Option (List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop))
    (ub : (∀ (w : word α) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop),
    bm (w, stack, i1, pa1, curr, m, dm) =
      if w = n2w 0 then some ([], stack, i1, pa1, m, True)
      else
        if w = n2w 1 then some ([], stack, i1, pa1, m, True)
        else
          match stack with
          | [] => none
          | x :: xs =>
            if word_and w (n2w 1) = n2w 0 then
              match bm (word_lsr w 1, xs, i1, pa1, curr, m, dm) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (m, c) => some (x :: new, stack, i1, pa1, m, c)
            else
              let (x1, (i1, (pa1, (m1, c1)))) := word_gc_move conf (x, i1, pa1, curr, m, dm);
              match bm (word_lsr w 1, xs, i1, pa1, curr, m1, dm) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (m, c) => some (x1 :: new, stack, i1, pa1, m, c1 ∧ c)))
    (ms : word_loc α × List (word_loc α) × List (word α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → Option (List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop))
    (um : (∀ (w : word α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i1 : word α) (pa1 : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (x : List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop),
    ms (Word w, stack, bitmaps, i1, pa1, curr, m, dm) = some x ∧
        LENGTH bitmaps < dimword α - 1 ∧ misc.good_dimindex α →
      ms (Word w, stack, bitmaps, i1, pa1, curr, m, dm) =
        match DROP (w2n (word_sub w (n2w 1))) bitmaps with
        | [] => none
        | y :: _ =>
          match bm (y, stack, i1, pa1, curr, m, dm) with
          | none => none
          | some v1 =>
            match v1 with
            | (hd, v5) =>
              match v5 with
              | (ws, v9) =>
                match v9 with
                | (i2, v11) =>
                  match v11 with
                  | (pa2, v13) =>
                    match v13 with
                    | (m2, c2) =>
                      if ¬word_msb y then some (hd, ws, i2, pa2, m2, c2)
                      else
                        match
                          ms (Word (word_add w (n2w 1)), ws, bitmaps, i2, pa2, curr, m2, dm) with
                        | none => none
                        | some v =>
                          match v with
                          | (hd3, v2) =>
                            match v2 with
                            | (ws3, v4) =>
                              match v4 with
                              | (i3, v6) =>
                                match v6 with
                                | (pa3, v8) =>
                                  match v8 with
                                  | (m3, c3) => some (APPEND hd hd3, ws3, i3, pa3, m3, c2 ∧ c3)))
    (rt : List (word_loc α) × List (word α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → List (word_loc α) × word α × word α × (word α → word_loc α) × Prop)
    (ur : (∀ (bitmaps : List (word α)) (curr : word α) (dm : word α → Prop) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (m : word α → word_loc α) (stack2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α),
    rt (stack, bitmaps, i1, pa1, curr, m, dm) = (stack2, i2, pa2, m2, True) →
      rt (stack, bitmaps, i1, pa1, curr, m, dm) =
        match stack with
        | [] => (ARB, ARB, ARB, ARB, False)
        | w :: ws =>
          if w = Word (n2w 0) then (stack, i1, pa1, m, ws = [])
          else
            match ms (w, ws, bitmaps, i1, pa1, curr, m, dm) with
            | none => (ARB, ARB, ARB, ARB, False)
            | some v =>
              match v with
              | (new, v2) =>
                match v2 with
                | (stack, v4) =>
                  match v4 with
                  | (i2, v6) =>
                    match v6 with
                    | (pa2, v8) =>
                      match v8 with
                      | (m2, c2) =>
                        let (stack, (i, (pa, (m, c3)))) :=
                          rt (stack, bitmaps, i2, pa2, curr, m2, dm);
                        (APPEND (w :: new) stack, i, pa, m, c2 ∧ c3)))
    {i pa i1 pa1 : word α} {m m1 : word α → word_loc α}
    (len : ∀ (w : word_loc α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α),
    ms (w, stack, bitmaps, i, pa, curr, m, dm) = some (xs, stack1, i1, pa1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1)
    (msb : ∀ v : word α, word_msb v = (word_lsr v (dimindex α - 1) ≠ n2w 0))
    (bound : s.bitmaps.length < dimword α - 1)
    (loc : ∀ a b stk i pa m, ms (wordSem.Loc a b,stk,s.bitmaps,i,pa,curr,m,s.mdomain) = none)
    {stk dst : List (word_loc α)}
    (hm : rt (stk,s.bitmaps,i,pa,curr,m,s.mdomain) = (dst,i1,pa1,m1,True)) :
    RootRun s false aw (word_gc_move_code aw conf) stk (heap i pa m) dst (heap i1 pa1 m1) := by
  generalize he : stk.length = n
  induction n using Nat.strongRecOn generalizing stk i pa m dst with
  | ind n ih =>
    rw [ur _ _ _ _ _ _ _ _ _ _ _ hm] at hm
    cases stk with
    | nil => simp at hm
    | cons w ws =>
      dsimp only at hm
      split at hm
      next hw =>
        subst w
        simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact rootZero
      next hw =>
        cases w with
        | Loc a b' => simp only [loc,Prod.mk.injEq,eq_iff_iff,false_iff,not_true_eq_false,and_false] at hm
        | Word w =>
          generalize hb : ms _ = z at hm
          cases z with
          | none => simp at hm
          | some z =>
            obtain ⟨ys,st,ii,pp,mm,c⟩ := z
            dsimp only at hm
            generalize ht : rt _ = z at hm
            obtain ⟨ds,ii',pp',mm',c'⟩ := z
            simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            have hlt : ws.length = ys.length + st.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ hb
            have hnext : st.length < n := by simp only [List.length_cons] at he; omega
            exact rootStep b.params (fun e => hw (congrArg Word e)) hlt
              (word_gc_moveMaps b bm ub ms um len msb bound hb) (ih _ hnext ht rfl)

theorem word_gen_gc_moveRoots (b : Base s aw conf curr)
    (bm : word α × List (word_loc α) × word α × word α × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → Option (List (word_loc α) × List (word_loc α) × word α × word α × word α × word α × (word α → word_loc α) × Prop))
    (ub : (∀ (w : word α) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop),
    bm (w, stack, i1, pa1, ib1, pb1, curr, m, dm) =
      if w = n2w 0 then some ([], stack, i1, pa1, ib1, pb1, m, True)
      else
        if w = n2w 1 then some ([], stack, i1, pa1, ib1, pb1, m, True)
        else
          match stack with
          | [] => none
          | x :: xs =>
            if word_and w (n2w 1) = n2w 0 then
              match bm (word_lsr w 1, xs, i1, pa1, ib1, pb1, curr, m, dm) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (ib1, v10) =>
                          match v10 with
                          | (pb1, v12) =>
                            match v12 with
                            | (m, c) => some (x :: new, stack, i1, pa1, ib1, pb1, m, c)
            else
              let (x1, (i1, (pa1, (ib1, (pb1, (m1, c1)))))) := word_gen_gc_move conf (x, i1, pa1, ib1, pb1, curr, m, dm);
              match bm (word_lsr w 1, xs, i1, pa1, ib1, pb1, curr, m1, dm) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (ib1, v10) =>
                          match v10 with
                          | (pb1, v12) =>
                            match v12 with
                            | (m, c) => some (x1 :: new, stack, i1, pa1, ib1, pb1, m, c1 ∧ c)))
    (ms : word_loc α × List (word_loc α) × List (word α) × word α × word α × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → Option (List (word_loc α) × List (word_loc α) × word α × word α × word α × word α × (word α → word_loc α) × Prop))
    (um : (∀ (w : word α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (x : List (word_loc α) × List (word_loc α) × word α × word α × word α × word α × (word α → word_loc α) × Prop),
    ms (Word w, stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) = some x ∧
        LENGTH bitmaps < dimword α - 1 ∧ misc.good_dimindex α →
      ms (Word w, stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) =
        match DROP (w2n (word_sub w (n2w 1))) bitmaps with
        | [] => none
        | y :: _ =>
          match bm (y, stack, i1, pa1, ib1, pb1, curr, m, dm) with
          | none => none
          | some v1 =>
            match v1 with
            | (hd, v5) =>
              match v5 with
              | (ws, v9) =>
                match v9 with
                | (i2, v13) =>
                  match v13 with
                  | (pa2, v15) =>
                    match v15 with
                    | (ib2, v17) =>
                      match v17 with
                      | (pb2, v19) =>
                        match v19 with
                        | (m2, c2) =>
                          if ¬word_msb y then some (hd, ws, i2, pa2, ib2, pb2, m2, c2)
                          else
                            match
                              ms
                                (Word (word_add w (n2w 1)), ws, bitmaps, i2, pa2, ib2, pb2, curr, m2, dm) with
                            | none => none
                            | some v =>
                              match v with
                              | (hd3, v2) =>
                                match v2 with
                                | (ws3, v4) =>
                                  match v4 with
                                  | (i3, v6) =>
                                    match v6 with
                                    | (pa3, v8) =>
                                      match v8 with
                                      | (ib3, v10) =>
                                        match v10 with
                                        | (pb3, v12) =>
                                          match v12 with
                                          | (m3, c3) => some (APPEND hd hd3, ws3, i3, pa3, ib3, pb3, m3, c2 ∧ c3)))
    (rt : List (word_loc α) × List (word α) × word α × word α × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → List (word_loc α) × word α × word α × word α × word α × (word α → word_loc α) × Prop)
    (ur : (∀ (bitmaps : List (word α)) (ib1 : word α) (pb1 : word α) (curr : word α) (dm : word α → Prop) (ib2 : word α) (pb2 : word α) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (m : word α → word_loc α) (stack2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α),
    rt (stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) =
        (stack2, i2, pa2, ib2, pb2, m2, True) →
      rt (stack, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) =
        match stack with
        | [] => (ARB, ARB, ARB, ARB, ARB, ARB, False)
        | w :: ws =>
          if w = Word (n2w 0) then (stack, i1, pa1, ib1, pb1, m, ws = [])
          else
            match ms (w, ws, bitmaps, i1, pa1, ib1, pb1, curr, m, dm) with
            | none => (ARB, ARB, ARB, ARB, ARB, ARB, False)
            | some v =>
              match v with
              | (new, v2) =>
                match v2 with
                | (stack, v4) =>
                  match v4 with
                  | (i2, v6) =>
                    match v6 with
                    | (pa2, v8) =>
                      match v8 with
                      | (ib2, v10) =>
                        match v10 with
                        | (pb2, v12) =>
                          match v12 with
                          | (m2, c2) =>
                            let (stack, (i, (pa, (ib1, (pb1, (m, c3)))))) :=
                              rt (stack, bitmaps, i2, pa2, ib2, pb2, curr, m2, dm);
                            (APPEND (w :: new) stack, i, pa, ib1, pb1, m, c2 ∧ c3)))
    {i pa ib pb ib1 pb1 i1 pa1 : word α} {m m1 : word α → word_loc α}
    (len : ∀ (w : word_loc α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i : word α) (pa : word α) (ib : word α) (pb : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α),
    ms (w, stack, bitmaps, i, pa, ib, pb, curr, m, dm) =
        some (xs, stack1, i1, pa1, ib1, pb1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1)
    (msb : ∀ v : word α, word_msb v = (word_lsr v (dimindex α - 1) ≠ n2w 0))
    (bound : s.bitmaps.length < dimword α - 1)
    (loc : ∀ a b stk i pa ib pb m, ms (wordSem.Loc a b,stk,s.bitmaps,i,pa,ib,pb,curr,m,s.mdomain) = none)
    {stk dst : List (word_loc α)}
    (hm : rt (stk,s.bitmaps,i,pa,ib,pb,curr,m,s.mdomain) = (dst,i1,pa1,ib1,pb1,m1,True)) :
    RootRun s true aw (word_gen_gc_move_code aw conf) stk (heap i pa m ib pb) dst (heap i1 pa1 m1 ib1 pb1) := by
  generalize he : stk.length = n
  induction n using Nat.strongRecOn generalizing stk i pa ib pb m dst with
  | ind n ih =>
    rw [ur _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm] at hm
    cases stk with
    | nil => simp at hm
    | cons w ws =>
      dsimp only at hm
      split at hm
      next hw =>
        subst w
        simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact rootZero
      next hw =>
        cases w with
        | Loc a b' => simp only [loc,Prod.mk.injEq,eq_iff_iff,false_iff,not_true_eq_false,and_false] at hm
        | Word w =>
          generalize hb : ms _ = z at hm
          cases z with
          | none => simp at hm
          | some z =>
            obtain ⟨ys,st,ii,pp,jj,qq,mm,c⟩ := z
            dsimp only at hm
            generalize ht : rt _ = z at hm
            obtain ⟨ds,ii',pp',jj',qq',mm',c'⟩ := z
            simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            have hlt : ws.length = ys.length + st.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb
            have hnext : st.length < n := by simp only [List.length_cons] at he; omega
            exact rootStep b.params (fun e => hw (congrArg Word e)) hlt
              (word_gen_gc_moveMaps b bm ub ms um len msb bound hb) (ih _ hnext ht rfl)

theorem word_gen_gc_partial_moveRoots (b : Base s aw conf curr)
    {gs rs : word α}
    (hg : FLOOKUP s.store (Temp (n2w 0)) = some (Word gs))
    (hr : FLOOKUP s.store (Temp (n2w 1)) = some (Word rs))
    (bm : word α × List (word_loc α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) × word α × word α → Option (List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop))
    (ub : (∀ (w : word α) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (gs : word α) (rs : word α),
    bm (w, stack, i1, pa1, curr, m, dm, gs, rs) =
      if w = n2w 0 then some ([], stack, i1, pa1, m, True)
      else
        if w = n2w 1 then some ([], stack, i1, pa1, m, True)
        else
          match stack with
          | [] => none
          | x :: xs =>
            if word_and w (n2w 1) = n2w 0 then
              match bm (word_lsr w 1, xs, i1, pa1, curr, m, dm, gs, rs) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (m, c) => some (x :: new, stack, i1, pa1, m, c)
            else
              let (x1, (i1, (pa1, (m1, c1)))) := word_gen_gc_partial_move conf (x, i1, pa1, curr, m, dm, gs, rs);
              match bm (word_lsr w 1, xs, i1, pa1, curr, m1, dm, gs, rs) with
              | none => none
              | some v =>
                match v with
                | (new, v2) =>
                  match v2 with
                  | (stack, v4) =>
                    match v4 with
                    | (i1, v6) =>
                      match v6 with
                      | (pa1, v8) =>
                        match v8 with
                        | (m, c) => some (x1 :: new, stack, i1, pa1, m, c1 ∧ c)))
    (ms : word_loc α × List (word_loc α) × List (word α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) × word α × word α → Option (List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop))
    (um : (∀ (w : word α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i1 : word α) (pa1 : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (gs : word α) (rs : word α) (x : List (word_loc α) × List (word_loc α) × word α × word α × (word α → word_loc α) × Prop),
    ms (Word w, stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) = some x ∧
        LENGTH bitmaps < dimword α - 1 ∧ misc.good_dimindex α →
      ms (Word w, stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) =
        match DROP (w2n (word_sub w (n2w 1))) bitmaps with
        | [] => none
        | y :: _ =>
          match bm (y, stack, i1, pa1, curr, m, dm, gs, rs) with
          | none => none
          | some v1 =>
            match v1 with
            | (hd, v5) =>
              match v5 with
              | (ws, v9) =>
                match v9 with
                | (i2, v11) =>
                  match v11 with
                  | (pa2, v13) =>
                    match v13 with
                    | (m2, c2) =>
                      if ¬word_msb y then some (hd, ws, i2, pa2, m2, c2)
                      else
                        match
                          ms
                            (Word (word_add w (n2w 1)), ws, bitmaps, i2, pa2, curr, m2, dm, gs, rs) with
                        | none => none
                        | some v =>
                          match v with
                          | (hd3, v2) =>
                            match v2 with
                            | (ws3, v4) =>
                              match v4 with
                              | (i3, v6) =>
                                match v6 with
                                | (pa3, v8) =>
                                  match v8 with
                                  | (m3, c3) => some (APPEND hd hd3, ws3, i3, pa3, m3, c2 ∧ c3)))
    (rt : List (word_loc α) × List (word α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) × word α × word α → List (word_loc α) × word α × word α × (word α → word_loc α) × Prop)
    (ur : (∀ (bitmaps : List (word α)) (curr : word α) (dm : word α → Prop) (gs : word α) (rs : word α) (stack : List (word_loc α)) (i1 : word α) (pa1 : word α) (m : word α → word_loc α) (stack2 : List (word_loc α)) (i2 : word α) (pa2 : word α) (m2 : word α → word_loc α),
    rt (stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) =
        (stack2, i2, pa2, m2, True) →
      rt (stack, bitmaps, i1, pa1, curr, m, dm, gs, rs) =
        match stack with
        | [] => (ARB, ARB, ARB, ARB, False)
        | w :: ws =>
          if w = Word (n2w 0) then (stack, i1, pa1, m, ws = [])
          else
            match ms (w, ws, bitmaps, i1, pa1, curr, m, dm, gs, rs) with
            | none => (ARB, ARB, ARB, ARB, False)
            | some v =>
              match v with
              | (new, v2) =>
                match v2 with
                | (stack, v4) =>
                  match v4 with
                  | (i2, v6) =>
                    match v6 with
                    | (pa2, v8) =>
                      match v8 with
                      | (m2, c2) =>
                        let (stack, (i, (pa, (m, c3)))) :=
                          rt (stack, bitmaps, i2, pa2, curr, m2, dm, gs, rs);
                        (APPEND (w :: new) stack, i, pa, m, c2 ∧ c3)))
    {i pa i1 pa1 : word α} {m m1 : word α → word_loc α}
    (len : ∀ (w : word_loc α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (gs : word α) (rs : word α) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α),
    ms (w, stack, bitmaps, i, pa, curr, m, dm, gs, rs) =
        some (xs, stack1, i1, pa1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1)
    (msb : ∀ v : word α, word_msb v = (word_lsr v (dimindex α - 1) ≠ n2w 0))
    (bound : s.bitmaps.length < dimword α - 1)
    (loc : ∀ a b stk i pa m, ms (wordSem.Loc a b,stk,s.bitmaps,i,pa,curr,m,s.mdomain,gs,rs) = none)
    {stk dst : List (word_loc α)}
    (hm : rt (stk,s.bitmaps,i,pa,curr,m,s.mdomain,gs,rs) = (dst,i1,pa1,m1,True)) :
    RootRun s false aw (word_gen_gc_partial_move_code aw conf) stk (heap i pa m) dst (heap i1 pa1 m1) := by
  generalize he : stk.length = n
  induction n using Nat.strongRecOn generalizing stk i pa m dst with
  | ind n ih =>
    rw [ur _ _ _ _ _ _ _ _ _ _ _ _ _ hm] at hm
    cases stk with
    | nil => simp at hm
    | cons w ws =>
      dsimp only at hm
      split at hm
      next hw =>
        subst w
        simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact rootZero
      next hw =>
        cases w with
        | Loc a b' => simp only [loc,Prod.mk.injEq,eq_iff_iff,false_iff,not_true_eq_false,and_false] at hm
        | Word w =>
          generalize hb : ms _ = z at hm
          cases z with
          | none => simp at hm
          | some z =>
            obtain ⟨ys,st,ii,pp,mm,c⟩ := z
            dsimp only at hm
            generalize ht : rt _ = z at hm
            obtain ⟨ds,ii',pp',mm',c'⟩ := z
            simp only [Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            have hlt : ws.length = ys.length + st.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb
            have hnext : st.length < n := by simp only [List.length_cons] at he; omega
            exact rootStep b.params (fun e => hw (congrArg Word e)) hlt
              (word_gen_gc_partial_moveMaps b hg hr bm ub ms um len msb bound hb) (ih _ hnext ht rfl)


end Aux.M20PartE
