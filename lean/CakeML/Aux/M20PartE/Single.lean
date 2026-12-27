import CakeML.Aux.M20PartE.Bitmap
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


variable {conf : config} {curr : word α} {aw : arch_width}

theorem lowTwo (w : word α) (ht : 2 < dimindex α) :
    word_lo w (n2w 2) ↔ w = n2w 0 ∨ w = n2w 1 := by
  have hh := Nat.lt_trans ht Nat.lt_two_pow_self
  have e (n : Nat) (hn : n ≤ 2) : (n2w n : word α).toNat = n :=
    Nat.mod_eq_of_lt (by omega)
  unfold word_lo w2n
  rw [e _ (by decide)]
  constructor
  · intro h
    rcases (show w.toNat = 0 ∨ w.toNat = 1 by omega) with h|h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq (h.trans (e 1 (by decide)).symm))
  · rintro (rfl|rfl) <;> rw [e _ (by decide)] <;> decide

theorem word_gc_moveBits (b : Base s aw conf curr)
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
    {i pa i1 pa1 : word α} {m m1 : word α → word_loc α}
    {w : word α} {stk out rest : List (word_loc α)}
    (hm : bm (w,stk,i,pa,curr,m,s.mdomain) = some (out,rest,i1,pa1,m1,True)) :
    BitRun s false aw (word_gc_move_code aw conf) w stk (heap i pa m) out rest (heap i1 pa1 m1) := by
  induction stk generalizing w i pa m out with
  | nil =>
    rw [ub] at hm
    split at hm
    next hw =>
      simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
      exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
    next hw0 =>
      split at hm
      next hw =>
        simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
      · contradiction
  | cons x xs ih =>
    rw [ub] at hm
    split at hm
    next hw =>
      simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
      exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
    next hw0 =>
      split at hm
      next hw =>
        simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
      next hw1 =>
        have hn := mt (lowTwo w b.params.two).mp (not_or.mpr ⟨hw0,hw1⟩)
        dsimp only at hm
        split at hm
        next hb =>
          generalize he : bm _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys,rs',ii,pp,mm,c⟩ := z
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
            exact bitEven b.params hn hb (ih he)
        next hb =>
          generalize he : word_gc_move _ _ = z at hm
          obtain ⟨y,ii,pp,mm,c⟩ := z
          dsimp only at hm
          generalize ht : bm _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys,rs',ii',pp',mm',c'⟩ := z
            simp only [Option.some.injEq,Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            exact bitOdd b.params hn hb (word_gc_moveMoved b he) (ih ht)

theorem word_gen_gc_moveBits (b : Base s aw conf curr)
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
    {i pa ib pb ib1 pb1 i1 pa1 : word α} {m m1 : word α → word_loc α}
    {w : word α} {stk out rest : List (word_loc α)}
    (hm : bm (w,stk,i,pa,ib,pb,curr,m,s.mdomain) = some (out,rest,i1,pa1,ib1,pb1,m1,True)) :
    BitRun s true aw (word_gen_gc_move_code aw conf) w stk (heap i pa m ib pb) out rest (heap i1 pa1 m1 ib1 pb1) := by
  induction stk generalizing w i pa ib pb m out with
  | nil =>
    rw [ub] at hm
    split at hm
    next hw =>
      simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
      exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
    next hw0 =>
      split at hm
      next hw =>
        simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
      · contradiction
  | cons x xs ih =>
    rw [ub] at hm
    split at hm
    next hw =>
      simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
      exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
    next hw0 =>
      split at hm
      next hw =>
        simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
      next hw1 =>
        have hn := mt (lowTwo w b.params.two).mp (not_or.mpr ⟨hw0,hw1⟩)
        dsimp only at hm
        split at hm
        next hb =>
          generalize he : bm _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys,rs',ii,pp,jj,qq,mm,c⟩ := z
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
            exact bitEven b.params hn hb (ih he)
        next hb =>
          generalize he : word_gen_gc_move _ _ = z at hm
          obtain ⟨y,ii,pp,jj,qq,mm,c⟩ := z
          dsimp only at hm
          generalize ht : bm _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys,rs',ii',pp',jj',qq',mm',c'⟩ := z
            simp only [Option.some.injEq,Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            exact bitOdd b.params hn hb (word_gen_gc_moveMoved b he) (ih ht)

theorem word_gen_gc_partial_moveBits (b : Base s aw conf curr)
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
    {i pa i1 pa1 : word α} {m m1 : word α → word_loc α}
    {w : word α} {stk out rest : List (word_loc α)}
    (hm : bm (w,stk,i,pa,curr,m,s.mdomain,gs,rs) = some (out,rest,i1,pa1,m1,True)) :
    BitRun s false aw (word_gen_gc_partial_move_code aw conf) w stk (heap i pa m) out rest (heap i1 pa1 m1) := by
  induction stk generalizing w i pa m out with
  | nil =>
    rw [ub] at hm
    split at hm
    next hw =>
      simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
      exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
    next hw0 =>
      split at hm
      next hw =>
        simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
      · contradiction
  | cons x xs ih =>
    rw [ub] at hm
    split at hm
    next hw =>
      simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
      exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
    next hw0 =>
      split at hm
      next hw =>
        simp only [Option.some.injEq,Prod.mk.injEq,and_true] at hm
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hm
        exact bitStop ((lowTwo w b.params.two).mpr (by simp [hw]))
      next hw1 =>
        have hn := mt (lowTwo w b.params.two).mp (not_or.mpr ⟨hw0,hw1⟩)
        dsimp only at hm
        split at hm
        next hb =>
          generalize he : bm _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys,rs',ii,pp,mm,c⟩ := z
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
            exact bitEven b.params hn hb (ih he)
        next hb =>
          generalize he : word_gen_gc_partial_move _ _ = z at hm
          obtain ⟨y,ii,pp,mm,c⟩ := z
          dsimp only at hm
          generalize ht : bm _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys,rs',ii',pp',mm',c'⟩ := z
            simp only [Option.some.injEq,Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            exact bitOdd b.params hn hb (word_gen_gc_partial_moveMoved b hg hr he) (ih ht)


theorem bitExec {g : Bool} {w : word α} {x : Scratch α} {h h' : Heap α}
    {init used stk out rest : List (word_loc α)}
    (f : Fit s g h x (Word w) (Word (offset α used.length)))
    (hs : s.stack = (init ++ used) ++ stk) (hu : s.use_stack = true)
    (hp : s.stack_space = init.length) (hr : Room α s.stack.length)
    (b : BitRun s g aw p w stk h out rest h') :
    ∃ y r, Run s (bitCode aw p) (atStack s init (used ++ out) rest g h' y r) := by
  rw [hs] at hr
  obtain ⟨y,r,he⟩ := b s rfl rfl rfl hu init used hp hr x
  refine ⟨y,r,?_⟩
  have heq : atStack s init used stk g h x (Word w) = s := by
    unfold atStack
    rw [← hs]
    exact fitFrame f
  rw [heq] at he
  exact he

end Aux.M20PartE
