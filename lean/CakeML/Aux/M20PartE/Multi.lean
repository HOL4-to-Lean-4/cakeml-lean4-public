import CakeML.Aux.M20PartE.Maps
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
theorem word_gc_moveMaps (b : Base s aw conf curr)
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
    {i pa i1 pa1 : word α} {m m1 : word α → word_loc α}
    (len : ∀ (w : word_loc α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α),
    ms (w, stack, bitmaps, i, pa, curr, m, dm) = some (xs, stack1, i1, pa1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1)
    (msb : ∀ v : word α, word_msb v = (word_lsr v (dimindex α - 1) ≠ n2w 0))
    (bound : s.bitmaps.length < dimword α - 1)
    {w : word α} {stk out rest : List (word_loc α)}
    (hm : ms (Word w,stk,s.bitmaps,i,pa,curr,m,s.mdomain) = some (out,rest,i1,pa1,m1,True)) :
    MapRun s false aw (word_gc_move_code aw conf) w stk (heap i pa m) out rest (heap i1 pa1 m1) := by
  generalize he : s.bitmaps.length - w2n (w-1) = n
  induction n using Nat.strongRecOn generalizing w stk i pa m out with
  | ind n ih =>
    have hl : stk.length = out.length + rest.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    rw [um _ _ _ _ _ _ _ _ _ ⟨hm,bound,(arch aw b.params.width).2.2⟩] at hm
    cases hd : DROP (w2n (word_sub w (n2w 1))) s.bitmaps with
    | nil => rw [hd] at hm; contradiction
    | cons v vs =>
      rw [hd] at hm
      dsimp only at hm
      have hd' : s.bitmaps.drop (w2n (w-1)) = v :: vs := hd
      generalize hb : bm _ = z at hm
      cases z with
      | none => contradiction
      | some z =>
        obtain ⟨ys,st,ii,pp,mm,c⟩ := z
        dsimp only at hm
        split at hm
        next hv =>
          simp only [Option.some.injEq,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
          exact mapLast b.params hd' (word_gc_moveBits b bm ub hb)
            (Classical.byContradiction (fun h => hv ((msb v).mpr h)))
        next hv =>
          generalize ht : ms _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys',st',ii',pp',mm',c'⟩ := z
            simp only [Option.some.injEq,Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            have hlt : st.length = ys'.length + st'.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ ht
            have hdrop := (dropSome hd').1
            have hn := (indexNext bound hd').2
            have hnext : s.bitmaps.length - w2n (w+1-1) < n := by omega
            refine mapMore b.params hd' (word_gc_moveBits b bm ub hb)
              ((msb v).mp (Classical.byContradiction hv)) ?_ (ih _ hnext ht rfl)
            simp only [APPEND,List.length_append] at hl
            omega

theorem word_gen_gc_moveMaps (b : Base s aw conf curr)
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
    {i pa ib pb ib1 pb1 i1 pa1 : word α} {m m1 : word α → word_loc α}
    (len : ∀ (w : word_loc α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i : word α) (pa : word α) (ib : word α) (pb : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (ib1 : word α) (pb1 : word α) (m1 : word α → word_loc α),
    ms (w, stack, bitmaps, i, pa, ib, pb, curr, m, dm) =
        some (xs, stack1, i1, pa1, ib1, pb1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1)
    (msb : ∀ v : word α, word_msb v = (word_lsr v (dimindex α - 1) ≠ n2w 0))
    (bound : s.bitmaps.length < dimword α - 1)
    {w : word α} {stk out rest : List (word_loc α)}
    (hm : ms (Word w,stk,s.bitmaps,i,pa,ib,pb,curr,m,s.mdomain) = some (out,rest,i1,pa1,ib1,pb1,m1,True)) :
    MapRun s true aw (word_gen_gc_move_code aw conf) w stk (heap i pa m ib pb) out rest (heap i1 pa1 m1 ib1 pb1) := by
  generalize he : s.bitmaps.length - w2n (w-1) = n
  induction n using Nat.strongRecOn generalizing w stk i pa ib pb m out with
  | ind n ih =>
    have hl : stk.length = out.length + rest.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    rw [um _ _ _ _ _ _ _ _ _ _ _ ⟨hm,bound,(arch aw b.params.width).2.2⟩] at hm
    cases hd : DROP (w2n (word_sub w (n2w 1))) s.bitmaps with
    | nil => rw [hd] at hm; contradiction
    | cons v vs =>
      rw [hd] at hm
      dsimp only at hm
      have hd' : s.bitmaps.drop (w2n (w-1)) = v :: vs := hd
      generalize hb : bm _ = z at hm
      cases z with
      | none => contradiction
      | some z =>
        obtain ⟨ys,st,ii,pp,jj,qq,mm,c⟩ := z
        dsimp only at hm
        split at hm
        next hv =>
          simp only [Option.some.injEq,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
          exact mapLast b.params hd' (word_gen_gc_moveBits b bm ub hb)
            (Classical.byContradiction (fun h => hv ((msb v).mpr h)))
        next hv =>
          generalize ht : ms _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys',st',ii',pp',jj',qq',mm',c'⟩ := z
            simp only [Option.some.injEq,Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            have hlt : st.length = ys'.length + st'.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
            have hdrop := (dropSome hd').1
            have hn := (indexNext bound hd').2
            have hnext : s.bitmaps.length - w2n (w+1-1) < n := by omega
            refine mapMore b.params hd' (word_gen_gc_moveBits b bm ub hb)
              ((msb v).mp (Classical.byContradiction hv)) ?_ (ih _ hnext ht rfl)
            simp only [APPEND,List.length_append] at hl
            omega

theorem word_gen_gc_partial_moveMaps (b : Base s aw conf curr)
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
    {i pa i1 pa1 : word α} {m m1 : word α → word_loc α}
    (len : ∀ (w : word_loc α) (stack : List (word_loc α)) (bitmaps : List (word α)) (i : word α) (pa : word α) (curr : word α) (m : word α → word_loc α) (dm : word α → Prop) (gs : word α) (rs : word α) (xs : List (word_loc α)) (stack1 : List (word_loc α)) (i1 : word α) (pa1 : word α) (m1 : word α → word_loc α),
    ms (w, stack, bitmaps, i, pa, curr, m, dm, gs, rs) =
        some (xs, stack1, i1, pa1, m1, True) →
      LENGTH stack = LENGTH xs + LENGTH stack1)
    (msb : ∀ v : word α, word_msb v = (word_lsr v (dimindex α - 1) ≠ n2w 0))
    (bound : s.bitmaps.length < dimword α - 1)
    {w : word α} {stk out rest : List (word_loc α)}
    (hm : ms (Word w,stk,s.bitmaps,i,pa,curr,m,s.mdomain,gs,rs) = some (out,rest,i1,pa1,m1,True)) :
    MapRun s false aw (word_gen_gc_partial_move_code aw conf) w stk (heap i pa m) out rest (heap i1 pa1 m1) := by
  generalize he : s.bitmaps.length - w2n (w-1) = n
  induction n using Nat.strongRecOn generalizing w stk i pa m out with
  | ind n ih =>
    have hl : stk.length = out.length + rest.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm
    rw [um _ _ _ _ _ _ _ _ _ _ _ ⟨hm,bound,(arch aw b.params.width).2.2⟩] at hm
    cases hd : DROP (w2n (word_sub w (n2w 1))) s.bitmaps with
    | nil => rw [hd] at hm; contradiction
    | cons v vs =>
      rw [hd] at hm
      dsimp only at hm
      have hd' : s.bitmaps.drop (w2n (w-1)) = v :: vs := hd
      generalize hb : bm _ = z at hm
      cases z with
      | none => contradiction
      | some z =>
        obtain ⟨ys,st,ii,pp,mm,c⟩ := z
        dsimp only at hm
        split at hm
        next hv =>
          simp only [Option.some.injEq,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hm
          exact mapLast b.params hd' (word_gen_gc_partial_moveBits b hg hr bm ub hb)
            (Classical.byContradiction (fun h => hv ((msb v).mpr h)))
        next hv =>
          generalize ht : ms _ = z at hm
          cases z with
          | none => contradiction
          | some z =>
            obtain ⟨ys',st',ii',pp',mm',c'⟩ := z
            simp only [Option.some.injEq,Prod.mk.injEq,eq_iff_iff,iff_true] at hm
            obtain ⟨rfl,rfl,rfl,rfl,rfl,hc,hc'⟩ := hm
            have := eq_true hc
            have := eq_true hc'
            subst c c'
            have hlt : st.length = ys'.length + st'.length := len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht
            have hdrop := (dropSome hd').1
            have hn := (indexNext bound hd').2
            have hnext : s.bitmaps.length - w2n (w+1-1) < n := by omega
            refine mapMore b.params hd' (word_gen_gc_partial_moveBits b hg hr bm ub hb)
              ((msb v).mp (Classical.byContradiction hv)) ?_ (ih _ hnext ht rfl)
            simp only [APPEND,List.length_append] at hl
            omega

end Aux.M20PartE
