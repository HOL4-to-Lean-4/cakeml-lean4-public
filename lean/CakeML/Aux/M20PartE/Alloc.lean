import CakeML.Aux.M20PartE.Simple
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


open wordSem (theWord)
open sptree (fromAList toAList)
open data_to_word (Simple)

theorem lookupApply {st : fmap store_name (word_loc α)} {k : store_name}
    (hd : FDOM st k) (hw : wordSem.isWord (FAPPLY st k)) :
    FLOOKUP st k = some (Word (theWord (FAPPLY st k))) ∧
      FAPPLY st k = Word (theWord (FAPPLY st k)) := by
  unfold FDOM at hd
  unfold FLOOKUP FAPPLY at *
  cases h : st.look k with
  | none => simp [h] at hd
  | some x =>
    cases x with
    | Word w => exact ⟨rfl,rfl⟩
    | Loc => simp [h,wordSem.isWord] at hw

theorem moveWord {i pa old w : word α} {m : word α → word_loc α} {dm : word α → Prop}
    {conf : config} {v : word_loc α} {z : word α × word α × (word α → word_loc α) × Prop}
    (hm : word_gc_move conf (Word w,i,pa,old,m,dm) = (v,z)) : ∃ w', v = Word w' := by
  rw [word_gc_move] at hm
  split at hm
  · exact ⟨_,(congrArg Prod.fst hm).symm⟩
  · dsimp only at hm
    split at hm <;> exact ⟨_,(congrArg Prod.fst hm).symm⟩

theorem finishAlloc {w old new len pa gl : word α} {s t : state α C F}
    {r : Option (result α)} {conf : config} {dst : List (word_loc α)} {m : word α → word_loc α}
    (h : alloc w s = (r,t))
    (hg : gc (set_store AllocSize (Word w) s) =
      some {s with regs := FEMPTY, store := finalStore (requested s w) conf old new len pa gl, stack := dst, memory := m}) :
    r = answer w (new + len - pa) ∧
    t = post {s with regs := FEMPTY, store := finalStore (requested s w) conf old new len pa gl, stack := dst, memory := m} w (new + len - pa) := by
  rw [alloc,hg] at h
  dsimp only at h
  have h1 : FLOOKUP (finalStore (requested s w) conf old new len pa gl) AllocSize = some (Word w) := by
    simp [finalStore,requested,FUPDATE_LIST,lookUpd]
  have h2 : FLOOKUP (finalStore (requested s w) conf old new len pa gl) NextFree = some (Word pa) := by
    simp [finalStore,FUPDATE_LIST,lookUpd]
  have h3 : FLOOKUP (finalStore (requested s w) conf old new len pa gl) TriggerGC = some (Word (new+len)) := by
    simp [finalStore,FUPDATE_LIST,lookUpd]
  by_cases hf : word_lo (new + len - pa) w
  · have he : ¬w2n w ≤ w2n (new + len - pa) := Nat.not_le.mpr hf
    simp only [h1,has_space,h2,h3,he,decide_false,Prod.mk.injEq] at h
    exact ⟨h.1.symm.trans (by rw [answer,if_pos hf]; rfl), h.2.symm.trans (by rw [post,if_pos hf])⟩
  · have he : w2n w ≤ w2n (new + len - pa) := Nat.le_of_not_lt hf
    simp only [h1,has_space,h2,h3,he,decide_true,Prod.mk.injEq] at h
    exact ⟨h.1.symm.trans (by rw [answer,if_neg hf]), h.2.symm.trans (by rw [post,if_neg hf])⟩

theorem allocation {α β γ : Type} (w : word α) (s : state α γ β) (r : Option (result α)) (t : state α γ β) (conf : config) (l : fmap Nat (word_loc α)) (ret : word_loc α) (aw : arch_width) (anything : List (word_loc α) × (word α → word_loc α) × (word α → Prop) × fmap store_name (word_loc α) →
  Option (List (word_loc α) × (word α → word_loc α) × fmap store_name (word_loc α))) (c : config)
    (cp : CopySpec aw α γ β)
    (bits : ∀ (n : Nat) (w : word α),
      word_bits n 0 w = word_lsr (word_lsl w (dimindex α - n - 1)) (dimindex α - n - 1))
    (rt : List (word_loc α) × List (word α) × word α × word α × word α × (word α → word_loc α) × (word α → Prop) → List (word_loc α) × word α × word α × (word α → word_loc α) × Prop)
    (runRoots : ∀ (u : state α γ β) (old i pa i' pa' : word α)
      (m m' : word α → word_loc α) (stk dst : List (word_loc α)),
      Base u aw conf old → u.bitmaps.length < dimword α - 1 →
      rt (stk,u.bitmaps,i,pa,old,m,u.mdomain) = (dst,i',pa',m',True) →
      RootRun u false aw (word_gc_move_code aw conf) stk (heap i pa m) dst (heap i' pa' m'))
    (view : ∀ s : state α γ β, s.gc_fun = word_gc_fun conf ∧ conf.gc_kind = .Simple →
      gc s =
        if LENGTH (state.stack s) < state.stack_space s then none
        else
          let unused := TAKE (state.stack_space s) (state.stack s);
          let stack := DROP (state.stack_space s) (state.stack s);
          let (w1, (i1, (pa1, (m1, c1)))) :=
            word_gc_move conf
              (FAPPLY (state.store s) Globals, n2w 0, theWord (FAPPLY (state.store s) OtherHeap),
                theWord (FAPPLY (state.store s) CurrHeap), state.memory s, state.mdomain s);
          let (stack, (i2, (pa2, (m2, c2)))) :=
            rt
              (stack, state.bitmaps s, i1, pa1, theWord (FAPPLY (state.store s) CurrHeap), m1, state.mdomain s);
          let (_, (pa1, (m1, c2))) :=
            word_gc_move_loop (dimword α) conf
              (theWord (FAPPLY (state.store s) OtherHeap), i2, pa2, theWord (FAPPLY (state.store s) CurrHeap), m2,
                state.mdomain s, c1 ∧ c2);
          let s1 :=
            FUPDATE_LIST (state.store s)
              [(CurrHeap, Word (theWord (FAPPLY (state.store s) OtherHeap))),
                (OtherHeap, Word (theWord (FAPPLY (state.store s) CurrHeap))), (NextFree, Word pa1),
                (TriggerGC,
                  Word
                    (word_add (theWord (FAPPLY (state.store s) OtherHeap))
                      (theWord (FAPPLY (state.store s) HeapLength)))),
                (EndOfHeap,
                  Word
                    (word_add (theWord (FAPPLY (state.store s) OtherHeap))
                      (theWord (FAPPLY (state.store s) HeapLength)))),
                (Globals, w1), (GlobReal, glob_real conf (theWord (FAPPLY (state.store s) OtherHeap)) w1)];
          if word_gc_fun_assum conf (state.store s) ∧ c2 then
            some { s with regs := FEMPTY, store := s1, stack := APPEND unused stack, memory := m1 }
          else none) :
    alloc w s = (r, t) ∧
        ¬r = some result.Error ∧
          state.gc_fun s = word_gc_fun conf ∧
            data_to_word.recordtype.config.seldef.gc_kind conf = Simple ∧
              LENGTH (state.bitmaps s) < dimword α - 1 ∧
                LENGTH (state.stack s) * (dimindex α / 8) < dimword α ∧
                  FLOOKUP l 0 = some ret ∧ FLOOKUP l 1 = some (Word w) ∧ arch_width_bits aw = dimindex α →
      ∃ ck l2,
        evaluate
              (word_gc_code aw conf,
                { s with
                  regs := l, gc_fun := anything, use_stack := decide (K True (state.use_stack s = true)),
                  use_store := decide (K True (state.use_store s = true)),
                  use_alloc := decide (K False (state.use_alloc s = true)), clock := state.clock s + ck,
                  code := fromAList (compile aw c (toAList (state.code s))) }) =
            (r,
              { t with
                regs := l2, gc_fun := anything, use_stack := decide (K True (state.use_stack t = true)),
                use_store := decide (K True (state.use_store t = true)),
                use_alloc := decide (K False (state.use_alloc t = true)),
                code := fromAList (compile aw c (toAList (state.code s))) }) ∧
          (¬r = none → r = some (result.Halt (Word (n2w 1)))) ∧
            SUBMAP (state.regs t) l2 ∧ (r = none → FLOOKUP l2 0 = some ret) := by
  rintro ⟨hall,herr,hfun,hkind,hbound,hroom,h0,h1,ha⟩
  change conf.gc_kind = .Simple at hkind
  obtain ⟨mid,hmid⟩ : ∃ mid, gc (set_store AllocSize (Word w) s) = some mid := by
    cases he : gc (set_store AllocSize (Word w) s) with
    | none =>
      rw [alloc,he] at hall
      exact False.elim (herr (congrArg Prod.fst hall).symm)
    | some v => exact ⟨v,rfl⟩
  have hgc := hmid
  rw [view (set_store AllocSize (Word w) s) ⟨hfun,hkind⟩] at hgc
  simp only [set_store,LENGTH,TAKE,DROP,APPEND] at hgc
  split at hgc
  · contradiction
  next hspace =>
    generalize hm : word_gc_move _ _ = z at hgc
    obtain ⟨v,i1,pa1,m1,c1⟩ := z
    dsimp only at hgc
    generalize hrt : rt _ = z at hgc
    obtain ⟨dst,i2,pa2,m2,c2⟩ := z
    dsimp only at hgc
    generalize hloop : word_gc_move_loop _ _ _ = z at hgc
    obtain ⟨i3,pa3,m3,c3⟩ := z
    dsimp only at hgc
    split at hgc
    · rename_i hok
      obtain ⟨hass,hc⟩ := hok
      have : c3 = True := eq_true hc
      subst c3
      let st := requested s w
      let old := theWord (FAPPLY st CurrHeap)
      let new := theWord (FAPPLY st OtherHeap)
      let len := theWord (FAPPLY st HeapLength)
      let gl := theWord (FAPPLY st Globals)
      change word_gc_fun_assum conf st at hass
      obtain ⟨hdom,hnew,hold,_,hlen,_,_,hgl,hgood,hn,hsize,hshift⟩ := hass
      have hOld : FLOOKUP st CurrHeap = some (Word old) :=
        (lookupApply (hdom CurrHeap (by simp)) hold).1
      have hNew : FLOOKUP st OtherHeap = some (Word new) :=
        (lookupApply (hdom OtherHeap (by simp)) hnew).1
      have hLen : FLOOKUP st HeapLength = some (Word len) :=
        (lookupApply (hdom HeapLength (by simp)) hlen).1
      obtain ⟨hGl,hG⟩ := lookupApply (hdom Globals (by simp)) hgl
      have hp : Params α aw conf := by
        refine ⟨hshift,?_,by omega,hn,?_,ha,bits⟩
        · rcases hgood with he|he <;> rw [he] <;> decide
        · intro x
          exact (bytes_in_word_mul_eq_shift x hgood).symm.trans (BitVec.mul_comm _ _)
      change word_gc_move conf (FAPPLY st Globals,n2w 0,new,old,s.memory,s.mdomain) =
        (v,i1,pa1,m1,c1) at hm
      rw [hG] at hm
      obtain ⟨gl',rfl⟩ := moveWord hm
      let u : state α γ β := {s with regs := l, gc_fun := anything, use_stack := true, use_store := true, use_alloc := false, code := fromAList (compile aw c (toAList s.code))}
      let sn := {u with store := saved st conf new gl' ret}
      have b : Base sn aw conf old :=
        ⟨hp,cp,rfl,by simp [sn,saved,FUPDATE_LIST,lookUpd,hOld]⟩
      have hsucc : c1 ∧ c2 := (word_gc_move_loopRun (s := sn) b (i := i2) (pa := pa2) (pb := new)
        (i2 := i3) (pa2 := pa3) (m := m2) (m2 := m3) (c := c1 ∧ c2) (k := dimword α) hloop).1
      have : c1 = True := eq_true hsucc.1
      have : c2 = True := eq_true hsucc.2
      subst c1 c2
      let init := s.stack.take s.stack_space
      let stk := s.stack.drop s.stack_space
      have rtRun := runRoots sn old i1 pa1 i2 pa2 m1 m2 stk dst b hbound hrt
      have e : u.stack = init ++ stk := (List.take_append_drop ..).symm
      have sp : u.stack_space = init.length := by
        change s.stack_space = (s.stack.take s.stack_space).length
        rw [List.length_take,Nat.min_eq_left (Nat.le_of_not_lt hspace)]
      have hr : Room α u.stack.length := by
        unfold Room; rw [Nat.mul_comm]; exact hroom
      simp only [true_and] at hloop
      have run := simpleRun (s := u) hp cp hkind rfl rfl h0 h1 hOld hNew hLen hGl e sp hr hm rtRun hloop
      have eg : gc (set_store AllocSize (Word w) s) = some
          {s with regs := FEMPTY, store := finalStore st conf old new len pa3 gl', stack := init ++ dst, memory := m3} := hmid.trans hgc.symm
      obtain ⟨rfl,rfl⟩ := finishAlloc hall eg
      obtain ⟨k,l2,heval,hret⟩ := run
      refine ⟨k,l2,?_,?_,?_,hret⟩
      · by_cases h : word_lo (new + len - pa3) w <;>
          simp only [post,h,if_true,if_false,K,decide_true,decide_false] at heval ⊢ <;> exact heval
      · unfold answer; split <;> simp
      · unfold post; split <;> simp [SUBMAP,FDOM,FEMPTY,empty_env]
    · contradiction

end Aux.M20PartE
