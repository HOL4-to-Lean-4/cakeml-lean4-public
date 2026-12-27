import CakeML.Aux.M20PartE.Tail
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


theorem connect {s' : state α C F} {ret : word_loc α} {r : Option (result α)}
    (h : Run s' p t) (e : s = s') (g : Outcome t q r u ret) : Outcome s (Seq p q) r u ret :=
  chain (e.symm ▸ h) g

def requested (s : state α C F) (w : word α) := FUPDATE s.store (AllocSize, Word w)

variable {old new len gl gl' i1 pa1 i2 pa2 i3 pa3 w : word α} {aw : arch_width} {conf : config}
  {ret : word_loc α} {init stk dst : List (word_loc α)}
  {m1 m2 m3 : word α → word_loc α}

theorem simpleRun (hp : Params α aw conf) (cp : CopySpec aw α C F)
    (hk : conf.gc_kind = .Simple) (hu : s.use_store = true) (hs : s.use_stack = true)
    (h0 : get_var 0 s = some ret) (h1 : get_var 1 s = some (Word w))
    (hold : FLOOKUP (requested s w) CurrHeap = some (Word old))
    (hnew : FLOOKUP (requested s w) OtherHeap = some (Word new))
    (hlen : FLOOKUP (requested s w) HeapLength = some (Word len))
    (hgl : FLOOKUP (requested s w) Globals = some (Word gl))
    (hstack : s.stack = init ++ stk) (hsp : s.stack_space = init.length)
    (hr : Room α s.stack.length)
    (hm : word_gc_move conf (Word gl, n2w 0, new, old, s.memory, s.mdomain) =
      (Word gl',i1,pa1,m1,True))
    (roots : RootRun {s with store := saved (requested s w) conf new gl' ret}
        false aw (word_gc_move_code aw conf) stk (heap i1 pa1 m1) dst (heap i2 pa2 m2))
    (loop : word_gc_move_loop (dimword α) conf (new,i2,pa2,old,m2,s.mdomain,True) = (i3,pa3,m3,True)) :
    Outcome s (word_gc_code aw conf) (answer w (new + len - pa3))
      (post {s with store := finalStore (requested s w) conf old new len pa3 gl', stack := init ++ dst, memory := m3} w (new + len - pa3)) ret := by
  let st := requested s w
  let u := {s with regs := FUPDATE s.regs (8,Word (n2w 0)), store := FUPDATE st (NextFree,ret)}
  have ho : FLOOKUP u.store CurrHeap = some (Word old) := by simp [u,st,lookUpd,hold]
  obtain ⟨r0,r1,r2,r6,hmv⟩ := word_gc_moveProof hp cp u s.memory m1 (n2w 0) new old i1 pa1
    ret (Word (n2w 0)) (Word (n2w 0)) (Word (n2w 0)) (Word gl) (Word gl') hu ho hm
  let sn := {s with store := saved st conf new gl' ret}
  let x : Scratch α := ⟨r0,r1,r2,Word gl',r6,r1,r2⟩
  have hroom : Room α ((init ++ []) ++ stk).length := by simpa [hstack] using hr
  obtain ⟨y,r7,r8,hrt⟩ := roots.2 hs init [] hsp hroom x (Word (n2w 0))
  let sl := {sn with stack := init ++ dst, regs := FUPDATE s.regs (9,Word (n2w 0))}
  have bl : Base sl aw conf old := ⟨hp,cp,hu,by simp [sl,sn,saved,st,FUPDATE_LIST,lookUpd,hold]⟩
  obtain ⟨z,r,hlp⟩ := (word_gc_move_loopRun bl loop).2 y r7
  have hsh : arch_shift aw < dimindex α := (arch aw hp.width).2.1 ▸ hp.sh
  have hc : FLOOKUP st OtherHeap = some (Word new) := hnew
  have hg : FLOOKUP st Globals = some (Word gl) := hgl
  have hh : ∃ a as, stk = a :: as := by
    cases stk with
    | nil => exact False.elim (roots.1 rfl)
    | cons a as => exact ⟨a,as,rfl⟩
  obtain ⟨a,as,rfl⟩ := hh
  have hr0 : Room α ((init ++ []) ++ a :: as).length := hroom
  have gz : offset α (List.length ([] : List (word_loc α))) = n2w 0 := by simp [offset]
  rw [word_gc_code,hk]
  simp only [list_Seq]
  refine chain (writeS (x := Word w) hu (by simp [regVal h0,regVal h1,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (writeS (x := ret) hu (by simp [regVal h0,regVal h1,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (constant (n := 0)) ?_
  refine chain (mov (x := Word (n2w 0)) (by simp [regVal h0,regVal h1,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (readS (x := Word new) hu (by simp [set_store,set_var,lookUpd,show FLOOKUP s.store OtherHeap = _ by simpa [requested,lookUpd] using hnew])) ?_
  refine chain (mov (x := Word (n2w 0)) (by simp [regVal h0,regVal h1,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (readS (x := Word gl) hu (by simp [set_store,set_var,lookUpd,show FLOOKUP s.store Globals = _ by simpa [requested,lookUpd] using hgl])) ?_
  refine chain (mov (x := Word (n2w 0)) (by simp [regVal h0,regVal h1,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (mov (x := Word (n2w 0)) (by simp [regVal h0,regVal h1,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine connect hmv ?_ ?_
  · simp (disch := decide) only [u,st,requested,putSame (regVal h0),set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
  refine chain (writeS (x := Word gl') hu (by simp [u,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (mov (x := Word gl') (by simp [u,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (rightR (x := gl') (by simp [u,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hp.len) ?_
  refine chain (leftR (x := word_lsr gl' (shift_length conf)) (by simp [u,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hsh) ?_
  refine chain (readS (x := Word new) hu (by simp [set_store,set_var,bank,u,lookUpd,hc])) ?_
  refine chain (addR (x := word_lsl (word_lsr gl' (shift_length conf)) (arch_shift aw)) (y := new) (by simp [u,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [u,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  rw [(arch aw hp.width).2.1,BitVec.add_comm]
  refine chain (writeS (x := Word (new + word_lsl (word_lsr gl' (shift_length conf)) (word_shift (dimindex α)))) hu (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (constant (n := 0)) ?_
  refine chain (stackRead (init := init) (used := []) (a := a) (stk := as)
    (arch aw hp.width).2.2 (by simpa [set_var,set_store,bank,u] using hstack) hsp hr hs
    (by rw [gz]; simp [u,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine chain (mov (x := Word (n2w 0)) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine connect hrt ?_ ?_
  · simp (disch := decide) only [x,u,saved,st,List.append_nil,hstack,gz,HD,glob_real,patchStore,Bool.false_eq_true,if_false,set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
  refine chain (readS (x := Word new) hu (by simp [extra,set_var,frame,patchStore,saved,FUPDATE_LIST,lookUpd,hnew])) ?_
  refine connect hlp ?_ ?_
  · simp (disch := decide) only [sl,sn,st,List.append_nil,patchStore,Bool.false_eq_true,if_false,set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
  refine outCast (tailRun (conf := conf) (st := st) (gl := gl') (pa := pa3) hu rfl hold hnew hlen
    (by simp [st,requested,lookUpd]) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  unfold post
  split <;> rfl

end Aux.M20PartE
