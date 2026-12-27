import CakeML.Aux.M20PartE.Gen
import CakeML.Aux.M20PartE.Moves
noncomputable section
namespace Aux.M20PartE
open Classical HOL stackSem stackLang asm stack_alloc backend_common
open wordSem (word_loc Word)
open word_gcFunctions
open data_to_word (config shift_length small_shift_length)
variable {α C F : Type} {s t u : state α C F} {p q : prog}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

structure Heap (α : Type) where
  i : word α
  pa : word α
  mem : word α → word_loc α
  ib : word α
  pb : word α

def heap (i pa : word α) (m : word α → word_loc α) (ib pb : word α := 0) : Heap α :=
  ⟨i,pa,m,ib,pb⟩

structure Scratch (α : Type) where
  r0 : word_loc α
  r1 : word_loc α
  r2 : word_loc α
  r5 : word_loc α
  r6 : word_loc α
  t0 : word_loc α
  t1 : word_loc α

def patchStore (s : state α C F) (g : Bool) (h : Heap α) (x : Scratch α) :=
  if g then FUPDATE_LIST s.store [(Temp (n2w 0),x.t0),(Temp (n2w 1),x.t1),
    (Temp (n2w 2),Word h.pb),(Temp (n2w 3),Word h.ib)]
  else s.store

def frame (s : state α C F) (g : Bool) (h : Heap α) (x : Scratch α) (r7 r8 : word_loc α) : state α C F :=
  {s with memory := h.mem, store := patchStore s g h x, regs := FUPDATE_LIST s.regs [(0,x.r0),(1,x.r1),(2,x.r2),(3,Word h.pa),(4,Word h.i),
      (5,x.r5),(6,x.r6),(7,r7),(8,r8)]}

def extra (s : state α C F) (r9 : word_loc α) := set_var 9 r9 s

structure Base (s : state α C F) (aw : arch_width) (conf : config) (old : word α) : Prop where
  params : Params α aw conf
  cp : CopySpec aw α C F
  hs : s.use_store = true
  ho : FLOOKUP s.store CurrHeap = some (Word old)

structure Fit (s : state α C F) (g : Bool) (h : Heap α) (x : Scratch α) (r7 r8 : word_loc α) : Prop where
  h0 : get_var 0 s = some x.r0
  h1 : get_var 1 s = some x.r1
  h2 : get_var 2 s = some x.r2
  h3 : get_var 3 s = some (Word h.pa)
  h4 : get_var 4 s = some (Word h.i)
  h5 : get_var 5 s = some x.r5
  h6 : get_var 6 s = some x.r6
  h7 : get_var 7 s = some r7
  h8 : get_var 8 s = some r8
  hm : s.memory = h.mem
  ht : patchStore s g h x = s.store

theorem fitFrame {g : Bool} {h : Heap α} {x : Scratch α} {u v : word_loc α}
    (f : Fit s g h x u v) : frame s g h x u v = s := by
  simp only [frame, f.ht, ← f.hm, FUPDATE_LIST, List.foldl_cons,List.foldl_nil,
    putSame (regVal f.h0),putSame (regVal f.h1),putSame (regVal f.h2),putSame (regVal f.h3),
    putSame (regVal f.h4),putSame (regVal f.h5),putSame (regVal f.h6),putSame (regVal f.h7),
    putSame (regVal f.h8)]

theorem patchSame {h : Heap α} {x : Scratch α}
    (h0 : FLOOKUP s.store (Temp (n2w 0)) = some x.t0)
    (h1 : FLOOKUP s.store (Temp (n2w 1)) = some x.t1)
    (h2 : FLOOKUP s.store (Temp (n2w 2)) = some (Word h.pb))
    (h3 : FLOOKUP s.store (Temp (n2w 3)) = some (Word h.ib)) :
    patchStore s true h x = s.store := by
  simp only [patchStore,if_true,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,
    putSame h0,putSame h1,putSame h2,putSame h3]

def Moved (s : state α C F) (g : Bool) (p : prog) (w : word_loc α) (h : Heap α)
    (w' : word_loc α) (h' : Heap α) : Prop :=
  ∀ (t : state α C F), t.mdomain = s.mdomain → t.store = s.store → t.use_store = s.use_store →
    ∀ (x : Scratch α) (r7 r8 : word_loc α), ∃ y : Scratch α, y.r5 = w' ∧
      Run (frame t g h {x with r5 := w} r7 r8) p (frame t g h' y r7 r8)

variable {aw : arch_width} {conf : config} {old : word α}

theorem word_gc_moveMoved (b : Base s aw conf old)
    {i pa i1 pa1 : word α} {w w1 : word_loc α}
    {m m1 : word α → word_loc α}
    (hm : word_gc_move conf (w,i,pa,old,m,s.mdomain) =
      (w1,i1,pa1,m1,True)) :
    Moved s false (word_gc_move_code aw conf) w (heap i pa m) w1 (heap i1 pa1 m1) := by
  intro t hd ht hu x r7 r8
  let u := {t with regs := FUPDATE_LIST t.regs [(7,r7),(8,r8)], store := patchStore t false (heap i pa m) x}
  have ho : FLOOKUP u.store CurrHeap = some (Word old) := by
    simp [u, patchStore, FUPDATE_LIST, lookUpd, ht, b.ho]
  have hs : u.use_store = true := hu.trans b.hs
  rw [← hd] at hm
  obtain ⟨r0,r1,r2,r6,he⟩ := word_gc_moveProof b.params b.cp u m m1 i pa old i1 pa1 
    x.r0 x.r1 x.r2 x.r6 w w1 hs ho hm
  refine ⟨⟨r0,r1,r2,w1,r6,x.t0,x.t1⟩,rfl,?_⟩
  simp (disch := decide) only [u, patchStore, Bool.false_eq_true, if_true, if_false, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut] at he ⊢
  exact he

theorem word_gen_gc_moveMoved (b : Base s aw conf old)
    {i pa ib pb i1 pa1 ib1 pb1 : word α} {w w1 : word_loc α}
    {m m1 : word α → word_loc α}
    (hm : word_gen_gc_move conf (w,i,pa,ib,pb,old,m,s.mdomain) =
      (w1,i1,pa1,ib1,pb1,m1,True)) :
    Moved s true (word_gen_gc_move_code aw conf) w (heap i pa m ib pb) w1 (heap i1 pa1 m1 ib1 pb1) := by
  intro t hd ht hu x r7 r8
  let u := {t with regs := FUPDATE_LIST t.regs [(7,r7),(8,r8)], store := patchStore t true (heap i pa m ib pb) x}
  have ho : FLOOKUP u.store CurrHeap = some (Word old) := by
    simp [u, patchStore, FUPDATE_LIST, lookUpd, ht, b.ho]
  have hs : u.use_store = true := hu.trans b.hs
  rw [← hd] at hm
  obtain ⟨r0,r1,r2,r6,z0,z1,he⟩ := word_gen_gc_moveProof b.params b.cp u m m1 i pa ib pb old i1 pa1 ib1 pb1 
    x.r0 x.r1 x.r2 x.r6 w w1 hs ho x.t0 x.t1
    (by simp (disch := decide) only [u,patchStore,heap,if_true,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookUpd,tempEq,Nat.reduceEqDiff,if_false])
    (by simp (disch := decide) only [u,patchStore,heap,if_true,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookUpd,tempEq,Nat.reduceEqDiff,if_false])
    (by simp (disch := decide) only [u,patchStore,heap,if_true,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookUpd,tempEq,Nat.reduceEqDiff,if_false])
    (by simp (disch := decide) only [u,patchStore,heap,if_true,FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookUpd,tempEq,Nat.reduceEqDiff,if_false])
    hm
  refine ⟨⟨r0,r1,r2,w1,r6,z0,z1⟩,rfl,?_⟩
  simp (disch := decide) only [u, patchStore, Bool.false_eq_true, if_true, if_false, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut] at he ⊢
  exact he

theorem word_gen_gc_partial_moveMoved (b : Base s aw conf old)
    {i pa gs rs i1 pa1 : word α} {w w1 : word_loc α}
    {m m1 : word α → word_loc α}
    (hg : FLOOKUP s.store (Temp (n2w 0)) = some (Word gs))
    (hr : FLOOKUP s.store (Temp (n2w 1)) = some (Word rs))
    (hm : word_gen_gc_partial_move conf (w,i,pa,old,m,s.mdomain,gs,rs) =
      (w1,i1,pa1,m1,True)) :
    Moved s false (word_gen_gc_partial_move_code aw conf) w (heap i pa m) w1 (heap i1 pa1 m1) := by
  intro t hd ht hu x r7 r8
  let u := {t with regs := FUPDATE_LIST t.regs [(7,r7),(8,r8)], store := patchStore t false (heap i pa m) x}
  have ho : FLOOKUP u.store CurrHeap = some (Word old) := by
    simp [u, patchStore, FUPDATE_LIST, lookUpd, ht, b.ho]
  have hs : u.use_store = true := hu.trans b.hs
  rw [← hd] at hm
  obtain ⟨r0,r1,r2,r6,he⟩ := word_gen_gc_partial_moveProof b.params b.cp u m m1 i pa old gs rs i1 pa1 
    x.r0 x.r1 x.r2 x.r6 w w1 hs ho (by simpa [u,patchStore,ht] using hg) (by simpa [u,patchStore,ht] using hr) hm
  refine ⟨⟨r0,r1,r2,w1,r6,x.t0,x.t1⟩,rfl,?_⟩
  simp (disch := decide) only [u, patchStore, Bool.false_eq_true, if_true, if_false, set_var, set_store, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut] at he ⊢
  exact he

end Aux.M20PartE
