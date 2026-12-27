import CakeML.Aux.M20PartF.EndGC

noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
namespace Aux.M20PartF

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
open wordSem (Word Loc word_loc)
variable {α β γ : Type}

open word_gcFunctions
open asm (arch_width arch_width_bits arch_bytes arch_shift)
open backend_common (word_shift)
open data_to_word (config)


open stack_alloc
open stackLang
open data_to_word (shift_length)

variable (b : Base α β γ)
set_option pp.maxSteps 1000

def finalF (g p pb : word α) :=
  let z := Word (n2w 0 : word α)
  FUPDATE_LIST (startMap b)
    [(CurrHeap,Word b.other),(OtherHeap,Word b.cur),(NextFree,Word p),
     (GenStart,Word (p+word_mul (word_2comp (n2w 1)) b.other)),
     (TriggerGC,Word (p+new_trig (pb-p) b.w b.gens)),(EndOfHeap,Word pb),
     (Globals,Word g),(GlobReal,glob_real b.c b.other (Word g)),(Temp (n2w 0),z),
     (Temp (n2w 1),z),(Temp (n2w 2),z),(Temp (n2w 3),z),(Temp (n2w 4),z),(Temp (n2w 5),z),(Temp (n2w 6),z)]

def finalY (g p : word α) :=
  let z := Word (n2w 0 : word α)
  FUPDATE_LIST (startMap b)
    [(CurrHeap,Word b.cur),(OtherHeap,Word b.other),(NextFree,Word p),
     (GenStart,Word (p-b.cur)),(TriggerGC,Word (p+new_trig (b.endh-p) b.w b.gens)),
     (Globals,Word g),(GlobReal,glob_real b.c b.cur (Word g)),(Temp (n2w 0),z),(Temp (n2w 1),z)]

def afterTrig (v : state α β γ) (p pb : word α) (r7 r1 r4 : word_loc α) :=
  {v with
    regs := FUPDATE (FUPDATE (FUPDATE v.regs (1,r1)) (7,r7)) (4,r4),
    store := FUPDATE v.store (TriggerGC,Word (p+new_trig (pb-p) b.w b.gens))}

def beforeF (g pb : word α) (t0 t1 t2 t3 u0 u1 u2 u3 v0 v1 v3 v4 v5 v6 : word_loc α) :=
  let st := temps4 (preF b).store t0 t1 t2 t3
  let off := (g >>> shift_length b.c) <<< word_shift (dimindex α)
  let st' := FUPDATE_LIST st [(Globals,Word g),(GlobReal,Word (off+b.other))]
  temps7 (temps4 st' u0 u1 u2 u3) v0 v1 (Word pb) v3 v4 v5 v6

theorem storeF (g p pb : word α) (t0 t1 t2 t3 u0 u1 u2 u3 v0 v1 v3 v4 v5 v6 : word_loc α)
    (r7 r1 r4 : word_loc α) (v : state α β γ) (h : v.store =
      beforeF b g pb t0 t1 t2 t3 u0 u1 u2 u3 v0 v1 v3 v4 v5 v6) :
    (cleanF b (afterTrig b (trigInF b v p pb) p pb r7 r1 r4) p pb).store = finalF b g p pb := by
  simp only [cleanF,afterTrig,trigInF,h,finalF,beforeF,preF,temps7,temps4,startMap]
  apply Aux.fmap_ext
  intro j
  change FLOOKUP _ j = FLOOKUP _ j
  simp only [FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookup_update,n2w]
  cases j <;> simp [glob_real,word_lsl,word_lsr,BitVec.add_comm,word_mul,word_2comp,
    BitVec.neg_mul,BitVec.one_mul,BitVec.sub_eq_add_neg,b.hc,b.ho]
  grind

theorem storeY (g p : word α) (r7 r1 r4 : word_loc α) (v : state α β γ)
    (h : v.store = (rootInY b (preY b) g).store) :
    (cleanY b (afterTrig b (trigInY b v p) p b.endh r7 r1 r4) p).store = finalY b g p := by
  simp only [cleanY,afterTrig,trigInY,h,finalY,rootInY,preY,startMap]
  apply Aux.fmap_ext
  intro j
  change FLOOKUP _ j = FLOOKUP _ j
  simp only [FUPDATE_LIST,List.foldl_cons,List.foldl_nil,lookup_update,n2w]
  cases j <;> simp [glob_real,word_lsl,word_lsr,BitVec.add_comm,word_mul,word_2comp,
    BitVec.neg_mul,BitVec.one_mul,BitVec.sub_eq_add_neg,b.hc,b.ho]
  grind


theorem finishF (rule : Rules b) (g p pb : word α)
    (t0 t1 t2 t3 u0 u1 u2 u3 v0 v1 v3 v4 v5 v6 : word_loc α)
    (v : state α β γ) (h : v.store =
      beforeF b g pb t0 t1 t2 t3 u0 u1 u2 u3 v0 v1 v3 v4 v5 v6)
    (hu : v.use_store = true) (h3 : get_var 3 v = some (Word p)) :
    Goal (list_Seq (f4 b ++ SetNewTrigger b.aw 2 3 b.gens :: (f5 b ++ [testSpace])))
      v b.ret {v with regs := FEMPTY, store := finalF b g p pb} := by
  obtain ⟨step,a3,a2,ha⟩ := run_f4 b v p pb hu
    (by simp [h,beforeF,preF,b.hc,temps7,temps4,FUPDATE_LIST,lookup_update])
    (by simp [h,beforeF,preF,b.ho,temps7,temps4,FUPDATE_LIST,lookup_update])
    (by simp [h,beforeF,preF,temps7,temps4,FUPDATE_LIST,lookup_update])
    (by simp [h,beforeF,preF,temps7,temps4,FUPDATE_LIST,lookup_update])
    (by simp [h,beforeF,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]) h3
  obtain ⟨r7,r1,r4,tr⟩ := rule.trigger (trigInF b v p pb) p pb hu a3 a2 ha
  refine lift_list step (one_list tr ?_ (by simp [f5])) (by simp)
  rw [← storeF b g p pb _ _ _ _ _ _ _ _ _ _ _ _ _ _ r7 r1 r4 v h]
  apply run_f5 b (afterTrig b (trigInF b v p pb) p pb r7 r1 r4) p pb hu
  all_goals simp [get_var] at h3
  all_goals simp [afterTrig,trigInF,FUPDATE_LIST,lookup_update,get_var,h3,h,beforeF,preF,temps7,temps4]

theorem finishY (rule : Rules b) (g p : word α) (v : state α β γ)
    (h : v.store = (rootInY b (preY b) g).store)
    (hu : v.use_store = true) (h3 : get_var 3 v = some (Word p))
    (hs : word_ls b.w (new_trig (b.endh-p) b.w b.gens)) :
    Goal (list_Seq (y5 b ++ SetNewTrigger b.aw 8 3 b.gens :: y6 b))
      v b.ret {v with regs := FEMPTY, store := finalY b g p} := by
  obtain ⟨step,a3,a8,ha⟩ := run_y5 b v p hu
    (by simp [h,rootInY,preY,b.he,FUPDATE_LIST,lookup_update])
    (by simp [h,rootInY,preY,b.ht,FUPDATE_LIST,lookup_update])
    (by simp [h,rootInY,preY,FUPDATE_LIST,lookup_update])
    (by simp [h,rootInY,preY,FUPDATE_LIST,lookup_update]) h3
  obtain ⟨r7,r1,r4,tr⟩ := rule.triggerY (trigInY b v p) p b.endh hu a3 a8 ha
  refine lift_list step (one_list tr ?_ (by simp [y6])) (by simp)
  rw [← storeY b g p r7 r1 r4 v h]
  apply run_y6 b (afterTrig b (trigInY b v p) p b.endh r7 r1 r4) p hu _ _ _ _ _ _ _ hs
  all_goals simp [get_var] at h3
  all_goals simp [afterTrig,trigInY,FUPDATE_LIST,lookup_update,get_var,h3,h,rootInY,preY,b.hc]


theorem collectF (rule : Rules b) (g i p ib pb j q jb qb k r kb rb : word α)
    (m n o : word α → word_loc α) (ws : List (word_loc α))
    (first : word_gen_gc_move b.c (Word b.glob,n2w 0,b.other,lenW b,
      b.other+b.len,b.cur,b.s.memory,b.s.mdomain) = (Word g,i,p,ib,pb,m,True))
    (roots : RootsFull b i p ib pb j q jb qb m n ws)
    (loop : word_gen_gc_move_loop b.c (w2n (lenW b))
      (b.other,j,q,jb,qb,b.other+b.len,b.cur,n,b.s.mdomain) = (k,r,kb,rb,o,True)) :
    Goal (list_Seq (full b)) (prep b) b.ret
      {b.s with regs := FEMPTY, store := finalF b g r rb, stack := b.init ++ ws, memory := o} := by
  obtain ⟨x0,x1,x2,x6,t0,t1,h1⟩ := rule.first _ _ _ _ _ _ first _ (initF b).1 (initF b).2
  obtain ⟨h2,hh,hr⟩ := run_f2 b g i p ib pb m x0 x1 x2 x6 t0 t1
  obtain ⟨y0,y1,y2,y5,y6,y7,y8,u0,u1,h3⟩ := roots _ hh hr
  let a := rootInF b (globalF b g i p ib pb m x0 x1 x2 x6 t0 t1) g
  obtain ⟨h4,hh',hr',hf,ha,hb,hc,hd,he,hg⟩ := run_f3 b a j q jb qb n ws y0 y1 y2 y5 y6 y7 y8 u0 u1
    b.hs rfl (by simp [a,rootInF,globalF,preF,b.hc,temps4,FUPDATE_LIST,lookup_update])
    (by simp [a,rootInF,globalF,preF,b.ho,temps4,FUPDATE_LIST,lookup_update])
    (by simp [a,rootInF,globalF,preF,BitVec.add_comm b.other b.len,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat])
    (by simp [a,rootInF,globalF,preF,BitVec.add_comm b.other b.len,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat])
    (by simp [a,rootInF,globalF,preF,BitVec.add_comm b.other b.len,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat])
  obtain ⟨z0,z1,z2,z5,z6,z7,z8,v0,v1,v4,v5,v6,h5⟩ :=
    rule.loop _ _ _ _ _ _ _ _ _ _ loop _ _ hh' hr' hf ha hb hc hd he hg
  unfold full
  refine lift_list (run_preF b) ?_ (by simp)
  refine one_list h1 ?_ (by simp [f2])
  refine lift_list h2 ?_ (by simp)
  refine one_list h3 ?_ (by simp [f3])
  refine lift_list h4 ?_ (by simp)
  refine one_list h5 ?_ (by simp [f4])
  let v := loopIn (afterF a b j q jb qb n ws y0 y1 y2 y5 y6 y7 y8 u0 u1) b q qb
  let u := {v with
    regs := regs9 v.regs z0 z1 z2 (Word r) (Word k) z5 z6 z7 z8,
    store := temps7 v.store v0 v1 (Word rb) (Word kb) v4 v5 v6, memory := o}
  exact finishF b rule g r rb t0 t1 (Word pb) (Word ib) u0 u1 (Word qb) (Word jb)
    v0 v1 (Word kb) v4 v5 v6 u rfl b.hs (by simp [u,get_var,regs9,FUPDATE_LIST,lookup_update])


theorem collectY (rule : Rules b) (g i p j q k r l t u : word α)
    (m n o d e : word α → word_loc α) (ws : List (word_loc α))
    (first : word_gen_gc_partial_move b.c (Word b.glob,gsW b,b.other,b.cur,
      b.s.memory,b.s.mdomain,b.gs,b.endh-b.cur) = (Word g,i,p,m,True))
    (roots : RootsYoung b i p j q m n ws)
    (refs : word_gen_gc_partial_move_ref_list (dimword α) b.c
      (b.endh,j,q,b.cur,n,b.s.mdomain,True,b.gs,b.endh-b.cur,b.cur+b.len) = (k,r,o,True))
    (data : word_gen_gc_partial_move_data b.c (dimword α)
      (b.other,k,r,b.cur,o,b.s.mdomain,b.gs,b.endh-b.cur) = (l,t,d,True))
    (copy : memcpy (sizeY b t) b.other (b.cur+b.gs) d b.s.mdomain = (u,e,True))
    (hs : word_ls b.w (new_trig (b.endh-u) b.w b.gens)) :
    Goal (list_Seq (young b)) (prep b) b.ret
      {b.s with regs := FEMPTY, store := finalY b g u, stack := b.init ++ ws, memory := e} := by
  obtain ⟨x0,x1,x2,x6,h1⟩ := rule.firstY _ _ _ _ first _ (initY b).1 (initY b).2
  obtain ⟨h2,hh,hr⟩ := run_y2 b g i p m x0 x1 x2 x6
  obtain ⟨a0,a1,a2,a5,a6,a7,a8,h3⟩ := roots _ hh hr
  let a := rootInY b (globalY b g i p m x0 x1 x2 x6) g
  obtain ⟨h4,hh',hr',h9⟩ := run_y3 b a j q n ws a0 a1 a2 a5 a6 a7 a8 b.hs rfl hh.curr
    (by simp [a,rootInY,globalY,preY,b.hl,FUPDATE_LIST,lookup_update])
    (by simp [a,rootInY,globalY,preY,b.he,FUPDATE_LIST,lookup_update]) hh.h0 hh.h1
  let v := refIn (afterY a b j q n ws a0 a1 a2 a5 a6 a7 a8) b
  obtain ⟨c0,c1,c2,c5,c6,c7,c8,c9,h5⟩ := rule.refs _ _ _ _ _ _ refs v hh' hr' h9
  have ho : FLOOKUP a.store OtherHeap = some (Word b.other) := by
    simp [a,rootInY,globalY,preY,b.ho,FUPDATE_LIST,lookup_update]
  obtain ⟨h6,hr''⟩ := run_other b v k r o c0 c1 c2 c5 c6 c7 c8 c9 b.hs ho
  let z := dataIn b v k r o c0 c1 c2 c5 c6 c7 c8 c9
  obtain ⟨d0,d1,d2,d5,d6,d7,h7⟩ := rule.data _ _ _ _ _ _ data z
    ⟨hh.curr,b.hs,rfl,rfl,hh.h0,hh.h1⟩ hr''
  let w := {z with regs := regs9 z.regs d0 d1 d2 (Word t) (Word l) d5 d6 d7 (Word t), memory := d}
  have hg : FLOOKUP a.store GenStart = some (Word b.gs) := by
    simp [a,rootInY,globalY,preY,b.hg,FUPDATE_LIST,lookup_update]
  obtain ⟨h8,hc0,hc1,hc2,hc3⟩ := run_y4 b w t b.hs hh.curr ho hg
    (by simp [w,get_var,regs9,FUPDATE_LIST,lookup_update])
  obtain ⟨f1,hcopy⟩ := rule.copy t u d e copy (copyIn b w t) rfl rfl hc0 hc1 hc2 hc3
  unfold young
  refine lift_list (run_preY b) ?_ (by simp)
  refine one_list h1 ?_ (by simp [y2])
  refine lift_list h2 ?_ (by simp)
  refine one_list h3 ?_ (by simp [y3])
  refine lift_list h4 ?_ (by simp)
  refine one_list h5 ?_ (by simp)
  refine one_list h6 ?_ (by simp)
  refine one_list h7 ?_ (by simp [y4])
  refine lift_list h8 ?_ (by simp)
  refine one_list hcopy ?_ (by simp [y5])
  let f := {copyIn b w t with
    regs := FUPDATE_LIST (copyIn b w t).regs [(0,Word (n2w 0)),(1,f1),
      (2,Word (b.other+sizeY b t*bytes_in_word)),(3,Word u)], memory := e}
  exact finishY b rule g u f rfl b.hs (by simp [f,get_var,FUPDATE_LIST,lookup_update]) hs

end Aux.M20PartF
