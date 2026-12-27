import CakeML.Aux.M20PartF.Gen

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

theorem i0 : (i2w 0 : word α) = n2w 0 := i2w_nat 0
theorem i1 : (i2w 1 : word α) = n2w 1 := i2w_nat 1

theorem shr_arch (b : Base α β γ) (v : word α) :
    wordSem.word_sh .Lsr v (word_shift (dimindex α) % 2^dimindex α) =
    some (v >>> word_shift (dimindex α)) := by
  simpa using lsr_val v _ (shift_lt b)

theorem shr_global (b : Base α β γ) (v : word α) :
    wordSem.word_sh .Lsr v (shift_length b.c % 2^dimindex α) =
    some (v >>> shift_length b.c) := by
  simpa using lsr_val v _ b.hsh

theorem shl_arch (b : Base α β γ) (v : word α) :
    wordSem.word_sh .Lsl v (word_shift (dimindex α) % 2^dimindex α) =
    some (v <<< word_shift (dimindex α)) := by
  have h := Nat.lt_trans (shift_lt b) (Nat.lt_two_pow_self (n := dimindex α))
  simp [Nat.mod_eq_of_lt h,wordSem.word_sh,Nat.not_le_of_lt (shift_lt b),word_lsl]

def lenW (b : Base α β γ) := word_lsr b.len (word_shift (dimindex α))
def gsW (b : Base α β γ) := word_lsr b.gs (word_shift (dimindex α))
def preF (b : Base α β γ) :=
  let z := Word (n2w 0 : word α)
  let sum := Word (b.len + b.other)
  {prep b with
    regs := FUPDATE_LIST (prep b).regs [(1,z),(2,z),(3,Word b.other),(4,Word b.len),
      (4,sum),(4,Word b.len),(4,Word (lenW b)),(4,z),(5,Word b.glob),(6,z),(8,z)],
    store := FUPDATE_LIST b.s.store [(AllocSize,Word b.w),(NextFree,b.ret),(Temp 0,sum),
      (Temp 1,sum),(Temp 2,sum),(Temp 4,sum),(Temp 5,sum),(Temp 6,sum),(Temp 3,Word (lenW b))]}

def preY (b : Base α β γ) :=
  {prep b with
    regs := FUPDATE_LIST (prep b).regs [(4,Word b.gs),(5,Word b.endh),(2,Word b.cur),(5,Word (b.endh-b.cur)),
      (7,Word b.len),(5,Word b.glob),(3,Word b.other),(4,Word (gsW b)),(6,Word b.other)],
    store := FUPDATE_LIST b.s.store [(AllocSize,Word b.w),(NextFree,b.ret),
      (Temp 0,Word b.gs),(Temp 1,Word (b.endh-b.cur))]}

theorem run_preF : Run (list_Seq (f1 b)) (prep b) (preF b) := by
  refine ⟨rfl,0,?_⟩
  simp [prep,preF,lenW,f1,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    b.h0,b.h1,b.hc,b.ho,b.hl,b.ht,b.he,b.hg,b.hw,b.hs,b.hu,base_has b,base_read b,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]

theorem run_preY : Run (list_Seq (y1 b)) (prep b) (preY b) := by
  refine ⟨rfl,0,?_⟩
  simp [prep,preY,gsW,y1,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    b.h0,b.h1,b.hc,b.ho,b.hl,b.ht,b.he,b.hg,b.hw,b.hs,b.hu,base_has b,base_read b,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]

theorem initF :
    Heap (preF b) b.cur (lenW b) (b.other+b.len) b.s.memory b.s.mdomain ∧
    InitRegs (preF b) (n2w 0) b.other b.glob := by
  let z := Word (n2w 0 : word α)
  let sum := Word (b.len+b.other)
  refine ⟨⟨?_,b.hs,rfl,rfl,dom_of (v := sum) ?_,dom_of (v := sum) ?_,?_,?_⟩,
    dom_of (v := b.ret) ?_,dom_of (v := z) ?_,dom_of (v := z) ?_,?_,?_,?_,dom_of (v := z) ?_⟩
  all_goals simp [z,sum,prep,preF,b.h0,b.hc,BitVec.add_comm b.other b.len,get_var,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]

theorem initY :
    Young (preY b) b.cur b.gs (b.endh-b.cur) b.s.memory b.s.mdomain ∧
    InitRegs (preY b) (gsW b) b.other b.glob := by
  refine ⟨⟨?_,b.hs,rfl,rfl,?_,?_⟩,
    dom_of (v := b.ret) ?_,dom_of (v := Word b.w) ?_,dom_of (v := Word b.cur) ?_,?_,?_,?_,
    dom_of (v := Word b.other) ?_⟩
  all_goals simp [prep,preY,b.h0,b.h1,b.hc,get_var,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]

def globalF (b : Base α β γ) (g i p ib pb : word α) (m : word α → word_loc α)
    (x0 x1 x2 x6 t0 t1 : word_loc α) :=
  {preF b with
    regs := moveRegs (preF b).regs p i x0 x1 x2 x6 g,
    store := temps4 (preF b).store t0 t1 (Word pb) (Word ib), memory := m}

def rootInF (b : Base α β γ) (v : state α β γ) (g : word α) :=
  let tmp := g >>> shift_length b.c
  let offset := tmp <<< word_shift (dimindex α)
  {v with
    regs := FUPDATE_LIST v.regs [(7,Word g),(9,Word b.other),(7,Word tmp),(7,Word offset),
      (7,Word (offset+b.other)),(7,Word (n2w 0)),(9,HD b.stack),(8,Word (n2w 0))],
    store := FUPDATE_LIST v.store [(Globals,Word g),(GlobReal,Word (offset+b.other))]}

theorem run_f2 (g i p ib pb : word α) (m : word α → word_loc α)
    (x0 x1 x2 x6 t0 t1 : word_loc α) :
    let v := globalF b g i p ib pb m x0 x1 x2 x6 t0 t1
    Run (list_Seq (f2 b)) v (rootInF b v g) ∧
      Heap (rootInF b v g) b.cur ib pb m b.s.mdomain ∧
      RootsReady b (rootInF b v g) i p := by
  let z := Word (n2w 0 : word α)
  refine ⟨⟨rfl,0,?_⟩,⟨?_,b.hs,rfl,rfl,dom_of (v := t0) ?_,dom_of (v := t1) ?_,?_,?_⟩,
    ⟨dom_of (v := x0) ?_,dom_of (v := x1) ?_,dom_of (v := x2) ?_,?_,?_,dom_of (v := Word g) ?_,
      dom_of (v := x6) ?_,dom_of (v := z) ?_,?_⟩,?_,rfl,rfl,rfl,b.hu⟩
  · simp [f2,rootInF,globalF,preF,moveRegs,temps4,prep,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    b.h0,b.h1,b.hc,b.ho,b.hl,b.ht,b.he,b.hg,b.hw,b.hs,b.hu,base_has b,base_read b,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]
  all_goals simp [z,rootInF,globalF,preF,moveRegs,b.hc,get_var,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]

def globalY (b : Base α β γ) (g i p : word α) (m : word α → word_loc α)
    (x0 x1 x2 x6 : word_loc α) :=
  {preY b with
    regs := moveRegs (preY b).regs p i x0 x1 x2 x6 g,
    memory := m}

def rootInY (b : Base α β γ) (v : state α β γ) (g : word α) :=
  let tmp := g >>> shift_length b.c
  let offset := tmp <<< word_shift (dimindex α)
  {v with
    regs := FUPDATE_LIST v.regs [(8,Word g),(8,Word tmp),(8,Word offset),
      (9,Word b.cur),(8,Word (offset+b.cur)),(8,Word (n2w 0)),(9,HD b.stack)],
    store := FUPDATE_LIST v.store [(Globals,Word g),(GlobReal,Word (offset+b.cur))]}

theorem run_y2 (g i p : word α) (m : word α → word_loc α)
    (x0 x1 x2 x6 : word_loc α) :
    let v := globalY b g i p m x0 x1 x2 x6
    Run (list_Seq (y2 b)) v (rootInY b v g) ∧
      Young (rootInY b v g) b.cur b.gs (b.endh-b.cur) m b.s.mdomain ∧
      RootsReady b (rootInY b v g) i p := by
  let z := Word (n2w 0 : word α)
  refine ⟨⟨rfl,0,?_⟩,⟨?_,b.hs,rfl,rfl,?_,?_⟩,
    ⟨dom_of (v := x0) ?_,dom_of (v := x1) ?_,dom_of (v := x2) ?_,?_,?_,dom_of (v := Word g) ?_,
      dom_of (v := x6) ?_,dom_of (v := Word b.len) ?_,?_⟩,?_,rfl,rfl,rfl,b.hu⟩
  · simp [y2,rootInY,globalY,preY,moveRegs,temps4,prep,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    b.h0,b.h1,b.hc,b.ho,b.hl,b.ht,b.he,b.hg,b.hw,b.hs,b.hu,base_has b,base_read b,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]
  all_goals simp [z,rootInY,globalY,preY,moveRegs,b.hc,get_var,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]


def afterF (v : state α β γ) (b : Base α β γ) (i p ib pb : word α) (m : word α → word_loc α)
    (ws : List (word_loc α)) (x0 x1 x2 x5 x6 x7 x8 y0 y1 : word_loc α) :=
  {v with
    regs := rootRegs v.regs p i x0 x1 x2 x5 x6 x7 x8 (Word (n2w 0)),
    store := temps4 v.store y0 y1 (Word pb) (Word ib),stack := b.init ++ ws,memory := m}

def afterY (v : state α β γ) (b : Base α β γ) (i p : word α) (m : word α → word_loc α)
    (ws : List (word_loc α)) (x0 x1 x2 x5 x6 x7 x8 : word_loc α) :=
  {v with
    regs := rootRegs v.regs p i x0 x1 x2 x5 x6 x7 x8 (Word (n2w 0)),stack := b.init ++ ws,memory := m}

def loopIn (v : state α β γ) (b : Base α β γ) (p pb : word α) :=
  let top := b.other+b.len
  {v with
    regs := FUPDATE_LIST v.regs [(2,Word pb),(8,Word b.other),(7,Word p),(7,Word (p-b.other)),(1,Word top),
     (6,Word pb),(6,Word (pb-top)),(7,Word ((p-b.other) ||| (pb-top)))]}

theorem run_f3 (v : state α β γ) (i p ib pb : word α) (m : word α → word_loc α)
    (ws : List (word_loc α)) (x0 x1 x2 x5 x6 x7 x8 y0 y1 : word_loc α)
    (hu : v.use_store = true) (hd : v.mdomain = b.s.mdomain)
    (hc : FLOOKUP v.store CurrHeap = some (Word b.cur))
    (ho : FLOOKUP v.store OtherHeap = some (Word b.other))
    (h4 : FLOOKUP v.store (Temp (n2w 4)) = some (Word (b.other+b.len)))
    (h5 : FLOOKUP v.store (Temp (n2w 5)) = some (Word (b.other+b.len)))
    (h6 : FLOOKUP v.store (Temp (n2w 6)) = some (Word (b.other+b.len))) :
    let u := afterF v b i p ib pb m ws x0 x1 x2 x5 x6 x7 x8 y0 y1
    let z := loopIn u b p pb
    let tt := (p-b.other) ||| (pb-(b.other+b.len))
    Run (list_Seq (f3 b)) u z ∧ Heap z b.cur ib pb m b.s.mdomain ∧ Ready z b.other i p ∧
    (tt = n2w 0) = (b.other+b.len = pb ∧ b.other = p) ∧
    FLOOKUP z.store (Temp (n2w 4)) = some (Word (b.other+b.len)) ∧
    IN (Temp (n2w 5)) (FDOM z.store) ∧ IN (Temp (n2w 6)) (FDOM z.store) ∧
    get_var 1 z = some (Word (b.other+b.len)) ∧ get_var 2 z = some (Word pb) ∧ get_var 7 z = some (Word tt) := by
  let top := b.other+b.len
  let tt := (p-b.other) ||| (pb-top)
  refine ⟨⟨rfl,0,?_⟩,⟨?_,hu,rfl,hd,dom_of (v := y0) ?_,dom_of (v := y1) ?_,?_,?_⟩,
    ⟨dom_of (v := x0) ?_,dom_of (v := Word top) ?_,dom_of (v := Word pb) ?_,?_,?_,
      dom_of (v := x5) ?_,dom_of (v := Word (pb-top)) ?_,dom_of (v := Word tt) ?_,?_⟩,
    ?_,?_,dom_of (v := Word top) ?_,dom_of (v := Word top) ?_,?_,?_,?_⟩
  · simp [n2w] at h6
    simp [f3,afterF,loopIn,rootRegs,temps4,hu,ho,h6,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    b.h0,b.h1,b.hc,b.ho,b.hl,b.ht,b.he,b.hg,b.hw,b.hs,b.hu,base_has b,base_read b,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]
  case refine_16 => rw [flag_zero,sub_zero,sub_zero]; grind
  all_goals
    simp [n2w] at h4 h5 h6
    simp [afterF,loopIn,rootRegs,top,tt,h4,h5,h6,hc,get_var,temps7,temps4,regs9,FUPDATE_LIST,lookup_update,
    n2w,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),BitVec.toNat_ofNat]

def refIn (v : state α β γ) (b : Base α β γ) :=
  {v with regs := FUPDATE_LIST v.regs [(8,Word b.cur),(9,Word b.len),(9,Word (b.len+b.cur)),(8,Word b.endh)]}

theorem run_y3 (v : state α β γ) (i p : word α) (m : word α → word_loc α)
    (ws : List (word_loc α)) (x0 x1 x2 x5 x6 x7 x8 : word_loc α)
    (hu : v.use_store = true) (hd : v.mdomain = b.s.mdomain)
    (hc : FLOOKUP v.store CurrHeap = some (Word b.cur))
    (hl : FLOOKUP v.store HeapLength = some (Word b.len))
    (he : FLOOKUP v.store EndOfHeap = some (Word b.endh))
    (h0 : FLOOKUP v.store (Temp (n2w 0)) = some (Word b.gs))
    (h1 : FLOOKUP v.store (Temp (n2w 1)) = some (Word (b.endh-b.cur))) :
    let u := afterY v b i p m ws x0 x1 x2 x5 x6 x7 x8
    let z := refIn u b
    Run (list_Seq (y3 b)) u z ∧ Young z b.cur b.gs (b.endh-b.cur) m b.s.mdomain ∧
    Ready z b.endh i p ∧ get_var 9 z = some (Word (b.cur+b.len)) := by
  refine ⟨⟨rfl,0,?_⟩,⟨hc,hu,rfl,hd,h0,h1⟩,
    ⟨dom_of (v := x0) ?_,dom_of (v := x1) ?_,dom_of (v := x2) ?_,?_,?_,
      dom_of (v := x5) ?_,dom_of (v := x6) ?_,dom_of (v := x7) ?_,?_⟩,?_⟩
  · simp [y3,afterY,refIn,rootRegs,hu,hc,hl,he,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    b.h0,b.h1,b.hc,b.ho,b.hl,b.ht,b.he,b.hg,b.hw,b.hs,b.hu,base_has b,base_read b,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]
  all_goals simp [afterY,refIn,rootRegs,get_var,FUPDATE_LIST,lookup_update,BitVec.add_comm b.len b.cur]

end Aux.M20PartF
