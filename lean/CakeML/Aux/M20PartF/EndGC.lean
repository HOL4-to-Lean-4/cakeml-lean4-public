import CakeML.Aux.M20PartF.Steps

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

theorem cancel_add (p x : word α) : p+x-p = x := by
  rw [BitVec.add_comm,BitVec.add_sub_cancel]

theorem space_result (v : state α β γ) (p x : word α)
    (ha : FLOOKUP v.store AllocSize = some (Word b.w))
    (hn : FLOOKUP v.store NextFree = some (Word p))
    (ht : FLOOKUP v.store TriggerGC = some (Word (p+x))) :
    afterGC {v with regs := FEMPTY} =
      if word_lo x b.w then (some (.Halt (Word (n2w 1))),empty_env v)
      else (none,{v with regs := FEMPTY}) := by
  simp [afterGC,ha,has_space,hn,ht,cancel_add,word_lo,empty_env,n2w]
  split <;> simp_all

theorem space_goal (v : state α β γ) (p x : word α)
    (ha : FLOOKUP v.store AllocSize = some (Word b.w))
    (hn : FLOOKUP v.store NextFree = some (Word p))
    (ht : FLOOKUP v.store TriggerGC = some (Word (p+x)))
    (h0 : FLOOKUP v.regs 0 = some b.ret)
    (h1 : FLOOKUP v.regs 1 = some (Word b.w))
    (h2 : FLOOKUP v.regs 2 = some (Word x)) :
    Goal (list_Seq [testSpace]) v b.ret {v with regs := FEMPTY} := by
  intro r t he _
  rw [space_result b v p x ha hn ht] at he
  split at he
  · rename_i h
    cases he
    refine ⟨0,FEMPTY,?_,fun _ => rfl,empty_sub _,by simp⟩
    simp [testSpace,h1,h2,h,empty_env,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]
  · rename_i h
    cases he
    refine ⟨0,v.regs,?_,by simp,empty_sub _,fun _ => h0⟩
    simp [testSpace,h1,h2,h,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]

def trigInF (v : state α β γ) (p pb : word α) :=
  {v with
    regs := FUPDATE_LIST v.regs [(0,Word b.cur),(1,Word b.other),(2,Word pb),(0,b.ret),
      (8,Word p),(8,Word (p-b.other))],
    store := FUPDATE_LIST v.store [(CurrHeap,Word b.other),(OtherHeap,Word b.cur),
      (NextFree,Word p),(EndOfHeap,Word pb),(GenStart,Word (p-b.other))]}

theorem run_f4 (v : state α β γ) (p pb : word α) (hu : v.use_store = true)
    (hc : FLOOKUP v.store CurrHeap = some (Word b.cur))
    (ho : FLOOKUP v.store OtherHeap = some (Word b.other))
    (hn : FLOOKUP v.store NextFree = some b.ret)
    (ha : FLOOKUP v.store AllocSize = some (Word b.w))
    (h2 : FLOOKUP v.store (Temp (n2w 2)) = some (Word pb))
    (h3 : get_var 3 v = some (Word p)) :
    let z := trigInF b v p pb
    Run (list_Seq (f4 b)) v z ∧ get_var 3 z = some (Word p) ∧
    get_var 2 z = some (Word pb) ∧ FLOOKUP z.store AllocSize = some (Word b.w) := by
  simp [get_var] at h3
  simp [n2w] at h2
  refine ⟨⟨rfl,0,?_⟩,?_,?_,?_⟩
  all_goals simp [trigInF,f4,hu,hc,ho,hn,ha,h2,h3,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]

def cleanF (v : state α β γ) (p pb : word α) :=
  let z := Word (n2w 0 : word α)
  let x := new_trig (pb-p) b.w b.gens
  {v with
    regs := FUPDATE_LIST v.regs [(1,z),(1,Word b.w),(2,Word (p+x)),(2,Word x)],
    store := FUPDATE_LIST v.store [(Temp 0,z),(Temp 1,z),(Temp 2,z),(Temp 3,z),
      (Temp 4,z),(Temp 5,z),(Temp 6,z)]}

theorem run_f5 (v : state α β γ) (p pb : word α) (hu : v.use_store = true)
    (hn : FLOOKUP v.store NextFree = some (Word p))
    (ha : FLOOKUP v.store AllocSize = some (Word b.w))
    (ht : FLOOKUP v.store TriggerGC = some (Word (p+new_trig (pb-p) b.w b.gens)))
    (h0 : get_var 0 v = some b.ret)
    (h3 : get_var 3 v = some (Word p)) :
    let z := cleanF b v p pb
    Goal (list_Seq (f5 b ++ [testSpace])) v b.ret {z with regs := FEMPTY} := by
  simp [get_var] at h0 h3
  apply lift_list (v := cleanF b v p pb) _ _ (by simp)
  · refine ⟨rfl,0,?_⟩
    simp [cleanF,f5,hu,ha,ht,h3,cancel_add,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]
  · apply space_goal b _ p (new_trig (pb-p) b.w b.gens)
    all_goals simp [cleanF,FUPDATE_LIST,lookup_update,ha,hn,ht,h0]


def sizeY (p : word α) := word_lsr (p-b.other) (word_shift (dimindex α))
def copyIn (v : state α β γ) (p : word α) :=
  {v with
    regs := FUPDATE_LIST v.regs [(2,Word b.other),(0,Word p),(0,Word (p-b.other)),
      (0,Word (sizeY b p)),(3,Word b.gs),(1,Word b.cur),(3,Word (b.gs+b.cur))]}

theorem run_y4 (v : state α β γ) (p : word α) (hu : v.use_store = true)
    (hc : FLOOKUP v.store CurrHeap = some (Word b.cur))
    (ho : FLOOKUP v.store OtherHeap = some (Word b.other))
    (hg : FLOOKUP v.store GenStart = some (Word b.gs))
    (h3 : get_var 3 v = some (Word p)) :
    let z := copyIn b v p
    Run (list_Seq (y4 b)) v z ∧ get_var 0 z = some (Word (sizeY b p)) ∧
    IN 1 (FDOM z.regs) ∧ get_var 2 z = some (Word b.other) ∧ get_var 3 z = some (Word (b.cur+b.gs)) := by
  simp [get_var] at h3
  refine ⟨⟨rfl,0,?_⟩,?_,dom_of (v := Word b.cur) ?_,?_,?_⟩
  all_goals simp [copyIn,sizeY,y4,hu,hc,ho,hg,h3,BitVec.add_comm b.cur b.gs,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]

def trigInY (v : state α β γ) (p : word α) :=
  {v with
    regs := FUPDATE_LIST v.regs [(0,b.ret),(8,Word b.endh),(2,Word b.trig)],
    store := FUPDATE v.store (NextFree,Word p)}

theorem run_y5 (v : state α β γ) (p : word α) (hu : v.use_store = true)
    (he : FLOOKUP v.store EndOfHeap = some (Word b.endh))
    (ht : FLOOKUP v.store TriggerGC = some (Word b.trig))
    (hn : FLOOKUP v.store NextFree = some b.ret)
    (ha : FLOOKUP v.store AllocSize = some (Word b.w))
    (h3 : get_var 3 v = some (Word p)) :
    let z := trigInY b v p
    Run (list_Seq (y5 b)) v z ∧ get_var 3 z = some (Word p) ∧
    get_var 8 z = some (Word b.endh) ∧ FLOOKUP z.store AllocSize = some (Word b.w) := by
  simp [get_var] at h3
  refine ⟨⟨rfl,0,?_⟩,?_,?_,?_⟩
  all_goals simp [trigInY,y5,hu,he,ht,hn,ha,h3,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]

def cleanY (v : state α β γ) (p : word α) :=
  let z := Word (n2w 0 : word α)
  {v with
    regs := FUPDATE_LIST v.regs [(1,z),(1,Word b.w),(8,Word (b.endh-p)),(7,Word b.cur),(3,Word (p-b.cur))],
    store := FUPDATE_LIST v.store [(Temp 0,z),(Temp 1,z),(GenStart,Word (p-b.cur))]}

theorem run_y6 (v : state α β γ) (p : word α) (hu : v.use_store = true)
    (hn : FLOOKUP v.store NextFree = some (Word p))
    (ha : FLOOKUP v.store AllocSize = some (Word b.w))
    (ht : FLOOKUP v.store TriggerGC = some (Word (p+new_trig (b.endh-p) b.w b.gens)))
    (hc : FLOOKUP v.store CurrHeap = some (Word b.cur))
    (h0 : get_var 0 v = some b.ret)
    (h3 : get_var 3 v = some (Word p))
    (h8 : get_var 8 v = some (Word b.endh))
    (hs : word_ls b.w (new_trig (b.endh-p) b.w b.gens)) :
    let z := cleanY b v p
    Goal (list_Seq (y6 b)) v b.ret {z with regs := FEMPTY} := by
  simp [get_var] at h0 h3 h8
  dsimp only
  intro r t he _
  have hlt : ¬word_lo (new_trig (b.endh-p) b.w b.gens) b.w := Nat.not_lt.mpr hs
  rw [space_result b (cleanY b v p) p (new_trig (b.endh-p) b.w b.gens)
      (by simp [cleanY,FUPDATE_LIST,lookup_update,ha]) (by simp [cleanY,FUPDATE_LIST,lookup_update,hn])
      (by simp [cleanY,FUPDATE_LIST,lookup_update,ht]),if_neg hlt] at he
  cases he
  refine ⟨0,(cleanY b v p).regs,?_,by simp,empty_sub _,?_⟩
  · simp [cleanY,y6,hu,hc,ha,h3,h8,list_Seq,move,add_inst,sub_inst,or_inst,left_shift_inst,right_shift_inst,
    const_inst,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,set_store,word_add,word_or,List.filterMap_cons,
    FUPDATE_LIST,imm_nat,i0,i1,shift_arch b,shr_arch b,shr_global b,shl_arch b,
    word_lsr,word_lsl,glob_real,← BitVec.toNat_inj,Aux.dimindex_fin 5 (by decide),
    BitVec.toNat_ofNat,n2w]
  · simp [cleanY,FUPDATE_LIST,lookup_update,h0]

def dataIn (v : state α β γ) (i p : word α) (m : word α → word_loc α)
    (x0 x1 x2 x5 x6 x7 x8 x9 : word_loc α) :=
  {v with
    regs := FUPDATE (rootRegs v.regs p i x0 x1 x2 x5 x6 x7 x8 x9) (8,Word b.other),
    memory := m}

theorem run_other (v : state α β γ) (i p : word α) (m : word α → word_loc α)
    (x0 x1 x2 x5 x6 x7 x8 x9 : word_loc α) (hu : v.use_store = true)
    (ho : FLOOKUP v.store OtherHeap = some (Word b.other)) :
    let z := dataIn b v i p m x0 x1 x2 x5 x6 x7 x8 x9
    Run (Get 8 OtherHeap) {v with
      regs := rootRegs v.regs p i x0 x1 x2 x5 x6 x7 x8 x9, memory := m} z ∧
    Ready z b.other i p := by
  refine ⟨⟨rfl,0,?_⟩,dom_of (v := x0) ?_,dom_of (v := x1) ?_,dom_of (v := x2) ?_,?_,?_,
      dom_of (v := x5) ?_,dom_of (v := x6) ?_,dom_of (v := x7) ?_,?_⟩
  all_goals simp [evaluate,set_var,hu,ho,dataIn,rootRegs,get_var,FUPDATE_LIST,lookup_update]

end Aux.M20PartF
