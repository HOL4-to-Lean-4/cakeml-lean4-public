import CakeML.Aux.M20PartE.Roots
import CakeML.Aux.M20PartE.Loops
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


def Outcome (s : state α C F) (p : prog) (r : Option (result α)) (t : state α C F)
    (ret : word_loc α) : Prop :=
  ∃ k l, evaluate (p,{s with clock := s.clock + k}) = (r,{t with regs := l}) ∧
    (r = none → FLOOKUP l 0 = some ret)

variable {ret : word_loc α} {r : Option (result α)} {w old new len pa gl : word α}
  {aw : arch_width} {conf : config} {st : fmap store_name (word_loc α)}

theorem chain (h : Run s p t) (g : Outcome t q r u ret) : Outcome s (Seq p q) r u ret := by
  obtain ⟨n,l,he,hr⟩ := g
  obtain ⟨k,hk,hl⟩ := more h n
  refine ⟨k,l,?_,hr⟩
  rw [evaluate]
  simp only [hk,fix_clock,Nat.min_eq_right hl, if_true]
  exact he

theorem outCast (h : Outcome s p r t ret) (e : {t with regs := FEMPTY} = {u with regs := FEMPTY}) :
    Outcome s p r u ret := by
  obtain ⟨n,l,he,hr⟩ := h
  have := congrArg (fun z : state α C F => {z with regs := l}) e
  exact ⟨n,l,he.trans (congrArg (Prod.mk r) this),hr⟩

def finalStore (st : fmap store_name (word_loc α)) (conf : config)
    (old new len pa gl : word α) :=
  FUPDATE_LIST st [(CurrHeap, Word new),(OtherHeap, Word old),(NextFree,Word pa),
    (TriggerGC,Word (new+len)),(EndOfHeap,Word (new+len)),(Globals, Word gl),
    (GlobReal,glob_real conf new (Word gl))]

def saved (st : fmap store_name (word_loc α)) (conf : config)
    (new gl : word α) (ret : word_loc α) :=
  FUPDATE_LIST st [(NextFree,ret),(Globals,Word gl),(GlobReal,glob_real conf new (Word gl))]

def codeTail := list_Seq [
  Get 0 CurrHeap, Get 1 OtherHeap, Get 2 HeapLength, add_inst 2 1,
  Set CurrHeap 1, Set OtherHeap 0, Get 0 NextFree, Set NextFree 8,
  Set EndOfHeap 2, Set TriggerGC 2, Get 1 AllocSize, sub_inst 2 8,
  If Lower 2 (Reg 1) (Seq (const_inst 1 1) (Halt 1)) stackLang.Skip]

def answer (w free : word α) : Option (result α) :=
  if word_lo free w then some (.Halt (Word (n2w 1))) else none

def post (s : state α C F) (w free : word α) :=
  if word_lo free w then empty_env s else s

theorem checkSpace {free : word α} (h0 : get_var 0 s = some ret)
    (h1 : get_var 1 s = some (Word w)) (h2 : get_var 2 s = some (Word free)) :
    Outcome s (If Lower 2 (Reg 1) (Seq (const_inst 1 1) (Halt 1)) stackLang.Skip)
      (answer w free) (post s w free) ret := by
  have hc : TestAt s Lower 2 (Reg 1) (word_lo free w) := cmpReg h2 h1 rfl
  by_cases h : word_lo free w
  · refine ⟨0,FEMPTY,?_,by simp [answer,h]⟩
    rw [cond hc,if_pos h]
    have hi : evaluate (const_inst 1 1,s) = (none,set_var 1 (Word (n2w 1)) s) := by
      unfold const_inst
      rw [evaluate]
      simp [stackSem.inst,assign,set_word,word_exp,show (i2w 1 : word α) = n2w 1 from imm 1]
    rw [evaluate]
    simp only [Nat.add_zero,hi,fix_clock,set_var,Nat.min_self,if_true]
    rw [evaluate]
    simp [get_var,lookUpd,post,answer,h,empty_env]
  · refine ⟨0,s.regs,?_,fun _ => h0⟩
    rw [cond hc,if_neg h,evaluate]
    simp [post,answer,h]

theorem storeEq (st : fmap store_name (word_loc α)) (conf : config) (old new len pa gl : word α)
    (ret : word_loc α) :
    FUPDATE_LIST (saved st conf new gl ret) [(CurrHeap,Word new),(OtherHeap,Word old),
      (NextFree,Word pa),(EndOfHeap,Word (new+len)),(TriggerGC,Word (new+len))] =
      finalStore st conf old new len pa gl := by
  apply fmapExt
  intro k
  cases k <;> simp [FUPDATE_LIST,saved,finalStore,lookUpd]

theorem tailRun (hu : s.use_store = true)
    (hstore : s.store = saved st conf new gl ret)
    (hold : FLOOKUP st CurrHeap = some (Word old)) (hnew : FLOOKUP st OtherHeap = some (Word new))
    (hlen : FLOOKUP st HeapLength = some (Word len)) (hw : FLOOKUP st AllocSize = some (Word w))
    (h8 : get_var 8 s = some (Word pa)) :
    Outcome s codeTail (answer w (new + len - pa))
      (post {s with store := finalStore st conf old new len pa gl} w (new + len - pa)) ret := by
  simp only [codeTail,list_Seq]
  refine chain (readS (x := Word old) hu (by simp [set_var,set_store,hstore,saved,FUPDATE_LIST,lookUpd,hold,hnew,hlen,hw])) ?_
  refine chain (readS (x := Word new) hu (by simp [set_var,set_store,hstore,saved,FUPDATE_LIST,lookUpd,hold,hnew,hlen,hw])) ?_
  refine chain (readS (x := Word len) hu (by simp [set_var,set_store,hstore,saved,FUPDATE_LIST,lookUpd,hold,hnew,hlen,hw])) ?_
  refine chain (addR (x := len) (y := new) (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8]) (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8])) ?_
  refine chain (writeS (x := Word new) hu (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8])) ?_
  refine chain (writeS (x := Word old) hu (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8])) ?_
  refine chain (readS (x := ret) hu (by simp [set_var,set_store,hstore,saved,FUPDATE_LIST,lookUpd,hold,hnew,hlen,hw])) ?_
  refine chain (writeS (x := Word pa) hu (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8])) ?_
  refine chain (writeS (x := Word (len+new)) hu (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8])) ?_
  refine chain (writeS (x := Word (len+new)) hu (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8])) ?_
  refine chain (readS (x := Word w) hu (by simp [set_var,set_store,hstore,saved,FUPDATE_LIST,lookUpd,hold,hnew,hlen,hw])) ?_
  refine chain (subR (x := len+new) (y := pa) (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8]) (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8])) ?_
  rw [BitVec.add_comm len new]
  refine outCast (checkSpace (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8]) (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8]) (by simp [get_var,set_var,set_store,FUPDATE_LIST,lookUpd,regVal h8])) ?_
  have he := storeEq st conf old new len pa gl ret
  simp only [FUPDATE_LIST,List.foldl_cons,List.foldl_nil] at he
  unfold post
  split <;> simp only [empty_env,set_var,set_store,hstore,he]

end Aux.M20PartE
