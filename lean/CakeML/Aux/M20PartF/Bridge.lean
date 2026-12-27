import CakeML.Aux.M20PartF.Combine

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

open wordSem (theWord)

def overlay (u v : state α β γ) : state α β γ :=
  {v with gc_fun := u.gc_fun, use_stack := true, use_store := true, use_alloc := false, code := u.code}

theorem after_overlay (u v t : state α β γ) (r : Option (result α)) (h : afterGC v = (r,t)) :
    afterGC (overlay u v) = (r,overlay u t) := by
  unfold afterGC at *
  unfold overlay
  dsimp only
  repeat' split at h
  all_goals cases h <;> simp_all [empty_env]

theorem split_alloc (w : word α) (s t : state α β γ) (r : Option (result α))
    (ha : alloc w s = (r,t)) (hn : r ≠ some .Error) :
    ∃ v, gc (set_store AllocSize (Word w) s) = some v ∧ afterGC v = (r,t) ∧
      s.stack_space < s.stack.length := by
  unfold alloc at ha
  split at ha
  · cases ha; contradiction
  rename_i v hv
  refine ⟨v,hv,ha,?_⟩
  apply Classical.byContradiction
  intro h
  have he := List.drop_eq_nil_of_le (Nat.le_of_not_lt h)
  simp [gc,set_store,he,enc_stack,stackSem.enc_stack_fuel] at hv

def fieldVal (s : state α β γ) (w : word α) (j : store_name) :=
  theWord (FAPPLY (FUPDATE s.store (AllocSize,Word w)) j)

theorem allocVal (s : state α β γ) (w : word α) :
    theWord (FAPPLY (FUPDATE s.store (AllocSize,Word w)) AllocSize) = w := by
  simp [FAPPLY,FUPDATE,theWord]

theorem globalVal (s : state α β γ) (w : word α) (c : config)
    (h : word_gc_fun_assum c (FUPDATE s.store (AllocSize,Word w))) :
    FAPPLY (FUPDATE s.store (AllocSize,Word w)) Globals = Word (fieldVal s w Globals) := by
  have hw := h.2.2.2.2.2.2.2.1
  unfold fieldVal
  cases he : FAPPLY (FUPDATE s.store (AllocSize,Word w)) Globals <;>
    simp [he,wordSem.isWord,theWord] at hw ⊢

def setup (s : state α β γ) (w : word α) (ret : word_loc α) (aw : arch_width)
    (c : config) (gens : List Nat)
    (h0 : FLOOKUP s.regs 0 = some ret) (h1 : FLOOKUP s.regs 1 = some (Word w))
    (hs : s.use_store = true) (hu : s.use_stack = true)
    (ha : arch_width_bits aw = dimindex α) (hk : c.gc_kind = .Generational gens)
    (hb : s.bitmaps.length < dimword α - 1) (hl : s.stack.length * (dimindex α / 8) < dimword α)
    (hn : s.stack_space < s.stack.length)
    (h : word_gc_fun_assum c (FUPDATE s.store (AllocSize,Word w))) :
    Base α β γ := by
  let val := fieldVal s w
  have hd := h.1
  have ho := h.2.1
  have hc := h.2.2.1
  have ht := h.2.2.2.1
  have hlen := h.2.2.2.2.1
  have hg := h.2.2.2.2.2.1
  have he := h.2.2.2.2.2.2.1
  have hw := h.2.2.2.2.2.2.2.1
  have hgood := h.2.2.2.2.2.2.2.2.1
  have hneq := h.2.2.2.2.2.2.2.2.2.1
  have hsize := h.2.2.2.2.2.2.2.2.2.2.1
  have hsh := h.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨s,ret,w,aw,c,gens,val CurrHeap,val OtherHeap,val HeapLength,val TriggerGC,val EndOfHeap,
    val GenStart,val Globals,s.stack.take s.stack_space,s.stack.drop s.stack_space,h0,h1,
    ?_,?_,?_,?_,?_,?_,?_,hs,hu,ha,hk,hgood,hneq,hsize,hsh,hb,by rwa [Nat.mul_comm],
    (List.take_append_drop _ _).symm,by simp [Nat.min_eq_left (Nat.le_of_lt hn)],by simp [Nat.not_le.mpr hn]⟩
  · simpa only [val,fieldVal,lookup_update,reduceCtorEq,↓reduceIte] using
      store_word (hd CurrHeap (by simp [IN])) hc
  · simpa only [val,fieldVal,lookup_update,reduceCtorEq,↓reduceIte] using
      store_word (hd OtherHeap (by simp [IN])) ho
  · simpa only [val,fieldVal,lookup_update,reduceCtorEq,↓reduceIte] using
      store_word (hd HeapLength (by simp [IN])) hlen
  · simpa only [val,fieldVal,lookup_update,reduceCtorEq,↓reduceIte] using
      store_word (hd TriggerGC (by simp [IN])) ht
  · simpa only [val,fieldVal,lookup_update,reduceCtorEq,↓reduceIte] using
      store_word (hd EndOfHeap (by simp [IN])) he
  · simpa only [val,fieldVal,lookup_update,reduceCtorEq,↓reduceIte] using
      store_word (hd GenStart (by simp [IN])) hg
  · simpa only [val,fieldVal,lookup_update,reduceCtorEq,↓reduceIte] using
      store_word (hd Globals (by simp [IN])) hw

end Aux.M20PartF
