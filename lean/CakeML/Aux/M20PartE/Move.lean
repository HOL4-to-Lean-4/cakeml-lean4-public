import CakeML.Aux.M20PartE.Run
noncomputable section
namespace Aux.M20PartE
open Classical HOL stackSem stackLang asm stack_alloc backend_common
open wordSem (word_loc Word)
open word_gcFunctions
open data_to_word (config shift_length small_shift_length)
variable {α C F : Type} {s t u : state α C F} {p q : prog}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def bank (s : state α C F) (m : word α → word_loc α)
    (x0 x1 x2 x3 x4 x5 x6 : word_loc α) : state α C F :=
  {s with memory := m, regs := FUPDATE_LIST s.regs [(0,x0),(1,x1),(2,x2),(3,x3),(4,x4),(5,x5),(6,x6)]}

theorem bankInit {m : word α → word_loc α} {a b c d e f g : word_loc α}
    (hm : s.memory = m) (h0 : FLOOKUP s.regs 0 = some a)
    (h1 : FLOOKUP s.regs 1 = some b) (h2 : FLOOKUP s.regs 2 = some c)
    (h3 : get_var 3 s = some d) (h4 : get_var 4 s = some e)
    (h5 : get_var 5 s = some f) (h6 : FLOOKUP s.regs 6 = some g) :
    bank s m a b c d e f g = s := by
  subst m
  simp only [bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, putSame h0, putSame h1, putSame h2,
    putSame (regVal h3), putSame (regVal h4), putSame (regVal h5), putSame h6]

def CopySpec (aw : arch_width) (α C F : Type) :=
  ∀ (l a b : word α) (m : word α → word_loc α) (dm : word α → Prop)
    (b' : word α) (m' : word α → word_loc α) (s : state α C F),
    memcpy l a b m dm = (b',m',True) ∧ s.memory = m ∧ s.mdomain = dm ∧
      get_var 0 s = some (Word l) ∧ IN 1 (FDOM s.regs) ∧ get_var 2 s = some (Word a) ∧
      get_var 3 s = some (Word b) ∧ arch_width_bits aw = dimindex α →
    ∃ r1, evaluate (memcpy_code aw,{s with clock := s.clock + w2n l}) =
      (none,{s with regs := FUPDATE_LIST s.regs [(0,Word (n2w 0)),(1,r1),(2,Word (a + l * bytes_in_word)),(3,Word b')], memory := m'})

structure Params (α : Type) (aw : arch_width) (conf : config) : Prop where
  len : shift_length conf < dimindex α
  sh : word_shift (dimindex α) < dimindex α
  two : 2 < dimindex α
  nz : conf.len_size ≠ 0
  mul : ∀ w : word α, word_lsl w (word_shift (dimindex α)) = word_mul w bytes_in_word
  width : arch_width_bits aw = dimindex α
  bits : ∀ (n : Nat) (w : word α),
    word_bits n 0 w = word_lsr (word_lsl w (dimindex α - n - 1)) (dimindex α - n - 1)

variable {aw : arch_width} {conf : config} {m m' : word α → word_loc α}
  {a i pa old w v l b : word α} {x0 x1 x2 x6 : word_loc α}

theorem clearR (hp : Params α aw conf) {r : Nat} (hr : get_var r s = some (Word w)) :
    Run s (clear_top_inst aw r (small_shift_length conf - 1))
      (set_var r (Word (word_bits (small_shift_length conf - 1) 0 w)) s) := by
  have hn : arch_width_bits aw - (small_shift_length conf - 1) - 1 < dimindex α := by
    have := hp.width; have := hp.two; omega
  unfold clear_top_inst
  refine seq (leftR hr hn) (finish (rightR (x := word_lsl w (arch_width_bits aw - (small_shift_length conf - 1) - 1)) ?_ hn) ?_)
  · simp [get_var, set_var, lookUpd]
  · simp only [hp.bits, hp.width, set_var, putPut]


theorem sortReg {B : Type} (f : fmap Nat B) (x y : Nat) (u v : B) (h : y < x) :
    FUPDATE (FUPDATE f (x,u)) (y,v) = FUPDATE (FUPDATE f (y,v)) (x,id u) :=
  putReg _ _ _ _ _ h

theorem sortTemp {B : Type} (f : fmap store_name B) (x y : Nat) (u v : B) (h : y < x) (hx : x < 32) :
    FUPDATE (FUPDATE f (Temp (n2w x),u)) (Temp (n2w y),v) =
      FUPDATE (FUPDATE f (Temp (n2w y),v)) (Temp (n2w x),id u) :=
  putTemp _ _ _ _ _ h hx

theorem front (hp : Params α aw conf) (hs : s.use_store = true)
    (ho : FLOOKUP s.store CurrHeap = some (Word old))
    (ha : a = ptr_to_addr conf old w) (hd : s.mdomain a) (hv : m a = Word v)
    (g : Run (bank s m (Word a) (Word v) x2 (Word pa) (Word i) (Word w) x6) p t) :
    Run (bank s m x0 x1 x2 (Word pa) (Word i) (Word w) x6)
      (list_Seq [move 0 5, Get 1 CurrHeap, right_shift_inst 0 (shift_length conf),
        left_shift_inst 0 (arch_shift aw), add_inst 0 1, load_inst 1 0, p]) t := by
  have hl := hp.len
  have hsh : arch_shift aw < dimindex α := (arch aw hp.width).2.1 ▸ hp.sh
  have he : word_lsl (word_lsr w (shift_length conf)) (arch_shift aw) + old = a := by
    rw [(arch aw hp.width).2.1, hp.mul, BitVec.add_comm, ha]; rfl
  simp only [list_Seq]
  refine seq (mov (x := Word w) ?_) ?_
  · simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]
  refine seq (readS hs ho) ?_
  refine seq (rightR (x := w) ?_ hl) ?_
  · simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]
  refine seq (leftR (x := word_lsr w (shift_length conf)) ?_ hsh) ?_
  · simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]
  refine seq (addR (x := word_lsl (word_lsr w (shift_length conf)) (arch_shift aw)) (y := old) ?_ ?_) ?_
  · simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]
  · simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]
  rw [he]
  refine seq (load (x := a) ?_ hd) ?_
  · simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]
  · simp (disch := decide) only [set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, hv, sortReg, id_eq, putPut]
    exact g


theorem forward (hp : Params α aw conf) :
    Run (bank s m (Word a) (Word v) x2 (Word pa) (Word i) (Word w) x6)
      (list_Seq [right_shift_inst 1 2, left_shift_inst 1 (shift_length conf),
        clear_top_inst aw 5 (small_shift_length conf - 1), or_inst 5 1])
      (bank s m (Word a) (Word (word_lsl (word_lsr v 2) (shift_length conf)))
        x2 (Word pa) (Word i) (Word (update_addr conf (word_lsr v 2) w)) x6) := by
  simp only [list_Seq]
  refine seq (rightR (x := v) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.two) ?_
  refine seq (leftR (x := word_lsr v 2) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.len) ?_
  refine seq (clearR hp (w := w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  refine finish (orR (x := word_bits (small_shift_length conf - 1) 0 w) (y := word_lsl (word_lsr v 2) (shift_length conf)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by decide)) ?_
  rw [BitVec.or_comm]
  simp (disch := decide) only [update_addr, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]

theorem copyRun (hp : Params α aw conf) (cp : CopySpec aw α C F)
    (hc : memcpy l a pa m s.mdomain = (b,m',True)) :
    ∃ y, Run (bank s m (Word l) (Word l) (Word a) (Word pa) (Word i) (Word w) (Word l))
      (memcpy_code aw)
      (bank s m' (Word (n2w 0)) y (Word (a + l * bytes_in_word)) (Word b) (Word i) (Word w) (Word l)) := by
  obtain ⟨y,hy⟩ := cp l a pa m s.mdomain b m'
    (bank s m (Word l) (Word l) (Word a) (Word pa) (Word i) (Word w) (Word l))
    ⟨hc,rfl,rfl,by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd],regDom (v := Word l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]),
      by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd], by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd],hp.width⟩
  refine ⟨y,rfl,w2n l,?_⟩
  rw [hy]
  simp (disch := decide) only [set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]

theorem copyTail (hp : Params α aw conf) (cp : CopySpec aw α C F)
    (hc : memcpy l a pa m s.mdomain = (b,m',True)) (hd : s.mdomain a) :
    Run (bank s m (Word a) (Word l) x2 (Word pa) (Word i) (Word w) x6)
      (list_Seq [move 6 1, move 2 0, move 0 1, memcpy_code aw, move 0 6,
        left_shift_inst 0 (arch_shift aw), sub_inst 2 0, move 0 4, left_shift_inst 0 2, store_inst 0 2,
        move 1 4, clear_top_inst aw 5 (small_shift_length conf - 1),
        left_shift_inst 1 (shift_length conf), or_inst 5 1, add_inst 4 6])
      (bank s (UPDATE a (Word (word_lsl i 2)) m') (Word (word_lsl i 2))
        (Word (word_lsl i (shift_length conf))) (Word a) (Word b)
        (Word (i + l)) (Word (update_addr conf i w)) (Word l)) := by
  have hsh : arch_shift aw < dimindex α := (arch aw hp.width).2.1 ▸ hp.sh
  obtain ⟨y,hy⟩ := copyRun (i := i) (w := w) hp cp hc
  simp only [list_Seq]
  refine seq (mov (x := Word l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  refine seq (mov (x := Word a) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  refine seq (mov (x := Word l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  simp (disch := decide) only [set_var, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, id_eq, putPut]
  refine seq hy ?_
  refine seq (mov (x := Word l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  refine seq (leftR (x := l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hsh) ?_
  refine seq (subR (x := a + l * bytes_in_word) (y := word_lsl l (arch_shift aw)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  have he : a + l * bytes_in_word - word_lsl l (arch_shift aw) = a := by
    rw [(arch aw hp.width).2.1, hp.mul]; exact BitVec.add_sub_cancel _ _
  rw [he]
  refine seq (mov (x := Word i) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  refine seq (leftR (x := i) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.two) ?_
  refine seq (save (x := a) (v := Word (word_lsl i 2)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hd) ?_
  refine seq (mov (x := Word i) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  refine seq (clearR hp (w := w) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  refine seq (leftR (x := i) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) hp.len) ?_
  refine seq (orR (x := word_bits (small_shift_length conf - 1) 0 w) (y := word_lsl i (shift_length conf)) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by decide)) ?_
  refine finish (addR (x := i) (y := l) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, bank, FUPDATE_LIST, lookUpd])) ?_
  rw [BitVec.or_comm]
  simp (disch := decide) only [update_addr, set_var, set_store, bank, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]

end Aux.M20PartE
