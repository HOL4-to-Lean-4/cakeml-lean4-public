import CakeML.Aux.M20PartE.Frame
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


def offset (α : Type) (n : Nat) : word α := bytes_in_word * n2w n
def Room (α : Type) (n : Nat) := dimindex α / 8 * n < dimword α

variable {aw : arch_width} {conf : config} {g : Bool} {h h1 h2 : Heap α}
    {w : word α} {a b : word_loc α} {init used stk rest out : List (word_loc α)}

theorem offStep (n : Nat) : offset α n + bytes_in_word = offset α (n+1) := by
  unfold offset n2w
  rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one]

theorem offOK {n : Nat} (hg : misc.good_dimindex α) (hr : Room α n) :
    (offset α n >>> word_shift (dimindex α)).toNat = n ∧
    ((offset α n >>> word_shift (dimindex α)) <<< word_shift (dimindex α)) = offset α n := by
  have hb : dimindex α / 8 = 2 ^ word_shift (dimindex α) := by
    rcases hg with e|e <;> rw [e] <;> decide
  have ho : (offset α n).toNat = dimindex α / 8 * n := by
    simp only [offset,bytes_in_word,n2w,BitVec.toNat_mul,BitVec.toNat_ofNat,
      Nat.mul_mod_mod,Nat.mod_mul_mod, Nat.mod_eq_of_lt (show _ < 2 ^ dimindex α from hr)]
  have hn : (offset α n >>> word_shift (dimindex α)).toNat = n := by
    rw [BitVec.toNat_ushiftRight,ho,Nat.shiftRight_eq_div_pow,← hb,Nat.mul_div_cancel_left]
    rw [hb]; exact Nat.two_pow_pos _
  refine ⟨hn, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_shiftLeft,hn,ho,Nat.shiftLeft_eq,← hb,Nat.mul_comm n,Nat.mod_eq_of_lt (show _ < 2 ^ dimindex α from hr)]

theorem elemAt {β : Type} [Nonempty β] (xs ys : List β) (x : β) :
    EL xs.length (xs ++ x :: ys) = x := by
  induction xs <;> simp [EL,HD,TL, *]

theorem setAt {β : Type} (xs ys : List β) (x y : β) :
    (xs ++ x :: ys).set xs.length y = xs ++ y :: ys := by
  induction xs <;> simp [*]

theorem offAccess (hg : misc.good_dimindex α)
    (hs : s.stack = (init ++ used) ++ a :: stk) (hp : s.stack_space = init.length)
    (hr : Room α s.stack.length) :
    let i := s.stack_space + (offset α used.length >>> word_shift (dimindex α)).toNat
    i = (init ++ used).length ∧ i < s.stack.length ∧
      (offset α used.length >>> word_shift (dimindex α)) <<< word_shift (dimindex α) = offset α used.length := by
  have hlen : used.length ≤ s.stack.length := by rw [hs]; simp; omega
  obtain ⟨hn,he⟩ := offOK hg (show Room α used.length from
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hlen) hr)
  dsimp only
  rw [hn,hp]
  refine ⟨(List.length_append ..).symm,?_,he⟩
  rw [hs,List.length_append,List.length_append,List.length_cons]
  omega

theorem stackRead {r : Nat} (hg : misc.good_dimindex α)
    (hs : s.stack = (init ++ used) ++ a :: stk) (hp : s.stack_space = init.length)
    (hr : Room α s.stack.length) (hu : s.use_stack = true)
    (hv : get_var 8 s = some (Word (offset α used.length))) :
    Run s (StackLoadAny r 8) (set_var r a s) := by
  obtain ⟨hi,hlt,he⟩ := offAccess hg hs hp hr
  refine done ?_ ?_
  · rfl
  rw [evaluate]
  simp only [hu,not_true_eq_false,if_false,hv,w2n,hlt,he,and_self,if_true]
  rw [hi, hs, elemAt]

theorem stackWrite (hg : misc.good_dimindex α)
    (hs : s.stack = (init ++ used) ++ a :: stk) (hp : s.stack_space = init.length)
    (hr : Room α s.stack.length) (hu : s.use_stack = true)
    (hv : get_var 8 s = some (Word (offset α used.length))) (hx : get_var 5 s = some b) :
    Run s (StackStoreAny 5 8) {s with stack := (init ++ used) ++ b :: stk} := by
  obtain ⟨hi,hlt,he⟩ := offAccess hg hs hp hr
  refine done ?_ ?_
  · rfl
  rw [evaluate]
  simp only [hu,not_true_eq_false,if_false,hv,hx,w2n,hlt,he,and_self,if_true]
  rw [hi,hs,setAt]

def bitCode (aw : arch_width) (p : prog) :=
  While NotLower 7 (Imm 2)
    (If Test 7 (Imm 1) (list_Seq [right_shift_inst 7 1,add_bytes_in_word_inst aw 8])
      (list_Seq [StackLoadAny 5 8,right_shift_inst 7 1,p,StackStoreAny 5 8,add_bytes_in_word_inst aw 8]))

def atStack (s : state α C F) (init used stk : List (word_loc α))
    (g : Bool) (h : Heap α) (x : Scratch α) (r : word_loc α) :=
  frame {s with stack := (init ++ used) ++ stk} g h x r (Word (offset α used.length))

def BitRun (s : state α C F) (g : Bool) (aw : arch_width) (p : prog)
    (w : word α) (stk : List (word_loc α)) (h : Heap α) (out rest : List (word_loc α)) (h' : Heap α) :=
  ∀ (t : state α C F), t.mdomain = s.mdomain → t.store = s.store → t.use_store = s.use_store →
    t.use_stack = true → ∀ init used, t.stack_space = init.length →
    Room α ((init ++ used) ++ stk).length → ∀ x, ∃ y r,
      Run (atStack t init used stk g h x (Word w)) (bitCode aw p)
        (atStack t init (used ++ out) rest g h' y r)

theorem bitStop (hw : word_lo w (n2w 2)) :
    BitRun s g aw p w stk h [] stk h := by
  intro t _ _ _ _ init used _ _ x
  rw [List.append_nil]
  refine ⟨x,Word w,stop (cmpImm (x := Word w) (n := 2) (P := ¬word_lo w (n2w 2))
    (by simp [atStack, frame, get_var, FUPDATE_LIST,lookUpd]) rfl) (not_not.mpr hw)⟩


theorem bitEven (hp : Params α aw conf) (hw : ¬word_lo w (n2w 2))
    (hb : (w &&& n2w 1) = n2w 0)
    (ih : BitRun s g aw p (word_lsr w 1) stk h out rest h2) :
    BitRun s g aw p w (a :: stk) h (a :: out) rest h2 := by
  intro t hd ht hu hs init used hsp hr x
  have hlen : 1 < dimindex α := by have := hp.two; omega
  have hnew : Room α ((init ++ (used ++ [a])) ++ stk).length := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr
  obtain ⟨z,r,hz⟩ := ih t hd ht hu hs init (used ++ [a]) hsp hnew x
  rw [List.append_assoc used [_] out] at hz
  refine ⟨z,r,step (cmpImm (x := Word w) (n := 2) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) hw ?_ hz⟩
  refine yes (cmpImm (x := Word w) (n := 1) (P := (w &&& n2w 1) = n2w 0) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) hb ?_
  simp only [list_Seq]
  refine seq (rightR (x := w) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hlen) ?_
  refine finish (bump (x := offset α used.length) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hp.width) ?_
  simp (disch := decide) only [List.length_append, List.length_cons,List.length_nil, offStep, List.append_assoc,List.cons_append,List.nil_append,set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]

theorem bitOdd (hp : Params α aw conf) (hw : ¬word_lo w (n2w 2))
    (hb : (w &&& n2w 1) ≠ n2w 0)
    (hm : Moved s g p a h b h1)
    (ih : BitRun s g aw p (word_lsr w 1) stk h1 out rest h2) :
    BitRun s g aw p w (a :: stk) h (b :: out) rest h2 := by
  intro t hd ht hu hs init used hsp hr x
  have hlen : 1 < dimindex α := by have := hp.two; omega
  have hnew : Room α ((init ++ (used ++ [b])) ++ stk).length := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr
  obtain ⟨y,hy,hmy⟩ := hm {t with stack := (init ++ used) ++ a :: stk}
    hd ht hu x (Word (word_lsr w 1)) (Word (offset α used.length))
  subst b
  obtain ⟨z,r,hz⟩ := ih t hd ht hu hs init (used ++ [y.r5]) hsp hnew y
  rw [List.append_assoc used [_] out] at hz
  refine ⟨z,r,step (cmpImm (x := Word w) (n := 2) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) hw ?_ hz⟩
  refine no (cmpImm (x := Word w) (n := 1) (P := (w &&& n2w 1) = n2w 0) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) rfl) hb ?_
  simp only [list_Seq]
  refine seq (stackRead (init := init) (used := used) (a := a) (stk := stk)
    (arch aw hp.width).2.2 rfl hsp hr hs (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine seq (rightR (x := w) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hlen) ?_
  simp (disch := decide) only [set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
  refine seq hmy ?_
  refine seq (stackWrite (init := init) (used := used) (a := a) (stk := stk) (b := y.r5)
    (arch aw hp.width).2.2 rfl hsp hr hs (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine finish (bump (x := offset α used.length) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hp.width) ?_
  simp (disch := decide) only [List.length_append, List.length_cons,List.length_nil, offStep, List.append_assoc,List.cons_append,List.nil_append,set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
  rfl

end Aux.M20PartE
