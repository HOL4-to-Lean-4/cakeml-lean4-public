import CakeML.Aux.M20PartE.Lists
import CakeML.Aux.M20PartE.Single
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


variable {aw : arch_width} {conf : config} {g : Bool} {h h1 h2 : Heap α}
    {w v : word α} {maps tail : List (word α)}
    {init used stk rest out rest' out' : List (word_loc α)}

theorem dropSome {A : Type} [Nonempty A] {xs ys : List A} {x : A} {i : Nat}
    (hd : xs.drop i = x :: ys) : i < xs.length ∧ EL i xs = x := by
  induction i generalizing xs with
  | zero =>
    simp at hd
    subst xs; exact ⟨Nat.zero_lt_succ _,rfl⟩
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons a as =>
      obtain ⟨hl,he⟩ := ih (xs := as) (by simpa using hd)
      exact ⟨Nat.succ_lt_succ hl,he⟩

theorem indexNext (hl : maps.length < dimword α - 1)
    (hd : maps.drop (w2n (w - 1)) = v :: tail) :
    w ≠ 0 ∧ w2n (w-1) < w2n (w+1-1) := by
  have he := (dropSome hd).1
  have hn : w ≠ 0 := by
    intro hw
    subst w
    unfold dimword at hl
    have hh : 1 < 2 ^ dimindex α := by omega
    have h1 : (1 : word α).toNat = 1 := Nat.mod_eq_of_lt hh
    unfold w2n at he
    rw [BitVec.toNat_sub, h1, show (0 : word α).toNat = 0 by rfl] at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  exact ⟨hn,by rw [BitVec.add_sub_cancel]; have := subOneLength hn; omega⟩

theorem bmRead {r : Nat} (hd : s.bitmaps.drop (w2n w) = v :: tail) (hu : s.use_stack = true)
    (hr : r ≠ 9) (hv : get_var 9 s = some (Word w)) :
    Run s (BitmapLoad r 9) (set_var r (Word v) s) := by
  obtain ⟨hl,he⟩ := dropSome hd
  refine done ?_ ?_
  · rfl
  rw [evaluate]
  simp [hu,hr,hv,Nat.not_le_of_lt hl,he]

def mapBody (aw : arch_width) (p : prog) :=
  list_Seq [BitmapLoad 7 9,bitCode aw p, BitmapLoad 0 9,add_1_inst 9,
    right_shift_inst 0 (arch_width_bits aw - 1)]

def mapCode (aw : arch_width) (p : prog) := While NotTest 0 (Reg 0) (mapBody aw p)

def MapRun (s : state α C F) (g : Bool) (aw : arch_width) (p : prog)
    (w : word α) (stk : List (word_loc α)) (h : Heap α) (out rest : List (word_loc α)) (h' : Heap α) :=
  s.use_stack = true → ∀ init used, s.stack_space = init.length →
    Room α ((init ++ used) ++ stk).length → ∀ (x : Scratch α) r7 z, x.r0 = Word z → z ≠ n2w 0 →
    ∃ y r d, Run (extra (atStack s init used stk g h x r7) (Word (w-1))) (mapCode aw p)
      (extra (atStack s init (used ++ out) rest g h' y r) d)

theorem mapBodyRun (hp : Params α aw conf) (hd : s.bitmaps.drop (w2n (w-1)) = v :: tail)
    (b : BitRun s g aw p v stk h out rest h1) (hu : s.use_stack = true)
    (hsp : s.stack_space = init.length) (hr : Room α ((init ++ used) ++ stk).length)
    (x : Scratch α) (r7 : word_loc α) :
    ∃ (y : Scratch α) (r : word_loc α), Run (extra (atStack s init used stk g h x r7) (Word (w-1))) (mapBody aw p)
      (extra (atStack s init (used ++ out) rest g h1
        {y with r0 := Word (word_lsr v (dimindex α - 1))} r) (Word w)) := by
  obtain ⟨y,r,hb⟩ := b (extra s (Word (w-1))) rfl rfl rfl hu init used hsp hr x
  have hn : arch_width_bits aw - 1 < dimindex α := by
    have := hp.width; have := hp.two; omega
  refine ⟨y,r,?_⟩
  simp only [mapBody,list_Seq]
  refine seq (bmRead (w := w-1) hd hu (by decide) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  simp (disch := decide) only [set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut] at hb ⊢
  refine seq hb ?_
  refine seq (bmRead (w := w-1) hd hu (by decide) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine seq (addOne (x := w-1) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) ?_
  refine finish (rightR (x := v) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd]) hn) ?_
  simp (disch := decide) only [hp.width, BitVec.sub_add_cancel,set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, List.foldl_cons, List.foldl_nil, sortReg, sortTemp, id_eq, putPut]
  rfl

theorem testSelf {x : word α} {r : Nat} (h : get_var r s = some (Word x)) :
    TestAt s NotTest r (Reg r) (x ≠ n2w 0) :=
  cmpReg h h (by simp [wordSem.word_cmp])

theorem mapLast (hp : Params α aw conf) (hd : s.bitmaps.drop (w2n (w-1)) = v :: tail)
    (b : BitRun s g aw p v stk h out rest h1) (he : word_lsr v (dimindex α - 1) = n2w 0) :
    MapRun s g aw p w stk h out rest h1 := by
  intro hu init used hsp hr x r7 z hx hz
  obtain ⟨y,r,hb⟩ := mapBodyRun hp hd b hu hsp hr x r7
  refine ⟨{y with r0 := Word (word_lsr v (dimindex α - 1))},r,Word w,step (testSelf (x := z) (by simp [hx,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) hz hb ?_⟩
  exact stop (testSelf (x := word_lsr v (dimindex α - 1)) (by simp [get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) (not_not.mpr he)

theorem mapMore (hp : Params α aw conf) (hd : s.bitmaps.drop (w2n (w-1)) = v :: tail)
    (b : BitRun s g aw p v stk h out rest h1) (he : word_lsr v (dimindex α - 1) ≠ n2w 0)
    (hl : stk.length = out.length + rest.length)
    (ih : MapRun s g aw p (w+1) rest h1 out' rest' h2) :
    MapRun s g aw p w stk h (out ++ out') rest' h2 := by
  intro hu init used hsp hr x r7 z hx hz
  obtain ⟨y,r,hb⟩ := mapBodyRun hp hd b hu hsp hr x r7
  have hr' : Room α ((init ++ (used ++ out)) ++ rest).length := by
    simpa only [List.length_append,hl,Nat.add_assoc] using hr
  obtain ⟨y',r',d,hc⟩ := ih hu init (used ++ out) hsp hr'
    {y with r0 := Word (word_lsr v (dimindex α - 1))} r _ rfl he
  rw [BitVec.add_sub_cancel,List.append_assoc used out out'] at hc
  exact ⟨_,_,_,step (testSelf (x := z) (by simp [hx,get_var, set_var, set_store, atStack, bank, frame, heap, extra, FUPDATE_LIST, lookUpd])) hz hb hc⟩


theorem extraInit {x : Scratch α} {r7 r9 : word_loc α} (hf : Fit s g h x r7 (Word (offset α used.length)))
    (hs : s.stack = (init ++ used) ++ stk) (h9 : get_var 9 s = some r9) :
    extra (atStack s init used stk g h x r7) r9 = s := by
  unfold atStack
  rw [← hs]
  change extra (frame s g h x r7 (Word (offset α used.length))) r9 = s
  rw [fitFrame hf]
  simp only [extra,set_var,putSame (regVal h9)]

theorem mapsExec {x : Scratch α} {r7 : word_loc α} {z : word α}
    (f : Fit s g h x r7 (Word (offset α used.length))) (h9 : get_var 9 s = some (Word (w-1)))
    (hs : s.stack = (init ++ used) ++ stk) (hu : s.use_stack = true)
    (hp : s.stack_space = init.length) (hr : Room α s.stack.length) (hx : x.r0 = Word z)
    (hz : z ≠ n2w 0) (b : MapRun s g aw p w stk h out rest h1) :
    ∃ y r d, Run s (mapCode aw p) (extra (atStack s init (used ++ out) rest g h1 y r) d) := by
  rw [hs] at hr
  obtain ⟨y,r,d,he⟩ := b hu init used hp hr x r7 z hx hz
  rw [extraInit f hs h9] at he
  exact ⟨y,r,d,he⟩

end Aux.M20PartE
