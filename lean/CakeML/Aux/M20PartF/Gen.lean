import CakeML.Aux.M20PartF.Box
import CakeML.Aux.M20PartF.NoGC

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

def afterGC (s : state α β γ) : Option (result α) × state α β γ :=
  match FLOOKUP s.store AllocSize with
  | none => (some result.Error,s)
  | some x => match has_space x s.store with
    | none => (some result.Error,s)
    | some true => (none,s)
    | some false => (some (result.Halt (Word 1)),empty_env s)

def Goal (p : prog) (s : state α β γ) (ret : word_loc α) (u : state α β γ) :=
  ∀ (r : Option (result α)) (t : state α β γ), afterGC u = (r,t) → r ≠ some .Error →
    ∃ ck R, evaluate (p,{s with clock := s.clock + ck}) = (r,{t with regs := R}) ∧
      (r ≠ none → r = some (.Halt (Word (n2w 1)))) ∧ SUBMAP t.regs R ∧
        (r = none → FLOOKUP R 0 = some ret)

theorem lift_goal {p q : prog} {s v t : state α β γ} {ret : word_loc α}
    (hp : Run p s v) (hq : Goal q v ret t) : Goal (.Seq p q) s ret t := by
  intro r u ha hn
  obtain ⟨hv,d,hd⟩ := hp
  obtain ⟨f,R,hf,hrest⟩ := hq r u ha hn
  refine ⟨d+f,R,?_,hrest⟩
  have he := evaluate_add_clock _ _ _ _ f hd (by simp)
  simp only [Nat.add_assoc] at he
  rw [evaluate,fix_clock_evaluate,he]
  exact hf

theorem eval_seq (p q : prog) (s : state α β γ) :
    evaluate (.Seq p q,s) =
      if (evaluate (p,s)).1 = none then evaluate (q,(evaluate (p,s)).2) else evaluate (p,s) := by
  rw [evaluate,fix_clock_evaluate]

theorem eval_append (xs ys : List prog) (hy : ys ≠ []) (s : state α β γ) :
    evaluate (list_Seq (xs ++ ys),s) = evaluate (.Seq (list_Seq xs) (list_Seq ys),s) := by
  induction xs generalizing s with
  | nil => simp only [list_Seq,List.nil_append,eval_seq,evaluate,↓reduceIte]
  | cons x xs ih =>
    cases xs with
    | nil => cases ys <;> simp_all [list_Seq]
    | cons y zs =>
      simp only [List.cons_append,list_Seq,eval_seq]
      split <;> simp_all only [↓reduceIte,List.cons_append,eval_seq]

theorem lift_list {xs ys : List prog} {s v t : state α β γ} {ret : word_loc α}
    (hp : Run (list_Seq xs) s v) (hq : Goal (list_Seq ys) v ret t) (hy : ys ≠ []) :
    Goal (list_Seq (xs ++ ys)) s ret t := by
  intro r u ha hn
  obtain ⟨d,R,he,hrest⟩ := lift_goal hp hq r u ha hn
  exact ⟨d,R,by rw [eval_append xs ys hy]; exact he,hrest⟩

theorem one_list {p : prog} {ys : List prog} {s v t : state α β γ} {ret : word_loc α}
    (hp : Run p s v) (hq : Goal (list_Seq ys) v ret t) (hy : ys ≠ []) :
    Goal (list_Seq (p::ys)) s ret t :=
  lift_list (xs := [p]) hp hq hy

structure Base (α β γ : Type) where
  s : state α β γ
  ret : word_loc α
  w : word α
  aw : arch_width
  c : config
  gens : List Nat
  cur : word α
  other : word α
  len : word α
  trig : word α
  endh : word α
  gs : word α
  glob : word α
  init : List (word_loc α)
  stack : List (word_loc α)
  h0 : FLOOKUP s.regs 0 = some ret
  h1 : FLOOKUP s.regs 1 = some (Word w)
  hc : FLOOKUP s.store CurrHeap = some (Word cur)
  ho : FLOOKUP s.store OtherHeap = some (Word other)
  hl : FLOOKUP s.store HeapLength = some (Word len)
  ht : FLOOKUP s.store TriggerGC = some (Word trig)
  he : FLOOKUP s.store EndOfHeap = some (Word endh)
  hg : FLOOKUP s.store GenStart = some (Word gs)
  hw : FLOOKUP s.store Globals = some (Word glob)
  hs : s.use_store = true
  hu : s.use_stack = true
  ha : arch_width_bits aw = dimindex α
  hk : c.gc_kind = .Generational gens
  hd : misc.good_dimindex α
  hn : c.len_size ≠ 0
  hn' : c.len_size + 2 < dimindex α
  hsh : shift_length c < dimindex α
  hb : s.bitmaps.length < dimword α - 1
  hlen : dimindex α / 8 * s.stack.length < dimword α
  hstack : s.stack = init ++ stack
  hspace : s.stack_space = init.length
  hne : stack ≠ []

variable (b : Base α β γ)

theorem bits_gt (b : Base α β γ) : 2 < dimindex α := by have := b.hn'; omega
theorem shift_lt (b : Base α β γ) : word_shift (dimindex α) < dimindex α := by
  rw [← b.ha]; cases b.aw <;> decide

theorem shift_mul (b : Base α β γ) (x : word α) :
    word_lsl x (word_shift (dimindex α)) = word_mul x bytes_in_word := by
  have h : dimindex α / 8 = 2 ^ word_shift (dimindex α) := by rw [← b.ha]; cases b.aw <;> rfl
  rw [bytes_in_word,h]
  apply BitVec.eq_of_toNat_eq
  simp [word_lsl,word_mul,n2w,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.mul_mod_mod]

theorem shift_arch (b : Base α β γ) : arch_shift b.aw = word_shift (dimindex α) := by
  rw [← b.ha]; cases b.aw <;> rfl

theorem store_word {r : fmap store_name (word_loc α)} {k : store_name} (hd : FDOM r k)
    (hw : wordSem.isWord (FAPPLY r k)) :
    FLOOKUP r k = some (Word (wordSem.theWord (FAPPLY r k))) := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hd
  cases x <;> simp [FAPPLY,hx,FLOOKUP,wordSem.isWord,wordSem.theWord] at hw ⊢

theorem word_move {c : config} {w i p ib pb old : word α} {m dm v i' p' ib' pb' m'}
    (h : word_gen_gc_move c (Word w,i,p,ib,pb,old,m,dm) = (v,i',p',ib',pb',m',True)) :
    ∃ x, v = Word x := by
  simp only [word_gen_gc_move] at h
  repeat' split at h
  all_goals exact ⟨_,(congrArg Prod.fst h).symm⟩

theorem word_move_young {c : config} {w i p old : word α} {m dm gs rs v i' p' m'}
    (h : word_gen_gc_partial_move c (Word w,i,p,old,m,dm,gs,rs) = (v,i',p',m',True)) :
    ∃ x, v = Word x := by
  simp only [word_gen_gc_partial_move] at h
  repeat' split at h
  all_goals exact ⟨_,(congrArg Prod.fst h).symm⟩

def startMap (b : Base α β γ) := FUPDATE b.s.store (AllocSize,Word b.w)

theorem base_has (b : Base α β γ) : b.s.stack_space < b.s.stack.length := by
  rw [b.hstack,b.hspace,List.length_append]
  have := List.length_pos_iff.mpr b.hne
  omega

theorem base_read (b : Base α β γ) : EL b.s.stack_space b.s.stack = HD b.stack := by
  rw [b.hstack,b.hspace]
  generalize b.init = xs
  induction xs with
  | nil => cases b.stack <;> rfl
  | cons h t ih => exact ih

set_option linter.unusedVariables false
def f1 (b : Base α β γ) : List prog :=
  [Set AllocSize 1, Set NextFree 0, const_inst 1 0, move 2 1, Get 3 OtherHeap,
    Get 4 HeapLength, add_inst 4 3, Set (Temp 0) 4, Set (Temp 1) 4, Set (Temp 2) 4,
    Set (Temp 4) 4, Set (Temp 5) 4, Set (Temp 6) 4,
    Get 4 HeapLength, right_shift_inst 4 (arch_shift b.aw), Set (Temp 3) 4,
    move 4 1, Get 5 Globals, move 6 1, move 8 1]

def f2 (b : Base α β γ) : List prog :=
  [Set Globals 5, move 7 5, Get 9 OtherHeap, right_shift_inst 7 (shift_length b.c),
    left_shift_inst 7 (arch_shift b.aw), add_inst 7 9, Set GlobReal 7, const_inst 7 0,
    StackLoadAny 9 8, move 8 7]

def f3 (b : Base α β γ) : List prog :=
  [Get 2 (Temp 2), Get 8 OtherHeap, move 7 3, sub_inst 7 8,
    Get 1 (Temp 6), move 6 2, sub_inst 6 1, or_inst 7 6]

def f4 (b : Base α β γ) : List prog :=
  [Get 0 CurrHeap, Get 1 OtherHeap, Get 2 (Temp 2), Set CurrHeap 1, Set OtherHeap 0,
    Get 0 NextFree, Set NextFree 3, Set EndOfHeap 2, move 8 3, sub_inst 8 1, Set GenStart 8]

def f5 (b : Base α β γ) : List prog :=
  [const_inst 1 0, Set (Temp 0) 1, Set (Temp 1) 1, Set (Temp 2) 1, Set (Temp 3) 1,
    Set (Temp 4) 1, Set (Temp 5) 1, Set (Temp 6) 1,
    Get 1 AllocSize, Get 2 TriggerGC, sub_inst 2 3]

def y1 (b : Base α β γ) : List prog :=
  [Set AllocSize 1, Set NextFree 0, Get 4 GenStart, Get 5 EndOfHeap, Get 2 CurrHeap,
    Set (Temp 0) 4, sub_inst 5 2, Set (Temp 1) 5, Get 7 HeapLength, Get 5 Globals, Get 3 OtherHeap,
    right_shift_inst 4 (arch_shift b.aw), move 6 3]

def y2 (b : Base α β γ) : List prog :=
  [Set Globals 5, move 8 5, right_shift_inst 8 (shift_length b.c), left_shift_inst 8 (arch_shift b.aw),
    Get 9 CurrHeap, add_inst 8 9, Set GlobReal 8, const_inst 8 0, StackLoadAny 9 8]

def y3 (b : Base α β γ) : List prog :=
  [Get 8 CurrHeap, Get 9 HeapLength, add_inst 9 8, Get 8 EndOfHeap]

def y4 (b : Base α β γ) : List prog :=
  [Get 2 OtherHeap, move 0 3, sub_inst 0 2, right_shift_inst 0 (arch_shift b.aw),
    Get 3 GenStart, Get 1 CurrHeap, add_inst 3 1]

def y5 (b : Base α β γ) : List prog :=
  [Get 0 NextFree, Set NextFree 3, Get 8 EndOfHeap, Get 2 TriggerGC]

def y6 (b : Base α β γ) : List prog :=
  [const_inst 1 0, Set (Temp 0) 1, Set (Temp 1) 1, Get 1 AllocSize, sub_inst 8 3,
    Get 7 CurrHeap, sub_inst 3 7, Set GenStart 3]

def testSpace := If asm.Lower 2 (.Reg 1) (Seq (const_inst 1 1) (Halt 1)) Skip

def full (b : Base α β γ) := f1 b ++ word_gen_gc_move_code b.aw b.c ::
  (f2 b ++ word_gen_gc_move_roots_bitmaps_code b.aw b.c ::
    (f3 b ++ word_gen_gc_move_loop_code b.aw b.c ::
      (f4 b ++ SetNewTrigger b.aw 2 3 b.gens :: (f5 b ++ [testSpace]))))

def young (b : Base α β γ) := y1 b ++ word_gen_gc_partial_move_code b.aw b.c ::
  (y2 b ++ word_gen_gc_partial_move_roots_bitmaps_code b.aw b.c ::
    (y3 b ++ word_gen_gc_partial_move_ref_list_code b.aw b.c ::
      Get 8 OtherHeap :: word_gen_gc_partial_move_data_code b.aw b.c ::
        (y4 b ++ memcpy_code b.aw :: (y5 b ++ SetNewTrigger b.aw 8 3 b.gens :: y6 b))))

def prep (b : Base α β γ) :=
  {b.s with regs := FUPDATE_LIST b.s.regs [(8,Word b.trig),(7,Word b.endh),(7,Word (b.endh-b.trig))]}

theorem select_gc {t : state α β γ}
    (work : Goal (list_Seq (if b.gens ≠ [] ∧ word_ls b.w (b.endh-b.trig) then young b else full b))
      (prep b) b.ret t) :
    Goal (word_gc_code b.aw b.c) b.s b.ret t := by
  rw [word_gc_code,b.hk]
  change Goal (word_gc_partial_or_full b.gens (young b) (full b)) b.s b.ret t
  have hp : Run (list_Seq [Get 8 TriggerGC,Get 7 EndOfHeap,sub_inst 7 8]) b.s (prep b) := by
    refine ⟨rfl,0,?_⟩
    simp [prep,sub_inst,list_Seq,evaluate,inst,assign,word_exp,wordSem.word_op,wordSem.word_cmp,mem_load,
    fix_clock,get_var_imm,get_var,set_var,set_word,lookup_update,List.filterMap_cons,
      b.hs,b.ht,b.he,FUPDATE_LIST]
  cases hg : b.gens with
  | nil =>
    rw [word_gc_partial_or_full]
    exact lift_list hp (by simpa only [hg,ne_eq,not_true_eq_false,false_and,↓reduceIte] using work)
      (by simp [full,f1])
  | cons x xs =>
    change Goal (list_Seq ([Get 8 TriggerGC,Get 7 EndOfHeap,sub_inst 7 8] ++
      [If .NotLower 7 (.Reg 1) (list_Seq (young b)) (list_Seq (full b))])) _ _ _
    refine lift_list hp ?_ (by simp)
    intro r u ha hn
    obtain ⟨d,R,he,hr⟩ := work r u ha hn
    refine ⟨d,R,?_,hr⟩
    have h7 : get_var 7 {prep b with clock := (prep b).clock + d} = some (Word (b.endh-b.trig)) := by
      simp [get_var,prep,FUPDATE_LIST,lookup_update]
    have h1 : get_var_imm (.Reg 1) {prep b with clock := (prep b).clock + d} = some (Word b.w) := by
      simp [get_var_imm,get_var,prep,FUPDATE_LIST,lookup_update,b.h1]
    rw [list_Seq,evaluate,h7,h1]
    by_cases h : word_ls b.w (b.endh-b.trig)
    · have h' : ¬ word_lo (b.endh-b.trig) b.w := Nat.not_lt.mpr h
      rw [if_pos ⟨by simp [hg],h⟩] at he
      simpa only [wordSem.word_cmp,if_pos h'] using he
    · have h' : word_lo (b.endh-b.trig) b.w := Nat.lt_of_not_le h
      rw [if_neg (fun e => h e.2)] at he
      simpa only [wordSem.word_cmp,if_neg (not_not.mpr h')] using he


def rootRegs (r : fmap Nat (word_loc α)) (pa i : word α)
    (r0 r1 r2 r5 r6 r7 r8 r9 : word_loc α) :=
  FUPDATE_LIST r [(0,r0),(1,r1),(2,r2),(3,Word pa),(4,Word i),(5,r5),(6,r6),
    (7,r7),(8,r8),(9,r9)]

def moveRegs (r : fmap Nat (word_loc α)) (pa i : word α)
    (r0 r1 r2 r6 : word_loc α) (x : word α) :=
  FUPDATE_LIST r [(0,r0),(1,r1),(2,r2),(3,Word pa),(4,Word i),(5,Word x),(6,r6)]

structure InitRegs (s : state α β γ) (i pa glob : word α) : Prop where
  r0 : IN 0 (FDOM s.regs)
  r1 : IN 1 (FDOM s.regs)
  r2 : IN 2 (FDOM s.regs)
  r3 : get_var 3 s = some (Word pa)
  r4 : get_var 4 s = some (Word i)
  r5 : get_var 5 s = some (Word glob)
  r6 : IN 6 (FDOM s.regs)

structure RootsReady (b : Base α β γ) (v : state α β γ) (i pa : word α) : Prop where
  ready : Ready v (n2w 0) i pa
  r9 : get_var 9 v = some (HD b.stack)
  stack : v.stack = b.s.stack
  space : v.stack_space = b.s.stack_space
  bitmaps : v.bitmaps = b.s.bitmaps
  use : v.use_stack = true

def GlobalFull (b : Base α β γ) :=
  ∀ (g i p ib pb : word α) (m : word α → word_loc α),
    word_gen_gc_move b.c (Word b.glob,n2w 0,b.other,word_lsr b.len (word_shift (dimindex α)),
      b.other+b.len,b.cur,b.s.memory,b.s.mdomain) = (Word g,i,p,ib,pb,m,True) →
    ∀ v : state α β γ, Heap v b.cur (word_lsr b.len (word_shift (dimindex α))) (b.other+b.len)
      b.s.memory b.s.mdomain → InitRegs v (n2w 0) b.other b.glob →
    ∃ x0 x1 x2 x6 t0 t1, Run (word_gen_gc_move_code b.aw b.c) v
      {v with
        regs := moveRegs v.regs p i x0 x1 x2 x6 g, store := temps4 v.store t0 t1 (Word pb) (Word ib),
        memory := m}

def GlobalYoung (b : Base α β γ) :=
  ∀ (g i p : word α) (m : word α → word_loc α),
    word_gen_gc_partial_move b.c (Word b.glob,word_lsr b.gs (word_shift (dimindex α)),
      b.other,b.cur,b.s.memory,b.s.mdomain,b.gs,b.endh-b.cur) = (Word g,i,p,m,True) →
    ∀ v : state α β γ, Young v b.cur b.gs (b.endh-b.cur) b.s.memory b.s.mdomain →
      InitRegs v (word_lsr b.gs (word_shift (dimindex α))) b.other b.glob →
    ∃ x0 x1 x2 x6, Run (word_gen_gc_partial_move_code b.aw b.c) v
      {v with regs := moveRegs v.regs p i x0 x1 x2 x6 g, memory := m}

def RootsFull (b : Base α β γ) (i p ib pb i' p' ib' pb' : word α)
    (m m' : word α → word_loc α) (ws : List (word_loc α)) :=
  ∀ v : state α β γ, Heap v b.cur ib pb m b.s.mdomain → RootsReady b v i p →
    ∃ x0 x1 x2 x5 x6 x7 x8 t0 t1, Run (word_gen_gc_move_roots_bitmaps_code b.aw b.c) v
      {v with
        regs := rootRegs v.regs p' i' x0 x1 x2 x5 x6 x7 x8 (Word (n2w 0)),
        store := temps4 v.store t0 t1 (Word pb') (Word ib'),stack := b.init ++ ws,memory := m'}

def RootsYoung (b : Base α β γ) (i p i' p' : word α) (m m' : word α → word_loc α)
    (ws : List (word_loc α)) :=
  ∀ v : state α β γ, Young v b.cur b.gs (b.endh-b.cur) m b.s.mdomain → RootsReady b v i p →
    ∃ x0 x1 x2 x5 x6 x7 x8, Run (word_gen_gc_partial_move_roots_bitmaps_code b.aw b.c) v
      {v with
        regs := rootRegs v.regs p' i' x0 x1 x2 x5 x6 x7 x8 (Word (n2w 0)),
        stack := b.init ++ ws,memory := m'}

def LoopFull (b : Base α β γ) :=
  ∀ (i p ib pb i' p' ib' pb' : word α) (m m' : word α → word_loc α),
    word_gen_gc_move_loop b.c (w2n (word_lsr b.len (word_shift (dimindex α))))
      (b.other,i,p,ib,pb,b.other+b.len,b.cur,m,b.s.mdomain) = (i',p',ib',pb',m',True) →
    ∀ (v : state α β γ) (tt : word α), Heap v b.cur ib pb m b.s.mdomain → Ready v b.other i p →
    (tt = n2w 0) = (b.other+b.len = pb ∧ b.other = p) →
    FLOOKUP v.store (Temp (n2w 4)) = some (Word (b.other+b.len)) →
    IN (Temp (n2w 5)) (FDOM v.store) → IN (Temp (n2w 6)) (FDOM v.store) →
    get_var 1 v = some (Word (b.other+b.len)) → get_var 2 v = some (Word pb) → get_var 7 v = some (Word tt) →
    ∃ x0 x1 x2 x5 x6 x7 x8 t0 t1 t4 t5 t6, Run (word_gen_gc_move_loop_code b.aw b.c) v
      {v with
        regs := regs9 v.regs x0 x1 x2 (Word p') (Word i') x5 x6 x7 x8,
        store := temps7 v.store t0 t1 (Word pb') (Word ib') t4 t5 t6, memory := m'}

def RefsYoung (b : Base α β γ) :=
  ∀ (i p i' p' : word α) (m m' : word α → word_loc α),
    word_gen_gc_partial_move_ref_list (dimword α) b.c
      (b.endh,i,p,b.cur,m,b.s.mdomain,True,b.gs,b.endh-b.cur,b.cur+b.len) = (i',p',m',True) →
    ∀ v : state α β γ, Young v b.cur b.gs (b.endh-b.cur) m b.s.mdomain → Ready v b.endh i p →
    get_var 9 v = some (Word (b.cur+b.len)) →
    ∃ x0 x1 x2 x5 x6 x7 x8 x9, Run (word_gen_gc_partial_move_ref_list_code b.aw b.c) v
      {v with regs := rootRegs v.regs p' i' x0 x1 x2 x5 x6 x7 x8 x9, memory := m'}

def DataYoung (b : Base α β γ) :=
  ∀ (i p i' p' : word α) (m m' : word α → word_loc α),
    word_gen_gc_partial_move_data b.c (dimword α) (b.other,i,p,b.cur,m,b.s.mdomain,b.gs,b.endh-b.cur) = (i',p',m',True) →
    ∀ v : state α β γ, Young v b.cur b.gs (b.endh-b.cur) m b.s.mdomain → Ready v b.other i p →
    ∃ x0 x1 x2 x5 x6 x7, Run (word_gen_gc_partial_move_data_code b.aw b.c) v
      {v with regs := regs9 v.regs x0 x1 x2 (Word p') (Word i') x5 x6 x7 (Word p'), memory := m'}

def CopyYoung (b : Base α β γ) :=
  ∀ (p p' : word α) (m m' : word α → word_loc α),
    let w := word_lsr (p-b.other) (word_shift (dimindex α))
    memcpy w b.other (b.cur+b.gs) m b.s.mdomain = (p',m',True) →
    ∀ v : state α β γ, v.memory = m → v.mdomain = b.s.mdomain →
    get_var 0 v = some (Word w) → IN 1 (FDOM v.regs) → get_var 2 v = some (Word b.other) →
    get_var 3 v = some (Word (b.cur+b.gs)) →
    ∃ x1, Run (memcpy_code b.aw) v
      {v with
        regs := FUPDATE_LIST v.regs [(0,Word (n2w 0)),(1,x1),(2,Word (b.other+w*bytes_in_word)),(3,Word p')],
        memory := m'}

def Trigger (b : Base α β γ) (j : Nat) :=
  ∀ (v : state α β γ) (p endh : word α), v.use_store = true →
    get_var 3 v = some (Word p) → get_var j v = some (Word endh) →
    FLOOKUP v.store AllocSize = some (Word b.w) →
    ∃ r7 r1 r4, Run (SetNewTrigger b.aw j 3 b.gens) v
      {v with
        regs := FUPDATE (FUPDATE (FUPDATE v.regs (1,r1)) (7,r7)) (4,r4),
        store := FUPDATE v.store (TriggerGC,Word (p + new_trig (endh-p) b.w b.gens))}

structure Rules (b : Base α β γ) : Prop where
  first : GlobalFull b
  firstY : GlobalYoung b
  loop : LoopFull b
  refs : RefsYoung b
  data : DataYoung b
  copy : CopyYoung b
  trigger : Trigger b 2
  triggerY : Trigger b 8

end Aux.M20PartF
