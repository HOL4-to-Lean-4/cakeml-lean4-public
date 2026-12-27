import CakeML.Aux.M20PartF.Calls
noncomputable section
open Classical HOL stack_alloc stackSem stackProps stackLang
open wordSem (Word Loc word_loc)
open backend_common (metadata)
open sptree (lookup fromAList toAList)
namespace Aux.M20PartF
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
variable {α C F : Type} {e : Params α C} {s t : state α C F}
    {R : fmap Nat (word_loc α)} {p q : prog} {r : Option (result α)}

theorem ok_stack {xs : List (word_loc α)} (ho : OK e s) (h : xs.length = s.stack.length) :
    OK e {s with stack := xs} := by
  simpa only [OK,h] using ho

theorem ok_alloc {w : word α} (ho : OK e s) (ha : alloc w s = (r,t)) : OK e t := by
  unfold alloc at ha
  split at ha
  · cases ha; exact ho
  rename_i u hu
  have hv : OK e u := by
    have hlen := gc_len _ _ hu
    unfold gc at hu
    split at hu <;> try contradiction
    split at hu <;> try contradiction
    split at hu <;> try contradiction
    obtain ⟨st,hst,rfl⟩ := Option.map_eq_some_iff.mp hu
    exact ok_stack (s := s) (xs := s.stack.take s.stack_space ++ st) ho hlen
  split at ha
  · cases ha; exact hv
  split at ha <;> cases ha <;> first | exact hv | exact ok_empty hv

def resetCC (e : Params α C) (s : state α C F) :=
  {s with compile := e.cc, compile_oracle := PAIR_MAP I (PAIR_MAP (MAP prog_comp) I) ∘ s.compile_oracle}

theorem alloc_reset (e : Params α C) {w : word α} (ha : alloc w s = (r,t)) :
    alloc w (resetCC e s) = (r,resetCC e t) := by
  have hg (u : state α C F) : gc (resetCC e u) = (gc u).map (resetCC e) := by
    simp only [gc,resetCC]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    simp only [Option.map_map]
    rfl
  rw [alloc] at ha ⊢
  rw [show set_store AllocSize (Word w) (resetCC e s) = resetCC e (set_store AllocSize (Word w) s) from rfl,hg]
  cases hg' : gc (set_store AllocSize (Word w) s) <;> rw [hg'] at ha
  · cases ha; rfl
  simp only [Option.map_some,resetCC] at ha ⊢
  split at ha <;> try cases ha; rfl
  split at ha <;> cases ha <;> rfl

def AllocSim (e : Params α C) (F : Type) :=
  ∀ (s t : state α C F) (R : fmap Nat (word_loc α)) (w : word α) (r : Option (result α)) (n m : Nat),
    OK e s → FLOOKUP R 1 = some (Word w) → alloc w s = (r,t) → r ≠ some .Error →
    Post e (.Call (some (.Skip,0,n,m)) (.inl gc_stub_location) none) s R r t

theorem sim_alloc (ha : AllocSim e F) (n m : Nat) :
    Sim e (.Alloc 1) (.Call (some (.Skip,0,n,m)) (.inl gc_stub_location) none) s := by
  intro r t R h hr he hn
  rw [evaluate,if_neg (not_not.mpr h.2.2.2.1)] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i w hw
  exact ha _ _ _ w _ _ _ h (grow_var hr hw) he hn

theorem sim_get (i : Nat) (j : store_name) : Sim e (.Get i j) (.Get i j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i x hx
  cases he
  refine post_zero (by exact h) (by exact (upd hr i x)) ?_
  simp [evaluate,transState,hx,set_var]

theorem sim_set (i : Nat) (j : store_name) : Sim e (.Set j i) (.Set j i) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i x hx
  cases he
  refine post_zero (by exact h) (by exact hr) ?_
  rw [evaluate,if_neg (not_not.mpr (show (transState e s R).use_store = true from rfl)),extend_read e hr hx]
  rfl

theorem exp_read {x v} (e : Params α C) (hr : SUBMAP s.regs R) (hx : word_exp s x = some v) :
    word_exp (transState e s R) x = some v := by
  have hv := grow_exp hr hx
  have eq (a b : state α C F) (hr : a.regs = b.regs) (hs : a.store = b.store)
      (hm : a.memory = b.memory) (hd : a.mdomain = b.mdomain) (x : wordLang.exp) :
      word_exp a x = word_exp b x := by
    induction x using wordLang.exp.rec (motive_2 := fun xs => xs.map (word_exp a) = xs.map (word_exp b)) <;>
      simp_all only [word_exp,get_var,mem_load,List.map_cons,List.map_nil]
  rw [eq (transState e s R) {s with regs := R} rfl rfl rfl rfl]
  exact hv

theorem sim_op (op : asm.binop) (i j : Nat) :
    Sim e (.OpCurrHeap op i j) (.OpCurrHeap op i j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i x hx
  cases he
  refine post_zero (by exact h) (by exact (upd hr i (Word x))) ?_
  rw [evaluate,if_neg (not_not.mpr (show (transState e s R).use_store = true from rfl)),exp_read e hr hx]
  rfl

theorem sim_location (i j k : Nat) : Sim e (.LocValue i j k) (.LocValue i j k) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hx
  cases he
  refine post_zero (by exact h) (by exact (upd hr i (Loc j k))) ?_
  rw [evaluate,if_pos (ok_loc h.1 hx)]
  rfl

theorem sim_skip : Sim e (.Skip) (.Skip) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  cases he
  refine post_zero (by exact h) (by exact hr) ?_
  rw [evaluate]

theorem sim_break (j : Nat) : Sim e (.Break j) (.Break j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  cases he
  refine post_zero (by exact h) (by exact hr) ?_
  rw [evaluate]

theorem sim_continue (j : Nat) : Sim e (.Continue j) (.Continue j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  cases he
  refine post_zero (by exact h) (by exact hr) ?_
  rw [evaluate]

theorem sim_halt (j : Nat) : Sim e (.Halt j) (.Halt j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hx
  cases he
  refine post_zero (by exact ok_empty h) (by exact empty_sub FEMPTY) ?_
  rw [evaluate,extend_read e hr hx]
  rfl

theorem sim_raise (j : Nat) : Sim e (.Raise j) (.Raise j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hx
  cases he
  refine post_zero (by exact h) (by exact hr) ?_
  rw [evaluate,extend_read e hr hx]

theorem sim_return (j : Nat) : Sim e (.Return j) (.Return j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hx
  cases he
  refine post_zero (by exact h) (by exact hr) ?_
  rw [evaluate,extend_read e hr hx]

theorem sim_tick : Sim e (.Tick) (.Tick) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  split at he <;> rename_i hc <;> cases he
  · refine post_zero (by exact ok_empty h) (by exact empty_sub FEMPTY) ?_
    rw [evaluate,if_pos (show (transState e s R).clock = 0 from hc)]; rfl
  · refine post_zero (by exact h) (by exact hr) ?_
    rw [evaluate,if_neg (show (transState e s R).clock ≠ 0 from hc)]; rfl

theorem sim_stackalloc (j : Nat) : Sim e (.StackAlloc j) (.StackAlloc j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  split at he <;> rename_i hc <;> cases he
  · refine post_zero (by exact ok_empty h) (by exact empty_sub FEMPTY) ?_
    simp [evaluate,transState,hc,empty_env]
  · refine post_zero (by exact h) (by exact hr) ?_
    simp [evaluate,transState,hc]

theorem sim_stackfree (j : Nat) : Sim e (.StackFree j) (.StackFree j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hc
  cases he
  refine post_zero (by exact h) (by exact hr) ?_
  simp [evaluate,transState,hc]

theorem sim_stackgetsize (j : Nat) : Sim e (.StackGetSize j) (.StackGetSize j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  cases he
  refine post_zero (by exact h) (by exact upd hr j (Word (n2w s.stack_space))) ?_
  simp [evaluate,transState,set_var]

theorem sim_stackload (j k : Nat) : Sim e (.StackLoad j k) (.StackLoad j k) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hc
  cases he
  refine post_zero (by exact h) (by exact upd hr j (EL (s.stack_space+k) s.stack)) ?_
  simp [evaluate,transState,set_var,hc]

theorem sim_stacksetsize (j : Nat) : Sim e (.StackSetSize j) (.StackSetSize j) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i x hx
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hc
  cases he
  refine post_zero (by exact h) (by exact upd hr j (Word (x <<< backend_common.word_shift (dimindex α)))) ?_
  rw [evaluate]
  have hv := extend_read e hr hx
  simp [transState] at hv
  simp at hc
  simp [transState,hv,hc,set_var]

theorem sim_stackloadany (j k : Nat) : Sim e (.StackLoadAny j k) (.StackLoadAny j k) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i x hx
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hc
  cases he
  refine post_zero (by exact h) (by exact upd hr j (EL (s.stack_space + w2n (x >>> backend_common.word_shift (dimindex α))) s.stack)) ?_
  rw [evaluate]
  have hv := extend_read e hr hx
  simp [transState] at hv
  simp at hc
  simp [transState,hv,hc,set_var]

theorem sim_bitmapload (j k : Nat) : Sim e (.BitmapLoad j k) (.BitmapLoad j k) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hjk
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i x hx
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hc
  cases he
  refine post_zero (by exact h) (by exact upd hr j (Word (EL (w2n x) s.bitmaps))) ?_
  rw [evaluate]
  have hv := extend_read e hr hx
  simp [transState] at hv
  simp at hc
  simp [transState,hv,hc,hjk,set_var]

theorem sim_stackstore (j k : Nat) : Sim e (.StackStore j k) (.StackStore j k) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hc
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i x hx
  cases he
  refine post_zero (by exact ok_stack h (List.length_set ..)) (by exact hr) ?_
  have hv := extend_read e hr hx
  simp [transState] at hv
  simp [evaluate,transState,hc,hv]

theorem sim_stackstoreany (j k : Nat) : Sim e (.StackStoreAny j k) (.StackStoreAny j k) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  have hu := h.2.2.2.2.1
  first | rw [if_neg (not_not.mpr hu)] at he | simp only [hu,not_true_eq_false,false_or] at he
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i x y hx hy
  try dsimp only at he
  split at he <;> try cases he; contradiction
  rename_i hc
  cases he
  refine post_zero (by exact ok_stack h (List.length_set ..)) (by exact hr) ?_
  have hv := extend_read e hr hx
  have hw := extend_read e hr hy
  simp [transState] at hv hw
  simp at hc
  simp [evaluate,transState,hc,hv,hw]



theorem res_regs (h : SUBMAP s.regs R) :
    SUBMAP (restrict_regs s.regs s.ffi_save_regs) (restrict_regs R s.ffi_save_regs) := by
  intro j
  specialize h j
  simp only [FDOM,FAPPLY,restrict_regs,DRESTRICT] at *
  split <;> simp_all

theorem sim_ffi (idx : mlstring.mlstring) (a b c d f : Nat) :
    Sim e (.FFI idx a b c d f) (.FFI idx a b c d f) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  split at he <;> try cases he; contradiction
  rename_i hb ha hd hc
  have hh : ∀ u : state α C F, u = transState e s R →
      get_var b u = get_var b s ∧ get_var a u = get_var a s ∧
      get_var d u = get_var d s ∧ get_var c u = get_var c s := by
    rintro _ rfl
    exact ⟨(extend_read e hr hb).trans hb.symm,(extend_read e hr ha).trans ha.symm,
      (extend_read e hr hd).trans hd.symm,(extend_read e hr hc).trans hc.symm⟩
  obtain ⟨b',a',d',c'⟩ := hh _ rfl
  split at he <;> try cases he; contradiction
  rename_i h₁ h₂
  split at he <;> rename_i hffi <;> cases he
  · refine post_zero (by exact h) (by exact hr) ?_
    rw [evaluate,b',a',d',c',hb,ha,hd,hc]
    simp only [transState,h₁,h₂,hffi]
  · refine post_zero (by exact h) (by exact res_regs hr) ?_
    rw [evaluate,b',a',d',c',hb,ha,hd,hc]
    simp only [transState,h₁,h₂,hffi]

theorem sim_sh (op : asm.memop) (j k : Nat) (off : Int) :
    Sim e (.ShMemOp op j (.Addr k off)) (.ShMemOp op j (.Addr k off)) s := by
  intro r t R h hr he hn
  rw [evaluate] at he
  split at he <;> try cases he; contradiction
  rename_i a ha
  split at he
  · rename_i hz
    cases he
    refine post_zero (by exact ok_empty h) (by exact empty_sub FEMPTY) ?_
    rw [evaluate,exp_read e hr ha]
    simp [transState,hz,empty_env]
  rename_i hz
  have step : ∀ T : fmap Nat (word_loc α),
      OK e t → SUBMAP t.regs T →
      sh_mem_op op j a (dec_clock (transState e s R)) = (r,transState e t T) →
      Post e (.ShMemOp op j (.Addr k off)) s R r t := by
    intro T ht hT hsh
    apply post_zero ht hT
    rw [evaluate,exp_read e hr ha]
    simp only [if_neg (show (transState e s R).clock ≠ 0 from hz),hsh]
  cases op <;> simp only [sh_mem_op,sh_mem_load,sh_mem_load_byte,sh_mem_load16,sh_mem_load32,
    sh_mem_store,sh_mem_store_byte,sh_mem_store16,sh_mem_store32,dec_clock,get_var] at he step
  all_goals
    try
      split at he <;> try cases he; contradiction
      rename_i w hw
      have hw' : FLOOKUP (transState e s R).regs j = some (Word w) :=
        extend_read e hr (j := j) hw
      simp only [hw'] at step
    split at he <;> try cases he; contradiction
    rename_i hd
    split at he <;> rename_i hf <;> cases he
    all_goals
      first | refine step _ h hr ?_ | refine step _ h (upd hr _ _) ?_
      simp only [transState,hd,↓reduceIte,hf]

theorem sim_buffer (j k : Nat) : Sim e (.DataBufferWrite j k) (.DataBufferWrite j k) s := by
  intro r t R h hr he hn
  rw [evaluate,if_neg (not_not.mpr h.2.2.2.2.1)] at he
  split at he <;> try cases he; contradiction
  rename_i x y hx hy
  split at he <;> try cases he; contradiction
  rename_i db hb
  cases he
  have ho : OK e {s with data_buffer := db} := by
    unfold wordSem.buffer_write at hb
    split at hb <;> try contradiction
    rename_i hc
    cases hb
    obtain ⟨c,o,g,u,v,f,w,b,l⟩ := h
    refine ⟨c,o,g,u,v,f,w,?_,l⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  apply post_zero ho hr
  rw [evaluate,if_neg (not_not.mpr (show (transState e s R).use_stack = true from rfl)),
    extend_read e hr hx,extend_read e hr hy]
  simp only [transState,hb]

end Aux.M20PartF
