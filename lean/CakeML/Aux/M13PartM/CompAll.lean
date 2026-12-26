/-
  `comp_correct`: all cases together.
-/
import CakeML.Aux.M13PartM.CompCallRet

open HOL wordLang word_to_stack stackLang stackSem wordSem asm backend_common
open Classical
noncomputable section
namespace Aux.M13PartM

section
variable {α C F : Type}
variable {ac : asm_config}

theorem CC_all (hy : Hyps α C F) (v : wordLang.prog) (s : wordSem.state α (Nat × C) F) : CC ac v s := by
  induction v, s using Aux.M12PartC.ev_ind with
  | leaf p s h =>
    cases p with
    | MustTerminate | Call | Seq | If | Loop | Tick | LocValue | Install | PtrEq => exact h.elim
    | Skip => exact CC_Skip
    | Alloc a b => exact CC_Alloc hy a b
    | StoreConsts a b c d ws => exact CC_StoreConsts a b c d ws
    | Move a b => exact CC_Move a b
    | Inst i => exact CC_Inst i
    | Assign a b => exact CC_Assign a b
    | Get a b => exact CC_Get a b
    | Set a b => exact CC_Set a b
    | OpCurrHeap a b c => exact CC_OpCurrHeap a b c
    | Store a b => exact CC_Store b a
    | Return a b => exact CC_Return a b
    | Raise a => exact CC_Raise a
    | Break a => exact CC_Break a
    | Continue a => exact CC_Continue a
    | DataBufferWrite a b => exact CC_DataBufferWrite a b
    | FFI i a b c d ns => exact CC_FFI i a b c d ns
    | ShareInst a b c => exact CC_ShareInst a b c
  | tick s => exact CC_Tick
  | locv r l s => exact CC_LocValue r l
  | install a b c d e n s => exact CC_Install a b c d e n
  | ptreq a b c d e s => exact CC_PtrEq a b c d e
  | mt p s _ => exact CC_MT p
  | seq p q s hp hq => exact CC_Seq hp hq
  | ite c r ri p q s hp hq => exact CC_If hp hq
  | loop names body exits s hb hl => exact CC_Loop hb (hl _)
  | call ret dest args h s ih =>
    rcases ret with _ | ⟨vs, live, rc, l1, l2⟩
    · exact CC_Call_tail dest args h ih
    · rcases h with _ | ⟨v0, hc0, h1, h2⟩
      · exact CC_Call_none hy vs live rc l1 l2 dest args ih
      · exact CC_Call_some hy vs live rc l1 l2 dest args v0 hc0 h1 h2 ih

theorem halt2_ne (hg : misc.good_dimindex α) (res : Option (wordSem.result α)) :
    OPTION_MAP compile_result res ≠ some (.Halt (.Word 2)) := by
  rcases res with _ | r
  · intro h; cases h
  · cases r with
    | NotEnoughSpace =>
      intro h
      have h : (some (.Halt (.Word 1)) : Option (stackSem.result α)) = some (.Halt (.Word 2)) := h
      have h1 : (1 : HOL.word α) = 2 := by
        injection h with h; injection h with h; injection h
      have h2 := congrArg BitVec.toNat h1
      rw [show (1 : HOL.word α).toNat = 1 % 2^(dimindex α) from BitVec.toNat_ofNat _ _,
        show (2 : HOL.word α).toNat = 2 % 2^(dimindex α) from BitVec.toNat_ofNat _ _] at h2
      rcases hg with e | e <;> rw [e] at h2 <;> exact absurd h2 (by decide)
    | _ => intro h; cases h

theorem comp_correct (hy : Hyps α C F) : ∀ v (v1 : wordSem.state α (Nat × C) F) k f f' res s1 t bs n bs' n' sprog lens,
    wordSem.evaluate (v,v1) = (res,s1) ∧ res ≠ some .Error ∧ state_rel ac k f f' v1 t lens 0 ∧
      wordConvs.post_alloc_conventions (dimindex α) k v ∧ wordConvs.flat_exp_conventions v ∧
      comp ac false v (bs,n) (k,f,f') = (sprog,bs',n') ∧ (misc.append bs).length ≤ n ∧
      n - (misc.append bs).length ≤ t.bitmaps.length ∧
      isPREFIX (MAP n2w (misc.append bs')) (DROP (n - (misc.append bs).length) t.bitmaps) ∧
      SUBSET (stackSem.get_labels sprog) (stackSem.loc_check (α := metadata) t.code) ∧
      wordLang.max_var (dimindex α) v < 2*f'+2*k →
    ∃ ck t1 res1, stackSem.evaluate (sprog,{t with clock := t.clock+ck}) = (res1,t1) ∧
      (if OPTION_MAP compile_result res ≠ res1 then
        res1 = some (.Halt (.Word 2)) ∧ isPREFIX t1.ffi.io_events s1.ffi.io_events ∧
          s1.stack_max.getD (s1.stack_limit+1) > s1.stack_limit
       else match res with
        | none => state_rel ac k f f' s1 t1 lens 0
        | some (.Result _ ys) => state_rel ac k 0 0 s1 t1 lens (ys.length-(k-1)) ∧
            ∀ i, i < ys.length → if i+1 < k then HOL.FLOOKUP t1.regs (i+1) = some (EL i ys)
              else misc.LLOOKUP (DROP t1.stack_space t1.stack) (ys.length-(i+1)) = some (EL i ys)
        | some (.Exception _ y) => ∃ l0 l, state_rel ac k 0 0 (push_locals l0 l s1) t1 (LASTN (v1.handler+1) lens) 0 ∧
            s1.locals = sptree.union (sptree.fromAList l) (sptree.fromAList l0) ∧ HOL.FLOOKUP t1.regs 1 = some y
        | some (.Break _) => state_rel ac k f f' s1 t1 lens 0
        | some (.Continue _) => state_rel ac k f f' s1 t1 lens 0
        | some .TimeOut | some .NotEnoughSpace | some (.FinalFFI _) | some .Error => s1.ffi = t1.ffi ∧ s1.clock = t1.clock) := by
  intro v v1 k f f' res s1 t bs n bs' n' sprog lens ⟨he, hr, h, hp, hf, hc, b1, b2, b3, hl, hm⟩
  have h := srel_iff.1 h
  obtain ⟨ck, t1, res1, e1, g⟩ := CC_all hy v v1 k f f' res s1 t (bs,n) (bs',n') sprog lens he hr h hp hf hc ⟨b1, b2, b3⟩ hl hm
  refine ⟨ck, t1, res1, e1, ?_⟩
  rcases g with g | ⟨rfl, g⟩
  · rw [if_pos (by rw [g.1]; exact halt2_ne h.good res)]
    exact g
  · rw [if_neg (fun h => h rfl)]
    rcases res with _ | r
    · exact srel_iff.2 g
    · cases r with
      | Result _ ys => exact ⟨srel_iff.2 g.1, g.2⟩
      | Exception _ y =>
        obtain ⟨l0, l, g1, g2⟩ := g
        exact ⟨l0, l, srel_iff.2 g1, g2⟩
      | Break _ => exact srel_iff.2 g
      | Continue _ => exact srel_iff.2 g
      | _ => exact g

end
end Aux.M13PartM
