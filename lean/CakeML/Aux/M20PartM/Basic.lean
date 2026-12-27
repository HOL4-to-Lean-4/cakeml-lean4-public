import CakeML.Compiler.Backend.Proofs.StackRawcallProof
import CakeML.Compiler.Backend.Proofs.StackAllocProof
import CakeML.Compiler.Backend.Proofs.StackNamesProof
import CakeML.Compiler.Backend.Proofs.StackRemoveProof
import CakeML.Compiler.Backend.Semantics.LabProps
import CakeML.Compiler.Backend.StackToLab

noncomputable section
namespace Aux.M20PartM
open Classical HOL stackProps stack_to_lab labProps
open labLang hiding prog
open misc (append app_list)
open stackLang (prog)
open backend_common (metadata)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem auxAppend {α : Type} (x : app_list α) (ys : List α) :
    misc.append_aux x ys = append x ++ ys := by
  induction x generalizing ys with
  | Nil | List => simp [append, misc.append_aux]
  | Append x y i j =>
    change misc.append_aux x (misc.append_aux y ys) =
      misc.append_aux x (misc.append_aux y []) ++ ys
    rw [i, j, i, List.append_assoc]
    rfl

theorem app {α : Type} (x y : app_list α) :
    append (.Append x y) = append x ++ append y := auxAppend x (append y)

theorem everyApp {α : Type} (f : α → Prop) (xs ys : List α) :
    EVERY f (xs ++ ys) ↔ EVERY f xs ∧ EVERY f ys := by
  induction xs <;> simp_all [EVERY, and_assoc]

theorem everyMem {α : Type} (f : α → Prop) (xs : List α) :
    EVERY f xs ↔ ∀ x ∈ xs, f x := by
  induction xs <;> simp_all [EVERY]

theorem lastLabel (xs : List line) (n k : Nat) :
    ¬ NULL (xs ++ [Label n k 0]) ∧ labSem.is_Label (LAST (xs ++ [Label n k 0])) := by
  induction xs with
  | nil => exact ⟨by simp [NULL], by simp [LAST, labSem.is_Label]⟩
  | cons x xs ih =>
    cases xs <;> exact ⟨by simp [NULL], ih.2⟩

theorem progInd {P : prog → Prop}
    (cSkip : P (.Skip))
    (cInst : ∀ x0, P (.Inst x0))
    (cGet : ∀ x0 x1, P (.Get x0 x1))
    (cSet : ∀ x0 x1, P (.Set x0 x1))
    (cOpCurrHeap : ∀ x0 x1 x2, P (.OpCurrHeap x0 x1 x2))
    (Tail : ∀ d, P (.Call none d none))
    (TailH : ∀ d q i j, P q → P (.Call none d (some (q,i,j))))
    (Ret : ∀ p r i j d, P p → P (.Call (some (p,r,i,j)) d none))
    (Handle : ∀ p r i j d q k l, P p → P q → P (.Call (some (p,r,i,j)) d (some (q,k,l))))
    (cSeq : ∀ x0 x1, P x0 → P x1 → P (.Seq x0 x1))
    (cIf : ∀ x0 x1 x2 x3 x4, P x3 → P x4 → P (.If x0 x1 x2 x3 x4))
    (cLoop : ∀ x0, P x0 → P (.Loop x0))
    (cJumpLower : ∀ x0 x1 x2, P (.JumpLower x0 x1 x2))
    (cAlloc : ∀ x0, P (.Alloc x0))
    (cStoreConsts : ∀ x0 x1 x2, P (.StoreConsts x0 x1 x2))
    (cRaise : ∀ x0, P (.Raise x0))
    (cReturn : ∀ x0, P (.Return x0))
    (cBreak : ∀ x0, P (.Break x0))
    (cContinue : ∀ x0, P (.Continue x0))
    (cFFI : ∀ x0 x1 x2 x3 x4 x5, P (.FFI x0 x1 x2 x3 x4 x5))
    (cTick : P (.Tick))
    (cLocValue : ∀ x0 x1 x2, P (.LocValue x0 x1 x2))
    (cInstall : ∀ x0 x1 x2 x3 x4 x5, P (.Install x0 x1 x2 x3 x4 x5))
    (cShMemOp : ∀ x0 x1 x2, P (.ShMemOp x0 x1 x2))
    (cDataBufferWrite : ∀ x0 x1, P (.DataBufferWrite x0 x1))
    (cRawCall : ∀ x0, P (.RawCall x0))
    (cStackAlloc : ∀ x0, P (.StackAlloc x0))
    (cStackFree : ∀ x0, P (.StackFree x0))
    (cStackStore : ∀ x0 x1, P (.StackStore x0 x1))
    (cStackStoreAny : ∀ x0 x1, P (.StackStoreAny x0 x1))
    (cStackLoad : ∀ x0 x1, P (.StackLoad x0 x1))
    (cStackLoadAny : ∀ x0 x1, P (.StackLoadAny x0 x1))
    (cStackGetSize : ∀ x0, P (.StackGetSize x0))
    (cStackSetSize : ∀ x0, P (.StackSetSize x0))
    (cBitmapLoad : ∀ x0 x1, P (.BitmapLoad x0 x1))
    (cHalt : ∀ x0, P (.Halt x0))
    (p : prog) : P p := by
  induction p using (_root_.measure stackLang.prog_size).wf.induction with
  | h p ih =>
    cases p with
    | Skip  => apply cSkip
    | Inst x0 => apply cInst
    | Get x0 x1 => apply cGet
    | Set x0 x1 => apply cSet
    | OpCurrHeap x0 x1 x2 => apply cOpCurrHeap
    | Call ret d h =>
      rcases ret with _ | ⟨p,r,i,j⟩
      · rcases h with _ | ⟨q,i,j⟩
        · apply Tail
        · apply TailH
          apply ih
          change stackLang.prog_size _ < stackLang.prog_size _
          simp [stackLang.prog_size]
          omega
      rcases h with _ | ⟨q,k,l⟩
      · apply Ret
        apply ih <;> change stackLang.prog_size _ < stackLang.prog_size _
        simp [stackLang.prog_size]
        omega
      · apply Handle <;> apply ih <;> change stackLang.prog_size _ < stackLang.prog_size _ <;> simp [stackLang.prog_size] <;> omega
    | Seq x0 x1 => apply cSeq <;> apply ih <;> change stackLang.prog_size _ < stackLang.prog_size _ <;> simp [stackLang.prog_size] <;> omega
    | If x0 x1 x2 x3 x4 => apply cIf <;> apply ih <;> change stackLang.prog_size _ < stackLang.prog_size _ <;> simp [stackLang.prog_size] <;> omega
    | Loop x0 => apply cLoop <;> apply ih <;> change stackLang.prog_size _ < stackLang.prog_size _ <;> simp [stackLang.prog_size] <;> omega
    | JumpLower x0 x1 x2 => apply cJumpLower
    | Alloc x0 => apply cAlloc
    | StoreConsts x0 x1 x2 => apply cStoreConsts
    | Raise x0 => apply cRaise
    | Return x0 => apply cReturn
    | Break x0 => apply cBreak
    | Continue x0 => apply cContinue
    | FFI x0 x1 x2 x3 x4 x5 => apply cFFI
    | Tick  => apply cTick
    | LocValue x0 x1 x2 => apply cLocValue
    | Install x0 x1 x2 x3 x4 x5 => apply cInstall
    | ShMemOp x0 x1 x2 => apply cShMemOp
    | DataBufferWrite x0 x1 => apply cDataBufferWrite
    | RawCall x0 => apply cRawCall
    | StackAlloc x0 => apply cStackAlloc
    | StackFree x0 => apply cStackFree
    | StackStore x0 x1 => apply cStackStore
    | StackStoreAny x0 x1 => apply cStackStoreAny
    | StackLoad x0 x1 => apply cStackLoad
    | StackLoadAny x0 x1 => apply cStackLoadAny
    | StackGetSize x0 => apply cStackGetSize
    | StackSetSize x0 => apply cStackSetSize
    | BitmapLoad x0 x1 => apply cBitmapLoad
    | Halt x0 => apply cHalt

end Aux.M20PartM
