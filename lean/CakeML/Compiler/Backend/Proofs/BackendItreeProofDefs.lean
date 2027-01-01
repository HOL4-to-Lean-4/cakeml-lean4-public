import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.Itree
import CakeML.Semantics.Proofs.SemanticsProps
import CakeML.Compiler.Backend.Semantics.TargetProps
import CakeML.Compiler.Backend.Proofs.LabToTargetProof
import CakeML.Compiler.Backend.Proofs.BackendProofDefs
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Semantics.AltSemantics.Proofs.AltSemantics
import CakeML.Compiler.Backend.Semantics.TargetItreePropsDefs
import CakeML.Compiler.Backend.Semantics.TargetItreeEquivDefs
import CakeML.Semantics.AltSemantics.ItreeSemantics
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsProps
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsEquiv
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Semantics.TargetItreeSem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace backend_itreeProof
open HOL
open ffi (FFI_diverged FFI_failed Oracle_final Oracle_return ffi_outcome ffi_state ffiname io_event oracle_result)
open itree (Ret Vis itree)

/- HOL4: ∀ys exact b a.
    same_up_to_oom exact a b ys ⇔
    a = Div ∧ b = Div ∨ a = ireturn Termination ∧ b = ireturn Termination ∨ a = ireturn Error ∧ b = ireturn Error ∨
    ¬exact ∧ b = ireturn OutOfMemory ∨ (∃x y. a = ireturn (FinalFFI x y) ∧ b = ireturn (FinalFFI x y)) ∨
    ∃d f g. a = Vis d f ∧ b = Vis d g ∧ case ys of [] => T | x::xs => same_up_to_oom exact (f x) (g x) xs -/
def same_up_to_oom {α β : Type} (exact : Prop) (a : itree α β itree_semantics.result) (b : itree α β target_itreeSem.result) (ys : List α) : Prop :=
  a = itree.Div ∧ b = itree.Div ∨
    a = Ret itree_semantics.Termination ∧ b = Ret target_itreeSem.result.Termination ∨
      a = Ret itree_semantics.Error ∧ b = Ret target_itreeSem.result.Error ∨
        ¬exact ∧ b = Ret target_itreeSem.result.OutOfMemory ∨
          (∃ x y, a = Ret (itree_semantics.FinalFFI x y) ∧ b = Ret (target_itreeSem.result.FinalFFI x y)) ∨
            ∃ d f g,
              a = Vis d f ∧
                b = Vis d g ∧
                  match ys with
                  | [] => True
                  | x :: xs => same_up_to_oom exact (f x) (g x) xs

/- HOL4: ∀exact P a b. bisimilar_up_to_oom exact P a b ⇔ ∀xs. EVERY P xs ⇒ same_up_to_oom exact a b xs -/
def bisimilar_up_to_oom {α β : Type} (exact : Prop) (P : α → Prop) (a : itree α β itree_semantics.result) (b : itree α β target_itreeSem.result) : Prop :=
  ∀ (xs : List α), EVERY P xs → same_up_to_oom exact a b xs

/- HOL4: list_oracle name [] bytes1 bytes2 = Oracle_final FFI_diverged ∧
  list_oracle name (INR x::rest) bytes1 bytes2 = Oracle_return rest x ∧
  list_oracle name (INL l::rest) bytes1 bytes2 = Oracle_final l -/
def list_oracle {α β γ : Type} : α → List (ffi_outcome ⊕ List (word (Fin 8))) → β → γ → oracle_result (List (ffi_outcome ⊕ List (word (Fin 8))))
  | name, [], bytes1, bytes2 => Oracle_final FFI_diverged
  | name, Sum.inr x :: rest, bytes1, bytes2 => Oracle_return rest x
  | name, Sum.inl l :: rest, bytes1, bytes2 => Oracle_final l

/- HOL4: ∀xs. make_ffi xs = <|io_events := []; ffi_state := xs; oracle := list_oracle|> -/
def make_ffi (xs : List (ffi_outcome ⊕ List (word (Fin 8)))) : ffi_state (List (ffi_outcome ⊕ List (word (Fin 8)))) :=
  { oracle := list_oracle, ffi_state := xs, io_events := [] : ffi_state (List (ffi_outcome ⊕ List (word (Fin 8)))) }

/- HOL4: ∀P. (∀exact. prune P exact Div Div) ∧ (∀exact. prune P exact (ireturn Termination) (ireturn Termination)) ∧
      (∀exact. prune P exact (ireturn Error) (ireturn Error)) ∧ (∀t. prune P F t (ireturn OutOfMemory)) ∧
      (∀exact x y. prune P exact (ireturn (FinalFFI x y)) (ireturn (FinalFFI x y))) ∧
      ∀d exact f g. (∀x. P x ⇒ prune P exact (f x) (g x)) ⇒ prune P exact (Vis d f) (Vis d g) -/
coinductive prune {α : Type} {β : Type} : (α → Prop) → Prop → itree α β itree_semantics.result → itree α β target_itreeSem.result → Prop where
  | rule1 : ∀ (P : α → Prop) (exact : Prop), prune P exact (itree.Div : itree α β itree_semantics.result) itree.Div
  | rule2 : ∀ (P : α → Prop) (exact : Prop),
        prune P exact (Ret itree_semantics.Termination : itree α β itree_semantics.result)
          (Ret target_itreeSem.result.Termination)
  | rule3 : ∀ (P : α → Prop) (exact : Prop),
        prune P exact (Ret itree_semantics.Error : itree α β itree_semantics.result) (Ret target_itreeSem.result.Error)
  | rule4 : ∀ (P : α → Prop) (t : itree α β itree_semantics.result), prune P False t (Ret target_itreeSem.result.OutOfMemory)
  | rule5 : ∀ (P : α → Prop) (exact : Prop) (x : ffiname × List (word (Fin 8)) × List (word (Fin 8))) (y : ffi_outcome),
        prune P exact (Ret (itree_semantics.FinalFFI x y) : itree α β itree_semantics.result)
          (Ret (target_itreeSem.result.FinalFFI x y))
  | rule6 : ∀ (P : α → Prop) (d : β) (exact : Prop) (f : α → itree α β itree_semantics.result)
        (g : α → itree α β target_itreeSem.result),
        (∀ (x : α), P x → prune P exact (f x) (g x)) → prune P exact (Vis d f) (Vis d g)

/- HOL4: (∀exact io. trace_rel exact (io,NONE) (io,NONE)) ∧
  (∀exact io. trace_rel exact (io,SOME Termination) (io,SOME Termination)) ∧
  (∀e exact io r. trace_rel exact (io,SOME (FinalFFI e r)) (io,SOME (FinalFFI e r))) ∧
  ∀io io' res. io' ≼ io ⇒ trace_rel F (io,res) (io',SOME OutOfMemory) -/
inductive trace_rel : {α : Type} → Prop → List α × Option itree_semantics.result → List α × Option target_itreeSem.result → Prop where
  | rule1 : ∀ (exact : Prop) (io : List α), trace_rel exact ((io, none) : List α × Option itree_semantics.result) (io, none)
  | rule2 : ∀ (exact : Prop) (io : List α),
        trace_rel exact (io, some itree_semantics.Termination) (io, some target_itreeSem.result.Termination)
  | rule3 : ∀ (e : ffiname × List (word (Fin 8)) × List (word (Fin 8))) (exact : Prop) (io : List α) (r : ffi_outcome),
        trace_rel exact (io, some (itree_semantics.FinalFFI e r)) (io, some (target_itreeSem.result.FinalFFI e r))
  | rule4 : ∀ (io io' : List α) (res : Option itree_semantics.result),
        isPREFIX io' io → trace_rel False (io, res) (io', some target_itreeSem.result.OutOfMemory)

/- HOL4: ∀f. (∀x. (∀e input. x ≠ f e input) ⇒ ffi_invariant f (ireturn x)) ∧ ffi_invariant f Div ∧
      ∀e g.
        (∀outcome. g (INL outcome) = ireturn (f e outcome)) ∧
        (∀input. LENGTH input ≠ LENGTH (SND (SND e)) ⇒ g (INR input) = ireturn (f e FFI_failed)) ∧
        (∀input. LENGTH input = LENGTH (SND (SND e)) ⇒ ffi_invariant f (g (INR input))) ⇒
        ffi_invariant f (Vis e g) -/
coinductive ffi_invariant {α : Type} {β : Type} {γ : Type} {δ : Type} {ε : Type} [Nonempty δ] : (α × β × List γ → ffi_outcome → δ) → itree (ffi_outcome ⊕ List ε) (α × β × List γ) δ → Prop where
  | rule1 : ∀ (f : α × β × List γ → ffi_outcome → δ) (x : δ),
        (∀ (e : α × β × List γ) (input : ffi_outcome), ¬x = f e input) →
          ffi_invariant f (Ret x : itree (ffi_outcome ⊕ List ε) (α × β × List γ) δ)
  | rule2 : ∀ (f : α × β × List γ → ffi_outcome → δ),
        ffi_invariant f (itree.Div : itree (ffi_outcome ⊕ List ε) (α × β × List γ) δ)
  | rule3 : ∀ (f : α × β × List γ → ffi_outcome → δ) (e : α × β × List γ)
        (g : ffi_outcome ⊕ List ε → itree (ffi_outcome ⊕ List ε) (α × β × List γ) δ),
        (∀ (outcome : ffi_outcome), g (Sum.inl outcome) = Ret (f e outcome)) →
          (∀ (input : List ε), ¬LENGTH input = LENGTH (Prod.snd (Prod.snd e)) → g (Sum.inr input) = Ret (f e FFI_failed)) →
            (∀ (input : List ε), LENGTH input = LENGTH (Prod.snd (Prod.snd e)) → ffi_invariant f (g (Sum.inr input))) →
              ffi_invariant f (Vis e g)

/- HOL4: ∀P f st.
    (∀s ws1 ws2 st' ws final.
       (f s st ws1 ws2 = Oracle_return st' ws ⇒ P (INR ws) ∧ ffi_respects_convention P (f,st')) ∧
       (f s st ws1 ws2 = Oracle_final final ⇒ P (INL final))) ⇒
    ffi_respects_convention P (f,st) -/
coinductive ffi_respects_convention {α : Type} {β : Type} {γ : Type} {δ : Type} : (ffi_outcome ⊕ List (word (Fin 8)) → Prop) → (α → δ → β → γ → oracle_result δ) × δ → Prop where
  | rule1 : ∀ (P : ffi_outcome ⊕ List (word (Fin 8)) → Prop) (f : α → δ → β → γ → oracle_result δ) (st : δ),
        (∀ (s : α) (ws1 : β) (ws2 : γ) (st' : δ) (ws : List (word (Fin 8))) (final : ffi_outcome),
            f s st ws1 ws2 = Oracle_return st' ws → P (Sum.inr ws)) →
          (∀ (s : α) (ws1 : β) (ws2 : γ) (st' : δ) (ws : List (word (Fin 8))) (final : ffi_outcome),
              f s st ws1 ws2 = Oracle_return st' ws → ffi_respects_convention P (f, st')) →
            (∀ (s : α) (ws1 : β) (ws2 : γ) (st' : δ) (ws : List (word (Fin 8))) (final : ffi_outcome),
                f s st ws1 ws2 = Oracle_final final → P (Sum.inl final)) →
              ffi_respects_convention P (f, st)

end backend_itreeProof
