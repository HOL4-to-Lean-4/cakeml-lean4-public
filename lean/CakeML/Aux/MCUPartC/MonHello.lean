/-
  Auxiliary (part C of the saved certificates): a computation on the file system part of the state of
  `monadic_helloProg` is a computation on the whole state.
-/
import CakeML.Translator.Monadic.Examples.MonadicHelloProg

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open cfHeapsBase set_sep ml_monadBase ml_monad_translatorBase ml_monad_translator
open TextIOProof (MONAD_IO)
open fsFFI (IO_fs)

variable {α β φ : Type}

theorem starSwap (A B C : hprop) : STAR (STAR A B) C = STAR B (STAR A C) := by
  rw [_root_.Aux.M6PartA.comm A B, _root_.Aux.M6PartA.assoc]

theorem stdioIntro (ro : Prop) (env : sem_env v) (e : exp) (a : α → v → Prop) (b : β → v → Prop)
    (f : M IO_fs α β) (p : ffi_proj φ) (h : ∀ st : IO_fs, EvalM ro env st e (MONAD a b f) (MONAD_IO,p))
    (st : monadic_helloProg.state_refs) :
    EvalM ro env st e (MONAD a b (monadic_helloProg.stdio f)) (monadic_helloProg.STATE_REFS,p) := by
  intro s hs
  have hs' : REFS_PRED (MONAD_IO,p) st.stdio s := by
    unfold REFS_PRED monadic_helloProg.STATE_REFS at hs
    unfold REFS_PRED
    dsimp only at hs ⊢
    rw [_root_.Aux.M6PartA.comm (REF_REL _ _ _)] at hs
    exact ml_monad_translatorBase.GC_ABSORB_L _ _ _ hs
  obtain ⟨t,r,u,k,he,hm,h1,h2,h3,h4⟩ := h st.stdio s hs'
  refine ⟨t,r,{st with stdio := u},k,he,?_,h1,h2,h3,?_⟩
  · simp only [MONAD] at hm ⊢
    split at hm
    · rename_i heq
      obtain ⟨rfl,hw⟩ := hm
      simp only [ml_monadBase.liftM,heq]
      exact ⟨rfl,hw⟩
    · rename_i heq
      obtain ⟨rfl,hw⟩ := hm
      simp only [ml_monadBase.liftM,heq]
      exact ⟨rfl,hw⟩
    · exact hm.elim
  · intro F hF
    unfold monadic_helloProg.STATE_REFS at hF ⊢
    dsimp only at hF h4 ⊢
    rw [starSwap] at hF
    rw [starSwap (REF_REL _ _ _)]
    exact h4 _ hF

end Aux.MCUPartC
