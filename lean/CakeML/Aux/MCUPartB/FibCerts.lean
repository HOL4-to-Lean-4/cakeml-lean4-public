/-
  Auxiliary (part B of the saved certificates): a monadic operation on one component of the state, for every `ro`.
-/
import CakeML.Aux.M7PartE.Monadic

noncomputable section
open Classical
namespace Aux.MCUPartB
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfStore ml_prog
open ml_translator hiding Eq And

theorem liftRo {α β φ σ τ : Type} {ro : Prop} {read : τ → σ} {wr : (σ → σ) → τ → τ} {H1 : σ → hprop}
    {K H : τ → hprop} {p : ffi_proj φ} {env : sem_env v} {e : exp} {st : τ} {a : α → v → Prop}
    {b : β → v → Prop} {f : M σ α β}
    (h1 : ∀ s, H s = STAR (H1 (read s)) (K s))
    (h2 : ∀ s n, H (wr (fun _ => n) s) = STAR (H1 n) (K s))
    (h : EvalM ro env (read st) e (MONAD a b f) (H1, p)) :
    EvalM ro env st e (MONAD a b (liftM read wr f)) (H, p) := by
  intro s hs
  have hs' : STAR (H st) GC (st2heap p s) := hs
  rw [h1] at hs'
  obtain ⟨s', r, t, k, he, hm, hf⟩ := h s (Aux.M5PartD.dropGC hs')
  refine ⟨s', r, wr (fun _ => t) st, k, he, ?_, hf.1, hf.2.1, hf.2.2.1, ?_⟩
  · simp only [MONAD] at hm
    split at hm
    · rename_i y u w heq
      obtain ⟨rfl, hw⟩ := hm
      simp only [MONAD, ml_monadBase.liftM, heq]
      exact ⟨trivial, hw⟩
    · rename_i y u w heq
      obtain ⟨rfl, hw⟩ := hm
      simp only [MONAD, ml_monadBase.liftM, heq]
      exact ⟨trivial, hw⟩
    · exact hm.elim
  · intro F hF
    have hF : STAR (H st) F (st2heap p s) := hF
    rw [h1, Aux.M6PartA.assoc] at hF
    have := hf.2.2.2 _ hF
    show STAR (STAR (H (wr (fun _ => t) st)) F) GC (st2heap p s')
    rw [h2, Aux.M6PartA.assoc (H1 t)]
    exact this

end Aux.MCUPartB
end
