/-
  Auxiliary (milestone 7, part E): rules for `EvalM` used by the monadic examples.
-/
import CakeML.Aux.M7PartE.Cert
import CakeML.Translator.Monadic.MlMonadTranslator

noncomputable section
open Classical
namespace Aux.M7PartE
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfStore ml_prog
open ml_translator hiding Eq And
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ φ σ τ : Type}

/-- a monadic operation on one component of the state -/
theorem liftE {read : τ → σ} {wr : (σ → σ) → τ → τ} {H1 : σ → hprop} {K H : τ → hprop}
    {p : ffi_proj φ} {env : sem_env v} {e : exp} {st : τ} {a : α → v → Prop} {b : β → v → Prop}
    {f : M σ α β}
    (h1 : ∀ s, H s = STAR (H1 (read s)) (K s))
    (h2 : ∀ s n, H (wr (fun _ => n) s) = STAR (H1 n) (K s))
    (h : EvalM False env (read st) e (MONAD a b f) (H1, p)) :
    EvalM False env st e (MONAD a b (liftM read wr f)) (H, p) := by
  intro s hs
  have hs' : STAR (H st) GC (st2heap p s) := hs
  rw [h1] at hs'
  obtain ⟨s', r, t, k, he, hm, hf⟩ := h s (Aux.M5PartD.dropGC hs')
  refine ⟨s', r, wr (fun _ => t) st, k, he, ?_, fun h => h.elim, hf.2.1, hf.2.2.1, ?_⟩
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

/-- a case expression in the monad -/
theorem matM {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ} {a : exp}
    {ps : List (pat × exp)} {P : v → Prop} {Q : σ → σ × result (List v) v → Prop}
    (h : ml_translator.Eval env a P)
    (g : ∀ w, P w → ∃ bs d, pick env.c w ps = some (bs, d) ∧ EvalM ro (bindAll bs env) st d Q H) :
    EvalM ro env st (Mat a ps) Q H := by
  intro s hs
  obtain ⟨w, j, po, k, he, hw⟩ := Aux.M6PartA.runPure h s
  have hf := Aux.M6PartA.frame ro H st s j po
  have hh := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs hf
  obtain ⟨bs, d, h1, h2⟩ := g w hw
  obtain ⟨t, r, u, l, he', hp, hg⟩ := h2 _ hh
  obtain ⟨h3, h4⟩ := pick_ok env {s with refs := s.refs ++ j, ptr_eq_oracle := po} w bs d ps h1
  obtain ⟨k', hk⟩ := evaluateProps.evaluate_set_clock _ _ _ _ _ ⟨he, by simp⟩ l
  refine ⟨t, r, u, k', ?_, hp, REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ hf hg⟩
  have hk' : evaluate {s with clock := k'} env [a] =
    ({s with refs := s.refs ++ j, ptr_eq_oracle := po, clock := l}, Rval [w]) := hk
  rw [evaluate_def.2.2.2.2.2.2.2.2.2.2.2.1, hk']
  simp only [HD]
  rw [if_pos h3]
  exact (h4 l).trans he'

theorem matMV {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ}
    {n : «namespace».id mlstring mlstring} {w : v} {ps : List (pat × exp)} {bs : List (varN × v)} {d : exp}
    {Q : σ → σ × result (List v) v → Prop}
    (h : getName env.v n = some w) (h1 : pick env.c w ps = some (bs, d))
    (h2 : EvalM ro (bindAll bs env) st d Q H) : EvalM ro env st (Mat (Var n) ps) Q H :=
  matM (P := fun u => u = w) (varE h rfl) fun _ hu => ⟨bs, d, by rw [hu]; exact h1, h2⟩

theorem bindM {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ} {n : mlstring}
    {e1 e2 : exp} {a : α → v → Prop} {b : β → v → Prop} {c : γ → v → Prop} {x : M σ β γ} {f : β → M σ α γ}
    (h1 : EvalM ro env st e1 (MONAD b c x) H)
    (h2 : ∀ z w, b z w → EvalM ro (write n w env) (x st).2 e2 (MONAD a c (f z)) H) :
    EvalM ro env st (Let (some n) e1 e2) (MONAD a c (st_ex_bind x f)) H :=
  EvalM_bind ro env st H a b c x f e1 e2 n True (fun _ => True)
    ⟨fun _ => h1, fun z w h _ => h2 z w h⟩ ⟨trivial, fun _ _ => trivial⟩

/-- a closure is a monadic function -/
theorem clM {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {n : mlstring} {body : exp}
    {a : α → v → Prop} {b : ml_monad_translator.H β σ} {f : α → β}
    (h : ∀ st w x, a x w → EvalM ro (write n w env) st body (b (f x)) H) :
    ArrowP ro H (PURE a) b f (Closure env n body) := by
  rintro x t s t' r ⟨⟨w, rfl, rfl, hw⟩, hs⟩
  refine ⟨w, write n w env, body, rfl, rfl, by simp [do_opapp, write], ?_⟩
  intro j
  obtain ⟨u, r, z, k, he, hb, hf⟩ := h _ w x hw _ (REFS_PRED_append j _ _ _ hs)
  exact ⟨z, u, r, k, he, hb, REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

/-- call a monadic function -/
theorem apM {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ} {n : «namespace».id mlstring mlstring}
    {fv : v} {e : exp} {a : α → v → Prop} {b : ml_monad_translator.H β σ} {f : α → β} {x : α}
    (hn : getName env.v n = some fv) (hf : ArrowP ro H (PURE a) b f fv)
    (h : ml_translator.Eval env e (a x)) :
    EvalM ro env st (App Opapp [Var n, e]) (b (f x)) H := by
  apply EvalM_ArrowM ro env st H a b f (Var n) e x
  · intro s hs
    refine ⟨s, Rval [fv], st, s.clock, ?_, ⟨fv, rfl, rfl, hf⟩, REFS_PRED_FRAME_same _ _ _ _⟩
    rw [getName_eq] at hn
    rw [evaluate_def.2.2.2.2.2.2.1, hn]
  · exact Eval_IMP_PURE ro st H env e a x h

end Aux.M7PartE
