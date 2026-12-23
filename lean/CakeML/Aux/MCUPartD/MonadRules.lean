/-
  Auxiliary (part D): further rules for `EvalM`: applications, functions as arguments, recursion, conditionals,
  raise and handle.
-/
import CakeML.Aux.M7PartE.Monadic

noncomputable section
open Classical
namespace Aux.MCUPartD
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfStore ml_prog
open ml_translator hiding Eq And write_list
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
variable {α β γ φ σ ι : Type} {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ}
  {n : «namespace».id mlstring mlstring} {e e1 e2 e3 : exp} {x : α}

theorem cons_ok {u : Nat × stamp} (h : getName env.c n = some u) : lookup_cons n env = some u := by
  rw [getName_eq] at h
  exact h

theorem var_ok {w : v} (h : getName env.v n = some w) : nsLookup env.v n = some w := by
  rw [getName_eq] at h
  exact h

theorem congrM {a : α → v → Prop} {b : β → v → Prop} {f g : M σ α β} (h : EvalM ro env st e (MONAD a b f) H)
    (hf : f = g) : EvalM ro env st e (MONAD a b g) H := hf ▸ h

/-- a function value -/
theorem varM {w : v} {a : ml_monad_translator.H α σ} {b : ml_monad_translator.H β σ} {f : α → β}
    (hn : getName env.v n = some w) (hf : ArrowP ro H a b f w) :
    EvalM ro env st (Var n) (ArrowM ro H a b f) H := by
  intro s hs
  refine ⟨s, Rval [w], st, s.clock, ?_, ⟨w, rfl, rfl, hf⟩, REFS_PRED_FRAME_same _ _ _ _⟩
  rw [getName_eq] at hn
  rw [evaluate_def.2.2.2.2.2.2.1, hn]

theorem appM {a : α → v → Prop} {b : ml_monad_translator.H β σ} {f : α → β}
    (h : EvalM ro env st e1 (ArrowM ro H (PURE a) b f) H) (g : ml_translator.Eval env e2 (a x)) :
    EvalM ro env st (App Opapp [e1, e2]) (b (f x)) H :=
  EvalM_ArrowM ro env st H a b f e1 e2 x h (Eval_IMP_PURE ro st H env e2 a x g)

theorem appEqM {a : α → v → Prop} {b : ml_monad_translator.H β σ} {f : α → β}
    (h : EvalM ro env st e1 (ArrowM ro H (PURE (ml_translator.Eq a x)) b f) H) (g : ml_translator.Eval env e2 (a x)) :
    EvalM ro env st (App Opapp [e1, e2]) (b (f x)) H :=
  EvalM_ArrowM_Eq ro env st H a b f e1 e2 x h (Eval_IMP_PURE ro st H env e2 a x g)

theorem appStM {a : α → v → Prop} {b : ml_monad_translator.H β σ} {f : α → β}
    (h : EvalM ro env st e1 (ArrowM ro H (EqSt (PURE (ml_translator.Eq a x)) st) b f) H)
    (g : ml_translator.Eval env e2 (a x)) :
    EvalM ro env st (App Opapp [e1, e2]) (b (f x)) H :=
  EvalM_ArrowM_EqSt_Eq ro env st H a b f e1 e2 x h (Eval_IMP_PURE ro st H env e2 a x g)

/-- a monadic function as an argument -/
theorem funP {m : mlstring} {a : α → v → Prop} {b : ml_monad_translator.H β σ} {f : α → β}
    (h : ∀ st w x, a x w → EvalM ro (write m w env) st e (b (f x)) H) :
    ml_translator.Eval env (Fun m e) (ArrowP ro H (PURE a) b f) :=
  Aux.M5PartA.funIff.mpr (clM h)

/-- a monadic function as the result of a function -/
theorem funM {m : mlstring} {a : α → v → Prop} {b : ml_monad_translator.H β σ} {f : α → β}
    (h : ∀ st w x, a x w → EvalM ro (write m w env) st e (b (f x)) H) :
    EvalM ro env st (Fun m e) (ArrowM ro H (PURE a) b f) H :=
  Eval_IMP_PURE ro st H env (Fun m e) (ArrowP ro H (PURE a) b) f (funP h)

/-- a closure for a fixed argument and state -/
theorem clStM {m : mlstring} {a : α → v → Prop} {b : ml_monad_translator.H β σ} {f : α → β}
    (h : ∀ w, a x w → EvalM ro (write m w env) st e (b (f x)) H) :
    ArrowP ro H (EqSt (PURE (ml_translator.Eq a x)) st) b f (Closure env m e) := by
  rintro y t s t' r ⟨⟨rfl, w, rfl, rfl, rfl, hw⟩, hs⟩
  refine ⟨w, write m w env, e, rfl, rfl, by simp [do_opapp, write], ?_⟩
  intro j
  obtain ⟨u, r, z, k, he, hb, hf⟩ := h w hw _ (REFS_PRED_append j _ _ _ hs)
  exact ⟨z, u, r, k, he, hb, REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

/-- a recursive closure -/
theorem recM {fs : List (mlstring × mlstring × exp)} {f m : mlstring} {a : α → v → Prop}
    {b : ml_monad_translator.H β σ} {g : α → β}
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR f fs = some (m, e))
    (h : ∀ st w x, a x w → EvalM ro (write m w (recEnv fs env)) st e (b (g x)) H) :
    ArrowP ro H (PURE a) b g (Recclosure env fs f) := by
  rintro x t s t' r ⟨⟨w, rfl, rfl, hw⟩, hs⟩
  refine ⟨w, write m w (recEnv fs env), e, rfl, rfl, ?_, ?_⟩
  · rw [findR_eq] at h2
    have h1 := nodup_ok _ h1
    simp only [do_opapp]
    rw [if_pos (by simpa [MAP] using h1), h2]
    rfl
  · intro j
    obtain ⟨u, r, z, k, he, hb, hf⟩ := h _ w x hw _ (REFS_PRED_append j _ _ _ hs)
    exact ⟨z, u, r, k, he, hb, REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

theorem ifM {p : Prop} {Q : σ → σ × result (List v) v → Prop} (h : ml_translator.Eval env e1 (BOOL p))
    (g : p → EvalM ro env st e2 Q H) (k : ¬p → EvalM ro env st e3 Q H) : EvalM ro env st (If e1 e2 e3) Q H :=
  EvalM_If ro env st True p (¬p) p e1 e2 e3 (fun _ : Unit => Q) () () H ⟨fun _ => h, g, k⟩
    ⟨trivial, fun h => h, fun h => h⟩

theorem retM {a : α → v → Prop} {b : β → v → Prop} (h : ml_translator.Eval env e (a x)) :
    EvalM ro env st e (MONAD a b (st_ex_return x)) H := EvalM_return ro env st a x e H b h

/-- sequence where the first computation is known to succeed -/
theorem bindS {m : mlstring} {a : α → v → Prop} {b : β → v → Prop} {c : γ → v → Prop} {y : M σ β γ} {f : β → M σ α γ}
    (h1 : EvalM ro env st e1 (MONAD b c y) H)
    (h2 : ∀ z w, b z w → (y st).1 = M_success z → EvalM ro (write m w env) (y st).2 e2 (MONAD a c (f z)) H) :
    EvalM ro env st (Let (some m) e1 e2) (MONAD a c (st_ex_bind y f)) H :=
  EvalM_bind ro env st H a b c y f e1 e2 m True (fun z => (y st).1 = M_success z)
    ⟨fun _ => h1, h2⟩ ⟨trivial, fun _ h => h⟩

/-! raise -/

theorem conj_nil : LIST_CONJ [] := by intro p h; cases h
theorem conj_cons {p : Prop} {ps : List Prop} (h : p) (g : LIST_CONJ ps) : LIST_CONJ (p :: ps) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact g q hq

section
variable {cn : «namespace».id modN conN} {k : Nat} {T : β → v → Prop} {E : β} {f : M σ α β} {a : α → v → Prop}
  {P Q R : v → Prop}

theorem raise0 (hc : lookup_cons cn env = some (0, ExnStamp k)) (hE : T E (Conv (some (ExnStamp k)) []))
    (hf : f st = (M_failure E, st)) : EvalM ro env st (Raise (Con (some cn) [])) (MONAD a T f) H := by
  refine EvalM_raise ro env st cn k T [] 0 E [] f a H ?_ hf rfl rfl hc (by simp only [ZIP]; exact conj_nil)
  intro vs hl _
  cases vs with
  | nil => exact hE
  | cons => simp [LENGTH] at hl

theorem raise1 (hc : lookup_cons cn env = some (1, ExnStamp k)) (h1 : ml_translator.Eval env e1 P)
    (hE : ∀ w, P w → T E (Conv (some (ExnStamp k)) [w])) (hf : f st = (M_failure E, st)) :
    EvalM ro env st (Raise (Con (some cn) [e1])) (MONAD a T f) H := by
  refine EvalM_raise ro env st cn k T [P] 1 E [e1] f a H ?_ hf rfl rfl hc
    (by simp only [ZIP]; exact conj_cons h1 conj_nil)
  intro vs hl hv
  rcases vs with _ | ⟨w, _ | ⟨w', t⟩⟩
  · simp [LENGTH] at hl
  · simp only [ZIP] at hv
    exact hE w (hv _ (List.Mem.head _))
  · simp [LENGTH] at hl

theorem raise2 (hc : lookup_cons cn env = some (2, ExnStamp k)) (h1 : ml_translator.Eval env e1 P)
    (h2 : ml_translator.Eval env e2 Q)
    (hE : ∀ w z, P w → Q z → T E (Conv (some (ExnStamp k)) [w, z])) (hf : f st = (M_failure E, st)) :
    EvalM ro env st (Raise (Con (some cn) [e1, e2])) (MONAD a T f) H := by
  refine EvalM_raise ro env st cn k T [P, Q] 2 E [e1, e2] f a H ?_ hf rfl rfl hc
    (by simp only [ZIP]; exact conj_cons h1 (conj_cons h2 conj_nil))
  intro vs hl hv
  rcases vs with _ | ⟨w, _ | ⟨w', _ | ⟨w'', t⟩⟩⟩
  · simp [LENGTH] at hl
  · simp [LENGTH] at hl
  · simp only [ZIP] at hv
    exact hE w w' (hv _ (List.Mem.head _)) (hv _ (List.Mem.tail _ (List.Mem.head _)))
  · simp [LENGTH] at hl

theorem raise3 (hc : lookup_cons cn env = some (3, ExnStamp k)) (h1 : ml_translator.Eval env e1 P)
    (h2 : ml_translator.Eval env e2 Q) (h3 : ml_translator.Eval env e3 R)
    (hE : ∀ w z y, P w → Q z → R y → T E (Conv (some (ExnStamp k)) [w, z, y])) (hf : f st = (M_failure E, st)) :
    EvalM ro env st (Raise (Con (some cn) [e1, e2, e3])) (MONAD a T f) H := by
  refine EvalM_raise ro env st cn k T [P, Q, R] 3 E [e1, e2, e3] f a H ?_ hf rfl rfl hc
    (by simp only [ZIP]; exact conj_cons h1 (conj_cons h2 (conj_cons h3 conj_nil)))
  intro vs hl hv
  rcases vs with _ | ⟨w, _ | ⟨w', _ | ⟨w'', _ | ⟨w3, t⟩⟩⟩⟩
  · simp [LENGTH] at hl
  · simp [LENGTH] at hl
  · simp [LENGTH] at hl
  · simp only [ZIP] at hv
    exact hE w w' w'' (hv _ (List.Mem.head _)) (hv _ (List.Mem.tail _ (List.Mem.head _)))
      (hv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · simp [LENGTH] at hl
end

/-! handle: `K` is the constructor of the exception, `ι` the type of its arguments -/

theorem handleK [Nonempty ι] [Nonempty β] {cn : «namespace».id modN conN} {stamp arity : Nat} {T : β → v → Prop}
    (K : ι → β) (params : ι → List v → Prop) (h : M σ α β → (ι → M σ α β) → M σ α β)
    {x1 : M σ α β} {x2 : ι → M σ α β} {a1 : Prop} {a2 : σ → ι → Prop} {names : List mlstring} {a : α → v → Prop}
    (hit : ∀ x f s i s1, x s = (M_failure (K i), s1) → h x f s = f i s1)
    (miss : ∀ x f s, (∀ i s1, x s ≠ (M_failure (K i), s1)) → h x f s = x s)
    (yes : ∀ i ev, T (K i) ev → ∃ vs, ev = Conv (some (ExnStamp stamp)) vs ∧ params i vs ∧ LENGTH vs = arity)
    (no : ∀ E ev, T E ev → (∀ i, E ≠ K i) → ∃ vs m, ev = Conv (some (ExnStamp m)) vs ∧ m ≠ stamp)
    (inj : ∀ i j, K i = K j → i = j)
    (hd : ALL_DISTINCT names) (hl : LENGTH names = arity) (hc : lookup_cons cn env = some (arity, ExnStamp stamp))
    (h1 : a1 → EvalM ro env st e1 (MONAD a T x1) H)
    (h2 : ∀ st' i vs, params i vs → a2 st' i → EvalM ro (write_list names vs env) st' e2 (MONAD a T (x2 i)) H)
    (h3 : ∀ st' i, a1 ∧ (CONTAINER (x1 st = (M_failure (K i), st')) → a2 st' i)) :
    EvalM ro env st (Handle e1 [(Pcon (some cn) (MAP (fun x => Pvar x) names), e2)]) (MONAD a T (h x1 x2)) H := by
  let inv : β → ι := fun E => if h : ∃ i, E = K i then Classical.choose h else Classical.choice ‹_›
  have hinv : ∀ i, inv (K i) = i := by
    intro i
    have hh : ∃ j, K i = K j := ⟨i, rfl⟩
    show (if h : ∃ j, K i = K j then Classical.choose h else _) = i
    rw [dif_pos hh]
    exact (inj _ _ (Classical.choose_spec hh)).symm
  have key := EvalM_handle ro env st a1 e1 e2 cn stamp (fun E => ∃ i, E = K i)
    (fun E vs => ∃ i, E = K i ∧ params i vs) T (fun x f => h x (fun i => f (K i))) x1 (fun E => x2 (inv E)) arity
    (fun s E => ∀ i, E = K i → a2 s i) names a H
    (by rintro s _ s1 ⟨i, rfl⟩ hx; exact hit _ _ _ _ _ hx)
    (fun s hs => miss _ _ _ fun i s1 => hs _ _ ⟨i, rfl⟩)
    (by
      rintro _ ev hE ⟨i, rfl⟩
      obtain ⟨vs, g1, g2, g3⟩ := yes i ev hE
      exact ⟨vs, g1, ⟨i, rfl, g2⟩, g3⟩)
    (fun E ev hE hn => no E ev hE fun i e => hn ⟨i, e⟩)
    hd hl hc
    ⟨h1, by
      rintro st' _ vs ⟨i, rfl, hp⟩ ha
      show EvalM ro _ st' e2 (MONAD a T (x2 (inv (K i)))) H
      rw [hinv]
      exact h2 _ _ _ hp (ha i rfl)⟩
    (fun st' E => ⟨(h3 st' (Classical.choice ‹_›)).1, fun hc i hi => (h3 st' i).2 (by
      have hc : _ ∧ _ := hc
      rw [← hi]
      exact hc.1)⟩)
  have e : (fun i => x2 (inv (K i))) = x2 := funext fun i => by rw [hinv]
  dsimp only at key
  rw [e] at key
  exact key

end Aux.MCUPartD
