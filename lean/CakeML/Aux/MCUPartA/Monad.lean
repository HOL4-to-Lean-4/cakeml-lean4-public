/-
  Auxiliary (certificates of the translated programs, part A): rules for `EvalM` at a fixed state.
  Partial applications of curried monadic functions are pure, so `Ap` is used for all arguments
  but the last one; `MAp` describes the last application.
-/
import CakeML.Aux.MCUPartA.Rules
import CakeML.Aux.M7PartE.Monadic

noncomputable section
open Classical
namespace Aux.MCUPartA
open HOL cfHeapsBase set_sep semanticPrimitives mlstring ast «namespace» evaluate ml_monadBase
open ml_monad_translatorBase ml_monad_translator cfStore ml_prog
open ml_translator hiding Eq And
open Aux.M7PartE
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ ε φ σ : Type} {ro : Prop} {H : (σ → hprop) × ffi_proj φ} {env : sem_env v} {st : σ}
  {P : v → Prop} {Q : σ → σ × result (List v) v → Prop} {e e' a b c : exp} {u : v} {n : mlstring}

/-- a function value applied to a value of `P` in a state related to `st` -/
def MAp (ro : Prop) (H : (σ → hprop) × ffi_proj φ) (st : σ) (P : v → Prop)
    (Q : σ → σ × result (List v) v → Prop) (u : v) : Prop :=
  ∀ w, P w → ∀ s : state φ, REFS_PRED H st s → ∃ env e, do_opapp [u,w] = some (env,e) ∧
    ∀ junk, ∃ t s' r k, evaluate {s with refs := s.refs ++ junk, clock := k} env [e] = (s',r) ∧
      Q st (t,r) ∧ REFS_PRED_FRAME ro H (st,s) (t,s')

theorem clMA (h : ∀ w, P w → EvalM ro (write n w env) st e Q H) : MAp ro H st P Q (Closure env n e) := by
  intro w hw s hs
  refine ⟨write n w env, e, by simp [do_opapp, write], ?_⟩
  intro j
  obtain ⟨s', r, t, k, he, hb, hf⟩ := h w hw _ (REFS_PRED_append j _ _ _ hs)
  exact ⟨t, s', r, k, he, hb, REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

theorem recMA {fs : List (mlstring × mlstring × exp)} {f : mlstring}
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR f fs = some (n,e))
    (h : ∀ w, P w → EvalM ro (write n w (recEnv fs env)) st e Q H) : MAp ro H st P Q (Recclosure env fs f) := by
  intro w hw s hs
  refine ⟨write n w (recEnv fs env), e, ?_, ?_⟩
  · rw [findR_eq] at h2
    have h1 := nodup_ok _ h1
    simp only [do_opapp]
    rw [if_pos (by simpa [MAP] using h1), h2]
    rfl
  · intro j
    obtain ⟨s', r, t, k, he, hb, hf⟩ := h w hw _ (REFS_PRED_append j _ _ _ hs)
    exact ⟨t, s', r, k, he, hb, REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩

/-- a function expression evaluates to its closure -/
theorem funVal {T : v → Prop} (h : T (Closure env n e)) : Eval env (Fun n e) T := by
  intro rs po
  refine ⟨_, [], po, ?_, h⟩
  rw [List.append_nil]
  exact ⟨rfl, 0, 0, evaluate_def.2.2.2.2.2.2.2.1 _ _ _ _⟩

theorem funMA (h : ∀ w, P w → EvalM ro (write n w env) st e Q H) : Eval env (Fun n e) (MAp ro H st P Q) :=
  funVal (clMA h)

theorem apMA (h : Eval env a (MAp ro H st P Q)) (g : Eval env b P) : EvalM ro env st (App Opapp [a,b]) Q H := by
  intro s hs
  obtain ⟨w, j, po, k, he, hw⟩ := Aux.M6PartA.runPure g s
  have f1 := Aux.M6PartA.frame ro H st s j po
  have s1 := REFS_PRED_FRAME_imp _ _ _ _ _ _ hs f1
  obtain ⟨u, j', po', k', he', hu⟩ := Aux.M6PartA.runPure h {s with refs := s.refs ++ j, ptr_eq_oracle := po}
  have f2 := Aux.M6PartA.frame ro H st {s with refs := s.refs ++ j, ptr_eq_oracle := po} j' po'
  have s2 := REFS_PRED_FRAME_imp _ _ _ _ _ _ s1 f2
  obtain ⟨env', body, ho, hr⟩ := hu w hw _ s2
  obtain ⟨t, s', r, i, hh, hb, f3⟩ := hr []
  rw [List.append_nil] at hh
  obtain ⟨l, hl⟩ := Aux.M6PartA.evApp he he' ho hh
  exact ⟨_, _, _, _, hl, hb, REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ (REFS_PRED_FRAME_trans _ _ _ _ _ _ _ _ f1 f2) f3⟩

section Arrows
variable {A : α → v → Prop} {B : ml_monad_translator.H β σ} {f : α → β} {x : α}

theorem arrP (h : ∀ x st, MAp ro H st (A x) (B (f x)) u) : ArrowP ro H (PURE A) B f u := by
  rintro x t s t' r ⟨⟨w, rfl, rfl, hw⟩, hs⟩
  obtain ⟨env, e, ho, hj⟩ := h x t w hw s hs
  exact ⟨w, env, e, rfl, rfl, ho, hj⟩

theorem arrMA (h : ArrowP ro H (PURE A) B f u) : MAp ro H st (A x) (B (f x)) u := by
  intro w hw s hs
  obtain ⟨w', env, e, _, h2, ho, hj⟩ := h x st s st (Rval [w]) ⟨⟨w, rfl, rfl, hw⟩, hs⟩
  cases h2
  exact ⟨env, e, ho, hj⟩

theorem arrEq (h : ∀ st, MAp ro H st (A x) (B (f x)) u) : ArrowP ro H (PURE (ml_translator.Eq A x)) B f u := by
  rintro x' t s t' r ⟨⟨w, rfl, rfl, rfl, hw⟩, hs⟩
  obtain ⟨env, e, ho, hj⟩ := h t w hw s hs
  exact ⟨w, env, e, rfl, rfl, ho, hj⟩

theorem arrEqSt (h : MAp ro H st (A x) (B (f x)) u) :
    ArrowP ro H (EqSt (PURE (ml_translator.Eq A x)) st) B f u := by
  rintro x' t s t' r ⟨⟨rfl, w, rfl, rfl, rfl, hw⟩, hs⟩
  obtain ⟨env, e, ho, hj⟩ := h w hw s hs
  exact ⟨w, env, e, rfl, rfl, ho, hj⟩

/-- a pure function is a monadic function with a pure result -/
theorem pureMA {T : γ → v → Prop} {y : γ} (h : Ap P (T y) u) : MAp ro H st P (PURE T y) u := by
  intro w hw s hs
  obtain ⟨env, e, _, _, _, ho, _, _⟩ := h w hw s.refs s.ptr_eq_oracle
  refine ⟨env, e, ho, ?_⟩
  intro j
  have g : Eval env e (T y) := by
    intro rs po
    obtain ⟨env', e', m, q, z, ho', he, hz⟩ := h w hw rs po
    rw [ho] at ho'
    cases ho'
    exact ⟨z, m, q, he, hz⟩
  obtain ⟨s', r, t, k, he, hb, hf⟩ := Eval_IMP_PURE ro st H env e T y g _ (REFS_PRED_append j _ _ _ hs)
  exact ⟨t, s', r, k, he, hb, REFS_PRED_FRAME_remove_junk _ _ _ _ _ _ _ hf⟩
end Arrows

section Curry
variable {A : α → v → Prop} {B : β → v → Prop} {D : γ → v → Prop}

theorem arrP2 [Nonempty σ] [Nonempty β] {C : ml_monad_translator.H γ σ} {f : α → β → γ}
    (h : ∀ x st y, Ap (A x) (MAp ro H st (B y) (C (f x y))) u) :
    ArrowP ro H (PURE A) (ArrowM ro H (PURE B) C) f u :=
  arrP fun x _ => pureMA (ap_mono (apAll (ι := σ × β) fun i => h x i.1 i.2) fun _ hw => arrP fun y st => hw (st, y))

theorem arrP3 [Nonempty σ] [Nonempty β] [Nonempty γ] {C : ml_monad_translator.H δ σ} {f : α → β → γ → δ}
    (h : ∀ x st y z, Ap (A x) (Ap (B y) (MAp ro H st (D z) (C (f x y z)))) u) :
    ArrowP ro H (PURE A) (ArrowM ro H (PURE B) (ArrowM ro H (PURE D) C)) f u :=
  arrP fun x _ => pureMA (ap_mono (apAll (ι := σ × β × γ) fun i => h x i.1 i.2.1 i.2.2) fun _ hw =>
    arrP2 fun y st z => hw (st, y, z))

theorem arrE2 {C : ml_monad_translator.H γ σ} {f : α → β → γ} {x : α} {y : β}
    (h : Ap (A x) (MAp ro H st (B y) (C (f x y))) u) :
    ArrowP ro H (PURE (ml_translator.Eq A x)) (ArrowM ro H (EqSt (PURE (ml_translator.Eq B y)) st) C) f u :=
  arrEq fun _ => pureMA (ap_mono h fun _ hw => arrEqSt hw)

theorem arrE3 {C : ml_monad_translator.H δ σ} {f : α → β → γ → δ} {x : α} {y : β} {z : γ}
    (h : Ap (A x) (Ap (B y) (MAp ro H st (D z) (C (f x y z)))) u) :
    ArrowP ro H (PURE (ml_translator.Eq A x)) (ArrowM ro H (PURE (ml_translator.Eq B y))
      (ArrowM ro H (EqSt (PURE (ml_translator.Eq D z)) st) C)) f u :=
  arrEq fun _ => pureMA (ap_mono h fun _ hw => arrE2 hw)
end Curry

/-! evaluation in the monad -/

section Eval
variable {A : α → v → Prop} {B : β → v → Prop} {E : ε → v → Prop}

theorem retM {x : α} (h : Eval env e (A x)) : EvalM ro env st e (MONAD A E (st_ex_return x)) H :=
  EvalM_return ro env st A x e H E h

/-- results may be replaced by equal ones -/
theorem congrM {x y : M σ α ε} (h : EvalM ro env st e (MONAD A E x) H) (hx : x st = y st) :
    EvalM ro env st e (MONAD A E y) H := by
  intro s hs
  obtain ⟨s', r, t, k, he, hm, hf⟩ := h s hs
  refine ⟨s', r, t, k, he, ?_, hf⟩
  simp only [MONAD] at hm ⊢
  rw [← hx]
  exact hm

theorem ifM {p : Prop} (h : Eval env a (BOOL p)) (g : p → EvalM ro env st b Q H) (k : ¬p → EvalM ro env st c Q H) :
    EvalM ro env st (If a b c) Q H :=
  EvalM_If ro env st True p (¬p) p a b c (fun _ : Unit => Q) () () H ⟨fun _ => h, g, k⟩ ⟨trivial, fun h => h, fun h => h⟩

/-- a conditional of the program, for any decision procedure -/
theorem iteM {p : Prop} {i : Decidable p} {x y : M σ α ε} (h : Eval env a (BOOL p))
    (g : p → EvalM ro env st b (MONAD A E x) H) (k : ¬p → EvalM ro env st c (MONAD A E y) H) :
    EvalM ro env st (If a b c) (MONAD A E (@ite _ p i x y)) H :=
  ifM h (fun h => by rw [if_pos h]; exact g h) (fun h => by rw [if_neg h]; exact k h)

theorem letM (h : Eval env a P) (g : ∀ w, P w → EvalM ro (write n w env) st b Q H) :
    EvalM ro env st (Let (some n) a b) Q H :=
  EvalM_Let ro env st (fun _ : Unit => P) (fun _ : Unit => Q) (fun _ => ()) () n a b H ⟨h, g⟩

/-- a bind; the second part knows the result of the first -/
theorem bindW {x : M σ β ε} {f : β → M σ α ε} (h1 : EvalM ro env st a (MONAD B E x) H)
    (h2 : ∀ z w t, x st = (M_success z, t) → B z w → EvalM ro (write n w env) t b (MONAD A E (f z)) H) :
    EvalM ro env st (Let (some n) a b) (MONAD A E (st_ex_bind x f)) H :=
  EvalM_bind ro env st H A B E x f a b n True (fun z => (x st).1 = M_success z)
    ⟨fun _ => h1, fun z w hw hz => h2 z w _ (Prod.ext hz rfl) hw⟩ ⟨trivial, fun _ h => h⟩

theorem seqW {x : M σ β ε} {y : M σ α ε} (h1 : EvalM ro env st a (MONAD B E x) H)
    (h2 : ∀ z w t, x st = (M_success z, t) → B z w → EvalM ro (write n w env) t b (MONAD A E y) H) :
    EvalM ro env st (Let (some n) a b) (MONAD A E (st_ex_ignore_bind x y)) H := bindW h1 h2

theorem okI {x : M σ β ε} {y z : β} {s t : σ} (h : x st = (M_success y, s)) (g : x st = (M_success z, t)) :
    z = y ∧ t = s := by
  rw [h] at g
  cases g
  exact ⟨rfl, rfl⟩

theorem swapH {G G' : σ → hprop} {p : ffi_proj φ} (h : ∀ s, G s = G' s) (g : EvalM ro env st e Q (G, p)) :
    EvalM ro env st e Q (G', p) := by
  rw [show G' = G from (funext h).symm]
  exact g
end Eval

theorem starEmp (A : hprop) : STAR A emp = A := by rw [Aux.M6PartA.comm, Aux.M6PartA.zero]

theorem consL {n : «namespace».id mlstring mlstring} {x} (h : getName env.c n = some x) : lookup_cons n env = some x := by
  rw [← h, getName_eq]; rfl

theorem valL {n : «namespace».id mlstring mlstring} {x} (h : getName env.v n = some x) : nsLookup env.v n = some x := by
  rw [← h, getName_eq]

/-! exceptions -/

section Exn
variable {cn : «namespace».id mlstring mlstring} {k : Nat} {A : α → v → Prop} {B : β → v → Prop} {E : ε → v → Prop}

theorem raise0M {x : ε} {f : M σ α ε} (hE : E x (Conv (some (ExnStamp k)) [])) (hf : f st = (M_failure x, st))
    (hc : lookup_cons cn env = some (0, ExnStamp k)) :
    EvalM ro env st (Raise (Con (some cn) [])) (MONAD A E f) H := by
  refine EvalM_raise ro env st cn k E [] 0 x [] f A H ?_ hf rfl rfl hc ?_
  · intro vs hl _
    cases vs with
    | nil => exact hE
    | cons => simp [LENGTH] at hl
  · simp [LIST_CONJ, MAP, ZIP]

theorem raise1M {x : ε} {f : M σ α ε} (hE : ∀ w, P w → E x (Conv (some (ExnStamp k)) [w]))
    (hf : f st = (M_failure x, st)) (hc : lookup_cons cn env = some (1, ExnStamp k)) (h : Eval env e P) :
    EvalM ro env st (Raise (Con (some cn) [e])) (MONAD A E f) H := by
  refine EvalM_raise ro env st cn k E [P] 1 x [e] f A H ?_ hf rfl rfl hc ?_
  · intro vs hl hv
    rcases vs with _ | ⟨w, _ | _⟩ <;> simp [LENGTH] at hl
    exact hE w (hv _ (by simp [MAP, ZIP]))
  · intro p hp
    simp [MAP, ZIP] at hp
    rw [hp]
    exact h

theorem handle0M [Nonempty ε] {e0 : ε} {g x1 x2 : M σ α ε} {a1 : Prop} {a2 : σ → Prop}
    (hit : ∀ s t, x1 s = (M_failure e0, t) → g s = x2 t)
    (miss : ∀ s, (∀ t, x1 s ≠ (M_failure e0, t)) → g s = x1 s)
    (yes : ∀ w, E e0 w → w = Conv (some (ExnStamp k)) [])
    (no : ∀ x w, E x w → x ≠ e0 → ∃ vs j, w = Conv (some (ExnStamp j)) vs ∧ j ≠ k)
    (hc : lookup_cons cn env = some (0, ExnStamp k))
    (h1 : a1 → EvalM ro env st e (MONAD A E x1) H)
    (h2 : ∀ t, a2 t → EvalM ro env t e' (MONAD A E x2) H)
    (h3 : ∀ t, a1 ∧ (x1 st = (M_failure e0, t) → a2 t)) :
    EvalM ro env st (Handle e [(Pcon (some cn) [], e')]) (MONAD A E g) H := by
  refine EvalM_handle ro env st a1 e e' cn k (fun x => x = e0) (fun _ vs => vs = []) E (fun _ _ => g) x1
    (fun _ => x2) 0 (fun t _ => a2 t) [] A H ?_ ?_ ?_ ?_ trivial rfl hc ⟨h1, ?_⟩ ?_
  · rintro s _ t rfl h; exact hit s t h
  · intro s h; exact miss s fun t => h e0 t rfl
  · rintro _ w hw rfl; exact ⟨[], yes w hw, rfl, rfl⟩
  · intro x w hw hx; exact no x w hw hx
  · rintro t _ _ rfl ha; exact h2 t ha
  · intro t x
    refine ⟨(h3 t).1, ?_⟩
    rintro ⟨h, rfl⟩
    exact (h3 t).2 h

theorem handle1M [Nonempty β] {mk : β → ε} {names : List mlstring} {g x1 : M σ α ε} {x2 : β → M σ α ε}
    {a1 : Prop} {a2 : σ → β → Prop} (x3 : ε → M σ α ε) (hx : ∀ b, x3 (mk b) = x2 b)
    (hit : ∀ s b t, x1 s = (M_failure (mk b), t) → g s = x2 b t)
    (miss : ∀ s, (∀ b t, x1 s ≠ (M_failure (mk b), t)) → g s = x1 s)
    (yes : ∀ b w, E (mk b) w → ∃ u, w = Conv (some (ExnStamp k)) [u] ∧ B b u)
    (no : ∀ x w, E x w → (∀ b, x ≠ mk b) → ∃ vs j, w = Conv (some (ExnStamp j)) vs ∧ j ≠ k)
    (hd : ALL_DISTINCT names) (hl : LENGTH names = 1)
    (hc : lookup_cons cn env = some (1, ExnStamp k))
    (h1 : a1 → EvalM ro env st e (MONAD A E x1) H)
    (h2 : ∀ t b w, B b w → a2 t b → EvalM ro (ml_monad_translator.write_list names [w] env) t e' (MONAD A E (x2 b)) H)
    (h3 : ∀ t b, a1 ∧ (x1 st = (M_failure (mk b), t) → a2 t b)) :
    EvalM ro env st (Handle e [(Pcon (some cn) (MAP (fun x => Pvar x) names), e')]) (MONAD A E g) H := by
  haveI : Nonempty ε := ⟨mk (Classical.choice ‹Nonempty β›)⟩
  refine EvalM_handle ro env st a1 e e' cn k (fun x => ∃ b, x = mk b) (fun x vs => ∃ b w, x = mk b ∧ vs = [w] ∧ B b w)
    E (fun _ _ => g) x1 x3 1 (fun t x => ∀ b, x = mk b → a2 t b) names A H ?_ ?_ ?_ ?_ hd hl hc ⟨h1, ?_⟩ ?_
  · rintro s _ t ⟨b, rfl⟩ h; rw [hx]; exact hit s b t h
  · intro s h; exact miss s fun b t => h _ t ⟨b, rfl⟩
  · rintro _ w hw ⟨b, rfl⟩
    obtain ⟨u, rfl, hu⟩ := yes b w hw
    exact ⟨[u], rfl, ⟨b, u, rfl, rfl, hu⟩, rfl⟩
  · intro x w hw hn; exact no x w hw fun b hb => hn ⟨b, hb⟩
  · rintro t _ _ ⟨b, w, rfl, rfl, hw⟩ ha
    rw [hx]
    exact h2 t b w hw (ha b rfl)
  · intro t x
    refine ⟨(h3 t (Classical.choice ‹Nonempty β›)).1, ?_⟩
    rintro ⟨h, _⟩ b rfl
    exact (h3 t b).2 h
end Exn

/-! local state -/

section Local
variable {K : (σ → hprop) × ffi_proj Unit}

/-- one local function; later code only knows its specification -/
theorem letrecSt {T : v → Prop} {f x : mlstring} (h : T (Recclosure env [(f,x,e)] f))
    (g : ∀ w, T w → EvalSt (write f w env) st b P K) : EvalSt env st (Letrec [(f,x,e)] b) P K :=
  EvalSt_Letrec_Fun _ env b st P K (by simp [MAP, ALL_DISTINCT]) (g _ h)

theorem letfunSt {T : v → Prop} {x : mlstring} (h : T (Closure env x e))
    (g : ∀ w, T w → EvalSt (write n w env) st b P K) : EvalSt env st (Let (some n) (Fun x e) b) P K :=
  EvalSt_Let_Fun env n x e b st P K (g _ h)
end Local

end Aux.MCUPartA
