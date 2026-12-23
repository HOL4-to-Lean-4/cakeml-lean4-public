/-
  Auxiliary (part C of the saved certificates): recursion principles for curried recursive closures
  and evaluation rules for options, orderings, words and floats.
-/
import CakeML.Aux.M7PartE.Cert
import CakeML.Translator.StdPrelude
import CakeML.Characteristic.CfLetAuto

noncomputable section
open Classical
namespace Aux.MCUPartC
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps ml_prog
open ml_translator hiding Eq And
open std_prelude
open _root_.Aux.M7PartE

variable {α β γ δ ε ζ η : Type} {A : α → v → Prop} {B : β → v → Prop} {C : γ → v → Prop} {D : δ → v → Prop}
  {E : ε → v → Prop} {F : ζ → v → Prop} {G : η → v → Prop}
  {fs : List (mlstring × mlstring × exp)} {env : sem_env v} {k n1 n2 n3 n4 n5 n6 : mlstring} {e : exp}

/-! closures of several arguments -/

theorem funB {n : mlstring} {Q : β → v → Prop} (h : ∀ y u, B y u → Eval (write n u env) e (Q y)) :
    Eval env (Fun n e) (fun w => ∀ y, Ap (B y) (Q y) w) :=
  funA (A := B) (B := Q) (f := id) h

theorem recB {n : mlstring} {Q : α → v → Prop} (h1 : nodup (fs.map Prod.fst) = true)
    (h2 : findR k fs = some (n,e)) (h : ∀ x u, A x u → Eval (write n u (recEnv fs env)) e (Q x)) :
    ∀ x, Ap (A x) (Q x) (Recclosure env fs k) := fun x => recE h1 h2 (h x)

theorem rec1 {f : α → β} (μ : α → Nat) (P : α → Prop)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,e))
    (h : ∀ x, P x → (∀ x', μ x' < μ x → P x' → Ap (A x') (B (f x')) (Recclosure env fs k)) →
      ∀ u1, A x u1 → Eval (write n1 u1 (recEnv fs env)) e (B (f x))) :
    ∀ x, P x → Ap (A x) (B (f x)) (Recclosure env fs k) := by
  intro x
  generalize hm : μ x = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    intro hx
    subst hm
    exact recE h1 h2 (h x hx fun x' hl hx' => ih _ hl x' rfl hx')

theorem rec2 {f : α → β → γ} (μ : α → β → Nat) (P : α → β → Prop)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 e))
    (h : ∀ x y, P x y → (∀ x' y', μ x' y' < μ x y → P x' y' →
        Ap (A x') (Ap (B y') (C (f x' y'))) (Recclosure env fs k)) →
      ∀ u1 u2, A x u1 → B y u2 → Eval (write n2 u2 (write n1 u1 (recEnv fs env))) e (C (f x y))) :
    ∀ x y, P x y → ∀ u1 u2, A x u1 → B y u2 → Eval (write n2 u2 (write n1 u1 (recEnv fs env))) e (C (f x y)) := by
  intro x y
  generalize hm : μ x y = m
  induction m using Nat.strongRecOn generalizing x y with
  | ind m ih =>
    intro hx
    subst hm
    exact h x y hx fun x' y' hl hx' => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 =>
      ih _ hl x' y' rfl hx' u1 u2 hu1 hu2

theorem rec3 {f : α → β → γ → δ} (μ : α → β → γ → Nat) (P : α → β → γ → Prop)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 e)))
    (h : ∀ x y z, P x y z → (∀ x' y' z', μ x' y' z' < μ x y z → P x' y' z' →
        Ap (A x') (Ap (B y') (Ap (C z') (D (f x' y' z')))) (Recclosure env fs k)) →
      ∀ u1 u2 u3, A x u1 → B y u2 → C z u3 →
        Eval (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))) e (D (f x y z))) :
    ∀ x y z, P x y z → ∀ u1 u2 u3, A x u1 → B y u2 → C z u3 →
      Eval (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))) e (D (f x y z)) := by
  intro x y z
  generalize hm : μ x y z = m
  induction m using Nat.strongRecOn generalizing x y z with
  | ind m ih =>
    intro hx
    subst hm
    exact h x y z hx fun x' y' z' hl hx' => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => funE fun u3 hu3 =>
      ih _ hl x' y' z' rfl hx' u1 u2 u3 hu1 hu2 hu3

theorem rec4 {f : α → β → γ → δ → ε} (μ : α → β → γ → δ → Nat) (P : α → β → γ → δ → Prop)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 (Fun n4 e))))
    (h : ∀ x y z t, P x y z t → (∀ x' y' z' t', μ x' y' z' t' < μ x y z t → P x' y' z' t' →
        Ap (A x') (Ap (B y') (Ap (C z') (Ap (D t') (E (f x' y' z' t'))))) (Recclosure env fs k)) →
      ∀ u1 u2 u3 u4, A x u1 → B y u2 → C z u3 → D t u4 →
        Eval (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env))))) e (E (f x y z t))) :
    ∀ x y z t, P x y z t → ∀ u1 u2 u3 u4, A x u1 → B y u2 → C z u3 → D t u4 →
      Eval (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env))))) e (E (f x y z t)) := by
  intro x y z t
  generalize hm : μ x y z t = m
  induction m using Nat.strongRecOn generalizing x y z t with
  | ind m ih =>
    intro hx
    subst hm
    exact h x y z t hx fun x' y' z' t' hl hx' => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => funE fun u3 hu3 =>
      funE fun u4 hu4 => ih _ hl x' y' z' t' rfl hx' u1 u2 u3 u4 hu1 hu2 hu3 hu4

theorem rec5 {f : α → β → γ → δ → ε → ζ} (μ : α → β → γ → δ → ε → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 (Fun n4 (Fun n5 e)))))
    (h : ∀ x y z t r, (∀ x' y' z' t' r', μ x' y' z' t' r' < μ x y z t r →
        Ap (A x') (Ap (B y') (Ap (C z') (Ap (D t') (Ap (E r') (F (f x' y' z' t' r')))))) (Recclosure env fs k)) →
      ∀ u1 u2 u3 u4 u5, A x u1 → B y u2 → C z u3 → D t u4 → E r u5 →
        Eval (write n5 u5 (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))))) e
          (F (f x y z t r))) :
    ∀ x y z t r u1 u2 u3 u4 u5, A x u1 → B y u2 → C z u3 → D t u4 → E r u5 →
      Eval (write n5 u5 (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))))) e
        (F (f x y z t r)) := by
  intro x y z t r
  generalize hm : μ x y z t r = m
  induction m using Nat.strongRecOn generalizing x y z t r with
  | ind m ih =>
    subst hm
    exact h x y z t r fun x' y' z' t' r' hl => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => funE fun u3 hu3 =>
      funE fun u4 hu4 => funE fun u5 hu5 => ih _ hl x' y' z' t' r' rfl u1 u2 u3 u4 u5 hu1 hu2 hu3 hu4 hu5

theorem rec6 {f : α → β → γ → δ → ε → ζ → η} (μ : α → β → γ → δ → ε → ζ → Nat)
    (h1 : nodup (fs.map Prod.fst) = true)
    (h2 : findR k fs = some (n1,Fun n2 (Fun n3 (Fun n4 (Fun n5 (Fun n6 e))))))
    (h : ∀ x y z t r q, (∀ x' y' z' t' r' q', μ x' y' z' t' r' q' < μ x y z t r q →
        Ap (A x') (Ap (B y') (Ap (C z') (Ap (D t') (Ap (E r') (Ap (F q') (G (f x' y' z' t' r' q')))))))
          (Recclosure env fs k)) →
      ∀ u1 u2 u3 u4 u5 u6, A x u1 → B y u2 → C z u3 → D t u4 → E r u5 → F q u6 →
        Eval (write n6 u6 (write n5 u5 (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env))))))) e
          (G (f x y z t r q))) :
    ∀ x y z t r q u1 u2 u3 u4 u5 u6, A x u1 → B y u2 → C z u3 → D t u4 → E r u5 → F q u6 →
      Eval (write n6 u6 (write n5 u5 (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env))))))) e
        (G (f x y z t r q)) := by
  intro x y z t r q
  generalize hm : μ x y z t r q = m
  induction m using Nat.strongRecOn generalizing x y z t r q with
  | ind m ih =>
    subst hm
    exact h x y z t r q fun x' y' z' t' r' q' hl => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => funE fun u3 hu3 =>
      funE fun u4 hu4 => funE fun u5 hu5 => funE fun u6 hu6 =>
        ih _ hl x' y' z' t' r' q' rfl u1 u2 u3 u4 u5 u6 hu1 hu2 hu3 hu4 hu5 hu6

/-! the same with an `Arrow` as conclusion -/

theorem recA1 {f : α → β} (μ : α → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,e))
    (h : ∀ x, (∀ x', μ x' < μ x → Ap (A x') (B (f x')) (Recclosure env fs k)) →
      ∀ u1, A x u1 → Eval (write n1 u1 (recEnv fs env)) e (B (f x))) :
    Arrow A B f (Recclosure env fs k) :=
  fun x => rec1 μ (fun _ => True) h1 h2 (fun x _ ih => h x fun x' hl => ih x' hl trivial) x trivial

theorem recA2 {f : α → β → γ} (μ : α → β → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 e))
    (h : ∀ x y, (∀ x' y', μ x' y' < μ x y → Ap (A x') (Ap (B y') (C (f x' y'))) (Recclosure env fs k)) →
      ∀ u1 u2, A x u1 → B y u2 → Eval (write n2 u2 (write n1 u1 (recEnv fs env))) e (C (f x y))) :
    Arrow A (Arrow B C) f (Recclosure env fs k) := by
  have g := rec2 μ (fun _ _ => True) h1 h2 (fun x y _ ih => h x y fun x' y' hl => ih x' y' hl trivial)
  exact recB h1 h2 fun x u1 hu1 => funA fun y u2 hu2 => g x y trivial u1 u2 hu1 hu2

theorem recA3 {f : α → β → γ → δ} (μ : α → β → γ → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 e)))
    (h : ∀ x y z, (∀ x' y' z', μ x' y' z' < μ x y z →
        Ap (A x') (Ap (B y') (Ap (C z') (D (f x' y' z')))) (Recclosure env fs k)) →
      ∀ u1 u2 u3, A x u1 → B y u2 → C z u3 →
        Eval (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))) e (D (f x y z))) :
    Arrow A (Arrow B (Arrow C D)) f (Recclosure env fs k) := by
  have g := rec3 μ (fun _ _ _ => True) h1 h2 (fun x y z _ ih => h x y z fun x' y' z' hl => ih x' y' z' hl trivial)
  exact recB h1 h2 fun x u1 hu1 => funA fun y u2 hu2 => funA fun z u3 hu3 =>
    g x y z trivial u1 u2 u3 hu1 hu2 hu3

theorem recA4 {f : α → β → γ → δ → ε} (μ : α → β → γ → δ → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 (Fun n4 e))))
    (h : ∀ x y z t, (∀ x' y' z' t', μ x' y' z' t' < μ x y z t →
        Ap (A x') (Ap (B y') (Ap (C z') (Ap (D t') (E (f x' y' z' t'))))) (Recclosure env fs k)) →
      ∀ u1 u2 u3 u4, A x u1 → B y u2 → C z u3 → D t u4 →
        Eval (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env))))) e (E (f x y z t))) :
    Arrow A (Arrow B (Arrow C (Arrow D E))) f (Recclosure env fs k) := by
  have g := rec4 μ (fun _ _ _ _ => True) h1 h2
    (fun x y z t _ ih => h x y z t fun x' y' z' t' hl => ih x' y' z' t' hl trivial)
  exact recB h1 h2 fun x u1 hu1 => funA fun y u2 hu2 => funA fun z u3 hu3 => funA fun t u4 hu4 =>
    g x y z t trivial u1 u2 u3 u4 hu1 hu2 hu3 hu4

theorem recA5 {f : α → β → γ → δ → ε → ζ} (μ : α → β → γ → δ → ε → Nat)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 (Fun n4 (Fun n5 e)))))
    (h : ∀ x y z t r, (∀ x' y' z' t' r', μ x' y' z' t' r' < μ x y z t r →
        Ap (A x') (Ap (B y') (Ap (C z') (Ap (D t') (Ap (E r') (F (f x' y' z' t' r')))))) (Recclosure env fs k)) →
      ∀ u1 u2 u3 u4 u5, A x u1 → B y u2 → C z u3 → D t u4 → E r u5 →
        Eval (write n5 u5 (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))))) e
          (F (f x y z t r))) :
    Arrow A (Arrow B (Arrow C (Arrow D (Arrow E F)))) f (Recclosure env fs k) := by
  have g := rec5 μ h1 h2 h
  exact recB h1 h2 fun x u1 hu1 => funA fun y u2 hu2 => funA fun z u3 hu3 => funA fun t u4 hu4 =>
    funA fun r u5 hu5 => g x y z t r u1 u2 u3 u4 u5 hu1 hu2 hu3 hu4 hu5

theorem recA6 {f : α → β → γ → δ → ε → ζ → η} (μ : α → β → γ → δ → ε → ζ → Nat)
    (h1 : nodup (fs.map Prod.fst) = true)
    (h2 : findR k fs = some (n1,Fun n2 (Fun n3 (Fun n4 (Fun n5 (Fun n6 e))))))
    (h : ∀ x y z t r q, (∀ x' y' z' t' r' q', μ x' y' z' t' r' q' < μ x y z t r q →
        Ap (A x') (Ap (B y') (Ap (C z') (Ap (D t') (Ap (E r') (Ap (F q') (G (f x' y' z' t' r' q')))))))
          (Recclosure env fs k)) →
      ∀ u1 u2 u3 u4 u5 u6, A x u1 → B y u2 → C z u3 → D t u4 → E r u5 → F q u6 →
        Eval (write n6 u6 (write n5 u5 (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env))))))) e
          (G (f x y z t r q))) :
    Arrow A (Arrow B (Arrow C (Arrow D (Arrow E (Arrow F G))))) f (Recclosure env fs k) := by
  have g := rec6 μ h1 h2 h
  exact recB h1 h2 fun x u1 hu1 => funA fun y u2 hu2 => funA fun z u3 hu3 => funA fun t u4 hu4 =>
    funA fun r u5 hu5 => funA fun q u6 hu6 => g x y z t r q u1 u2 u3 u4 u5 u6 hu1 hu2 hu3 hu4 hu5 hu6

/-! the same with a precondition -/

theorem recP2 {f : α → β → γ} (μ : α → β → Nat) (P : α → β → Prop)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 e))
    (h : ∀ x y, P x y → (∀ x' y', μ x' y' < μ x y → P x' y' →
        Ap (A x') (Ap (B y') (C (f x' y'))) (Recclosure env fs k)) →
      ∀ u1 u2, A x u1 → B y u2 → Eval (write n2 u2 (write n1 u1 (recEnv fs env))) e (C (f x y))) :
    ∀ x y, P x y → Ap (A x) (Ap (B y) (C (f x y))) (Recclosure env fs k) :=
  fun x y hp => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => rec2 μ P h1 h2 h x y hp u1 u2 hu1 hu2

theorem recP3 {f : α → β → γ → δ} (μ : α → β → γ → Nat) (P : α → β → γ → Prop)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 e)))
    (h : ∀ x y z, P x y z → (∀ x' y' z', μ x' y' z' < μ x y z → P x' y' z' →
        Ap (A x') (Ap (B y') (Ap (C z') (D (f x' y' z')))) (Recclosure env fs k)) →
      ∀ u1 u2 u3, A x u1 → B y u2 → C z u3 →
        Eval (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env)))) e (D (f x y z))) :
    ∀ x y z, P x y z → Ap (A x) (Ap (B y) (Ap (C z) (D (f x y z)))) (Recclosure env fs k) :=
  fun x y z hp => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => funE fun u3 hu3 =>
    rec3 μ P h1 h2 h x y z hp u1 u2 u3 hu1 hu2 hu3

theorem recP4 {f : α → β → γ → δ → ε} (μ : α → β → γ → δ → Nat) (P : α → β → γ → δ → Prop)
    (h1 : nodup (fs.map Prod.fst) = true) (h2 : findR k fs = some (n1,Fun n2 (Fun n3 (Fun n4 e))))
    (h : ∀ x y z t, P x y z t → (∀ x' y' z' t', μ x' y' z' t' < μ x y z t → P x' y' z' t' →
        Ap (A x') (Ap (B y') (Ap (C z') (Ap (D t') (E (f x' y' z' t'))))) (Recclosure env fs k)) →
      ∀ u1 u2 u3 u4, A x u1 → B y u2 → C z u3 → D t u4 →
        Eval (write n4 u4 (write n3 u3 (write n2 u2 (write n1 u1 (recEnv fs env))))) e (E (f x y z t))) :
    ∀ x y z t, P x y z t → Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (E (f x y z t))))) (Recclosure env fs k) :=
  fun x y z t hp => recE h1 h2 fun u1 hu1 => funE fun u2 hu2 => funE fun u3 hu3 => funE fun u4 hu4 =>
    rec4 μ P h1 h2 h x y z t hp u1 u2 u3 u4 hu1 hu2 hu3 hu4

/-! `Eq` types -/

theorem eqA1 {f : α → β} {x : α} {u : v} (h : Ap (A x) (B (f x)) u) : Arrow (ml_translator.Eq A x) B f u := by
  rintro x' w ⟨rfl, hx⟩
  exact h w hx

theorem eqA2 {f : α → β → γ} {x : α} {y : β} {u : v} (h : Ap (A x) (Ap (B y) (C (f x y))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) C) f u := by
  rintro x' w ⟨rfl, hx⟩
  exact ap_mono h (fun w hw => eqA1 hw) w hx

theorem eqA3 {f : α → β → γ → δ} {x : α} {y : β} {z : γ} {u : v}
    (h : Ap (A x) (Ap (B y) (Ap (C z) (D (f x y z)))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) (Arrow (ml_translator.Eq C z) D)) f u := by
  rintro x' w ⟨rfl, hx⟩
  exact ap_mono h (fun w hw => eqA2 hw) w hx

theorem eqA4 {f : α → β → γ → δ → ε} {x : α} {y : β} {z : γ} {t : δ} {u : v}
    (h : Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (E (f x y z t))))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) (Arrow (ml_translator.Eq C z)
      (Arrow (ml_translator.Eq D t) E))) f u := by
  rintro x' w ⟨rfl, hx⟩
  exact ap_mono h (fun w hw => eqA3 hw) w hx

theorem eqA5 {f : α → β → γ → δ → ε → ζ} {x : α} {y : β} {z : γ} {t : δ} {r : ε} {u : v}
    (h : Ap (A x) (Ap (B y) (Ap (C z) (Ap (D t) (Ap (E r) (F (f x y z t r)))))) u) :
    Arrow (ml_translator.Eq A x) (Arrow (ml_translator.Eq B y) (Arrow (ml_translator.Eq C z)
      (Arrow (ml_translator.Eq D t) (Arrow (ml_translator.Eq E r) F)))) f u := by
  rintro x' w ⟨rfl, hx⟩
  exact ap_mono h (fun w hw => eqA4 hw) w hx

/-! constructors of the standard prelude -/

variable {a b : exp}

theorem noneE (h : getName env.c (Short (mlit "None")) = some (0,TypeStamp (mlit "None") 2 0)) :
    Eval env (Con (some (Short (mlit "None"))) []) (OPTION_TYPE A none) := con0 h rfl

theorem someE {x : α} (h : getName env.c (Short (mlit "Some")) = some (1,TypeStamp (mlit "Some") 2 1))
    (ha : Eval env a (A x)) : Eval env (Con (some (Short (mlit "Some"))) [a]) (OPTION_TYPE A (some x)) :=
  con1 h ha fun u hu => ⟨u,rfl,hu⟩

theorem lessE (h : getName env.c (Short (mlit "Less")) = some (0,TypeStamp (mlit "Less") 3 0)) :
    Eval env (Con (some (Short (mlit "Less"))) []) (ORDERING_TYPE .LESS) := con0 h rfl

theorem equalE (h : getName env.c (Short (mlit "Equal")) = some (0,TypeStamp (mlit "Equal") 3 1)) :
    Eval env (Con (some (Short (mlit "Equal"))) []) (ORDERING_TYPE .EQUAL) := con0 h rfl

theorem greaterE (h : getName env.c (Short (mlit "Greater")) = some (0,TypeStamp (mlit "Greater") 3 2)) :
    Eval env (Con (some (Short (mlit "Greater"))) []) (ORDERING_TYPE .GREATER) := con0 h rfl

theorem eqtE {x y : α} (hA : EqualityType A) (ha : Eval env a (A x)) (hb : Eval env b (A y)) :
    Eval env (App Equality [a,b]) (BOOL (x = y)) := Eval_Equality env a b A x y ⟨ha,hb⟩ hA

/-- comparison with the empty list needs no equality type -/
theorem eqNilE {xs : List α} (h : getName env.c (Short (mlit "[]")) = some (0,TypeStamp (mlit "[]") 1 0))
    (ha : Eval env a (LIST_TYPE A xs)) (hA : EqualityType A) :
    Eval env (App Equality [a,Con (some (Short (mlit "[]"))) []]) (BOOL (xs = [])) :=
  Eval_Equality env a _ (LIST_TYPE A) xs [] ⟨ha,nilE h⟩ (cfLetAuto.EqualityType_LIST_TYPE A hA)

macro_rules | `(tactic| cert_con) => `(tactic| exact noneE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| apply someE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| exact lessE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| exact equalE rfl)
macro_rules | `(tactic| cert_con) => `(tactic| exact greaterE rfl)

end Aux.MCUPartC
