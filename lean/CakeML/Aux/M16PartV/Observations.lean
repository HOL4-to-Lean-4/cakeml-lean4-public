import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Encoders.X64.X64Target

noncomputable section
open Classical
namespace Aux.M16PartV
open HOL mlstring ast «namespace» semanticPrimitives ml_prog ml_translator ag32Prog x64_target
open ml_translator (Eval)
set_option maxHeartbeats 2000000

variable {S A B : Type} {E : S → sem_env v}

/-- A single expression reads the given value in each environment. -/
def Reads (E : S → sem_env v) (T : A → v → Prop) (f : S → A) :=
  ∃ e, ∀ s, Eval (E s) e (T (f s))

/-- A finite decision tree can dispatch to the continuation for the observed value. -/
def Obs (E : S → sem_env v) (f : S → A) :=
  ∀ k : A → exp, ∃ e, ∀ s Q, Eval (E s) (k (f s)) Q → Eval (E s) e Q

theorem Obs.map {f : S → A} (h : Obs E f) (g : A → B) :
    Obs E (fun s => g (f s)) := fun k => h (fun a => k (g a))

theorem Obs.pair {f : S → A} {g : S → B} (h : Obs E f) (j : Obs E g) :
    Obs E (fun s => (f s, g s)) := by
  intro k
  have t := fun a => j (fun b => k (a,b))
  obtain ⟨e, he⟩ := h (fun a => (t a).choose)
  exact ⟨e, fun s Q u => he s Q ((t _).choose_spec s Q u)⟩

theorem Obs.det {f : S → A} (h : Obs E f) (g : S → B)
    (d : ∀ s t, f s = f t → g s = g t) : Obs E g := by
  intro k
  let next := fun a => if ha : ∃ s, f s = a then k (g ha.choose) else Lit (IntLit 0)
  obtain ⟨e, he⟩ := h next
  refine ⟨e, fun s Q u => he s Q ?_⟩
  have hs : ∃ t, f t = f s := ⟨s,rfl⟩
  unfold next
  rw [dif_pos hs, d _ _ hs.choose_spec]
  exact u

theorem Obs.const (x : A) : Obs E (fun _ => x) := fun k => ⟨k x, fun _ _ h => h⟩

theorem Obs.test {p : S → Prop} (h : Reads E BOOL p) : Obs E p := by
  obtain ⟨e, he⟩ := h
  intro k
  refine ⟨If e (k True) (k False), fun s Q u => Aux.M5PartA.ifBool (he s) ?_ ?_⟩
  · intro hp
    rwa [← eq_true hp]
  · intro hp
    rwa [← eq_false hp]

theorem Obs.table {f : S → A} (xs : List A)
    (test : ∀ a ∈ xs, Reads E BOOL (fun s => f s = a)) (cover : ∀ s, f s ∈ xs) :
    Obs E f := by
  intro k
  suffices ∃ e, ∀ s, f s ∈ xs → ∀ Q, Eval (E s) (k (f s)) Q → Eval (E s) e Q by
    obtain ⟨e, he⟩ := this
    exact ⟨e, fun s => he s (cover s)⟩
  clear cover
  induction xs with
  | nil => exact ⟨Lit (IntLit 0), by simp⟩
  | cons a xs ih =>
    obtain ⟨e, he⟩ := test a (by simp)
    obtain ⟨r, hr⟩ := ih (fun b hb => test b (by simp [hb]))
    refine ⟨If e (k a) r, fun s hs Q u => Aux.M5PartA.ifBool (he s) ?_ ?_⟩
    · intro ha
      rwa [← ha]
    · intro ha
      exact hr s ((List.mem_cons.mp hs).resolve_left ha) Q u

theorem Reads.numEq {x y : S → Nat} (h : Reads E NUM x) (j : Reads E NUM y) :
    Obs E (fun s => x s = y s) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨r, hr⟩ := j
  exact Obs.test ⟨_, fun s => Eval_NUM_EQ _ e r _ _ (he s) (hr s)⟩

theorem Reads.intEq {x : S → Int} (h : Reads E INT x) (i : Int) :
    Obs E (fun s => x s = i) := by
  obtain ⟨e, he⟩ := h
  exact Obs.test ⟨_, fun s => Eval_INT_EQ _ e _ _ i (he s) (Eval_Val_INT _ _)⟩

theorem Reads.lt {x : S → Nat} (h : Reads E NUM x) (n : Nat) :
    Obs E (fun s => x s < n) := by
  obtain ⟨e, he⟩ := h
  exact Obs.test ⟨_, fun s => Eval_NUM_LESS _ e _ _ n (he s) (Eval_Val_NUM _ _)⟩

theorem Reads.bounded {x : S → Nat} (h : Reads E NUM x) (n : Nat) (hx : ∀ s, x s < n) :
    Obs E x := by
  obtain ⟨e, he⟩ := h
  apply Obs.table (List.range n)
  · exact fun a _ => ⟨_, fun s => Eval_NUM_EQ _ e _ _ a (he s) (Eval_Val_NUM _ _)⟩
  · exact fun s => List.mem_range.mpr (hx s)

theorem Reads.reg {x : S → Nat} (h : Reads E NUM x) :
    Obs E (fun s => min (x s) 16) := by
  obtain ⟨e, he⟩ := h
  apply Reads.bounded _ 17 (by intro s; omega)
  refine ⟨If (App (Test (Compare Lt) IntT) [e, Lit (IntLit 16)]) e (Lit (IntLit 16)), ?_⟩
  intro s
  dsimp only
  apply Aux.M5PartA.ifBool (Eval_NUM_LESS _ _ _ _ 16 (he s) (Eval_Val_NUM _ _))
  · intro h
    rw [Nat.min_eq_left (by omega)]
    exact he s
  · intro h
    rw [Nat.min_eq_right (by omega)]
    exact Eval_Val_NUM _ _

theorem Reads.wordObs {x : S → word A} (h : Reads E WORD x) (d : dimindex A ≤ 64) :
    Obs E x := by
  obtain ⟨e, he⟩ := h
  apply Obs.table (List.ofFn (fun i : Fin (2 ^ dimindex A) => (⟨i⟩ : word A)))
  · exact fun a _ => ⟨_, fun s => Eval_word_eq _ _ _ _ _ ⟨he s, Eval_Val_WORD _ a d⟩⟩
  · intro s
    exact List.mem_ofFn.mpr ⟨(x s).toFin, rfl⟩

theorem Reads.iword {x : S → Int} (h : Reads E INT x) (n : Nat) (hn : dimindex (Fin n) ≤ 64) :
    Obs E (fun s => (i2w (x s) : word (Fin n))) := by
  obtain ⟨e, he⟩ := h
  exact Reads.wordObs ⟨_, fun s => Eval_i2w _ e _ hn (he s)⟩ hn

theorem Reads.nword {x : S → Nat} (h : Reads E NUM x) (n : Nat) (hn : dimindex (Fin n) ≤ 64) :
    Obs E (fun s => (n2w (x s) : word (Fin n))) := by
  obtain ⟨e, he⟩ := h
  exact Reads.wordObs ⟨_, fun s => Eval_n2w _ e _ hn (he s)⟩ hn

theorem Obs.bind {x : S → A} {y : S → B} (h : Obs E x)
    (k : ∀ a, Obs (fun s : {s // x s = a} => E s.val) (fun s => y s.val)) :
    Obs E y := by
  intro next
  obtain ⟨e, he⟩ := h (fun a => (k a next).choose)
  exact ⟨e, fun s Q u => he s Q ((k _ next).choose_spec ⟨s,rfl⟩ Q u)⟩

theorem Reads.pull {D : Type} {x : S → A} {T : A → v → Prop} (h : Reads E T x)
    (f : D → S) : Reads (E ∘ f) T (x ∘ f) :=
  ⟨h.choose, fun s => h.choose_spec (f s)⟩

end Aux.M16PartV
