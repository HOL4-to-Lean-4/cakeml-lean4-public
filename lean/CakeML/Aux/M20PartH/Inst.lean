import CakeML.Aux.M20PartH.Basic

open Classical HOL stackSem stackProps
open wordSem (Word word_loc)
noncomputable section
namespace Aux.M20PartH

variable {α β γ : Type}
def sim {A B : Type} (R : A → B → Prop) (x : Option A) (y : Option B) : Prop :=
  ∀ a, x = some a → ∃ b, y = some b ∧ R a b

theorem pureSim {A B : Type} {R : A → B → Prop} {a : A} {b : B} (h : R a b) :
    sim R (some a) (some b) := by
  rintro _ e
  cases e
  exact ⟨b,rfl,h⟩

theorem noSim {A B : Type} {R : A → B → Prop} {x : Option B} : sim R none x := by
  intro _ e; contradiction

theorem mapSim {A B C : Type} {R : B → C → Prop} {x : Option A} {f : A → B} {g : A → C}
    (h : ∀ a, R (f a) (g a)) : sim R (x.map f) (x.map g) := by
  cases x with
  | none => exact noSim
  | some a => exact pureSim (h a)

theorem bindSim {A B C : Type} {R : B → C → Prop} {x : Option A} {f : A → Option B} {g : A → Option C}
    (h : ∀ a, sim R (f a) (g a)) : sim R (x.bind f) (x.bind g) := by
  cases x with
  | none => exact noSim
  | some a => exact h a

variable {R : state α β γ → state α β γ → Prop} {s t : state α β γ} {k : Nat}
variable (hg : ∀ i, i < k → get_var i s = get_var i t)
  (hs : ∀ {u v : state α β γ} (i : Nat) (w : word_loc α), R u v → i < k → R (set_var i w u) (set_var i w v))
  (hr : R s t)

include hg hs hr in
theorem arithSim (a : asm.arith) (b : reg_bound_inst (.Arith a) k) :
    sim R (inst (.Arith a) s) (inst (.Arith a) t) := by
  cases a with
  | Binop op d r ri =>
    cases ri <;> simp only [reg_bound_inst] at b <;> obtain ⟨hd,hr1,hr2⟩ := b
    all_goals
      cases op <;> simp (disch := assumption) only [inst,assign,word_exp,hg,set_word,List.map_cons,List.map_nil]
      all_goals try (apply mapSim; intro v; exact hs _ _ hr hd)
      all_goals split
      all_goals apply mapSim; intro v; exact hs _ _ hr hd
  | Shift sh d r ri =>
    cases ri <;> simp only [reg_bound_inst] at b <;> obtain ⟨hd,hr1,hr2⟩ := b
    all_goals
      simp (disch := assumption) only [inst,assign,word_exp,hg,set_word,List.map_cons,List.map_nil]
      apply mapSim; intro v; exact hs _ _ hr hd
  | _ =>
    simp only [reg_bound_inst] at b
    repeat' (have hb := b.1; replace b := b.2)
    simp (disch := assumption) only [inst,get_vars,hg]
    split <;> try exact noSim
    all_goals
      try split
      all_goals
        first
        | exact noSim
        | apply pureSim; repeat' first | exact hr | apply hs | assumption

include hg hs hr in
theorem fpSim (hf : ∀ i, get_fp_var i s = get_fp_var i t)
    (hp : ∀ i v, R (set_fp_var i v s) (set_fp_var i v t))
    (a : asm.fp) (b : reg_bound_inst (.FP a) k) :
    sim R (inst (.FP a) s) (inst (.FP a) t) := by
  cases a <;> simp only [reg_bound_inst] at b
  all_goals
    try have b1 := b.1; have b2 := b.2
    simp (disch := assumption) only [inst,hf,hg]
    repeat' first
      | exact noSim
      | apply bindSim; intro v
      | apply mapSim; intro v
      | apply pureSim
      | exact hp _ _
      | exact hr
      | apply hs
      | assumption
      | split
  all_goals grind
end Aux.M20PartH
