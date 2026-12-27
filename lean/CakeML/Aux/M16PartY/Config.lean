import CakeML.Aux.M16PartY.Instruction

noncomputable section
namespace Aux.M16PartY
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog ml_translator Aux.M5PartA
open ml_translator (Eval)
open Classical
open riscv_target ag32Prog std_prelude

theorem realizeArrow {X Y : Type} {A : X → v → Prop} {B : Y → v → Prop} {f : X → Y}
    (h : ∀ a : exp, Plan (fun env q => ∃ x, Eval env a (A x) ∧ q = B (f x))) :
    ∃ u, Arrow A B f u := by
  obtain ⟨e, he⟩ := h (Var (Short (mlit "a")))
  refine ⟨Closure (context slots) (mlit "a") e, funIff.mp ?_⟩
  apply Eval_Fun
  intro w x hx
  refine he _ _ rfl ⟨x, varIff.mpr ⟨w, ?_, hx⟩, rfl⟩
  simp [write, context, nsEmpty, nsBind, nsLookup, ALOOKUP]

theorem encodeExists :
    ∃ u, Arrow ASM_ASM_TYPE (LIST_TYPE WORD) riscv_enc u :=
  realizeArrow planEncode

def valid (b : Sum asm.binop asm.cmp) (i : Int) :=
  (if b = Sum.inl asm.Sub then -int_of_num 2048 < i else -int_of_num 2048 ≤ i) ∧
    i ≤ int_of_num 2047

theorem validate (b : Sum asm.binop asm.cmp) :
    Plan (fun _ q => q = Arrow INT BOOL (valid b)) := by
  let n := mlit "i"
  let x := Var (Short n)
  let lo := Lit (IntLit (-int_of_num 2048))
  let hi := Lit (IntLit (int_of_num 2047))
  let low := if b = Sum.inl asm.Sub then App (Test (Compare Lt) IntT) [lo,x]
             else App (Test (Compare Leq) IntT) [lo,x]
  refine ⟨Fun n (If low (App (Test (Compare Leq) IntT) [x,hi]) False_ast), ?_⟩
  rintro env q _ rfl
  apply Eval_Fun
  intro w i hw
  have hx : Eval (write n w env) x (INT i) := by
    apply varIff.mpr
    refine ⟨w, ?_, hw⟩
    simp only [write]
    cases env.v
    simp [nsBind, nsLookup, ALOOKUP]
  have hl : Eval (write n w env) low (BOOL
      (if b = Sum.inl asm.Sub then -int_of_num 2048 < i else -int_of_num 2048 ≤ i)) := by
    unfold low
    split
    · exact Eval_INT_LESS _ _ _ _ _ (Eval_Val_INT _ _) hx
    · exact Eval_INT_LESS_EQ _ _ _ _ _ (Eval_Val_INT _ _) hx
  apply ifBool hl
  · intro h
    rw [valid, and_iff_right h]
    exact Eval_INT_LESS_EQ _ _ _ _ _ hx (Eval_Val_INT _ _)
  · intro h
    simp only [valid, h, false_and]
    exact Eval_Val_BOOL_F _

theorem validExists :
    ∃ u, Arrow (SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) (Arrow INT BOOL) valid u := by
  apply realizeArrow
  intro a
  apply onSum a (fun b _ q => q = Arrow INT BOOL (valid b))
  · intro x
    apply onBin x (fun op _ q => q = Arrow INT BOOL (valid (.inl op)))
    all_goals apply validate
  · intro x
    apply onCmp x (fun op _ q => q = Arrow INT BOOL (valid (.inr op)))
    all_goals apply validate

theorem configExists : ∃ u, ASM_ASM_CONFIG_TYPE riscv_config u := by
  obtain ⟨e, he⟩ := encodeExists
  obtain ⟨f, hf⟩ := validExists
  let p (x y : Int) := PAIR_v INT_v INT_v (x,y)
  have hp (x y : Int) : PAIR_TYPE INT INT (x,y) (p x y) := ⟨_,_,rfl,rfl,rfl⟩
  have hn (xs : List Nat) : LIST_TYPE NUM xs (LIST_v NUM_v xs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ⟨_,_,rfl,rfl,ih⟩
  unfold riscv_config
  simp only [ASM_ASM_CONFIG_TYPE, ASM_ARCHITECTURE_TYPE, OPTION_TYPE]
  exact ⟨_, _, e, _, _, _, _, _, _, _, f, _, _, _, _, _, _, rfl, rfl, he, rfl, rfl,
    ⟨_, rfl, rfl⟩, hn _, rfl, rfl, rfl, hf, hp _ _, hp _ _, hp _ _, hp _ _, hp _ _, hp _ _⟩

end Aux.M16PartY
