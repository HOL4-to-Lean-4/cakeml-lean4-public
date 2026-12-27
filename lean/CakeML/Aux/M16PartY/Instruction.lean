import CakeML.Aux.M16PartY.Observe
import CakeML.Compiler.Encoders.Riscv.RiscvTarget

noncomputable section
namespace Aux.M16PartY
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog ml_translator Aux.M5PartA
open ml_translator (Eval)
open Classical
open riscv_target

theorem planEncodeInstSkip :
    Plan (fun _ q => q = output (riscv_enc (.Inst (.Skip)))) := by
  exact bytesPlan _

theorem planEncodeInstConst (e0 e1 : exp) :
    Plan (fun env q => ∃ x0 x1,
      Eval env e0 (NUM x0) ∧ Eval env e1 (INT x1) ∧ q = output (riscv_enc (.Inst (.Const x0 x1)))) := by
  let A := fun (x : Nat × Int) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (INT x.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Int => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeImm e1 (fun x : Nat × Int => x.2) (A := A) (fun _ _ h => h.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Const x.1 x.2))) := by
    apply (s0.pair s1).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, h0, h1, rfl⟩
  exact ⟨(x0, x1), ⟨h0, h1⟩, rfl⟩

theorem planEncodeInstArithBinopRegOp (op : asm.binop) (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ q = output (riscv_enc (.Inst (.Arith (.Binop op x1 x2 (.Reg x0)))))) := by
  let A := fun (x : Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat => x.2.2) (A := A) (fun _ _ h => h.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.Binop op x.2.1 x.2.2 (.Reg x.1))))) := by
    apply (s0.pair (s1.pair s2)).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  exact ⟨(x0, x1, x2), ⟨h0, h1, h2⟩, rfl⟩

theorem planEncodeInstArithBinopImmOp (op : asm.binop) (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (INT x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ q = output (riscv_enc (.Inst (.Arith (.Binop op x1 x2 (.Imm x0)))))) := by
  let A := fun (x : Int × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (INT x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2)
  have s0 := seeImm e0 (fun x : Int × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Int × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Int × Nat × Nat => x.2.2) (A := A) (fun _ _ h => h.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.Binop op x.2.1 x.2.2 (.Imm x.1))))) := by
    apply (s0.pair (s1.pair s2)).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    cases op <;> simp only [riscv_ast, h.1, h.2.1, h.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  exact ⟨(x0, x1, x2), ⟨h0, h1, h2⟩, rfl⟩

theorem planEncodeInstArithShiftRegOp (op : ast.shift) (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ q = output (riscv_enc (.Inst (.Arith (.Shift op x1 x2 (.Reg x0)))))) := by
  let A := fun (x : Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat => x.2.2) (A := A) (fun _ _ h => h.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.Shift op x.2.1 x.2.2 (.Reg x.1))))) := by
    apply (s0.pair (s1.pair s2)).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  exact ⟨(x0, x1, x2), ⟨h0, h1, h2⟩, rfl⟩

theorem planEncodeInstArithShiftImmOp (op : ast.shift) (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (INT x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ q = output (riscv_enc (.Inst (.Arith (.Shift op x1 x2 (.Imm x0)))))) := by
  let A := fun (x : Int × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (INT x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2)
  have s0 := seeShift e0 (fun x : Int × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Int × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Int × Nat × Nat => x.2.2) (A := A) (fun _ _ h => h.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.Shift op x.2.1 x.2.2 (.Imm x.1))))) := by
    apply (s0.pair (s1.pair s2)).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.2.1, h.2.2, h.1.1, h.1.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  exact ⟨(x0, x1, x2), ⟨h0, h1, h2⟩, rfl⟩

theorem planEncodeInstArithDiv (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ q = output (riscv_enc (.Inst (.Arith (.Div x0 x1 x2))))) := by
  let A := fun (x : Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat => x.2.2) (A := A) (fun _ _ h => h.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.Div x.1 x.2.1 x.2.2)))) := by
    apply (s0.pair (s1.pair s2)).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  exact ⟨(x0, x1, x2), ⟨h0, h1, h2⟩, rfl⟩

theorem planEncodeInstArithLongMul (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.LongMul x0 x1 x2 x3))))) := by
  let A := fun (x : Nat × Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2.1) ∧ Eval env e3 (NUM x.2.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat × Nat => x.2.2.1) (A := A) (fun _ _ h => h.2.2.1)
  have s3 := seeReg (α := Fin 5) e3 (fun x : Nat × Nat × Nat × Nat => x.2.2.2) (A := A) (fun _ _ h => h.2.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.LongMul x.1 x.2.1 x.2.2.1 x.2.2.2)))) := by
    apply (s0.pair (s1.pair (s2.pair s3))).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2.1, h.2.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, rfl⟩
  exact ⟨(x0, x1, x2, x3), ⟨h0, h1, h2, h3⟩, rfl⟩

theorem planEncodeInstArithLongDiv (e0 e1 e2 e3 e4 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3 x4,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ Eval env e4 (NUM x4) ∧ q = output (riscv_enc (.Inst (.Arith (.LongDiv x0 x1 x2 x3 x4))))) := by
  apply (bytesPlan (C LIST_BIND riscv_encode riscv_encode_fail)).map
  rintro env q ⟨x0, x1, x2, x3, x4, h0, h1, h2, h3, h4, rfl⟩
  rfl

theorem planEncodeInstArithAddCarry (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.AddCarry x0 x1 x2 x3))))) := by
  let A := fun (x : Nat × Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2.1) ∧ Eval env e3 (NUM x.2.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat × Nat => x.2.2.1) (A := A) (fun _ _ h => h.2.2.1)
  have s3 := seeReg (α := Fin 5) e3 (fun x : Nat × Nat × Nat × Nat => x.2.2.2) (A := A) (fun _ _ h => h.2.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.AddCarry x.1 x.2.1 x.2.2.1 x.2.2.2)))) := by
    apply (s0.pair (s1.pair (s2.pair s3))).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2.1, h.2.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, rfl⟩
  exact ⟨(x0, x1, x2, x3), ⟨h0, h1, h2, h3⟩, rfl⟩

theorem planEncodeInstArithAddOverflow (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.AddOverflow x0 x1 x2 x3))))) := by
  let A := fun (x : Nat × Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2.1) ∧ Eval env e3 (NUM x.2.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat × Nat => x.2.2.1) (A := A) (fun _ _ h => h.2.2.1)
  have s3 := seeReg (α := Fin 5) e3 (fun x : Nat × Nat × Nat × Nat => x.2.2.2) (A := A) (fun _ _ h => h.2.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.AddOverflow x.1 x.2.1 x.2.2.1 x.2.2.2)))) := by
    apply (s0.pair (s1.pair (s2.pair s3))).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2.1, h.2.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, rfl⟩
  exact ⟨(x0, x1, x2, x3), ⟨h0, h1, h2, h3⟩, rfl⟩

theorem planEncodeInstArithSubOverflow (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.SubOverflow x0 x1 x2 x3))))) := by
  let A := fun (x : Nat × Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2.1) ∧ Eval env e3 (NUM x.2.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat × Nat => x.2.2.1) (A := A) (fun _ _ h => h.2.2.1)
  have s3 := seeReg (α := Fin 5) e3 (fun x : Nat × Nat × Nat × Nat => x.2.2.2) (A := A) (fun _ _ h => h.2.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.SubOverflow x.1 x.2.1 x.2.2.1 x.2.2.2)))) := by
    apply (s0.pair (s1.pair (s2.pair s3))).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2.1, h.2.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, rfl⟩
  exact ⟨(x0, x1, x2, x3), ⟨h0, h1, h2, h3⟩, rfl⟩

theorem planEncodeInstArithIMul (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.IMul x0 x1 x2 x3))))) := by
  let A := fun (x : Nat × Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2.1) ∧ Eval env e3 (NUM x.2.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat × Nat => x.2.2.1) (A := A) (fun _ _ h => h.2.2.1)
  have s3 := seeReg (α := Fin 5) e3 (fun x : Nat × Nat × Nat × Nat => x.2.2.2) (A := A) (fun _ _ h => h.2.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.IMul x.1 x.2.1 x.2.2.1 x.2.2.2)))) := by
    apply (s0.pair (s1.pair (s2.pair s3))).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2.1, h.2.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, rfl⟩
  exact ⟨(x0, x1, x2, x3), ⟨h0, h1, h2, h3⟩, rfl⟩

theorem planEncodeInstArithIDiv (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.IDiv x0 x1 x2 x3))))) := by
  let A := fun (x : Nat × Nat × Nat × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (NUM x.2.2.1) ∧ Eval env e3 (NUM x.2.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Nat × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Nat × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Nat × Nat × Nat => x.2.2.1) (A := A) (fun _ _ h => h.2.2.1)
  have s3 := seeReg (α := Fin 5) e3 (fun x : Nat × Nat × Nat × Nat => x.2.2.2) (A := A) (fun _ _ h => h.2.2.2)
  have s4 := seeEqual e0 e2 (fun x => x.1) (fun x => x.2.2.1) (A := A) (fun _ _ h => h.1) (fun _ _ h => h.2.2.1)
  have s5 := seeEqual e0 e3 (fun x => x.1) (fun x => x.2.2.2) (A := A) (fun _ _ h => h.1) (fun _ _ h => h.2.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Arith (.IDiv x.1 x.2.1 x.2.2.1 x.2.2.2)))) := by
    apply (s0.pair (s1.pair (s2.pair (s3.pair (s4.pair s5))))).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, rfl⟩
  exact ⟨(x0, x1, x2, x3), ⟨h0, h1, h2, h3⟩, rfl⟩

theorem planEncodeInstMemAddrOp (op : asm.memop) (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (NUM x0) ∧ Eval env e1 (INT x1) ∧ Eval env e2 (NUM x2) ∧ q = output (riscv_enc (.Inst (.Mem op x2 (.Addr x0 x1))))) := by
  let A := fun (x : Nat × Int × Nat) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (INT x.2.1) ∧ Eval env e2 (NUM x.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Int × Nat => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeImm e1 (fun x : Nat × Int × Nat => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeReg (α := Fin 5) e2 (fun x : Nat × Int × Nat => x.2.2) (A := A) (fun _ _ h => h.2.2)
  have seen : Seen A (fun x => riscv_ast (.Inst (.Mem op x.2.2 (.Addr x.1 x.2.1)))) := by
    apply (s0.pair (s1.pair s2)).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  exact ⟨(x0, x1, x2), ⟨h0, h1, h2⟩, rfl⟩

theorem planEncodeInstFP (e0 : exp) :
    Plan (fun env q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_FP_TYPE x0) ∧ q = output (riscv_enc (.Inst (.FP x0)))) := by
  apply (bytesPlan (C LIST_BIND riscv_encode riscv_encode_fail)).map
  rintro env q ⟨x0, h0, rfl⟩
  rfl

theorem planEncodeJump (e0 : exp) :
    Plan (fun env q => ∃ x0,
      Eval env e0 (INT x0) ∧ q = output (riscv_enc (.Jump x0))) := by
  let A := fun (x : Int) (env : sem_env v) =>
    Eval env e0 (INT x)
  have s0 := seeImm e0 (fun x : Int => x) (A := A) (fun _ _ h => h)
  have seen : Seen A (fun x => riscv_ast (.Jump x)) := by
    apply s0.of_eq
    intro x y h
    simp only [riscv_ast, h]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, h0, rfl⟩
  exact ⟨x0, h0, rfl⟩

theorem planEncodeJumpCmpRegOp (op : asm.cmp) (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (INT x2) ∧ q = output (riscv_enc (.JumpCmp op x1 (.Reg x0) x2))) := by
  let A := fun (x : Nat × Nat × Int) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (INT x.2.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Nat × Int => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Nat × Nat × Int => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeImm e2 (fun x : Nat × Nat × Int => x.2.2) (A := A) (fun _ _ h => h.2.2)
  have seen : Seen A (fun x => riscv_ast (.JumpCmp op x.2.1 (.Reg x.1) x.2.2)) := by
    apply (s0.pair (s1.pair s2)).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  exact ⟨(x0, x1, x2), ⟨h0, h1, h2⟩, rfl⟩

theorem planEncodeJumpCmpImmOp (op : asm.cmp) (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (INT x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (INT x2) ∧ q = output (riscv_enc (.JumpCmp op x1 (.Imm x0) x2))) := by
  let A := fun (x : Int × Nat × Int) (env : sem_env v) =>
    Eval env e0 (INT x.1) ∧ Eval env e1 (NUM x.2.1) ∧ Eval env e2 (INT x.2.2)
  have s0 := seeImm e0 (fun x : Int × Nat × Int => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeReg (α := Fin 5) e1 (fun x : Int × Nat × Int => x.2.1) (A := A) (fun _ _ h => h.2.1)
  have s2 := seeImm e2 (fun x : Int × Nat × Int => x.2.2) (A := A) (fun _ _ h => h.2.2)
  have seen : Seen A (fun x => riscv_ast (.JumpCmp op x.2.1 (.Imm x.1) x.2.2)) := by
    apply (s0.pair (s1.pair s2)).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2.1, h.2.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  exact ⟨(x0, x1, x2), ⟨h0, h1, h2⟩, rfl⟩

theorem planEncodeCall (e0 : exp) :
    Plan (fun env q => ∃ x0,
      Eval env e0 (INT x0) ∧ q = output (riscv_enc (.Call x0))) := by
  let A := fun (x : Int) (env : sem_env v) =>
    Eval env e0 (INT x)
  have s0 := seeImm e0 (fun x : Int => x) (A := A) (fun _ _ h => h)
  have seen : Seen A (fun x => riscv_ast (.Call x)) := by
    apply s0.of_eq
    intro x y h
    simp only [riscv_ast, h]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, h0, rfl⟩
  exact ⟨x0, h0, rfl⟩

theorem planEncodeJumpReg (e0 : exp) :
    Plan (fun env q => ∃ x0,
      Eval env e0 (NUM x0) ∧ q = output (riscv_enc (.JumpReg x0))) := by
  let A := fun (x : Nat) (env : sem_env v) =>
    Eval env e0 (NUM x)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat => x) (A := A) (fun _ _ h => h)
  have seen : Seen A (fun x => riscv_ast (.JumpReg x)) := by
    apply s0.of_eq
    intro x y h
    simp only [riscv_ast, h]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, h0, rfl⟩
  exact ⟨x0, h0, rfl⟩

theorem planEncodeLoc (e0 e1 : exp) :
    Plan (fun env q => ∃ x0 x1,
      Eval env e0 (NUM x0) ∧ Eval env e1 (INT x1) ∧ q = output (riscv_enc (.Loc x0 x1))) := by
  let A := fun (x : Nat × Int) (env : sem_env v) =>
    Eval env e0 (NUM x.1) ∧ Eval env e1 (INT x.2)
  have s0 := seeReg (α := Fin 5) e0 (fun x : Nat × Int => x.1) (A := A) (fun _ _ h => h.1)
  have s1 := seeImm e1 (fun x : Nat × Int => x.2) (A := A) (fun _ _ h => h.2)
  have seen : Seen A (fun x => riscv_ast (.Loc x.1 x.2)) := by
    apply (s0.pair s1).of_eq
    intro x y h
    simp only [Prod.mk.injEq] at h
    simp only [riscv_ast, h.1, h.2]
  apply (emit seen (C LIST_BIND riscv_encode)).map
  rintro env q ⟨x0, x1, h0, h1, rfl⟩
  exact ⟨(x0, x1), ⟨h0, h1⟩, rfl⟩

theorem planEncodeInstArithBinopReg (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (ag32Prog.ASM_BINOP_TYPE x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Binop x1 x2 x3 (.Reg x0)))))) := by
  refine Plan.map (onBin e1 (fun z env q => ∃ x0 x2 x3, Eval env e0 (NUM x0) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Binop z x2 x3 (.Reg x0))))))
    (planEncodeInstArithBinopRegOp .Add e0 e2 e3)
    (planEncodeInstArithBinopRegOp .Sub e0 e2 e3)
    (planEncodeInstArithBinopRegOp .And e0 e2 e3)
    (planEncodeInstArithBinopRegOp .Or e0 e2 e3)
    (planEncodeInstArithBinopRegOp .Xor e0 e2 e3)) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x1, h1, ⟨x0, x2, x3, h0, h2, h3, hq⟩⟩

theorem planEncodeInstArithBinopImm (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (INT x0) ∧ Eval env e1 (ag32Prog.ASM_BINOP_TYPE x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Binop x1 x2 x3 (.Imm x0)))))) := by
  refine Plan.map (onBin e1 (fun z env q => ∃ x0 x2 x3, Eval env e0 (INT x0) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Binop z x2 x3 (.Imm x0))))))
    (planEncodeInstArithBinopImmOp .Add e0 e2 e3)
    (planEncodeInstArithBinopImmOp .Sub e0 e2 e3)
    (planEncodeInstArithBinopImmOp .And e0 e2 e3)
    (planEncodeInstArithBinopImmOp .Or e0 e2 e3)
    (planEncodeInstArithBinopImmOp .Xor e0 e2 e3)) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x1, h1, ⟨x0, x2, x3, h0, h2, h3, hq⟩⟩

theorem planEncodeInstArithBinop (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (ag32Prog.ASM_BINOP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (ag32Prog.ASM_REG_IMM_TYPE x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Binop x0 x1 x2 x3))))) := by
  refine Plan.map (onReg e3 (fun z env q => ∃ x0 x1 x2, Eval env e0 (ag32Prog.ASM_BINOP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ q = output (riscv_enc (.Inst (.Arith (.Binop x0 x1 x2 z)))))
    (fun t0 => Plan.map (planEncodeInstArithBinopReg t0 e0 e1 e2)
      (by rintro env q ⟨z0, g0, ⟨x0, x1, x2, h0, h1, h2, hq⟩⟩; exact ⟨z0, x0, x1, x2, g0, h0, h1, h2, hq⟩))
    (fun t0 => Plan.map (planEncodeInstArithBinopImm t0 e0 e1 e2)
      (by rintro env q ⟨z0, g0, ⟨x0, x1, x2, h0, h1, h2, hq⟩⟩; exact ⟨z0, x0, x1, x2, g0, h0, h1, h2, hq⟩))) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x3, h3, ⟨x0, x1, x2, h0, h1, h2, hq⟩⟩

theorem planEncodeInstArithShiftReg (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (AstProg.SHIFT_TYPE x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Shift x1 x2 x3 (.Reg x0)))))) := by
  refine Plan.map (onShift e1 (fun z env q => ∃ x0 x2 x3, Eval env e0 (NUM x0) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Shift z x2 x3 (.Reg x0))))))
    (planEncodeInstArithShiftRegOp .Lsl e0 e2 e3)
    (planEncodeInstArithShiftRegOp .Lsr e0 e2 e3)
    (planEncodeInstArithShiftRegOp .Asr e0 e2 e3)
    (planEncodeInstArithShiftRegOp .Ror e0 e2 e3)) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x1, h1, ⟨x0, x2, x3, h0, h2, h3, hq⟩⟩

theorem planEncodeInstArithShiftImm (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (INT x0) ∧ Eval env e1 (AstProg.SHIFT_TYPE x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Shift x1 x2 x3 (.Imm x0)))))) := by
  refine Plan.map (onShift e1 (fun z env q => ∃ x0 x2 x3, Eval env e0 (INT x0) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Shift z x2 x3 (.Imm x0))))))
    (planEncodeInstArithShiftImmOp .Lsl e0 e2 e3)
    (planEncodeInstArithShiftImmOp .Lsr e0 e2 e3)
    (planEncodeInstArithShiftImmOp .Asr e0 e2 e3)
    (planEncodeInstArithShiftImmOp .Ror e0 e2 e3)) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x1, h1, ⟨x0, x2, x3, h0, h2, h3, hq⟩⟩

theorem planEncodeInstArithShift (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (AstProg.SHIFT_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (ag32Prog.ASM_REG_IMM_TYPE x3) ∧ q = output (riscv_enc (.Inst (.Arith (.Shift x0 x1 x2 x3))))) := by
  refine Plan.map (onReg e3 (fun z env q => ∃ x0 x1 x2, Eval env e0 (AstProg.SHIFT_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ q = output (riscv_enc (.Inst (.Arith (.Shift x0 x1 x2 z)))))
    (fun t0 => Plan.map (planEncodeInstArithShiftReg t0 e0 e1 e2)
      (by rintro env q ⟨z0, g0, ⟨x0, x1, x2, h0, h1, h2, hq⟩⟩; exact ⟨z0, x0, x1, x2, g0, h0, h1, h2, hq⟩))
    (fun t0 => Plan.map (planEncodeInstArithShiftImm t0 e0 e1 e2)
      (by rintro env q ⟨z0, g0, ⟨x0, x1, x2, h0, h1, h2, hq⟩⟩; exact ⟨z0, x0, x1, x2, g0, h0, h1, h2, hq⟩))) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x3, h3, ⟨x0, x1, x2, h0, h1, h2, hq⟩⟩

theorem planEncodeInstArith (e0 : exp) :
    Plan (fun env q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_ARITH_TYPE x0) ∧ q = output (riscv_enc (.Inst (.Arith x0)))) := by
  refine Plan.map (onArith e0 (fun z env q => q = output (riscv_enc (.Inst (.Arith z))))
    (fun t0 t1 t2 t3 => planEncodeInstArithBinop t0 t1 t2 t3)
    (fun t0 t1 t2 t3 => planEncodeInstArithShift t0 t1 t2 t3)
    (fun t0 t1 t2 => planEncodeInstArithDiv t0 t1 t2)
    (fun t0 t1 t2 t3 => planEncodeInstArithLongMul t0 t1 t2 t3)
    (fun t0 t1 t2 t3 t4 => planEncodeInstArithLongDiv t0 t1 t2 t3 t4)
    (fun t0 t1 t2 t3 => planEncodeInstArithAddCarry t0 t1 t2 t3)
    (fun t0 t1 t2 t3 => planEncodeInstArithAddOverflow t0 t1 t2 t3)
    (fun t0 t1 t2 t3 => planEncodeInstArithSubOverflow t0 t1 t2 t3)
    (fun t0 t1 t2 t3 => planEncodeInstArithIMul t0 t1 t2 t3)
    (fun t0 t1 t2 t3 => planEncodeInstArithIDiv t0 t1 t2 t3)) ?_
  rintro env q ⟨x0, h0, hq⟩
  exact ⟨x0, h0, hq⟩

theorem planEncodeInstMemAddr (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (INT x1) ∧ Eval env e2 (ag32Prog.ASM_MEMOP_TYPE x2) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Mem x2 x3 (.Addr x0 x1))))) := by
  refine Plan.map (onMem e2 (fun z env q => ∃ x0 x1 x3, Eval env e0 (NUM x0) ∧ Eval env e1 (INT x1) ∧ Eval env e3 (NUM x3) ∧ q = output (riscv_enc (.Inst (.Mem z x3 (.Addr x0 x1)))))
    (planEncodeInstMemAddrOp .Load e0 e1 e3)
    (planEncodeInstMemAddrOp .Load8 e0 e1 e3)
    (planEncodeInstMemAddrOp .Load16 e0 e1 e3)
    (planEncodeInstMemAddrOp .Load32 e0 e1 e3)
    (planEncodeInstMemAddrOp .Store e0 e1 e3)
    (planEncodeInstMemAddrOp .Store8 e0 e1 e3)
    (planEncodeInstMemAddrOp .Store16 e0 e1 e3)
    (planEncodeInstMemAddrOp .Store32 e0 e1 e3)) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x2, h2, ⟨x0, x1, x3, h0, h1, h3, hq⟩⟩

theorem planEncodeInstMem (e0 e1 e2 : exp) :
    Plan (fun env q => ∃ x0 x1 x2,
      Eval env e0 (ag32Prog.ASM_MEMOP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (ag32Prog.ASM_ADDR_TYPE x2) ∧ q = output (riscv_enc (.Inst (.Mem x0 x1 x2)))) := by
  refine Plan.map (onAddr e2 (fun z env q => ∃ x0 x1, Eval env e0 (ag32Prog.ASM_MEMOP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ q = output (riscv_enc (.Inst (.Mem x0 x1 z))))
    (fun t0 t1 => Plan.map (planEncodeInstMemAddr t0 t1 e0 e1)
      (by rintro env q ⟨z0, z1, g0, g1, ⟨x0, x1, h0, h1, hq⟩⟩; exact ⟨z0, z1, x0, x1, g0, g1, h0, h1, hq⟩))) ?_
  rintro env q ⟨x0, x1, x2, h0, h1, h2, hq⟩
  exact ⟨x2, h2, ⟨x0, x1, h0, h1, hq⟩⟩

theorem planEncodeInst (e0 : exp) :
    Plan (fun env q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_INST_TYPE x0) ∧ q = output (riscv_enc (.Inst x0))) := by
  refine Plan.map (onInst e0 (fun z env q => q = output (riscv_enc (.Inst z)))
    (planEncodeInstSkip)
    (fun t0 t1 => planEncodeInstConst t0 t1)
    (fun t0 => planEncodeInstArith t0)
    (fun t0 t1 t2 => planEncodeInstMem t0 t1 t2)
    (fun t0 => planEncodeInstFP t0)) ?_
  rintro env q ⟨x0, h0, hq⟩
  exact ⟨x0, h0, hq⟩

theorem planEncodeJumpCmpReg (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (ag32Prog.ASM_CMP_TYPE x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (INT x3) ∧ q = output (riscv_enc (.JumpCmp x1 x2 (.Reg x0) x3))) := by
  refine Plan.map (onCmp e1 (fun z env q => ∃ x0 x2 x3, Eval env e0 (NUM x0) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (INT x3) ∧ q = output (riscv_enc (.JumpCmp z x2 (.Reg x0) x3)))
    (planEncodeJumpCmpRegOp .Equal e0 e2 e3)
    (planEncodeJumpCmpRegOp .Lower e0 e2 e3)
    (planEncodeJumpCmpRegOp .Less e0 e2 e3)
    (planEncodeJumpCmpRegOp .Test e0 e2 e3)
    (planEncodeJumpCmpRegOp .NotEqual e0 e2 e3)
    (planEncodeJumpCmpRegOp .NotLower e0 e2 e3)
    (planEncodeJumpCmpRegOp .NotLess e0 e2 e3)
    (planEncodeJumpCmpRegOp .NotTest e0 e2 e3)) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x1, h1, ⟨x0, x2, x3, h0, h2, h3, hq⟩⟩

theorem planEncodeJumpCmpImm (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (INT x0) ∧ Eval env e1 (ag32Prog.ASM_CMP_TYPE x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (INT x3) ∧ q = output (riscv_enc (.JumpCmp x1 x2 (.Imm x0) x3))) := by
  refine Plan.map (onCmp e1 (fun z env q => ∃ x0 x2 x3, Eval env e0 (INT x0) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (INT x3) ∧ q = output (riscv_enc (.JumpCmp z x2 (.Imm x0) x3)))
    (planEncodeJumpCmpImmOp .Equal e0 e2 e3)
    (planEncodeJumpCmpImmOp .Lower e0 e2 e3)
    (planEncodeJumpCmpImmOp .Less e0 e2 e3)
    (planEncodeJumpCmpImmOp .Test e0 e2 e3)
    (planEncodeJumpCmpImmOp .NotEqual e0 e2 e3)
    (planEncodeJumpCmpImmOp .NotLower e0 e2 e3)
    (planEncodeJumpCmpImmOp .NotLess e0 e2 e3)
    (planEncodeJumpCmpImmOp .NotTest e0 e2 e3)) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x1, h1, ⟨x0, x2, x3, h0, h2, h3, hq⟩⟩

theorem planEncodeJumpCmp (e0 e1 e2 e3 : exp) :
    Plan (fun env q => ∃ x0 x1 x2 x3,
      Eval env e0 (ag32Prog.ASM_CMP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (ag32Prog.ASM_REG_IMM_TYPE x2) ∧ Eval env e3 (INT x3) ∧ q = output (riscv_enc (.JumpCmp x0 x1 x2 x3))) := by
  refine Plan.map (onReg e2 (fun z env q => ∃ x0 x1 x3, Eval env e0 (ag32Prog.ASM_CMP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e3 (INT x3) ∧ q = output (riscv_enc (.JumpCmp x0 x1 z x3)))
    (fun t0 => Plan.map (planEncodeJumpCmpReg t0 e0 e1 e3)
      (by rintro env q ⟨z0, g0, ⟨x0, x1, x3, h0, h1, h3, hq⟩⟩; exact ⟨z0, x0, x1, x3, g0, h0, h1, h3, hq⟩))
    (fun t0 => Plan.map (planEncodeJumpCmpImm t0 e0 e1 e3)
      (by rintro env q ⟨z0, g0, ⟨x0, x1, x3, h0, h1, h3, hq⟩⟩; exact ⟨z0, x0, x1, x3, g0, h0, h1, h3, hq⟩))) ?_
  rintro env q ⟨x0, x1, x2, x3, h0, h1, h2, h3, hq⟩
  exact ⟨x2, h2, ⟨x0, x1, x3, h0, h1, h3, hq⟩⟩

theorem planEncode (e0 : exp) :
    Plan (fun env q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_ASM_TYPE x0) ∧ q = output (riscv_enc x0)) := by
  refine Plan.map (onAsm e0 (fun z env q => q = output (riscv_enc z))
    (fun t0 => planEncodeInst t0)
    (fun t0 => planEncodeJump t0)
    (fun t0 t1 t2 t3 => planEncodeJumpCmp t0 t1 t2 t3)
    (fun t0 => planEncodeCall t0)
    (fun t0 => planEncodeJumpReg t0)
    (fun t0 t1 => planEncodeLoc t0 t1)) ?_
  rintro env q ⟨x0, h0, hq⟩
  exact ⟨x0, h0, hq⟩

end Aux.M16PartY
