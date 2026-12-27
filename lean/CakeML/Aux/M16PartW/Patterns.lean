import CakeML.Aux.M16PartW.Machine

noncomputable section
namespace Aux.M16PartW
open Classical HOL mlstring semanticPrimitives «namespace» evaluate ml_translator
open ast (exp pat)
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open ag32Prog
open AstProg (SHIFT_TYPE)

def labels : List Label :=
  [(0, TypeStamp (mlit "Equal_1") 60 0),
   (0, TypeStamp (mlit "Lower") 60 1),
   (0, TypeStamp (mlit "Less_1") 60 2),
   (0, TypeStamp (mlit "Test") 60 3),
   (0, TypeStamp (mlit "Notequal") 60 4),
   (0, TypeStamp (mlit "Notlower") 60 5),
   (0, TypeStamp (mlit "Notless") 60 6),
   (0, TypeStamp (mlit "Nottest") 60 7),
   (2, TypeStamp (mlit "Addr") 64 0),
   (0, TypeStamp (mlit "Add") 59 0),
   (0, TypeStamp (mlit "Sub") 59 1),
   (0, TypeStamp (mlit "And") 59 2),
   (0, TypeStamp (mlit "Or") 59 3),
   (0, TypeStamp (mlit "Xor") 59 4),
   (1, TypeStamp (mlit "Reg_1") 61 0),
   (1, TypeStamp (mlit "Imm_1") 61 1),
   (4, TypeStamp (mlit "Binop") 62 0),
   (4, TypeStamp (mlit "Shift_1") 62 1),
   (3, TypeStamp (mlit "Div_1") 62 2),
   (4, TypeStamp (mlit "Longmul") 62 3),
   (5, TypeStamp (mlit "Longdiv") 62 4),
   (4, TypeStamp (mlit "Addcarry") 62 5),
   (4, TypeStamp (mlit "Addoverflow") 62 6),
   (4, TypeStamp (mlit "Suboverflow") 62 7),
   (4, TypeStamp (mlit "Imul") 62 8),
   (4, TypeStamp (mlit "Idiv") 62 9),
   (3, TypeStamp (mlit "Fpless") 65 0),
   (3, TypeStamp (mlit "Fplessequal") 65 1),
   (3, TypeStamp (mlit "Fpequal") 65 2),
   (2, TypeStamp (mlit "Fpabs") 65 3),
   (2, TypeStamp (mlit "Fpneg") 65 4),
   (2, TypeStamp (mlit "Fpsqrt") 65 5),
   (3, TypeStamp (mlit "Fpadd") 65 6),
   (3, TypeStamp (mlit "Fpsub") 65 7),
   (3, TypeStamp (mlit "Fpmul") 65 8),
   (3, TypeStamp (mlit "Fpdiv") 65 9),
   (3, TypeStamp (mlit "Fpfma") 65 10),
   (2, TypeStamp (mlit "Fpmov") 65 11),
   (3, TypeStamp (mlit "Fpmovtoreg") 65 12),
   (3, TypeStamp (mlit "Fpmovfromreg") 65 13),
   (2, TypeStamp (mlit "Fptoint") 65 14),
   (2, TypeStamp (mlit "Fpfromint") 65 15),
   (0, TypeStamp (mlit "Load") 63 0),
   (0, TypeStamp (mlit "Load8") 63 1),
   (0, TypeStamp (mlit "Load16") 63 2),
   (0, TypeStamp (mlit "Load32") 63 3),
   (0, TypeStamp (mlit "Store") 63 4),
   (0, TypeStamp (mlit "Store8") 63 5),
   (0, TypeStamp (mlit "Store16") 63 6),
   (0, TypeStamp (mlit "Store32") 63 7),
   (0, TypeStamp (mlit "Skip") 66 0),
   (2, TypeStamp (mlit "Const_1") 66 1),
   (1, TypeStamp (mlit "Arith") 66 2),
   (3, TypeStamp (mlit "Mem") 66 3),
   (1, TypeStamp (mlit "Fp") 66 4),
   (1, TypeStamp (mlit "Inst") 67 0),
   (1, TypeStamp (mlit "Jump_1") 67 1),
   (4, TypeStamp (mlit "Jumpcmp") 67 2),
   (1, TypeStamp (mlit "Call") 67 3),
   (1, TypeStamp (mlit "Jumpreg") 67 4),
   (2, TypeStamp (mlit "Loc") 67 5),
   (0, TypeStamp (mlit "Lsl") 26 0),
   (0, TypeStamp (mlit "Lsr") 26 1),
   (0, TypeStamp (mlit "Asr") 26 2),
   (0, TypeStamp (mlit "Ror") 26 3),
   (1, TypeStamp (mlit "Inl") 4 0),
   (1, TypeStamp (mlit "Inr") 4 1),
   (0, TypeStamp (mlit "True") 0 1),
   (0, TypeStamp (mlit "False") 0 0),
   (0, TypeStamp (mlit "[]") 1 0),
   (2, TypeStamp (mlit "::") 1 1)]

def Ready (c : Ctx) := ∀ d ∈ labels, Has c d

theorem atIndex {c : Ctx} (h : Ready c) (i : Nat) (d : Label)
    (he : labels[i]? = some d) : Has c d :=
  h d (List.mem_of_getElem? he)

theorem has60_0 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Equal_1") 60 0) :=
  atIndex h 0 _ rfl

theorem has60_1 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Lower") 60 1) :=
  atIndex h 1 _ rfl

theorem has60_2 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Less_1") 60 2) :=
  atIndex h 2 _ rfl

theorem has60_3 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Test") 60 3) :=
  atIndex h 3 _ rfl

theorem has60_4 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Notequal") 60 4) :=
  atIndex h 4 _ rfl

theorem has60_5 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Notlower") 60 5) :=
  atIndex h 5 _ rfl

theorem has60_6 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Notless") 60 6) :=
  atIndex h 6 _ rfl

theorem has60_7 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Nottest") 60 7) :=
  atIndex h 7 _ rfl

theorem has64_0 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Addr") 64 0) :=
  atIndex h 8 _ rfl

theorem has59_0 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Add") 59 0) :=
  atIndex h 9 _ rfl

theorem has59_1 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Sub") 59 1) :=
  atIndex h 10 _ rfl

theorem has59_2 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "And") 59 2) :=
  atIndex h 11 _ rfl

theorem has59_3 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Or") 59 3) :=
  atIndex h 12 _ rfl

theorem has59_4 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Xor") 59 4) :=
  atIndex h 13 _ rfl

theorem has61_0 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Reg_1") 61 0) :=
  atIndex h 14 _ rfl

theorem has61_1 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Imm_1") 61 1) :=
  atIndex h 15 _ rfl

theorem has62_0 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Binop") 62 0) :=
  atIndex h 16 _ rfl

theorem has62_1 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Shift_1") 62 1) :=
  atIndex h 17 _ rfl

theorem has62_2 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Div_1") 62 2) :=
  atIndex h 18 _ rfl

theorem has62_3 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Longmul") 62 3) :=
  atIndex h 19 _ rfl

theorem has62_4 {c : Ctx} (h : Ready c) : Has c (5, TypeStamp (mlit "Longdiv") 62 4) :=
  atIndex h 20 _ rfl

theorem has62_5 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Addcarry") 62 5) :=
  atIndex h 21 _ rfl

theorem has62_6 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Addoverflow") 62 6) :=
  atIndex h 22 _ rfl

theorem has62_7 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Suboverflow") 62 7) :=
  atIndex h 23 _ rfl

theorem has62_8 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Imul") 62 8) :=
  atIndex h 24 _ rfl

theorem has62_9 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Idiv") 62 9) :=
  atIndex h 25 _ rfl

theorem has65_0 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpless") 65 0) :=
  atIndex h 26 _ rfl

theorem has65_1 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fplessequal") 65 1) :=
  atIndex h 27 _ rfl

theorem has65_2 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpequal") 65 2) :=
  atIndex h 28 _ rfl

theorem has65_3 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Fpabs") 65 3) :=
  atIndex h 29 _ rfl

theorem has65_4 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Fpneg") 65 4) :=
  atIndex h 30 _ rfl

theorem has65_5 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Fpsqrt") 65 5) :=
  atIndex h 31 _ rfl

theorem has65_6 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpadd") 65 6) :=
  atIndex h 32 _ rfl

theorem has65_7 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpsub") 65 7) :=
  atIndex h 33 _ rfl

theorem has65_8 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpmul") 65 8) :=
  atIndex h 34 _ rfl

theorem has65_9 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpdiv") 65 9) :=
  atIndex h 35 _ rfl

theorem has65_10 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpfma") 65 10) :=
  atIndex h 36 _ rfl

theorem has65_11 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Fpmov") 65 11) :=
  atIndex h 37 _ rfl

theorem has65_12 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpmovtoreg") 65 12) :=
  atIndex h 38 _ rfl

theorem has65_13 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Fpmovfromreg") 65 13) :=
  atIndex h 39 _ rfl

theorem has65_14 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Fptoint") 65 14) :=
  atIndex h 40 _ rfl

theorem has65_15 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Fpfromint") 65 15) :=
  atIndex h 41 _ rfl

theorem has63_0 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Load") 63 0) :=
  atIndex h 42 _ rfl

theorem has63_1 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Load8") 63 1) :=
  atIndex h 43 _ rfl

theorem has63_2 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Load16") 63 2) :=
  atIndex h 44 _ rfl

theorem has63_3 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Load32") 63 3) :=
  atIndex h 45 _ rfl

theorem has63_4 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Store") 63 4) :=
  atIndex h 46 _ rfl

theorem has63_5 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Store8") 63 5) :=
  atIndex h 47 _ rfl

theorem has63_6 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Store16") 63 6) :=
  atIndex h 48 _ rfl

theorem has63_7 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Store32") 63 7) :=
  atIndex h 49 _ rfl

theorem has66_0 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Skip") 66 0) :=
  atIndex h 50 _ rfl

theorem has66_1 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Const_1") 66 1) :=
  atIndex h 51 _ rfl

theorem has66_2 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Arith") 66 2) :=
  atIndex h 52 _ rfl

theorem has66_3 {c : Ctx} (h : Ready c) : Has c (3, TypeStamp (mlit "Mem") 66 3) :=
  atIndex h 53 _ rfl

theorem has66_4 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Fp") 66 4) :=
  atIndex h 54 _ rfl

theorem has67_0 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Inst") 67 0) :=
  atIndex h 55 _ rfl

theorem has67_1 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Jump_1") 67 1) :=
  atIndex h 56 _ rfl

theorem has67_2 {c : Ctx} (h : Ready c) : Has c (4, TypeStamp (mlit "Jumpcmp") 67 2) :=
  atIndex h 57 _ rfl

theorem has67_3 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Call") 67 3) :=
  atIndex h 58 _ rfl

theorem has67_4 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Jumpreg") 67 4) :=
  atIndex h 59 _ rfl

theorem has67_5 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "Loc") 67 5) :=
  atIndex h 60 _ rfl

theorem has26_0 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Lsl") 26 0) :=
  atIndex h 61 _ rfl

theorem has26_1 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Lsr") 26 1) :=
  atIndex h 62 _ rfl

theorem has26_2 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Asr") 26 2) :=
  atIndex h 63 _ rfl

theorem has26_3 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "Ror") 26 3) :=
  atIndex h 64 _ rfl

theorem has4_0 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Inl") 4 0) :=
  atIndex h 65 _ rfl

theorem has4_1 {c : Ctx} (h : Ready c) : Has c (1, TypeStamp (mlit "Inr") 4 1) :=
  atIndex h 66 _ rfl

theorem has0_1 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "True") 0 1) :=
  atIndex h 67 _ rfl

theorem has0_0 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "False") 0 0) :=
  atIndex h 68 _ rfl

theorem has1_0 {c : Ctx} (h : Ready c) : Has c (0, TypeStamp (mlit "[]") 1 0) :=
  atIndex h 69 _ rfl

theorem has1_1 {c : Ctx} (h : Ready c) : Has c (2, TypeStamp (mlit "::") 1 1) :=
  atIndex h 70 _ rfl

theorem split_reg_imm {c : Ctx} (h : Ready c) (e : exp) (P : asm.reg_imm → Spec)
    (f0 : Solvable c (Input NUM (field c e (1, TypeStamp (mlit "Reg_1") 61 0) 0) (fun x0 =>
      P (.Reg x0))))
    (f1 : Solvable c (Input INT (field c e (1, TypeStamp (mlit "Imm_1") 61 1) 0) (fun x0 =>
      P (.Imm x0)))) :
    Solvable c (Input ASM_REG_IMM_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f0
  obtain ⟨a1,g1⟩ := f1
  refine ⟨branch c e (1, TypeStamp (mlit "Reg_1") 61 0) a0
    (branch c e (1, TypeStamp (mlit "Imm_1") 61 1) a1
    (e)), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · rcases hy with ⟨y0,rfl,h0⟩
    apply hit hc he (has61_0 h)
    apply g0 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has61_0 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,rfl,h0⟩
    apply miss hc he (has61_0 h) (by decide)
    apply hit hc he (has61_1 h)
    apply g1 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has61_1 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp

theorem split_binop {c : Ctx} (h : Ready c) (e : exp) (P : asm.binop → Spec)
    (f : ∀ x, Solvable c (P x)) :
    Solvable c (Input ASM_BINOP_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f .Add
  obtain ⟨a1,g1⟩ := f .Sub
  obtain ⟨a2,g2⟩ := f .And
  obtain ⟨a3,g3⟩ := f .Or
  obtain ⟨a4,g4⟩ := f .Xor
  refine ⟨branch c e (0, TypeStamp (mlit "Add") 59 0) a0
    (branch c e (0, TypeStamp (mlit "Sub") 59 1) a1
    (branch c e (0, TypeStamp (mlit "And") 59 2) a2
    (branch c e (0, TypeStamp (mlit "Or") 59 3) a3
    (branch c e (0, TypeStamp (mlit "Xor") 59 4) a4
    (e))))), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · change y = Conv (some (0, TypeStamp (mlit "Add") 59 0).2) [] at hy
    subst y
    apply hit hc he (has59_0 h)
    apply g0 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Sub") 59 1).2) [] at hy
    subst y
    apply miss hc he (has59_0 h) (by decide)
    apply hit hc he (has59_1 h)
    apply g1 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "And") 59 2).2) [] at hy
    subst y
    apply miss hc he (has59_0 h) (by decide)
    apply miss hc he (has59_1 h) (by decide)
    apply hit hc he (has59_2 h)
    apply g2 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Or") 59 3).2) [] at hy
    subst y
    apply miss hc he (has59_0 h) (by decide)
    apply miss hc he (has59_1 h) (by decide)
    apply miss hc he (has59_2 h) (by decide)
    apply hit hc he (has59_3 h)
    apply g3 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Xor") 59 4).2) [] at hy
    subst y
    apply miss hc he (has59_0 h) (by decide)
    apply miss hc he (has59_1 h) (by decide)
    apply miss hc he (has59_2 h) (by decide)
    apply miss hc he (has59_3 h) (by decide)
    apply hit hc he (has59_4 h)
    apply g4 ρ hc u
    exact hp

theorem split_cmp {c : Ctx} (h : Ready c) (e : exp) (P : asm.cmp → Spec)
    (f : ∀ x, Solvable c (P x)) :
    Solvable c (Input ASM_CMP_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f .Equal
  obtain ⟨a1,g1⟩ := f .Lower
  obtain ⟨a2,g2⟩ := f .Less
  obtain ⟨a3,g3⟩ := f .Test
  obtain ⟨a4,g4⟩ := f .NotEqual
  obtain ⟨a5,g5⟩ := f .NotLower
  obtain ⟨a6,g6⟩ := f .NotLess
  obtain ⟨a7,g7⟩ := f .NotTest
  refine ⟨branch c e (0, TypeStamp (mlit "Equal_1") 60 0) a0
    (branch c e (0, TypeStamp (mlit "Lower") 60 1) a1
    (branch c e (0, TypeStamp (mlit "Less_1") 60 2) a2
    (branch c e (0, TypeStamp (mlit "Test") 60 3) a3
    (branch c e (0, TypeStamp (mlit "Notequal") 60 4) a4
    (branch c e (0, TypeStamp (mlit "Notlower") 60 5) a5
    (branch c e (0, TypeStamp (mlit "Notless") 60 6) a6
    (branch c e (0, TypeStamp (mlit "Nottest") 60 7) a7
    (e)))))))), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · change y = Conv (some (0, TypeStamp (mlit "Equal_1") 60 0).2) [] at hy
    subst y
    apply hit hc he (has60_0 h)
    apply g0 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Lower") 60 1).2) [] at hy
    subst y
    apply miss hc he (has60_0 h) (by decide)
    apply hit hc he (has60_1 h)
    apply g1 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Less_1") 60 2).2) [] at hy
    subst y
    apply miss hc he (has60_0 h) (by decide)
    apply miss hc he (has60_1 h) (by decide)
    apply hit hc he (has60_2 h)
    apply g2 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Test") 60 3).2) [] at hy
    subst y
    apply miss hc he (has60_0 h) (by decide)
    apply miss hc he (has60_1 h) (by decide)
    apply miss hc he (has60_2 h) (by decide)
    apply hit hc he (has60_3 h)
    apply g3 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Notequal") 60 4).2) [] at hy
    subst y
    apply miss hc he (has60_0 h) (by decide)
    apply miss hc he (has60_1 h) (by decide)
    apply miss hc he (has60_2 h) (by decide)
    apply miss hc he (has60_3 h) (by decide)
    apply hit hc he (has60_4 h)
    apply g4 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Notlower") 60 5).2) [] at hy
    subst y
    apply miss hc he (has60_0 h) (by decide)
    apply miss hc he (has60_1 h) (by decide)
    apply miss hc he (has60_2 h) (by decide)
    apply miss hc he (has60_3 h) (by decide)
    apply miss hc he (has60_4 h) (by decide)
    apply hit hc he (has60_5 h)
    apply g5 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Notless") 60 6).2) [] at hy
    subst y
    apply miss hc he (has60_0 h) (by decide)
    apply miss hc he (has60_1 h) (by decide)
    apply miss hc he (has60_2 h) (by decide)
    apply miss hc he (has60_3 h) (by decide)
    apply miss hc he (has60_4 h) (by decide)
    apply miss hc he (has60_5 h) (by decide)
    apply hit hc he (has60_6 h)
    apply g6 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Nottest") 60 7).2) [] at hy
    subst y
    apply miss hc he (has60_0 h) (by decide)
    apply miss hc he (has60_1 h) (by decide)
    apply miss hc he (has60_2 h) (by decide)
    apply miss hc he (has60_3 h) (by decide)
    apply miss hc he (has60_4 h) (by decide)
    apply miss hc he (has60_5 h) (by decide)
    apply miss hc he (has60_6 h) (by decide)
    apply hit hc he (has60_7 h)
    apply g7 ρ hc u
    exact hp

theorem split_memop {c : Ctx} (h : Ready c) (e : exp) (P : asm.memop → Spec)
    (f : ∀ x, Solvable c (P x)) :
    Solvable c (Input ASM_MEMOP_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f .Load
  obtain ⟨a1,g1⟩ := f .Load8
  obtain ⟨a2,g2⟩ := f .Load16
  obtain ⟨a3,g3⟩ := f .Load32
  obtain ⟨a4,g4⟩ := f .Store
  obtain ⟨a5,g5⟩ := f .Store8
  obtain ⟨a6,g6⟩ := f .Store16
  obtain ⟨a7,g7⟩ := f .Store32
  refine ⟨branch c e (0, TypeStamp (mlit "Load") 63 0) a0
    (branch c e (0, TypeStamp (mlit "Load8") 63 1) a1
    (branch c e (0, TypeStamp (mlit "Load16") 63 2) a2
    (branch c e (0, TypeStamp (mlit "Load32") 63 3) a3
    (branch c e (0, TypeStamp (mlit "Store") 63 4) a4
    (branch c e (0, TypeStamp (mlit "Store8") 63 5) a5
    (branch c e (0, TypeStamp (mlit "Store16") 63 6) a6
    (branch c e (0, TypeStamp (mlit "Store32") 63 7) a7
    (e)))))))), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · change y = Conv (some (0, TypeStamp (mlit "Load") 63 0).2) [] at hy
    subst y
    apply hit hc he (has63_0 h)
    apply g0 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Load8") 63 1).2) [] at hy
    subst y
    apply miss hc he (has63_0 h) (by decide)
    apply hit hc he (has63_1 h)
    apply g1 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Load16") 63 2).2) [] at hy
    subst y
    apply miss hc he (has63_0 h) (by decide)
    apply miss hc he (has63_1 h) (by decide)
    apply hit hc he (has63_2 h)
    apply g2 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Load32") 63 3).2) [] at hy
    subst y
    apply miss hc he (has63_0 h) (by decide)
    apply miss hc he (has63_1 h) (by decide)
    apply miss hc he (has63_2 h) (by decide)
    apply hit hc he (has63_3 h)
    apply g3 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Store") 63 4).2) [] at hy
    subst y
    apply miss hc he (has63_0 h) (by decide)
    apply miss hc he (has63_1 h) (by decide)
    apply miss hc he (has63_2 h) (by decide)
    apply miss hc he (has63_3 h) (by decide)
    apply hit hc he (has63_4 h)
    apply g4 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Store8") 63 5).2) [] at hy
    subst y
    apply miss hc he (has63_0 h) (by decide)
    apply miss hc he (has63_1 h) (by decide)
    apply miss hc he (has63_2 h) (by decide)
    apply miss hc he (has63_3 h) (by decide)
    apply miss hc he (has63_4 h) (by decide)
    apply hit hc he (has63_5 h)
    apply g5 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Store16") 63 6).2) [] at hy
    subst y
    apply miss hc he (has63_0 h) (by decide)
    apply miss hc he (has63_1 h) (by decide)
    apply miss hc he (has63_2 h) (by decide)
    apply miss hc he (has63_3 h) (by decide)
    apply miss hc he (has63_4 h) (by decide)
    apply miss hc he (has63_5 h) (by decide)
    apply hit hc he (has63_6 h)
    apply g6 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Store32") 63 7).2) [] at hy
    subst y
    apply miss hc he (has63_0 h) (by decide)
    apply miss hc he (has63_1 h) (by decide)
    apply miss hc he (has63_2 h) (by decide)
    apply miss hc he (has63_3 h) (by decide)
    apply miss hc he (has63_4 h) (by decide)
    apply miss hc he (has63_5 h) (by decide)
    apply miss hc he (has63_6 h) (by decide)
    apply hit hc he (has63_7 h)
    apply g7 ρ hc u
    exact hp

theorem split_addr {c : Ctx} (h : Ready c) (e : exp) (P : asm.addr → Spec)
    (f0 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Addr") 64 0) 0) (fun x0 =>
      Input INT (field c e (2, TypeStamp (mlit "Addr") 64 0) 1) (fun x1 =>
      P (.Addr x0 x1))))) :
    Solvable c (Input ASM_ADDR_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f0
  refine ⟨branch c e (2, TypeStamp (mlit "Addr") 64 0) a0
    (e), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply hit hc he (has64_0 h)
    apply g0 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has64_0 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has64_0 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp

theorem split_shift {c : Ctx} (h : Ready c) (e : exp) (P : ast.shift → Spec)
    (f : ∀ x, Solvable c (P x)) :
    Solvable c (Input SHIFT_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f .Lsl
  obtain ⟨a1,g1⟩ := f .Lsr
  obtain ⟨a2,g2⟩ := f .Asr
  obtain ⟨a3,g3⟩ := f .Ror
  refine ⟨branch c e (0, TypeStamp (mlit "Lsl") 26 0) a0
    (branch c e (0, TypeStamp (mlit "Lsr") 26 1) a1
    (branch c e (0, TypeStamp (mlit "Asr") 26 2) a2
    (branch c e (0, TypeStamp (mlit "Ror") 26 3) a3
    (e)))), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · change y = Conv (some (0, TypeStamp (mlit "Lsl") 26 0).2) [] at hy
    subst y
    apply hit hc he (has26_0 h)
    apply g0 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Lsr") 26 1).2) [] at hy
    subst y
    apply miss hc he (has26_0 h) (by decide)
    apply hit hc he (has26_1 h)
    apply g1 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Asr") 26 2).2) [] at hy
    subst y
    apply miss hc he (has26_0 h) (by decide)
    apply miss hc he (has26_1 h) (by decide)
    apply hit hc he (has26_2 h)
    apply g2 ρ hc u
    exact hp
  · change y = Conv (some (0, TypeStamp (mlit "Ror") 26 3).2) [] at hy
    subst y
    apply miss hc he (has26_0 h) (by decide)
    apply miss hc he (has26_1 h) (by decide)
    apply miss hc he (has26_2 h) (by decide)
    apply hit hc he (has26_3 h)
    apply g3 ρ hc u
    exact hp

theorem split_sum {c : Ctx} (h : Ready c) (e : exp) (P : asm.binop ⊕ asm.cmp → Spec)
    (f0 : Solvable c (Input ASM_BINOP_TYPE (field c e (1, TypeStamp (mlit "Inl") 4 0) 0) (fun x0 =>
      P (.inl x0))))
    (f1 : Solvable c (Input ASM_CMP_TYPE (field c e (1, TypeStamp (mlit "Inr") 4 1) 0) (fun x0 =>
      P (.inr x0)))) :
    Solvable c (Input (std_prelude.SUM_TYPE ASM_BINOP_TYPE ASM_CMP_TYPE) e P) := by
  obtain ⟨a0,g0⟩ := f0
  obtain ⟨a1,g1⟩ := f1
  refine ⟨branch c e (1, TypeStamp (mlit "Inl") 4 0) a0
    (branch c e (1, TypeStamp (mlit "Inr") 4 1) a1
    (e)), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · rcases hy with ⟨y0,rfl,h0⟩
    apply hit hc he (has4_0 h)
    apply g0 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has4_0 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,rfl,h0⟩
    apply miss hc he (has4_0 h) (by decide)
    apply hit hc he (has4_1 h)
    apply g1 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has4_1 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp

theorem split_inst {c : Ctx} (h : Ready c) (e : exp) (P : asm.inst → Spec)
    (f0 : Solvable c (P (.Skip)))
    (f1 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Const_1") 66 1) 0) (fun x0 =>
      Input INT (field c e (2, TypeStamp (mlit "Const_1") 66 1) 1) (fun x1 =>
      P (.Const x0 x1)))))
    (f2 : Solvable c (Input ASM_ARITH_TYPE (field c e (1, TypeStamp (mlit "Arith") 66 2) 0) (fun x0 =>
      P (.Arith x0))))
    (f3 : Solvable c (Input ASM_MEMOP_TYPE (field c e (3, TypeStamp (mlit "Mem") 66 3) 0) (fun x0 =>
      Input ASM_ADDR_TYPE (field c e (3, TypeStamp (mlit "Mem") 66 3) 2) (fun x2 =>
      Input NUM (field c e (3, TypeStamp (mlit "Mem") 66 3) 1) (fun x1 =>
      P (.Mem x0 x1 x2))))))
    (f4 : Solvable c (Input ASM_FP_TYPE (field c e (1, TypeStamp (mlit "Fp") 66 4) 0) (fun x0 =>
      P (.FP x0)))) :
    Solvable c (Input ASM_INST_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f0
  obtain ⟨a1,g1⟩ := f1
  obtain ⟨a2,g2⟩ := f2
  obtain ⟨a3,g3⟩ := f3
  obtain ⟨a4,g4⟩ := f4
  refine ⟨branch c e (0, TypeStamp (mlit "Skip") 66 0) a0
    (branch c e (2, TypeStamp (mlit "Const_1") 66 1) a1
    (branch c e (1, TypeStamp (mlit "Arith") 66 2) a2
    (branch c e (3, TypeStamp (mlit "Mem") 66 3) a3
    (branch c e (1, TypeStamp (mlit "Fp") 66 4) a4
    (e))))), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · change y = Conv (some (0, TypeStamp (mlit "Skip") 66 0).2) [] at hy
    subst y
    apply hit hc he (has66_0 h)
    apply g0 ρ hc u
    exact hp
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply miss hc he (has66_0 h) (by decide)
    apply hit hc he (has66_1 h)
    apply g1 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has66_1 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has66_1 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,rfl,h0⟩
    apply miss hc he (has66_0 h) (by decide)
    apply miss hc he (has66_1 h) (by decide)
    apply hit hc he (has66_2 h)
    apply g2 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has66_2 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has66_0 h) (by decide)
    apply miss hc he (has66_1 h) (by decide)
    apply miss hc he (has66_2 h) (by decide)
    apply hit hc he (has66_3 h)
    apply g3 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has66_3 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has66_3 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has66_3 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,rfl,h0⟩
    apply miss hc he (has66_0 h) (by decide)
    apply miss hc he (has66_1 h) (by decide)
    apply miss hc he (has66_2 h) (by decide)
    apply miss hc he (has66_3 h) (by decide)
    apply hit hc he (has66_4 h)
    apply g4 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has66_4 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp

theorem split_asm {c : Ctx} (h : Ready c) (e : exp) (P : asm.asm → Spec)
    (f0 : Solvable c (Input ASM_INST_TYPE (field c e (1, TypeStamp (mlit "Inst") 67 0) 0) (fun x0 =>
      P (.Inst x0))))
    (f1 : Solvable c (Input INT (field c e (1, TypeStamp (mlit "Jump_1") 67 1) 0) (fun x0 =>
      P (.Jump x0))))
    (f2 : Solvable c (Input ASM_CMP_TYPE (field c e (4, TypeStamp (mlit "Jumpcmp") 67 2) 0) (fun x0 =>
      Input ASM_REG_IMM_TYPE (field c e (4, TypeStamp (mlit "Jumpcmp") 67 2) 2) (fun x2 =>
      Input NUM (field c e (4, TypeStamp (mlit "Jumpcmp") 67 2) 1) (fun x1 =>
      Input INT (field c e (4, TypeStamp (mlit "Jumpcmp") 67 2) 3) (fun x3 =>
      P (.JumpCmp x0 x1 x2 x3)))))))
    (f3 : Solvable c (Input INT (field c e (1, TypeStamp (mlit "Call") 67 3) 0) (fun x0 =>
      P (.Call x0))))
    (f4 : Solvable c (Input NUM (field c e (1, TypeStamp (mlit "Jumpreg") 67 4) 0) (fun x0 =>
      P (.JumpReg x0))))
    (f5 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Loc") 67 5) 0) (fun x0 =>
      Input INT (field c e (2, TypeStamp (mlit "Loc") 67 5) 1) (fun x1 =>
      P (.Loc x0 x1))))) :
    Solvable c (Input ASM_ASM_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f0
  obtain ⟨a1,g1⟩ := f1
  obtain ⟨a2,g2⟩ := f2
  obtain ⟨a3,g3⟩ := f3
  obtain ⟨a4,g4⟩ := f4
  obtain ⟨a5,g5⟩ := f5
  refine ⟨branch c e (1, TypeStamp (mlit "Inst") 67 0) a0
    (branch c e (1, TypeStamp (mlit "Jump_1") 67 1) a1
    (branch c e (4, TypeStamp (mlit "Jumpcmp") 67 2) a2
    (branch c e (1, TypeStamp (mlit "Call") 67 3) a3
    (branch c e (1, TypeStamp (mlit "Jumpreg") 67 4) a4
    (branch c e (2, TypeStamp (mlit "Loc") 67 5) a5
    (e)))))), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · rcases hy with ⟨y0,rfl,h0⟩
    apply hit hc he (has67_0 h)
    apply g0 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has67_0 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,rfl,h0⟩
    apply miss hc he (has67_0 h) (by decide)
    apply hit hc he (has67_1 h)
    apply g1 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has67_1 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply miss hc he (has67_0 h) (by decide)
    apply miss hc he (has67_1 h) (by decide)
    apply hit hc he (has67_2 h)
    apply g2 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has67_2 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has67_2 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has67_2 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has67_2 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,rfl,h0⟩
    apply miss hc he (has67_0 h) (by decide)
    apply miss hc he (has67_1 h) (by decide)
    apply miss hc he (has67_2 h) (by decide)
    apply hit hc he (has67_3 h)
    apply g3 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has67_3 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,rfl,h0⟩
    apply miss hc he (has67_0 h) (by decide)
    apply miss hc he (has67_1 h) (by decide)
    apply miss hc he (has67_2 h) (by decide)
    apply miss hc he (has67_3 h) (by decide)
    apply hit hc he (has67_4 h)
    apply g4 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has67_4 h) 0 (by simp [ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply miss hc he (has67_0 h) (by decide)
    apply miss hc he (has67_1 h) (by decide)
    apply miss hc he (has67_2 h) (by decide)
    apply miss hc he (has67_3 h) (by decide)
    apply miss hc he (has67_4 h) (by decide)
    apply hit hc he (has67_5 h)
    apply g5 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has67_5 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has67_5 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp

theorem split_arith {c : Ctx} (h : Ready c) (e : exp) (P : asm.arith → Spec)
    (f0 : Solvable c (Input ASM_BINOP_TYPE (field c e (4, TypeStamp (mlit "Binop") 62 0) 0) (fun x0 =>
      Input ASM_REG_IMM_TYPE (field c e (4, TypeStamp (mlit "Binop") 62 0) 3) (fun x3 =>
      Input NUM (field c e (4, TypeStamp (mlit "Binop") 62 0) 1) (fun x1 =>
      Input NUM (field c e (4, TypeStamp (mlit "Binop") 62 0) 2) (fun x2 =>
      P (.Binop x0 x1 x2 x3)))))))
    (f1 : Solvable c (Input SHIFT_TYPE (field c e (4, TypeStamp (mlit "Shift_1") 62 1) 0) (fun x0 =>
      Input ASM_REG_IMM_TYPE (field c e (4, TypeStamp (mlit "Shift_1") 62 1) 3) (fun x3 =>
      Input NUM (field c e (4, TypeStamp (mlit "Shift_1") 62 1) 1) (fun x1 =>
      Input NUM (field c e (4, TypeStamp (mlit "Shift_1") 62 1) 2) (fun x2 =>
      P (.Shift x0 x1 x2 x3)))))))
    (f2 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Div_1") 62 2) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Div_1") 62 2) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Div_1") 62 2) 2) (fun x2 =>
      P (.Div x0 x1 x2))))))
    (f3 : Solvable c (Input NUM (field c e (4, TypeStamp (mlit "Longmul") 62 3) 0) (fun x0 =>
      Input NUM (field c e (4, TypeStamp (mlit "Longmul") 62 3) 1) (fun x1 =>
      Input NUM (field c e (4, TypeStamp (mlit "Longmul") 62 3) 2) (fun x2 =>
      Input NUM (field c e (4, TypeStamp (mlit "Longmul") 62 3) 3) (fun x3 =>
      P (.LongMul x0 x1 x2 x3)))))))
    (f4 : Solvable c (Input NUM (field c e (5, TypeStamp (mlit "Longdiv") 62 4) 0) (fun x0 =>
      Input NUM (field c e (5, TypeStamp (mlit "Longdiv") 62 4) 1) (fun x1 =>
      Input NUM (field c e (5, TypeStamp (mlit "Longdiv") 62 4) 2) (fun x2 =>
      Input NUM (field c e (5, TypeStamp (mlit "Longdiv") 62 4) 3) (fun x3 =>
      Input NUM (field c e (5, TypeStamp (mlit "Longdiv") 62 4) 4) (fun x4 =>
      P (.LongDiv x0 x1 x2 x3 x4))))))))
    (f5 : Solvable c (Input NUM (field c e (4, TypeStamp (mlit "Addcarry") 62 5) 0) (fun x0 =>
      Input NUM (field c e (4, TypeStamp (mlit "Addcarry") 62 5) 1) (fun x1 =>
      Input NUM (field c e (4, TypeStamp (mlit "Addcarry") 62 5) 2) (fun x2 =>
      Input NUM (field c e (4, TypeStamp (mlit "Addcarry") 62 5) 3) (fun x3 =>
      P (.AddCarry x0 x1 x2 x3)))))))
    (f6 : Solvable c (Input NUM (field c e (4, TypeStamp (mlit "Addoverflow") 62 6) 0) (fun x0 =>
      Input NUM (field c e (4, TypeStamp (mlit "Addoverflow") 62 6) 1) (fun x1 =>
      Input NUM (field c e (4, TypeStamp (mlit "Addoverflow") 62 6) 2) (fun x2 =>
      Input NUM (field c e (4, TypeStamp (mlit "Addoverflow") 62 6) 3) (fun x3 =>
      P (.AddOverflow x0 x1 x2 x3)))))))
    (f7 : Solvable c (Input NUM (field c e (4, TypeStamp (mlit "Suboverflow") 62 7) 0) (fun x0 =>
      Input NUM (field c e (4, TypeStamp (mlit "Suboverflow") 62 7) 1) (fun x1 =>
      Input NUM (field c e (4, TypeStamp (mlit "Suboverflow") 62 7) 2) (fun x2 =>
      Input NUM (field c e (4, TypeStamp (mlit "Suboverflow") 62 7) 3) (fun x3 =>
      P (.SubOverflow x0 x1 x2 x3)))))))
    (f8 : Solvable c (Input NUM (field c e (4, TypeStamp (mlit "Imul") 62 8) 0) (fun x0 =>
      Input NUM (field c e (4, TypeStamp (mlit "Imul") 62 8) 1) (fun x1 =>
      Input NUM (field c e (4, TypeStamp (mlit "Imul") 62 8) 2) (fun x2 =>
      Input NUM (field c e (4, TypeStamp (mlit "Imul") 62 8) 3) (fun x3 =>
      P (.IMul x0 x1 x2 x3)))))))
    (f9 : Solvable c (Input NUM (field c e (4, TypeStamp (mlit "Idiv") 62 9) 0) (fun x0 =>
      Input NUM (field c e (4, TypeStamp (mlit "Idiv") 62 9) 1) (fun x1 =>
      Input NUM (field c e (4, TypeStamp (mlit "Idiv") 62 9) 2) (fun x2 =>
      Input NUM (field c e (4, TypeStamp (mlit "Idiv") 62 9) 3) (fun x3 =>
      P (.IDiv x0 x1 x2 x3))))))) :
    Solvable c (Input ASM_ARITH_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f0
  obtain ⟨a1,g1⟩ := f1
  obtain ⟨a2,g2⟩ := f2
  obtain ⟨a3,g3⟩ := f3
  obtain ⟨a4,g4⟩ := f4
  obtain ⟨a5,g5⟩ := f5
  obtain ⟨a6,g6⟩ := f6
  obtain ⟨a7,g7⟩ := f7
  obtain ⟨a8,g8⟩ := f8
  obtain ⟨a9,g9⟩ := f9
  refine ⟨branch c e (4, TypeStamp (mlit "Binop") 62 0) a0
    (branch c e (4, TypeStamp (mlit "Shift_1") 62 1) a1
    (branch c e (3, TypeStamp (mlit "Div_1") 62 2) a2
    (branch c e (4, TypeStamp (mlit "Longmul") 62 3) a3
    (branch c e (5, TypeStamp (mlit "Longdiv") 62 4) a4
    (branch c e (4, TypeStamp (mlit "Addcarry") 62 5) a5
    (branch c e (4, TypeStamp (mlit "Addoverflow") 62 6) a6
    (branch c e (4, TypeStamp (mlit "Suboverflow") 62 7) a7
    (branch c e (4, TypeStamp (mlit "Imul") 62 8) a8
    (branch c e (4, TypeStamp (mlit "Idiv") 62 9) a9
    (e)))))))))), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply hit hc he (has62_0 h)
    apply g0 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_0 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_0 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_0 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_0 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply miss hc he (has62_0 h) (by decide)
    apply hit hc he (has62_1 h)
    apply g1 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_1 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_1 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_1 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_1 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has62_0 h) (by decide)
    apply miss hc he (has62_1 h) (by decide)
    apply hit hc he (has62_2 h)
    apply g2 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_2 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_2 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_2 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply miss hc he (has62_0 h) (by decide)
    apply miss hc he (has62_1 h) (by decide)
    apply miss hc he (has62_2 h) (by decide)
    apply hit hc he (has62_3 h)
    apply g3 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_3 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_3 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_3 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_3 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,y4,rfl,h0,h1,h2,h3,h4⟩
    apply miss hc he (has62_0 h) (by decide)
    apply miss hc he (has62_1 h) (by decide)
    apply miss hc he (has62_2 h) (by decide)
    apply miss hc he (has62_3 h) (by decide)
    apply hit hc he (has62_4 h)
    apply g4 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_4 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_4 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_4 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_4 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h4,?_,?_⟩
    · exact getField hc he (has62_4 h) 4 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply miss hc he (has62_0 h) (by decide)
    apply miss hc he (has62_1 h) (by decide)
    apply miss hc he (has62_2 h) (by decide)
    apply miss hc he (has62_3 h) (by decide)
    apply miss hc he (has62_4 h) (by decide)
    apply hit hc he (has62_5 h)
    apply g5 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_5 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_5 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_5 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_5 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply miss hc he (has62_0 h) (by decide)
    apply miss hc he (has62_1 h) (by decide)
    apply miss hc he (has62_2 h) (by decide)
    apply miss hc he (has62_3 h) (by decide)
    apply miss hc he (has62_4 h) (by decide)
    apply miss hc he (has62_5 h) (by decide)
    apply hit hc he (has62_6 h)
    apply g6 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_6 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_6 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_6 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_6 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply miss hc he (has62_0 h) (by decide)
    apply miss hc he (has62_1 h) (by decide)
    apply miss hc he (has62_2 h) (by decide)
    apply miss hc he (has62_3 h) (by decide)
    apply miss hc he (has62_4 h) (by decide)
    apply miss hc he (has62_5 h) (by decide)
    apply miss hc he (has62_6 h) (by decide)
    apply hit hc he (has62_7 h)
    apply g7 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_7 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_7 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_7 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_7 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply miss hc he (has62_0 h) (by decide)
    apply miss hc he (has62_1 h) (by decide)
    apply miss hc he (has62_2 h) (by decide)
    apply miss hc he (has62_3 h) (by decide)
    apply miss hc he (has62_4 h) (by decide)
    apply miss hc he (has62_5 h) (by decide)
    apply miss hc he (has62_6 h) (by decide)
    apply miss hc he (has62_7 h) (by decide)
    apply hit hc he (has62_8 h)
    apply g8 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_8 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_8 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_8 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_8 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,y3,rfl,h0,h1,h2,h3⟩
    apply miss hc he (has62_0 h) (by decide)
    apply miss hc he (has62_1 h) (by decide)
    apply miss hc he (has62_2 h) (by decide)
    apply miss hc he (has62_3 h) (by decide)
    apply miss hc he (has62_4 h) (by decide)
    apply miss hc he (has62_5 h) (by decide)
    apply miss hc he (has62_6 h) (by decide)
    apply miss hc he (has62_7 h) (by decide)
    apply miss hc he (has62_8 h) (by decide)
    apply hit hc he (has62_9 h)
    apply g9 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has62_9 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has62_9 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has62_9 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h3,?_,?_⟩
    · exact getField hc he (has62_9 h) 3 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp

theorem split_fp {c : Ctx} (h : Ready c) (e : exp) (P : asm.fp → Spec)
    (f0 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpless") 65 0) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpless") 65 0) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpless") 65 0) 2) (fun x2 =>
      P (.FPLess x0 x1 x2))))))
    (f1 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fplessequal") 65 1) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fplessequal") 65 1) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fplessequal") 65 1) 2) (fun x2 =>
      P (.FPLessEqual x0 x1 x2))))))
    (f2 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpequal") 65 2) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpequal") 65 2) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpequal") 65 2) 2) (fun x2 =>
      P (.FPEqual x0 x1 x2))))))
    (f3 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Fpabs") 65 3) 0) (fun x0 =>
      Input NUM (field c e (2, TypeStamp (mlit "Fpabs") 65 3) 1) (fun x1 =>
      P (.FPAbs x0 x1)))))
    (f4 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Fpneg") 65 4) 0) (fun x0 =>
      Input NUM (field c e (2, TypeStamp (mlit "Fpneg") 65 4) 1) (fun x1 =>
      P (.FPNeg x0 x1)))))
    (f5 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Fpsqrt") 65 5) 0) (fun x0 =>
      Input NUM (field c e (2, TypeStamp (mlit "Fpsqrt") 65 5) 1) (fun x1 =>
      P (.FPSqrt x0 x1)))))
    (f6 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpadd") 65 6) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpadd") 65 6) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpadd") 65 6) 2) (fun x2 =>
      P (.FPAdd x0 x1 x2))))))
    (f7 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpsub") 65 7) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpsub") 65 7) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpsub") 65 7) 2) (fun x2 =>
      P (.FPSub x0 x1 x2))))))
    (f8 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpmul") 65 8) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpmul") 65 8) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpmul") 65 8) 2) (fun x2 =>
      P (.FPMul x0 x1 x2))))))
    (f9 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpdiv") 65 9) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpdiv") 65 9) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpdiv") 65 9) 2) (fun x2 =>
      P (.FPDiv x0 x1 x2))))))
    (f10 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpfma") 65 10) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpfma") 65 10) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpfma") 65 10) 2) (fun x2 =>
      P (.FPFma x0 x1 x2))))))
    (f11 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Fpmov") 65 11) 0) (fun x0 =>
      Input NUM (field c e (2, TypeStamp (mlit "Fpmov") 65 11) 1) (fun x1 =>
      P (.FPMov x0 x1)))))
    (f12 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpmovtoreg") 65 12) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpmovtoreg") 65 12) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpmovtoreg") 65 12) 2) (fun x2 =>
      P (.FPMovToReg x0 x1 x2))))))
    (f13 : Solvable c (Input NUM (field c e (3, TypeStamp (mlit "Fpmovfromreg") 65 13) 0) (fun x0 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpmovfromreg") 65 13) 1) (fun x1 =>
      Input NUM (field c e (3, TypeStamp (mlit "Fpmovfromreg") 65 13) 2) (fun x2 =>
      P (.FPMovFromReg x0 x1 x2))))))
    (f14 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Fptoint") 65 14) 0) (fun x0 =>
      Input NUM (field c e (2, TypeStamp (mlit "Fptoint") 65 14) 1) (fun x1 =>
      P (.FPToInt x0 x1)))))
    (f15 : Solvable c (Input NUM (field c e (2, TypeStamp (mlit "Fpfromint") 65 15) 0) (fun x0 =>
      Input NUM (field c e (2, TypeStamp (mlit "Fpfromint") 65 15) 1) (fun x1 =>
      P (.FPFromInt x0 x1))))) :
    Solvable c (Input ASM_FP_TYPE e P) := by
  obtain ⟨a0,g0⟩ := f0
  obtain ⟨a1,g1⟩ := f1
  obtain ⟨a2,g2⟩ := f2
  obtain ⟨a3,g3⟩ := f3
  obtain ⟨a4,g4⟩ := f4
  obtain ⟨a5,g5⟩ := f5
  obtain ⟨a6,g6⟩ := f6
  obtain ⟨a7,g7⟩ := f7
  obtain ⟨a8,g8⟩ := f8
  obtain ⟨a9,g9⟩ := f9
  obtain ⟨a10,g10⟩ := f10
  obtain ⟨a11,g11⟩ := f11
  obtain ⟨a12,g12⟩ := f12
  obtain ⟨a13,g13⟩ := f13
  obtain ⟨a14,g14⟩ := f14
  obtain ⟨a15,g15⟩ := f15
  refine ⟨branch c e (3, TypeStamp (mlit "Fpless") 65 0) a0
    (branch c e (3, TypeStamp (mlit "Fplessequal") 65 1) a1
    (branch c e (3, TypeStamp (mlit "Fpequal") 65 2) a2
    (branch c e (2, TypeStamp (mlit "Fpabs") 65 3) a3
    (branch c e (2, TypeStamp (mlit "Fpneg") 65 4) a4
    (branch c e (2, TypeStamp (mlit "Fpsqrt") 65 5) a5
    (branch c e (3, TypeStamp (mlit "Fpadd") 65 6) a6
    (branch c e (3, TypeStamp (mlit "Fpsub") 65 7) a7
    (branch c e (3, TypeStamp (mlit "Fpmul") 65 8) a8
    (branch c e (3, TypeStamp (mlit "Fpdiv") 65 9) a9
    (branch c e (3, TypeStamp (mlit "Fpfma") 65 10) a10
    (branch c e (2, TypeStamp (mlit "Fpmov") 65 11) a11
    (branch c e (3, TypeStamp (mlit "Fpmovtoreg") 65 12) a12
    (branch c e (3, TypeStamp (mlit "Fpmovfromreg") 65 13) a13
    (branch c e (2, TypeStamp (mlit "Fptoint") 65 14) a14
    (branch c e (2, TypeStamp (mlit "Fpfromint") 65 15) a15
    (e)))))))))))))))), ?_⟩
  rintro ρ hc u ⟨x,y,hy,he,hp⟩
  cases x
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply hit hc he (has65_0 h)
    apply g0 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_0 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_0 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_0 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply hit hc he (has65_1 h)
    apply g1 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_1 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_1 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_1 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply hit hc he (has65_2 h)
    apply g2 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_2 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_2 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_2 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply hit hc he (has65_3 h)
    apply g3 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_3 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_3 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply hit hc he (has65_4 h)
    apply g4 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_4 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_4 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply hit hc he (has65_5 h)
    apply g5 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_5 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_5 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply hit hc he (has65_6 h)
    apply g6 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_6 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_6 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_6 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply hit hc he (has65_7 h)
    apply g7 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_7 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_7 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_7 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply miss hc he (has65_7 h) (by decide)
    apply hit hc he (has65_8 h)
    apply g8 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_8 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_8 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_8 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply miss hc he (has65_7 h) (by decide)
    apply miss hc he (has65_8 h) (by decide)
    apply hit hc he (has65_9 h)
    apply g9 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_9 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_9 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_9 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply miss hc he (has65_7 h) (by decide)
    apply miss hc he (has65_8 h) (by decide)
    apply miss hc he (has65_9 h) (by decide)
    apply hit hc he (has65_10 h)
    apply g10 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_10 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_10 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_10 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply miss hc he (has65_7 h) (by decide)
    apply miss hc he (has65_8 h) (by decide)
    apply miss hc he (has65_9 h) (by decide)
    apply miss hc he (has65_10 h) (by decide)
    apply hit hc he (has65_11 h)
    apply g11 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_11 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_11 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply miss hc he (has65_7 h) (by decide)
    apply miss hc he (has65_8 h) (by decide)
    apply miss hc he (has65_9 h) (by decide)
    apply miss hc he (has65_10 h) (by decide)
    apply miss hc he (has65_11 h) (by decide)
    apply hit hc he (has65_12 h)
    apply g12 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_12 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_12 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_12 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,y2,rfl,h0,h1,h2⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply miss hc he (has65_7 h) (by decide)
    apply miss hc he (has65_8 h) (by decide)
    apply miss hc he (has65_9 h) (by decide)
    apply miss hc he (has65_10 h) (by decide)
    apply miss hc he (has65_11 h) (by decide)
    apply miss hc he (has65_12 h) (by decide)
    apply hit hc he (has65_13 h)
    apply g13 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_13 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_13 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h2,?_,?_⟩
    · exact getField hc he (has65_13 h) 2 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply miss hc he (has65_7 h) (by decide)
    apply miss hc he (has65_8 h) (by decide)
    apply miss hc he (has65_9 h) (by decide)
    apply miss hc he (has65_10 h) (by decide)
    apply miss hc he (has65_11 h) (by decide)
    apply miss hc he (has65_12 h) (by decide)
    apply miss hc he (has65_13 h) (by decide)
    apply hit hc he (has65_14 h)
    apply g14 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_14 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_14 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp
  · rcases hy with ⟨y0,y1,rfl,h0,h1⟩
    apply miss hc he (has65_0 h) (by decide)
    apply miss hc he (has65_1 h) (by decide)
    apply miss hc he (has65_2 h) (by decide)
    apply miss hc he (has65_3 h) (by decide)
    apply miss hc he (has65_4 h) (by decide)
    apply miss hc he (has65_5 h) (by decide)
    apply miss hc he (has65_6 h) (by decide)
    apply miss hc he (has65_7 h) (by decide)
    apply miss hc he (has65_8 h) (by decide)
    apply miss hc he (has65_9 h) (by decide)
    apply miss hc he (has65_10 h) (by decide)
    apply miss hc he (has65_11 h) (by decide)
    apply miss hc he (has65_12 h) (by decide)
    apply miss hc he (has65_13 h) (by decide)
    apply miss hc he (has65_14 h) (by decide)
    apply hit hc he (has65_15 h)
    apply g15 ρ hc u
    refine ⟨_,_,h0,?_,?_⟩
    · exact getField hc he (has65_15 h) 0 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    refine ⟨_,_,h1,?_,?_⟩
    · exact getField hc he (has65_15 h) 1 (by simp [List.replicate_succ, ast.pats_bindings, ast.pat_bindings, ALL_DISTINCT]) (fun _ => by simp [List.replicate_succ, pmatch_list, pmatch]) (by simp)
    exact hp

end Aux.M16PartW
