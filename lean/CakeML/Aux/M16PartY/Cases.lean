import CakeML.Aux.M16PartY.Match

noncomputable section
namespace Aux.M16PartY
open HOL mlstring ast «namespace» semanticPrimitives evaluate ml_prog ml_translator Aux.M5PartA
open ml_translator (Eval)
open Classical

def slot0 : Slot := ⟨0, "Inst", 67, 0, 1⟩
def slot1 : Slot := ⟨1, "Jump_1", 67, 1, 1⟩
def slot2 : Slot := ⟨2, "Jumpcmp", 67, 2, 4⟩
def slot3 : Slot := ⟨3, "Call", 67, 3, 1⟩
def slot4 : Slot := ⟨4, "Jumpreg", 67, 4, 1⟩
def slot5 : Slot := ⟨5, "Loc", 67, 5, 2⟩
def slot6 : Slot := ⟨6, "Skip", 66, 0, 0⟩
def slot7 : Slot := ⟨7, "Const_1", 66, 1, 2⟩
def slot8 : Slot := ⟨8, "Arith", 66, 2, 1⟩
def slot9 : Slot := ⟨9, "Mem", 66, 3, 3⟩
def slot10 : Slot := ⟨10, "Fp", 66, 4, 1⟩
def slot11 : Slot := ⟨11, "Binop", 62, 0, 4⟩
def slot12 : Slot := ⟨12, "Shift_1", 62, 1, 4⟩
def slot13 : Slot := ⟨13, "Div_1", 62, 2, 3⟩
def slot14 : Slot := ⟨14, "Longmul", 62, 3, 4⟩
def slot15 : Slot := ⟨15, "Longdiv", 62, 4, 5⟩
def slot16 : Slot := ⟨16, "Addcarry", 62, 5, 4⟩
def slot17 : Slot := ⟨17, "Addoverflow", 62, 6, 4⟩
def slot18 : Slot := ⟨18, "Suboverflow", 62, 7, 4⟩
def slot19 : Slot := ⟨19, "Imul", 62, 8, 4⟩
def slot20 : Slot := ⟨20, "Idiv", 62, 9, 4⟩
def slot21 : Slot := ⟨21, "Addr", 64, 0, 2⟩
def slot22 : Slot := ⟨22, "Reg_1", 61, 0, 1⟩
def slot23 : Slot := ⟨23, "Imm_1", 61, 1, 1⟩
def slot24 : Slot := ⟨24, "Equal_1", 60, 0, 0⟩
def slot25 : Slot := ⟨25, "Lower", 60, 1, 0⟩
def slot26 : Slot := ⟨26, "Less_1", 60, 2, 0⟩
def slot27 : Slot := ⟨27, "Test", 60, 3, 0⟩
def slot28 : Slot := ⟨28, "Notequal", 60, 4, 0⟩
def slot29 : Slot := ⟨29, "Notlower", 60, 5, 0⟩
def slot30 : Slot := ⟨30, "Notless", 60, 6, 0⟩
def slot31 : Slot := ⟨31, "Nottest", 60, 7, 0⟩
def slot32 : Slot := ⟨32, "Load", 63, 0, 0⟩
def slot33 : Slot := ⟨33, "Load8", 63, 1, 0⟩
def slot34 : Slot := ⟨34, "Load16", 63, 2, 0⟩
def slot35 : Slot := ⟨35, "Load32", 63, 3, 0⟩
def slot36 : Slot := ⟨36, "Store", 63, 4, 0⟩
def slot37 : Slot := ⟨37, "Store8", 63, 5, 0⟩
def slot38 : Slot := ⟨38, "Store16", 63, 6, 0⟩
def slot39 : Slot := ⟨39, "Store32", 63, 7, 0⟩
def slot40 : Slot := ⟨40, "Add", 59, 0, 0⟩
def slot41 : Slot := ⟨41, "Sub", 59, 1, 0⟩
def slot42 : Slot := ⟨42, "And", 59, 2, 0⟩
def slot43 : Slot := ⟨43, "Or", 59, 3, 0⟩
def slot44 : Slot := ⟨44, "Xor", 59, 4, 0⟩
def slot45 : Slot := ⟨45, "Lsl", 26, 0, 0⟩
def slot46 : Slot := ⟨46, "Lsr", 26, 1, 0⟩
def slot47 : Slot := ⟨47, "Asr", 26, 2, 0⟩
def slot48 : Slot := ⟨48, "Ror", 26, 3, 0⟩
def slot49 : Slot := ⟨49, "Inl", 4, 0, 1⟩
def slot50 : Slot := ⟨50, "Inr", 4, 1, 1⟩

def slots : List Slot :=
  [slot0, slot1, slot2, slot3, slot4, slot5, slot6, slot7, slot8, slot9, slot10, slot11, slot12, slot13, slot14, slot15, slot16, slot17, slot18, slot19, slot20, slot21, slot22, slot23, slot24, slot25, slot26, slot27, slot28, slot29, slot30, slot31, slot32, slot33, slot34, slot35, slot36, slot37, slot38, slot39, slot40, slot41, slot42, slot43, slot44, slot45, slot46, slot47, slot48, slot49, slot50]

def Ready (env : sem_env v) := env.c = (context slots).c

theorem readySlot (env : sem_env v) (h : Ready env) (s : Slot)
    (hs : slots[s.key]? = some s) : Supports env s := by
  unfold Supports
  rw [show env.c = _ from h]
  exact lookupSlot slots s s.key hs (by rfl)

def Plan (R : sem_env v → (v → Prop) → Prop) :=
  ∃ e : exp, ∀ env Q, Ready env → R env Q → Eval env e Q

theorem Plan.map {A B : sem_env v → (v → Prop) → Prop} (hb : Plan B)
    (f : ∀ env Q, A env Q → B env Q) : Plan A := by
  obtain ⟨e, he⟩ := hb
  exact ⟨e, fun env Q h a => he env Q h (f env Q a)⟩

theorem onAsm (a : exp) (R : asm.asm → sem_env v → (v → Prop) → Prop)
    (p0 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_INST_TYPE x0) ∧ R (.Inst x0) env Q))
    (p1 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (INT x0) ∧ R (.Jump x0) env Q))
    (p2 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (ag32Prog.ASM_CMP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (ag32Prog.ASM_REG_IMM_TYPE x2) ∧ Eval env e3 (INT x3) ∧ R (.JumpCmp x0 x1 x2 x3) env Q))
    (p3 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (INT x0) ∧ R (.Call x0) env Q))
    (p4 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (NUM x0) ∧ R (.JumpReg x0) env Q))
    (p5 : ∀ (e0 e1 : exp), Plan (fun env Q => ∃ x0 x1,
      Eval env e0 (NUM x0) ∧ Eval env e1 (INT x1) ∧ R (.Loc x0 x1) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (ag32Prog.ASM_ASM_TYPE x) ∧ R x env Q) := by
  obtain ⟨b0, hb0⟩ := p0 (projection slot0 a [Pvar (mlit "x")])
  obtain ⟨b1, hb1⟩ := p1 (projection slot1 a [Pvar (mlit "x")])
  obtain ⟨b2, hb2⟩ := p2 (projection slot2 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot2 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot2 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot2 a [Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b3, hb3⟩ := p3 (projection slot3 a [Pvar (mlit "x")])
  obtain ⟨b4, hb4⟩ := p4 (projection slot4 a [Pvar (mlit "x")])
  obtain ⟨b5, hb5⟩ := p5 (projection slot5 a [Pvar (mlit "x"), Pany]) (projection slot5 a [Pany, Pvar (mlit "x")])
  refine ⟨(branch slot0 a b0 (branch slot1 a b1 (branch slot2 a b2 (branch slot3 a b3 (branch slot4 a b4 (branch slot5 a b5 a)))))), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · rename_i x0
    have ht : HasSlot slot0 (ag32Prog.ASM_ASM_TYPE (.Inst x0)) := by
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchHit (readySlot env he slot0 rfl) ht ha
    apply hb0 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot0 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩
  · rename_i x0
    have ht : HasSlot slot1 (ag32Prog.ASM_ASM_TYPE (.Jump x0)) := by
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchMiss (readySlot env he slot0 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot1 rfl) ht ha
    apply hb1 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot1 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot2 (ag32Prog.ASM_ASM_TYPE (.JumpCmp x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchMiss (readySlot env he slot0 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot1 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot2 rfl) ht ha
    apply hb2 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot2 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩
  · rename_i x0
    have ht : HasSlot slot3 (ag32Prog.ASM_ASM_TYPE (.Call x0)) := by
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchMiss (readySlot env he slot0 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot1 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot2 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot3 rfl) ht ha
    apply hb3 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot3 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩
  · rename_i x0
    have ht : HasSlot slot4 (ag32Prog.ASM_ASM_TYPE (.JumpReg x0)) := by
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchMiss (readySlot env he slot0 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot1 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot2 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot3 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot4 rfl) ht ha
    apply hb4 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot4 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩
  · rename_i x0 x1
    have ht : HasSlot slot5 (ag32Prog.ASM_ASM_TYPE (.Loc x0 x1)) := by
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, v1, rfl, h0, h1⟩ := hw
      exact ⟨[v0, v1], rfl, rfl⟩
    apply branchMiss (readySlot env he slot0 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot1 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot2 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot3 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot4 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot5 rfl) ht ha
    apply hb5 env Q he
    refine ⟨x0, x1, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot5 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ASM_TYPE] at hw
      obtain ⟨v0, v1, rfl, h0, h1⟩ := hw
    · exact ⟨[v0, v1], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1], v1, rfl, rfl, h1, fun _ => rfl⟩

theorem onInst (a : exp) (R : asm.inst → sem_env v → (v → Prop) → Prop)
    (p6 : Plan (fun env Q => R (.Skip) env Q))
    (p7 : ∀ (e0 e1 : exp), Plan (fun env Q => ∃ x0 x1,
      Eval env e0 (NUM x0) ∧ Eval env e1 (INT x1) ∧ R (.Const x0 x1) env Q))
    (p8 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_ARITH_TYPE x0) ∧ R (.Arith x0) env Q))
    (p9 : ∀ (e0 e1 e2 : exp), Plan (fun env Q => ∃ x0 x1 x2,
      Eval env e0 (ag32Prog.ASM_MEMOP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (ag32Prog.ASM_ADDR_TYPE x2) ∧ R (.Mem x0 x1 x2) env Q))
    (p10 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_FP_TYPE x0) ∧ R (.FP x0) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (ag32Prog.ASM_INST_TYPE x) ∧ R x env Q) := by
  obtain ⟨b6, hb6⟩ := p6
  obtain ⟨b7, hb7⟩ := p7 (projection slot7 a [Pvar (mlit "x"), Pany]) (projection slot7 a [Pany, Pvar (mlit "x")])
  obtain ⟨b8, hb8⟩ := p8 (projection slot8 a [Pvar (mlit "x")])
  obtain ⟨b9, hb9⟩ := p9 (projection slot9 a [Pvar (mlit "x"), Pany, Pany]) (projection slot9 a [Pany, Pvar (mlit "x"), Pany]) (projection slot9 a [Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b10, hb10⟩ := p10 (projection slot10 a [Pvar (mlit "x")])
  refine ⟨(branch slot6 a b6 (branch slot7 a b7 (branch slot8 a b8 (branch slot9 a b9 (branch slot10 a b10 a))))), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · have ht : HasSlot slot6 (ag32Prog.ASM_INST_TYPE (.Skip)) := by
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchHit (readySlot env he slot6 rfl) ht ha
    apply hb6 env Q he
    exact hr
  · rename_i x0 x1
    have ht : HasSlot slot7 (ag32Prog.ASM_INST_TYPE (.Const x0 x1)) := by
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      obtain ⟨v0, v1, rfl, h0, h1⟩ := hw
      exact ⟨[v0, v1], rfl, rfl⟩
    apply branchMiss (readySlot env he slot6 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot7 rfl) ht ha
    apply hb7 env Q he
    refine ⟨x0, x1, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot7 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      obtain ⟨v0, v1, rfl, h0, h1⟩ := hw
    · exact ⟨[v0, v1], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1], v1, rfl, rfl, h1, fun _ => rfl⟩
  · rename_i x0
    have ht : HasSlot slot8 (ag32Prog.ASM_INST_TYPE (.Arith x0)) := by
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchMiss (readySlot env he slot6 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot7 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot8 rfl) ht ha
    apply hb8 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot8 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩
  · rename_i x0 x1 x2
    have ht : HasSlot slot9 (ag32Prog.ASM_INST_TYPE (.Mem x0 x1 x2)) := by
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      obtain ⟨v0, v1, v2, rfl, h0, h1, h2⟩ := hw
      exact ⟨[v0, v1, v2], rfl, rfl⟩
    apply branchMiss (readySlot env he slot6 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot7 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot8 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot9 rfl) ht ha
    apply hb9 env Q he
    refine ⟨x0, x1, x2, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot9 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      obtain ⟨v0, v1, v2, rfl, h0, h1, h2⟩ := hw
    · exact ⟨[v0, v1, v2], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2], v2, rfl, rfl, h2, fun _ => rfl⟩
  · rename_i x0
    have ht : HasSlot slot10 (ag32Prog.ASM_INST_TYPE (.FP x0)) := by
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchMiss (readySlot env he slot6 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot7 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot8 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot9 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot10 rfl) ht ha
    apply hb10 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot10 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_INST_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩

theorem onArith (a : exp) (R : asm.arith → sem_env v → (v → Prop) → Prop)
    (p11 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (ag32Prog.ASM_BINOP_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (ag32Prog.ASM_REG_IMM_TYPE x3) ∧ R (.Binop x0 x1 x2 x3) env Q))
    (p12 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (AstProg.SHIFT_TYPE x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (ag32Prog.ASM_REG_IMM_TYPE x3) ∧ R (.Shift x0 x1 x2 x3) env Q))
    (p13 : ∀ (e0 e1 e2 : exp), Plan (fun env Q => ∃ x0 x1 x2,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ R (.Div x0 x1 x2) env Q))
    (p14 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ R (.LongMul x0 x1 x2 x3) env Q))
    (p15 : ∀ (e0 e1 e2 e3 e4 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3 x4,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ Eval env e4 (NUM x4) ∧ R (.LongDiv x0 x1 x2 x3 x4) env Q))
    (p16 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ R (.AddCarry x0 x1 x2 x3) env Q))
    (p17 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ R (.AddOverflow x0 x1 x2 x3) env Q))
    (p18 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ R (.SubOverflow x0 x1 x2 x3) env Q))
    (p19 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ R (.IMul x0 x1 x2 x3) env Q))
    (p20 : ∀ (e0 e1 e2 e3 : exp), Plan (fun env Q => ∃ x0 x1 x2 x3,
      Eval env e0 (NUM x0) ∧ Eval env e1 (NUM x1) ∧ Eval env e2 (NUM x2) ∧ Eval env e3 (NUM x3) ∧ R (.IDiv x0 x1 x2 x3) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (ag32Prog.ASM_ARITH_TYPE x) ∧ R x env Q) := by
  obtain ⟨b11, hb11⟩ := p11 (projection slot11 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot11 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot11 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot11 a [Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b12, hb12⟩ := p12 (projection slot12 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot12 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot12 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot12 a [Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b13, hb13⟩ := p13 (projection slot13 a [Pvar (mlit "x"), Pany, Pany]) (projection slot13 a [Pany, Pvar (mlit "x"), Pany]) (projection slot13 a [Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b14, hb14⟩ := p14 (projection slot14 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot14 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot14 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot14 a [Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b15, hb15⟩ := p15 (projection slot15 a [Pvar (mlit "x"), Pany, Pany, Pany, Pany]) (projection slot15 a [Pany, Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot15 a [Pany, Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot15 a [Pany, Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot15 a [Pany, Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b16, hb16⟩ := p16 (projection slot16 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot16 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot16 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot16 a [Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b17, hb17⟩ := p17 (projection slot17 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot17 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot17 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot17 a [Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b18, hb18⟩ := p18 (projection slot18 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot18 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot18 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot18 a [Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b19, hb19⟩ := p19 (projection slot19 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot19 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot19 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot19 a [Pany, Pany, Pany, Pvar (mlit "x")])
  obtain ⟨b20, hb20⟩ := p20 (projection slot20 a [Pvar (mlit "x"), Pany, Pany, Pany]) (projection slot20 a [Pany, Pvar (mlit "x"), Pany, Pany]) (projection slot20 a [Pany, Pany, Pvar (mlit "x"), Pany]) (projection slot20 a [Pany, Pany, Pany, Pvar (mlit "x")])
  refine ⟨(branch slot11 a b11 (branch slot12 a b12 (branch slot13 a b13 (branch slot14 a b14 (branch slot15 a b15 (branch slot16 a b16 (branch slot17 a b17 (branch slot18 a b18 (branch slot19 a b19 (branch slot20 a b20 a)))))))))), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot11 (ag32Prog.ASM_ARITH_TYPE (.Binop x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchHit (readySlot env he slot11 rfl) ht ha
    apply hb11 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot11 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot12 (ag32Prog.ASM_ARITH_TYPE (.Shift x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot12 rfl) ht ha
    apply hb12 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot12 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩
  · rename_i x0 x1 x2
    have ht : HasSlot slot13 (ag32Prog.ASM_ARITH_TYPE (.Div x0 x1 x2)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, rfl, h0, h1, h2⟩ := hw
      exact ⟨[v0, v1, v2], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot12 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot13 rfl) ht ha
    apply hb13 env Q he
    refine ⟨x0, x1, x2, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot13 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, rfl, h0, h1, h2⟩ := hw
    · exact ⟨[v0, v1, v2], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2], v2, rfl, rfl, h2, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot14 (ag32Prog.ASM_ARITH_TYPE (.LongMul x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot12 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot13 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot14 rfl) ht ha
    apply hb14 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot14 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3 x4
    have ht : HasSlot slot15 (ag32Prog.ASM_ARITH_TYPE (.LongDiv x0 x1 x2 x3 x4)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, v4, rfl, h0, h1, h2, h3, h4⟩ := hw
      exact ⟨[v0, v1, v2, v3, v4], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot12 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot13 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot14 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot15 rfl) ht ha
    apply hb15 env Q he
    refine ⟨x0, x1, x2, x3, x4, ?_, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot15 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, v4, rfl, h0, h1, h2, h3, h4⟩ := hw
    · exact ⟨[v0, v1, v2, v3, v4], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3, v4], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3, v4], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3, v4], v3, rfl, rfl, h3, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3, v4], v4, rfl, rfl, h4, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot16 (ag32Prog.ASM_ARITH_TYPE (.AddCarry x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot12 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot13 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot14 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot15 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot16 rfl) ht ha
    apply hb16 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot16 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot17 (ag32Prog.ASM_ARITH_TYPE (.AddOverflow x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot12 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot13 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot14 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot15 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot16 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot17 rfl) ht ha
    apply hb17 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot17 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot18 (ag32Prog.ASM_ARITH_TYPE (.SubOverflow x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot12 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot13 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot14 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot15 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot16 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot17 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot18 rfl) ht ha
    apply hb18 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot18 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot19 (ag32Prog.ASM_ARITH_TYPE (.IMul x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot12 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot13 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot14 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot15 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot16 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot17 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot18 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot19 rfl) ht ha
    apply hb19 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot19 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩
  · rename_i x0 x1 x2 x3
    have ht : HasSlot slot20 (ag32Prog.ASM_ARITH_TYPE (.IDiv x0 x1 x2 x3)) := by
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
      exact ⟨[v0, v1, v2, v3], rfl, rfl⟩
    apply branchMiss (readySlot env he slot11 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot12 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot13 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot14 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot15 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot16 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot17 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot18 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot19 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot20 rfl) ht ha
    apply hb20 env Q he
    refine ⟨x0, x1, x2, x3, ?_, ?_, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot20 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ARITH_TYPE] at hw
      obtain ⟨v0, v1, v2, v3, rfl, h0, h1, h2, h3⟩ := hw
    · exact ⟨[v0, v1, v2, v3], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v1, rfl, rfl, h1, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v2, rfl, rfl, h2, fun _ => rfl⟩
    · exact ⟨[v0, v1, v2, v3], v3, rfl, rfl, h3, fun _ => rfl⟩

theorem onAddr (a : exp) (R : asm.addr → sem_env v → (v → Prop) → Prop)
    (p21 : ∀ (e0 e1 : exp), Plan (fun env Q => ∃ x0 x1,
      Eval env e0 (NUM x0) ∧ Eval env e1 (INT x1) ∧ R (.Addr x0 x1) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (ag32Prog.ASM_ADDR_TYPE x) ∧ R x env Q) := by
  obtain ⟨b21, hb21⟩ := p21 (projection slot21 a [Pvar (mlit "x"), Pany]) (projection slot21 a [Pany, Pvar (mlit "x")])
  refine ⟨(branch slot21 a b21 a), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · rename_i x0 x1
    have ht : HasSlot slot21 (ag32Prog.ASM_ADDR_TYPE (.Addr x0 x1)) := by
      intro w hw
      rw [ag32Prog.ASM_ADDR_TYPE] at hw
      obtain ⟨v0, v1, rfl, h0, h1⟩ := hw
      exact ⟨[v0, v1], rfl, rfl⟩
    apply branchHit (readySlot env he slot21 rfl) ht ha
    apply hb21 env Q he
    refine ⟨x0, x1, ?_, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot21 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_ADDR_TYPE] at hw
      obtain ⟨v0, v1, rfl, h0, h1⟩ := hw
    · exact ⟨[v0, v1], v0, rfl, rfl, h0, fun _ => rfl⟩
    · exact ⟨[v0, v1], v1, rfl, rfl, h1, fun _ => rfl⟩

theorem onReg (a : exp) (R : asm.reg_imm → sem_env v → (v → Prop) → Prop)
    (p22 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (NUM x0) ∧ R (.Reg x0) env Q))
    (p23 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (INT x0) ∧ R (.Imm x0) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (ag32Prog.ASM_REG_IMM_TYPE x) ∧ R x env Q) := by
  obtain ⟨b22, hb22⟩ := p22 (projection slot22 a [Pvar (mlit "x")])
  obtain ⟨b23, hb23⟩ := p23 (projection slot23 a [Pvar (mlit "x")])
  refine ⟨(branch slot22 a b22 (branch slot23 a b23 a)), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · rename_i x0
    have ht : HasSlot slot22 (ag32Prog.ASM_REG_IMM_TYPE (.Reg x0)) := by
      intro w hw
      rw [ag32Prog.ASM_REG_IMM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchHit (readySlot env he slot22 rfl) ht ha
    apply hb22 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot22 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_REG_IMM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩
  · rename_i x0
    have ht : HasSlot slot23 (ag32Prog.ASM_REG_IMM_TYPE (.Imm x0)) := by
      intro w hw
      rw [ag32Prog.ASM_REG_IMM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchMiss (readySlot env he slot22 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot23 rfl) ht ha
    apply hb23 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot23 rfl) ha rfl rfl
      intro w hw
      rw [ag32Prog.ASM_REG_IMM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩

theorem onCmp (a : exp) (R : asm.cmp → sem_env v → (v → Prop) → Prop)
    (p24 : Plan (fun env Q => R (.Equal) env Q))
    (p25 : Plan (fun env Q => R (.Lower) env Q))
    (p26 : Plan (fun env Q => R (.Less) env Q))
    (p27 : Plan (fun env Q => R (.Test) env Q))
    (p28 : Plan (fun env Q => R (.NotEqual) env Q))
    (p29 : Plan (fun env Q => R (.NotLower) env Q))
    (p30 : Plan (fun env Q => R (.NotLess) env Q))
    (p31 : Plan (fun env Q => R (.NotTest) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (ag32Prog.ASM_CMP_TYPE x) ∧ R x env Q) := by
  obtain ⟨b24, hb24⟩ := p24
  obtain ⟨b25, hb25⟩ := p25
  obtain ⟨b26, hb26⟩ := p26
  obtain ⟨b27, hb27⟩ := p27
  obtain ⟨b28, hb28⟩ := p28
  obtain ⟨b29, hb29⟩ := p29
  obtain ⟨b30, hb30⟩ := p30
  obtain ⟨b31, hb31⟩ := p31
  refine ⟨(branch slot24 a b24 (branch slot25 a b25 (branch slot26 a b26 (branch slot27 a b27 (branch slot28 a b28 (branch slot29 a b29 (branch slot30 a b30 (branch slot31 a b31 a)))))))), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · have ht : HasSlot slot24 (ag32Prog.ASM_CMP_TYPE (.Equal)) := by
      intro w hw
      rw [ag32Prog.ASM_CMP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchHit (readySlot env he slot24 rfl) ht ha
    apply hb24 env Q he
    exact hr
  · have ht : HasSlot slot25 (ag32Prog.ASM_CMP_TYPE (.Lower)) := by
      intro w hw
      rw [ag32Prog.ASM_CMP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot24 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot25 rfl) ht ha
    apply hb25 env Q he
    exact hr
  · have ht : HasSlot slot26 (ag32Prog.ASM_CMP_TYPE (.Less)) := by
      intro w hw
      rw [ag32Prog.ASM_CMP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot24 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot25 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot26 rfl) ht ha
    apply hb26 env Q he
    exact hr
  · have ht : HasSlot slot27 (ag32Prog.ASM_CMP_TYPE (.Test)) := by
      intro w hw
      rw [ag32Prog.ASM_CMP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot24 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot25 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot26 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot27 rfl) ht ha
    apply hb27 env Q he
    exact hr
  · have ht : HasSlot slot28 (ag32Prog.ASM_CMP_TYPE (.NotEqual)) := by
      intro w hw
      rw [ag32Prog.ASM_CMP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot24 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot25 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot26 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot27 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot28 rfl) ht ha
    apply hb28 env Q he
    exact hr
  · have ht : HasSlot slot29 (ag32Prog.ASM_CMP_TYPE (.NotLower)) := by
      intro w hw
      rw [ag32Prog.ASM_CMP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot24 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot25 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot26 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot27 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot28 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot29 rfl) ht ha
    apply hb29 env Q he
    exact hr
  · have ht : HasSlot slot30 (ag32Prog.ASM_CMP_TYPE (.NotLess)) := by
      intro w hw
      rw [ag32Prog.ASM_CMP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot24 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot25 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot26 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot27 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot28 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot29 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot30 rfl) ht ha
    apply hb30 env Q he
    exact hr
  · have ht : HasSlot slot31 (ag32Prog.ASM_CMP_TYPE (.NotTest)) := by
      intro w hw
      rw [ag32Prog.ASM_CMP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot24 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot25 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot26 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot27 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot28 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot29 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot30 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot31 rfl) ht ha
    apply hb31 env Q he
    exact hr

theorem onMem (a : exp) (R : asm.memop → sem_env v → (v → Prop) → Prop)
    (p32 : Plan (fun env Q => R (.Load) env Q))
    (p33 : Plan (fun env Q => R (.Load8) env Q))
    (p34 : Plan (fun env Q => R (.Load16) env Q))
    (p35 : Plan (fun env Q => R (.Load32) env Q))
    (p36 : Plan (fun env Q => R (.Store) env Q))
    (p37 : Plan (fun env Q => R (.Store8) env Q))
    (p38 : Plan (fun env Q => R (.Store16) env Q))
    (p39 : Plan (fun env Q => R (.Store32) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (ag32Prog.ASM_MEMOP_TYPE x) ∧ R x env Q) := by
  obtain ⟨b32, hb32⟩ := p32
  obtain ⟨b33, hb33⟩ := p33
  obtain ⟨b34, hb34⟩ := p34
  obtain ⟨b35, hb35⟩ := p35
  obtain ⟨b36, hb36⟩ := p36
  obtain ⟨b37, hb37⟩ := p37
  obtain ⟨b38, hb38⟩ := p38
  obtain ⟨b39, hb39⟩ := p39
  refine ⟨(branch slot32 a b32 (branch slot33 a b33 (branch slot34 a b34 (branch slot35 a b35 (branch slot36 a b36 (branch slot37 a b37 (branch slot38 a b38 (branch slot39 a b39 a)))))))), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · have ht : HasSlot slot32 (ag32Prog.ASM_MEMOP_TYPE (.Load)) := by
      intro w hw
      rw [ag32Prog.ASM_MEMOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchHit (readySlot env he slot32 rfl) ht ha
    apply hb32 env Q he
    exact hr
  · have ht : HasSlot slot33 (ag32Prog.ASM_MEMOP_TYPE (.Load8)) := by
      intro w hw
      rw [ag32Prog.ASM_MEMOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot32 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot33 rfl) ht ha
    apply hb33 env Q he
    exact hr
  · have ht : HasSlot slot34 (ag32Prog.ASM_MEMOP_TYPE (.Load16)) := by
      intro w hw
      rw [ag32Prog.ASM_MEMOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot32 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot33 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot34 rfl) ht ha
    apply hb34 env Q he
    exact hr
  · have ht : HasSlot slot35 (ag32Prog.ASM_MEMOP_TYPE (.Load32)) := by
      intro w hw
      rw [ag32Prog.ASM_MEMOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot32 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot33 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot34 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot35 rfl) ht ha
    apply hb35 env Q he
    exact hr
  · have ht : HasSlot slot36 (ag32Prog.ASM_MEMOP_TYPE (.Store)) := by
      intro w hw
      rw [ag32Prog.ASM_MEMOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot32 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot33 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot34 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot35 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot36 rfl) ht ha
    apply hb36 env Q he
    exact hr
  · have ht : HasSlot slot37 (ag32Prog.ASM_MEMOP_TYPE (.Store8)) := by
      intro w hw
      rw [ag32Prog.ASM_MEMOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot32 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot33 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot34 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot35 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot36 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot37 rfl) ht ha
    apply hb37 env Q he
    exact hr
  · have ht : HasSlot slot38 (ag32Prog.ASM_MEMOP_TYPE (.Store16)) := by
      intro w hw
      rw [ag32Prog.ASM_MEMOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot32 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot33 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot34 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot35 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot36 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot37 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot38 rfl) ht ha
    apply hb38 env Q he
    exact hr
  · have ht : HasSlot slot39 (ag32Prog.ASM_MEMOP_TYPE (.Store32)) := by
      intro w hw
      rw [ag32Prog.ASM_MEMOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot32 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot33 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot34 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot35 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot36 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot37 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot38 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot39 rfl) ht ha
    apply hb39 env Q he
    exact hr

theorem onBin (a : exp) (R : asm.binop → sem_env v → (v → Prop) → Prop)
    (p40 : Plan (fun env Q => R (.Add) env Q))
    (p41 : Plan (fun env Q => R (.Sub) env Q))
    (p42 : Plan (fun env Q => R (.And) env Q))
    (p43 : Plan (fun env Q => R (.Or) env Q))
    (p44 : Plan (fun env Q => R (.Xor) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (ag32Prog.ASM_BINOP_TYPE x) ∧ R x env Q) := by
  obtain ⟨b40, hb40⟩ := p40
  obtain ⟨b41, hb41⟩ := p41
  obtain ⟨b42, hb42⟩ := p42
  obtain ⟨b43, hb43⟩ := p43
  obtain ⟨b44, hb44⟩ := p44
  refine ⟨(branch slot40 a b40 (branch slot41 a b41 (branch slot42 a b42 (branch slot43 a b43 (branch slot44 a b44 a))))), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · have ht : HasSlot slot40 (ag32Prog.ASM_BINOP_TYPE (.Add)) := by
      intro w hw
      rw [ag32Prog.ASM_BINOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchHit (readySlot env he slot40 rfl) ht ha
    apply hb40 env Q he
    exact hr
  · have ht : HasSlot slot41 (ag32Prog.ASM_BINOP_TYPE (.Sub)) := by
      intro w hw
      rw [ag32Prog.ASM_BINOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot40 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot41 rfl) ht ha
    apply hb41 env Q he
    exact hr
  · have ht : HasSlot slot42 (ag32Prog.ASM_BINOP_TYPE (.And)) := by
      intro w hw
      rw [ag32Prog.ASM_BINOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot40 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot41 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot42 rfl) ht ha
    apply hb42 env Q he
    exact hr
  · have ht : HasSlot slot43 (ag32Prog.ASM_BINOP_TYPE (.Or)) := by
      intro w hw
      rw [ag32Prog.ASM_BINOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot40 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot41 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot42 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot43 rfl) ht ha
    apply hb43 env Q he
    exact hr
  · have ht : HasSlot slot44 (ag32Prog.ASM_BINOP_TYPE (.Xor)) := by
      intro w hw
      rw [ag32Prog.ASM_BINOP_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot40 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot41 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot42 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot43 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot44 rfl) ht ha
    apply hb44 env Q he
    exact hr

theorem onShift (a : exp) (R : ast.shift → sem_env v → (v → Prop) → Prop)
    (p45 : Plan (fun env Q => R (.Lsl) env Q))
    (p46 : Plan (fun env Q => R (.Lsr) env Q))
    (p47 : Plan (fun env Q => R (.Asr) env Q))
    (p48 : Plan (fun env Q => R (.Ror) env Q))
    : Plan (fun env Q => ∃ x, Eval env a (AstProg.SHIFT_TYPE x) ∧ R x env Q) := by
  obtain ⟨b45, hb45⟩ := p45
  obtain ⟨b46, hb46⟩ := p46
  obtain ⟨b47, hb47⟩ := p47
  obtain ⟨b48, hb48⟩ := p48
  refine ⟨(branch slot45 a b45 (branch slot46 a b46 (branch slot47 a b47 (branch slot48 a b48 a)))), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · have ht : HasSlot slot45 (AstProg.SHIFT_TYPE (.Lsl)) := by
      intro w hw
      rw [AstProg.SHIFT_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchHit (readySlot env he slot45 rfl) ht ha
    apply hb45 env Q he
    exact hr
  · have ht : HasSlot slot46 (AstProg.SHIFT_TYPE (.Lsr)) := by
      intro w hw
      rw [AstProg.SHIFT_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot45 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot46 rfl) ht ha
    apply hb46 env Q he
    exact hr
  · have ht : HasSlot slot47 (AstProg.SHIFT_TYPE (.Asr)) := by
      intro w hw
      rw [AstProg.SHIFT_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot45 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot46 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot47 rfl) ht ha
    apply hb47 env Q he
    exact hr
  · have ht : HasSlot slot48 (AstProg.SHIFT_TYPE (.Ror)) := by
      intro w hw
      rw [AstProg.SHIFT_TYPE] at hw
      subst w
      exact ⟨[], rfl, rfl⟩
    apply branchMiss (readySlot env he slot45 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot46 rfl) ht rfl (by decide) ha
    apply branchMiss (readySlot env he slot47 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot48 rfl) ht ha
    apply hb48 env Q he
    exact hr

theorem onSum (a : exp) (R : Sum asm.binop asm.cmp → sem_env v → (v → Prop) → Prop)
    (p49 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_BINOP_TYPE x0) ∧ R (.inl x0) env Q))
    (p50 : ∀ (e0 : exp), Plan (fun env Q => ∃ x0,
      Eval env e0 (ag32Prog.ASM_CMP_TYPE x0) ∧ R (.inr x0) env Q))
    : Plan (fun env Q => ∃ x, Eval env a ((std_prelude.SUM_TYPE ag32Prog.ASM_BINOP_TYPE ag32Prog.ASM_CMP_TYPE) x) ∧ R x env Q) := by
  obtain ⟨b49, hb49⟩ := p49 (projection slot49 a [Pvar (mlit "x")])
  obtain ⟨b50, hb50⟩ := p50 (projection slot50 a [Pvar (mlit "x")])
  refine ⟨(branch slot49 a b49 (branch slot50 a b50 a)), ?_⟩
  rintro env Q he ⟨x, ha, hr⟩
  cases x
  · rename_i x0
    have ht : HasSlot slot49 ((std_prelude.SUM_TYPE ag32Prog.ASM_BINOP_TYPE ag32Prog.ASM_CMP_TYPE) (.inl x0)) := by
      intro w hw
      rw [std_prelude.SUM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchHit (readySlot env he slot49 rfl) ht ha
    apply hb49 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot49 rfl) ha rfl rfl
      intro w hw
      rw [std_prelude.SUM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩
  · rename_i x0
    have ht : HasSlot slot50 ((std_prelude.SUM_TYPE ag32Prog.ASM_BINOP_TYPE ag32Prog.ASM_CMP_TYPE) (.inr x0)) := by
      intro w hw
      rw [std_prelude.SUM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
      exact ⟨[v0], rfl, rfl⟩
    apply branchMiss (readySlot env he slot49 rfl) ht rfl (by decide) ha
    apply branchHit (readySlot env he slot50 rfl) ht ha
    apply hb50 env Q he
    refine ⟨x0, ?_, hr⟩
    all_goals
      apply projectEval (readySlot env he slot50 rfl) ha rfl rfl
      intro w hw
      rw [std_prelude.SUM_TYPE] at hw
      obtain ⟨v0, rfl, h0⟩ := hw
    · exact ⟨[v0], v0, rfl, rfl, h0, fun _ => rfl⟩

end Aux.M16PartY
