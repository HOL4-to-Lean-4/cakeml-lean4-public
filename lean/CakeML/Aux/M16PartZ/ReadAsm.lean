import CakeML.Aux.M16PartZ.Numeric

noncomputable section
namespace Aux.M16PartZ
open Classical HOL semanticPrimitives mlstring ml_prog «namespace» ast
open ml_translator hiding Eq And
open Aux.M5PartA
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def choices {α β : Type} (fs : List (α → β)) (xs : List α) : List β :=
  fs.flatMap (fun f => xs.map f)

theorem pick {α β : Type} {fs : List (α → β)} {xs : List α} {f : α → β} {x : α}
    (h : f ∈ fs) (hx : x ∈ xs) : f x ∈ choices fs xs :=
  List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨_, hx, rfl⟩⟩

def normShift : ast.shift → ast.shift
  | .Lsl => .Lsl
  | .Lsr => .Lsr
  | .Asr => .Asr
  | .Ror => .Ror

theorem coverShift : Covers normShift := by
  refine ⟨[ast.shift.Lsl] ++ (
    [ast.shift.Lsr] ++ (
    [ast.shift.Asr] ++ (
    [ast.shift.Ror]))), ?_⟩
  intro x
  cases x <;> rw [normShift]
  · exact List.mem_append_left _ ((List.mem_singleton.mpr rfl))
  · exact List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ((List.mem_singleton.mpr rfl))))

theorem detectShift (x : ast.shift) : Detect AstProg.SHIFT_TYPE normShift x := by
  cases x with
  | Lsl =>
    refine ⟨(0, TypeStamp (mlit "Lsl") 26 0) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [AstProg.SHIFT_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normShift]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Lsr =>
    refine ⟨(0, TypeStamp (mlit "Lsr") 26 1) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [AstProg.SHIFT_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normShift]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Asr =>
    refine ⟨(0, TypeStamp (mlit "Asr") 26 2) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [AstProg.SHIFT_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normShift]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Ror =>
    refine ⟨(0, TypeStamp (mlit "Ror") 26 3) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [AstProg.SHIFT_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normShift]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn

def normBinop : asm.binop → asm.binop
  | .Add => .Add
  | .Sub => .Sub
  | .And => .And
  | .Or => .Or
  | .Xor => .Xor

theorem coverBinop : Covers normBinop := by
  refine ⟨[asm.binop.Add] ++ (
    [asm.binop.Sub] ++ (
    [asm.binop.And] ++ (
    [asm.binop.Or] ++ (
    [asm.binop.Xor])))), ?_⟩
  intro x
  cases x <;> rw [normBinop]
  · exact List.mem_append_left _ ((List.mem_singleton.mpr rfl))
  · exact List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ((List.mem_singleton.mpr rfl)))))

theorem detectBinop (x : asm.binop) : Detect ag32Prog.ASM_BINOP_TYPE normBinop x := by
  cases x with
  | Add =>
    refine ⟨(0, TypeStamp (mlit "Add") 59 0) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_BINOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normBinop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Sub =>
    refine ⟨(0, TypeStamp (mlit "Sub") 59 1) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_BINOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normBinop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | And =>
    refine ⟨(0, TypeStamp (mlit "And") 59 2) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_BINOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normBinop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Or =>
    refine ⟨(0, TypeStamp (mlit "Or") 59 3) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_BINOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normBinop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Xor =>
    refine ⟨(0, TypeStamp (mlit "Xor") 59 4) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_BINOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normBinop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn

def normCmp : asm.cmp → asm.cmp
  | .Equal => .Equal
  | .Lower => .Lower
  | .Less => .Less
  | .Test => .Test
  | .NotEqual => .NotEqual
  | .NotLower => .NotLower
  | .NotLess => .NotLess
  | .NotTest => .NotTest

theorem coverCmp : Covers normCmp := by
  refine ⟨[asm.cmp.Equal] ++ (
    [asm.cmp.Lower] ++ (
    [asm.cmp.Less] ++ (
    [asm.cmp.Test] ++ (
    [asm.cmp.NotEqual] ++ (
    [asm.cmp.NotLower] ++ (
    [asm.cmp.NotLess] ++ (
    [asm.cmp.NotTest]))))))), ?_⟩
  intro x
  cases x <;> rw [normCmp]
  · exact List.mem_append_left _ ((List.mem_singleton.mpr rfl))
  · exact List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ((List.mem_singleton.mpr rfl))))))))

theorem detectCmp (x : asm.cmp) : Detect ag32Prog.ASM_CMP_TYPE normCmp x := by
  cases x with
  | Equal =>
    refine ⟨(0, TypeStamp (mlit "Equal_1") 60 0) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_CMP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normCmp]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Lower =>
    refine ⟨(0, TypeStamp (mlit "Lower") 60 1) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_CMP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normCmp]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Less =>
    refine ⟨(0, TypeStamp (mlit "Less_1") 60 2) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_CMP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normCmp]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Test =>
    refine ⟨(0, TypeStamp (mlit "Test") 60 3) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_CMP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normCmp]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | NotEqual =>
    refine ⟨(0, TypeStamp (mlit "Notequal") 60 4) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_CMP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normCmp]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | NotLower =>
    refine ⟨(0, TypeStamp (mlit "Notlower") 60 5) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_CMP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normCmp]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | NotLess =>
    refine ⟨(0, TypeStamp (mlit "Notless") 60 6) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_CMP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normCmp]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | NotTest =>
    refine ⟨(0, TypeStamp (mlit "Nottest") 60 7) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_CMP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normCmp]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn

def normMemop : asm.memop → asm.memop
  | .Load => .Load
  | .Load8 => .Load8
  | .Load16 => .Load16
  | .Load32 => .Load32
  | .Store => .Store
  | .Store8 => .Store8
  | .Store16 => .Store16
  | .Store32 => .Store32

theorem coverMemop : Covers normMemop := by
  refine ⟨[asm.memop.Load] ++ (
    [asm.memop.Load8] ++ (
    [asm.memop.Load16] ++ (
    [asm.memop.Load32] ++ (
    [asm.memop.Store] ++ (
    [asm.memop.Store8] ++ (
    [asm.memop.Store16] ++ (
    [asm.memop.Store32]))))))), ?_⟩
  intro x
  cases x <;> rw [normMemop]
  · exact List.mem_append_left _ ((List.mem_singleton.mpr rfl))
  · exact List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl)))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ((List.mem_singleton.mpr rfl))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ((List.mem_singleton.mpr rfl))))))))

theorem detectMemop (x : asm.memop) : Detect ag32Prog.ASM_MEMOP_TYPE normMemop x := by
  cases x with
  | Load =>
    refine ⟨(0, TypeStamp (mlit "Load") 63 0) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_MEMOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normMemop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Load8 =>
    refine ⟨(0, TypeStamp (mlit "Load8") 63 1) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_MEMOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normMemop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Load16 =>
    refine ⟨(0, TypeStamp (mlit "Load16") 63 2) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_MEMOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normMemop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Load32 =>
    refine ⟨(0, TypeStamp (mlit "Load32") 63 3) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_MEMOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normMemop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Store =>
    refine ⟨(0, TypeStamp (mlit "Store") 63 4) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_MEMOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normMemop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Store8 =>
    refine ⟨(0, TypeStamp (mlit "Store8") 63 5) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_MEMOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normMemop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Store16 =>
    refine ⟨(0, TypeStamp (mlit "Store16") 63 6) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_MEMOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normMemop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Store32 =>
    refine ⟨(0, TypeStamp (mlit "Store32") 63 7) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_MEMOP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normMemop]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn

def normAddr : asm.addr → asm.addr
  | .Addr x0 x1 => .Addr (cap x0) (clip x1)

theorem coverAddr : Covers normAddr := by
  obtain ⟨xsNat, hNat⟩ := coverNat
  obtain ⟨xsInt, hInt⟩ := coverInt
  refine ⟨choices (choices ([asm.addr.Addr]) xsNat) xsInt, ?_⟩
  intro x
  cases x <;> rw [normAddr]
  · exact pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hInt _)

theorem detectAddr (x : asm.addr) : Detect ag32Prog.ASM_ADDR_TYPE normAddr x := by
  cases x with
  | Addr x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectInt x1
    refine ⟨(2, TypeStamp (mlit "Addr") 64 0) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ADDR_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normAddr]
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl

def normRegImm : asm.reg_imm → asm.reg_imm
  | .Reg x0 => .Reg (cap x0)
  | .Imm x0 => .Imm (clip x0)

theorem coverRegImm : Covers normRegImm := by
  obtain ⟨xsNat, hNat⟩ := coverNat
  obtain ⟨xsInt, hInt⟩ := coverInt
  refine ⟨choices ([asm.reg_imm.Reg]) xsNat ++ (
    choices ([asm.reg_imm.Imm]) xsInt), ?_⟩
  intro x
  cases x <;> rw [normRegImm]
  · exact List.mem_append_left _ (pick ((List.mem_singleton.mpr rfl)) (hNat _))
  · exact List.mem_append_right _ (pick ((List.mem_singleton.mpr rfl)) (hInt _))

theorem detectRegImm (x : asm.reg_imm) : Detect ag32Prog.ASM_REG_IMM_TYPE normRegImm x := by
  cases x with
  | Reg x0 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    refine ⟨(1, TypeStamp (mlit "Reg_1") 61 0) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_REG_IMM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normRegImm]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl
  | Imm x0 =>
    obtain ⟨ks0, d0⟩ := detectInt x0
    refine ⟨(1, TypeStamp (mlit "Imm_1") 61 1) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_REG_IMM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normRegImm]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl

def normArith : asm.arith → asm.arith
  | .Binop x0 x1 x2 x3 => .Binop (normBinop x0) (cap x1) (cap x2) (normRegImm x3)
  | .Shift x0 x1 x2 x3 => .Shift (normShift x0) (cap x1) (cap x2) (normRegImm x3)
  | .Div x0 x1 x2 => .Div (cap x0) (cap x1) (cap x2)
  | .LongMul x0 x1 x2 x3 => .LongMul (cap x0) (cap x1) (cap x2) (cap x3)
  | .LongDiv x0 x1 x2 x3 x4 => .LongDiv (cap x0) (cap x1) (cap x2) (cap x3) (cap x4)
  | .AddCarry x0 x1 x2 x3 => .AddCarry (cap x0) (cap x1) (cap x2) (cap x3)
  | .AddOverflow x0 x1 x2 x3 => .AddOverflow (cap x0) (cap x1) (cap x2) (cap x3)
  | .SubOverflow x0 x1 x2 x3 => .SubOverflow (cap x0) (cap x1) (cap x2) (cap x3)
  | .IMul x0 x1 x2 x3 => .IMul (cap x0) (cap x1) (cap x2) (cap x3)
  | .IDiv x0 x1 x2 x3 => .IDiv (cap x0) (cap x1) (cap x2) (cap x3)

theorem coverArith : Covers normArith := by
  obtain ⟨xsBinop, hBinop⟩ := coverBinop
  obtain ⟨xsNat, hNat⟩ := coverNat
  obtain ⟨xsRegImm, hRegImm⟩ := coverRegImm
  obtain ⟨xsShift, hShift⟩ := coverShift
  refine ⟨choices (choices (choices (choices ([asm.arith.Binop]) xsBinop) xsNat) xsNat) xsRegImm ++ (
    choices (choices (choices (choices ([asm.arith.Shift]) xsShift) xsNat) xsNat) xsRegImm ++ (
    choices (choices (choices ([asm.arith.Div]) xsNat) xsNat) xsNat ++ (
    choices (choices (choices (choices ([asm.arith.LongMul]) xsNat) xsNat) xsNat) xsNat ++ (
    choices (choices (choices (choices (choices ([asm.arith.LongDiv]) xsNat) xsNat) xsNat) xsNat) xsNat ++ (
    choices (choices (choices (choices ([asm.arith.AddCarry]) xsNat) xsNat) xsNat) xsNat ++ (
    choices (choices (choices (choices ([asm.arith.AddOverflow]) xsNat) xsNat) xsNat) xsNat ++ (
    choices (choices (choices (choices ([asm.arith.SubOverflow]) xsNat) xsNat) xsNat) xsNat ++ (
    choices (choices (choices (choices ([asm.arith.IMul]) xsNat) xsNat) xsNat) xsNat ++ (
    choices (choices (choices (choices ([asm.arith.IDiv]) xsNat) xsNat) xsNat) xsNat))))))))), ?_⟩
  intro x
  cases x <;> rw [normArith]
  · exact List.mem_append_left _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hBinop _)) (hNat _)) (hNat _)) (hRegImm _))
  · exact List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hShift _)) (hNat _)) (hNat _)) (hRegImm _)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)) (hNat _)))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)) (hNat _)) (hNat _))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)) (hNat _)))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)) (hNat _))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)) (hNat _)))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)) (hNat _))))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)) (hNat _))))))))))

theorem detectArith (x : asm.arith) : Detect ag32Prog.ASM_ARITH_TYPE normArith x := by
  cases x with
  | Binop x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectBinop x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectRegImm x3
    refine ⟨(4, TypeStamp (mlit "Binop") 62 0) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
  | Shift x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectShift x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectRegImm x3
    refine ⟨(4, TypeStamp (mlit "Shift_1") 62 1) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
  | Div x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Div_1") 62 2) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | LongMul x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectNat x3
    refine ⟨(4, TypeStamp (mlit "Longmul") 62 3) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
  | LongDiv x0 x1 x2 x3 x4 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectNat x3
    obtain ⟨ks4, d4⟩ := detectNat x4
    refine ⟨(5, TypeStamp (mlit "Longdiv") 62 4) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ (ks4 ++ ([])))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    obtain ⟨e4, h4⟩ := d4 c hs.right.right.right.right.left
    refine ⟨check5 n e0 e1 e2 e3 e4, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss5 hn (by decide)
    apply hit5 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
    · apply h4 <;> first | assumption | rfl
  | AddCarry x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectNat x3
    refine ⟨(4, TypeStamp (mlit "Addcarry") 62 5) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
  | AddOverflow x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectNat x3
    refine ⟨(4, TypeStamp (mlit "Addoverflow") 62 6) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
  | SubOverflow x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectNat x3
    refine ⟨(4, TypeStamp (mlit "Suboverflow") 62 7) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
  | IMul x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectNat x3
    refine ⟨(4, TypeStamp (mlit "Imul") 62 8) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
  | IDiv x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    obtain ⟨ks3, d3⟩ := detectNat x3
    refine ⟨(4, TypeStamp (mlit "Idiv") 62 9) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ARITH_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normArith]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl

def normFp : asm.fp → asm.fp
  | .FPLess x0 x1 x2 => .FPLess (cap x0) (cap x1) (cap x2)
  | .FPLessEqual x0 x1 x2 => .FPLessEqual (cap x0) (cap x1) (cap x2)
  | .FPEqual x0 x1 x2 => .FPEqual (cap x0) (cap x1) (cap x2)
  | .FPAbs x0 x1 => .FPAbs (cap x0) (cap x1)
  | .FPNeg x0 x1 => .FPNeg (cap x0) (cap x1)
  | .FPSqrt x0 x1 => .FPSqrt (cap x0) (cap x1)
  | .FPAdd x0 x1 x2 => .FPAdd (cap x0) (cap x1) (cap x2)
  | .FPSub x0 x1 x2 => .FPSub (cap x0) (cap x1) (cap x2)
  | .FPMul x0 x1 x2 => .FPMul (cap x0) (cap x1) (cap x2)
  | .FPDiv x0 x1 x2 => .FPDiv (cap x0) (cap x1) (cap x2)
  | .FPFma x0 x1 x2 => .FPFma (cap x0) (cap x1) (cap x2)
  | .FPMov x0 x1 => .FPMov (cap x0) (cap x1)
  | .FPMovToReg x0 x1 x2 => .FPMovToReg (cap x0) (cap x1) (cap x2)
  | .FPMovFromReg x0 x1 x2 => .FPMovFromReg (cap x0) (cap x1) (cap x2)
  | .FPToInt x0 x1 => .FPToInt (cap x0) (cap x1)
  | .FPFromInt x0 x1 => .FPFromInt (cap x0) (cap x1)

theorem coverFp : Covers normFp := by
  obtain ⟨xsNat, hNat⟩ := coverNat
  refine ⟨choices (choices (choices ([asm.fp.FPLess]) xsNat) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPLessEqual]) xsNat) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPEqual]) xsNat) xsNat) xsNat ++ (
    choices (choices ([asm.fp.FPAbs]) xsNat) xsNat ++ (
    choices (choices ([asm.fp.FPNeg]) xsNat) xsNat ++ (
    choices (choices ([asm.fp.FPSqrt]) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPAdd]) xsNat) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPSub]) xsNat) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPMul]) xsNat) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPDiv]) xsNat) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPFma]) xsNat) xsNat) xsNat ++ (
    choices (choices ([asm.fp.FPMov]) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPMovToReg]) xsNat) xsNat) xsNat ++ (
    choices (choices (choices ([asm.fp.FPMovFromReg]) xsNat) xsNat) xsNat ++ (
    choices (choices ([asm.fp.FPToInt]) xsNat) xsNat ++ (
    choices (choices ([asm.fp.FPFromInt]) xsNat) xsNat))))))))))))))), ?_⟩
  intro x
  cases x <;> rw [normFp]
  · exact List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _))
  · exact List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _))))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)))))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _))))))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)))))))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _))))))))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _)) (hNat _)))))))))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _))))))))))))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hNat _))))))))))))))))

theorem detectFp (x : asm.fp) : Detect ag32Prog.ASM_FP_TYPE normFp x := by
  cases x with
  | FPLess x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpless") 65 0) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPLessEqual x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fplessequal") 65 1) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPEqual x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpequal") 65 2) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPAbs x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    refine ⟨(2, TypeStamp (mlit "Fpabs") 65 3) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss2 hn (by decide)
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
  | FPNeg x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    refine ⟨(2, TypeStamp (mlit "Fpneg") 65 4) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss2 hn (by decide)
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
  | FPSqrt x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    refine ⟨(2, TypeStamp (mlit "Fpsqrt") 65 5) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss2 hn (by decide)
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
  | FPAdd x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpadd") 65 6) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPSub x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpsub") 65 7) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPMul x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpmul") 65 8) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPDiv x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpdiv") 65 9) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPFma x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpfma") 65 10) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPMov x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    refine ⟨(2, TypeStamp (mlit "Fpmov") 65 11) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss2 hn (by decide)
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
  | FPMovToReg x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpmovtoreg") 65 12) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPMovFromReg x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectNat x2
    refine ⟨(3, TypeStamp (mlit "Fpmovfromreg") 65 13) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
  | FPToInt x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    refine ⟨(2, TypeStamp (mlit "Fptoint") 65 14) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss2 hn (by decide)
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
  | FPFromInt x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    refine ⟨(2, TypeStamp (mlit "Fpfromint") 65 15) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_FP_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normFp]
    all_goals try exact miss2 hn (by decide)
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl

def normInst : asm.inst → asm.inst
  | .Skip => .Skip
  | .Const x0 x1 => .Const (cap x0) (clip x1)
  | .Arith x0 => .Arith (normArith x0)
  | .Mem x0 x1 x2 => .Mem (normMemop x0) (cap x1) (normAddr x2)
  | .FP x0 => .FP (normFp x0)

theorem coverInst : Covers normInst := by
  obtain ⟨xsNat, hNat⟩ := coverNat
  obtain ⟨xsInt, hInt⟩ := coverInt
  obtain ⟨xsArith, hArith⟩ := coverArith
  obtain ⟨xsMemop, hMemop⟩ := coverMemop
  obtain ⟨xsAddr, hAddr⟩ := coverAddr
  obtain ⟨xsFp, hFp⟩ := coverFp
  refine ⟨[asm.inst.Skip] ++ (
    choices (choices ([asm.inst.Const]) xsNat) xsInt ++ (
    choices ([asm.inst.Arith]) xsArith ++ (
    choices (choices (choices ([asm.inst.Mem]) xsMemop) xsNat) xsAddr ++ (
    choices ([asm.inst.FP]) xsFp)))), ?_⟩
  intro x
  cases x <;> rw [normInst]
  · exact List.mem_append_left _ ((List.mem_singleton.mpr rfl))
  · exact List.mem_append_right _ (List.mem_append_left _ (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hInt _)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick ((List.mem_singleton.mpr rfl)) (hArith _))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hMemop _)) (hNat _)) (hAddr _)))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (pick ((List.mem_singleton.mpr rfl)) (hFp _)))))

theorem detectInst (x : asm.inst) : Detect ag32Prog.ASM_INST_TYPE normInst x := by
  cases x with
  | Skip =>
    refine ⟨(0, TypeStamp (mlit "Skip") 66 0) :: ([]), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    refine ⟨check0 n, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_INST_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normInst]
    all_goals try exact miss0 hn (by decide)
    exact hit0 hn
  | Const x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectInt x1
    refine ⟨(2, TypeStamp (mlit "Const_1") 66 1) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_INST_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normInst]
    all_goals try exact miss2 hn (by decide)
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
  | Arith x0 =>
    obtain ⟨ks0, d0⟩ := detectArith x0
    refine ⟨(1, TypeStamp (mlit "Arith") 66 2) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_INST_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normInst]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl
  | Mem x0 x1 x2 =>
    obtain ⟨ks0, d0⟩ := detectMemop x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectAddr x2
    refine ⟨(3, TypeStamp (mlit "Mem") 66 3) :: (ks0 ++ (ks1 ++ (ks2 ++ ([])))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    refine ⟨check3 n e0 e1 e2, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_INST_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normInst]
    all_goals try exact miss3 hn (by decide)
    apply hit3 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2
      exact ⟨_, _, rfl, rfl, rfl⟩
  | FP x0 =>
    obtain ⟨ks0, d0⟩ := detectFp x0
    refine ⟨(1, TypeStamp (mlit "Fp") 66 4) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_INST_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normInst]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl

def normAsm : asm.asm → asm.asm
  | .Inst x0 => .Inst (normInst x0)
  | .Jump x0 => .Jump (clip x0)
  | .JumpCmp x0 x1 x2 x3 => .JumpCmp (normCmp x0) (cap x1) (normRegImm x2) (clip x3)
  | .Call x0 => .Call (clip x0)
  | .JumpReg x0 => .JumpReg (cap x0)
  | .Loc x0 x1 => .Loc (cap x0) (clip x1)

theorem coverAsm : Covers normAsm := by
  obtain ⟨xsInst, hInst⟩ := coverInst
  obtain ⟨xsInt, hInt⟩ := coverInt
  obtain ⟨xsCmp, hCmp⟩ := coverCmp
  obtain ⟨xsNat, hNat⟩ := coverNat
  obtain ⟨xsRegImm, hRegImm⟩ := coverRegImm
  refine ⟨choices ([asm.asm.Inst]) xsInst ++ (
    choices ([asm.asm.Jump]) xsInt ++ (
    choices (choices (choices (choices ([asm.asm.JumpCmp]) xsCmp) xsNat) xsRegImm) xsInt ++ (
    choices ([asm.asm.Call]) xsInt ++ (
    choices ([asm.asm.JumpReg]) xsNat ++ (
    choices (choices ([asm.asm.Loc]) xsNat) xsInt))))), ?_⟩
  intro x
  cases x <;> rw [normAsm]
  · exact List.mem_append_left _ (pick ((List.mem_singleton.mpr rfl)) (hInst _))
  · exact List.mem_append_right _ (List.mem_append_left _ (pick ((List.mem_singleton.mpr rfl)) (hInt _)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick (pick (pick (pick ((List.mem_singleton.mpr rfl)) (hCmp _)) (hNat _)) (hRegImm _)) (hInt _))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick ((List.mem_singleton.mpr rfl)) (hInt _)))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pick ((List.mem_singleton.mpr rfl)) (hNat _))))))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (pick (pick ((List.mem_singleton.mpr rfl)) (hNat _)) (hInt _))))))

theorem detectAsm (x : asm.asm) : Detect ag32Prog.ASM_ASM_TYPE normAsm x := by
  cases x with
  | Inst x0 =>
    obtain ⟨ks0, d0⟩ := detectInst x0
    refine ⟨(1, TypeStamp (mlit "Inst") 67 0) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ASM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normAsm]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl
  | Jump x0 =>
    obtain ⟨ks0, d0⟩ := detectInt x0
    refine ⟨(1, TypeStamp (mlit "Jump_1") 67 1) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ASM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normAsm]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl
  | JumpCmp x0 x1 x2 x3 =>
    obtain ⟨ks0, d0⟩ := detectCmp x0
    obtain ⟨ks1, d1⟩ := detectNat x1
    obtain ⟨ks2, d2⟩ := detectRegImm x2
    obtain ⟨ks3, d3⟩ := detectInt x3
    refine ⟨(4, TypeStamp (mlit "Jumpcmp") 67 2) :: (ks0 ++ (ks1 ++ (ks2 ++ (ks3 ++ ([]))))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    obtain ⟨e2, h2⟩ := d2 c hs.right.right.left
    obtain ⟨e3, h3⟩ := d3 c hs.right.right.right.left
    refine ⟨check4 n e0 e1 e2 e3, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ASM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normAsm]
    all_goals try exact miss4 hn (by decide)
    apply hit4 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl
    · apply h2 <;> first | assumption | rfl
    · apply h3 <;> first | assumption | rfl
  | Call x0 =>
    obtain ⟨ks0, d0⟩ := detectInt x0
    refine ⟨(1, TypeStamp (mlit "Call") 67 3) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ASM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normAsm]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl
  | JumpReg x0 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    refine ⟨(1, TypeStamp (mlit "Jumpreg") 67 4) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ASM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normAsm]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl
  | Loc x0 x1 =>
    obtain ⟨ks0, d0⟩ := detectNat x0
    obtain ⟨ks1, d1⟩ := detectInt x1
    refine ⟨(2, TypeStamp (mlit "Loc") 67 5) :: (ks0 ++ (ks1 ++ ([]))), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    obtain ⟨e1, h1⟩ := d1 c hs.right.left
    refine ⟨check2 n e0 e1, ?_⟩
    intro y u h
    cases y <;> rw [ag32Prog.ASM_ASM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normAsm]
    all_goals try exact miss2 hn (by decide)
    apply hit2 hn
    · apply h0 <;> first | assumption | rfl
    · apply h1 <;> first | assumption | rfl

def normSum : Sum asm.binop asm.cmp → Sum asm.binop asm.cmp
  | .inl x0 => .inl (normBinop x0)
  | .inr x0 => .inr (normCmp x0)

theorem coverSum : Covers normSum := by
  obtain ⟨xsBinop, hBinop⟩ := coverBinop
  obtain ⟨xsCmp, hCmp⟩ := coverCmp
  refine ⟨choices ([Sum.inl]) xsBinop ++ (
    choices ([Sum.inr]) xsCmp), ?_⟩
  intro x
  cases x <;> rw [normSum]
  · exact List.mem_append_left _ (pick ((List.mem_singleton.mpr rfl)) (hBinop _))
  · exact List.mem_append_right _ (pick ((List.mem_singleton.mpr rfl)) (hCmp _))

theorem detectSum (x : Sum asm.binop asm.cmp) : Detect (std_prelude.SUM_TYPE ag32Prog.ASM_BINOP_TYPE ag32Prog.ASM_CMP_TYPE) normSum x := by
  cases x with
  | inl x0 =>
    obtain ⟨ks0, d0⟩ := detectBinop x0
    refine ⟨(1, TypeStamp (mlit "Inl") 4 0) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [std_prelude.SUM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normSum]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl
  | inr x0 =>
    obtain ⟨ks0, d0⟩ := detectCmp x0
    refine ⟨(1, TypeStamp (mlit "Inr") 4 1) :: (ks0 ++ ([])), ?_⟩
    intro c hc
    obtain ⟨n, hn⟩ := keyHead hc
    have hs := keyTail hc
    obtain ⟨e0, h0⟩ := d0 c hs.left
    refine ⟨check1 n e0, ?_⟩
    intro y u h
    cases y <;> rw [std_prelude.SUM_TYPE] at h
    all_goals repeat' rcases h with ⟨w, h⟩
    all_goals subst_vars
    all_goals simp [normSum]
    all_goals try exact miss1 hn (by decide)
    apply hit1 hn
    · apply h0 <;> first | assumption | rfl

end Aux.M16PartZ
