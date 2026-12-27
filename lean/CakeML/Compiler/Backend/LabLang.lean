import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.TypeDefinition

noncomputable section
namespace labLang
open HOL backend_common asm

/- HOL4: Type reg = ``:num`` -/
abbrev reg := Nat

/- HOL4: lab = Lab num num -/
inductive lab where
  | Lab : Nat → Nat → lab
  deriving Inhabited
export lab (Lab)

/- HOL4:
  asm_with_lab = Jump lab
               | JumpCmp cmp reg reg_imm lab
               | Call lab
               | LocValue reg lab
               (* following have no label, but have similar semantics *)
               | CallFFI mlstring
               | Install
               | Halt
-/
inductive asm_with_lab where
  | Jump : lab → asm_with_lab
  | JumpCmp : cmp → reg → reg_imm → lab → asm_with_lab
  | Call : lab → asm_with_lab
  | LocValue : reg → lab → asm_with_lab
  | CallFFI : mlstring.mlstring → asm_with_lab
  | Install
  | Halt
  deriving Inhabited
export asm_with_lab (Jump JumpCmp Call LocValue CallFFI Install Halt)

/- HOL4: asm_or_shmem = Asmi asm | ShareMem memop reg (addr) -/
inductive asm_or_shmem where
  | Asmi : asm.asm → asm_or_shmem
  | ShareMem : memop → reg → addr → asm_or_shmem
  deriving Inhabited
export asm_or_shmem (Asmi ShareMem)

/- HOL4:
  line = Label num num num (* section number, label number, length *)
       | Asm asm_or_shmem (word8 list) num (* instruction, encoded instruction, length *)
       | LabAsm asm_with_lab int (word8 list) num
-/
inductive line where
  | Label : Nat → Nat → Nat → line
  | Asm : asm_or_shmem → List word8 → Nat → line
  | LabAsm : asm_with_lab → Int → List word8 → Nat → line
  deriving Inhabited
export line (Label Asm LabAsm)

/- HOL4: sec = Section num (line list) backend_common$metadata -/
inductive sec where
  | Section : Nat → List line → metadata → sec
  deriving Inhabited
export sec (Section)

/- HOL4: Section_num (Section k _ _) = k -/
def Section_num : sec → Nat
  | .Section k _ _ => k

/- HOL4: Section_lines (Section _ lines _) = lines -/
def Section_lines : sec → List line
  | .Section _ lines _ => lines

/- HOL4: Section_metadata (Section _ _ md) = md -/
def Section_metadata : sec → metadata
  | .Section _ _ md => md

/- HOL4: Type prog = ``:sec list`` -/
abbrev prog := List sec

/- HOL4: ∀a0 a1 f. lab_CASE (Lab a0 a1) f = f a0 a1 -/
def lab_CASE {α : Type} (l : lab) (f : Nat → Nat → α) : α :=
  match l with
  | .Lab n m => f n m

/- HOL4:
  (∀a0 f f0 f1 f2 f3 v v0. asm_with_lab_CASE (Jump a0) f f0 f1 f2 f3 v v0 = f a0) ∧
  (∀a0 a1 a2 a3 f f0 f1 f2 f3 v v0. asm_with_lab_CASE (JumpCmp a0 a1 a2 a3) f f0 f1 f2 f3 v v0 = f0 a0 a1 a2 a3) ∧
  (∀a0 f f0 f1 f2 f3 v v0. asm_with_lab_CASE (Call a0) f f0 f1 f2 f3 v v0 = f1 a0) ∧
  (∀a0 a1 f f0 f1 f2 f3 v v0. asm_with_lab_CASE (LocValue a0 a1) f f0 f1 f2 f3 v v0 = f2 a0 a1) ∧
  (∀a0 f f0 f1 f2 f3 v v0. asm_with_lab_CASE (CallFFI a0) f f0 f1 f2 f3 v v0 = f3 a0) ∧
  (∀f f0 f1 f2 f3 v v0. asm_with_lab_CASE Install f f0 f1 f2 f3 v v0 = v) ∧
  ∀f f0 f1 f2 f3 v v0. asm_with_lab_CASE Halt f f0 f1 f2 f3 v v0 = v0
-/
def asm_with_lab_CASE {α : Type} (a : asm_with_lab)
    (f : lab → α) (f0 : cmp → reg → reg_imm → lab → α) (f1 : lab → α)
    (f2 : reg → lab → α) (f3 : mlstring.mlstring → α) (v v0 : α) : α :=
  match a with
  | .Jump l => f l
  | .JumpCmp c r ri l => f0 c r ri l
  | .Call l => f1 l
  | .LocValue r l => f2 r l
  | .CallFFI s => f3 s
  | .Install => v
  | .Halt => v0

/- HOL4: (∀a0 f f0. asm_or_shmem_CASE (Asmi a0) f f0 = f a0) ∧
  ∀a0 a1 a2 f f0. asm_or_shmem_CASE (ShareMem a0 a1 a2) f f0 = f0 a0 a1 a2 -/
def asm_or_shmem_CASE {α : Type} (a : asm_or_shmem)
    (f : asm.asm → α) (f0 : memop → reg → addr → α) : α :=
  match a with
  | .Asmi i => f i
  | .ShareMem m r p => f0 m r p

/- HOL4:
  (∀a0 a1 a2 f f0 f1. line_CASE (Label a0 a1 a2) f f0 f1 = f a0 a1 a2) ∧
  (∀a0 a1 a2 f f0 f1. line_CASE (Asm a0 a1 a2) f f0 f1 = f0 a0 a1 a2) ∧
  ∀a0 a1 a2 a3 f f0 f1. line_CASE (LabAsm a0 a1 a2 a3) f f0 f1 = f1 a0 a1 a2 a3
-/
def line_CASE {α : Type} (l : line) (f : Nat → Nat → Nat → α)
    (f0 : asm_or_shmem → List word8 → Nat → α)
    (f1 : asm_with_lab → Int → List word8 → Nat → α) : α :=
  match l with
  | .Label n m k => f n m k
  | .Asm i bs k => f0 i bs k
  | .LabAsm i pos bs k => f1 i pos bs k

/- HOL4: ∀a0 a1 a2 f. sec_CASE (Section a0 a1 a2) f = f a0 a1 a2 -/
def sec_CASE {α : Type} (s : sec) (f : Nat → List line → metadata → α) : α :=
  match s with
  | .Section n ls md => f n ls md

/- HOL4: ∀a0 a1. lab_size (Lab a0 a1) = 1 + (a0 + a1) -/
def lab_size : lab → Nat
  | .Lab n m => 1 + (n + m)

/- HOL4:
  (∀a0. asm_with_lab_size (Jump a0) = 1 + lab_size a0) ∧
  (∀a0 a1 a2 a3. asm_with_lab_size (JumpCmp a0 a1 a2 a3) = 1 + (cmp_size a0 + (a1 + (reg_imm_size a2 + lab_size a3)))) ∧
  (∀a0. asm_with_lab_size (Call a0) = 1 + lab_size a0) ∧
  (∀a0 a1. asm_with_lab_size (LocValue a0 a1) = 1 + (a0 + lab_size a1)) ∧
  (∀a0. asm_with_lab_size (CallFFI a0) = 1 + mlstring_size a0) ∧ asm_with_lab_size Install = 0 ∧
  asm_with_lab_size Halt = 0
-/
def asm_with_lab_size : asm_with_lab → Nat
  | .Jump l | .Call l => 1 + lab_size l
  | .JumpCmp c r ri l => 1 + (cmp_size c + (r + (reg_imm_size ri + lab_size l)))
  | .LocValue r l => 1 + (r + lab_size l)
  | .CallFFI s => 1 + mlstring.mlstring_size s
  | .Install | .Halt => 0

/- HOL4: (∀a0. asm_or_shmem_size (Asmi a0) = 1 + asm_size a0) ∧
  ∀a0 a1 a2. asm_or_shmem_size (ShareMem a0 a1 a2) = 1 + (memop_size a0 + (a1 + addr_size a2)) -/
def asm_or_shmem_size : asm_or_shmem → Nat
  | .Asmi i => 1 + asm_size i
  | .ShareMem m r p => 1 + (memop_size m + (r + addr_size p))

/- HOL4: (∀a0 a1 a2. line_size (Label a0 a1 a2) = 1 + (a0 + (a1 + a2))) ∧
  (∀a0 a1 a2. line_size (Asm a0 a1 a2) = 1 + (asm_or_shmem_size a0 + (list_size w2n a1 + a2))) ∧
  ∀a0 a1 a2 a3. line_size (LabAsm a0 a1 a2 a3) = 1 + (asm_with_lab_size a0 + (list_size w2n a2 + a3)) -/
def line_size : line → Nat
  | .Label n m k => 1 + (n + (m + k))
  | .Asm i bs k => 1 + (asm_or_shmem_size i + (list_size w2n bs + k))
  | .LabAsm i _ bs k => 1 + (asm_with_lab_size i + (list_size w2n bs + k))

/- HOL4: ∀a0 a1 a2. sec_size (Section a0 a1 a2) = 1 + (a0 + (list_size line_size a1 + metadata_size a2)) -/
def sec_size : sec → Nat
  | .Section n ls md => 1 + (n + (list_size line_size ls + metadata_size md))

/- HOL4: (∀a. lab_ABS (lab_REP a) = a) ∧ ∀r. (λx. T) r ⇔ lab_REP (lab_ABS r) = r -/
opaque lab_bij : HOL.Aux.DatatypeBijection (Nat × Nat) lab := {
  abs := fun (n, m) => .Lab n m
  rep := fun | .Lab n m => (n, m)
  abs_rep := by intro a; cases a; rfl
  rep_abs := by intro r; cases r; rfl
}
/- HOL4: ∀a. lab_ABS (lab_REP a) = a -/
def lab_ABS := lab_bij.abs
/- HOL4: ∀r. (λx. T) r ⇔ lab_REP (lab_ABS r) = r -/
def lab_REP := lab_bij.rep
/- HOL4: lab_CONS = lab_ABS -/
abbrev lab_CONS := lab_ABS

/- HOL4: (∀a. asm_with_lab_ABS (asm_with_lab_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ asm_with_lab_REP (asm_with_lab_ABS r) = r -/
opaque asm_with_lab_bij : HOL.Aux.DatatypeBijection
    (Sum lab (Sum (cmp × reg × reg_imm × lab) (Sum lab
      (Sum (reg × lab) (Sum mlstring.mlstring (Sum Unit Unit)))))) asm_with_lab := {
  abs := fun
    | .inl l => .Jump l
    | .inr (.inl (c, r, ri, l)) => .JumpCmp c r ri l
    | .inr (.inr (.inl l)) => .Call l
    | .inr (.inr (.inr (.inl (r, l)))) => .LocValue r l
    | .inr (.inr (.inr (.inr (.inl s)))) => .CallFFI s
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => .Install
    | .inr (.inr (.inr (.inr (.inr (.inr _))))) => .Halt
  rep := fun
    | .Jump l => .inl l
    | .JumpCmp c r ri l => .inr (.inl (c, r, ri, l))
    | .Call l => .inr (.inr (.inl l))
    | .LocValue r l => .inr (.inr (.inr (.inl (r, l))))
    | .CallFFI s => .inr (.inr (.inr (.inr (.inl s))))
    | .Install => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .Halt => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with l | (p | (l | (q | (s | (u | u))))) <;> rfl
}
/- HOL4: ∀a. asm_with_lab_ABS (asm_with_lab_REP a) = a -/
def asm_with_lab_ABS := asm_with_lab_bij.abs
/- HOL4: ∀r. (λx. T) r ⇔ asm_with_lab_REP (asm_with_lab_ABS r) = r -/
def asm_with_lab_REP := asm_with_lab_bij.rep
/- HOL4: asm_with_lab_CONS = asm_with_lab_ABS -/
abbrev asm_with_lab_CONS := asm_with_lab_ABS

/- HOL4: (∀a. asm_or_shmem_ABS (asm_or_shmem_REP a) = a) ∧
  ∀r. (λx. T) r ⇔ asm_or_shmem_REP (asm_or_shmem_ABS r) = r -/
opaque asm_or_shmem_bij : HOL.Aux.DatatypeBijection
    (Sum asm.asm (memop × reg × addr)) asm_or_shmem := {
  abs := fun
    | .inl i => .Asmi i
    | .inr (m, r, p) => .ShareMem m r p
  rep := fun
    | .Asmi i => .inl i
    | .ShareMem m r p => .inr (m, r, p)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by intro r; cases r <;> rfl
}
/- HOL4: ∀a. asm_or_shmem_ABS (asm_or_shmem_REP a) = a -/
def asm_or_shmem_ABS := asm_or_shmem_bij.abs
/- HOL4: ∀r. (λx. T) r ⇔ asm_or_shmem_REP (asm_or_shmem_ABS r) = r -/
def asm_or_shmem_REP := asm_or_shmem_bij.rep
/- HOL4: asm_or_shmem_CONS = asm_or_shmem_ABS -/
abbrev asm_or_shmem_CONS := asm_or_shmem_ABS

/- HOL4: (∀a. line_ABS (line_REP a) = a) ∧ ∀r. (λx. T) r ⇔ line_REP (line_ABS r) = r -/
opaque line_bij : HOL.Aux.DatatypeBijection
    (Sum (Nat × Nat × Nat) (Sum (asm_or_shmem × List word8 × Nat)
      (asm_with_lab × Int × List word8 × Nat))) line := {
  abs := fun
    | .inl (n, m, k) => .Label n m k
    | .inr (.inl (i, bs, k)) => .Asm i bs k
    | .inr (.inr (i, pos, bs, k)) => .LabAsm i pos bs k
  rep := fun
    | .Label n m k => .inl (n, m, k)
    | .Asm i bs k => .inr (.inl (i, bs, k))
    | .LabAsm i pos bs k => .inr (.inr (i, pos, bs, k))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by intro r; rcases r with p | (q | s) <;> rfl
}
/- HOL4: ∀a. line_ABS (line_REP a) = a -/
def line_ABS := line_bij.abs
/- HOL4: ∀r. (λx. T) r ⇔ line_REP (line_ABS r) = r -/
def line_REP := line_bij.rep
/- HOL4: line_CONS = line_ABS -/
abbrev line_CONS := line_ABS

/- HOL4: (∀a. sec_ABS (sec_REP a) = a) ∧ ∀r. (λx. T) r ⇔ sec_REP (sec_ABS r) = r -/
opaque sec_bij : HOL.Aux.DatatypeBijection (Nat × List line × metadata) sec := {
  abs := fun (n, ls, md) => .Section n ls md
  rep := fun | .Section n ls md => (n, ls, md)
  abs_rep := by intro a; cases a; rfl
  rep_abs := by intro r; rfl
}
/- HOL4: ∀a. sec_ABS (sec_REP a) = a -/
def sec_ABS := sec_bij.abs
/- HOL4: ∀r. (λx. T) r ⇔ sec_REP (sec_ABS r) = r -/
def sec_REP := sec_bij.rep
/- HOL4: sec_CONS = sec_ABS -/
abbrev sec_CONS := sec_ABS

end labLang
