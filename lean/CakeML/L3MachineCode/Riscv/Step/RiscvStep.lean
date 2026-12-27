import CakeML.L3MachineCode.Riscv.Model.Riscv

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace riscv_step
open HOL
open riscv (Decode DecodeRVC NextFetch PC Run Skip SynchronousTrap TransferControl accessType exception fetchType instruction rawInstType rawReadInst riscv_state translateAddr write'NextFetch write'PC)

/- HOL4: ∀f. DecodeAny f = case f of Half h => DecodeRVC h | Word w => Decode w -/
def DecodeAny (f : rawInstType) : instruction :=
  match f with
  | .Half h => DecodeRVC h
  | .Word w => Decode w

/- HOL4: ∀s. Fetch s = (let (w,s) = translateAddr (PC s,Instruction,Read) s in rawReadInst (THE w) s) -/
def Fetch (s : riscv_state) : rawInstType × riscv_state :=
  let (w, s) := translateAddr (PC s, fetchType.Instruction, accessType.Read) s;
  rawReadInst (THE w) s

/- HOL4: ∀v s. update_pc v s = SOME (write'PC v s) -/
def update_pc (v : word (Fin 64)) (s : riscv_state) : Option riscv_state := some (write'PC v s)

/- HOL4: ∀s. NextRISCV s =
      (let
         (f,s) = Fetch s;
         s = Run (DecodeAny f) s
       in
         if s.exception ≠ NoException then NONE
         else
           (let
              pc = PC s
            in
              case NextFetch s of
                NONE => update_pc (pc + Skip s) s
              | SOME (BranchTo a) => update_pc a (write'NextFetch NONE s)
              | SOME Ereturn => NONE
              | SOME Mrts => NONE
              | SOME (Trap v5) => NONE)) -/
def NextRISCV (s : riscv_state) : Option riscv_state :=
  let (f, s) := Fetch s;
  let s := Run (DecodeAny f) s;
  if ¬riscv_state.exception s = exception.NoException then none
  else
    let pc := PC s;
    match NextFetch s with
    | none => update_pc (word_add pc (Skip s)) s
    | some v1 =>
      match v1 with
      | .BranchTo a => update_pc a (write'NextFetch none s)
      | _ => none

end riscv_step
