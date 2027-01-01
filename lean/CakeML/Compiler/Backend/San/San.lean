import CakeML.Prelude.M22Library
import CakeML.Compiler.Backend.San.SanDefs
import CakeML.Compiler.Backend.San.SanIoEvent
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
import CakeML.L3MachineCode.Riscv.Model.Riscv
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Replay.EncoderProofsB3
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace San
set_option autoImplicit false
open HOL
open ffi (MappedRead MappedWrite SharedMem ffi_state ffiname io_event shmem_op)
open riscv (TransferControl exception riscv_state)
open targetSem (ffi_interfer_ok machine_config machine_result mmio_pcs_min_index start_pc_ok)

/- HOL4: LENGTH (SND (SND (san_result 10))).io_events = 2 -/
theorem san_io_event_length : LENGTH (ffi_state.io_events (Prod.snd (Prod.snd (san_result 10)))) = 2 := IoEvent.san_io_event_length

/- HOL4: x ≤ 2 ⇔ x = 1 ∨ x = 0 ∨ x = 2 -/
theorem leq_2_cases (x : Nat) : (x ≤ 2) = (x = 1 ∨ x = 0 ∨ x = 2) := by replayed

/- HOL4: x < 2 ⇒ x = 1 ∨ x = 0 -/
theorem lt_2_cases (x : Nat) : x < 2 → x = 1 ∨ x = 0 := by replayed

/- HOL4: SOME 0 = mmio_pcs_min_index [SharedMem MappedRead; SharedMem MappedWrite] -/
theorem san_mmio_pcs_min_index_0 : some 0 = mmio_pcs_min_index [SharedMem MappedRead, SharedMem MappedWrite] := by replayed

/- HOL4: start_pc_ok san_config 32w -/
theorem san_start_pc_ok : start_pc_ok san_config (n2w 32) := by replayed

/- HOL4: ffi_interfer_ok 32w san_config -/
theorem san_ffi_interfer_ok : ffi_interfer_ok (n2w 32) san_config := by replayed

end San
