import CakeML.Prelude.M21LibraryB
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Backend.Semantics.TargetItreeSem
import CakeML.Compiler.Backend.Semantics.TargetItreePropsDefs
import CakeML.Semantics.AltSemantics.Proofs.ItreeSemanticsProps
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace target_itreeEquiv
open HOL
open asm (addr asm_config)
open asmProps (target)
open ffi (FFI_outcome Resource_limit_hit Success call_FFI ffi_outcome ffi_result ffi_state ffiname final_event outcome shmem_op)
open misc (find_index)
open mlstring (mlstring)
open targetSem (apply_oracle encoded_bytes_in_mem is_valid_mapped_read is_valid_mapped_write machine_config machine_result read_ffi_bytearray read_ffi_bytearrays)
open target_itreeSem (result)

/- HOL4: ∀ms mc k ffi.
    evaluate' mc ffi k ms =
    if k = 0 then (TimeOut,mc,ms,ffi)
    else if mc.target.get_pc ms ∈ mc.prog_addresses DIFF set mc.ffi_entry_pcs then
      if encoded_bytes_in_mem mc.target.config (mc.target.get_pc ms) (mc.target.get_byte ms) mc.prog_addresses then
        (let
           ms1 = mc.target.next ms;
           (ms2,new_oracle) = apply_oracle mc.next_interfer ms1;
           mc' = mc with next_interfer := new_oracle
         in
           if
             EVERY mc'.target.state_ok [ms; ms1; ms2] ∧
             ∀x. x ∉ mc'.prog_addresses ⇒ mc'.target.get_byte ms1 x = mc'.target.get_byte ms x
           then
             evaluate' mc' ffi (k − 1) ms2
           else (Error,mc',ms,ffi))
      else (Error,mc,ms,ffi)
    else if mc.target.get_pc ms = mc.halt_pc then
      (if mc.target.get_reg ms mc.ptr_reg = 0w then Halt Success else Halt Resource_limit_hit,mc,ms,ffi)
    else if mc.target.get_pc ms = mc.install_pc then
      case read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms of
        NONE => (Error,mc,ms,ffi)
      | SOME bytes =>
        (let
           (ms1,new_oracle) = apply_oracle mc.install_interfer (bytes,ms);
           mc' = mc with install_interfer := new_oracle
         in
           evaluate' mc' ffi (k − 1) ms1)
    else
      case find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 of
        NONE => (Error,mc,ms,ffi)
      | SOME ffi_index =>
        case mc.ffi_names❲ffi_index❳ of
          ExtCall v1 =>
            (case ALOOKUP mc.mmio_info ffi_index of
               NONE =>
                 (case read_ffi_bytearrays mc ms of
                    (NONE,v3) => (Error,mc,ms,ffi)
                  | (SOME bytes,NONE) => (Error,mc,ms,ffi)
                  | (SOME bytes,SOME bytes2) =>
                    case call_FFI ffi mc.ffi_names❲ffi_index❳ bytes bytes2 of
                      FFI_return new_ffi new_bytes =>
                        (let
                           (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms);
                           mc' = mc with ffi_interfer := new_oracle
                         in
                           evaluate' mc' new_ffi (k − 1) ms1)
                    | FFI_final outcome => (Halt (FFI_outcome outcome),mc,ms,ffi))
             | SOME v => (Error,mc,ms,ffi))
        | SharedMem op =>
          case ALOOKUP mc.mmio_info ffi_index of
            NONE => (Error,mc,ms,ffi)
          | SOME (nb,a,reg,pc') =>
            case op of
              MappedRead =>
                (case a of
                   Addr r off =>
                     (let
                        ad = mc.target.get_reg ms r + i2w off
                      in
                        if
                          (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
                          is_valid_mapped_read (mc.target.get_pc ms) nb a reg pc' mc.target ms mc.prog_addresses
                        then
                          case call_FFI ffi mc.ffi_names❲ffi_index❳ [nb] (word_to_bytes ad F) of
                            FFI_return new_ffi new_bytes =>
                              (let
                                 (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms);
                                 mc' = mc with ffi_interfer := new_oracle
                               in
                                 evaluate' mc' new_ffi (k − 1) ms1)
                          | FFI_final outcome => (Halt (FFI_outcome outcome),mc,ms,ffi)
                        else (Error,mc,ms,ffi)))
            | MappedWrite =>
              case a of
                Addr r off =>
                  (let
                     ad = mc.target.get_reg ms r + i2w off
                   in
                     if
                       (if nb = 0w then w2n ad MOD (dimindex (:β) DIV 8) = 0 else T) ∧ ad ∈ mc.shared_addresses ∧
                       is_valid_mapped_write (mc.target.get_pc ms) nb a reg pc' mc.target ms mc.prog_addresses
                     then
                       case
                         call_FFI ffi mc.ffi_names❲ffi_index❳ [nb]
                           ((let
                               w = mc.target.get_reg ms reg
                             in
                               if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++
                            word_to_bytes ad F)
                       of
                         FFI_return new_ffi new_bytes =>
                           (let
                              (ms1,new_oracle) = apply_oracle mc.ffi_interfer (ffi_index,new_bytes,ms);
                              mc' = mc with ffi_interfer := new_oracle
                            in
                              evaluate' mc' new_ffi (k − 1) ms1)
                       | FFI_final outcome => (Halt (FFI_outcome outcome),mc,ms,ffi)
                     else (Error,mc,ms,ffi)) -/
def evaluate' {α β γ ffiT : Type} (mc : machine_config β α γ) (ffi : ffi_state ffiT) (k : Nat) (ms : α) : machine_result × machine_config β α γ × α × ffi_state ffiT :=
  if k = 0 then (machine_result.TimeOut, mc, ms, ffi)
  else
    if
        IN (target.get_pc (machine_config.target mc) ms)
          (DIFF (machine_config.prog_addresses mc) (LIST_TO_SET (machine_config.ffi_entry_pcs mc))) then
      if
          encoded_bytes_in_mem (target.config (machine_config.target mc)) (target.get_pc (machine_config.target mc) ms)
            (target.get_byte (machine_config.target mc) ms) (machine_config.prog_addresses mc) then
        let ms1 := target.next (machine_config.target mc) ms;
        let (ms2, new_oracle) := apply_oracle (machine_config.next_interfer mc) ms1;
        let mc' := { mc with next_interfer := new_oracle };
        if
            EVERY (target.state_ok (machine_config.target mc')) [ms, ms1, ms2] ∧
              ∀ (x : word β),
                ¬IN x (machine_config.prog_addresses mc') →
                  target.get_byte (machine_config.target mc') ms1 x =
                    target.get_byte (machine_config.target mc') ms x then
          evaluate' mc' ffi (k - 1) ms2
        else (machine_result.Error, mc', ms, ffi)
      else (machine_result.Error, mc, ms, ffi)
    else
      if target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc then
        (if target.get_reg (machine_config.target mc) ms (machine_config.ptr_reg mc) = n2w 0 then
            machine_result.Halt Success
          else machine_result.Halt Resource_limit_hit,
          mc, ms, ffi)
      else
        if target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc then
          match read_ffi_bytearray mc (machine_config.ptr_reg mc) (machine_config.len_reg mc) ms with
          | none => (machine_result.Error, mc, ms, ffi)
          | some bytes =>
            let (ms1, new_oracle) := apply_oracle (machine_config.install_interfer mc) (bytes, ms);
            let mc' := { mc with install_interfer := new_oracle };
            evaluate' mc' ffi (k - 1) ms1
        else
          match find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 with
          | none => (machine_result.Error, mc, ms, ffi)
          | some ffi_index =>
            match EL ffi_index (machine_config.ffi_names mc) with
            | .ExtCall _ =>
              (match ALOOKUP (machine_config.mmio_info mc) ffi_index with
              | none =>
                (match read_ffi_bytearrays mc ms with
                | (v2, v3) =>
                  match v2 with
                  | none => (machine_result.Error, mc, ms, ffi)
                  | some bytes =>
                    match v3 with
                    | none => (machine_result.Error, mc, ms, ffi)
                    | some bytes2 =>
                      match call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) bytes bytes2 with
                      | .FFI_return new_ffi new_bytes =>
                        let (ms1, new_oracle) :=
                          apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                        let mc' := { mc with ffi_interfer := new_oracle };
                        evaluate' mc' new_ffi (k - 1) ms1
                      | .FFI_final outcome => (machine_result.Halt (FFI_outcome outcome), mc, ms, ffi))
              | some _ => (machine_result.Error, mc, ms, ffi))
            | .SharedMem op =>
              match ALOOKUP (machine_config.mmio_info mc) ffi_index with
              | none => (machine_result.Error, mc, ms, ffi)
              | some v =>
                match v with
                | (nb, v2) =>
                  match v2 with
                  | (a, v4) =>
                    match v4 with
                    | (reg, pc') =>
                      match op with
                      | .MappedRead =>
                        (match a with
                        | .Addr r off =>
                          let ad := word_add (target.get_reg (machine_config.target mc) ms r) (i2w off);
                          if
                              (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                IN ad (machine_config.shared_addresses mc) ∧
                                  is_valid_mapped_read (target.get_pc (machine_config.target mc) ms) nb a reg pc'
                                    (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                            match
                              call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) [nb]
                                (word_to_bytes ad False) with
                            | .FFI_return new_ffi new_bytes =>
                              let (ms1, new_oracle) :=
                                apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                              let mc' := { mc with ffi_interfer := new_oracle };
                              evaluate' mc' new_ffi (k - 1) ms1
                            | .FFI_final outcome => (machine_result.Halt (FFI_outcome outcome), mc, ms, ffi)
                          else (machine_result.Error, mc, ms, ffi))
                      | .MappedWrite =>
                        match a with
                        | .Addr r off =>
                          let ad := word_add (target.get_reg (machine_config.target mc) ms r) (i2w off);
                          if
                              (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                IN ad (machine_config.shared_addresses mc) ∧
                                  is_valid_mapped_write (target.get_pc (machine_config.target mc) ms) nb a reg pc'
                                    (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                            match
                              call_FFI ffi (EL ffi_index (machine_config.ffi_names mc)) [nb]
                                (APPEND
                                  (let w := target.get_reg (machine_config.target mc) ms reg;
                                  if nb = n2w 0 then word_to_bytes w False else word_to_bytes_aux (w2n nb) w False)
                                  (word_to_bytes ad False)) with
                            | .FFI_return new_ffi new_bytes =>
                              let (ms1, new_oracle) :=
                                apply_oracle (machine_config.ffi_interfer mc) (ffi_index, new_bytes, ms);
                              let mc' := { mc with ffi_interfer := new_oracle };
                              evaluate' mc' new_ffi (k - 1) ms1
                            | .FFI_final outcome => (machine_result.Halt (FFI_outcome outcome), mc, ms, ffi)
                          else (machine_result.Error, mc, ms, ffi)

/- HOL4: (halt_rel Termination h ⇔ h = Success) ∧ (halt_rel OutOfMemory h ⇔ h = Resource_limit_hit) ∧ (halt_rel Error v1 ⇔ F) ∧
  (halt_rel (FinalFFI v3 v4) v1 ⇔ F) -/
def halt_rel : result → outcome → Prop
  | result.Termination, h => h = Success
  | result.OutOfMemory, h => h = Resource_limit_hit
  | result.Error, v1 => False
  | result.FinalFFI v3 v4, v1 => False

end target_itreeEquiv
