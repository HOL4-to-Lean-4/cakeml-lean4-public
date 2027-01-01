import CakeML.Prelude.M21LibraryB
import CakeML.Prelude.Itree
import CakeML.Compiler.Backend.Semantics.TargetSem
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Asm.AsmProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Misc.Misc
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace target_itreeSem
open HOL
open asm (addr asm_config)
open asmProps (target)
open ffi (ExtCall FFI_failed MappedRead MappedWrite SharedMem ffi_outcome ffiname shmem_op)
open itree (Div' Ret' Vis' itree itree_next itree_unfold_err)
open misc (find_index shift_seq)
open mlstring (implode mlstring)
open targetSem (apply_oracle encoded_bytes_in_mem is_valid_mapped_read is_valid_mapped_write machine_config read_ffi_bytearray read_ffi_bytearrays)

inductive result where
  | Termination
  | OutOfMemory
  | Error
  | FinalFFI (_ : ffiname × List (word (Fin 8)) × List (word (Fin 8))) (_ : ffi_outcome)
  deriving Inhabited

/- HOL4: ∀ms mc k.
    eval_to k mc ms =
    if k = 0 then Div'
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
             eval_to (k − 1) mc' ms2
           else Ret' Error)
      else Ret' Error
    else if mc.target.get_pc ms = mc.halt_pc then
      if mc.target.get_reg ms mc.ptr_reg = 0w then Ret' Termination else Ret' OutOfMemory
    else if mc.target.get_pc ms = mc.install_pc then
      case read_ffi_bytearray mc mc.ptr_reg mc.len_reg ms of
        NONE => Ret' Error
      | SOME bytes =>
        (let
           (ms1,new_oracle) = apply_oracle mc.install_interfer (bytes,ms);
           mc' = mc with install_interfer := new_oracle
         in
           eval_to (k − 1) mc' ms1)
    else
      case find_index (mc.target.get_pc ms) mc.ffi_entry_pcs 0 of
        NONE => Ret' Error
      | SOME ffi_index =>
        case mc.ffi_names❲ffi_index❳ of
          ExtCall v1 =>
            (case ALOOKUP mc.mmio_info ffi_index of
               NONE =>
                 (case read_ffi_bytearrays mc ms of
                    (NONE,v3) => Ret' Error
                  | (SOME bytes,NONE) => Ret' Error
                  | (SOME bytes,SOME bytes2) =>
                    (let
                       mc1 = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer
                     in
                       if mc.ffi_names❲ffi_index❳ = ExtCall «» then
                         eval_to (k − 1) mc1 (mc.ffi_interfer 0 (ffi_index,bytes2,ms))
                       else
                         Vis' (mc.ffi_names❲ffi_index❳,bytes,bytes2)
                           (λnew_bytes. (mc1,mc.ffi_interfer 0 (ffi_index,new_bytes,ms)))))
             | SOME v => Ret' Error)
        | SharedMem op =>
          case ALOOKUP mc.mmio_info ffi_index of
            NONE => Ret' Error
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
                          (let
                             mc1 = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer
                           in
                             Vis' (SharedMem MappedRead,[nb],word_to_bytes ad F)
                               (λnew_bytes. (mc1,mc.ffi_interfer 0 (ffi_index,new_bytes,ms))))
                        else Ret' Error))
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
                       (let
                          mc1 = mc with ffi_interfer := shift_seq 1 mc.ffi_interfer
                        in
                          Vis'
                            (SharedMem MappedWrite,[nb],
                             (let
                                w = mc.target.get_reg ms reg
                              in
                                if nb = 0w then word_to_bytes w F else word_to_bytes_aux (w2n nb) w F) ++
                             word_to_bytes ad F) (λnew_bytes. (mc1,mc.ffi_interfer 0 (ffi_index,new_bytes,ms))))
                     else Ret' Error) -/
def eval_to {α β γ : Type} (k : Nat) (mc : machine_config β α γ) (ms : α) : itree_next (List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) result
  (machine_config β α γ × α) :=
  if k = 0 then Div'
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
          eval_to (k - 1) mc' ms2
        else Ret' result.Error
      else Ret' result.Error
    else
      if target.get_pc (machine_config.target mc) ms = machine_config.halt_pc mc then
        if target.get_reg (machine_config.target mc) ms (machine_config.ptr_reg mc) = n2w 0 then Ret' result.Termination
        else Ret' result.OutOfMemory
      else
        if target.get_pc (machine_config.target mc) ms = machine_config.install_pc mc then
          match read_ffi_bytearray mc (machine_config.ptr_reg mc) (machine_config.len_reg mc) ms with
          | none => Ret' result.Error
          | some bytes =>
            let (ms1, new_oracle) := apply_oracle (machine_config.install_interfer mc) (bytes, ms);
            let mc' := { mc with install_interfer := new_oracle };
            eval_to (k - 1) mc' ms1
        else
          match find_index (target.get_pc (machine_config.target mc) ms) (machine_config.ffi_entry_pcs mc) 0 with
          | none => Ret' result.Error
          | some ffi_index =>
            match EL ffi_index (machine_config.ffi_names mc) with
            | .ExtCall _ =>
              (match ALOOKUP (machine_config.mmio_info mc) ffi_index with
              | none =>
                (match read_ffi_bytearrays mc ms with
                | (v2, v3) =>
                  match v2 with
                  | none => Ret' result.Error
                  | some bytes =>
                    match v3 with
                    | none => Ret' result.Error
                    | some bytes2 =>
                      let mc1 := { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) };
                      if EL ffi_index (machine_config.ffi_names mc) = ExtCall (implode []) then
                        eval_to (k - 1) mc1 (machine_config.ffi_interfer mc 0 (ffi_index, bytes2, ms))
                      else
                        Vis' (EL ffi_index (machine_config.ffi_names mc), bytes, bytes2) fun new_bytes =>
                          (mc1, machine_config.ffi_interfer mc 0 (ffi_index, new_bytes, ms)))
              | some _ => Ret' result.Error)
            | .SharedMem op =>
              match ALOOKUP (machine_config.mmio_info mc) ffi_index with
              | none => Ret' result.Error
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
                            let mc1 := { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) };
                            Vis' (SharedMem MappedRead, [nb], word_to_bytes ad False) fun new_bytes =>
                              (mc1, machine_config.ffi_interfer mc 0 (ffi_index, new_bytes, ms))
                          else Ret' result.Error)
                      | .MappedWrite =>
                        match a with
                        | .Addr r off =>
                          let ad := word_add (target.get_reg (machine_config.target mc) ms r) (i2w off);
                          if
                              (if nb = n2w 0 then w2n ad % (dimindex β / 8) = 0 else True) ∧
                                IN ad (machine_config.shared_addresses mc) ∧
                                  is_valid_mapped_write (target.get_pc (machine_config.target mc) ms) nb a reg pc'
                                    (machine_config.target mc) ms (machine_config.prog_addresses mc) then
                            let mc1 := { mc with ffi_interfer := shift_seq 1 (machine_config.ffi_interfer mc) };
                            Vis'
                              (SharedMem MappedWrite, [nb],
                                APPEND
                                  (let w := target.get_reg (machine_config.target mc) ms reg;
                                  if nb = n2w 0 then word_to_bytes w False else word_to_bytes_aux (w2n nb) w False)
                                  (word_to_bytes ad False))
                              fun new_bytes => (mc1, machine_config.ffi_interfer mc 0 (ffi_index, new_bytes, ms))
                          else Ret' result.Error

/- HOL4: ∀mc ms. eval (mc,ms) = case some k. eval_to k mc ms ≠ Div' of NONE => Div' | SOME k => eval_to k mc ms -/
def eval {α β γ : Type} : machine_config β α γ × α → itree_next (List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) result
  (machine_config β α γ × α)
  | (mc, ms) =>
    match option_some fun k => ¬eval_to k mc ms = Div' with
    | none => Div'
    | some k => eval_to k mc ms

/- HOL4: ∀mc ms.
    machine_sem_itree (mc,ms) =
    itree_unfold_err eval ((λ(_0,_1,ws) r. LENGTH ws = LENGTH r),FinalFFI,(λe. FinalFFI e FFI_failed)) (mc,ms) -/
def machine_sem_itree {α β γ : Type} : machine_config α β γ × β → itree (ffi_outcome ⊕ List (word (Fin 8))) (ffiname × List (word (Fin 8)) × List (word (Fin 8))) result
  | (mc, ms) =>
    itree_unfold_err eval
      (fun (_, (_, ws)) => fun r => LENGTH ws = LENGTH r, result.FinalFFI, fun e => result.FinalFFI e FFI_failed) (mc, ms)

end target_itreeSem
