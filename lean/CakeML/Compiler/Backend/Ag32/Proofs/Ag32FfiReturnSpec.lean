import CakeML.Prelude.M22Library
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Backend.Ag32.Ag32Memory
import CakeML.Compiler.Backend.Ag32.Proofs.Ag32Prog
import CakeML.Compiler.Encoders.Ag32.Proofs.Ag32TargetProof
import CakeML.Replay.EncoderProofsD2
import CakeML.Replay.LoadProofs

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32_ffi_returnSpec
set_option autoImplicit false
open HOL
open ag32 (Encode ag32_state funcT instruction reg_immT)
open ag32_memory (ag32_ffi_return)
open ag32_prog (AG32_MODEL aD aP aPC aS ag32_el)
open prog (SPEC)
open set_sep (SEP_HIDE STAR)

/- HOL4: SPEC AG32_MODEL (aS s * aD md * aPC p)
    {(p,Encode (Normal (fAdd,1w,Imm 0w,Imm 0w))); (p + 4w,Encode (Normal (fSnd,2w,Imm 0w,Imm 0w)));
     (p + 8w,Encode (Normal (fSnd,3w,Imm 0w,Imm 0w))); (p + 12w,Encode (Normal (fSnd,4w,Imm 0w,Imm 0w)));
     (p + 16w,Encode (Normal (fSnd,5w,Imm 0w,Imm 0w))); (p + 20w,Encode (Normal (fSnd,6w,Imm 0w,Imm 0w)));
     (p + 24w,Encode (Normal (fSnd,7w,Imm 0w,Imm 0w))); (p + 28w,Encode (Normal (fSnd,8w,Imm 0w,Imm 0w)));
     (p + 32w,Encode Interrupt); (p + 36w,Encode (Jump (fSnd,0w,Reg 0w)))} (aS (ag32_ffi_return s) * aD md * ~aP) -/
theorem ag32_ffi_return_SPEC (s : ag32_state) (md : word (Fin 32) → Prop) (p : word (Fin 32)) :
    SPEC AG32_MODEL (STAR (STAR (aS s) (aD md)) (aPC p))
      (INSERT (p, Encode (instruction.Normal (funcT.fAdd, n2w 1, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))))
        (INSERT
          (word_add p (n2w 4),
            Encode (instruction.Normal (funcT.fSnd, n2w 2, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))))
          (INSERT
            (word_add p (n2w 8),
              Encode (instruction.Normal (funcT.fSnd, n2w 3, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))))
            (INSERT
              (word_add p (n2w 12),
                Encode (instruction.Normal (funcT.fSnd, n2w 4, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))))
              (INSERT
                (word_add p (n2w 16),
                  Encode (instruction.Normal (funcT.fSnd, n2w 5, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))))
                (INSERT
                  (word_add p (n2w 20),
                    Encode (instruction.Normal (funcT.fSnd, n2w 6, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))))
                  (INSERT
                    (word_add p (n2w 24),
                      Encode (instruction.Normal (funcT.fSnd, n2w 7, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))))
                    (INSERT
                      (word_add p (n2w 28),
                        Encode (instruction.Normal (funcT.fSnd, n2w 8, reg_immT.Imm (n2w 0), reg_immT.Imm (n2w 0))))
                      (INSERT (word_add p (n2w 32), Encode instruction.Interrupt)
                        (INSERT (word_add p (n2w 36), Encode (instruction.Jump (funcT.fSnd, n2w 0, reg_immT.Reg (n2w 0))))
                          EMPTY))))))))))
      (STAR (STAR (aS (ag32_ffi_return s)) (aD md)) (SEP_HIDE aP)) := by replayed

end ag32_ffi_returnSpec
