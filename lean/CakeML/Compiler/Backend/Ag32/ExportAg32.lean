import CakeML.Compiler.Backend.Export

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace export_ag32
open HOL
open misc (SmartAppend app_list)
open mlstring (implode mlstring)

/- HOL4: ∀ffi_names bytes data syms exp ret pk.
    ag32_export ffi_names bytes data syms exp ret pk =
    SmartAppend (split16 (words_line «.data_word » word_to_string) data)
      (split16 (words_line «.code_byte » byte_to_string) bytes) -/
def ag32_export (ffi_names : List mlstring) (bytes : List (word (Fin 8))) (data : List Nat) (syms : List (mlstring × Nat × Nat)) (exp : α) (ret : β) (pk : γ) : app_list mlstring :=
  SmartAppend («export».split16 («export».words_line (implode (lit ".data_word ")) «export».word_to_string) data)
    («export».split16 («export».words_line (implode (lit ".code_byte ")) «export».byte_to_string) bytes)

end export_ag32
