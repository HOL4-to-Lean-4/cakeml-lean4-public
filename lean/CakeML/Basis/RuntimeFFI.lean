import CakeML.Characteristic.CfHeapsBase

noncomputable section
open Classical
namespace runtimeFFI
open HOL cfHeapsBase mlstring
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀conf bytes. ffi_exit conf bytes () = SOME FFIdiverge -/
def ffi_exit (_ _ : List word8) (_ : Unit) : Option (ffi_result Unit) := some FFIdiverge
/- HOL4: encode = K (List []) -/
def encode (_ : Unit) := cfFFIType.List []
/- HOL4: decode = K (SOME ()) -/
def decode (_ : cfFFIType.ffi) := some ()
/- HOL4: runtime_ffi_part = (encode,decode,[(«exit»,ffi_exit)]) -/
def runtime_ffi_part := (encode,decode,[(mlit "exit",ffi_exit)])


/- HOL4: ffi_exit (conf:word8 list) (bytes:word8 list) u = SOME (FFIreturn bytes' args')
  ==> LENGTH bytes' = LENGTH bytes -/
theorem ffi_exit_length (conf bytes : List word8) (u : Unit) (bytes' : List word8) (args' : Unit) :
    ffi_exit conf bytes u = some (FFIreturn bytes' args') → bytes'.length = bytes.length := by
  intro h; cases h

/- HOL4: !x y. encode x = encode y <=> x = y -/
theorem encode_11 : ∀ x y, encode x = encode y ↔ x = y := by
  intro x y; cases x; cases y; simp

/- HOL4: decode(encode cls) = SOME cls -/
theorem decode_encode (cls : Unit) : decode (encode cls) = some cls := by
  cases cls; rfl

end runtimeFFI
