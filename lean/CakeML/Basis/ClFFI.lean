import CakeML.Basis.Pure.Mlstring
import CakeML.Characteristic.CfHeapsBase

noncomputable section
open Classical
namespace clFFI
open HOL cfHeapsBase set_sep semanticPrimitives mlstring
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {α β γ δ φ : Type}

/- HOL4: ∀s. validArg s ⇔ strlen s < 256 * 256 ∧ ¬MEM #"\^@" (explode s) -/
def validArg (s : mlstring) := strlen s < 256*256 ∧ CHR 0 ∉ explode s
private def bytes2 (n : Nat) : List word8 := [n2w n,n2w (n/256)]
private def index2 (xs : List word8) := w2n (EL 1 xs) * 256 + w2n (EL 0 xs)
/- HOL4: ∀conf bytes args.
    ffi_get_arg_count conf bytes args =
    if LENGTH bytes = 2 ∧ LENGTH args < 256 * 256 then
      SOME (FFIreturn [n2w (LENGTH args); n2w (LENGTH args DIV 256)] args)
    else NONE -/
def ffi_get_arg_count (_ xs : List word8) (args : List α) :=
  if xs.length = 2 ∧ args.length < 256*256 then some (FFIreturn (bytes2 args.length) args) else none
/- HOL4: ∀conf bytes args.
    ffi_get_arg_length conf bytes args =
    if LENGTH bytes = 2 ∧ LENGTH args < 256 * 256 then
      (let
         index = w2n bytes❲1❳ * 256 + w2n bytes❲0❳
       in
         if index < LENGTH args then SOME (FFIreturn [n2w (strlen args❲index❳); n2w (strlen args❲index❳ DIV 256)] args)
         else NONE)
    else NONE -/
def ffi_get_arg_length (_ xs : List word8) (args : List mlstring) :=
  let i := index2 xs
  if xs.length = 2 ∧ args.length < 256*256 ∧ i < args.length then some (FFIreturn (bytes2 (strlen (EL i args))) args) else none
/- HOL4: ∀conf bytes args.
    ffi_get_arg conf bytes args =
    if 2 ≤ LENGTH bytes then
      (let
         index = w2n bytes❲1❳ * 256 + w2n bytes❲0❳;
         arg = args❲index❳
       in
         if index < LENGTH args ∧ strlen args❲index❳ ≤ LENGTH bytes then
           SOME (FFIreturn (MAP (n2w ∘ ORD) (explode arg) ++ DROP (strlen arg) bytes) args)
         else NONE)
    else NONE -/
def ffi_get_arg (_ xs : List word8) (args : List mlstring) :=
  let i := index2 xs
  let s := EL i args
  if 2 ≤ xs.length ∧ i < args.length ∧ strlen s ≤ xs.length then
    some (FFIreturn (((explode s).map char_to_word8) ++ xs.drop (strlen s)) args)
  else none
/- HOL4: encode = encode_list Str -/
def encode := encode_list cfFFIType.Str
/- HOL4: ?decode. !cls. decode (encode cls) = SOME cls -/
def decode := Classical.epsilon fun f : cfFFIType.ffi → Option (List mlstring) => ∀ xs, f (encode xs) = some xs
/- HOL4: cl_ffi_part =
  (encode,decode,[(«get_arg_count»,ffi_get_arg_count); («get_arg_length»,ffi_get_arg_length); («get_arg»,ffi_get_arg)]) -/
def cl_ffi_part := (encode,decode,[(mlit "get_arg_count",ffi_get_arg_count (α := mlstring)),(mlit "get_arg_length",ffi_get_arg_length),(mlit "get_arg",ffi_get_arg)])


/- HOL4: ffi_get_arg_count conf bytes args = SOME (FFIreturn bytes' args') ==>
    LENGTH bytes' = LENGTH bytes -/
theorem ffi_get_arg_count_length (conf bytes bytes' : List word8) (args args' : List α) :
    ffi_get_arg_count conf bytes args = some (FFIreturn bytes' args') →
    bytes'.length = bytes.length := by
  intro h
  unfold ffi_get_arg_count at h
  split at h
  · next g =>
      cases h
      exact g.1.symm
  · cases h

/- HOL4: ffi_get_arg_length conf bytes args = SOME (FFIreturn bytes' args') ==>
    LENGTH bytes' = LENGTH bytes -/
theorem ffi_get_arg_length_length (conf bytes bytes' : List word8) (args args' : List mlstring) :
    ffi_get_arg_length conf bytes args = some (FFIreturn bytes' args') →
    bytes'.length = bytes.length := by
  intro h
  unfold ffi_get_arg_length at h
  dsimp only at h
  split at h
  · next g =>
      cases h
      exact g.1.symm
  · cases h

/- HOL4: ffi_get_arg conf bytes args = SOME (FFIreturn bytes' args') ==>
    LENGTH bytes' = LENGTH bytes -/
theorem ffi_get_arg_length_thm (conf bytes bytes' : List word8) (args args' : List mlstring) :
    ffi_get_arg conf bytes args = some (FFIreturn bytes' args') →
    bytes'.length = bytes.length := by
  intro h
  unfold ffi_get_arg at h
  dsimp only at h
  split at h
  · next g =>
      cases h
      rw [List.length_append,List.length_map,List.length_drop]
      have e : (explode _).length = _ := LENGTH_explode (EL (index2 bytes) args)
      omega
  · cases h

/- HOL4: !x y. encode x = encode y <=> x = y -/
theorem encode_11 : ∀ x y, encode x = encode y ↔ x = y := by
  intro x y
  exact ⟨fun h => encode_list_11 _ x y ⟨h,cfFFIType.Str_11⟩, congrArg encode⟩

/- HOL4: ?decode. !cls. decode (encode cls) = SOME cls -/
theorem encode_decode_exists :
    ∃ decode : cfFFIType.ffi → Option (List mlstring), ∀ cls, decode (encode cls) = some cls := by
  refine ⟨fun x => if h : ∃ y, encode y = x then some h.choose else none, ?_⟩
  intro x
  have h : ∃ y, encode y = encode x := ⟨x,rfl⟩
  simp only [dif_pos h, (encode_11 _ _).mp h.choose_spec]

end clFFI
