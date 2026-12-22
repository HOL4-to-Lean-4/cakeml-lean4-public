import CakeML.Characteristic.CfFFIType

noncomputable section
namespace cfFFIType

/- HOL4: Datatype:
  ffi_inner = iStr mlstring
            | iNum num
            | iCons ffi_inner ffi_inner
            | iList (ffi_inner list)
            | iStream (num llist) -/
def ffi_inner_CONS :
    mlstring.mlstring ⊕ Nat ⊕ (ffi_inner × ffi_inner) ⊕ _root_.List ffi_inner ⊕ HOL.llist Nat → ffi_inner :=
  Classical.choice ⟨fun _ => iNum 0⟩

end cfFFIType
