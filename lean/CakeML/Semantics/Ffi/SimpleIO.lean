import CakeML.Prelude.TypeDefinition
import CakeML.Misc.Misc
import CakeML.Semantics.Ffi.Ffi

noncomputable section
open Classical
namespace simpleIO
open HOL HOL.llist ffi

/- HOL4: Datatype:
  simpleIO = <| input :  word8 llist; output :  word8 llist |>
End -/
structure simpleIO where
  input : llist word8
  output : llist word8
  deriving Nonempty
/- HOL4: Definition isEof_def:
  isEof st (conf :word8 list) input =
    case input of
    | [] => Oracle_final FFI_failed
    | x::xs => Oracle_return st ((if st.input = [||] then 1w else 0w)::xs)
End -/
def isEof (s : simpleIO) (_ : List word8) : List word8 → oracle_result simpleIO
  | [] => Oracle_final FFI_failed
  | _::xs => Oracle_return s ((if s.input = LNIL then n2w 1 else n2w 0)::xs)
/- HOL4: Definition getChar_def:
  getChar st (conf :word8 list) input =
    case input of
    | [] => Oracle_final FFI_failed
    | x::xs =>
        case LHD st.input of
        | NONE => Oracle_final FFI_failed
        | SOME y =>
            Oracle_return (st with input := THE (LTL st.input)) (y::xs)
End -/
def getChar (s : simpleIO) (_ : List word8) : List word8 → oracle_result simpleIO
  | [] => Oracle_final FFI_failed
  | _::xs =>
    match LHD s.input with
    | none => Oracle_final FFI_failed
    | some y => Oracle_return {s with input := THE (LTL s.input)} (y::xs)
/- HOL4: Definition putChar_def:
  putChar st (conf :word8 list) input =
    case input of
    | [] => Oracle_final FFI_failed
    | x::v1 => Oracle_return (st with output := x:::st.output) input
End -/
def putChar (s : simpleIO) (_ : List word8) : List word8 → oracle_result simpleIO
  | [] => Oracle_final FFI_failed
  | x::xs => Oracle_return {s with output := LCONS x s.output} (x::xs)
/- HOL4: Definition exit_def:
  exit (st :simpleIO) (conf :word8 list) (input :word8 list) = Oracle_final FFI_diverged
End -/
def exit {α : Type} (_ : simpleIO) (_ _ : List word8) : oracle_result α := Oracle_final FFI_diverged
/- HOL4: Definition simpleIO_oracle_def:
  simpleIO_oracle s st conf input =
    if s = "isEof" then isEof st conf input
    else if s = "getChar" then getChar st conf input
    else if s = "putChar" then putChar st conf input
    else if s = "exit" then exit st conf input
    else Oracle_final FFI_failed
End -/
def simpleIO_oracle (s : string) (st : simpleIO) (conf input : List word8) : oracle_result simpleIO :=
  if s = lit "isEof" then isEof st conf input
  else if s = lit "getChar" then getChar st conf input
  else if s = lit "putChar" then putChar st conf input
  else if s = lit "exit" then exit st conf input
  else Oracle_final FFI_failed


/- HOL4: ∀a0 a1 f. simpleIO_CASE (simpleIO a0 a1) f = f a0 a1 -/
abbrev simpleIO_CASE {α : Type} (x : simpleIO) :=
  @simpleIO.casesOn (fun _ => α) x

/- HOL4: ∀f l l0. simpleIO l l0 with input updated_by f = simpleIO (f l) l0 -/
def simpleIO.input_fupd (g : (llist word8) → (llist word8)) (x : simpleIO) :=
  {x with input := g x.input}

/- HOL4: ∀f l l0. simpleIO l l0 with output updated_by f = simpleIO l (f l0) -/
def simpleIO.output_fupd (g : (llist word8) → (llist word8)) (x : simpleIO) :=
  {x with output := g x.output}

/- HOL4: ∀a0 a1. simpleIO_size (simpleIO a0 a1) = 1 -/
def simpleIO_size : simpleIO → Nat
  | ⟨a0,a1⟩ => 1

/- HOL4: simpleIO$simpleIO_CONS representation type -/
private abbrev simpleIO_repr :=
  (llist word8 × llist word8)

/- HOL4: (∀a. simpleIO_ABS (simpleIO_REP a) = a) ∧ ∀r. (λx. T) r ⇔ simpleIO_REP (simpleIO_ABS r) = r -/
opaque simpleIO_bij : HOL.Aux.DatatypeBijection simpleIO_repr simpleIO := {
  abs := fun
    | (x0, x1) => .mk x0 x1
  rep := fun
    | .mk x0 x1 => (x0, x1)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1⟩ <;> rfl
}

/- HOL4: simpleIO$simpleIO_ABS -/
def simpleIO_ABS := (simpleIO_bij).abs

/- HOL4: simpleIO$simpleIO_REP -/
def simpleIO_REP := (simpleIO_bij).rep

/- HOL4: simpleIO_CONS = simpleIO_ABS -/
abbrev simpleIO_CONS := simpleIO_ABS
end simpleIO
