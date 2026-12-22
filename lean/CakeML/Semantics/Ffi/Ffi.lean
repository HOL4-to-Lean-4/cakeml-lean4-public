/-
  Translation of CakeML `semantics/ffi/ffiScript.sml` (milestone 1).
  Everything of HOL4 theory `ffi` is in namespace `ffi`; constructors are exported.
-/
import CakeML.Basis.Pure.Mlstring
open Classical

noncomputable section

namespace ffi
open HOL mlstring

/- HOL4: Datatype:
  ffi_outcome = FFI_failed | FFI_diverged -/
inductive ffi_outcome where
  | FFI_failed | FFI_diverged
  deriving Inhabited, DecidableEq

export ffi_outcome (FFI_failed FFI_diverged)

/- HOL4: Datatype:
  oracle_result = Oracle_return 'ffi (word8 list) | Oracle_final ffi_outcome -/
inductive oracle_result (ffi : Type) where
  | Oracle_return : ffi → List word8 → oracle_result ffi
  | Oracle_final : ffi_outcome → oracle_result ffi

export oracle_result (Oracle_return Oracle_final)

/- HOL4: Datatype:
  shmem_op = MappedRead | MappedWrite -/
inductive shmem_op where
  | MappedRead | MappedWrite
  deriving Inhabited, DecidableEq

export shmem_op (MappedRead MappedWrite)

/- HOL4: Datatype:
  ffiname = ExtCall mlstring | SharedMem shmem_op -/
inductive ffiname where
  | ExtCall : mlstring → ffiname
  | SharedMem : shmem_op → ffiname
  deriving Inhabited

export ffiname (ExtCall SharedMem)

/- HOL4: Type oracle_function = “:'ffi -> word8 list -> word8 list -> 'ffi oracle_result” -/
abbrev oracle_function (ffi : Type) := ffi → List word8 → List word8 → oracle_result ffi
/- HOL4: Type oracle = “:ffiname -> 'ffi oracle_function” -/
abbrev oracle (ffi : Type) := ffiname → oracle_function ffi

/- HOL4: Datatype:
  io_event = IO_event ffiname (word8 list) ((word8 # word8) list) -/
inductive io_event where
  | IO_event : ffiname → List word8 → List (word8 × word8) → io_event
  deriving Inhabited

export io_event (IO_event)

/- HOL4: Datatype:
  final_event = Final_event ffiname (word8 list) (word8 list) ffi_outcome -/
inductive final_event where
  | Final_event : ffiname → List word8 → List word8 → ffi_outcome → final_event
  deriving Inhabited

export final_event (Final_event)

/- HOL4: Datatype:
  ffi_state =
  <| oracle      : 'ffi oracle
   ; ffi_state   : 'ffi
   ; io_events   : io_event list
   |> -/
structure ffi_state (ffi : Type) where
  oracle : oracle ffi
  ffi_state : ffi
  io_events : List io_event

/- HOL4: Definition initial_ffi_state_def:
  initial_ffi_state oc (ffi:'ffi) =
    <| oracle := oc; ffi_state := ffi; io_events := [] |> -/
def initial_ffi_state {ffi : Type} (oc : oracle ffi) (f : ffi) : ffi_state ffi :=
  { oracle := oc, ffi_state := f, io_events := [] }

/- HOL4: Datatype:
  ffi_result = FFI_return ('ffi ffi_state) (word8 list)
             | FFI_final final_event -/
inductive ffi_result (ffi : Type) where
  | FFI_return : ffi_state ffi → List word8 → ffi_result ffi
  | FFI_final : final_event → ffi_result ffi

export ffi_result (FFI_return FFI_final)

/- HOL4: Definition call_FFI_def:
  call_FFI (st:'ffi ffi_state) s conf bytes =
    if s ≠ ExtCall «» then
      case st.oracle s st.ffi_state conf bytes of
        Oracle_return ffi' bytes' =>
          if LENGTH bytes' = LENGTH bytes then
            FFI_return
              (st with
               <|ffi_state := ffi';
                 io_events :=
                   st.io_events ++ [IO_event s conf (ZIP (bytes,bytes'))]|>)
              bytes'
          else FFI_final (Final_event s conf bytes FFI_failed)
      | Oracle_final outcome =>
        FFI_final (Final_event s conf bytes outcome)
    else FFI_return st bytes -/
def call_FFI {ffi : Type} (st : ffi_state ffi) (s : ffiname) (conf bytes : List word8) : ffi_result ffi :=
  if s ≠ ExtCall (implode []) then
    match st.oracle s st.ffi_state conf bytes with
    | Oracle_return ffi' bytes' =>
      if LENGTH bytes' = LENGTH bytes then
        FFI_return { st with ffi_state := ffi', io_events := st.io_events ++ [IO_event s conf (ZIP (bytes, bytes'))] }
          bytes'
      else FFI_final (Final_event s conf bytes FFI_failed)
    | Oracle_final outcome => FFI_final (Final_event s conf bytes outcome)
  else FFI_return st bytes

/- HOL4: Datatype:
  outcome = Success | Resource_limit_hit | FFI_outcome final_event -/
inductive outcome where
  | Success : outcome
  | Resource_limit_hit : outcome
  | FFI_outcome : final_event → outcome
  deriving Inhabited

export outcome (Success Resource_limit_hit FFI_outcome)

/- HOL4: Datatype:
  behaviour =
    Diverge (io_event llist)
  | Terminate outcome (io_event list)
  | Fail
  (comments of the source omitted) -/
inductive behaviour where
  | Diverge : llist io_event → behaviour
  | Terminate : outcome → List io_event → behaviour
  | Fail : behaviour

export behaviour (Diverge Terminate Fail)

/- HOL4: Definition trace_oracle_def:
  trace_oracle s io_trace conf input =
    case LHD io_trace of
    | NONE => Oracle_final FFI_failed
    | SOME (IO_event s' conf' bytes2) =>
      if s = s' ∧ MAP FST bytes2 = input ∧ conf = conf' then
        Oracle_return (THE (LTL io_trace)) (MAP SND bytes2)
      else Oracle_final FFI_failed -/
def trace_oracle (s : ffiname) (io_trace : llist io_event) (conf input : List word8) :
    oracle_result (llist io_event) :=
  match LHD io_trace with
  | none => Oracle_final FFI_failed
  | some (IO_event s' conf' bytes2) =>
    if s = s' ∧ MAP Prod.fst bytes2 = input ∧ conf = conf' then
      Oracle_return (THE (LTL io_trace)) (MAP Prod.snd bytes2)
    else Oracle_final FFI_failed

end ffi

end
