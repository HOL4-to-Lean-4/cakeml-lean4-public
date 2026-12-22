/-
  Translation of CakeML `semantics/semanticsScript.sml` (milestone 1).
  Everything of HOL4 theory `semantics` is in namespace `semantics`.
  Ancestors: lexer_fun cmlPtreeConversion primTypes.
  The HOL4 datatype `semantics` and the HOL4 constant `semantics` have the same name; in Lean the
  datatype is `semantics.semantics_t` (constructors `CannotParse`, `IllTyped`, `Execute`).
  The record type `semantics.state` has the same short name as `semanticPrimitives.state`;
  the latter is always written qualified here.
-/
import CakeML.Semantics.LexerFun
import CakeML.Semantics.CmlPtreeConversion
import CakeML.Semantics.PrimTypes
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace semantics
open HOL tokens mlstring ast ffi gram grammar cmlPtreeConversion evaluate typeSystem primTypes
open semanticPrimitives hiding state

/- HOL4: Definition parse_def:
  parse toks =
    case some pt. valid_lptree cmlG pt ∧ ptree_head pt = NT (mkNT nTopLevelDecs) ∧
                  real_fringe pt = MAP (TOK ## I) toks
    of
     | NONE => NONE
     | SOME p => ptree_TopLevelDecs p -/
def parse (toks : List (token × location.locs)) : Option (List dec) :=
  match option_some (fun (pt : mlptree) =>
      valid_lptree cmlG pt ∧ ptree_head pt = grammar.NT (mkNT nTopLevelDecs) ∧
      real_fringe pt = MAP (PAIR_MAP grammar.TOK I) toks) with
  | none => none
  | some p => ptree_TopLevelDecs p

/- HOL4: Datatype:
  state = <| (* Type system state *)
             tenv : type_env;
             type_ids : type_ident set;
             (* Semantics state *)
             sem_st : 'ffi semanticPrimitives$state;
             sem_env : v sem_env |> -/
structure state (φ : Type) where
  tenv : type_env
  type_ids : set type_ident
  sem_st : semanticPrimitives.state φ
  sem_env : semanticPrimitives.sem_env semanticPrimitives.v

/- HOL4: Definition can_type_prog_def:
  can_type_prog state prog ⇔
    ∃new_tids new_tenv.
      DISJOINT state.type_ids new_tids ∧
      type_ds T state.tenv prog new_tids new_tenv -/
def can_type_prog {φ : Type} (st : state φ) (prog : List dec) : Prop :=
  ∃ new_tids new_tenv, DISJOINT st.type_ids new_tids ∧ type_ds True st.tenv prog new_tids new_tenv

/- HOL4: Definition evaluate_prog_with_clock_def:
  evaluate_prog_with_clock st env k prog =
    let (st',r) =
      evaluate_decs (st with clock := k) env prog
    in (st'.ffi,r) -/
def evaluate_prog_with_clock {φ : Type} (st : semanticPrimitives.state φ)
    (env : semanticPrimitives.sem_env semanticPrimitives.v) (k : Nat) (prog : List dec) :
    ffi_state φ × result (semanticPrimitives.sem_env semanticPrimitives.v) semanticPrimitives.v :=
  match evaluate_decs { st with clock := k } env prog with
  | (st', r) => (st'.ffi, r)

/- HOL4: Definition semantics_determ_def:
  (semantics_determ st env prog (Terminate outcome io_list) ⇔
    (* there is a clock for which evaluation terminates, either internally or via
       FFI, and the accumulated io events match the given io_list *)
    (?k ffi r.
      evaluate_prog_with_clock st env k prog = (ffi,r) ∧
      (case r of
       | Rerr (Rabort (Rffi_error outcome')) =>
         outcome = FFI_outcome (outcome')
       | r => r ≠ Rerr (Rabort Rtimeout_error) ∧ outcome = Success) ∧
      (io_list = ffi.io_events) ∧
      (r ≠ Rerr (Rabort Rtype_error)))) ∧
  (semantics_determ st env prog (Diverge io_trace) ⇔
    (* for all clocks, evaluation times out *)
    (!k. ?ffi.
      (evaluate_prog_with_clock st env k prog =
          (ffi, Rerr (Rabort Rtimeout_error)))) ∧
    (* the io_trace is the least upper bound of the set of traces
       produced for each clock *)
     lprefix_lub
       (IMAGE
         (λk. fromList (FST (evaluate_prog_with_clock st env k prog)).io_events)
         UNIV)
       io_trace) ∧
  (semantics_determ st env prog Fail ⇔
    (* there is a clock for which evaluation produces a runtime type error *)
    ∃k.
      SND(evaluate_prog_with_clock st env k prog) = Rerr (Rabort Rtype_error)) -/
def semantics_determ {φ : Type} (st : semanticPrimitives.state φ)
    (env : semanticPrimitives.sem_env semanticPrimitives.v) (prog : List dec) : behaviour → Prop
  | Terminate oc io_list =>
    ∃ k f r,
      evaluate_prog_with_clock st env k prog = (f, r) ∧
      (match r with
       | Rerr (Rabort (Rffi_error outcome')) => oc = FFI_outcome outcome'
       | r => r ≠ Rerr (Rabort Rtimeout_error) ∧ oc = Success) ∧
      io_list = f.io_events ∧
      r ≠ Rerr (Rabort Rtype_error)
  | Diverge io_trace =>
    (∀ k, ∃ f, evaluate_prog_with_clock st env k prog = (f, Rerr (Rabort Rtimeout_error))) ∧
    lprefix_lub
      (IMAGE (fun k => llist.fromList (evaluate_prog_with_clock st env k prog).1.io_events) UNIV)
      io_trace
  | Fail => ∃ k, (evaluate_prog_with_clock st env k prog).2 = Rerr (Rabort Rtype_error)

/- HOL4: Definition semantics_prog_def:
  semantics_prog st env prog b ⇔
    (* the pointer equality and eval oracles are adversarial: a program
       behaves as it does under some oracles *)
    ∃po eo. semantics_determ (st with <| ptr_eq_oracle := po;
                                         eval_oracle := eo |>) env prog b -/
def semantics_prog {φ : Type} (st : semanticPrimitives.state φ)
    (env : semanticPrimitives.sem_env semanticPrimitives.v) (prog : List dec) (b : behaviour) : Prop :=
  ∃ po eo, semantics_determ { st with ptr_eq_oracle := po, eval_oracle := eo } env prog b

/- HOL4: Datatype:
  semantics = CannotParse | IllTyped | Execute (behaviour set)
  (Lean name semantics_t, see the header) -/
inductive semantics_t where
  | CannotParse : semantics_t
  | IllTyped : semantics_t
  | Execute : set behaviour → semantics_t

export semantics_t (CannotParse IllTyped Execute)

instance : Inhabited semantics_t := ⟨CannotParse⟩

/- HOL4: Definition semantics_def:
  semantics state prelude input =
    case parse (lexer_fun input) of
    | NONE => CannotParse
    | SOME prog =>
      if can_type_prog state (prelude ++ prog)
      then Execute (semantics_prog state.sem_st state.sem_env (prelude ++ prog))
      else IllTyped -/
def semantics {φ : Type} (st : state φ) (prelude : List dec) (input : string) : semantics_t :=
  match parse (lexer_fun.lexer_fun input) with
  | none => CannotParse
  | some prog =>
    if can_type_prog st (prelude ++ prog)
    then Execute (semantics_prog st.sem_st st.sem_env (prelude ++ prog))
    else IllTyped

/- HOL4: Definition semantics_init_def:
  semantics_init ffi =
    semantics <| sem_st := FST (THE (prim_sem_env ffi));
                 sem_env := SND(THE (prim_sem_env ffi));
                 tenv := prim_tenv;
                 type_ids := prim_type_ids |>
  Lean: `THE` needs a nonempty type; the instance is built from the argument `ffi`
  (a Prop, so the value does not depend on how it is built). -/
def semantics_init {φ : Type} (f : ffi_state φ) : List dec → string → semantics_t :=
  haveI : Nonempty (semanticPrimitives.state φ × semanticPrimitives.sem_env semanticPrimitives.v) :=
    ⟨({ clock := 0, ffi := f, refs := [], next_type_stamp := 0, next_exn_stamp := 0,
        eval_state := none, ptr_eq_oracle := K (K False),
        eval_oracle := K (False, K (K (K 0))) }, default)⟩
  semantics
    { sem_st := (THE (prim_sem_env f)).1,
      sem_env := (THE (prim_sem_env f)).2,
      tenv := prim_tenv,
      type_ids := prim_type_ids }

end semantics

end
