-- Translation of CakeML `basis/TextIOProgScript.sml` (milestone 7).
import CakeML.Basis.CommandLineProg
import CakeML.Aux.M7PartB.Eval
import CakeML.Basis.MarshallingProg
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.InferenceSizes

noncomputable section
open Classical
namespace TextIOProg
open HOL mlstring ast «namespace» ffi semanticPrimitives ml_prog
open ml_translator hiding Eq And
open MarshallingProg Marshalling
open DoubleProg (poszero64_po)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {φ : Type}

/- HOL4: Datatype:
  instream = Instream mlstring -/
inductive instream where
  | Instream : (mlstring) → instream
instance : Nonempty (instream) := ⟨.Instream Classical.ofNonempty⟩
export instream (Instream)
/- HOL4: ∀a0 f. instream_CASE (Instream a0) f = f a0 -/
def instream_CASE {ρ : Type} : instream → ((mlstring) → ρ) → ρ
  | .Instream a0, f => f a0
/- HOL4: ∀a0. instream_size (Instream a0) = 1 + mlstring_size a0 -/
def instream_size  : instream → Nat
  | .Instream a0 => 1 + (mlstring_size a0)
def Aux.instream_from : ((mlstring)) → instream
  | x0 => .Instream x0
def Aux.instream_to : instream → ((mlstring))
  | .Instream x0 => x0
/- HOL4: (∀a. instream_ABS (instream_REP a) = a) ∧ ∀r. (λx. T) r ⇔ instream_REP (instream_ABS r) = r -/
def Aux.instream_bij : HOL.Aux.DatatypeBijection (((mlstring))) instream :=
  Classical.choice ⟨⟨Aux.instream_from, Aux.instream_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. instream_ABS (instream_REP a) = a) ∧ ∀r. (λx. T) r ⇔ instream_REP (instream_ABS r) = r -/
def instream_ABS : ((mlstring)) → instream := Aux.instream_bij.abs
/- HOL4: (∀a. instream_ABS (instream_REP a) = a) ∧ ∀r. (λx. T) r ⇔ instream_REP (instream_ABS r) = r -/
def instream_REP : instream → ((mlstring)) := Aux.instream_bij.rep
/- HOL4: instream_CONS = instream_ABS -/
def instream_CONS : ((mlstring)) → instream := instream_ABS
/- HOL4: Datatype:
  outstream = Outstream mlstring -/
inductive outstream where
  | Outstream : (mlstring) → outstream
instance : Nonempty (outstream) := ⟨.Outstream Classical.ofNonempty⟩
export outstream (Outstream)
/- HOL4: ∀a0 f. outstream_CASE (Outstream a0) f = f a0 -/
def outstream_CASE {ρ : Type} : outstream → ((mlstring) → ρ) → ρ
  | .Outstream a0, f => f a0
/- HOL4: ∀a0. outstream_size (Outstream a0) = 1 + mlstring_size a0 -/
def outstream_size  : outstream → Nat
  | .Outstream a0 => 1 + (mlstring_size a0)
def Aux.outstream_from : ((mlstring)) → outstream
  | x0 => .Outstream x0
def Aux.outstream_to : outstream → ((mlstring))
  | .Outstream x0 => x0
/- HOL4: (∀a. outstream_ABS (outstream_REP a) = a) ∧ ∀r. (λx. T) r ⇔ outstream_REP (outstream_ABS r) = r -/
def Aux.outstream_bij : HOL.Aux.DatatypeBijection (((mlstring))) outstream :=
  Classical.choice ⟨⟨Aux.outstream_from, Aux.outstream_to, by intro x; cases x <;> rfl, by
    intro y
    all_goals (repeat' first | rfl | cases ‹_ ⊕ _› | cases ‹_ × _› | cases ‹Unit›)⟩⟩
/- HOL4: (∀a. outstream_ABS (outstream_REP a) = a) ∧ ∀r. (λx. T) r ⇔ outstream_REP (outstream_ABS r) = r -/
def outstream_ABS : ((mlstring)) → outstream := Aux.outstream_bij.abs
/- HOL4: (∀a. outstream_ABS (outstream_REP a) = a) ∧ ∀r. (λx. T) r ⇔ outstream_REP (outstream_ABS r) = r -/
def outstream_REP : outstream → ((mlstring)) := Aux.outstream_bij.rep
/- HOL4: outstream_CONS = outstream_ABS -/
def outstream_CONS : ((mlstring)) → outstream := outstream_ABS
/- HOL4: ∀s. get_out (Outstream s) = s -/
def get_out : outstream → mlstring
  | .Outstream s => s
/- HOL4: ∀s. get_in (Instream s) = s -/
def get_in : instream → mlstring
  | .Instream s => s
/- HOL4: ∀m. INSTREAM_v (Instream m) = Conv (SOME (TypeStamp «Instream» 13 0)) [STRING_v m] -/
def INSTREAM_v : instream → v
  | .Instream m => Conv (some (TypeStamp (mlit "Instream") 13 0)) [STRING_v m]
/- HOL4: ∀x_1_x1_1_ v.
    INSTREAM_TYPE (Instream x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Instream» 13 0)) [v1_1] ∧ STRING_TYPE x_1_x1_1_ v1_1 -/
def INSTREAM_TYPE : instream → v → Prop
  | .Instream x_1_x1_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Instream") 13 0)) [v1_1])) ∧ (STRING_TYPE x_1_x1_1_ v1_1)
/- HOL4: ∀m. OUTSTREAM_v (Outstream m) = Conv (SOME (TypeStamp «Outstream» 14 0)) [STRING_v m] -/
def OUTSTREAM_v : outstream → v
  | .Outstream m => Conv (some (TypeStamp (mlit "Outstream") 14 0)) [STRING_v m]
/- HOL4: ∀x_1_x1_1_ v.
    OUTSTREAM_TYPE (Outstream x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Outstream» 14 0)) [v1_1] ∧ STRING_TYPE x_1_x1_1_ v1_1 -/
def OUTSTREAM_TYPE : outstream → v → Prop
  | .Outstream x_1_x1_1_, v => ∃ v1_1, (v = (Conv (some (TypeStamp (mlit "Outstream") 14 0)) [v1_1])) ∧ (STRING_TYPE x_1_x1_1_ v1_1)
/- HOL4: instreambuffered_con_stamp = OPTION_MAP SND (SOME (4,TypeStamp «InstreamBuffered» 15 0)) -/
def instreambuffered_con_stamp : Option stamp :=
  OPTION_MAP Prod.snd (some (4, TypeStamp (mlit "InstreamBuffered") 15 0))
/- HOL4: ∀v. BadFileName_exn v ⇔ v = Conv (SOME (ExnStamp 5)) [] -/
def BadFileName_exn (v : v) : Prop :=
  v = (Conv (some (ExnStamp 5)) [])
/- HOL4: ∀v. InvalidFD_exn v ⇔ v = Conv (SOME (ExnStamp 6)) [] -/
def InvalidFD_exn (v : v) : Prop :=
  v = (Conv (some (ExnStamp 6)) [])
/- HOL4: ∀v. EndOfFile_exn v ⇔ v = Conv (SOME (ExnStamp 7)) [] -/
def EndOfFile_exn (v : v) : Prop :=
  v = (Conv (some (ExnStamp 7)) [])
/- HOL4: ∀v. IllegalArgument_exn v ⇔ v = Conv (SOME (ExnStamp 8)) [] -/
def IllegalArgument_exn (v : v) : Prop :=
  v = (Conv (some (ExnStamp 8)) [])
/- HOL4: iobuff_loc = Loc T 1 -/
def iobuff_loc : v :=
  Loc True 1
/- HOL4: stdOut = Outstream (implode (MAP (CHR ∘ w2n) (n2w8 1))) -/
def stdOut : outstream :=
  Outstream (implode (MAP (CHR ∘ w2n) (n2w8 1)))
/- HOL4: stdErr = Outstream (implode (MAP (CHR ∘ w2n) (n2w8 2))) -/
def stdErr : outstream :=
  Outstream (implode (MAP (CHR ∘ w2n) (n2w8 2)))
/- HOL4: raw_stdIn = Instream (implode (MAP (CHR ∘ w2n) (n2w8 0))) -/
def raw_stdIn : instream :=
  Instream (implode (MAP (CHR ∘ w2n) (n2w8 0)))
/- HOL4: stdout_v, specified by the saved theorem OUTSTREAM_TYPE stdOut stdout_v (which determines it) -/
def stdout_v : v := OUTSTREAM_v stdOut
/- HOL4: stderr_v, specified by the saved theorem OUTSTREAM_TYPE stdErr stderr_v (which determines it) -/
def stderr_v : v := OUTSTREAM_v stdErr
/- HOL4: raw_stdin_v, specified by the saved theorem INSTREAM_TYPE raw_stdIn raw_stdin_v (which determines it) -/
def raw_stdin_v : v := INSTREAM_v raw_stdIn
/- HOL4: ∀po. stdout_refs po = [] -/
def stdout_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure stdoutOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: stdout_po (a constant without a saved equation) -/
def stdout_po := (Classical.choice (inferInstance : Nonempty stdoutOracle)).fn
/- HOL4: ∀po. stderr_refs po = [] -/
def stderr_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
private structure stderrOracle where
  fn : (Nat → Nat → Prop) → Nat → Nat → Prop
  deriving Nonempty
/- HOL4: stderr_po (a constant without a saved equation) -/
def stderr_po := (Classical.choice (inferInstance : Nonempty stderrOracle)).fn
/- HOL4: ∀po. raw_stdin_refs po = [] -/
def raw_stdin_refs (_ : Nat → Nat → Prop) : store semanticPrimitives.v := []
/- HOL4: raw_stdin_po (a constant without a saved equation; the saved theorems Decls_ast_prefix, Decls_ast_prog
  and basis_Decls_thm, with Decls_preserves_oracle, give raw_stdin_po po = po) -/
def raw_stdin_po (po : Nat → Nat → Prop) : Nat → Nat → Prop := po
/- HOL4: TextIOProg_env = write_cons «Instream» (1,TypeStamp «Instream» 13 0) empty_env -/
def TextIOProg_env : sem_env v :=
  write_cons (mlit "Instream") (1, TypeStamp (mlit "Instream") 13 0) empty_env
/- HOL4: TextIOProg_env_0 = write_cons «Outstream» (1,TypeStamp «Outstream» 14 0) TextIOProg_env -/
def TextIOProg_env_0 : sem_env v :=
  write_cons (mlit "Outstream") (1, TypeStamp (mlit "Outstream") 14 0) TextIOProg_env
/- HOL4: TextIOProg_env_1 = write_cons «InstreamBuffered» (4,TypeStamp «InstreamBuffered» 15 0) TextIOProg_env_0 -/
def TextIOProg_env_1 : sem_env v :=
  write_cons (mlit "InstreamBuffered") (4, TypeStamp (mlit "InstreamBuffered") 15 0) TextIOProg_env_0
/- HOL4: get_out_v =
  Closure (merge_env TextIOProg_env_1 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Outstream»)) [Pvar «v1»],Var (Short «v1»))]) -/
def get_out_v : v :=
  Closure (merge_env TextIOProg_env_1 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "Outstream"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1")))])
/- HOL4: TextIOProg_env_2 = write «get_out» get_out_v TextIOProg_env_1 -/
def TextIOProg_env_2 : sem_env v :=
  write (mlit "get_out") get_out_v TextIOProg_env_1
/- HOL4: get_in_v =
  Closure (merge_env TextIOProg_env_2 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))) «v2»
    (Mat (Var (Short «v2»)) [(Pcon (SOME (Short «Instream»)) [Pvar «v1»],Var (Short «v1»))]) -/
def get_in_v : v :=
  Closure (merge_env TextIOProg_env_2 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))) (mlit "v2") (ast.Mat (ast.Var (Short (mlit "v2"))) [(ast.Pcon (some (Short (mlit "Instream"))) [ast.Pvar (mlit "v1")], ast.Var (Short (mlit "v1")))])
/- HOL4: TextIOProg_env_3 = write «get_in» get_in_v TextIOProg_env_2 -/
def TextIOProg_env_3 : sem_env v :=
  write (mlit "get_in") get_in_v TextIOProg_env_2
/- HOL4: TextIOProg_env_4 = write_cons «BadFileName» (LENGTH [],ExnStamp 5) empty_env -/
def TextIOProg_env_4 : sem_env v :=
  write_cons (mlit "BadFileName") ((LENGTH ([] : List ast_t)), ExnStamp 5) empty_env
/- HOL4: TextIOProg_env_5 = write_cons «InvalidFD» (LENGTH [],ExnStamp 6) TextIOProg_env_4 -/
def TextIOProg_env_5 : sem_env v :=
  write_cons (mlit "InvalidFD") ((LENGTH ([] : List ast_t)), ExnStamp 6) TextIOProg_env_4
/- HOL4: TextIOProg_env_6 = write_cons «EndOfFile» (LENGTH [],ExnStamp 7) TextIOProg_env_5 -/
def TextIOProg_env_6 : sem_env v :=
  write_cons (mlit "EndOfFile") ((LENGTH ([] : List ast_t)), ExnStamp 7) TextIOProg_env_5
/- HOL4: TextIOProg_env_7 = write_cons «IllegalArgument» (LENGTH [],ExnStamp 8) TextIOProg_env_6 -/
def TextIOProg_env_7 : sem_env v :=
  write_cons (mlit "IllegalArgument") ((LENGTH ([] : List ast_t)), ExnStamp 8) TextIOProg_env_6
/- HOL4: TextIOProg_env_8 = write «iobuff» iobuff_loc empty_env -/
def TextIOProg_env_8 : sem_env v :=
  write (mlit "iobuff") iobuff_loc empty_env
/- HOL4: TextIOProg_env_9 = write «stdOut» stdout_v empty_env -/
def TextIOProg_env_9 : sem_env v :=
  write (mlit "stdOut") stdout_v empty_env
/- HOL4: TextIOProg_env_10 = write «stdErr» stderr_v TextIOProg_env_9 -/
def TextIOProg_env_10 : sem_env v :=
  write (mlit "stdErr") stderr_v TextIOProg_env_9
/- HOL4: TextIOProg_env_11 = write «raw_stdIn» raw_stdin_v empty_env -/
def TextIOProg_env_11 : sem_env v :=
  write (mlit "raw_stdIn") raw_stdin_v empty_env
/- HOL4: TextIO_raw_openIn_v =
  Recclosure
    (merge_env TextIOProg_env_11
       (merge_env TextIOProg_env_10
          (merge_env TextIOProg_env_8
             (merge_env TextIOProg_env_7
                (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))
    [(«raw_openIn»,«fname»,
      Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
        (Let (SOME «b»)
           (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Lit (IntLit 9)]; Var (Short « v0»)])
           (Let (SOME « v1») (App Opapp [Var (Long «Char» (Short «chr»)); Lit (IntLit 0)])
              (Let (SOME « v2») (App Opapp [Var (Long «String» (Short «str»)); Var (Short « v1»)])
                 (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «^»); Var (Short «fname»)]; Var (Short « v2»)])
                    (Let (SOME «a») (App (FFI «open_in») [Var (Short « v3»); Var (Short «b»)])
                       (Let (SOME « v5») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
                          (Let (SOME « v4»)
                             (App Opapp
                                [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «b»)]; Lit (IntLit 0)])
                             (Let (SOME « v6»)
                                (App Opapp [App Opapp [Var (Short «=»); Var (Short « v4»)]; Var (Short « v5»)])
                                (If (Var (Short « v6»))
                                   (Let (SOME « v7»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)];
                                             Lit (IntLit 1)]; Lit (IntLit 8)])
                                      (Con (SOME (Short «Instream»)) [Var (Short « v7»)]))
                                   (Let (SOME « v8») (Con (SOME (Short «BadFileName»)) []) (Raise (Var (Short « v8»))))))))))))))]
    «raw_openIn» -/
def TextIO_raw_openIn_v : v :=
  Recclosure (merge_env TextIOProg_env_11 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))) [((mlit "raw_openIn"), (mlit "fname"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Lit (ast.IntLit 9)], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "chr"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "str"))), ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit "fname"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit "a")) (ast.App (ast.FFI (mlit "open_in")) [ast.Var (Short (mlit " v3")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v4"))], ast.Var (Short (mlit " v5"))]) (ast.If (ast.Var (Short (mlit " v6"))) (ast.Let (some (mlit " v7")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)], ast.Lit (ast.IntLit 8)]) (ast.Con (some (Short (mlit "Instream"))) [ast.Var (Short (mlit " v7"))])) (ast.Let (some (mlit " v8")) (ast.Con (some (Short (mlit "BadFileName"))) []) (ast.Raise (ast.Var (Short (mlit " v8")))))))))))))))] (mlit "raw_openIn")
/- HOL4: TextIOProg_env_12 = write «raw_openIn» TextIO_raw_openIn_v TextIOProg_env_11 -/
def TextIOProg_env_12 : sem_env v :=
  write (mlit "raw_openIn") TextIO_raw_openIn_v TextIOProg_env_11
/- HOL4: TextIO_raw_closeIn_v =
  Recclosure
    (merge_env TextIOProg_env_12
       (merge_env TextIOProg_env_10
          (merge_env TextIOProg_env_8
             (merge_env TextIOProg_env_7
                (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))
    [(«raw_closeIn»,«fd»,
      Let (SOME « v0») (App Opapp [Var (Short «get_in»); Var (Short «fd»)])
        (Let (SOME «a») (App (FFI «close») [Var (Short « v0»); Var (Short «iobuff»)])
           (Let (SOME « v2») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
              (Let (SOME « v1»)
                 (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «iobuff»)]; Lit (IntLit 0)])
                 (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v1»)]; Var (Short « v2»)])
                    (If (Var (Short « v3»)) (Con NONE [])
                       (Let (SOME « v4») (Con (SOME (Short «InvalidFD»)) []) (Raise (Var (Short « v4»))))))))))]
    «raw_closeIn» -/
def TextIO_raw_closeIn_v : v :=
  Recclosure (merge_env TextIOProg_env_12 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))) [((mlit "raw_closeIn"), (mlit "fd"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_in")), ast.Var (Short (mlit "fd"))]) (ast.Let (some (mlit "a")) (ast.App (ast.FFI (mlit "close")) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit "iobuff"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.If (ast.Var (Short (mlit " v3"))) (ast.Con none []) (ast.Let (some (mlit " v4")) (ast.Con (some (Short (mlit "InvalidFD"))) []) (ast.Raise (ast.Var (Short (mlit " v4")))))))))))] (mlit "raw_closeIn")
/- HOL4: TextIOProg_env_13 = write «raw_closeIn» TextIO_raw_closeIn_v TextIOProg_env_12 -/
def TextIOProg_env_13 : sem_env v :=
  write (mlit "raw_closeIn") TextIO_raw_closeIn_v TextIOProg_env_12
/- HOL4: TextIO_writei_v =
  Recclosure
    (merge_env TextIOProg_env_13
       (merge_env TextIOProg_env_10
          (merge_env TextIOProg_env_8
             (merge_env TextIOProg_env_7
                (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))
    [(«writei»,«fd»,
      Fun «n»
        (Fun «i»
           (Let (SOME «a»)
              (App Opapp
                 [App Opapp [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «n»)]; Var (Short «iobuff»)];
                  Lit (IntLit 0)])
              (Let (SOME «a»)
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «i»)]; Var (Short «iobuff»)];
                     Lit (IntLit 2)])
                 (Let (SOME «a») (App (FFI «write») [Var (Short «fd»); Var (Short «iobuff»)])
                    (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 1)])
                       (Let (SOME « v0»)
                          (App Opapp
                             [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «iobuff»)]; Lit (IntLit 0)])
                          (Let (SOME « v2»)
                             (App Opapp [App Opapp [Var (Short «=»); Var (Short « v0»)]; Var (Short « v1»)])
                             (If (Var (Short « v2»))
                                (Let (SOME « v3») (Con (SOME (Short «InvalidFD»)) []) (Raise (Var (Short « v3»))))
                                (Let (SOME «nw»)
                                   (App Opapp
                                      [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «iobuff»)];
                                       Lit (IntLit 1)])
                                   (Let (SOME « v4»)
                                      (App Opapp [App Opapp [Var (Short «=»); Var (Short «nw»)]; Lit (IntLit 0)])
                                      (If (Var (Short « v4»))
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «writei»); Var (Short «fd»)]; Var (Short «n»)];
                                             Var (Short «i»)]) (Var (Short «nw»))))))))))))))] «writei» -/
def TextIO_writei_v : v :=
  Recclosure (merge_env TextIOProg_env_13 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))) [((mlit "writei"), (mlit "fd"), ast.Fun (mlit "n") (ast.Fun (mlit "i") (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 2)]) (ast.Let (some (mlit "a")) (ast.App (ast.FFI (mlit "write")) [ast.Var (Short (mlit "fd")), ast.Var (Short (mlit "iobuff"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let (some (mlit " v3")) (ast.Con (some (Short (mlit "InvalidFD"))) []) (ast.Raise (ast.Var (Short (mlit " v3"))))) (ast.Let (some (mlit "nw")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "nw"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v4"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "writei")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "i"))]) (ast.Var (Short (mlit "nw")))))))))))))))] (mlit "writei")
/- HOL4: TextIOProg_env_14 = write «writei» TextIO_writei_v TextIOProg_env_13 -/
def TextIOProg_env_14 : sem_env v :=
  write (mlit "writei") TextIO_writei_v TextIOProg_env_13
/- HOL4: TextIO_write_v =
  Recclosure
    (merge_env TextIOProg_env_14
       (merge_env TextIOProg_env_10
          (merge_env TextIOProg_env_8
             (merge_env TextIOProg_env_7
                (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))
    [(«write»,«fd»,
      Fun «n»
        (Fun «i»
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «=»); Var (Short «n»)]; Lit (IntLit 0)])
              (If (Var (Short « v0»)) (Con NONE [])
                 (Let (SOME «nw»)
                    (App Opapp
                       [App Opapp [App Opapp [Var (Short «writei»); Var (Short «fd»)]; Var (Short «n»)];
                        Var (Short «i»)])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «<»); Var (Short «nw»)]; Var (Short «n»)])
                       (If (Var (Short « v1»))
                          (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Var (Short «nw»)])
                             (Let (SOME « v2»)
                                (App Opapp [App Opapp [Var (Short «-»); Var (Short «n»)]; Var (Short «nw»)])
                                (App Opapp
                                   [App Opapp [App Opapp [Var (Short «write»); Var (Short «fd»)]; Var (Short « v2»)];
                                    Var (Short « v3»)]))) (Con NONE []))))))))] «write» -/
def TextIO_write_v : v :=
  Recclosure (merge_env TextIOProg_env_14 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))) [((mlit "write"), (mlit "fd"), ast.Fun (mlit "n") (ast.Fun (mlit "i") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit "nw")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "writei")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit "nw"))], ast.Var (Short (mlit "n"))]) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "nw"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "nw"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "write")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit " v3"))]))) (ast.Con none []))))))))] (mlit "write")
/- HOL4: TextIOProg_env_15 = write «write» TextIO_write_v TextIOProg_env_14 -/
def TextIOProg_env_15 : sem_env v :=
  write (mlit "write") TextIO_write_v TextIOProg_env_14
/- HOL4: TextIO_output_aux_v =
  Recclosure
    (merge_env TextIOProg_env_15
       (merge_env TextIOProg_env_10
          (merge_env TextIOProg_env_8
             (merge_env TextIOProg_env_7
                (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))
    [(«output_aux»,«fd»,
      Fun «s»
        (Fun «i»
           (Fun «z»
              (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «<=»); Var (Short «z»)]; Var (Short «i»)])
                 (If (Var (Short « v0»)) (Con NONE [])
                    (Let (SOME «left») (App Opapp [App Opapp [Var (Short «-»); Var (Short «z»)]; Var (Short «i»)])
                       (Let (SOME « v1»)
                          (App Opapp [App Opapp [Var (Short «<=»); Var (Short «left»)]; Lit (IntLit 2048)])
                          (Let (SOME «n») (If (Var (Short « v1»)) (Var (Short «left»)) (Lit (IntLit 2048)))
                             (Let NONE
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Long «Word8Array» (Short «copyVec»)); Var (Short «s»)];
                                             Var (Short «i»)]; Var (Short «n»)]; Var (Short «iobuff»)]; Lit (IntLit 4)])
                                (Let (SOME « v2») (App Opapp [Var (Short «get_out»); Var (Short «fd»)])
                                   (Let NONE
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «write»); Var (Short « v2»)]; Var (Short «n»)];
                                          Lit (IntLit 0)])
                                      (Let (SOME « v3»)
                                         (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Var (Short «n»)])
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «output_aux»); Var (Short «fd»)];
                                                   Var (Short «s»)]; Var (Short « v3»)]; Var (Short «z»)])))))))))))))]
    «output_aux» -/
def TextIO_output_aux_v : v :=
  Recclosure (merge_env TextIOProg_env_15 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))) [((mlit "output_aux"), (mlit "fd"), ast.Fun (mlit "s") (ast.Fun (mlit "i") (ast.Fun (mlit "z") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<=")), ast.Var (Short (mlit "z"))], ast.Var (Short (mlit "i"))]) (ast.If (ast.Var (Short (mlit " v0"))) (ast.Con none []) (ast.Let (some (mlit "left")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "z"))], ast.Var (Short (mlit "i"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<=")), ast.Var (Short (mlit "left"))], ast.Lit (ast.IntLit 2048)]) (ast.Let (some (mlit "n")) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Var (Short (mlit "left"))) (ast.Lit (ast.IntLit 2048))) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "copyVec"))), ast.Var (Short (mlit "s"))], ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_out")), ast.Var (Short (mlit "fd"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "write")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit "n"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "n"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "output_aux")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "s"))], ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit "z"))])))))))))))))] (mlit "output_aux")
/- HOL4: TextIOProg_env_16 = write «output_aux» TextIO_output_aux_v TextIOProg_env_15 -/
def TextIOProg_env_16 : sem_env v :=
  write (mlit "output_aux") TextIO_output_aux_v TextIOProg_env_15
/- HOL4: TextIO_output1_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_16
          (merge_env TextIOProg_env_10
             (merge_env TextIOProg_env_8
                (merge_env TextIOProg_env_7
                   (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))
    [(«output1»,«fd»,
      Fun «c»
        (Let (SOME « v0») (App Opapp [Var (Long «Char» (Short «ord»)); Var (Short «c»)])
           (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Var (Short « v0»)])
              (Let NONE
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Long «Word8Array» (Short «update»)); Var (Short «iobuff»)]; Lit (IntLit 4)];
                     Var (Short « v1»)])
                 (Let (SOME « v2») (App Opapp [Var (Short «get_out»); Var (Short «fd»)])
                    (Let NONE
                       (App Opapp
                          [App Opapp [App Opapp [Var (Short «write»); Var (Short « v2»)]; Lit (IntLit 1)];
                           Lit (IntLit 0)]) (Con NONE [])))))))] «output1» -/
def TextIO_output1_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))) [((mlit "output1"), (mlit "fd"), ast.Fun (mlit "c") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "ord"))), ast.Var (Short (mlit "c"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Var (Short (mlit " v0"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "update"))), ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 4)], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_out")), ast.Var (Short (mlit "fd"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "write")), ast.Var (Short (mlit " v2"))], ast.Lit (ast.IntLit 1)], ast.Lit (ast.IntLit 0)]) (ast.Con none [])))))))] (mlit "output1")
/- HOL4: TextIOProg_env_17 = write «output1» TextIO_output1_v empty_env -/
def TextIOProg_env_17 : sem_env v :=
  write (mlit "output1") TextIO_output1_v empty_env
/- HOL4: TextIO_output_v =
  Recclosure
    (merge_env TextIOProg_env_17
       (merge_env TextIOProg_env_16
          (merge_env TextIOProg_env_10
             (merge_env TextIOProg_env_8
                (merge_env TextIOProg_env_7
                   (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))
    [(«output»,«fd»,
      Fun «s»
        (Let (SOME « v0») (App Opapp [Var (Long «String» (Short «size»)); Var (Short «s»)])
           (App Opapp
              [App Opapp
                 [App Opapp [App Opapp [Var (Short «output_aux»); Var (Short «fd»)]; Var (Short «s»)]; Lit (IntLit 0)];
               Var (Short « v0»)])))] «output» -/
def TextIO_output_v : v :=
  Recclosure (merge_env TextIOProg_env_17 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))) [((mlit "output"), (mlit "fd"), ast.Fun (mlit "s") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "size"))), ast.Var (Short (mlit "s"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "output_aux")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "s"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit " v0"))])))] (mlit "output")
/- HOL4: TextIOProg_env_18 = write «output» TextIO_output_v TextIOProg_env_17 -/
def TextIOProg_env_18 : sem_env v :=
  write (mlit "output") TextIO_output_v TextIOProg_env_17
/- HOL4: TextIO_print_v =
  Recclosure
    (merge_env TextIOProg_env_18
       (merge_env TextIOProg_env_16
          (merge_env TextIOProg_env_10
             (merge_env TextIOProg_env_8
                (merge_env TextIOProg_env_7
                   (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))
    [(«print»,«s»,App Opapp [App Opapp [Var (Short «output»); Var (Short «stdOut»)]; Var (Short «s»)])] «print» -/
def TextIO_print_v : v :=
  Recclosure (merge_env TextIOProg_env_18 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))) [((mlit "print"), (mlit "s"), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "output")), ast.Var (Short (mlit "stdOut"))], ast.Var (Short (mlit "s"))])] (mlit "print")
/- HOL4: TextIOProg_env_19 = write «print» TextIO_print_v TextIOProg_env_18 -/
def TextIOProg_env_19 : sem_env v :=
  write (mlit "print") TextIO_print_v TextIOProg_env_18
/- HOL4: TextIO_print_err_v =
  Recclosure
    (merge_env TextIOProg_env_19
       (merge_env TextIOProg_env_16
          (merge_env TextIOProg_env_10
             (merge_env TextIOProg_env_8
                (merge_env TextIOProg_env_7
                   (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))
    [(«print_err»,«s»,App Opapp [App Opapp [Var (Short «output»); Var (Short «stdErr»)]; Var (Short «s»)])] «print_err» -/
def TextIO_print_err_v : v :=
  Recclosure (merge_env TextIOProg_env_19 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))) [((mlit "print_err"), (mlit "s"), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "output")), ast.Var (Short (mlit "stdErr"))], ast.Var (Short (mlit "s"))])] (mlit "print_err")
/- HOL4: TextIOProg_env_20 = write «print_err» TextIO_print_err_v TextIOProg_env_19 -/
def TextIOProg_env_20 : sem_env v :=
  write (mlit "print_err") TextIO_print_err_v TextIOProg_env_19
/- HOL4: TextIO_print_list_v =
  Recclosure
    (merge_env TextIOProg_env_20
       (merge_env TextIOProg_env_16
          (merge_env TextIOProg_env_10
             (merge_env TextIOProg_env_8
                (merge_env TextIOProg_env_7
                   (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))
    [(«print_list»,«ls»,
      Mat (Var (Short «ls»))
        [(Pcon (SOME (Short «[]»)) [],Con NONE []);
         (Pcon (SOME (Short «::»)) [Pvar «x»; Pvar «xs»],
          Let NONE (App Opapp [Var (Short «print»); Var (Short «x»)])
            (App Opapp [Var (Short «print_list»); Var (Short «xs»)]))])] «print_list» -/
def TextIO_print_list_v : v :=
  Recclosure (merge_env TextIOProg_env_20 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))) [((mlit "print_list"), (mlit "ls"), ast.Mat (ast.Var (Short (mlit "ls"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Con none []), (ast.Pcon (some (Short (mlit "::"))) [ast.Pvar (mlit "x"), ast.Pvar (mlit "xs")], ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "print")), ast.Var (Short (mlit "x"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "print_list")), ast.Var (Short (mlit "xs"))]))])] (mlit "print_list")
/- HOL4: TextIOProg_env_21 = write «print_list» TextIO_print_list_v TextIOProg_env_20 -/
def TextIOProg_env_21 : sem_env v :=
  write (mlit "print_list") TextIO_print_list_v TextIOProg_env_20
/- HOL4: TextIO_openOut_v =
  Recclosure
    (merge_env TextIOProg_env_21
       (merge_env TextIOProg_env_16
          (merge_env TextIOProg_env_10
             (merge_env TextIOProg_env_8
                (merge_env TextIOProg_env_7
                   (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))
    [(«openOut»,«fname»,
      Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
        (Let (SOME «b»)
           (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Lit (IntLit 9)]; Var (Short « v0»)])
           (Let (SOME « v1») (App Opapp [Var (Long «Char» (Short «chr»)); Lit (IntLit 0)])
              (Let (SOME « v2») (App Opapp [Var (Long «String» (Short «str»)); Var (Short « v1»)])
                 (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «^»); Var (Short «fname»)]; Var (Short « v2»)])
                    (Let (SOME «a») (App (FFI «open_out») [Var (Short « v3»); Var (Short «b»)])
                       (Let (SOME « v5») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
                          (Let (SOME « v4»)
                             (App Opapp
                                [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «b»)]; Lit (IntLit 0)])
                             (Let (SOME « v6»)
                                (App Opapp [App Opapp [Var (Short «=»); Var (Short « v4»)]; Var (Short « v5»)])
                                (If (Var (Short « v6»))
                                   (Let (SOME « v7»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «b»)];
                                             Lit (IntLit 1)]; Lit (IntLit 8)])
                                      (Con (SOME (Short «Outstream»)) [Var (Short « v7»)]))
                                   (Let (SOME « v8») (Con (SOME (Short «BadFileName»)) []) (Raise (Var (Short « v8»))))))))))))))]
    «openOut» -/
def TextIO_openOut_v : v :=
  Recclosure (merge_env TextIOProg_env_21 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))) [((mlit "openOut"), (mlit "fname"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit "b")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Lit (ast.IntLit 9)], ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "chr"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "str"))), ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "^")), ast.Var (Short (mlit "fname"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit "a")) (ast.App (ast.FFI (mlit "open_out")) [ast.Var (Short (mlit " v3")), ast.Var (Short (mlit "b"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v4"))], ast.Var (Short (mlit " v5"))]) (ast.If (ast.Var (Short (mlit " v6"))) (ast.Let (some (mlit " v7")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "b"))], ast.Lit (ast.IntLit 1)], ast.Lit (ast.IntLit 8)]) (ast.Con (some (Short (mlit "Outstream"))) [ast.Var (Short (mlit " v7"))])) (ast.Let (some (mlit " v8")) (ast.Con (some (Short (mlit "BadFileName"))) []) (ast.Raise (ast.Var (Short (mlit " v8")))))))))))))))] (mlit "openOut")
/- HOL4: TextIOProg_env_22 = write «openOut» TextIO_openOut_v TextIOProg_env_21 -/
def TextIOProg_env_22 : sem_env v :=
  write (mlit "openOut") TextIO_openOut_v TextIOProg_env_21
/- HOL4: TextIO_closeOut_v =
  Recclosure
    (merge_env TextIOProg_env_22
       (merge_env TextIOProg_env_16
          (merge_env TextIOProg_env_10
             (merge_env TextIOProg_env_8
                (merge_env TextIOProg_env_7
                   (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))
    [(«closeOut»,«fd»,
      Let (SOME « v0») (App Opapp [Var (Short «get_out»); Var (Short «fd»)])
        (Let (SOME «a») (App (FFI «close») [Var (Short « v0»); Var (Short «iobuff»)])
           (Let (SOME « v2») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
              (Let (SOME « v1»)
                 (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «iobuff»)]; Lit (IntLit 0)])
                 (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v1»)]; Var (Short « v2»)])
                    (If (Var (Short « v3»)) (Con NONE [])
                       (Let (SOME « v4») (Con (SOME (Short «InvalidFD»)) []) (Raise (Var (Short « v4»))))))))))]
    «closeOut» -/
def TextIO_closeOut_v : v :=
  Recclosure (merge_env TextIOProg_env_22 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))) [((mlit "closeOut"), (mlit "fd"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_out")), ast.Var (Short (mlit "fd"))]) (ast.Let (some (mlit "a")) (ast.App (ast.FFI (mlit "close")) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit "iobuff"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v1"))], ast.Var (Short (mlit " v2"))]) (ast.If (ast.Var (Short (mlit " v3"))) (ast.Con none []) (ast.Let (some (mlit " v4")) (ast.Con (some (Short (mlit "InvalidFD"))) []) (ast.Raise (ast.Var (Short (mlit " v4")))))))))))] (mlit "closeOut")
/- HOL4: TextIOProg_env_23 = write «closeOut» TextIO_closeOut_v TextIOProg_env_22 -/
def TextIOProg_env_23 : sem_env v :=
  write (mlit "closeOut") TextIO_closeOut_v TextIOProg_env_22
/- HOL4: TextIO_outputFile_v =
  Recclosure
    (merge_env TextIOProg_env_23
       (merge_env TextIOProg_env_16
          (merge_env TextIOProg_env_10
             (merge_env TextIOProg_env_8
                (merge_env TextIOProg_env_7
                   (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))
    [(«outputFile»,«name»,
      Fun «string»
        (Let (SOME «ostrm») (App Opapp [Var (Short «openOut»); Var (Short «name»)])
           (Let NONE (App Opapp [App Opapp [Var (Short «output»); Var (Short «ostrm»)]; Var (Short «string»)])
              (App Opapp [Var (Short «closeOut»); Var (Short «ostrm»)]))))] «outputFile» -/
def TextIO_outputFile_v : v :=
  Recclosure (merge_env TextIOProg_env_23 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))) [((mlit "outputFile"), (mlit "name"), ast.Fun (mlit "string") (ast.Let (some (mlit "ostrm")) (ast.App ast.Opapp [ast.Var (Short (mlit "openOut")), ast.Var (Short (mlit "name"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "output")), ast.Var (Short (mlit "ostrm"))], ast.Var (Short (mlit "string"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "closeOut")), ast.Var (Short (mlit "ostrm"))]))))] (mlit "outputFile")
/- HOL4: TextIOProg_env_24 = write «outputFile» TextIO_outputFile_v TextIOProg_env_23 -/
def TextIOProg_env_24 : sem_env v :=
  write (mlit "outputFile") TextIO_outputFile_v TextIOProg_env_23
/- HOL4: TextIO_read_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_24
          (merge_env TextIOProg_env_16
             (merge_env TextIOProg_env_10
                (merge_env TextIOProg_env_8
                   (merge_env TextIOProg_env_7
                      (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))
    [(«read»,«fd»,
      Fun «n»
        (Let (SOME «a»)
           (App Opapp
              [App Opapp [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «n»)]; Var (Short «iobuff»)];
               Lit (IntLit 0)])
           (Let NONE (App (FFI «read») [Var (Short «fd»); Var (Short «iobuff»)])
              (Let (SOME « v0»)
                 (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «iobuff»)]; Lit (IntLit 0)])
                 (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «toInt»)); Var (Short « v0»)])
                    (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «<>»); Var (Short « v1»)]; Lit (IntLit 1)])
                       (If (Var (Short « v2»))
                          (App Opapp
                             [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «iobuff»)]; Lit (IntLit 1)])
                          (Let (SOME « v3») (Con (SOME (Short «InvalidFD»)) []) (Raise (Var (Short « v3»)))))))))))]
    «read» -/
def TextIO_read_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))) [((mlit "read"), (mlit "fd"), ast.Fun (mlit "n") (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 0)]) (ast.Let none (ast.App (ast.FFI (mlit "read")) [ast.Var (Short (mlit "fd")), ast.Var (Short (mlit "iobuff"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "toInt"))), ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<>")), ast.Var (Short (mlit " v1"))], ast.Lit (ast.IntLit 1)]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v3")) (ast.Con (some (Short (mlit "InvalidFD"))) []) (ast.Raise (ast.Var (Short (mlit " v3"))))))))))))] (mlit "read")
/- HOL4: TextIOProg_env_25 = write «read» TextIO_read_v empty_env -/
def TextIOProg_env_25 : sem_env v :=
  write (mlit "read") TextIO_read_v empty_env
/- HOL4: TextIO_raw_input_v =
  Recclosure
    (merge_env TextIOProg_env_25
       (merge_env TextIOProg_env_24
          (merge_env TextIOProg_env_16
             (merge_env TextIOProg_env_10
                (merge_env TextIOProg_env_8
                   (merge_env TextIOProg_env_7
                      (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))
    [(«raw_input»,«fd»,
      Fun «buff»
        (Fun «off»
           (Fun «len»
              (Letrec
                 [(«input0»,«off»,
                   Fun «len»
                     (Fun «count»
                        (Let (SOME « v1»)
                           (App Opapp [App Opapp [Var (Short «min»); Var (Short «len»)]; Lit (IntLit 2048)])
                           (Let (SOME « v0») (App Opapp [Var (Short «get_in»); Var (Short «fd»)])
                              (Let (SOME «nread»)
                                 (App Opapp [App Opapp [Var (Short «read»); Var (Short « v0»)]; Var (Short « v1»)])
                                 (Let (SOME « v2»)
                                    (App Opapp [App Opapp [Var (Short «=»); Var (Short «nread»)]; Lit (IntLit 0)])
                                    (If (Var (Short « v2»)) (Var (Short «count»))
                                       (Let NONE
                                          (App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [Var (Long «Word8Array» (Short «copy»)); Var (Short «iobuff»)];
                                                       Lit (IntLit 4)]; Var (Short «nread»)]; Var (Short «buff»)];
                                              Var (Short «off»)])
                                          (Let (SOME « v5»)
                                             (App Opapp
                                                [App Opapp [Var (Short «+»); Var (Short «count»)]; Var (Short «nread»)])
                                             (Let (SOME « v4»)
                                                (App Opapp
                                                   [App Opapp [Var (Short «-»); Var (Short «len»)]; Var (Short «nread»)])
                                                (Let (SOME « v3»)
                                                   (App Opapp
                                                      [App Opapp [Var (Short «+»); Var (Short «off»)];
                                                       Var (Short «nread»)])
                                                   (App Opapp
                                                      [App Opapp
                                                         [App Opapp [Var (Short «input0»); Var (Short « v3»)];
                                                          Var (Short « v4»)]; Var (Short « v5»)]))))))))))))]
                 (App Opapp
                    [App Opapp [App Opapp [Var (Short «input0»); Var (Short «off»)]; Var (Short «len»)]; Lit (IntLit 0)])))))]
    «raw_input» -/
def TextIO_raw_input_v : v :=
  Recclosure (merge_env TextIOProg_env_25 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))) [((mlit "raw_input"), (mlit "fd"), ast.Fun (mlit "buff") (ast.Fun (mlit "off") (ast.Fun (mlit "len") (ast.Letrec [((mlit "input0"), (mlit "off"), ast.Fun (mlit "len") (ast.Fun (mlit "count") (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "min")), ast.Var (Short (mlit "len"))], ast.Lit (ast.IntLit 2048)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_in")), ast.Var (Short (mlit "fd"))]) (ast.Let (some (mlit "nread")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "nread"))], ast.Lit (ast.IntLit 0)]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Var (Short (mlit "count"))) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "copy"))), ast.Var (Short (mlit "iobuff"))], ast.Lit (ast.IntLit 4)], ast.Var (Short (mlit "nread"))], ast.Var (Short (mlit "buff"))], ast.Var (Short (mlit "off"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "count"))], ast.Var (Short (mlit "nread"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "len"))], ast.Var (Short (mlit "nread"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "nread"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "input0")), ast.Var (Short (mlit " v3"))], ast.Var (Short (mlit " v4"))], ast.Var (Short (mlit " v5"))]))))))))))))] (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "input0")), ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "len"))], ast.Lit (ast.IntLit 0)])))))] (mlit "raw_input")
/- HOL4: TextIOProg_env_26 = write «raw_input» TextIO_raw_input_v TextIOProg_env_25 -/
def TextIOProg_env_26 : sem_env v :=
  write (mlit "raw_input") TextIO_raw_input_v TextIOProg_env_25
/- HOL4: TextIO_extend_array_v =
  Recclosure
    (merge_env TextIOProg_env_26
       (merge_env TextIOProg_env_24
          (merge_env TextIOProg_env_16
             (merge_env TextIOProg_env_10
                (merge_env TextIOProg_env_8
                   (merge_env TextIOProg_env_7
                      (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))
    [(«extend_array»,«arr»,
      Let (SOME «len») (App Opapp [Var (Long «Word8Array» (Short «length»)); Var (Short «arr»)])
        (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 0)])
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «*»); Lit (IntLit 2)]; Var (Short «len»)])
              (Let (SOME «arr'»)
                 (App Opapp [App Opapp [Var (Long «Word8Array» (Short «array»)); Var (Short « v0»)]; Var (Short « v1»)])
                 (Let NONE
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Long «Word8Array» (Short «copy»)); Var (Short «arr»)]; Lit (IntLit 0)];
                              Var (Short «len»)]; Var (Short «arr'»)]; Lit (IntLit 0)]) (Var (Short «arr'»)))))))]
    «extend_array» -/
def TextIO_extend_array_v : v :=
  Recclosure (merge_env TextIOProg_env_26 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))) [((mlit "extend_array"), (mlit "arr"), ast.Let (some (mlit "len")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "length"))), ast.Var (Short (mlit "arr"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "*")), ast.Lit (ast.IntLit 2)], ast.Var (Short (mlit "len"))]) (ast.Let (some (mlit "arr'")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "copy"))), ast.Var (Short (mlit "arr"))], ast.Lit (ast.IntLit 0)], ast.Var (Short (mlit "len"))], ast.Var (Short (mlit "arr'"))], ast.Lit (ast.IntLit 0)]) (ast.Var (Short (mlit "arr'"))))))))] (mlit "extend_array")
/- HOL4: TextIOProg_env_27 = write «extend_array» TextIO_extend_array_v TextIOProg_env_26 -/
def TextIOProg_env_27 : sem_env v :=
  write (mlit "extend_array") TextIO_extend_array_v TextIOProg_env_26
/- HOL4: TextIO_openStdInSetBufferSize_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_27
          (merge_env TextIOProg_env_24
             (merge_env TextIOProg_env_16
                (merge_env TextIOProg_env_10
                   (merge_env TextIOProg_env_8
                      (merge_env TextIOProg_env_7
                         (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))
    [(«openStdInSetBufferSize»,«bsize»,
      Let (SOME « v5») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 48)])
        (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «bsize»)]; Lit (IntLit 4)])
           (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «max»); Var (Short « v2»)]; Lit (IntLit 1028)])
              (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «min»); Lit (IntLit 65535)]; Var (Short « v3»)])
                 (Let (SOME « v6»)
                    (App Opapp
                       [App Opapp [Var (Long «Word8Array» (Short «array»)); Var (Short « v4»)]; Var (Short « v5»)])
                    (Let (SOME « v1») (App Opref [Lit (IntLit 4)])
                       (Let (SOME « v0») (App Opref [Lit (IntLit 4)])
                          (Con (SOME (Short «InstreamBuffered»))
                             [Var (Short «raw_stdIn»); Var (Short « v0»); Var (Short « v1»); Var (Short « v6»)]))))))))]
    «openStdInSetBufferSize» -/
def TextIO_openStdInSetBufferSize_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))) [((mlit "openStdInSetBufferSize"), (mlit "bsize"), ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 48)]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "bsize"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "max")), ast.Var (Short (mlit " v2"))], ast.Lit (ast.IntLit 1028)]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "min")), ast.Lit (ast.IntLit 65535)], ast.Var (Short (mlit " v3"))]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Var (Short (mlit " v4"))], ast.Var (Short (mlit " v5"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opref [ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opref [ast.Lit (ast.IntLit 4)]) (ast.Con (some (Short (mlit "InstreamBuffered"))) [ast.Var (Short (mlit "raw_stdIn")), ast.Var (Short (mlit " v0")), ast.Var (Short (mlit " v1")), ast.Var (Short (mlit " v6"))]))))))))] (mlit "openStdInSetBufferSize")
/- HOL4: TextIOProg_env_28 = write «openStdInSetBufferSize» TextIO_openStdInSetBufferSize_v empty_env -/
def TextIOProg_env_28 : sem_env v :=
  write (mlit "openStdInSetBufferSize") TextIO_openStdInSetBufferSize_v empty_env
/- HOL4: TextIO_openStdIn_v =
  Recclosure
    (merge_env TextIOProg_env_28
       (merge_env TextIOProg_env_27
          (merge_env TextIOProg_env_24
             (merge_env TextIOProg_env_16
                (merge_env TextIOProg_env_10
                   (merge_env TextIOProg_env_8
                      (merge_env TextIOProg_env_7
                         (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))
    [(«openStdIn»,«»,
      Mat (Var (Short «»)) [(Pcon NONE [],App Opapp [Var (Short «openStdInSetBufferSize»); Lit (IntLit 4096)])])]
    «openStdIn» -/
def TextIO_openStdIn_v : v :=
  Recclosure (merge_env TextIOProg_env_28 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))) [((mlit "openStdIn"), (mlit ""), ast.Mat (ast.Var (Short (mlit ""))) [(ast.Pcon none [], ast.App ast.Opapp [ast.Var (Short (mlit "openStdInSetBufferSize")), ast.Lit (ast.IntLit 4096)])])] (mlit "openStdIn")
/- HOL4: TextIOProg_env_29 = write «openStdIn» TextIO_openStdIn_v TextIOProg_env_28 -/
def TextIOProg_env_29 : sem_env v :=
  write (mlit "openStdIn") TextIO_openStdIn_v TextIOProg_env_28
/- HOL4: TextIO_openInSetBufferSize_v =
  Recclosure
    (merge_env TextIOProg_env_29
       (merge_env TextIOProg_env_27
          (merge_env TextIOProg_env_24
             (merge_env TextIOProg_env_16
                (merge_env TextIOProg_env_10
                   (merge_env TextIOProg_env_8
                      (merge_env TextIOProg_env_7
                         (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))
    [(«openInSetBufferSize»,«fname»,
      Fun «bsize»
        (Let (SOME «is») (App Opapp [Var (Short «raw_openIn»); Var (Short «fname»)])
           (Let (SOME « v5») (App Opapp [Var (Long «Word8» (Short «fromInt»)); Lit (IntLit 48)])
              (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «bsize»)]; Lit (IntLit 4)])
                 (Let (SOME « v3») (App Opapp [App Opapp [Var (Short «max»); Var (Short « v2»)]; Lit (IntLit 1028)])
                    (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «min»); Lit (IntLit 65535)]; Var (Short « v3»)])
                       (Let (SOME « v6»)
                          (App Opapp
                             [App Opapp [Var (Long «Word8Array» (Short «array»)); Var (Short « v4»)]; Var (Short « v5»)])
                          (Let (SOME « v1») (App Opref [Lit (IntLit 4)])
                             (Let (SOME « v0») (App Opref [Lit (IntLit 4)])
                                (Con (SOME (Short «InstreamBuffered»))
                                   [Var (Short «is»); Var (Short « v0»); Var (Short « v1»); Var (Short « v6»)]))))))))))]
    «openInSetBufferSize» -/
def TextIO_openInSetBufferSize_v : v :=
  Recclosure (merge_env TextIOProg_env_29 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))) [((mlit "openInSetBufferSize"), (mlit "fname"), ast.Fun (mlit "bsize") (ast.Let (some (mlit "is")) (ast.App ast.Opapp [ast.Var (Short (mlit "raw_openIn")), ast.Var (Short (mlit "fname"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromInt"))), ast.Lit (ast.IntLit 48)]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "bsize"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "max")), ast.Var (Short (mlit " v2"))], ast.Lit (ast.IntLit 1028)]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "min")), ast.Lit (ast.IntLit 65535)], ast.Var (Short (mlit " v3"))]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "array"))), ast.Var (Short (mlit " v4"))], ast.Var (Short (mlit " v5"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opref [ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opref [ast.Lit (ast.IntLit 4)]) (ast.Con (some (Short (mlit "InstreamBuffered"))) [ast.Var (Short (mlit "is")), ast.Var (Short (mlit " v0")), ast.Var (Short (mlit " v1")), ast.Var (Short (mlit " v6"))]))))))))))] (mlit "openInSetBufferSize")
/- HOL4: TextIOProg_env_30 = write «openInSetBufferSize» TextIO_openInSetBufferSize_v TextIOProg_env_29 -/
def TextIOProg_env_30 : sem_env v :=
  write (mlit "openInSetBufferSize") TextIO_openInSetBufferSize_v TextIOProg_env_29
/- HOL4: TextIO_openIn_v =
  Recclosure
    (merge_env TextIOProg_env_30
       (merge_env TextIOProg_env_27
          (merge_env TextIOProg_env_24
             (merge_env TextIOProg_env_16
                (merge_env TextIOProg_env_10
                   (merge_env TextIOProg_env_8
                      (merge_env TextIOProg_env_7
                         (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))
    [(«openIn»,«fname»,App Opapp [App Opapp [Var (Short «openInSetBufferSize»); Var (Short «fname»)]; Lit (IntLit 4096)])]
    «openIn» -/
def TextIO_openIn_v : v :=
  Recclosure (merge_env TextIOProg_env_30 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))) [((mlit "openIn"), (mlit "fname"), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "openInSetBufferSize")), ast.Var (Short (mlit "fname"))], ast.Lit (ast.IntLit 4096)])] (mlit "openIn")
/- HOL4: TextIOProg_env_31 = write «openIn» TextIO_openIn_v TextIOProg_env_30 -/
def TextIOProg_env_31 : sem_env v :=
  write (mlit "openIn") TextIO_openIn_v TextIOProg_env_30
/- HOL4: TextIO_closeIn_v =
  Recclosure
    (merge_env TextIOProg_env_31
       (merge_env TextIOProg_env_27
          (merge_env TextIOProg_env_24
             (merge_env TextIOProg_env_16
                (merge_env TextIOProg_env_10
                   (merge_env TextIOProg_env_8
                      (merge_env TextIOProg_env_7
                         (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))
    [(«closeIn»,«is»,
      Mat (Var (Short «is»))
        [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
          App Opapp [Var (Short «raw_closeIn»); Var (Short «fd»)])])] «closeIn» -/
def TextIO_closeIn_v : v :=
  Recclosure (merge_env TextIOProg_env_31 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))) [((mlit "closeIn"), (mlit "is"), ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.App ast.Opapp [ast.Var (Short (mlit "raw_closeIn")), ast.Var (Short (mlit "fd"))])])] (mlit "closeIn")
/- HOL4: TextIOProg_env_32 = write «closeIn» TextIO_closeIn_v TextIOProg_env_31 -/
def TextIOProg_env_32 : sem_env v :=
  write (mlit "closeIn") TextIO_closeIn_v TextIOProg_env_31
/- HOL4: TextIO_input_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_32
          (merge_env TextIOProg_env_27
             (merge_env TextIOProg_env_24
                (merge_env TextIOProg_env_16
                   (merge_env TextIOProg_env_10
                      (merge_env TextIOProg_env_8
                         (merge_env TextIOProg_env_7
                            (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))
    [(«input_aux»,«is»,
      Fun «buff»
        (Fun «off»
           (Fun «len»
              (Mat (Var (Short «is»))
                 [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
                   Let (SOME «readat») (App Opapp [Var (Short «!»); Var (Short «rref»)])
                     (Let NONE
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Long «Word8Array» (Short «copy»)); Var (Short «surplus»)];
                                     Var (Short «readat»)]; Var (Short «len»)]; Var (Short «buff»)]; Var (Short «off»)])
                        (Let (SOME « v0»)
                           (App Opapp [App Opapp [Var (Short «+»); Var (Short «readat»)]; Var (Short «len»)])
                           (Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «rref»)]; Var (Short « v0»)])
                              (Var (Short «len»))))))]))))] «input_aux» -/
def TextIO_input_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))) [((mlit "input_aux"), (mlit "is"), ast.Fun (mlit "buff") (ast.Fun (mlit "off") (ast.Fun (mlit "len") (ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit "readat")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "copy"))), ast.Var (Short (mlit "surplus"))], ast.Var (Short (mlit "readat"))], ast.Var (Short (mlit "len"))], ast.Var (Short (mlit "buff"))], ast.Var (Short (mlit "off"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "readat"))], ast.Var (Short (mlit "len"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "rref"))], ast.Var (Short (mlit " v0"))]) (ast.Var (Short (mlit "len")))))))]))))] (mlit "input_aux")
/- HOL4: TextIOProg_env_33 = write «input_aux» TextIO_input_aux_v empty_env -/
def TextIOProg_env_33 : sem_env v :=
  write (mlit "input_aux") TextIO_input_aux_v empty_env
/- HOL4: TextIO_input_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_33
          (merge_env TextIOProg_env_32
             (merge_env TextIOProg_env_27
                (merge_env TextIOProg_env_24
                   (merge_env TextIOProg_env_16
                      (merge_env TextIOProg_env_10
                         (merge_env TextIOProg_env_8
                            (merge_env TextIOProg_env_7
                               (merge_env TextIOProg_env_3
                                  (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))
    [(«input»,«is»,
      Fun «buff»
        (Fun «off»
           (Fun «len»
              (Mat (Var (Short «is»))
                 [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
                   Let (SOME « v1») (App Opapp [Var (Short «!»); Var (Short «rref»)])
                     (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «wref»)])
                        (Let (SOME «nBuffered»)
                           (App Opapp [App Opapp [Var (Short «-»); Var (Short « v0»)]; Var (Short « v1»)])
                           (Let (SOME « v3»)
                              (App Opapp [App Opapp [Var (Short «+»); Var (Short «len»)]; Var (Short «off»)])
                              (Let (SOME « v2»)
                                 (App Opapp [Var (Long «Word8Array» (Short «length»)); Var (Short «buff»)])
                                 (Let (SOME « v4»)
                                    (App Opapp [App Opapp [Var (Short «<»); Var (Short « v2»)]; Var (Short « v3»)])
                                    (If (Var (Short « v4»))
                                       (Let (SOME « v5») (Con (SOME (Short «IllegalArgument»)) [])
                                          (Raise (Var (Short « v5»))))
                                       (Let (SOME « v6»)
                                          (App Opapp [Var (Long «Word8Array» (Short «length»)); Var (Short «surplus»)])
                                          (Let (SOME « v7»)
                                             (App Opapp [App Opapp [Var (Short «-»); Var (Short « v6»)]; Lit (IntLit 4)])
                                             (Let (SOME « v8»)
                                                (App Opapp
                                                   [App Opapp [Var (Short «<»); Var (Short « v7»)]; Var (Short «len»)])
                                                (If (Var (Short « v8»))
                                                   (Let NONE
                                                      (App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [App Opapp [Var (Short «input_aux»); Var (Short «is»)];
                                                                Var (Short «buff»)]; Var (Short «off»)];
                                                          Var (Short «nBuffered»)])
                                                      (Let (SOME « v10»)
                                                         (App Opapp
                                                            [App Opapp [Var (Short «-»); Var (Short «len»)];
                                                             Var (Short «nBuffered»)])
                                                         (Let (SOME « v9»)
                                                            (App Opapp
                                                               [App Opapp [Var (Short «+»); Var (Short «off»)];
                                                                Var (Short «nBuffered»)])
                                                            (Let (SOME « v11»)
                                                               (App Opapp
                                                                  [App Opapp
                                                                     [App Opapp
                                                                        [App Opapp
                                                                           [Var (Short «raw_input»); Var (Short «fd»)];
                                                                         Var (Short «buff»)]; Var (Short « v9»)];
                                                                   Var (Short « v10»)])
                                                               (App Opapp
                                                                  [App Opapp [Var (Short «+»); Var (Short « v11»)];
                                                                   Var (Short «nBuffered»)])))))
                                                   (Let (SOME « v12»)
                                                      (App Opapp
                                                         [App Opapp [Var (Short «>»); Var (Short «len»)];
                                                          Var (Short «nBuffered»)])
                                                      (If (Var (Short « v12»))
                                                         (Let NONE
                                                            (App Opapp
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [App Opapp
                                                                        [Var (Short «input_aux»); Var (Short «is»)];
                                                                      Var (Short «buff»)]; Var (Short «off»)];
                                                                Var (Short «nBuffered»)])
                                                            (Let (SOME « v13»)
                                                               (App Opapp
                                                                  [Var (Long «Word8Array» (Short «length»));
                                                                   Var (Short «surplus»)])
                                                               (Let (SOME « v14»)
                                                                  (App Opapp
                                                                     [App Opapp [Var (Short «-»); Var (Short « v13»)];
                                                                      Lit (IntLit 4)])
                                                                  (Let (SOME « v15»)
                                                                     (App Opapp
                                                                        [App Opapp
                                                                           [App Opapp
                                                                              [App Opapp
                                                                                 [Var (Short «raw_input»);
                                                                                  Var (Short «fd»)];
                                                                               Var (Short «surplus»)]; Lit (IntLit 4)];
                                                                         Var (Short « v14»)])
                                                                     (Let (SOME « v16»)
                                                                        (App Opapp
                                                                           [App Opapp [Var (Short «+»); Lit (IntLit 4)];
                                                                            Var (Short « v15»)])
                                                                        (Let NONE
                                                                           (App Opapp
                                                                              [App Opapp
                                                                                 [Var (Short «:=»); Var (Short «wref»)];
                                                                               Var (Short « v16»)])
                                                                           (Let NONE
                                                                              (App Opapp
                                                                                 [App Opapp
                                                                                    [Var (Short «:=»);
                                                                                     Var (Short «rref»)];
                                                                                  Lit (IntLit 4)])
                                                                              (Let (SOME « v20»)
                                                                                 (App Opapp
                                                                                    [App Opapp
                                                                                       [Var (Short «-»);
                                                                                        Var (Short «len»)];
                                                                                     Var (Short «nBuffered»)])
                                                                                 (Let (SOME « v18»)
                                                                                    (App Opapp
                                                                                       [Var (Short «!»);
                                                                                        Var (Short «wref»)])
                                                                                    (Let (SOME « v19»)
                                                                                       (App Opapp
                                                                                          [App Opapp
                                                                                             [Var (Short «-»);
                                                                                              Var (Short « v18»)];
                                                                                           Lit (IntLit 4)])
                                                                                       (Let (SOME « v21»)
                                                                                          (App Opapp
                                                                                             [App Opapp
                                                                                                [Var (Short «min»);
                                                                                                 Var (Short « v19»)];
                                                                                              Var (Short « v20»)])
                                                                                          (Let (SOME « v17»)
                                                                                             (App Opapp
                                                                                                [App Opapp
                                                                                                   [Var (Short «+»);
                                                                                                    Var (Short «off»)];
                                                                                                 Var (Short «nBuffered»)])
                                                                                             (Let (SOME « v22»)
                                                                                                (App Opapp
                                                                                                   [App Opapp
                                                                                                      [App Opapp
                                                                                                         [App Opapp
                                                                                                            [Var
                                                                                                               (Short
                                                                                                                  «input_aux»);
                                                                                                             Var
                                                                                                               (Short
                                                                                                                  «is»)];
                                                                                                          Var
                                                                                                            (Short
                                                                                                               «buff»)];
                                                                                                       Var
                                                                                                         (Short « v17»)];
                                                                                                    Var (Short « v21»)])
                                                                                                (App Opapp
                                                                                                   [App Opapp
                                                                                                      [Var (Short «+»);
                                                                                                       Var
                                                                                                         (Short « v22»)];
                                                                                                    Var
                                                                                                      (Short «nBuffered»)]))))))))))))))
                                                         (App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [App Opapp [Var (Short «input_aux»); Var (Short «is»)];
                                                                   Var (Short «buff»)]; Var (Short «off»)];
                                                             Var (Short «len»)]))))))))))))))]))))] «input» -/
def TextIO_input_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))) [((mlit "input"), (mlit "is"), ast.Fun (mlit "buff") (ast.Fun (mlit "off") (ast.Fun (mlit "len") (ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.Let (some (mlit "nBuffered")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "len"))], ast.Var (Short (mlit "off"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "length"))), ast.Var (Short (mlit "buff"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit " v2"))], ast.Var (Short (mlit " v3"))]) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v5")) (ast.Con (some (Short (mlit "IllegalArgument"))) []) (ast.Raise (ast.Var (Short (mlit " v5"))))) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "length"))), ast.Var (Short (mlit "surplus"))]) (ast.Let (some (mlit " v7")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v6"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v8")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<")), ast.Var (Short (mlit " v7"))], ast.Var (Short (mlit "len"))]) (ast.If (ast.Var (Short (mlit " v8"))) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "input_aux")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "buff"))], ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "nBuffered"))]) (ast.Let (some (mlit " v10")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "len"))], ast.Var (Short (mlit "nBuffered"))]) (ast.Let (some (mlit " v9")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "nBuffered"))]) (ast.Let (some (mlit " v11")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "raw_input")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "buff"))], ast.Var (Short (mlit " v9"))], ast.Var (Short (mlit " v10"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v11"))], ast.Var (Short (mlit "nBuffered"))]))))) (ast.Let (some (mlit " v12")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ">")), ast.Var (Short (mlit "len"))], ast.Var (Short (mlit "nBuffered"))]) (ast.If (ast.Var (Short (mlit " v12"))) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "input_aux")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "buff"))], ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "nBuffered"))]) (ast.Let (some (mlit " v13")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "length"))), ast.Var (Short (mlit "surplus"))]) (ast.Let (some (mlit " v14")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v13"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v15")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "raw_input")), ast.Var (Short (mlit "fd"))], ast.Var (Short (mlit "surplus"))], ast.Lit (ast.IntLit 4)], ast.Var (Short (mlit " v14"))]) (ast.Let (some (mlit " v16")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Lit (ast.IntLit 4)], ast.Var (Short (mlit " v15"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "wref"))], ast.Var (Short (mlit " v16"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "rref"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v20")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "len"))], ast.Var (Short (mlit "nBuffered"))]) (ast.Let (some (mlit " v18")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.Let (some (mlit " v19")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v18"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v21")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "min")), ast.Var (Short (mlit " v19"))], ast.Var (Short (mlit " v20"))]) (ast.Let (some (mlit " v17")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "nBuffered"))]) (ast.Let (some (mlit " v22")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "input_aux")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "buff"))], ast.Var (Short (mlit " v17"))], ast.Var (Short (mlit " v21"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit " v22"))], ast.Var (Short (mlit "nBuffered"))])))))))))))))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "input_aux")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "buff"))], ast.Var (Short (mlit "off"))], ast.Var (Short (mlit "len"))]))))))))))))))]))))] (mlit "input")
/- HOL4: TextIOProg_env_34 = write «input» TextIO_input_v empty_env -/
def TextIOProg_env_34 : sem_env v :=
  write (mlit "input") TextIO_input_v empty_env
/- HOL4: TextIO_read_into_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_34
          (merge_env TextIOProg_env_33
             (merge_env TextIOProg_env_32
                (merge_env TextIOProg_env_27
                   (merge_env TextIOProg_env_24
                      (merge_env TextIOProg_env_16
                         (merge_env TextIOProg_env_10
                            (merge_env TextIOProg_env_8
                               (merge_env TextIOProg_env_7
                                  (merge_env TextIOProg_env_3
                                     (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))
    [(«read_into»,«fd»,
      Fun «buff»
        (Fun «n»
           (Let (SOME «a»)
              (App Opapp
                 [App Opapp [App Opapp [Var (Long «Marshalling» (Short «n2w2»)); Var (Short «n»)]; Var (Short «buff»)];
                  Lit (IntLit 0)])
              (Let NONE (App (FFI «read») [Var (Short «fd»); Var (Short «buff»)])
                 (Let (SOME « v0»)
                    (App Opapp [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «buff»)]; Lit (IntLit 0)])
                    (Let (SOME « v1») (App Opapp [Var (Long «Word8» (Short «toInt»)); Var (Short « v0»)])
                       (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «<>»); Var (Short « v1»)]; Lit (IntLit 1)])
                          (If (Var (Short « v2»))
                             (App Opapp
                                [App Opapp [Var (Long «Marshalling» (Short «w22n»)); Var (Short «buff»)];
                                 Lit (IntLit 1)])
                             (Let (SOME « v3») (Con (SOME (Short «InvalidFD»)) []) (Raise (Var (Short « v3»))))))))))))]
    «read_into» -/
def TextIO_read_into_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))) [((mlit "read_into"), (mlit "fd"), ast.Fun (mlit "buff") (ast.Fun (mlit "n") (ast.Let (some (mlit "a")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "n2w2"))), ast.Var (Short (mlit "n"))], ast.Var (Short (mlit "buff"))], ast.Lit (ast.IntLit 0)]) (ast.Let none (ast.App (ast.FFI (mlit "read")) [ast.Var (Short (mlit "fd")), ast.Var (Short (mlit "buff"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "buff"))], ast.Lit (ast.IntLit 0)]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "toInt"))), ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "<>")), ast.Var (Short (mlit " v1"))], ast.Lit (ast.IntLit 1)]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Marshalling") (Short (mlit "w22n"))), ast.Var (Short (mlit "buff"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v3")) (ast.Con (some (Short (mlit "InvalidFD"))) []) (ast.Raise (ast.Var (Short (mlit " v3")))))))))))))] (mlit "read_into")
/- HOL4: TextIOProg_env_35 = write «read_into» TextIO_read_into_v empty_env -/
def TextIOProg_env_35 : sem_env v :=
  write (mlit "read_into") TextIO_read_into_v empty_env
/- HOL4: TextIO_refillBuffer_with_read_v =
  Recclosure
    (merge_env TextIOProg_env_35
       (merge_env TextIOProg_env_34
          (merge_env TextIOProg_env_33
             (merge_env TextIOProg_env_32
                (merge_env TextIOProg_env_27
                   (merge_env TextIOProg_env_24
                      (merge_env TextIOProg_env_16
                         (merge_env TextIOProg_env_10
                            (merge_env TextIOProg_env_8
                               (merge_env TextIOProg_env_7
                                  (merge_env TextIOProg_env_3
                                     (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))
    [(«refillBuffer_with_read»,«is»,
      Mat (Var (Short «is»))
        [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
          Let (SOME « v1») (App Opapp [Var (Long «Word8Array» (Short «length»)); Var (Short «surplus»)])
            (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «-»); Var (Short « v1»)]; Lit (IntLit 4)])
               (Let (SOME « v0») (App Opapp [Var (Short «get_in»); Var (Short «fd»)])
                  (Let (SOME « v3»)
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «read_into»); Var (Short « v0»)]; Var (Short «surplus»)];
                         Var (Short « v2»)])
                     (Let (SOME « v4») (App Opapp [App Opapp [Var (Short «+»); Lit (IntLit 4)]; Var (Short « v3»)])
                        (Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «wref»)]; Var (Short « v4»)])
                           (Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «rref»)]; Lit (IntLit 4)])
                              (Let (SOME « v5») (App Opapp [Var (Short «!»); Var (Short «wref»)])
                                 (App Opapp [App Opapp [Var (Short «-»); Var (Short « v5»)]; Lit (IntLit 4)])))))))))])]
    «refillBuffer_with_read» -/
def TextIO_refillBuffer_with_read_v : v :=
  Recclosure (merge_env TextIOProg_env_35 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))) [((mlit "refillBuffer_with_read"), (mlit "is"), ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "length"))), ast.Var (Short (mlit "surplus"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v1"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "get_in")), ast.Var (Short (mlit "fd"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "read_into")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit "surplus"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Lit (ast.IntLit 4)], ast.Var (Short (mlit " v3"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "wref"))], ast.Var (Short (mlit " v4"))]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "rref"))], ast.Lit (ast.IntLit 4)]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v5"))], ast.Lit (ast.IntLit 4)])))))))))])] (mlit "refillBuffer_with_read")
/- HOL4: TextIOProg_env_36 = write «refillBuffer_with_read» TextIO_refillBuffer_with_read_v TextIOProg_env_35 -/
def TextIOProg_env_36 : sem_env v :=
  write (mlit "refillBuffer_with_read") TextIO_refillBuffer_with_read_v TextIOProg_env_35
/- HOL4: TextIO_peekChar_aux_v =
  Recclosure
    (merge_env TextIOProg_env_36
       (merge_env TextIOProg_env_34
          (merge_env TextIOProg_env_33
             (merge_env TextIOProg_env_32
                (merge_env TextIOProg_env_27
                   (merge_env TextIOProg_env_24
                      (merge_env TextIOProg_env_16
                         (merge_env TextIOProg_env_10
                            (merge_env TextIOProg_env_8
                               (merge_env TextIOProg_env_7
                                  (merge_env TextIOProg_env_3
                                     (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))
    [(«peekChar_aux»,«is»,
      Mat (Var (Short «is»))
        [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
          Let (SOME « v1») (App Opapp [Var (Short «!»); Var (Short «rref»)])
            (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «wref»)])
               (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v0»)]; Var (Short « v1»)])
                  (If (Var (Short « v2»)) (Con (SOME (Short «None»)) [])
                     (Let (SOME «readat») (App Opapp [Var (Short «!»); Var (Short «rref»)])
                        (Let (SOME « v3»)
                           (App Opapp
                              [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «surplus»)];
                               Var (Short «readat»)])
                           (Let (SOME « v4») (App Opapp [Var (Long «Char» (Short «fromByte»)); Var (Short « v3»)])
                              (App Opapp [Var (Long «Char» (Short «some»)); Var (Short « v4»)]))))))))])] «peekChar_aux» -/
def TextIO_peekChar_aux_v : v :=
  Recclosure (merge_env TextIOProg_env_36 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))) [((mlit "peekChar_aux"), (mlit "is"), ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit "readat")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "surplus"))], ast.Var (Short (mlit "readat"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "fromByte"))), ast.Var (Short (mlit " v3"))]) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "some"))), ast.Var (Short (mlit " v4"))]))))))))])] (mlit "peekChar_aux")
/- HOL4: TextIOProg_env_37 = write «peekChar_aux» TextIO_peekChar_aux_v TextIOProg_env_36 -/
def TextIOProg_env_37 : sem_env v :=
  write (mlit "peekChar_aux") TextIO_peekChar_aux_v TextIOProg_env_36
/- HOL4: TextIO_input1_aux_v =
  Recclosure
    (merge_env TextIOProg_env_37
       (merge_env TextIOProg_env_34
          (merge_env TextIOProg_env_33
             (merge_env TextIOProg_env_32
                (merge_env TextIOProg_env_27
                   (merge_env TextIOProg_env_24
                      (merge_env TextIOProg_env_16
                         (merge_env TextIOProg_env_10
                            (merge_env TextIOProg_env_8
                               (merge_env TextIOProg_env_7
                                  (merge_env TextIOProg_env_3
                                     (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))
    [(«input1_aux»,«is»,
      Mat (Var (Short «is»))
        [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
          Let (SOME «readat») (App Opapp [Var (Short «!»); Var (Short «rref»)])
            (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «wref»)])
               (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v0»)]; Var (Short «readat»)])
                  (If (Var (Short « v1»)) (Con (SOME (Short «None»)) [])
                     (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «+»); Var (Short «readat»)]; Lit (IntLit 1)])
                        (Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «rref»)]; Var (Short « v2»)])
                           (Let (SOME « v3»)
                              (App Opapp
                                 [App Opapp [Var (Long «Word8Array» (Short «sub»)); Var (Short «surplus»)];
                                  Var (Short «readat»)])
                              (Let (SOME « v4») (App Opapp [Var (Long «Char» (Short «fromByte»)); Var (Short « v3»)])
                                 (App Opapp [Var (Long «Char» (Short «some»)); Var (Short « v4»)])))))))))])]
    «input1_aux» -/
def TextIO_input1_aux_v : v :=
  Recclosure (merge_env TextIOProg_env_37 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))) [((mlit "input1_aux"), (mlit "is"), ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit "readat")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit "readat"))]) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "readat"))], ast.Lit (ast.IntLit 1)]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "rref"))], ast.Var (Short (mlit " v2"))]) (ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "sub"))), ast.Var (Short (mlit "surplus"))], ast.Var (Short (mlit "readat"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "fromByte"))), ast.Var (Short (mlit " v3"))]) (ast.App ast.Opapp [ast.Var (Long (mlit "Char") (Short (mlit "some"))), ast.Var (Short (mlit " v4"))])))))))))])] (mlit "input1_aux")
/- HOL4: TextIOProg_env_38 = write «input1_aux» TextIO_input1_aux_v TextIOProg_env_37 -/
def TextIOProg_env_38 : sem_env v :=
  write (mlit "input1_aux") TextIO_input1_aux_v TextIOProg_env_37
/- HOL4: TextIO_peekChar_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_38
          (merge_env TextIOProg_env_34
             (merge_env TextIOProg_env_33
                (merge_env TextIOProg_env_32
                   (merge_env TextIOProg_env_27
                      (merge_env TextIOProg_env_24
                         (merge_env TextIOProg_env_16
                            (merge_env TextIOProg_env_10
                               (merge_env TextIOProg_env_8
                                  (merge_env TextIOProg_env_7
                                     (merge_env TextIOProg_env_3
                                        (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))
    [(«peekChar»,«is»,
      Mat (Var (Short «is»))
        [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
          Let (SOME « v1») (App Opapp [Var (Short «!»); Var (Short «rref»)])
            (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «wref»)])
               (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v0»)]; Var (Short « v1»)])
                  (If (Var (Short « v2»))
                     (Let NONE (App Opapp [Var (Short «refillBuffer_with_read»); Var (Short «is»)])
                        (App Opapp [Var (Short «peekChar_aux»); Var (Short «is»)]))
                     (App Opapp [Var (Short «peekChar_aux»); Var (Short «is»)])))))])] «peekChar» -/
def TextIO_peekChar_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))) [((mlit "peekChar"), (mlit "is"), ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "refillBuffer_with_read")), ast.Var (Short (mlit "is"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "peekChar_aux")), ast.Var (Short (mlit "is"))])) (ast.App ast.Opapp [ast.Var (Short (mlit "peekChar_aux")), ast.Var (Short (mlit "is"))])))))])] (mlit "peekChar")
/- HOL4: TextIOProg_env_39 = write «peekChar» TextIO_peekChar_v empty_env -/
def TextIOProg_env_39 : sem_env v :=
  write (mlit "peekChar") TextIO_peekChar_v empty_env
/- HOL4: TextIO_input1_v =
  Recclosure
    (merge_env TextIOProg_env_39
       (merge_env TextIOProg_env_38
          (merge_env TextIOProg_env_34
             (merge_env TextIOProg_env_33
                (merge_env TextIOProg_env_32
                   (merge_env TextIOProg_env_27
                      (merge_env TextIOProg_env_24
                         (merge_env TextIOProg_env_16
                            (merge_env TextIOProg_env_10
                               (merge_env TextIOProg_env_8
                                  (merge_env TextIOProg_env_7
                                     (merge_env TextIOProg_env_3
                                        (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))
    [(«input1»,«is»,
      Mat (Var (Short «is»))
        [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
          Let (SOME « v1») (App Opapp [Var (Short «!»); Var (Short «rref»)])
            (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «wref»)])
               (Let (SOME « v2») (App Opapp [App Opapp [Var (Short «=»); Var (Short « v0»)]; Var (Short « v1»)])
                  (If (Var (Short « v2»))
                     (Let NONE (App Opapp [Var (Short «refillBuffer_with_read»); Var (Short «is»)])
                        (App Opapp [Var (Short «input1_aux»); Var (Short «is»)]))
                     (App Opapp [Var (Short «input1_aux»); Var (Short «is»)])))))])] «input1» -/
def TextIO_input1_v : v :=
  Recclosure (merge_env TextIOProg_env_39 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))) [((mlit "input1"), (mlit "is"), ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))]) (ast.If (ast.Var (Short (mlit " v2"))) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "refillBuffer_with_read")), ast.Var (Short (mlit "is"))]) (ast.App ast.Opapp [ast.Var (Short (mlit "input1_aux")), ast.Var (Short (mlit "is"))])) (ast.App ast.Opapp [ast.Var (Short (mlit "input1_aux")), ast.Var (Short (mlit "is"))])))))])] (mlit "input1")
/- HOL4: TextIOProg_env_40 = write «input1» TextIO_input1_v TextIOProg_env_39 -/
def TextIOProg_env_40 : sem_env v :=
  write (mlit "input1") TextIO_input1_v TextIOProg_env_39
/- HOL4: TextIO_find_surplus_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_40
          (merge_env TextIOProg_env_38
             (merge_env TextIOProg_env_34
                (merge_env TextIOProg_env_33
                   (merge_env TextIOProg_env_32
                      (merge_env TextIOProg_env_27
                         (merge_env TextIOProg_env_24
                            (merge_env TextIOProg_env_16
                               (merge_env TextIOProg_env_10
                                  (merge_env TextIOProg_env_8
                                     (merge_env TextIOProg_env_7
                                        (merge_env TextIOProg_env_3
                                           (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))
    [(«find_surplus»,«c»,
      Fun «surplus»
        (Fun «readat»
           (Fun «writeat»
              (Let (SOME « v0») (App Opapp [Var (Long «Word8» (Short «fromChar»)); Var (Short «c»)])
                 (Let (SOME «i»)
                    (App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp [Var (Long «Word8Array» (Short «scanEq»)); Var (Short «readat»)];
                              Var (Short «writeat»)]; Var (Short « v0»)]; Var (Short «surplus»)])
                    (Let (SOME « v1») (App Opapp [App Opapp [Var (Short «=»); Var (Short «i»)]; Var (Short «writeat»)])
                       (If (Var (Short « v1»)) (Con (SOME (Short «None»)) [])
                          (Con (SOME (Short «Some»)) [Var (Short «i»)]))))))))] «find_surplus» -/
def TextIO_find_surplus_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))) [((mlit "find_surplus"), (mlit "c"), ast.Fun (mlit "surplus") (ast.Fun (mlit "readat") (ast.Fun (mlit "writeat") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Long (mlit "Word8") (Short (mlit "fromChar"))), ast.Var (Short (mlit "c"))]) (ast.Let (some (mlit "i")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "scanEq"))), ast.Var (Short (mlit "readat"))], ast.Var (Short (mlit "writeat"))], ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit "surplus"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit "i"))], ast.Var (Short (mlit "writeat"))]) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "i"))]))))))))] (mlit "find_surplus")
/- HOL4: TextIOProg_env_41 = write «find_surplus» TextIO_find_surplus_v empty_env -/
def TextIOProg_env_41 : sem_env v :=
  write (mlit "find_surplus") TextIO_find_surplus_v empty_env
/- HOL4: TextIO_inputUntil_1_v =
  Recclosure
    (merge_env TextIOProg_env_41
       (merge_env TextIOProg_env_40
          (merge_env TextIOProg_env_38
             (merge_env TextIOProg_env_34
                (merge_env TextIOProg_env_33
                   (merge_env TextIOProg_env_32
                      (merge_env TextIOProg_env_27
                         (merge_env TextIOProg_env_24
                            (merge_env TextIOProg_env_16
                               (merge_env TextIOProg_env_10
                                  (merge_env TextIOProg_env_8
                                     (merge_env TextIOProg_env_7
                                        (merge_env TextIOProg_env_3
                                           (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))
    [(«inputUntil_1»,«is»,
      Fun «chr»
        (Mat (Var (Short «is»))
           [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
             Let (SOME «readat») (App Opapp [Var (Short «!»); Var (Short «rref»)])
               (Let (SOME «writeat») (App Opapp [Var (Short «!»); Var (Short «wref»)])
                  (Let (SOME « v0»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «find_surplus»); Var (Short «chr»)]; Var (Short «surplus»)];
                            Var (Short «readat»)]; Var (Short «writeat»)])
                     (Mat (Var (Short « v0»))
                        [(Pcon (SOME (Short «None»)) [],
                          Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «rref»)]; Var (Short «writeat»)])
                            (Let (SOME « v1»)
                               (App Opapp [App Opapp [Var (Short «-»); Var (Short «writeat»)]; Var (Short «readat»)])
                               (Let (SOME « v2»)
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «surplus»)];
                                         Var (Short «readat»)]; Var (Short « v1»)])
                                  (Con (SOME (Short «Inl»)) [Var (Short « v2»)]))));
                         (Pcon (SOME (Short «Some»)) [Pvar «i»],
                          Let (SOME « v3») (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Lit (IntLit 1)])
                            (Let NONE (App Opapp [App Opapp [Var (Short «:=»); Var (Short «rref»)]; Var (Short « v3»)])
                               (Let (SOME « v4»)
                                  (App Opapp [App Opapp [Var (Short «+»); Var (Short «i»)]; Lit (IntLit 1)])
                                  (Let (SOME « v5»)
                                     (App Opapp [App Opapp [Var (Short «-»); Var (Short « v4»)]; Var (Short «readat»)])
                                     (Let (SOME « v6»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Long «Word8Array» (Short «substring»)); Var (Short «surplus»)];
                                               Var (Short «readat»)]; Var (Short « v5»)])
                                        (Con (SOME (Short «Inr»)) [Var (Short « v6»)]))))))]))))]))] «inputUntil_1» -/
def TextIO_inputUntil_1_v : v :=
  Recclosure (merge_env TextIOProg_env_41 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))) [((mlit "inputUntil_1"), (mlit "is"), ast.Fun (mlit "chr") (ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit "readat")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit "writeat")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "find_surplus")), ast.Var (Short (mlit "chr"))], ast.Var (Short (mlit "surplus"))], ast.Var (Short (mlit "readat"))], ast.Var (Short (mlit "writeat"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "rref"))], ast.Var (Short (mlit "writeat"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "writeat"))], ast.Var (Short (mlit "readat"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "surplus"))], ast.Var (Short (mlit "readat"))], ast.Var (Short (mlit " v1"))]) (ast.Con (some (Short (mlit "Inl"))) [ast.Var (Short (mlit " v2"))])))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "i")], ast.Let (some (mlit " v3")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.Let none (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "rref"))], ast.Var (Short (mlit " v3"))]) (ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "+")), ast.Var (Short (mlit "i"))], ast.Lit (ast.IntLit 1)]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit " v4"))], ast.Var (Short (mlit "readat"))]) (ast.Let (some (mlit " v6")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "surplus"))], ast.Var (Short (mlit "readat"))], ast.Var (Short (mlit " v5"))]) (ast.Con (some (Short (mlit "Inr"))) [ast.Var (Short (mlit " v6"))]))))))]))))]))] (mlit "inputUntil_1")
/- HOL4: TextIOProg_env_42 = write «inputUntil_1» TextIO_inputUntil_1_v TextIOProg_env_41 -/
def TextIOProg_env_42 : sem_env v :=
  write (mlit "inputUntil_1") TextIO_inputUntil_1_v TextIOProg_env_41
/- HOL4: TextIO_refillBuffer_with_read_guard_v =
  Recclosure
    (merge_env TextIOProg_env_42
       (merge_env TextIOProg_env_40
          (merge_env TextIOProg_env_38
             (merge_env TextIOProg_env_34
                (merge_env TextIOProg_env_33
                   (merge_env TextIOProg_env_32
                      (merge_env TextIOProg_env_27
                         (merge_env TextIOProg_env_24
                            (merge_env TextIOProg_env_16
                               (merge_env TextIOProg_env_10
                                  (merge_env TextIOProg_env_8
                                     (merge_env TextIOProg_env_7
                                        (merge_env TextIOProg_env_3
                                           (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))
    [(«refillBuffer_with_read_guard»,«is»,
      Let NONE (App Opapp [Var (Short «refillBuffer_with_read»); Var (Short «is»)])
        (Mat (Var (Short «is»))
           [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
             Let (SOME « v1») (App Opapp [Var (Short «!»); Var (Short «rref»)])
               (Let (SOME « v0») (App Opapp [Var (Short «!»); Var (Short «wref»)])
                  (App Opapp [App Opapp [Var (Short «=»); Var (Short « v0»)]; Var (Short « v1»)])))]))]
    «refillBuffer_with_read_guard» -/
def TextIO_refillBuffer_with_read_guard_v : v :=
  Recclosure (merge_env TextIOProg_env_42 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))) [((mlit "refillBuffer_with_read_guard"), (mlit "is"), ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "refillBuffer_with_read")), ast.Var (Short (mlit "is"))]) (ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v0"))], ast.Var (Short (mlit " v1"))])))]))] (mlit "refillBuffer_with_read_guard")
/- HOL4: TextIOProg_env_43 = write «refillBuffer_with_read_guard» TextIO_refillBuffer_with_read_guard_v TextIOProg_env_42 -/
def TextIOProg_env_43 : sem_env v :=
  write (mlit "refillBuffer_with_read_guard") TextIO_refillBuffer_with_read_guard_v TextIOProg_env_42
/- HOL4: TextIO_inputUntil_2_v =
  Recclosure
    (merge_env TextIOProg_env_43
       (merge_env TextIOProg_env_40
          (merge_env TextIOProg_env_38
             (merge_env TextIOProg_env_34
                (merge_env TextIOProg_env_33
                   (merge_env TextIOProg_env_32
                      (merge_env TextIOProg_env_27
                         (merge_env TextIOProg_env_24
                            (merge_env TextIOProg_env_16
                               (merge_env TextIOProg_env_10
                                  (merge_env TextIOProg_env_8
                                     (merge_env TextIOProg_env_7
                                        (merge_env TextIOProg_env_3
                                           (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))
    [(«inputUntil_2»,«is»,
      Fun «chr»
        (Fun «acc»
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «inputUntil_1»); Var (Short «is»)]; Var (Short «chr»)])
              (Mat (Var (Short « v0»))
                 [(Pcon (SOME (Short «Inr»)) [Pvar «s»],
                   Let (SOME « v3»)
                     (Mat (Var (Short «acc»))
                        [(Pcon (SOME (Short «[]»)) [],Var (Short «s»));
                         (Pany,
                          Let (SOME « v1») (Con (SOME (Short «::»)) [Var (Short «s»); Var (Short «acc»)])
                            (Let (SOME « v2») (App Opapp [Var (Long «List» (Short «rev»)); Var (Short « v1»)])
                               (App Opapp [Var (Long «String» (Short «concat»)); Var (Short « v2»)])))])
                     (Con (SOME (Short «Some»)) [Var (Short « v3»)]));
                  (Pcon (SOME (Short «Inl»)) [Pvar «s»],
                   Let (SOME « v4») (App Opapp [Var (Short «refillBuffer_with_read_guard»); Var (Short «is»)])
                     (If (Var (Short « v4»))
                        (Let (SOME « v6») (Con (SOME (Short «::»)) [Var (Short «s»); Var (Short «acc»)])
                           (Let (SOME « v5») (App Opapp [Var (Long «String» (Short «str»)); Var (Short «chr»)])
                              (Let (SOME « v7») (Con (SOME (Short «::»)) [Var (Short « v5»); Var (Short « v6»)])
                                 (Let (SOME « v8») (App Opapp [Var (Long «List» (Short «rev»)); Var (Short « v7»)])
                                    (Let (SOME «res»)
                                       (App Opapp [Var (Long «String» (Short «concat»)); Var (Short « v8»)])
                                       (Let (SOME « v9»)
                                          (App Opapp [Var (Long «String» (Short «size»)); Var (Short «res»)])
                                          (Let (SOME « v10»)
                                             (App Opapp [App Opapp [Var (Short «=»); Var (Short « v9»)]; Lit (IntLit 1)])
                                             (If (Var (Short « v10»)) (Con (SOME (Short «None»)) [])
                                                (Con (SOME (Short «Some»)) [Var (Short «res»)])))))))))
                        (Let (SOME « v11») (Con (SOME (Short «::»)) [Var (Short «s»); Var (Short «acc»)])
                           (App Opapp
                              [App Opapp [App Opapp [Var (Short «inputUntil_2»); Var (Short «is»)]; Var (Short «chr»)];
                               Var (Short « v11»)]))))]))))] «inputUntil_2» -/
def TextIO_inputUntil_2_v : v :=
  Recclosure (merge_env TextIOProg_env_43 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))) [((mlit "inputUntil_2"), (mlit "is"), ast.Fun (mlit "chr") (ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputUntil_1")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "chr"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "Inr"))) [ast.Pvar (mlit "s")], ast.Let (some (mlit " v3")) (ast.Mat (ast.Var (Short (mlit "acc"))) [(ast.Pcon (some (Short (mlit "[]"))) [], ast.Var (Short (mlit "s"))), (ast.Pany, ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "s")), ast.Var (Short (mlit "acc"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit " v1"))]) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "concat"))), ast.Var (Short (mlit " v2"))])))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v3"))])), (ast.Pcon (some (Short (mlit "Inl"))) [ast.Pvar (mlit "s")], ast.Let (some (mlit " v4")) (ast.App ast.Opapp [ast.Var (Short (mlit "refillBuffer_with_read_guard")), ast.Var (Short (mlit "is"))]) (ast.If (ast.Var (Short (mlit " v4"))) (ast.Let (some (mlit " v6")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "s")), ast.Var (Short (mlit "acc"))]) (ast.Let (some (mlit " v5")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "str"))), ast.Var (Short (mlit "chr"))]) (ast.Let (some (mlit " v7")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v5")), ast.Var (Short (mlit " v6"))]) (ast.Let (some (mlit " v8")) (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit " v7"))]) (ast.Let (some (mlit "res")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "concat"))), ast.Var (Short (mlit " v8"))]) (ast.Let (some (mlit " v9")) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "size"))), ast.Var (Short (mlit "res"))]) (ast.Let (some (mlit " v10")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "=")), ast.Var (Short (mlit " v9"))], ast.Lit (ast.IntLit 1)]) (ast.If (ast.Var (Short (mlit " v10"))) (ast.Con (some (Short (mlit "None"))) []) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "res"))]))))))))) (ast.Let (some (mlit " v11")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "s")), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputUntil_2")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "chr"))], ast.Var (Short (mlit " v11"))]))))]))))] (mlit "inputUntil_2")
/- HOL4: TextIOProg_env_44 = write «inputUntil_2» TextIO_inputUntil_2_v TextIOProg_env_43 -/
def TextIOProg_env_44 : sem_env v :=
  write (mlit "inputUntil_2") TextIO_inputUntil_2_v TextIOProg_env_43
/- HOL4: TextIO_inputLineWith_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_44
          (merge_env TextIOProg_env_40
             (merge_env TextIOProg_env_38
                (merge_env TextIOProg_env_34
                   (merge_env TextIOProg_env_33
                      (merge_env TextIOProg_env_32
                         (merge_env TextIOProg_env_27
                            (merge_env TextIOProg_env_24
                               (merge_env TextIOProg_env_16
                                  (merge_env TextIOProg_env_10
                                     (merge_env TextIOProg_env_8
                                        (merge_env TextIOProg_env_7
                                           (merge_env TextIOProg_env_3
                                              (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))
    [(«inputLineWith»,«c0»,
      Fun «is»
        (Let (SOME « v0») (Con (SOME (Short «[]»)) [])
           (App Opapp
              [App Opapp [App Opapp [Var (Short «inputUntil_2»); Var (Short «is»)]; Var (Short «c0»)];
               Var (Short « v0»)])))] «inputLineWith» -/
def TextIO_inputLineWith_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))) [((mlit "inputLineWith"), (mlit "c0"), ast.Fun (mlit "is") (ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "[]"))) []) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputUntil_2")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit " v0"))])))] (mlit "inputLineWith")
/- HOL4: TextIOProg_env_45 = write «inputLineWith» TextIO_inputLineWith_v empty_env -/
def TextIOProg_env_45 : sem_env v :=
  write (mlit "inputLineWith") TextIO_inputLineWith_v empty_env
/- HOL4: TextIO_inputLine_v =
  Recclosure
    (merge_env TextIOProg_env_45
       (merge_env TextIOProg_env_44
          (merge_env TextIOProg_env_40
             (merge_env TextIOProg_env_38
                (merge_env TextIOProg_env_34
                   (merge_env TextIOProg_env_33
                      (merge_env TextIOProg_env_32
                         (merge_env TextIOProg_env_27
                            (merge_env TextIOProg_env_24
                               (merge_env TextIOProg_env_16
                                  (merge_env TextIOProg_env_10
                                     (merge_env TextIOProg_env_8
                                        (merge_env TextIOProg_env_7
                                           (merge_env TextIOProg_env_3
                                              (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))
    [(«inputLine»,«is»,App Opapp [App Opapp [Var (Short «inputLineWith»); Lit (Char #"\n")]; Var (Short «is»)])]
    «inputLine» -/
def TextIO_inputLine_v : v :=
  Recclosure (merge_env TextIOProg_env_45 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))) [((mlit "inputLine"), (mlit "is"), ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLineWith")), ast.Lit (ast.Char (CHR 10))], ast.Var (Short (mlit "is"))])] (mlit "inputLine")
/- HOL4: TextIOProg_env_46 = write «inputLine» TextIO_inputLine_v TextIOProg_env_45 -/
def TextIOProg_env_46 : sem_env v :=
  write (mlit "inputLine") TextIO_inputLine_v TextIOProg_env_45
/- HOL4: TextIO_inputLineTokens_v =
  Recclosure
    (merge_env TextIOProg_env_46
       (merge_env TextIOProg_env_44
          (merge_env TextIOProg_env_40
             (merge_env TextIOProg_env_38
                (merge_env TextIOProg_env_34
                   (merge_env TextIOProg_env_33
                      (merge_env TextIOProg_env_32
                         (merge_env TextIOProg_env_27
                            (merge_env TextIOProg_env_24
                               (merge_env TextIOProg_env_16
                                  (merge_env TextIOProg_env_10
                                     (merge_env TextIOProg_env_8
                                        (merge_env TextIOProg_env_7
                                           (merge_env TextIOProg_env_3
                                              (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))
    [(«inputLineTokens»,«c0»,
      Fun «is»
        (Fun «tokP»
           (Fun «mp»
              (Let (SOME « v0»)
                 (App Opapp [App Opapp [Var (Short «inputLineWith»); Var (Short «c0»)]; Var (Short «is»)])
                 (Mat (Var (Short « v0»))
                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Short «Some»)) [Pvar «l»],
                      Let (SOME « v1»)
                        (App Opapp
                           [App Opapp [Var (Long «String» (Short «tokens»)); Var (Short «tokP»)]; Var (Short «l»)])
                        (Let (SOME « v2»)
                           (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «mp»)]; Var (Short « v1»)])
                           (Con (SOME (Short «Some»)) [Var (Short « v2»)])))])))))] «inputLineTokens» -/
def TextIO_inputLineTokens_v : v :=
  Recclosure (merge_env TextIOProg_env_46 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))) [((mlit "inputLineTokens"), (mlit "c0"), ast.Fun (mlit "is") (ast.Fun (mlit "tokP") (ast.Fun (mlit "mp") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLineWith")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "l")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "tokens"))), ast.Var (Short (mlit "tokP"))], ast.Var (Short (mlit "l"))]) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "map"))), ast.Var (Short (mlit "mp"))], ast.Var (Short (mlit " v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v2"))])))])))))] (mlit "inputLineTokens")
/- HOL4: TextIOProg_env_47 = write «inputLineTokens» TextIO_inputLineTokens_v TextIOProg_env_46 -/
def TextIOProg_env_47 : sem_env v :=
  write (mlit "inputLineTokens") TextIO_inputLineTokens_v TextIOProg_env_46
/- HOL4: TextIO_inputLines_aux_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«inputLines_aux»,«c0»,
      Fun «is»
        (Fun «acc»
           (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «inputLineWith»); Var (Short «c0»)]; Var (Short «is»)])
              (Mat (Var (Short « v0»))
                 [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Long «List» (Short «rev»)); Var (Short «acc»)]);
                  (Pcon (SOME (Short «Some»)) [Pvar «l»],
                   Let (SOME « v1») (Con (SOME (Short «::»)) [Var (Short «l»); Var (Short «acc»)])
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «inputLines_aux»); Var (Short «c0»)]; Var (Short «is»)];
                         Var (Short « v1»)]))]))))] «inputLines_aux» -/
def TextIO_inputLines_aux_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "inputLines_aux"), (mlit "c0"), ast.Fun (mlit "is") (ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLineWith")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "acc"))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "l")], ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "l")), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLines_aux")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit " v1"))]))]))))] (mlit "inputLines_aux")
/- HOL4: TextIOProg_env_48 = write «inputLines_aux» TextIO_inputLines_aux_v empty_env -/
def TextIOProg_env_48 : sem_env v :=
  write (mlit "inputLines_aux") TextIO_inputLines_aux_v empty_env
/- HOL4: TextIO_inputAllTokens_aux_v =
  Recclosure
    (merge_env TextIOProg_env_48
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«inputAllTokens_aux»,«c0»,
      Fun «is»
        (Fun «f»
           (Fun «g»
              (Fun «acc»
                 (Let (SOME « v0»)
                    (App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «inputLineTokens»); Var (Short «c0»)]; Var (Short «is»)];
                           Var (Short «f»)]; Var (Short «g»)])
                    (Mat (Var (Short « v0»))
                       [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Long «List» (Short «rev»)); Var (Short «acc»)]);
                        (Pcon (SOME (Short «Some»)) [Pvar «l»],
                         Let (SOME « v1») (Con (SOME (Short «::»)) [Var (Short «l»); Var (Short «acc»)])
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «inputAllTokens_aux»); Var (Short «c0»)];
                                        Var (Short «is»)]; Var (Short «f»)]; Var (Short «g»)]; Var (Short « v1»)]))]))))))]
    «inputAllTokens_aux» -/
def TextIO_inputAllTokens_aux_v : v :=
  Recclosure (merge_env TextIOProg_env_48 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "inputAllTokens_aux"), (mlit "c0"), ast.Fun (mlit "is") (ast.Fun (mlit "f") (ast.Fun (mlit "g") (ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLineTokens")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "g"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "acc"))]), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "l")], ast.Let (some (mlit " v1")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit "l")), ast.Var (Short (mlit "acc"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputAllTokens_aux")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "g"))], ast.Var (Short (mlit " v1"))]))]))))))] (mlit "inputAllTokens_aux")
/- HOL4: TextIOProg_env_49 = write «inputAllTokens_aux» TextIO_inputAllTokens_aux_v TextIOProg_env_48 -/
def TextIOProg_env_49 : sem_env v :=
  write (mlit "inputAllTokens_aux") TextIO_inputAllTokens_aux_v TextIOProg_env_48
/- HOL4: TextIO_consume_rest_v =
  Recclosure
    (merge_env TextIOProg_env_49
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«consume_rest»,«is»,
      Let (SOME « v0») (App Opapp [Var (Short «input1»); Var (Short «is»)])
        (Mat (Var (Short « v0»))
           [(Pcon (SOME (Short «None»)) [],Con NONE []);
            (Pcon (SOME (Short «Some»)) [Pvar «c»],App Opapp [Var (Short «consume_rest»); Var (Short «is»)])]))]
    «consume_rest» -/
def TextIO_consume_rest_v : v :=
  Recclosure (merge_env TextIOProg_env_49 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "consume_rest"), (mlit "is"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "input1")), ast.Var (Short (mlit "is"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con none []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "c")], ast.App ast.Opapp [ast.Var (Short (mlit "consume_rest")), ast.Var (Short (mlit "is"))])]))] (mlit "consume_rest")
/- HOL4: TextIOProg_env_50 = write «consume_rest» TextIO_consume_rest_v TextIOProg_env_49 -/
def TextIOProg_env_50 : sem_env v :=
  write (mlit "consume_rest") TextIO_consume_rest_v TextIOProg_env_49
/- HOL4: TextIO_open_option_v =
  Recclosure
    (merge_env TextIOProg_env_50
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«open_option»,«stdin_or_fname»,
      Mat (Var (Short «stdin_or_fname»))
        [(Pcon (SOME (Short «None»)) [],
          Let (SOME « v0») (Con NONE [])
            (Let (SOME «is») (App Opapp [Var (Short «openStdIn»); Var (Short « v0»)])
               (Let (SOME « v1»)
                  (Fun «»
                     (Mat (Var (Short «»)) [(Pcon NONE [],App Opapp [Var (Short «consume_rest»); Var (Short «is»)])]))
                  (Let (SOME « v2») (Con NONE [Var (Short «is»); Var (Short « v1»)])
                     (Con (SOME (Short «Some»)) [Var (Short « v2»)])))));
         (Pcon (SOME (Short «Some»)) [Pvar «fname»],
          Handle
            (Let (SOME «is») (App Opapp [Var (Short «openIn»); Var (Short «fname»)])
               (Let (SOME « v3»)
                  (Fun «» (Mat (Var (Short «»)) [(Pcon NONE [],App Opapp [Var (Short «closeIn»); Var (Short «is»)])]))
                  (Let (SOME « v4») (Con NONE [Var (Short «is»); Var (Short « v3»)])
                     (Con (SOME (Short «Some»)) [Var (Short « v4»)]))))
            [(Pcon (SOME (Short «BadFileName»)) [],Con (SOME (Short «None»)) [])])])] «open_option» -/
def TextIO_open_option_v : v :=
  Recclosure (merge_env TextIOProg_env_50 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "open_option"), (mlit "stdin_or_fname"), ast.Mat (ast.Var (Short (mlit "stdin_or_fname"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Let (some (mlit " v0")) (ast.Con none []) (ast.Let (some (mlit "is")) (ast.App ast.Opapp [ast.Var (Short (mlit "openStdIn")), ast.Var (Short (mlit " v0"))]) (ast.Let (some (mlit " v1")) (ast.Fun (mlit "") (ast.Mat (ast.Var (Short (mlit ""))) [(ast.Pcon none [], ast.App ast.Opapp [ast.Var (Short (mlit "consume_rest")), ast.Var (Short (mlit "is"))])])) (ast.Let (some (mlit " v2")) (ast.Con none [ast.Var (Short (mlit "is")), ast.Var (Short (mlit " v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v2"))]))))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "fname")], ast.Handle (ast.Let (some (mlit "is")) (ast.App ast.Opapp [ast.Var (Short (mlit "openIn")), ast.Var (Short (mlit "fname"))]) (ast.Let (some (mlit " v3")) (ast.Fun (mlit "") (ast.Mat (ast.Var (Short (mlit ""))) [(ast.Pcon none [], ast.App ast.Opapp [ast.Var (Short (mlit "closeIn")), ast.Var (Short (mlit "is"))])])) (ast.Let (some (mlit " v4")) (ast.Con none [ast.Var (Short (mlit "is")), ast.Var (Short (mlit " v3"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit " v4"))])))) [(ast.Pcon (some (Short (mlit "BadFileName"))) [], ast.Con (some (Short (mlit "None"))) [])])])] (mlit "open_option")
/- HOL4: TextIOProg_env_51 = write «open_option» TextIO_open_option_v TextIOProg_env_50 -/
def TextIOProg_env_51 : sem_env v :=
  write (mlit "open_option") TextIO_open_option_v TextIOProg_env_50
/- HOL4: TextIO_fold_chars_loop_v =
  Recclosure
    (merge_env TextIOProg_env_51
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«fold_chars_loop»,«f»,
      Fun «is»
        (Fun «y»
           (Let (SOME « v0») (App Opapp [Var (Short «input1»); Var (Short «is»)])
              (Mat (Var (Short « v0»))
                 [(Pcon (SOME (Short «None»)) [],Var (Short «y»));
                  (Pcon (SOME (Short «Some»)) [Pvar «c»],
                   Let (SOME « v1») (App Opapp [App Opapp [Var (Short «f»); Var (Short «c»)]; Var (Short «y»)])
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «fold_chars_loop»); Var (Short «f»)]; Var (Short «is»)];
                         Var (Short « v1»)]))]))))] «fold_chars_loop» -/
def TextIO_fold_chars_loop_v : v :=
  Recclosure (merge_env TextIOProg_env_51 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "fold_chars_loop"), (mlit "f"), ast.Fun (mlit "is") (ast.Fun (mlit "y") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "input1")), ast.Var (Short (mlit "is"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Var (Short (mlit "y"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "c")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "c"))], ast.Var (Short (mlit "y"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fold_chars_loop")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit " v1"))]))]))))] (mlit "fold_chars_loop")
/- HOL4: TextIOProg_env_52 = write «fold_chars_loop» TextIO_fold_chars_loop_v TextIOProg_env_51 -/
def TextIOProg_env_52 : sem_env v :=
  write (mlit "fold_chars_loop") TextIO_fold_chars_loop_v TextIOProg_env_51
/- HOL4: TextIO_fold_lines_loop_v =
  Recclosure
    (merge_env TextIOProg_env_52
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«fold_lines_loop»,«c0»,
      Fun «f»
        (Fun «is»
           (Fun «y»
              (Let (SOME « v0»)
                 (App Opapp [App Opapp [Var (Short «inputLineWith»); Var (Short «c0»)]; Var (Short «is»)])
                 (Mat (Var (Short « v0»))
                    [(Pcon (SOME (Short «None»)) [],Var (Short «y»));
                     (Pcon (SOME (Short «Some»)) [Pvar «c»],
                      Let (SOME « v1») (App Opapp [App Opapp [Var (Short «f»); Var (Short «c»)]; Var (Short «y»)])
                        (App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «fold_lines_loop»); Var (Short «c0»)]; Var (Short «f»)];
                               Var (Short «is»)]; Var (Short « v1»)]))])))))] «fold_lines_loop» -/
def TextIO_fold_lines_loop_v : v :=
  Recclosure (merge_env TextIOProg_env_52 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "fold_lines_loop"), (mlit "c0"), ast.Fun (mlit "f") (ast.Fun (mlit "is") (ast.Fun (mlit "y") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLineWith")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Var (Short (mlit "y"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "c")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "f")), ast.Var (Short (mlit "c"))], ast.Var (Short (mlit "y"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fold_lines_loop")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit " v1"))]))])))))] (mlit "fold_lines_loop")
/- HOL4: TextIOProg_env_53 = write «fold_lines_loop» TextIO_fold_lines_loop_v TextIOProg_env_52 -/
def TextIOProg_env_53 : sem_env v :=
  write (mlit "fold_lines_loop") TextIO_fold_lines_loop_v TextIOProg_env_52
/- HOL4: TextIO_fold_tokens_loop_v =
  Recclosure
    (merge_env TextIOProg_env_53
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«fold_tokens_loop»,«c0»,
      Fun «tokP»
        (Fun «mp»
           (Fun «fld»
              (Fun «is»
                 (Fun «y»
                    (Let (SOME « v0»)
                       (App Opapp
                          [App Opapp
                             [App Opapp [App Opapp [Var (Short «inputLineTokens»); Var (Short «c0»)]; Var (Short «is»)];
                              Var (Short «tokP»)]; Var (Short «mp»)])
                       (Mat (Var (Short « v0»))
                          [(Pcon (SOME (Short «None»)) [],Var (Short «y»));
                           (Pcon (SOME (Short «Some»)) [Pvar «c»],
                            Let (SOME « v1»)
                              (App Opapp [App Opapp [Var (Short «fld»); Var (Short «c»)]; Var (Short «y»)])
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «fold_tokens_loop»); Var (Short «c0»)];
                                              Var (Short «tokP»)]; Var (Short «mp»)]; Var (Short «fld»)];
                                     Var (Short «is»)]; Var (Short « v1»)]))])))))))] «fold_tokens_loop» -/
def TextIO_fold_tokens_loop_v : v :=
  Recclosure (merge_env TextIOProg_env_53 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "fold_tokens_loop"), (mlit "c0"), ast.Fun (mlit "tokP") (ast.Fun (mlit "mp") (ast.Fun (mlit "fld") (ast.Fun (mlit "is") (ast.Fun (mlit "y") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLineTokens")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "tokP"))], ast.Var (Short (mlit "mp"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Var (Short (mlit "y"))), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pvar (mlit "c")], ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fld")), ast.Var (Short (mlit "c"))], ast.Var (Short (mlit "y"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fold_tokens_loop")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "tokP"))], ast.Var (Short (mlit "mp"))], ast.Var (Short (mlit "fld"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit " v1"))]))])))))))] (mlit "fold_tokens_loop")
/- HOL4: TextIOProg_env_54 = write «fold_tokens_loop» TextIO_fold_tokens_loop_v TextIOProg_env_53 -/
def TextIOProg_env_54 : sem_env v :=
  write (mlit "fold_tokens_loop") TextIO_fold_tokens_loop_v TextIOProg_env_53
/- HOL4: TextIO_inputBuff_v =
  Recclosure
    (merge_env TextIOProg_env_54
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«inputBuff»,«is»,
      Mat (Var (Short «is»))
        [(Pcon (SOME (Short «InstreamBuffered»)) [Pvar «fd»; Pvar «rref»; Pvar «wref»; Pvar «surplus»],
          Let (SOME «r») (App Opapp [Var (Short «!»); Var (Short «rref»)])
            (Let (SOME «w») (App Opapp [Var (Short «!»); Var (Short «wref»)])
               (Let (SOME «u») (App Opapp [App Opapp [Var (Short «:=»); Var (Short «rref»)]; Var (Short «w»)])
                  (Let (SOME « v0») (App Opapp [App Opapp [Var (Short «-»); Var (Short «w»)]; Var (Short «r»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Long «Word8Array» (Short «substring»)); Var (Short «surplus»)];
                            Var (Short «r»)]; Var (Short « v0»)])))))])] «inputBuff» -/
def TextIO_inputBuff_v : v :=
  Recclosure (merge_env TextIOProg_env_54 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "inputBuff"), (mlit "is"), ast.Mat (ast.Var (Short (mlit "is"))) [(ast.Pcon (some (Short (mlit "InstreamBuffered"))) [ast.Pvar (mlit "fd"), ast.Pvar (mlit "rref"), ast.Pvar (mlit "wref"), ast.Pvar (mlit "surplus")], ast.Let (some (mlit "r")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "rref"))]) (ast.Let (some (mlit "w")) (ast.App ast.Opapp [ast.Var (Short (mlit "!")), ast.Var (Short (mlit "wref"))]) (ast.Let (some (mlit "u")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit ":=")), ast.Var (Short (mlit "rref"))], ast.Var (Short (mlit "w"))]) (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "-")), ast.Var (Short (mlit "w"))], ast.Var (Short (mlit "r"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Long (mlit "Word8Array") (Short (mlit "substring"))), ast.Var (Short (mlit "surplus"))], ast.Var (Short (mlit "r"))], ast.Var (Short (mlit " v0"))])))))])] (mlit "inputBuff")
/- HOL4: TextIOProg_env_55 = write «inputBuff» TextIO_inputBuff_v TextIOProg_env_54 -/
def TextIOProg_env_55 : sem_env v :=
  write (mlit "inputBuff") TextIO_inputBuff_v TextIOProg_env_54
/- HOL4: TextIO_inputAll_aux_v =
  Recclosure
    (merge_env TextIOProg_env_55
       (merge_env TextIOProg_env_47
          (merge_env TextIOProg_env_44
             (merge_env TextIOProg_env_40
                (merge_env TextIOProg_env_38
                   (merge_env TextIOProg_env_34
                      (merge_env TextIOProg_env_33
                         (merge_env TextIOProg_env_32
                            (merge_env TextIOProg_env_27
                               (merge_env TextIOProg_env_24
                                  (merge_env TextIOProg_env_16
                                     (merge_env TextIOProg_env_10
                                        (merge_env TextIOProg_env_8
                                           (merge_env TextIOProg_env_7
                                              (merge_env TextIOProg_env_3
                                                 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))
    [(«inputAll_aux»,«is»,
      Fun «acc»
        (Let (SOME « v0») (App Opapp [Var (Short «inputBuff»); Var (Short «is»)])
           (Let (SOME «new_acc») (Con (SOME (Short «::»)) [Var (Short « v0»); Var (Short «acc»)])
              (Let (SOME « v1») (App Opapp [Var (Short «refillBuffer_with_read_guard»); Var (Short «is»)])
                 (If (Var (Short « v1»))
                    (Let (SOME « v2») (App Opapp [Var (Long «List» (Short «rev»)); Var (Short «new_acc»)])
                       (App Opapp [Var (Long «String» (Short «concat»)); Var (Short « v2»)]))
                    (App Opapp [App Opapp [Var (Short «inputAll_aux»); Var (Short «is»)]; Var (Short «new_acc»)]))))))]
    «inputAll_aux» -/
def TextIO_inputAll_aux_v : v :=
  Recclosure (merge_env TextIOProg_env_55 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))) [((mlit "inputAll_aux"), (mlit "is"), ast.Fun (mlit "acc") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "inputBuff")), ast.Var (Short (mlit "is"))]) (ast.Let (some (mlit "new_acc")) (ast.Con (some (Short (mlit "::"))) [ast.Var (Short (mlit " v0")), ast.Var (Short (mlit "acc"))]) (ast.Let (some (mlit " v1")) (ast.App ast.Opapp [ast.Var (Short (mlit "refillBuffer_with_read_guard")), ast.Var (Short (mlit "is"))]) (ast.If (ast.Var (Short (mlit " v1"))) (ast.Let (some (mlit " v2")) (ast.App ast.Opapp [ast.Var (Long (mlit "List") (Short (mlit "rev"))), ast.Var (Short (mlit "new_acc"))]) (ast.App ast.Opapp [ast.Var (Long (mlit "String") (Short (mlit "concat"))), ast.Var (Short (mlit " v2"))])) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputAll_aux")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "new_acc"))]))))))] (mlit "inputAll_aux")
/- HOL4: TextIOProg_env_56 = write «inputAll_aux» TextIO_inputAll_aux_v TextIOProg_env_55 -/
def TextIOProg_env_56 : sem_env v :=
  write (mlit "inputAll_aux") TextIO_inputAll_aux_v TextIOProg_env_55
/- HOL4: TextIO_inputLines_v =
  Recclosure
    (merge_env empty_env
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«inputLines»,«c0»,
      Fun «is»
        (Let (SOME « v0») (Con (SOME (Short «[]»)) [])
           (App Opapp
              [App Opapp [App Opapp [Var (Short «inputLines_aux»); Var (Short «c0»)]; Var (Short «is»)];
               Var (Short « v0»)])))] «inputLines» -/
def TextIO_inputLines_v : v :=
  Recclosure (merge_env empty_env (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "inputLines"), (mlit "c0"), ast.Fun (mlit "is") (ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "[]"))) []) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLines_aux")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit " v0"))])))] (mlit "inputLines")
/- HOL4: TextIOProg_env_57 = write «inputLines» TextIO_inputLines_v empty_env -/
def TextIOProg_env_57 : sem_env v :=
  write (mlit "inputLines") TextIO_inputLines_v empty_env
/- HOL4: TextIO_inputLinesFile_v =
  Recclosure
    (merge_env TextIOProg_env_57
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«inputLinesFile»,«c0»,
      Fun «fname»
        (Handle
           (Let (SOME «is») (App Opapp [Var (Short «openIn»); Var (Short «fname»)])
              (Let (SOME «lines») (App Opapp [App Opapp [Var (Short «inputLines»); Var (Short «c0»)]; Var (Short «is»)])
                 (Let NONE (App Opapp [Var (Short «closeIn»); Var (Short «is»)])
                    (Con (SOME (Short «Some»)) [Var (Short «lines»)]))))
           [(Pcon (SOME (Short «BadFileName»)) [],Con (SOME (Short «None»)) [])]))] «inputLinesFile» -/
def TextIO_inputLinesFile_v : v :=
  Recclosure (merge_env TextIOProg_env_57 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "inputLinesFile"), (mlit "c0"), ast.Fun (mlit "fname") (ast.Handle (ast.Let (some (mlit "is")) (ast.App ast.Opapp [ast.Var (Short (mlit "openIn")), ast.Var (Short (mlit "fname"))]) (ast.Let (some (mlit "lines")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLines")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))]) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "closeIn")), ast.Var (Short (mlit "is"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "lines"))])))) [(ast.Pcon (some (Short (mlit "BadFileName"))) [], ast.Con (some (Short (mlit "None"))) [])]))] (mlit "inputLinesFile")
/- HOL4: TextIOProg_env_58 = write «inputLinesFile» TextIO_inputLinesFile_v TextIOProg_env_57 -/
def TextIOProg_env_58 : sem_env v :=
  write (mlit "inputLinesFile") TextIO_inputLinesFile_v TextIOProg_env_57
/- HOL4: TextIO_inputLinesStdIn_v =
  Recclosure
    (merge_env TextIOProg_env_58
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«inputLinesStdIn»,«c0»,
      Let (SOME « v0») (Con NONE [])
        (Let (SOME «is») (App Opapp [Var (Short «openStdIn»); Var (Short « v0»)])
           (App Opapp [App Opapp [Var (Short «inputLines»); Var (Short «c0»)]; Var (Short «is»)])))] «inputLinesStdIn» -/
def TextIO_inputLinesStdIn_v : v :=
  Recclosure (merge_env TextIOProg_env_58 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "inputLinesStdIn"), (mlit "c0"), ast.Let (some (mlit " v0")) (ast.Con none []) (ast.Let (some (mlit "is")) (ast.App ast.Opapp [ast.Var (Short (mlit "openStdIn")), ast.Var (Short (mlit " v0"))]) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputLines")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))])))] (mlit "inputLinesStdIn")
/- HOL4: TextIOProg_env_59 = write «inputLinesStdIn» TextIO_inputLinesStdIn_v TextIOProg_env_58 -/
def TextIOProg_env_59 : sem_env v :=
  write (mlit "inputLinesStdIn") TextIO_inputLinesStdIn_v TextIOProg_env_58
/- HOL4: TextIO_inputAll_v =
  Recclosure
    (merge_env TextIOProg_env_59
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«inputAll»,«is»,
      Let (SOME « v0») (Con (SOME (Short «[]»)) [])
        (App Opapp [App Opapp [Var (Short «inputAll_aux»); Var (Short «is»)]; Var (Short « v0»)]))] «inputAll» -/
def TextIO_inputAll_v : v :=
  Recclosure (merge_env TextIOProg_env_59 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "inputAll"), (mlit "is"), ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "[]"))) []) (ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputAll_aux")), ast.Var (Short (mlit "is"))], ast.Var (Short (mlit " v0"))]))] (mlit "inputAll")
/- HOL4: TextIOProg_env_60 = write «inputAll» TextIO_inputAll_v TextIOProg_env_59 -/
def TextIOProg_env_60 : sem_env v :=
  write (mlit "inputAll") TextIO_inputAll_v TextIOProg_env_59
/- HOL4: TextIO_inputAllFrom_v =
  Recclosure
    (merge_env TextIOProg_env_60
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«inputAllFrom»,«stdin_or_fname»,
      Let (SOME « v0») (App Opapp [Var (Short «open_option»); Var (Short «stdin_or_fname»)])
        (Mat (Var (Short « v0»))
           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «is»; Pvar «close»]],
             Handle
               (Let (SOME «content») (App Opapp [Var (Short «inputAll»); Var (Short «is»)])
                  (Let (SOME « v1») (Con NONE [])
                     (Let NONE (App Opapp [Var (Short «close»); Var (Short « v1»)])
                        (Con (SOME (Short «Some»)) [Var (Short «content»)]))))
               [(Pvar «e»,
                 Let (SOME « v2») (Con NONE [])
                   (Let NONE (App Opapp [Var (Short «close»); Var (Short « v2»)]) (Raise (Var (Short «e»)))))])]))]
    «inputAllFrom» -/
def TextIO_inputAllFrom_v : v :=
  Recclosure (merge_env TextIOProg_env_60 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "inputAllFrom"), (mlit "stdin_or_fname"), ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "open_option")), ast.Var (Short (mlit "stdin_or_fname"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pcon none [ast.Pvar (mlit "is"), ast.Pvar (mlit "close")]], ast.Handle (ast.Let (some (mlit "content")) (ast.App ast.Opapp [ast.Var (Short (mlit "inputAll")), ast.Var (Short (mlit "is"))]) (ast.Let (some (mlit " v1")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "content"))])))) [(ast.Pvar (mlit "e"), ast.Let (some (mlit " v2")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v2"))]) (ast.Raise (ast.Var (Short (mlit "e"))))))])]))] (mlit "inputAllFrom")
/- HOL4: TextIOProg_env_61 = write «inputAllFrom» TextIO_inputAllFrom_v TextIOProg_env_60 -/
def TextIOProg_env_61 : sem_env v :=
  write (mlit "inputAllFrom") TextIO_inputAllFrom_v TextIOProg_env_60
/- HOL4: TextIO_inputAllTokens_v =
  Recclosure
    (merge_env TextIOProg_env_61
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«inputAllTokens»,«c0»,
      Fun «is»
        (Fun «f»
           (Fun «g»
              (Let (SOME « v0») (Con (SOME (Short «[]»)) [])
                 (App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «inputAllTokens_aux»); Var (Short «c0»)]; Var (Short «is»)];
                           Var (Short «f»)]; Var (Short «g»)]; Var (Short « v0»)])))))] «inputAllTokens» -/
def TextIO_inputAllTokens_v : v :=
  Recclosure (merge_env TextIOProg_env_61 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "inputAllTokens"), (mlit "c0"), ast.Fun (mlit "is") (ast.Fun (mlit "f") (ast.Fun (mlit "g") (ast.Let (some (mlit " v0")) (ast.Con (some (Short (mlit "[]"))) []) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputAllTokens_aux")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "g"))], ast.Var (Short (mlit " v0"))])))))] (mlit "inputAllTokens")
/- HOL4: TextIOProg_env_62 = write «inputAllTokens» TextIO_inputAllTokens_v TextIOProg_env_61 -/
def TextIOProg_env_62 : sem_env v :=
  write (mlit "inputAllTokens") TextIO_inputAllTokens_v TextIOProg_env_61
/- HOL4: TextIO_inputAllTokensFile_v =
  Recclosure
    (merge_env TextIOProg_env_62
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«inputAllTokensFile»,«c0»,
      Fun «fname»
        (Fun «f»
           (Fun «g»
              (Handle
                 (Let (SOME «is») (App Opapp [Var (Short «openIn»); Var (Short «fname»)])
                    (Let (SOME «lines»)
                       (App Opapp
                          [App Opapp
                             [App Opapp [App Opapp [Var (Short «inputAllTokens»); Var (Short «c0»)]; Var (Short «is»)];
                              Var (Short «f»)]; Var (Short «g»)])
                       (Let NONE (App Opapp [Var (Short «closeIn»); Var (Short «is»)])
                          (Con (SOME (Short «Some»)) [Var (Short «lines»)]))))
                 [(Pcon (SOME (Short «BadFileName»)) [],Con (SOME (Short «None»)) [])]))))] «inputAllTokensFile» -/
def TextIO_inputAllTokensFile_v : v :=
  Recclosure (merge_env TextIOProg_env_62 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "inputAllTokensFile"), (mlit "c0"), ast.Fun (mlit "fname") (ast.Fun (mlit "f") (ast.Fun (mlit "g") (ast.Handle (ast.Let (some (mlit "is")) (ast.App ast.Opapp [ast.Var (Short (mlit "openIn")), ast.Var (Short (mlit "fname"))]) (ast.Let (some (mlit "lines")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputAllTokens")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "g"))]) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "closeIn")), ast.Var (Short (mlit "is"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "lines"))])))) [(ast.Pcon (some (Short (mlit "BadFileName"))) [], ast.Con (some (Short (mlit "None"))) [])]))))] (mlit "inputAllTokensFile")
/- HOL4: TextIOProg_env_63 = write «inputAllTokensFile» TextIO_inputAllTokensFile_v TextIOProg_env_62 -/
def TextIOProg_env_63 : sem_env v :=
  write (mlit "inputAllTokensFile") TextIO_inputAllTokensFile_v TextIOProg_env_62
/- HOL4: TextIO_inputAllTokensFrom_v =
  Recclosure
    (merge_env TextIOProg_env_63
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«inputAllTokensFrom»,«c0»,
      Fun «stdin_or_fname»
        (Fun «f»
           (Fun «g»
              (Let (SOME « v0») (App Opapp [Var (Short «open_option»); Var (Short «stdin_or_fname»)])
                 (Mat (Var (Short « v0»))
                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «is»; Pvar «close»]],
                      Handle
                        (Let (SOME «lines»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «inputAllTokens»); Var (Short «c0»)]; Var (Short «is»)];
                                  Var (Short «f»)]; Var (Short «g»)])
                           (Let (SOME « v1») (Con NONE [])
                              (Let NONE (App Opapp [Var (Short «close»); Var (Short « v1»)])
                                 (Con (SOME (Short «Some»)) [Var (Short «lines»)]))))
                        [(Pvar «e»,
                          Let (SOME « v2») (Con NONE [])
                            (Let NONE (App Opapp [Var (Short «close»); Var (Short « v2»)]) (Raise (Var (Short «e»)))))])])))))]
    «inputAllTokensFrom» -/
def TextIO_inputAllTokensFrom_v : v :=
  Recclosure (merge_env TextIOProg_env_63 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "inputAllTokensFrom"), (mlit "c0"), ast.Fun (mlit "stdin_or_fname") (ast.Fun (mlit "f") (ast.Fun (mlit "g") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "open_option")), ast.Var (Short (mlit "stdin_or_fname"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pcon none [ast.Pvar (mlit "is"), ast.Pvar (mlit "close")]], ast.Handle (ast.Let (some (mlit "lines")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "inputAllTokens")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "g"))]) (ast.Let (some (mlit " v1")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "lines"))])))) [(ast.Pvar (mlit "e"), ast.Let (some (mlit " v2")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v2"))]) (ast.Raise (ast.Var (Short (mlit "e"))))))])])))))] (mlit "inputAllTokensFrom")
/- HOL4: TextIOProg_env_64 = write «inputAllTokensFrom» TextIO_inputAllTokensFrom_v TextIOProg_env_63 -/
def TextIOProg_env_64 : sem_env v :=
  write (mlit "inputAllTokensFrom") TextIO_inputAllTokensFrom_v TextIOProg_env_63
/- HOL4: TextIO_foldChars_v =
  Recclosure
    (merge_env TextIOProg_env_64
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«foldChars»,«f»,
      Fun «x»
        (Fun «stdin_or_fname»
           (Let (SOME « v0») (App Opapp [Var (Short «open_option»); Var (Short «stdin_or_fname»)])
              (Mat (Var (Short « v0»))
                 [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «is»; Pvar «close»]],
                   Handle
                     (Let (SOME «res»)
                        (App Opapp
                           [App Opapp [App Opapp [Var (Short «fold_chars_loop»); Var (Short «f»)]; Var (Short «is»)];
                            Var (Short «x»)])
                        (Let (SOME « v1») (Con NONE [])
                           (Let NONE (App Opapp [Var (Short «close»); Var (Short « v1»)])
                              (Con (SOME (Short «Some»)) [Var (Short «res»)]))))
                     [(Pvar «e»,
                       Let (SOME « v2») (Con NONE [])
                         (Let NONE (App Opapp [Var (Short «close»); Var (Short « v2»)]) (Raise (Var (Short «e»)))))])]))))]
    «foldChars» -/
def TextIO_foldChars_v : v :=
  Recclosure (merge_env TextIOProg_env_64 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "foldChars"), (mlit "f"), ast.Fun (mlit "x") (ast.Fun (mlit "stdin_or_fname") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "open_option")), ast.Var (Short (mlit "stdin_or_fname"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pcon none [ast.Pvar (mlit "is"), ast.Pvar (mlit "close")]], ast.Handle (ast.Let (some (mlit "res")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fold_chars_loop")), ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "x"))]) (ast.Let (some (mlit " v1")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "res"))])))) [(ast.Pvar (mlit "e"), ast.Let (some (mlit " v2")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v2"))]) (ast.Raise (ast.Var (Short (mlit "e"))))))])]))))] (mlit "foldChars")
/- HOL4: TextIOProg_env_65 = write «foldChars» TextIO_foldChars_v TextIOProg_env_64 -/
def TextIOProg_env_65 : sem_env v :=
  write (mlit "foldChars") TextIO_foldChars_v TextIOProg_env_64
/- HOL4: TextIO_foldLines_v =
  Recclosure
    (merge_env TextIOProg_env_65
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«foldLines»,«c0»,
      Fun «f»
        (Fun «x»
           (Fun «stdin_or_fname»
              (Let (SOME « v0») (App Opapp [Var (Short «open_option»); Var (Short «stdin_or_fname»)])
                 (Mat (Var (Short « v0»))
                    [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «is»; Pvar «close»]],
                      Handle
                        (Let (SOME «res»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «fold_lines_loop»); Var (Short «c0»)]; Var (Short «f»)];
                                  Var (Short «is»)]; Var (Short «x»)])
                           (Let (SOME « v1») (Con NONE [])
                              (Let NONE (App Opapp [Var (Short «close»); Var (Short « v1»)])
                                 (Con (SOME (Short «Some»)) [Var (Short «res»)]))))
                        [(Pvar «e»,
                          Let (SOME « v2») (Con NONE [])
                            (Let NONE (App Opapp [Var (Short «close»); Var (Short « v2»)]) (Raise (Var (Short «e»)))))])])))))]
    «foldLines» -/
def TextIO_foldLines_v : v :=
  Recclosure (merge_env TextIOProg_env_65 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "foldLines"), (mlit "c0"), ast.Fun (mlit "f") (ast.Fun (mlit "x") (ast.Fun (mlit "stdin_or_fname") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "open_option")), ast.Var (Short (mlit "stdin_or_fname"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pcon none [ast.Pvar (mlit "is"), ast.Pvar (mlit "close")]], ast.Handle (ast.Let (some (mlit "res")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fold_lines_loop")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "f"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "x"))]) (ast.Let (some (mlit " v1")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "res"))])))) [(ast.Pvar (mlit "e"), ast.Let (some (mlit " v2")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v2"))]) (ast.Raise (ast.Var (Short (mlit "e"))))))])])))))] (mlit "foldLines")
/- HOL4: TextIOProg_env_66 = write «foldLines» TextIO_foldLines_v TextIOProg_env_65 -/
def TextIOProg_env_66 : sem_env v :=
  write (mlit "foldLines") TextIO_foldLines_v TextIOProg_env_65
/- HOL4: TextIO_foldTokens_v =
  Recclosure
    (merge_env TextIOProg_env_66
       (merge_env TextIOProg_env_56
          (merge_env TextIOProg_env_47
             (merge_env TextIOProg_env_44
                (merge_env TextIOProg_env_40
                   (merge_env TextIOProg_env_38
                      (merge_env TextIOProg_env_34
                         (merge_env TextIOProg_env_33
                            (merge_env TextIOProg_env_32
                               (merge_env TextIOProg_env_27
                                  (merge_env TextIOProg_env_24
                                     (merge_env TextIOProg_env_16
                                        (merge_env TextIOProg_env_10
                                           (merge_env TextIOProg_env_8
                                              (merge_env TextIOProg_env_7
                                                 (merge_env TextIOProg_env_3
                                                    (merge_env empty_env (merge_env MarshallingProg_env_1 init_env))))))))))))))))))
    [(«foldTokens»,«c0»,
      Fun «tokP»
        (Fun «mp»
           (Fun «fld»
              (Fun «x»
                 (Fun «stdin_or_fname»
                    (Let (SOME « v0») (App Opapp [Var (Short «open_option»); Var (Short «stdin_or_fname»)])
                       (Mat (Var (Short « v0»))
                          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Short «Some»)) [Pcon NONE [Pvar «is»; Pvar «close»]],
                            Handle
                              (Let (SOME «res»)
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «fold_tokens_loop»); Var (Short «c0»)];
                                                 Var (Short «tokP»)]; Var (Short «mp»)]; Var (Short «fld»)];
                                        Var (Short «is»)]; Var (Short «x»)])
                                 (Let (SOME « v1») (Con NONE [])
                                    (Let NONE (App Opapp [Var (Short «close»); Var (Short « v1»)])
                                       (Con (SOME (Short «Some»)) [Var (Short «res»)]))))
                              [(Pvar «e»,
                                Let (SOME « v2») (Con NONE [])
                                  (Let NONE (App Opapp [Var (Short «close»); Var (Short « v2»)])
                                     (Raise (Var (Short «e»)))))])])))))))] «foldTokens» -/
def TextIO_foldTokens_v : v :=
  Recclosure (merge_env TextIOProg_env_66 (merge_env TextIOProg_env_56 (merge_env TextIOProg_env_47 (merge_env TextIOProg_env_44 (merge_env TextIOProg_env_40 (merge_env TextIOProg_env_38 (merge_env TextIOProg_env_34 (merge_env TextIOProg_env_33 (merge_env TextIOProg_env_32 (merge_env TextIOProg_env_27 (merge_env TextIOProg_env_24 (merge_env TextIOProg_env_16 (merge_env TextIOProg_env_10 (merge_env TextIOProg_env_8 (merge_env TextIOProg_env_7 (merge_env TextIOProg_env_3 (merge_env empty_env (merge_env MarshallingProg_env_1 init_env)))))))))))))))))) [((mlit "foldTokens"), (mlit "c0"), ast.Fun (mlit "tokP") (ast.Fun (mlit "mp") (ast.Fun (mlit "fld") (ast.Fun (mlit "x") (ast.Fun (mlit "stdin_or_fname") (ast.Let (some (mlit " v0")) (ast.App ast.Opapp [ast.Var (Short (mlit "open_option")), ast.Var (Short (mlit "stdin_or_fname"))]) (ast.Mat (ast.Var (Short (mlit " v0"))) [(ast.Pcon (some (Short (mlit "None"))) [], ast.Con (some (Short (mlit "None"))) []), (ast.Pcon (some (Short (mlit "Some"))) [ast.Pcon none [ast.Pvar (mlit "is"), ast.Pvar (mlit "close")]], ast.Handle (ast.Let (some (mlit "res")) (ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.App ast.Opapp [ast.Var (Short (mlit "fold_tokens_loop")), ast.Var (Short (mlit "c0"))], ast.Var (Short (mlit "tokP"))], ast.Var (Short (mlit "mp"))], ast.Var (Short (mlit "fld"))], ast.Var (Short (mlit "is"))], ast.Var (Short (mlit "x"))]) (ast.Let (some (mlit " v1")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v1"))]) (ast.Con (some (Short (mlit "Some"))) [ast.Var (Short (mlit "res"))])))) [(ast.Pvar (mlit "e"), ast.Let (some (mlit " v2")) (ast.Con none []) (ast.Let none (ast.App ast.Opapp [ast.Var (Short (mlit "close")), ast.Var (Short (mlit " v2"))]) (ast.Raise (ast.Var (Short (mlit "e"))))))])])))))))] (mlit "foldTokens")
/- HOL4: TextIOProg_env_67 = write «foldTokens» TextIO_foldTokens_v TextIOProg_env_66 -/
def TextIOProg_env_67 : sem_env v :=
  write (mlit "foldTokens") TextIO_foldTokens_v TextIOProg_env_66
/- HOL4: TextIOProg_env_68 = merge_env TextIOProg_env_67 TextIOProg_env_47 -/
def TextIOProg_env_68 : sem_env v :=
  merge_env TextIOProg_env_67 TextIOProg_env_47
/- HOL4: TextIOProg_env_69 = merge_env TextIOProg_env_68 TextIOProg_env_40 -/
def TextIOProg_env_69 : sem_env v :=
  merge_env TextIOProg_env_68 TextIOProg_env_40
/- HOL4: TextIOProg_env_70 = merge_env TextIOProg_env_69 TextIOProg_env_34 -/
def TextIOProg_env_70 : sem_env v :=
  merge_env TextIOProg_env_69 TextIOProg_env_34
/- HOL4: TextIOProg_env_71 = merge_env TextIOProg_env_70 TextIOProg_env_32 -/
def TextIOProg_env_71 : sem_env v :=
  merge_env TextIOProg_env_70 TextIOProg_env_32
/- HOL4: TextIOProg_env_72 = merge_env TextIOProg_env_71 TextIOProg_env_24 -/
def TextIOProg_env_72 : sem_env v :=
  merge_env TextIOProg_env_71 TextIOProg_env_24
/- HOL4: TextIOProg_env_73 = merge_env TextIOProg_env_72 TextIOProg_env_10 -/
def TextIOProg_env_73 : sem_env v :=
  merge_env TextIOProg_env_72 TextIOProg_env_10
/- HOL4: TextIOProg_env_74 = merge_env TextIOProg_env_73 TextIOProg_env_7 -/
def TextIOProg_env_74 : sem_env v :=
  merge_env TextIOProg_env_73 TextIOProg_env_7
/- HOL4: TextIOProg_env_75 = merge_env TextIOProg_env_74 empty_env -/
def TextIOProg_env_75 : sem_env v :=
  merge_env TextIOProg_env_74 empty_env
/- HOL4: TextIOProg_env_76 = write_mod «TextIO» TextIOProg_env_75 MarshallingProg_env_1 -/
def TextIOProg_env_76 : sem_env v :=
  write_mod (mlit "TextIO") TextIOProg_env_75 MarshallingProg_env_1
/- HOL4: ∀ffi po.
    TextIOProg_st (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 14;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := poszero64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0))], ffi := x.1, next_type_stamp := 14, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := poszero64_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_0 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 15;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := poszero64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_0 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0))], ffi := x.1, next_type_stamp := 15, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := poszero64_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_1 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 16;
      next_exn_stamp := 5; eval_state := NONE; ptr_eq_oracle := poszero64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_1 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 5, eval_state := none, ptr_eq_oracle := poszero64_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_2 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 16;
      next_exn_stamp := 6; eval_state := NONE; ptr_eq_oracle := poszero64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_2 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 6, eval_state := none, ptr_eq_oracle := poszero64_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_3 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 16;
      next_exn_stamp := 7; eval_state := NONE; ptr_eq_oracle := poszero64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_3 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 7, eval_state := none, ptr_eq_oracle := poszero64_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_4 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 16;
      next_exn_stamp := 8; eval_state := NONE; ptr_eq_oracle := poszero64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_4 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 8, eval_state := none, ptr_eq_oracle := poszero64_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_5 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]]; ffi := ffi; next_type_stamp := 16;
      next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := poszero64_po po; eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_5 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := poszero64_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_6 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 16; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := poszero64_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_6 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := poszero64_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_7 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 16; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := stdout_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_7 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := stdout_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_8 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 16; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := stderr_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_8 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := stderr_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }
/- HOL4: ∀ffi po.
    TextIOProg_st_9 (ffi,po) =
    <|clock := 0;
      refs :=
        [W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w];
         W8array
           [0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w;
            0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w; 0w]];
      ffi := ffi; next_type_stamp := 16; next_exn_stamp := 9; eval_state := NONE; ptr_eq_oracle := raw_stdin_po po;
      eval_oracle := K (F,K (K (K 0)))|> -/
def TextIOProg_st_9 (x : ffi_state φ × (Nat → Nat → Prop)) : semanticPrimitives.state φ :=
  { clock := 0, refs := [W8array (List.replicate 256 (n2w 0)), W8array (List.replicate 2052 (n2w 0))], ffi := x.1, next_type_stamp := 16, next_exn_stamp := 9, eval_state := none, ptr_eq_oracle := raw_stdin_po x.2, eval_oracle := fun _ => (False, fun _ _ _ => 0) }

private structure TemporaryCode where
  temp_stdout_code : ast.exp
  temp_stderr_code : ast.exp
  temp_raw_stdin_code : ast.exp
  temp_get_out_code : ast.exp
  temp_get_in_code : ast.exp
  deriving Nonempty
private def temporaryCode : TemporaryCode := Classical.choice inferInstance
/- HOL4: TextIOProg$@temp____stdout_code____ : exp -/
def temp_stdout_code : ast.exp := temporaryCode.temp_stdout_code
/- HOL4: TextIOProg$@temp____stderr_code____ : exp -/
def temp_stderr_code : ast.exp := temporaryCode.temp_stderr_code
/- HOL4: TextIOProg$@temp____raw_stdin_code____ : exp -/
def temp_raw_stdin_code : ast.exp := temporaryCode.temp_raw_stdin_code
/- HOL4: TextIOProg$@temp____get_out_code____ : exp -/
def temp_get_out_code : ast.exp := temporaryCode.temp_get_out_code
/- HOL4: TextIOProg$@temp____get_in_code____ : exp -/
def temp_get_in_code : ast.exp := temporaryCode.temp_get_in_code

/- HOL4: OUTSTREAM_TYPE stdOut stdout_v -/
theorem stdout_v_thm : OUTSTREAM_TYPE stdOut stdout_v := by
  exact ⟨_, rfl, rfl⟩

/- HOL4: OUTSTREAM_TYPE stdErr stderr_v -/
theorem stderr_v_thm : OUTSTREAM_TYPE stdErr stderr_v := by
  exact ⟨_, rfl, rfl⟩

/- HOL4: INSTREAM_TYPE raw_stdIn raw_stdin_v -/
theorem raw_stdin_v_thm : INSTREAM_TYPE raw_stdIn raw_stdin_v := by
  exact ⟨_, rfl, rfl⟩

/- HOL4: (OUTSTREAM_TYPE ⟶ STRING_TYPE) get_out get_out_v -/
theorem get_out_v_thm : Arrow OUTSTREAM_TYPE STRING_TYPE get_out get_out_v := by
  apply Aux.M7PartB.closure
  rintro ⟨s⟩ w hw
  obtain ⟨y, rfl, hy⟩ := hw
  apply Aux.M7PartB.casesVar
  intro st
  have h : nsLookup (merge_env TextIOProg_env_1 (merge_env empty_env
      (merge_env MarshallingProg_env_1 init_env))).c (Short (mlit "Outstream")) =
      some (1, TypeStamp (mlit "Outstream") 14 0) := by
    apply Aux.M7PartB.skip
    · apply Aux.M7PartB.litNe
      decide
    apply Aux.M7PartB.hit
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h, same_type, same_ctor, LENGTH]
  · apply Exists.intro
    apply Exists.intro
    constructor
    · intro j
      simp [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        pmatch, pmatch_list, write, h, same_type, same_ctor, LENGTH]
      rfl
    · apply Aux.M7PartB.readVar hy
      apply Aux.M7PartB.hit

/- HOL4: (INSTREAM_TYPE ⟶ STRING_TYPE) get_in get_in_v -/
theorem get_in_v_thm : Arrow INSTREAM_TYPE STRING_TYPE get_in get_in_v := by
  apply Aux.M7PartB.closure
  rintro ⟨s⟩ w hw
  obtain ⟨y, rfl, hy⟩ := hw
  apply Aux.M7PartB.casesVar
  intro st
  have h : nsLookup (merge_env TextIOProg_env_2 (merge_env empty_env
      (merge_env MarshallingProg_env_1 init_env))).c (Short (mlit "Instream")) =
      some (1, TypeStamp (mlit "Instream") 13 0) := by
    repeat (first | apply Aux.M7PartB.hit | apply Aux.M7PartB.skip; · apply Aux.M7PartB.litNe; decide)
  constructor
  · simp [MAP, can_pmatch_all, pmatch, pmatch_list, write, h, same_type, same_ctor, LENGTH]
  · apply Exists.intro
    apply Exists.intro
    constructor
    · intro j
      simp [evaluate.evaluate_match_def.2, pat_bindings, pats_bindings, ALL_DISTINCT,
        pmatch, pmatch_list, write, h, same_type, same_ctor, LENGTH]
      rfl
    · apply Aux.M7PartB.readVar hy
      apply Aux.M7PartB.hit

end TextIOProg

