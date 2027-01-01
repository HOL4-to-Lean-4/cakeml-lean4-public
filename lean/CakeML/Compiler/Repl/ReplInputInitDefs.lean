import CakeML.Prelude.M25Library
import CakeML.Compiler.Repl.ReplInputMetadataDefs
import CakeML.Compiler.Repl.ReplInputInvariantDefs
import CakeML.Compiler.Repl.ReplInitTypesDefs
import CakeML.Basis.AstProg
import CakeML.Semantics.Proofs.TypeSound
import CakeML.Compiler.Inference.Proofs.InferSound
import CakeML.Compiler.Inference.InferProps
import CakeML.Compiler.Inference.Proofs.EnvRel
import CakeML.Semantics.Proofs.PrimSemEnv
import CakeML.Translator.MlProg
import CakeML.Basis.SocketIOProg
import CakeML.Semantics.Ast
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Inference.Infer
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.PrimTypes
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.TypeSysProps
import CakeML.Semantics.TypeSystem

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace repl_inputInit
open HOL
open AstProg (AstProg_env_37 AstProg_st_17 ast_type_decs)
open SocketIOProg (SocketIOProg_env_43 SocketIOProg_st_6)
open ast (ast_t dec exp locs pat)
open envRel (ienv_to_tenv)
open ffi (ffi_state)
open infer (inf_env)
open ml_prog (init_env init_state)
open mlstring (mlstring)
open primTypes (prim_tenv)
open repl_inputMetadata (input_ast_pp_tenv repl_ast_type_ids repl_input_ast_types repl_input_before_ast_types repl_input_catalogue_entries repl_input_prelude_prog)
open repl_moduleProg (repl_moduleProg_env_24 repl_moduleProg_st_7)
open semanticPrimitives (build_tdefs extend_dec_env sem_env stamp state v)
open typeSysProps (type_def_to_ctMap)
open typeSystem (Tapp Tbool_num Tlist_num Tvar build_ctor_tenv extend_dec_tenv t type_env)

/- HOL4: input_primitive_catalogue =
  FEMPTY |++ FILTER (λ(ti,signature). MEM ti [Tbool_num; Tlist_num]) repl_input_catalogue_entries -/
def input_primitive_catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop) :=
  FUPDATE_LIST FEMPTY (FILTER (fun (ti, _) => IN ti (LIST_TO_SET [Tbool_num, Tlist_num])) repl_input_catalogue_entries)

/- HOL4: input_prelude_allocation_tds =
  FLAT
    (MAP
       (λdec.
          case dec of
            Dlet v21 v22 v23 => []
          | Dletrec v24 v25 => []
          | Dtype locs tds => tds
          | Dtabbrev v28 v29 v30 v31 => []
          | Dexn v32 v33 v34 => []
          | Dmod v35 v36 => []
          | Dlocal v37 v38 => []
          | Denv v39 => []
          | Dopen v40 v41 => []) repl_input_prelude_prog) -/
def input_prelude_allocation_tds : List (List mlstring × mlstring × List (mlstring × List ast_t)) :=
  FLAT
    (MAP
      (fun dec =>
        match dec with
        | .Dtype _ tds => tds
        | _ => [])
      repl_input_prelude_prog)

/- HOL4: input_prelude_allocation_ids = [15; 16; 17] -/
def input_prelude_allocation_ids : List Nat := [15, 16, 17]

/- HOL4: input_prelude_allocation_tenvT =
  alist_to_ns
    (MAP2 (λ(tvs,tn,ctors) ti. (tn,tvs,Tapp (MAP Tvar tvs) ti)) input_prelude_allocation_tds
       input_prelude_allocation_ids) -/
def input_prelude_allocation_tenvT : «namespace».namespace mlstring mlstring (List mlstring × t) :=
  «namespace».alist_to_ns
    (MAP2 (fun (tvs, (tn, _)) => fun ti => (tn, tvs, Tapp (MAP Tvar tvs) ti)) input_prelude_allocation_tds
      input_prelude_allocation_ids)

/- HOL4: ∀stamp.
    input_prelude_allocation_map stamp =
    FEMPTY |++
    REVERSE
      (type_def_to_ctMap (nsAppend input_prelude_allocation_tenvT prim_tenv.t) stamp input_prelude_allocation_tds
         input_prelude_allocation_ids) -/
def input_prelude_allocation_map (stamp : Nat) : fmap semanticPrimitives.stamp (List mlstring × List t × Nat) :=
  FUPDATE_LIST FEMPTY
    (REVERSE
      (type_def_to_ctMap («namespace».nsAppend input_prelude_allocation_tenvT (type_env.t prim_tenv)) stamp
        input_prelude_allocation_tds input_prelude_allocation_ids))

/- HOL4: input_prelude_initial_stamp = 2 -/
def input_prelude_initial_stamp : Nat := 2

/- HOL4: input_prelude_catalogue =
  FEMPTY |++ FILTER (λ(ti,signature). MEM ti input_prelude_allocation_ids) repl_input_catalogue_entries -/
def input_prelude_catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop) :=
  FUPDATE_LIST FEMPTY
    (FILTER (fun (ti, _) => MEM ti input_prelude_allocation_ids) repl_input_catalogue_entries)

/- HOL4: input_seed_catalogue = input_prelude_catalogue ⊌ input_primitive_catalogue -/
def input_seed_catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop) :=
  FUNION input_prelude_catalogue input_primitive_catalogue

/- HOL4: input_prelude_decl_env = <|v := nsEmpty; c := build_tdefs input_prelude_initial_stamp input_prelude_allocation_tds|> -/
def input_prelude_decl_env {α : Type} : sem_env α :=
  { v := «namespace».nsEmpty, c := build_tdefs input_prelude_initial_stamp input_prelude_allocation_tds : sem_env α }

/- HOL4: input_prelude_env = input_prelude_decl_env +++ init_env -/
def input_prelude_env : sem_env v := extend_dec_env input_prelude_decl_env init_env

/- HOL4: ∀ffi.
    input_prelude_state ffi =
    init_state ffi with next_type_stamp := input_prelude_initial_stamp + LENGTH input_prelude_allocation_tds -/
def input_prelude_state {ffiT : Type} (ffi : ffi_state ffiT) : state ffiT :=
  { init_state ffi with next_type_stamp := input_prelude_initial_stamp + LENGTH input_prelude_allocation_tds }

/- HOL4: input_ast_prefix_decl_env = SocketIOProg_env_43 -/
def input_ast_prefix_decl_env : sem_env v := SocketIOProg_env_43

/- HOL4: ∀ffi. input_ast_prefix_state ffi = SocketIOProg_st_6 (ffi,(init_state ffi).ptr_eq_oracle) -/
def input_ast_prefix_state {α : Type} (ffi : ffi_state α) : state α :=
  SocketIOProg_st_6 (ffi, state.ptr_eq_oracle (init_state ffi))

/- HOL4: input_ast_prefix_env = input_ast_prefix_decl_env +++ init_env -/
def input_ast_prefix_env : sem_env v := extend_dec_env input_ast_prefix_decl_env init_env

/- HOL4: input_ast_allocation_tds =
  FLAT
    (MAP
       (λdec.
          case dec of
            Dlet v21 v22 v23 => []
          | Dletrec v24 v25 => []
          | Dtype locs tds => tds
          | Dtabbrev v28 v29 v30 v31 => []
          | Dexn v32 v33 v34 => []
          | Dmod v35 v36 => []
          | Dlocal v37 v38 => []
          | Denv v39 => []
          | Dopen v40 v41 => []) ast_type_decs) -/
def input_ast_allocation_tds : List (List mlstring × mlstring × List (mlstring × List ast_t)) :=
  FLAT
    (MAP
      (fun dec =>
        match dec with
        | .Dtype _ tds => tds
        | _ => [])
      ast_type_decs)

/- HOL4: input_ast_allocation_ids = MAP SND repl_ast_type_ids -/
def input_ast_allocation_ids : List Nat := MAP Prod.snd repl_ast_type_ids

/- HOL4: input_ast_allocation_tenvT =
  alist_to_ns
    (MAP2 (λ(tvs,tn,ctors) ti. (tn,tvs,Tapp (MAP Tvar tvs) ti)) input_ast_allocation_tds input_ast_allocation_ids) -/
def input_ast_allocation_tenvT : «namespace».namespace mlstring mlstring (List mlstring × t) :=
  «namespace».alist_to_ns
    (MAP2 (fun (tvs, (tn, _)) => fun ti => (tn, tvs, Tapp (MAP Tvar tvs) ti)) input_ast_allocation_tds
      input_ast_allocation_ids)

/- HOL4: ∀stamp.
    input_ast_allocation_map stamp =
    FEMPTY |++
    REVERSE
      (type_def_to_ctMap (nsAppend input_ast_allocation_tenvT (ienv_to_tenv (FST repl_input_before_ast_types)).t) stamp
         input_ast_allocation_tds input_ast_allocation_ids) -/
def input_ast_allocation_map (stamp : Nat) : fmap semanticPrimitives.stamp (List mlstring × List t × Nat) :=
  FUPDATE_LIST FEMPTY
    (REVERSE
      (type_def_to_ctMap
        («namespace».nsAppend input_ast_allocation_tenvT
          (type_env.t (ienv_to_tenv (Prod.fst repl_input_before_ast_types))))
        stamp input_ast_allocation_tds input_ast_allocation_ids))

/- HOL4: input_ast_initial_stamp = 21 -/
def input_ast_initial_stamp : Nat := 21

/- HOL4: input_ast_catalogue =
  FEMPTY |++ FILTER (λ(ti,signature). MEM ti input_ast_allocation_ids) repl_input_catalogue_entries -/
def input_ast_catalogue : fmap Nat (mlstring × Nat × Nat × List mlstring × List t → Prop) :=
  FUPDATE_LIST FEMPTY
    (FILTER (fun (ti, _) => MEM ti input_ast_allocation_ids) repl_input_catalogue_entries)

/- HOL4: input_ast_decl_env = AstProg_env_37 -/
def input_ast_decl_env : sem_env v := AstProg_env_37

/- HOL4: ∀ffi. input_ast_state ffi = AstProg_st_17 (ffi,(init_state ffi).ptr_eq_oracle) -/
def input_ast_state {α : Type} (ffi : ffi_state α) : state α :=
  AstProg_st_17 (ffi, state.ptr_eq_oracle (init_state ffi))

/- HOL4: input_ast_env = input_ast_decl_env +++ init_env -/
def input_ast_env : sem_env v := extend_dec_env input_ast_decl_env init_env

/- HOL4: input_ast_types_decl_env = <|v := nsEmpty; c := build_tdefs input_ast_initial_stamp input_ast_allocation_tds|> -/
def input_ast_types_decl_env {α : Type} : sem_env α :=
  { v := «namespace».nsEmpty, c := build_tdefs input_ast_initial_stamp input_ast_allocation_tds : sem_env α }

/- HOL4: ∀ffi.
    input_ast_types_state ffi =
    input_ast_prefix_state ffi with
    next_type_stamp := (input_ast_prefix_state ffi).next_type_stamp + LENGTH input_ast_allocation_tds -/
def input_ast_types_state {α : Type} (ffi : ffi_state α) : state α :=
  { input_ast_prefix_state ffi with
    next_type_stamp := state.next_type_stamp (input_ast_prefix_state ffi) + LENGTH input_ast_allocation_tds }

/- HOL4: input_ast_types_env = input_ast_types_decl_env +++ input_ast_prefix_env -/
def input_ast_types_env : sem_env v := extend_dec_env input_ast_types_decl_env input_ast_prefix_env

/- HOL4: input_ast_types_tenv =
  <|v := nsEmpty;
    c :=
      build_ctor_tenv (nsAppend input_ast_allocation_tenvT (ienv_to_tenv (FST repl_input_before_ast_types)).t)
        input_ast_allocation_tds input_ast_allocation_ids; t := input_ast_allocation_tenvT|> -/
def input_ast_types_tenv : type_env :=
  {
    v := «namespace».nsEmpty,
    c :=
      build_ctor_tenv
        («namespace».nsAppend input_ast_allocation_tenvT
          (type_env.t (ienv_to_tenv (Prod.fst repl_input_before_ast_types))))
        input_ast_allocation_tds input_ast_allocation_ids,
    t := input_ast_allocation_tenvT : type_env }

/- HOL4: input_ast_body_tenv = extend_dec_tenv input_ast_pp_tenv (ienv_to_tenv (FST repl_input_ast_types)) -/
def input_ast_body_tenv : type_env :=
  extend_dec_tenv input_ast_pp_tenv (ienv_to_tenv (Prod.fst repl_input_ast_types))

/- HOL4: input_ast_exports_tenv = extend_dec_tenv input_ast_pp_tenv input_ast_types_tenv -/
def input_ast_exports_tenv : type_env := extend_dec_tenv input_ast_pp_tenv input_ast_types_tenv

/- HOL4: input_repl_decl_env = repl_prog_env -/
def input_repl_decl_env : sem_env v := repl_moduleProg_env_24

/- HOL4: ∀ffi. input_repl_state ffi = repl_moduleProg_st_7 (ffi,(init_state ffi).ptr_eq_oracle) -/
def input_repl_state {α : Type} [Nonempty α] (ffi : ffi_state α) : state α :=
  repl_moduleProg_st_7 (ffi, state.ptr_eq_oracle (init_state ffi))

end repl_inputInit
