/-
  Translation of CakeML `semantics/primTypesScript.sml` (milestone 1).
  Everything of HOL4 theory `primTypes` is in namespace `primTypes`.
  Ancestors: semanticPrimitives evaluate typeSystem.
-/
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Semantics.TypeSystem
open Classical

noncomputable section

namespace primTypes
open HOL ast «namespace» ffi mlstring semanticPrimitives evaluate typeSystem

/- HOL4: Definition prim_types_program_def:
  prim_types_program =
   [Dexn NoLocs «Bind» [];
    Dexn NoLocs «Chr» [];
    Dexn NoLocs «Div» [];
    Dexn NoLocs «Subscript» [];
    Dtype NoLocs [([],«bool»,[(«False»,[]); («True»,[])])];
    Dtype NoLocs
          [([«'a»],«list»,
            [(«[]»,[]); («::»,[Atvar «'a»; Atapp [Atvar «'a»] (Short «list»)])])]] -/
def prim_types_program : List dec :=
  [Dexn NoLocs (mlit "Bind") [],
   Dexn NoLocs (mlit "Chr") [],
   Dexn NoLocs (mlit "Div") [],
   Dexn NoLocs (mlit "Subscript") [],
   Dtype NoLocs [([], mlit "bool", [(mlit "False", []), (mlit "True", [])])],
   Dtype NoLocs
     [([mlit "'a"], mlit "list",
       [(mlit "[]", []), (mlit "::", [Atvar (mlit "'a"), Atapp [Atvar (mlit "'a")] (Short (mlit "list"))])])]]

/- HOL4: Definition add_to_sem_env_def:
  add_to_sem_env (st:'ffi state,env) prog =
  case evaluate_decs st env prog of
    (st,Rval env') => SOME (st,extend_dec_env env' env)
  | (st,Rerr _) => NONE -/
def add_to_sem_env {φ : Type} : state φ × sem_env v → List dec → Option (state φ × sem_env v)
  | (st, env), prog =>
    match evaluate_decs st env prog with
    | (st, Rval env') => some (st, extend_dec_env env' env)
    | (_, Rerr _) => none

/- HOL4: Definition prim_sem_env_def:
  prim_sem_env (ffi:'ffi ffi_state) =
  add_to_sem_env
  (<|clock := 0; ffi := ffi; refs := []; next_type_stamp := 0;
     next_exn_stamp := 0; eval_state := NONE; ptr_eq_oracle := (K (K F));
     eval_oracle := K (F,K (K (K 0)));
   |>,
   <|v := nsEmpty; c := nsEmpty|>) prim_types_program -/
def prim_sem_env {φ : Type} (f : ffi_state φ) : Option (state φ × sem_env v) :=
  add_to_sem_env
    ({ clock := 0, ffi := f, refs := [], next_type_stamp := 0, next_exn_stamp := 0,
       eval_state := none, ptr_eq_oracle := K (K False),
       eval_oracle := K (False, K (K (K 0))) },
     { v := nsEmpty, c := nsEmpty })
    prim_types_program

/- HOL4: Definition prim_tenv_def:
  prim_tenv =
     <|c :=
         alist_to_ns
           (REVERSE
              [(«Bind»,[],[],Texn_num); («Chr»,[],[],Texn_num);
               («Div»,[],[],Texn_num); («Subscript»,[],[],Texn_num);
               («False»,[],[],Tbool_num); («True»,[],[],Tbool_num);
               («[]»,[«'a»],[],Tlist_num);
               («::»,[«'a»],[Tvar «'a»; Tlist (Tvar «'a»)],Tlist_num)]);
       v := nsEmpty;
       t :=
         alist_to_ns
           (REVERSE
              [(«array»,[«'a»],Tapp [Tvar «'a»] Tarray_num);
               («bool»,[],Tapp [] Tbool_num);
               («char»,[],Tapp [] Tchar_num);
               («double»,[],Tapp [] Tdouble_num);
               («exn»,[],Tapp [] Texn_num);
               («int»,[],Tapp [] Tint_num);
               (* Tfn is ->, specially handled *)
               («list»,[«'a»],Tapp [Tvar «'a»] Tlist_num);
               («ref»,[«'a»],Tapp [Tvar «'a»] Tref_num);
               («string»,[],Tapp [] Tstring_num);
               («unit»,[],Tapp [] Ttup_num);
               (* pairs are specially handled *)
               («vector»,[«'a»],Tapp [Tvar «'a»] Tvector_num);
               («word64»,[],Tapp [] Tword64_num);
               («word8»,[],Tapp [] Tword8_num);
               («word8array»,[],Tapp [] Tword8array_num)])|> -/
def prim_tenv : type_env :=
  { c := alist_to_ns (REVERSE
      [(mlit "Bind", [], [], Texn_num), (mlit "Chr", [], [], Texn_num),
       (mlit "Div", [], [], Texn_num), (mlit "Subscript", [], [], Texn_num),
       (mlit "False", [], [], Tbool_num), (mlit "True", [], [], Tbool_num),
       (mlit "[]", [mlit "'a"], [], Tlist_num),
       (mlit "::", [mlit "'a"], [Tvar (mlit "'a"), Tlist (Tvar (mlit "'a"))], Tlist_num)]),
    v := nsEmpty,
    t := alist_to_ns (REVERSE
      [(mlit "array", [mlit "'a"], Tapp [Tvar (mlit "'a")] Tarray_num),
       (mlit "bool", [], Tapp [] Tbool_num),
       (mlit "char", [], Tapp [] Tchar_num),
       (mlit "double", [], Tapp [] Tdouble_num),
       (mlit "exn", [], Tapp [] Texn_num),
       (mlit "int", [], Tapp [] Tint_num),
       (mlit "list", [mlit "'a"], Tapp [Tvar (mlit "'a")] Tlist_num),
       (mlit "ref", [mlit "'a"], Tapp [Tvar (mlit "'a")] Tref_num),
       (mlit "string", [], Tapp [] Tstring_num),
       (mlit "unit", [], Tapp [] Ttup_num),
       (mlit "vector", [mlit "'a"], Tapp [Tvar (mlit "'a")] Tvector_num),
       (mlit "word64", [], Tapp [] Tword64_num),
       (mlit "word8", [], Tapp [] Tword8_num),
       (mlit "word8array", [], Tapp [] Tword8array_num)]) }

/- HOL4: Definition prim_type_ids_def:
  prim_type_ids = set (Tlist_num::Tbool_num::prim_type_nums) -/
def prim_type_ids : set Nat := LIST_TO_SET (Tlist_num :: Tbool_num :: prim_type_nums)

end primTypes

end
