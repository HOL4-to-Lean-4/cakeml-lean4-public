import CakeML.Prelude.M23Library
import CakeML.Semantics.Ast
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.Ffi.Ffi
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Dafny.Semantics.DafnyEvaluateDefs
import CakeML.Semantics.Namespace
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Dafny.ResultMonadDefs
import CakeML.Compiler.Dafny.Proofs.DafnyFreshenProofDefs
import CakeML.Compiler.Dafny.DafnyToCakeml

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_to_cakemlProof
open HOL
open ast (IntLit StrLit)
open dafny_ast (lhs_exp member_decl program rhs_exp statement type)
open dafny_freshenProof (is_fresh is_fresh_member no_shadow_method)
open dafny_semanticPrimitives (exp_result get_member has_main heap_value stmt_result stop value)
open dafny_to_cakeml (cml_dec_to_string_body cml_dec_to_string_name cml_dec_to_string_param cml_int_to_string_body cml_int_to_string_name cml_int_to_string_param cml_nat_to_string_body cml_nat_to_string_name cml_nat_to_string_param from_member_decl)
open ffi (ffi_state final_event)
open mlstring (chr_to_str implode mlstring strcat)
open result_monad (result_mmap)
open semanticPrimitives (Boolv Closure Conv ExnStamp Litv Loc Rabort Recclosure Refv Rffi_error Rraise Rtimeout_error Rtype_error TypeStamp Varray abort list_type_num result source_eval_state stamp store_lookup store_v v)

/- HOL4: ∀env. cml_dec_to_string_clos env = Closure env cml_dec_to_string_param cml_dec_to_string_body -/
def cml_dec_to_string_clos (env : semanticPrimitives.sem_env v) : v :=
  Closure env cml_dec_to_string_param cml_dec_to_string_body

/- HOL4: ∀n. dec_to_string n = toString (CHR (48 + n)) -/
def dec_to_string (n : Nat) : mlstring := chr_to_str (CHR (48 + n))

/- HOL4: ∀env.
    has_list_cons env ⇔
    nsLookup env.c (Short «[]») = SOME (0,TypeStamp «[]» list_type_num 0) ∧
    nsLookup env.c (Short «::») = SOME (2,TypeStamp «::» list_type_num 1) -/
def has_list_cons {α : Type} (env : semanticPrimitives.sem_env α) : Prop :=
  «namespace».nsLookup (semanticPrimitives.sem_env.c env) («namespace».Short (implode (lit "[]"))) =
      some (0, TypeStamp (implode (lit "[]")) list_type_num 0) ∧
    «namespace».nsLookup (semanticPrimitives.sem_env.c env) («namespace».Short (implode (lit "::"))) =
      some (2, TypeStamp (implode (lit "::")) list_type_num 1)

/- HOL4: ∀env.
    cml_nat_to_string_clos env =
    Recclosure env [(cml_nat_to_string_name,cml_nat_to_string_param,cml_nat_to_string_body)] cml_nat_to_string_name -/
def cml_nat_to_string_clos (env : semanticPrimitives.sem_env v) : v :=
  Recclosure env [(cml_nat_to_string_name, cml_nat_to_string_param, cml_nat_to_string_body)] cml_nat_to_string_name

/- HOL4: ∀n. nat_to_string n = if n < 10 then dec_to_string n else nat_to_string (n DIV 10) ^ dec_to_string (n MOD 10) -/
def nat_to_string (n : Nat) : mlstring :=
  if n < 10 then dec_to_string n else strcat (nat_to_string (n / 10)) (dec_to_string (n % 10))

/- HOL4: ∀env. cml_int_to_string_clos env = Closure env cml_int_to_string_param cml_int_to_string_body -/
def cml_int_to_string_clos (env : semanticPrimitives.sem_env v) : v :=
  Closure env cml_int_to_string_param cml_int_to_string_body

/- HOL4: ∀i. int_to_string i = if i < 0 then «-» ^ nat_to_string (Num (-i)) else nat_to_string (Num i) -/
def int_to_string (i : Int) : mlstring :=
  if i < int_of_num 0 then strcat (implode (lit "-")) (nat_to_string (Num (-i))) else nat_to_string (Num i)

/- HOL4: ∀clos_env.
    int_to_string_env clos_env ⇔
    ∃clos_env₁ clos_env₂.
      has_list_cons clos_env ∧
      nsLookup clos_env.v (Short cml_nat_to_string_name) = SOME (cml_nat_to_string_clos clos_env₁) ∧
      has_list_cons clos_env₁ ∧
      nsLookup clos_env₁.v (Short cml_dec_to_string_name) = SOME (cml_dec_to_string_clos clos_env₂) ∧
      has_list_cons clos_env₂ -/
def int_to_string_env (clos_env : semanticPrimitives.sem_env v) : Prop :=
  ∃ clos_env₁ clos_env₂,
    has_list_cons clos_env ∧
      «namespace».nsLookup (semanticPrimitives.sem_env.v clos_env) («namespace».Short cml_nat_to_string_name) =
          some (cml_nat_to_string_clos clos_env₁) ∧
        has_list_cons clos_env₁ ∧
          «namespace».nsLookup (semanticPrimitives.sem_env.v clos_env₁) («namespace».Short cml_dec_to_string_name) =
              some (cml_dec_to_string_clos clos_env₂) ∧
            has_list_cons clos_env₂

/- HOL4: ret_stamp = ExnStamp 4 -/
def ret_stamp : stamp := ExnStamp 4

/- HOL4: ∀val. is_ret_exn val ⇔ val = Conv (SOME ret_stamp) [] -/
def is_ret_exn (val : v) : Prop := val = Conv (some ret_stamp) []

/- HOL4: ∀envc.
    has_cons envc ⇔
    nsLookup envc (Short «True») = SOME (0,TypeStamp «True» 0 1) ∧
    nsLookup envc (Short «False») = SOME (0,TypeStamp «False» 0 0) ∧ nsLookup envc (Short «Return») = SOME (0,ret_stamp) -/
def has_cons (envc : «namespace».namespace mlstring mlstring (Nat × stamp)) : Prop :=
  «namespace».nsLookup envc («namespace».Short (implode (lit "True"))) =
      some (0, TypeStamp (implode (lit "True")) 0 1) ∧
    «namespace».nsLookup envc («namespace».Short (implode (lit "False"))) =
        some (0, TypeStamp (implode (lit "False")) 0 0) ∧
      «namespace».nsLookup envc («namespace».Short (implode (lit "Return"))) = some (0, ret_stamp)

/- HOL4: ∀members. dest_program (Program members) = members -/
def dest_program : program → List member_decl
  | program.Program members => members

/- HOL4: (∀v0. no_assert_stmt (Assert v0) ⇔ F) ∧
  (∀stmt₂ stmt₁. no_assert_stmt (Then stmt₁ stmt₂) ⇔ no_assert_stmt stmt₁ ∧ no_assert_stmt stmt₂) ∧
  (∀v1 stmt₂ stmt₁. no_assert_stmt (If v1 stmt₁ stmt₂) ⇔ no_assert_stmt stmt₁ ∧ no_assert_stmt stmt₂) ∧
  (∀v2 body. no_assert_stmt (Dec v2 body) ⇔ no_assert_stmt body) ∧
  (∀v6 v5 v4 v3 body. no_assert_stmt (While v3 v4 v5 v6 body) ⇔ no_assert_stmt body) ∧ (no_assert_stmt Skip ⇔ T) ∧
  (∀v15. no_assert_stmt (Assign v15) ⇔ T) ∧ (∀v22 v21. no_assert_stmt (Print v21 v22) ⇔ T) ∧
  (∀v25 v24 v23. no_assert_stmt (MetCall v23 v24 v25) ⇔ T) ∧ (no_assert_stmt Return ⇔ T) -/
def no_assert_stmt : statement → Prop
  | statement.Assert v0 => False
  | statement.Then stmt₁ stmt₂ => no_assert_stmt stmt₁ ∧ no_assert_stmt stmt₂
  | statement.If v1 stmt₁ stmt₂ => no_assert_stmt stmt₁ ∧ no_assert_stmt stmt₂
  | statement.Dec v2 body => no_assert_stmt body
  | statement.While v3 v4 v5 v6 body => no_assert_stmt body
  | statement.Skip => True
  | statement.Assign v15 => True
  | statement.Print v21 v22 => True
  | statement.MetCall v23 v24 v25 => True
  | statement.Return => True

/- HOL4: (no_assert_member (Method v0 v1 v2 v3 v4 v5 v6 v7 stmt) ⇔ no_assert_stmt stmt) ∧
  (no_assert_member (Function v17 v18 v19 v20 v21 v22 v23) ⇔ T) -/
def no_assert_member : member_decl → Prop
  | member_decl.Method v0 v1 v2 v3 v4 v5 v6 v7 stmt => no_assert_stmt stmt
  | member_decl.Function v17 v18 v19 v20 v21 v22 v23 => True

/- HOL4: ∀prog name clos_env cml_funs env member.
    get_member name prog = SOME member ∧ result_mmap from_member_decl (dest_program prog) = INR cml_funs ∧
    ALL_DISTINCT (MAP (λ(f,x,e). f) cml_funs) ∧ has_cons env.c ∧
    nsLookup env.v (Short cml_int_to_string_name) = SOME (cml_int_to_string_clos clos_env) ∧ int_to_string_env clos_env ⇒
    callable_rel prog name (Recclosure env cml_funs («dfy_» ^ name)) -/
inductive callable_rel : program → mlstring → v → Prop where
  | rule1 : ∀ (prog : program) (name : mlstring) (clos_env : semanticPrimitives.sem_env v)
        (cml_funs : List (mlstring × mlstring × ast.exp)) (env : semanticPrimitives.sem_env v) (member : member_decl),
        get_member name prog = some member ∧
            result_mmap from_member_decl (dest_program prog) = Sum.inr cml_funs ∧
              ALL_DISTINCT (MAP (fun (f, (_, _)) => f) cml_funs : List mlstring) ∧
                has_cons (semanticPrimitives.sem_env.c env) ∧
                  «namespace».nsLookup (semanticPrimitives.sem_env.v env) («namespace».Short cml_int_to_string_name) =
                      some (cml_int_to_string_clos clos_env) ∧
                    int_to_string_env clos_env →
          callable_rel prog name (Recclosure env cml_funs (strcat (implode (lit "dfy_")) name))

/- HOL4: ∀env_dfy env_cml.
    env_rel env_dfy env_cml ⇔
    has_cons env_cml.c ∧
    (∃clos_env.
       nsLookup env_cml.v (Short cml_int_to_string_name) = SOME (cml_int_to_string_clos clos_env) ∧
       int_to_string_env clos_env) ∧
    ∀name member.
      get_member name env_dfy.prog = SOME member ⇒
      is_fresh_member member ∧ no_shadow_method member ∧ no_assert_member member ∧
      ∃reclos. nsLookup env_cml.v (Short («dfy_» ^ name)) = SOME reclos ∧ callable_rel env_dfy.prog name reclos -/
def env_rel (env_dfy : dafny_semanticPrimitives.sem_env) (env_cml : semanticPrimitives.sem_env v) : Prop :=
  has_cons (semanticPrimitives.sem_env.c env_cml) ∧
    (∃ clos_env,
        «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml) («namespace».Short cml_int_to_string_name) =
            some (cml_int_to_string_clos clos_env) ∧
          int_to_string_env clos_env) ∧
      ∀ (name : mlstring) (member : member_decl),
        get_member name (dafny_semanticPrimitives.sem_env.prog env_dfy) = some member →
          is_fresh_member member ∧
            no_shadow_method member ∧
              no_assert_member member ∧
                ∃ reclos,
                  «namespace».nsLookup (semanticPrimitives.sem_env.v env_cml)
                        («namespace».Short (strcat (implode (lit "dfy_")) name)) =
                      some reclos ∧
                    callable_rel (dafny_semanticPrimitives.sem_env.prog env_dfy) name reclos

/- HOL4: ∀m. (∀b. val_rel m (BoolV b) (Boolv b)) ∧ (∀i. val_rel m (IntV i) (Litv (IntLit i))) ∧
      (∀s. val_rel m (StrV s) (Litv (StrLit s))) ∧
      ∀len loc loc' ty.
        FLOOKUP m loc = SOME loc' ⇒ val_rel m (ArrV len loc ty) (Conv NONE [Litv (IntLit (&len)); Loc T loc']) -/
inductive val_rel : fmap Nat Nat → value → v → Prop where
  | rule1 : ∀ (m : fmap Nat Nat) (b : Prop), val_rel m (value.BoolV b) (Boolv b)
  | rule2 : ∀ (m : fmap Nat Nat) (i : Int), val_rel m (value.IntV i) (Litv (IntLit i))
  | rule3 : ∀ (m : fmap Nat Nat) (s : mlstring), val_rel m (value.StrV s) (Litv (StrLit s))
  | rule4 : ∀ (m : fmap Nat Nat) (len loc loc' : Nat) (ty : type),
        FLOOKUP m loc = some loc' →
          val_rel m (value.ArrV len loc ty) (Conv none [Litv (IntLit (int_of_num len)), Loc True loc'])

/- HOL4: ∀m s_heap c_store.
    array_rel m s_heap c_store ⇔
    INJ (λx. m⟨x⟩) (FDOM m) 𝕌(:num) ∧ (∀i. i ∈ FDOM m ⇒ i < LENGTH s_heap) ∧
    (∀i. i ∈ FRANGE m ⇒ i < LENGTH c_store ∧ ∃vs. store_lookup i c_store = SOME (Varray vs)) ∧
    ∀loc vs ty.
      LLOOKUP s_heap loc = SOME (HArr vs ty) ⇒
      ∃loc' vs'. FLOOKUP m loc = SOME loc' ∧ store_lookup loc' c_store = SOME (Varray vs') ∧ LIST_REL (val_rel m) vs vs' -/
def array_rel (m : fmap Nat Nat) (s_heap : List heap_value) (c_store : List (store_v v)) : Prop :=
  INJ (fun x => FAPPLY m x) (FDOM m) UNIV ∧
    (∀ (i : Nat), IN i (FDOM m) → i < LENGTH s_heap) ∧
      (∀ (i : Nat), IN i (FRANGE m) → i < LENGTH c_store ∧ ∃ vs, store_lookup i c_store = some (Varray vs)) ∧
        ∀ (loc : Nat) (vs : List value) (ty : type),
          oEL loc s_heap = some (heap_value.HArr vs ty) →
            ∃ loc' vs',
              FLOOKUP m loc = some loc' ∧ store_lookup loc' c_store = some (Varray vs') ∧ LIST_REL (val_rel m) vs vs'

/- HOL4: ∀m l s_locals t_refs env_v.
    locals_rel m l s_locals t_refs env_v ⇔
    INJ (λx. l⟨x⟩) (FDOM l) 𝕌(:num) ∧ (∀i. i ∈ FRANGE l ⇒ i < LENGTH t_refs) ∧
    ∀var dfy_ov.
      ALOOKUP s_locals var = SOME dfy_ov ∧ is_fresh var ⇒
      ∃loc cml_v.
        FLOOKUP l var = SOME loc ∧ store_lookup loc t_refs = SOME (Refv cml_v) ∧
        nsLookup env_v (Short var) = SOME (Loc T loc) ∧ ∀dfy_v. dfy_ov = SOME dfy_v ⇒ val_rel m dfy_v cml_v -/
def locals_rel (m : fmap Nat Nat) (l : fmap mlstring Nat) (s_locals : List (mlstring × Option value)) (t_refs : List (store_v v)) (env_v : «namespace».namespace mlstring mlstring v) : Prop :=
  INJ (fun x => FAPPLY l x) (FDOM l) UNIV ∧
    (∀ (i : Nat), IN i (FRANGE l) → i < LENGTH t_refs) ∧
      ∀ (var : mlstring) (dfy_ov : Option value),
        ALOOKUP s_locals var = some dfy_ov ∧ is_fresh var →
          ∃ loc cml_v,
            FLOOKUP l var = some loc ∧
              store_lookup loc t_refs = some (Refv cml_v) ∧
                «namespace».nsLookup env_v («namespace».Short var) = some (Loc True loc) ∧
                  ∀ (dfy_v : value), dfy_ov = some dfy_v → val_rel m dfy_v cml_v

/- HOL4: ∀m l s t cml_env.
    state_rel m l s t cml_env ⇔ s.clock = t.clock ∧ array_rel m s.heap t.refs ∧ locals_rel m l s.locals t.refs cml_env.v -/
def state_rel {ffi : Type} (m : fmap Nat Nat) (l : fmap mlstring Nat) (s : dafny_semanticPrimitives.state) (t : semanticPrimitives.state ffi) (cml_env : semanticPrimitives.sem_env v) : Prop :=
  dafny_semanticPrimitives.state.clock s = semanticPrimitives.state.clock t ∧
    array_rel m (dafny_semanticPrimitives.state.heap s) (semanticPrimitives.state.refs t) ∧
      locals_rel m l (dafny_semanticPrimitives.state.locals s) (semanticPrimitives.state.refs t)
        (semanticPrimitives.sem_env.v cml_env)

/- HOL4: ∀t t'.
    cml_state_preserved t t' ⇔
    t'.ffi = t.ffi ∧ t'.next_type_stamp = t.next_type_stamp ∧ t'.next_exn_stamp = t.next_exn_stamp ∧
    t'.eval_state = t.eval_state -/
def cml_state_preserved {α : Type} (t : semanticPrimitives.state α) (t' : semanticPrimitives.state α) : Prop :=
  semanticPrimitives.state.ffi t' = semanticPrimitives.state.ffi t ∧
    semanticPrimitives.state.next_type_stamp t' = semanticPrimitives.state.next_type_stamp t ∧
      semanticPrimitives.state.next_exn_stamp t' = semanticPrimitives.state.next_exn_stamp t ∧
        semanticPrimitives.state.eval_state t' = semanticPrimitives.state.eval_state t

/- HOL4: (exp_res_rel m (Rval dfy_v) (Rval [cml_v]) ⇔ val_rel m dfy_v cml_v) ∧
  (exp_res_rel m (Rerr Rtimeout) (Rerr (Rabort Rtimeout_error)) ⇔ T) ∧ (exp_res_rel v0 (Rval v6) (Rval []) ⇔ F) ∧
  (exp_res_rel v0 (Rval v6) (Rval (v14::v18::v19)) ⇔ F) ∧ (exp_res_rel v0 (Rval v6) (Rerr v11) ⇔ F) ∧
  (exp_res_rel v0 (Rerr v7) (Rval v22) ⇔ F) ∧ (exp_res_rel v0 (Rerr v7) (Rerr (Rraise v26)) ⇔ F) ∧
  (exp_res_rel v0 (Rerr v7) (Rerr (Rabort Rtype_error)) ⇔ F) ∧
  (exp_res_rel v0 (Rerr Rfail) (Rerr (Rabort Rtimeout_error)) ⇔ F) ∧
  (exp_res_rel v0 (Rerr v7) (Rerr (Rabort (Rffi_error v30))) ⇔ F) -/
def exp_res_rel {α : Type} : fmap Nat Nat → exp_result value → result (List v) α → Prop
  | m, exp_result.Rval dfy_v, semanticPrimitives.Rval [cml_v] => val_rel m dfy_v cml_v
  | m, exp_result.Rerr dafny_semanticPrimitives.error_result.Rtimeout, semanticPrimitives.Rerr (Rabort Rtimeout_error) =>
    True
  | v0, exp_result.Rval v6, semanticPrimitives.Rval [] => False
  | v0, exp_result.Rval v6, semanticPrimitives.Rval (v14 :: v18 :: v19) => False
  | v0, exp_result.Rval v6, semanticPrimitives.Rerr v11 => False
  | v0, exp_result.Rerr v7, semanticPrimitives.Rval v22 => False
  | v0, exp_result.Rerr v7, semanticPrimitives.Rerr (Rraise v26) => False
  | v0, exp_result.Rerr v7, semanticPrimitives.Rerr (Rabort Rtype_error) => False
  | v0, exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail, semanticPrimitives.Rerr (Rabort Rtimeout_error) =>
    False
  | v0, exp_result.Rerr v7, semanticPrimitives.Rerr (Rabort (Rffi_error v30)) => False

/- HOL4: (exp_ress_rel m (Rval dfy_vs) (Rval cml_vs) ⇔ LIST_REL (val_rel m) dfy_vs cml_vs) ∧
  (exp_ress_rel m (Rerr Rtimeout) (Rerr (Rabort Rtimeout_error)) ⇔ T) ∧ (exp_ress_rel v0 (Rval v6) (Rerr v11) ⇔ F) ∧
  (exp_ress_rel v0 (Rerr v7) (Rval v14) ⇔ F) ∧ (exp_ress_rel v0 (Rerr v7) (Rerr (Rraise v18)) ⇔ F) ∧
  (exp_ress_rel v0 (Rerr v7) (Rerr (Rabort Rtype_error)) ⇔ F) ∧
  (exp_ress_rel v0 (Rerr Rfail) (Rerr (Rabort Rtimeout_error)) ⇔ F) ∧
  (exp_ress_rel v0 (Rerr v7) (Rerr (Rabort (Rffi_error v22))) ⇔ F) -/
def exp_ress_rel {α : Type} : fmap Nat Nat → exp_result (List value) → result (List v) α → Prop
  | m, exp_result.Rval dfy_vs, semanticPrimitives.Rval cml_vs => LIST_REL (val_rel m) dfy_vs cml_vs
  | m, exp_result.Rerr dafny_semanticPrimitives.error_result.Rtimeout, semanticPrimitives.Rerr (Rabort Rtimeout_error) =>
    True
  | v0, exp_result.Rval v6, semanticPrimitives.Rerr v11 => False
  | v0, exp_result.Rerr v7, semanticPrimitives.Rval v14 => False
  | v0, exp_result.Rerr v7, semanticPrimitives.Rerr (Rraise v18) => False
  | v0, exp_result.Rerr v7, semanticPrimitives.Rerr (Rabort Rtype_error) => False
  | v0, exp_result.Rerr dafny_semanticPrimitives.error_result.Rfail, semanticPrimitives.Rerr (Rabort Rtimeout_error) =>
    False
  | v0, exp_result.Rerr v7, semanticPrimitives.Rerr (Rabort (Rffi_error v22)) => False

/- HOL4: (stmt_res_rel Rcont (Rval v0) ⇔ T) ∧ (stmt_res_rel (Rstop Sret) (Rerr (Rraise val)) ⇔ is_ret_exn val) ∧
  (stmt_res_rel (Rstop (Serr Rtimeout)) (Rerr (Rabort Rtimeout_error)) ⇔ T) ∧ (stmt_res_rel (Rstop v8) (Rval v4) ⇔ F) ∧
  (stmt_res_rel Rcont (Rerr v5) ⇔ F) ∧ (stmt_res_rel (Rstop (Serr v16)) (Rerr (Rraise v12)) ⇔ F) ∧
  (stmt_res_rel (Rstop Sret) (Rerr (Rabort v13)) ⇔ F) ∧
  (stmt_res_rel (Rstop (Serr v18)) (Rerr (Rabort Rtype_error)) ⇔ F) ∧
  (stmt_res_rel (Rstop (Serr Rfail)) (Rerr (Rabort Rtimeout_error)) ⇔ F) ∧
  (stmt_res_rel (Rstop (Serr v18)) (Rerr (Rabort (Rffi_error v20))) ⇔ F) -/
def stmt_res_rel {α : Type} : stmt_result → result α v → Prop
  | stmt_result.Rcont, semanticPrimitives.Rval v0 => True
  | stmt_result.Rstop stop.Sret, semanticPrimitives.Rerr (Rraise val) => is_ret_exn val
  | stmt_result.Rstop (stop.Serr dafny_semanticPrimitives.error_result.Rtimeout), semanticPrimitives.Rerr (Rabort Rtimeout_error) =>
    True
  | stmt_result.Rstop v8, semanticPrimitives.Rval v4 => False
  | stmt_result.Rcont, semanticPrimitives.Rerr v5 => False
  | stmt_result.Rstop (stop.Serr v16), semanticPrimitives.Rerr (Rraise v12) => False
  | stmt_result.Rstop stop.Sret, semanticPrimitives.Rerr (Rabort v13) => False
  | stmt_result.Rstop (stop.Serr v18), semanticPrimitives.Rerr (Rabort Rtype_error) => False
  | stmt_result.Rstop (stop.Serr dafny_semanticPrimitives.error_result.Rfail), semanticPrimitives.Rerr (Rabort Rtimeout_error) =>
    False
  | stmt_result.Rstop (stop.Serr v18), semanticPrimitives.Rerr (Rabort (Rffi_error v20)) => False

/- HOL4: ∀m base t_refs t'_refs.
    store_preserve m base t_refs t'_refs ⇔
    LENGTH t_refs ≤ LENGTH t'_refs ∧
    ∀i v. i < base ∧ i ∉ m ∧ store_lookup i t_refs = SOME v ⇒ store_lookup i t'_refs = SOME v -/
def store_preserve {α : Type} (m : Nat → Prop) (base : Nat) (t_refs : List (store_v α)) (t'_refs : List (store_v α)) : Prop :=
  LENGTH t_refs ≤ LENGTH t'_refs ∧
    ∀ (i : Nat) (v : store_v α), i < base ∧ ¬IN i m ∧ store_lookup i t_refs = some v → store_lookup i t'_refs = some v

/- HOL4: ∀xs ys. store_preserve_all xs ys ⇔ store_preserve ∅ (LENGTH xs) xs ys -/
def store_preserve_all {α : Type} (xs : List (store_v α)) (ys : List (store_v α)) : Prop :=
  store_preserve EMPTY (LENGTH xs) xs ys

/- HOL4: (∀v0 ins v1 v2 v3 v4 v5 v6 v7. member_get_ins (Method v0 ins v1 v2 v3 v4 v5 v6 v7) = ins) ∧
  ∀v8 ins v9 v10 v11 v12 v13. member_get_ins (Function v8 ins v9 v10 v11 v12 v13) = ins -/
def member_get_ins : member_decl → List (mlstring × type)
  | member_decl.Method v0 ins v1 v2 v3 v4 v5 v6 v7 => ins
  | member_decl.Function v8 ins v9 v10 v11 v12 v13 => ins

/- HOL4: ∀offset ns. enumerate_from offset ns = MAPi (λi n. (n,offset + i)) ns -/
def enumerate_from {α : Type} (offset : Nat) (ns : List α) : List (α × Nat) :=
  MAPi (fun i n => (n, offset + i)) ns

/- HOL4: ∀env_v ns offset.
    add_refs_to_env env_v ns offset =
    nsAppend (alist_to_ns (REVERSE (MAP (λ(n,i). (n,Loc T i)) (enumerate_from offset ns)))) env_v -/
def add_refs_to_env (env_v : «namespace».namespace mlstring mlstring v) (ns : List mlstring) (offset : Nat) : «namespace».namespace mlstring mlstring v :=
  «namespace».nsAppend
    («namespace».alist_to_ns (REVERSE (MAP (fun (n, i) => (n, Loc True i)) (enumerate_from offset ns)))) env_v

/- HOL4: ∀ns offset. mk_locals_map ns offset = FEMPTY |++ enumerate_from offset ns -/
def mk_locals_map (ns : List mlstring) (offset : Nat) : fmap mlstring Nat :=
  FUPDATE_LIST FEMPTY (enumerate_from offset ns)

/- HOL4: ∀t_refs m m'. is_extension t_refs m m' ⇔ ∀cml_loc. cml_loc ∈ FRANGE m' ⇒ cml_loc ∈ FRANGE m ∨ LENGTH t_refs ≤ cml_loc -/
def is_extension {α β γ : Type} (t_refs : List α) (m : fmap β Nat) (m' : fmap γ Nat) : Prop :=
  ∀ (cml_loc : Nat), IN cml_loc (FRANGE m') → IN cml_loc (FRANGE m) ∨ LENGTH t_refs ≤ cml_loc

/- HOL4: ∀base t_refs l. base_at_most base t_refs l ⇔ base ≤ LENGTH t_refs ∧ ∀i. i ∈ FRANGE l ⇒ base ≤ i -/
def base_at_most {α : Type} (base : Nat) (t_refs : List α) (l : fmap mlstring Nat) : Prop :=
  base ≤ LENGTH t_refs ∧ ∀ (i : Nat), IN i (FRANGE l) → base ≤ i

/- HOL4: ∀members.
    valid_prog (Program members) ⇔
    has_main (Program members) ∧ EVERY is_fresh_member members ∧ EVERY no_shadow_method members ∧
    EVERY no_assert_member members -/
def valid_prog : program → Prop
  | program.Program members =>
    has_main (program.Program members) ∧
      EVERY is_fresh_member members ∧ EVERY no_shadow_method members ∧ EVERY no_assert_member members

/- HOL4: ∀env.
    has_basic_cons env ⇔
    nsLookup env.c (Short «True») = SOME (0,TypeStamp «True» 0 1) ∧
    nsLookup env.c (Short «False») = SOME (0,TypeStamp «False» 0 0) ∧
    nsLookup env.c (Short «[]») = SOME (0,TypeStamp «[]» list_type_num 0) ∧
    nsLookup env.c (Short «::») = SOME (2,TypeStamp «::» list_type_num 1) -/
def has_basic_cons {α : Type} (env : semanticPrimitives.sem_env α) : Prop :=
  «namespace».nsLookup (semanticPrimitives.sem_env.c env) («namespace».Short (implode (lit "True"))) =
      some (0, TypeStamp (implode (lit "True")) 0 1) ∧
    «namespace».nsLookup (semanticPrimitives.sem_env.c env) («namespace».Short (implode (lit "False"))) =
        some (0, TypeStamp (implode (lit "False")) 0 0) ∧
      «namespace».nsLookup (semanticPrimitives.sem_env.c env) («namespace».Short (implode (lit "[]"))) =
          some (0, TypeStamp (implode (lit "[]")) list_type_num 0) ∧
        «namespace».nsLookup (semanticPrimitives.sem_env.c env) («namespace».Short (implode (lit "::"))) =
          some (2, TypeStamp (implode (lit "::")) list_type_num 1)

end dafny_to_cakemlProof
