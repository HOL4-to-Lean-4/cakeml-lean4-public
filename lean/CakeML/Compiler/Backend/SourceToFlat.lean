import CakeML.Semantics.Ast
import CakeML.Compiler.Backend.FlatTicks
import CakeML.Compiler.Backend.FlatPattern
import CakeML.Prelude.Sptree

/-! Translation of CakeML `compiler/backend/source_to_flatScript.sml`.
`ast` and `flatLang` share most constructor names. Here `flatLang` is open and the source constructors are
written with a dot on the matched argument or as `ast.C`. -/

open Classical
noncomputable section
namespace source_to_flat
open HOL «namespace» backend_common flatLang
open mlstring (mlstring mlit concat)
open ast (modN conN varN type_def)

/- HOL4: Datatype:
  glob_info = NoInfo | InfoLit lit | InfoPrim num ast$op -/
inductive glob_info where
  | NoInfo : glob_info
  | InfoLit : ast.lit → glob_info
  | InfoPrim : Nat → ast.op → glob_info
  deriving Inhabited
export glob_info (NoInfo InfoLit InfoPrim)

/- HOL4: Datatype:
  var_name = Glob tra num glob_info | Local tra mlstring -/
inductive var_name where
  | Glob : tra → Nat → glob_info → var_name
  | Local : tra → mlstring → var_name
export var_name (Glob Local)

instance : Inhabited var_name := ⟨Glob .None 0 NoInfo⟩

/- HOL4: Datatype:
  environment =
    <| c : (modN, conN, ctor_id#type_group_id) namespace;
       v : (modN, varN, var_name) namespace; |> -/
structure environment where
  c : «namespace» modN conN (ctor_id × type_group_id)
  v : «namespace» modN varN var_name

instance : Inhabited environment := ⟨⟨nsEmpty, nsEmpty⟩⟩

/- HOL4: Datatype:
  environment_generation_store =
    <| next : num;
       generation : num;
       envs : environment sptree$num_map |> -/
structure environment_generation_store where
  next : Nat
  generation : Nat
  envs : HOL.num_map environment

instance : Inhabited environment_generation_store := ⟨⟨0, 0, .LN⟩⟩

/- HOL4: Datatype:
  environment_store =
    <| next : num;
       env_gens : (environment sptree$num_map) sptree$num_map |> -/
structure environment_store where
  next : Nat
  env_gens : HOL.num_map (HOL.num_map environment)

instance : Inhabited environment_store := ⟨⟨0, .LN⟩⟩

/- HOL4: compile_var t (Glob _ i _) = App t (GlobalVarLookup i) [] /\
  compile_var t (Local _ s) = Var_local t s -/
def compile_var (t : tra) : var_name → exp
  | Glob _ i _ => App t (GlobalVarLookup i) []
  | Local _ s => Var_local t s

/- HOL4: (compile_pat env (ast$Pvar v) = flatLang$Pvar v) ∧
  (compile_pat env Pany = Pany) ∧
  (compile_pat env (Plit l) = Plit l) ∧
  (compile_pat env (ast$Pcon id ps) =
    flatLang$Pcon
      (OPTION_JOIN (OPTION_MAP (nsLookup env.c) id))
      (MAP (compile_pat env) ps)) ∧
  (compile_pat env (Pref p) = Pref (compile_pat env p)) ∧
  (compile_pat env (Pas p i) = Pas (compile_pat env p) i) ∧
  (compile_pat env (Ptannot p t) = compile_pat env p) -/
def compile_pat (env : environment) : ast.pat → pat
  | .Pvar v => .Pvar v
  | .Pany => .Pany
  | .Plit l => .Plit l
  | .Pcon cn ps => .Pcon (OPTION_JOIN (OPTION_MAP (nsLookup env.c) cn)) (MAP (compile_pat env) ps)
  | .Pref p => .Pref (compile_pat env p)
  | .Pas p i => .Pas (compile_pat env p) i
  | .Ptannot p _ => compile_pat env p

/- HOL4: (pat_tups t [] = []) ∧
  (pat_tups t (x::xs) =
   let t' = mk_cons t ((LENGTH xs) + 1) in
     (x, Local t' x)::pat_tups t xs) -/
def pat_tups (t : tra) : List mlstring → List (mlstring × var_name)
  | [] => []
  | x :: xs => (x, Local (mk_cons t (LENGTH xs + 1)) x) :: pat_tups t xs

/- HOL4: astOp_to_flatOp (op : ast$op) : flatLang$op =
  case op of
  | Opderef => flatLang$El 0
  | _ => flatLang$Src op -/
def astOp_to_flatOp (o : ast.op) : op :=
  match o with
  | .Opderef => .El 0
  | _ => .Src o

/- HOL4: type_group_id_type NONE = NONE /\
  type_group_id_type (SOME (cn, NONE)) = SOME (cn, NONE) /\
  type_group_id_type (SOME (cn, (SOME (ty_id, ctors)))) = SOME (cn, SOME ty_id) -/
def type_group_id_type {α β γ : Type} : Option (α × Option (β × γ)) → Option (α × Option β)
  | none => none
  | some (cn, none) => some (cn, none)
  | some (cn, some (ty_id, _)) => some (cn, some ty_id)

/- HOL4: type_group_id_type = OPTION_MAP (I ## OPTION_MAP FST) -/
theorem type_group_id_type_MAP {α β γ : Type} :
    (type_group_id_type : Option (α × Option (β × γ)) → Option (α × Option β)) =
      OPTION_MAP (PAIR_MAP HOL.I (OPTION_MAP Prod.fst)) := by
  funext x
  rcases x with _ | ⟨a, _ | ⟨b,c⟩⟩ <;> rfl

/- HOL4: str_sep = «_» -/
def str_sep : mlstring := mlit "_"

/- HOL4: join_all_names_aux [] ys = ys ∧
  join_all_names_aux (x::xs) ys =
    case ys of [] => join_all_names_aux xs (x::ys)
    | _ => join_all_names_aux xs (x::str_sep::ys) -/
def join_all_names_aux : List mlstring → List mlstring → List mlstring
  | [], ys => ys
  | x :: xs, ys =>
    match ys with
    | [] => join_all_names_aux xs (x :: ys)
    | _ => join_all_names_aux xs (x :: str_sep :: ys)

/- HOL4: join_all_names xs =
    case xs of
    | [x] => x
    | _ => concat (join_all_names_aux xs []) -/
def join_all_names (xs : List mlstring) : mlstring :=
  match xs with
  | [x] => x
  | _ => concat (join_all_names_aux xs [])

/- HOL4: extend_env e1 e2 =
    <| v := nsAppend e1.v e2.v; c := nsAppend e1.c e2.c |> -/
def extend_env (e1 e2 : environment) : environment :=
  { v := nsAppend e1.v e2.v, c := nsAppend e1.c e2.c }

/- HOL4: open_compile_env path (env:environment) =
    case nsOpen path env.v of
    | NONE => NONE
    | SOME env_v =>
      case nsOpen path env.c of
      | NONE => NONE
      | SOME env_c => SOME <|v := env_v; c := env_c|> -/
def open_compile_env (path : List modN) (env : environment) : Option environment :=
  match nsOpen path env.v with
  | none => none
  | some env_v =>
    match nsOpen path env.c with
    | none => none
    | some env_c => some { v := env_v, c := env_c }

/- HOL4: inline_op op ⇔
    op ≠ Opapp ∧ op ≠ Eval ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq ∧
    op ≠ AallocEmpty ∧ op ≠ Env_id -/
def inline_op (op : ast.op) : Prop :=
  op ≠ .Opapp ∧ op ≠ .Eval ∧ op ≠ .ThunkOp .ForceThunk ∧ op ≠ .PtrEq ∧ op ≠ .AallocEmpty ∧ op ≠ .Env_id

/- HOL4: exp_info (e:ast$exp) =
    case e of
    | Lit (IntLit i) =>
        if small_enough_int i then InfoLit (IntLit i) else NoInfo
    | Lit (Word8 w) => InfoLit (Word8 w)
    | Fun x (App op [Var (Short x1)]) =>
        if x1 = x ∧ inline_op op then InfoPrim 1 op else NoInfo
    | Fun x (Fun y (App op [Var (Short x1); Var (Short y1)])) =>
        if x1 = x ∧ y1 = y ∧ x ≠ y ∧ inline_op op then InfoPrim 2 op
        else NoInfo
    | Fun x (Fun y (Fun z (App op [Var (Short x1); Var (Short y1);
                                   Var (Short z1)]))) =>
        if x1 = x ∧ y1 = y ∧ z1 = z ∧ ALL_DISTINCT [x; y; z] ∧ inline_op op
        then InfoPrim 3 op
        else NoInfo
    | _ => NoInfo -/
def exp_info (e : ast.exp) : glob_info :=
  match e with
  | .Lit (.IntLit i) => if small_enough_int i then InfoLit (.IntLit i) else NoInfo
  | .Lit (.Word8 w) => InfoLit (.Word8 w)
  | .Fun x (.App op [.Ident (.Short x1)]) => if x1 = x ∧ inline_op op then InfoPrim 1 op else NoInfo
  | .Fun x (.Fun y (.App op [.Ident (.Short x1), .Ident (.Short y1)])) =>
    if x1 = x ∧ y1 = y ∧ x ≠ y ∧ inline_op op then InfoPrim 2 op else NoInfo
  | .Fun x (.Fun y (.Fun z (.App op [.Ident (.Short x1), .Ident (.Short y1), .Ident (.Short z1)]))) =>
    if x1 = x ∧ y1 = y ∧ z1 = z ∧ ALL_DISTINCT [x, y, z] ∧ inline_op op then InfoPrim 3 op else NoInfo
  | _ => NoInfo

/- HOL4: tick_n (n:num) e = if n = 0 then e else flatLang$Tick None (tick_n (n - 1) e) -/
def tick_n : Nat → exp → exp
  | 0, e => e
  | n + 1, e => Tick .None (tick_n n e)

/- HOL4: (dest_prim_call (env:environment) k (Var f) =
     case nsLookup env.v f of
     | SOME (Glob _ _ (InfoPrim n p)) => if n = k then SOME (p, n) else NONE
     | _ => NONE) ∧
  (dest_prim_call env k (App op cs) =
     case cs of
     | [c; _] => if op = Opapp ∧ k < 3 then dest_prim_call env (k + 1) c else NONE
     | _ => NONE) ∧
  (dest_prim_call env k _ = NONE) -/
def dest_prim_call (env : environment) (k : Nat) : ast.exp → Option (ast.op × Nat)
  | .Ident f =>
    match nsLookup env.v f with
    | some (Glob _ _ (InfoPrim n p)) => if n = k then some (p, n) else none
    | _ => none
  | .App op [c, _] => if op = .Opapp ∧ k < 3 then dest_prim_call env (k + 1) c else none
  | _ => none

/- HOL4: dest_inline env op es =
    if op = Opapp then
      case es of
      | [c; _] => dest_prim_call env 1 c
      | _ => NONE
    else NONE -/
def dest_inline (env : environment) (op : ast.op) (es : List ast.exp) : Option (ast.op × Nat) :=
  if op = .Opapp then
    match es with
    | [c, _] => dest_prim_call env 1 c
    | _ => none
  else none

/- HOL4: (dest_call (flatLang$App _ _ [f; x]) = SOME (f, x)) ∧
  (dest_call _ = NONE) -/
def dest_call : exp → Option (exp × exp)
  | .App _ _ [f, x] => some (f, x)
  | _ => none

/- HOL4: inline_app p (n:num) xs =
    case xs of
    | [c; x3] =>
        if n = 1 then App None (astOp_to_flatOp p) [tick_n 1 x3] else
        (case dest_call c of
         | NONE => App None (Src Opapp) xs
         | SOME (c1, x2) =>
           if n = 2 then App None (astOp_to_flatOp p) [tick_n 2 x2; x3] else
           case dest_call c1 of
           | NONE => App None (Src Opapp) xs
           | SOME (_, x1) =>
               App None (astOp_to_flatOp p) [tick_n 3 x1; x2; x3])
    | _ => App None (Src Opapp) xs -/
def inline_app (p : ast.op) (n : Nat) (xs : List exp) : exp :=
  match xs with
  | [c, x3] =>
    if n = 1 then App .None (astOp_to_flatOp p) [tick_n 1 x3]
    else
      match dest_call c with
      | none => App .None (Src .Opapp) xs
      | some (c1, x2) =>
        if n = 2 then App .None (astOp_to_flatOp p) [tick_n 2 x2, x3]
        else
          match dest_call c1 with
          | none => App .None (Src .Opapp) xs
          | some (_, x1) => App .None (astOp_to_flatOp p) [tick_n 3 x1, x2, x3]
  | _ => App .None (Src .Opapp) xs

/- HOL4: (compile_exp (t:mlstring list) (env:environment) (Raise e) =
    Raise None (compile_exp t env e)) ∧
  (compile_exp t env (Handle e pes) =
    Handle None (compile_exp t env e) (compile_pes t env pes)) ∧
  (compile_exp t env (ast$Lit l) = flatLang$Lit None l) ∧
  (compile_exp t env (Con cn es) =
    Con None (OPTION_JOIN (OPTION_MAP (type_group_id_type o nsLookup env.c) cn))
          (compile_exps t env es)) ∧
  (compile_exp t env (Var x) =
    case nsLookup env.v x of
    | NONE => Var_local None «» (* Can't happen *)
    | SOME (Glob _ _ (InfoLit l)) => Lit None l
    | SOME x => compile_var None x) ∧
  (compile_exp t env (Fun x e) =
    Fun (join_all_names t) x
      (compile_exp t (env with v := nsBind x (Local None x) env.v) e)) ∧
  (compile_exp t env (ast$App op es) =
    case dest_inline env op es of
    | SOME (p, n) => inline_app p n (compile_exps t env es)
    | NONE =>
    if op = AallocEmpty then
      FOLDR (Let None NONE) (flatLang$App None (Src Aalloc) [Lit None (IntLit (&0));
                                                       Lit None (IntLit (&0))])
        (REVERSE (compile_exps t env es))
    else
    if op = Eval then
      flatLang$Mat None (Con None NONE (compile_exps t env es))
        [(Pcon NONE [Pany; Pany; Pany; Pany; Pvar «bytes»; Pvar «words»],
            flatLang$Let None NONE (flatLang$App None (Src Eval)
                    (MAP (Var_local None) [«bytes»; «words»]))
                (Let None (SOME «r») (App None (GlobalVarLookup 0) [])
                    (flatLang$App None (El 0) [Var_local None «r»])))]
    else
    if op = Env_id then (case es of
      | [_] => (case compile_exps t env es of
                | x::xs => x
                | _ => Var_local None «» (* Can't happen *))
      (* possible only if one of es raises an exception *)
      | _ => App None (El 0) (compile_exps t env es)
      )
    else
      flatLang$App None (astOp_to_flatOp op) (compile_exps t env es)) ∧
  (compile_exp t env (Log lop e1 e2) =
      case lop of
      | Andalso =>
        If None
           (compile_exp t env e1)
           (compile_exp t env e2)
           (Bool None F)
      | Orelse =>
        If None
           (compile_exp t env e1)
           (Bool None T)
           (compile_exp t env e2)) ∧
  (compile_exp t env (If e1 e2 e3) =
    If None
       (compile_exp t env e1)
       (compile_exp t env e2)
       (compile_exp t env e3)) ∧
  (compile_exp t env (Mat e pes) =
    Mat None (compile_exp t env e) (compile_pes t env pes)) ∧
  (compile_exp t env (Let (SOME x) e1 e2) =
      Let None (SOME x) (compile_exp (x::t) env e1)
        (compile_exp t (env with v := nsBind x (Local None x) env.v) e2)) ∧
  (compile_exp t env (Let NONE e1 e2) =
    Let None NONE (compile_exp t env e1) (compile_exp t env e2)) ∧
  (compile_exp t env (ast$Letrec funs e) =
    let fun_names = MAP FST funs in
    let new_env = nsBindList (MAP (\x. (x, Local None x)) fun_names) env.v in
      flatLang$Letrec (join_all_names t) (compile_funs t (env with v := new_env) funs)
               (compile_exp t (env with v := new_env) e)) ∧
  (compile_exp t env (Tannot e _) = compile_exp t env e) ∧
  (* When encountering a Lannot, we update the trace we are passing *)
  (compile_exp t env (Lannot e _) = compile_exp t env e) ∧
  (* Assert can only raise a type error, so it compiles as its body *)
  (compile_exp t env (Assert e _) = compile_exp t env e) ∧
  (compile_exp t env (Open path e) =
    case open_compile_env path env of
    | NONE => Var_local None «» (* Unreachable for a well-typed open. *)
    | SOME opened => compile_exp t (extend_env opened env) e) ∧
  (compile_exps t env [] = []) ∧
  (compile_exps t env (e::es) =
     compile_exp t env e :: compile_exps t env es) ∧
  (compile_pes t env [] = []) ∧
  (compile_pes t env ((p,e)::pes) =
    let pbs = pat_bindings p in
    let pts = pat_tups None pbs in
    (compile_pat env p, compile_exp t (env with v := nsBindList pts env.v) e)
    :: compile_pes t env pes) ∧
  (compile_funs t env [] = []) ∧
  (compile_funs t env ((f,x,e)::funs) =
    (f,x,compile_exp (f::t) (env with v := nsBind x (Local None x) env.v) e) ::
    compile_funs t env funs) -/
mutual
def compile_exp (t : List mlstring) (env : environment) : ast.exp → exp
  | .Raise e => Raise .None (compile_exp t env e)
  | .Handle e pes => Handle .None (compile_exp t env e) (compile_pes t env pes)
  | .Lit l => Lit .None l
  | .Con cn es =>
    Con .None (OPTION_JOIN (OPTION_MAP (type_group_id_type ∘ nsLookup env.c) cn)) (compile_exps t env es)
  | .Ident x =>
    match nsLookup env.v x with
    | none => Var_local .None (mlit "")
    | some (Glob _ _ (InfoLit l)) => Lit .None l
    | some x => compile_var .None x
  | .Fun x e =>
    Fun (join_all_names t) x (compile_exp t { env with v := nsBind x (Local .None x) env.v } e)
  | .App op es =>
    match dest_inline env op es with
    | some (p, n) => inline_app p n (compile_exps t env es)
    | none =>
      if op = .AallocEmpty then
        FOLDR (Let .None none)
          (App .None (Src .Aalloc) [Lit .None (.IntLit 0), Lit .None (.IntLit 0)])
          (REVERSE (compile_exps t env es))
      else if op = .Eval then
        Mat .None (Con .None none (compile_exps t env es))
          [(.Pcon none [.Pany, .Pany, .Pany, .Pany, .Pvar (mlit "bytes"), .Pvar (mlit "words")],
            Let .None none
              (App .None (Src .Eval) (MAP (Var_local .None) [mlit "bytes", mlit "words"]))
              (Let .None (some (mlit "r")) (App .None (GlobalVarLookup 0) [])
                (App .None (.El 0) [Var_local .None (mlit "r")])))]
      else if op = .Env_id then
        match es, compile_exps t env es with
        | [_], x :: _ => x
        | [_], [] => Var_local .None (mlit "")
        | _, ces => App .None (.El 0) ces
      else App .None (astOp_to_flatOp op) (compile_exps t env es)
  | .Log lop e1 e2 =>
    match lop with
    | .Andalso => If .None (compile_exp t env e1) (compile_exp t env e2) (Bool .None False)
    | .Orelse => If .None (compile_exp t env e1) (Bool .None True) (compile_exp t env e2)
  | .If e1 e2 e3 => If .None (compile_exp t env e1) (compile_exp t env e2) (compile_exp t env e3)
  | .Mat e pes => Mat .None (compile_exp t env e) (compile_pes t env pes)
  | .Let (some x) e1 e2 =>
    Let .None (some x) (compile_exp (x :: t) env e1)
      (compile_exp t { env with v := nsBind x (Local .None x) env.v } e2)
  | .Let none e1 e2 => Let .None none (compile_exp t env e1) (compile_exp t env e2)
  | .Letrec funs e =>
    let fun_names := MAP Prod.fst funs
    let new_env := nsBindList (MAP (fun x => (x, Local .None x)) fun_names) env.v
    Letrec (join_all_names t) (compile_funs t { env with v := new_env } funs)
      (compile_exp t { env with v := new_env } e)
  | .Tannot e _ => compile_exp t env e
  | .Lannot e _ => compile_exp t env e
  | .Assert e _ => compile_exp t env e
  | .Open path e =>
    match open_compile_env path env with
    | none => Var_local .None (mlit "")
    | some opened => compile_exp t (extend_env opened env) e
termination_by e => sizeOf e

def compile_exps (t : List mlstring) (env : environment) : List ast.exp → List exp
  | [] => []
  | e :: es => compile_exp t env e :: compile_exps t env es
termination_by es => sizeOf es

def compile_pes (t : List mlstring) (env : environment) : List (ast.pat × ast.exp) → List (pat × exp)
  | [] => []
  | (p, e) :: pes =>
    let pbs := ast.pat_bindings p
    let pts := pat_tups .None pbs
    (compile_pat env p, compile_exp t { env with v := nsBindList pts env.v } e) :: compile_pes t env pes
termination_by pes => sizeOf pes

def compile_funs (t : List mlstring) (env : environment) :
    List (varN × varN × ast.exp) → List (varN × varN × exp)
  | [] => []
  | (f, x, e) :: funs =>
    (f, x, compile_exp (f :: t) { env with v := nsBind x (Local .None x) env.v } e) ::
      compile_funs t env funs
termination_by funs => sizeOf funs
end

/- HOL4: !env es es'.
    compile_exps t env (es ++ es') =
    compile_exps t env es ++ compile_exps t env es' -/
theorem compile_exps_append {t : List mlstring} :
    ∀ (env : environment) (es es' : List ast.exp),
      compile_exps t env (es ++ es') = compile_exps t env es ++ compile_exps t env es' := by
  intro env es es'
  induction es <;> simp_all [compile_exps]

/- HOL4: !env es.
    compile_exps t env (REVERSE es) = REVERSE (compile_exps t env es) -/
theorem compile_exps_reverse {t : List mlstring} :
    ∀ (env : environment) (es : List ast.exp),
      compile_exps t env (REVERSE es) = REVERSE (compile_exps t env es) := by
  intro env es
  induction es <;> simp_all [REVERSE, compile_exps_append, compile_exps]

/- HOL4: !env funs.
    compile_funs t env funs =
      MAP (\(f,x,e). (f,x,compile_exp
        (f::t) (env with v := nsBind x (Local None x) env.v) e)) funs -/
theorem compile_funs_map {t : List mlstring} :
    ∀ (env : environment) (funs : List (varN × varN × ast.exp)),
      compile_funs t env funs =
        MAP (fun (f, x, e) =>
          (f, x, compile_exp (f :: t) { env with v := nsBind x (Local .None x) env.v } e)) funs := by
  intro env funs
  induction funs with
  | nil => simp [MAP, compile_funs]
  | cons a xs ih =>
    obtain ⟨f,x,e⟩ := a
    simp [MAP, compile_funs, ih]

/- HOL4: !funs.
    (MAP (λ(x,y,z). x) funs)
    =
    (MAP (λ(x,y,z). x) (compile_funs t env funs)) -/
theorem compile_funs_dom {t : List mlstring} {env : environment} :
    ∀ funs : List (varN × varN × ast.exp),
      MAP (fun (x, _, _) => x) funs = MAP (fun (x, _, _) => x) (compile_funs t env funs) := by
  intro funs
  simp [compile_funs_map, MAP, Function.comp_def]

/- HOL4: om_tra = Cons orphan_trace 1 -/
def om_tra : tra := .Cons orphan_trace 1

/- HOL4: (alloc_defs n next [] = []) ∧
  (alloc_defs n next (x::xs) =
    (x, Glob om_tra next NoInfo) :: alloc_defs (n + 1) (next + 1) xs) -/
def alloc_defs {α : Type} (n next : Nat) : List α → List (α × var_name)
  | [] => []
  | x :: xs => (x, Glob om_tra next NoInfo) :: alloc_defs (n + 1) (next + 1) xs

/- HOL4: !n next l. MAP FST (alloc_defs n next l) = l -/
theorem fst_alloc_defs {α : Type} :
    ∀ (n next : Nat) (l : List α), MAP Prod.fst (alloc_defs n next l) = l := by
  intro n next l
  induction l generalizing n next <;> simp_all [MAP, alloc_defs]

/- HOL4: !m n l1 l2.
     alloc_defs m n (l1++l2) =
     alloc_defs m n l1 ++ alloc_defs (m + LENGTH l1) (n + LENGTH l1) l2 -/
theorem alloc_defs_append {α : Type} :
    ∀ (m n : Nat) (l1 l2 : List α),
      alloc_defs m n (l1 ++ l2) =
        alloc_defs m n l1 ++ alloc_defs (m + LENGTH l1) (n + LENGTH l1) l2 := by
  intro m n l1 l2
  induction l1 generalizing m n <;> simp_all [alloc_defs, LENGTH, Nat.add_comm, Nat.add_left_comm]

/- HOL4: (make_varls n t idx [] = Con None NONE []) ∧
  (make_varls n t idx [x] = App None (GlobalVarInit idx) [Var_local None x])
  /\
  (make_varls n (t:tra) idx (x::xs) =
      Let None NONE (App None (GlobalVarInit idx) [Var_local None x])
        (make_varls (n+1) None (idx + 1) xs):flatLang$exp) -/
def make_varls (n : Nat) (t : tra) (idx : Nat) : List varN → exp
  | [] => Con .None none []
  | [x] => App .None (GlobalVarInit idx) [Var_local .None x]
  | x :: y :: xs =>
    Let .None none (App .None (GlobalVarInit idx) [Var_local .None x])
      (make_varls (n + 1) .None (idx + 1) (y :: xs))

/- HOL4: empty_env = <| v := nsEmpty; c := nsEmpty |> -/
def empty_env : environment := { v := nsEmpty, c := nsEmpty }

/- HOL4: lift_env mn e = <| v := nsLift mn e.v; c := nsLift mn e.c |> -/
def lift_env (mn : modN) (e : environment) : environment := { v := nsLift mn e.v, c := nsLift mn e.c }

/- HOL4: Datatype:
  next_indices = <| vidx : num; tidx : num; eidx : num |> -/
structure next_indices where
  vidx : Nat
  tidx : Nat
  eidx : Nat
  deriving Inhabited

/- HOL4: lookup_inc i t =
    case sptree$lookup i t of
    | NONE => (0, sptree$insert i 1 t)
    | SOME n => (n, sptree$insert i (n+1) t) -/
def lookup_inc (i : Nat) (t : spt Nat) : Nat × spt Nat :=
  match sptree.lookup i t with
  | none => (0, sptree.insert i 1 t)
  | some n => (n, sptree.insert i (n + 1) t)

/- HOL4: (alloc_tags1 [] = (nsEmpty, LN, [])) ∧
  (alloc_tags1 ((cn, ts) :: ctors) =
    let (ns, cids, tag_list) = alloc_tags1 ctors in
    let arity = LENGTH ts in
    let (tag, new_cids) = lookup_inc (if arity = 0 then 0 else 1) cids in
      (nsBind cn tag ns, new_cids, (tag, arity) :: tag_list)) -/
def alloc_tags1 {μ β γ : Type} :
    List (β × List γ) → «namespace» μ β Nat × spt Nat × List (Nat × Nat)
  | [] => (nsEmpty, .LN, [])
  | (cn, ts) :: ctors =>
    let r := alloc_tags1 ctors
    let arity := LENGTH ts
    let s := lookup_inc (if arity = 0 then 0 else 1) r.2.1
    (nsBind cn s.1 r.1, s.2, (s.1, arity) :: r.2.2)

/- HOL4: alloc_tags tid ctors =
    let (con_ns, cid_spt, tag_list) = alloc_tags1 (REVERSE ctors) in
    let data = SOME (tid, REVERSE tag_list) in
    (nsMap (\tag. (tag, data)) con_ns, cid_spt) -/
def alloc_tags {τ μ β γ : Type} (tid : τ) (ctors : List (β × List γ)) :
    «namespace» μ β (Nat × Option (τ × List (Nat × Nat))) × spt Nat :=
  let r := alloc_tags1 (REVERSE ctors)
  let data := some (tid, REVERSE r.2.2)
  (nsMap (fun tag => (tag, data)) r.1, r.2.1)

/- HOL4: env_id_tuple gen id = Con None NONE
    [Lit None (IntLit (& gen)); Lit None (IntLit (& id))] -/
def env_id_tuple (gen id : Nat) : exp :=
  Con .None none [Lit .None (.IntLit (Int.ofNat gen)), Lit .None (.IntLit (Int.ofNat id))]

/- HOL4: simple_dlet p e =
    case p of
    | ast$Pvar pv => (case e of ast$Ident v => SOME (pv,v) | _ => NONE)
    | _ => NONE -/
def simple_dlet (p : ast.pat) (e : ast.exp) : Option (varN × id modN varN) :=
  match p with
  | .Pvar pv =>
    match e with
    | .Ident v => some (pv, v)
    | _ => none
  | _ => none

/- HOL4: (compile_decs (t:mlstring list) n next env envs [ast$Dlet locs p e] =
     case simple_dlet p e of
     | SOME (pv,v) =>
         (case nsLookup env.v v of
          | SOME (Glob t i k) =>
                 (n, next, <| v := alist_to_ns [(pv, Glob t i k)]; c := nsEmpty |>, envs, [])
          | _ => (n, next, <| v := nsEmpty; c := nsEmpty |>, envs, []))
     | NONE =>
         let n' = n + 4 in
         let xs = REVERSE (pat_bindings p) in
         let e' = compile_exp (xs++t) env e in
         let l = LENGTH xs in
         let n'' = n' + l in
           (n'', (next with vidx := next.vidx + l),
            <| v := alist_to_ns (case (p, alloc_defs n' next.vidx xs) of
                                 | (Pvar _, [(x, Glob t i _)]) =>
                                     [(x, Glob t i (exp_info e))]
                                 | (_, defs) => defs);
               c := nsEmpty |>,
            envs,
            [Mat None e'
               [(compile_pat env p, make_varls 0 None next.vidx xs)]])) ∧
  (compile_decs t n next env envs [ast$Dletrec locs funs] =
     let fun_names = MAP FST funs in
     let new_env = nsBindList (MAP (\x. (x, Local None x)) fun_names) env.v in
     let flat_funs = compile_funs t (env with v := new_env) funs in
     let n' = n + 1 in
     let env' = <| v := alist_to_ns (alloc_defs n' next.vidx (REVERSE fun_names));
                   c := nsEmpty |> in
       (n' + LENGTH funs, (next with vidx := next.vidx + LENGTH funs),
        env', envs,
        [(flatLang$Letrec (join_all_names t) flat_funs
           (make_varls 0 None next.vidx (REVERSE fun_names)))])) /\
  (compile_decs t n next env envs [Dtype locs type_def] =
    let new_env = MAPi (\tid (_,_,constrs). alloc_tags (next.tidx + tid) constrs) type_def in
     (n, (next with tidx := next.tidx + LENGTH type_def),
      [HOL4 proof text removed]
         c := FOLDL (\ns (l,cids). nsAppend l ns) nsEmpty new_env |>,
      envs,
      [])) ∧
  (compile_decs _ n next env envs [Dtabbrev locs tvs tn t] =
     (n, next, empty_env, envs, [])) ∧
  (compile_decs t n next env envs [Dexn locs cn ts] =
     (n, (next with eidx := next.eidx + 1),
      <| v := nsEmpty; c := nsSing cn (next.eidx, NONE) |>,
      envs,
      [])) ∧
  (compile_decs t n next env envs [Dopen locs path] =
     case open_compile_env path env of
     | NONE => (n, next, empty_env, envs, [])
     | SOME opened => (n, next, opened, envs, [])) ∧
  (compile_decs t n next env envs [Dmod mn ds] =
     let (n', next', new_env, envs', ds') = compile_decs (mn::t) n next env envs ds in
       (n', next', (lift_env mn new_env), envs', ds')) ∧
  (compile_decs t n next env envs [Dlocal lds ds] =
     let (n', next1, new_env1, envs', lds') = compile_decs t n next env envs lds in
     let (n'', next2, new_env2, envs'', ds') = compile_decs t n' next1
        (extend_env new_env1 env) envs' ds
     in (n'', next2, new_env2, envs'', lds'++ds')) ∧
  (compile_decs t n next env envs [Denv nenv] =
     (n + 1, next with vidx := next.vidx + 1,
        <| v := nsBind nenv (Glob None next.vidx NoInfo) nsEmpty; c := nsEmpty |>,
        envs with <| next := envs.next + 1;
            envs := insert envs.next env envs.envs |>,
        [(App None (GlobalVarInit next.vidx)
            [env_id_tuple envs.generation envs.next])])) ∧
  (compile_decs t n next env envs [] =
    (n, next, empty_env, envs, [])) ∧
  (compile_decs t n next env envs (d::ds) =
     let (n', next1, new_env1, envs1, d') = compile_decs t n next env envs [d] in
     let (n'', next2, new_env2, envs2, ds') =
       compile_decs t n' next1 (extend_env new_env1 env) envs1 ds
     in
       (n'', next2, extend_env new_env2 new_env1, envs2, d'++ds'))

The singleton clauses cover every constructor of `dec`, so the last clause applies to lists of length two
or more. -/
def compile_decs (t : List mlstring) (n : Nat) (next : next_indices) (env : environment)
    (envs : environment_generation_store) :
    List ast.dec → Nat × next_indices × environment × environment_generation_store × List exp
  | [.Dlet _ p e] =>
    match simple_dlet p e with
    | some (pv, v) =>
      match nsLookup env.v v with
      | some (Glob t i k) => (n, next, { v := alist_to_ns [(pv, Glob t i k)], c := nsEmpty }, envs, [])
      | _ => (n, next, { v := nsEmpty, c := nsEmpty }, envs, [])
    | none =>
      let n' := n + 4
      let xs := REVERSE (ast.pat_bindings p)
      let e' := compile_exp (xs ++ t) env e
      let l := LENGTH xs
      let n'' := n' + l
      (n'', { next with vidx := next.vidx + l },
        { v := alist_to_ns
            (match p, alloc_defs n' next.vidx xs with
              | .Pvar _, [(x, Glob t i _)] => [(x, Glob t i (exp_info e))]
              | _, defs => defs)
          c := nsEmpty },
        envs, [Mat .None e' [(compile_pat env p, make_varls 0 .None next.vidx xs)]])
  | [.Dletrec _ funs] =>
    let fun_names := MAP Prod.fst funs
    let new_env := nsBindList (MAP (fun x => (x, Local .None x)) fun_names) env.v
    let flat_funs := compile_funs t { env with v := new_env } funs
    let n' := n + 1
    let env' : environment :=
      { v := alist_to_ns (alloc_defs n' next.vidx (REVERSE fun_names)), c := nsEmpty }
    (n' + LENGTH funs, { next with vidx := next.vidx + LENGTH funs }, env', envs,
      [Letrec (join_all_names t) flat_funs (make_varls 0 .None next.vidx (REVERSE fun_names))])
  | [.Dtype _ type_def] =>
    let new_env := MAPi (fun tid q => alloc_tags (next.tidx + tid) q.2.2) type_def
    (n, { next with tidx := next.tidx + LENGTH type_def },
      { v := nsEmpty, c := FOLDL (fun ns p => nsAppend p.1 ns) nsEmpty new_env }, envs, [])
  | [.Dtabbrev _ _ _ _] => (n, next, empty_env, envs, [])
  | [.Dexn _ cn _] =>
    (n, { next with eidx := next.eidx + 1 }, { v := nsEmpty, c := nsSing cn (next.eidx, none) }, envs, [])
  | [.Dopen _ path] =>
    match open_compile_env path env with
    | none => (n, next, empty_env, envs, [])
    | some opened => (n, next, opened, envs, [])
  | [.Dmod mn ds] =>
    match compile_decs (mn :: t) n next env envs ds with
    | (n', next', new_env, envs', ds') => (n', next', lift_env mn new_env, envs', ds')
  | [.Dlocal lds ds] =>
    match compile_decs t n next env envs lds with
    | (n', next1, new_env1, envs', lds') =>
      match compile_decs t n' next1 (extend_env new_env1 env) envs' ds with
      | (n'', next2, new_env2, envs'', ds') => (n'', next2, new_env2, envs'', lds' ++ ds')
  | [.Denv nenv] =>
    (n + 1, { next with vidx := next.vidx + 1 },
      { v := nsBind nenv (Glob .None next.vidx NoInfo) nsEmpty, c := nsEmpty },
      { envs with next := envs.next + 1, envs := sptree.insert envs.next env envs.envs },
      [App .None (GlobalVarInit next.vidx) [env_id_tuple envs.generation envs.next]])
  | [] => (n, next, empty_env, envs, [])
  | d :: d2 :: ds =>
    match compile_decs t n next env envs [d] with
    | (n', next1, new_env1, envs1, d') =>
      match compile_decs t n' next1 (extend_env new_env1 env) envs1 (d2 :: ds) with
      | (n'', next2, new_env2, envs2, ds') => (n'', next2, extend_env new_env2 new_env1, envs2, d' ++ ds')
termination_by ds => sizeOf ds
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have h : 0 < sizeOf d2 := by cases d2 <;> simp <;> omega
       simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]
       omega)

/- HOL4: Datatype:
  config = <| next : next_indices
            ; mod_env : environment
            ; pattern_cfg : flat_pattern$config
            ; envs : environment_store
            |> -/
structure config where
  next : next_indices
  mod_env : environment
  pattern_cfg : flat_pattern.config
  envs : environment_store
  deriving Inhabited

/- HOL4: empty_config =
    <| next := <| vidx := 0; tidx := 0; eidx := 0 |>;
        mod_env := empty_env;
        pattern_cfg := flat_pattern$init_config 0;
        envs := <| next := 0; env_gens := LN |>
    |> -/
def empty_config : config :=
  { next := { vidx := 0, tidx := 0, eidx := 0 }
    mod_env := empty_env
    pattern_cfg := flat_pattern.init_config 0
    envs := { next := 0, env_gens := .LN } }

/- HOL4: compile_flat pcfg p = MAP (flat_pattern$compile_dec pcfg) (flat_ticks$remove_ticks_decs p) -/
def compile_flat (pcfg : flat_pattern.config) (p : List exp) : List exp :=
  MAP (flat_pattern.compile_dec pcfg) (flat_ticks.remove_ticks_decs p)

/- HOL4: glob_alloc next c =
      (Let om_tra NONE
        (App om_tra
          (GlobalVarAlloc (next.vidx - c.next.vidx)) [])
        (flatLang$Con om_tra NONE [])) -/
def glob_alloc (next : next_indices) (c : config) : exp :=
  Let om_tra none (App om_tra (GlobalVarAlloc (next.vidx - c.next.vidx)) []) (Con om_tra none [])

/- HOL4: alloc_env_ref = (App None (GlobalVarInit 0)
    [App None (Src Opref) [Con None NONE []]]) -/
def alloc_env_ref : exp :=
  App .None (GlobalVarInit 0) [App .None (Src .Opref) [Con .None none []]]

/- HOL4: compile_prog c p =
    let next = c.next with <| vidx := c.next.vidx + 1 |> in
    let envs = <| next := 0; generation := c.envs.next; envs := LN |> in
    let (_,next,e,gen,p') = compile_decs [] 1n next c.mod_env envs p in
    let envs2 = <| next := c.envs.next + 1;
        env_gens := insert c.envs.next gen.envs c.envs.env_gens |> in
    (c with <| next := next; envs := envs2; mod_env := e |>,
        glob_alloc next c :: alloc_env_ref :: p') -/
def compile_prog (c : config) (p : List ast.dec) : config × List exp :=
  let next : next_indices := { c.next with vidx := c.next.vidx + 1 }
  let envs : environment_generation_store := { next := 0, generation := c.envs.next, envs := .LN }
  match compile_decs [] 1 next c.mod_env envs p with
  | (_, next, e, gen, p') =>
    let envs2 : environment_store :=
      { next := c.envs.next + 1, env_gens := sptree.insert c.envs.next gen.envs c.envs.env_gens }
    ({ c with next := next, envs := envs2, mod_env := e }, glob_alloc next c :: alloc_env_ref :: p')

/- HOL4: lookup_env_id env_id envs = case lookup (FST env_id) envs.env_gens of
  | NONE => empty_env
  | SOME gen => (case lookup (SND env_id) gen of
    | NONE => empty_env
    | SOME env => env
  ) -/
def lookup_env_id (env_id : Nat × Nat) (envs : environment_store) : environment :=
  match sptree.lookup env_id.1 envs.env_gens with
  | none => empty_env
  | some gen =>
    match sptree.lookup env_id.2 gen with
    | none => empty_env
    | some env => env

/- HOL4: store_env_id gen id =
    Let None (SOME «r») (flatLang$App None (GlobalVarLookup 0) [])
      (App None (Src Opassign) [Var_local None «r»; env_id_tuple gen id]) -/
def store_env_id (gen id : Nat) : exp :=
  Let .None (some (mlit "r")) (App .None (GlobalVarLookup 0) [])
    (App .None (Src .Opassign) [Var_local .None (mlit "r"), env_id_tuple gen id])

/- HOL4: inc_compile_prog env_id c p =
    let env = lookup_env_id env_id c.envs in
    let envs = <| next := 0; generation := c.envs.next; envs := LN |> in
    let (_,next,e,gen,p') = compile_decs [] 1n c.next env envs p in
    let gen_envs = insert gen.next (extend_env e env) gen.envs in
    let envs2 = <| next := c.envs.next + 1;
        env_gens := insert c.envs.next gen_envs c.envs.env_gens |> in
    (c with <| next := next; envs := envs2 |>,
        glob_alloc next c :: p' ++ [store_env_id gen.generation gen.next]) -/
def inc_compile_prog (env_id : Nat × Nat) (c : config) (p : List ast.dec) : config × List exp :=
  let env := lookup_env_id env_id c.envs
  let envs : environment_generation_store := { next := 0, generation := c.envs.next, envs := .LN }
  match compile_decs [] 1 c.next env envs p with
  | (_, next, e, gen, p') =>
    let gen_envs := sptree.insert gen.next (extend_env e env) gen.envs
    let envs2 : environment_store :=
      { next := c.envs.next + 1, env_gens := sptree.insert c.envs.next gen_envs c.envs.env_gens }
    ({ c with next := next, envs := envs2 },
      glob_alloc next c :: p' ++ [store_env_id gen.generation gen.next])

/- HOL4: compile c p =
    let (c', p') = compile_prog c p in
    let p' = compile_flat c'.pattern_cfg p' in
      (c', p') -/
def compile (c : config) (p : List ast.dec) : config × List exp :=
  match compile_prog c p with
  | (c', p') => (c', compile_flat c'.pattern_cfg p')

/- HOL4: inc_compile env_id c p =
    let (c', p') = inc_compile_prog env_id c p in
    let p' = compile_flat c'.pattern_cfg p' in
      (c', p') -/
def inc_compile (env_id : Nat × Nat) (c : config) (p : List ast.dec) : config × List exp :=
  match inc_compile_prog env_id c p with
  | (c', p') => (c', compile_flat c'.pattern_cfg p')

end source_to_flat
