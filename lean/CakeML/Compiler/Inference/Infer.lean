import CakeML.Compiler.Inference.Unify
import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.PatternMatches
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Translator.Monadic.MonadBase.MlMonadBase

noncomputable section
open Classical

namespace infer
open HOL ast mlstring typeSystem infer_t ml_monadBase «namespace»

private abbrev Action (σ ε α : Type) := M σ α ε

local instance {σ ε : Type} : Monad (Action σ ε) where
  pure := st_ex_return
  bind := st_ex_bind

/- HOL4: Type err_var = (type_of ``primTypes$prim_tenv.t``) -/
abbrev err_var := tenv_abbrev

/- HOL4: loc_err_info = <| loc : locs option ;
                    err : err_var |> -/
structure loc_err_info where
  loc : Option ast.locs
  err : err_var
  deriving Inhabited

private abbrev Diagnostic := Option ast.locs × mlstring

/- HOL4: (failwith : loc_err_info -> α -> (β, γ, (locs option # α)) M) l msg =
    (\s. (M_failure (l.loc, msg), s)) -/
def failwith (l : loc_err_info) (msg : α) : Action σ (Option ast.locs × α) β :=
  fun s => (.M_failure (l.loc, msg), s)

/- HOL4: guard P l msg = if P then return () else failwith l msg -/
def guard (P : Prop) (l : loc_err_info) (msg : α) : Action σ (Option ast.locs × α) Unit :=
  if P then st_ex_return () else failwith l msg

/- HOL4: (read : (α, α, β) M) =
  \s. (M_success s, s) -/
def read : Action σ ε σ := fun s => (.M_success s, s)

/- HOL4: (write : α -> (α, unit, β) M) v =
  \s. (M_success (), v) -/
def write (v : σ) : Action σ ε Unit := fun _ => (.M_success (), v)

/- HOL4: lookup_st_ex l err id ienv st =
    case nsLookup ienv id of
    | NONE => (M_failure (l.loc, concat [«Undefined »; err; «: »; id_to_string id]), st)
    | SOME v => (M_success v, st) -/
def lookup_st_ex (l : loc_err_info) (err : mlstring) (i : «namespace».id mlstring mlstring)
    (env : «namespace» mlstring mlstring α) : Action σ Diagnostic α := fun s =>
  match nsLookup env i with
  | none => (.M_failure (l.loc, concat [mlit "Undefined ", err, mlit ": ", id_to_string i]), s)
  | some v => (.M_success v, s)

/- HOL4: infer_st = <| next_uvar : num;
                subst : type_ident |-> infer_t ;
                next_id : num;
              |> -/
structure infer_st where
  next_uvar : Nat
  subst : fmap type_ident infer_t
  next_id : Nat

instance : Inhabited infer_st := ⟨⟨0, FEMPTY, 0⟩⟩

private abbrev InferM := Action infer_st Diagnostic

/- HOL4: (fresh_uvar : (infer_st, infer_t, α) M) =
  \s. (M_success (Infer_Tuvar s.next_uvar), s with <| next_uvar := s.next_uvar + 1 |>) -/
def fresh_uvar : Action infer_st ε infer_t := fun s =>
  (.M_success (.Infer_Tuvar s.next_uvar), { s with next_uvar := s.next_uvar + 1 })

/- HOL4: n_fresh_uvar (n:num) =
  if n = 0 then
    return []
  else
    do v <- fresh_uvar;
       vs <- n_fresh_uvar (n - 1);
       return (v::vs)
    od -/
def n_fresh_uvar : Nat → Action infer_st ε (List infer_t)
  | 0 => st_ex_return []
  | n + 1 => do
    let v ← fresh_uvar
    let vs ← n_fresh_uvar n
    return v :: vs

/- HOL4: n_fresh_id n =
  λs.
  (M_success (GENLIST (λx. s.next_id+x) n), s with next_id := s.next_id+n) -/
def n_fresh_id (n : Nat) : Action infer_st ε (List Nat) := fun s =>
  (.M_success (GENLIST (fun x => s.next_id + x) n), { s with next_id := s.next_id + n })

/- HOL4: init_infer_state st = st with <| next_uvar := 0; subst := FEMPTY |> -/
def init_infer_state (s : infer_st) : infer_st := { s with next_uvar := 0, subst := FEMPTY }

/- HOL4: init_state =
  \st.
    (M_success (), init_infer_state st) -/
def init_state : Action infer_st ε Unit := fun s => (.M_success (), init_infer_state s)

/- HOL4: add_constraint (l : loc_err_info) t1 t2 =
  \st.
    case t_unify st.subst t1 t2 of
      | NONE =>
          (M_failure (l.loc, concat [«Type mismatch between »;
                                   inf_type_to_string l.err
                                         (t_walkstar st.subst t1);
                                   « and »;
                                   inf_type_to_string l.err
                                         (t_walkstar st.subst t2)]), st)
      | SOME s =>
          (M_success (), st with <| subst := s |>) -/
def add_constraint (l : loc_err_info) (t1 t2 : infer_t) : InferM Unit := fun st =>
  match unify.t_unify st.subst t1 t2 with
  | none =>
    (.M_failure (l.loc, concat [mlit "Type mismatch between ",
      inf_type_to_string l.err (unify.t_walkstar st.subst t1), mlit " and ",
      inf_type_to_string l.err (unify.t_walkstar st.subst t2)]), st)
  | some s => (.M_success (), { st with subst := s })

/- HOL4: (add_constraints l [] [] =
  return ()) ∧
(add_constraints l (t1::ts1) (t2::ts2) =
  do () <- add_constraint l t1 t2;
     () <- add_constraints l ts1 ts2;
     return ()
  od) ∧
(add_constraints l _ _ =
  failwith l («Internal error: Bad call to add_constraints»)) -/
def add_constraints (l : loc_err_info) : List infer_t → List infer_t → InferM Unit
  | [], [] => st_ex_return ()
  | t :: ts, u :: us => st_ex_ignore_bind (add_constraint l t u) (add_constraints l ts us)
  | _, _ => failwith l (mlit "Internal error: Bad call to add_constraints")

/- HOL4: get_next_uvar =
  \st. (M_success st.next_uvar, st) -/
def get_next_uvar : Action infer_st ε Nat := fun s => (.M_success s.next_uvar, s)

/- HOL4: apply_subst t =
  do st <- read;
     return (t_walkstar st.subst t)
  od -/
def apply_subst (t : infer_t) : Action infer_st ε infer_t := fun s =>
  (.M_success (unify.t_walkstar s.subst t), s)

/- HOL4: apply_subst_list ts =
  do st <- read;
     return (MAP (t_walkstar st.subst) ts)
  od -/
def apply_subst_list (ts : List infer_t) : Action infer_st ε (List infer_t) := fun s =>
  (.M_success (ts.map (unify.t_walkstar s.subst)), s)

/- HOL4: inf_env =
  <| inf_v : (modN, varN, num # infer_t) namespace
   ; inf_c : tenv_ctor
   ; inf_t : tenv_abbrev
   |> -/
structure inf_env where
  inf_v : «namespace» modN varN (Nat × infer_t)
  inf_c : tenv_ctor
  inf_t : tenv_abbrev
  deriving Inhabited

/- HOL4: (generalise m n s (Infer_Tapp ts tc) =
  let (num_gen, s', ts') = generalise_list m n s ts in
    (num_gen, s', Infer_Tapp ts' tc)) ∧
(generalise m n s (Infer_Tuvar uv) =
  case FLOOKUP s uv of
    | SOME n => (0, s, Infer_Tvar_db n)
    | NONE =>
        if m ≤ uv then
          (1, s|+(uv,n), Infer_Tvar_db n)
        else
          (0, s, Infer_Tuvar uv)) ∧
(generalise m n s (Infer_Tvar_db k) =
    (0, s, Infer_Tvar_db k)) ∧
(generalise_list m n s [] =
  (0,s,[])) ∧
(generalise_list m n s (t::ts) =
  let (num_gen, s', t') = generalise m n s t in
  let (num_gen', s'', ts') = generalise_list m (num_gen + n) s' ts in
    (num_gen+num_gen', s'', t'::ts')) -/
mutual
def generalise (m n : Nat) (s : fmap Nat Nat) : infer_t → Nat × fmap Nat Nat × infer_t
  | .Infer_Tapp ts tc =>
    let (k, s', ts') := generalise_list m n s ts
    (k, s', .Infer_Tapp ts' tc)
  | .Infer_Tuvar uv =>
    match FLOOKUP s uv with
    | some k => (0, s, .Infer_Tvar_db k)
    | none => if m ≤ uv then (1, FUPDATE s (uv, n), .Infer_Tvar_db n) else (0, s, .Infer_Tuvar uv)
  | .Infer_Tvar_db k => (0, s, .Infer_Tvar_db k)

/- HOL4: generalise_list m n s [] = (0,s,[]) -/
def generalise_list (m n : Nat) (s : fmap Nat Nat) : List infer_t → Nat × fmap Nat Nat × List infer_t
  | [] => (0, s, [])
  | t :: ts =>
    let (k, s', t') := generalise m n s t
    let (k', s'', ts') := generalise_list m (k + n) s' ts
    (k + k', s'', t' :: ts')
end

/- HOL4: (infer_type_subst s (Tvar tv) =
  case ALOOKUP s tv of
   | SOME t => t
   | NONE => Infer_Tvar_db 0) ∧ (* should not happen *)
(infer_type_subst s (Tvar_db n) =
  Infer_Tvar_db n) ∧
(infer_type_subst s (Tapp ts tn) =
  Infer_Tapp (infer_type_subst_list s ts) tn) ∧
(infer_type_subst_list s [] = []) ∧
(infer_type_subst_list s (x::xs) =
  infer_type_subst s x :: infer_type_subst_list s xs) -/
mutual
def infer_type_subst (s : List (tvarN × infer_t)) : typeSystem.t → infer_t
  | .Tvar tv => (ALOOKUP s tv).getD (.Infer_Tvar_db 0)
  | .Tvar_db n => .Infer_Tvar_db n
  | .Tapp ts tn => .Infer_Tapp (infer_type_subst_list s ts) tn

/- HOL4: infer_type_subst_list s [] = [] -/
def infer_type_subst_list (s : List (tvarN × infer_t)) : List typeSystem.t → List infer_t
  | [] => []
  | x :: xs => infer_type_subst s x :: infer_type_subst_list s xs
end

/- HOL4: (infer_deBruijn_subst s (Infer_Tvar_db n) =
  if n < LENGTH s then
    EL n s
  else
    (* should not happen *)
    Infer_Tvar_db (n - LENGTH s)) ∧
(infer_deBruijn_subst s (Infer_Tapp ts tn) =
  Infer_Tapp (infer_deBruijn_subst_list s ts) tn) ∧
(infer_deBruijn_subst s (Infer_Tuvar n) =
  Infer_Tuvar n) ∧
(infer_deBruijn_subst_list s [] = []) ∧
(infer_deBruijn_subst_list s (t::ts) =
  infer_deBruijn_subst s t :: infer_deBruijn_subst_list s ts) -/
mutual
def infer_deBruijn_subst (s : List infer_t) : infer_t → infer_t
  | .Infer_Tvar_db n => if n < s.length then EL n s else .Infer_Tvar_db (n - s.length)
  | .Infer_Tapp ts tn => .Infer_Tapp (infer_deBruijn_subst_list s ts) tn
  | .Infer_Tuvar n => .Infer_Tuvar n

/- HOL4: infer_deBruijn_subst_list s [] = [] -/
def infer_deBruijn_subst_list (s : List infer_t) : List infer_t → List infer_t
  | [] => []
  | t :: ts => infer_deBruijn_subst s t :: infer_deBruijn_subst_list s ts
end

/- HOL4: (type_name_check_sub l tenvT fvs (Atvar tv) =
        (λs. if MEM tv fvs then (M_success (Tvar tv),s)
             else (M_failure (l.loc,INR tv),s))) ∧
   (type_name_check_sub l tenvT fvs (Attup ts) =
        (λs. case type_name_check_sub_list l tenvT fvs ts s of
               (M_success ts',s) => (M_success (Ttup ts'),s)
             | (M_failure x,s) => (M_failure x,s))) ∧
   (type_name_check_sub l tenvT fvs (Atfun t1 t2) =
        (λs. case type_name_check_sub l tenvT fvs t1 s of
               (M_success t1',s) =>
                 (case type_name_check_sub l tenvT fvs t2 s of
                    (M_success t2',s) => (M_success (Tfn t1' t2'),s)
                  | (M_failure x,s) => (M_failure x,s))
             | (M_failure x,s) => (M_failure x,s))) ∧
   (type_name_check_sub l tenvT fvs (Atapp ts tc) =
        (λs. case type_name_check_sub_list l tenvT fvs ts s of
               (M_success ts',s) =>
                 (case
                    case nsLookup tenvT tc of
                      NONE =>
                        (M_failure
                           (l.loc, INL $
                            concat
                              [«Undefined »;
                               «type constructor»; «: »;
                               id_to_string tc]),s)
                    | SOME v => (M_success v,s)
                  of
                    (M_success (y,z),s) =>
                      if LENGTH y = LENGTH ts then
                        (M_success (type_subst (alist_to_fmap (ZIP (y,ts'))) z),
                         s)
                      else
                        (M_failure
                           (l.loc, INL $
                            concat
                              [«Type constructor »; id_to_string tc;
                               « given »; toString (LENGTH ts);
                               « arguments, but expected »;
                               toString (LENGTH y)]),s)
                  | (M_failure x,s) => (M_failure x,s))
             | (M_failure x,s) => (M_failure x,s))) ∧
   (type_name_check_sub_list l tenvT fvs [] = (λs. (M_success [],s))) ∧
   (type_name_check_sub_list l tenvT fvs (t::ts) =
       (λs. case type_name_check_sub l tenvT fvs t s of
              (M_success t',s) =>
                (case type_name_check_sub_list l tenvT fvs ts s of
                   (M_success ts',s) => (M_success (t'::ts'),s)
                 | (M_failure x,s) => (M_failure x,s))
            | (M_failure x,s) => (M_failure x,s))) -/
mutual
def type_name_check_sub (l : loc_err_info) (tenvT : tenv_abbrev) (fvs : List tvarN) :
    ast_t → Action σ (Option ast.locs × Sum mlstring tvarN) typeSystem.t
  | .Atvar tv => do
    guard (tv ∈ fvs) l (.inr tv)
    return .Tvar tv
  | .Attup ts => do
    return Ttup (← type_name_check_sub_list l tenvT fvs ts)
  | .Atfun t1 t2 => do
    let t1' ← type_name_check_sub l tenvT fvs t1
    let t2' ← type_name_check_sub l tenvT fvs t2
    return Tfn t1' t2'
  | .Atapp ts tc => do
    let ts' ← type_name_check_sub_list l tenvT fvs ts
    match nsLookup tenvT tc with
    | none => failwith l (.inl (concat [mlit "Undefined ", mlit "type constructor", mlit ": ", id_to_string tc]))
    | some (tvs', t') =>
      guard (tvs'.length = ts.length) l (.inl (concat [mlit "Type constructor ", id_to_string tc,
        mlit " given ", mlint.toString ts.length, mlit " arguments, but expected ", mlint.toString tvs'.length]))
      return type_subst (alist_to_fmap (ZIP (tvs', ts'))) t'

/- HOL4: type_name_check_sub_list l tenvT fvs [] = (λs. (M_success [],s)) -/
def type_name_check_sub_list (l : loc_err_info) (tenvT : tenv_abbrev) (fvs : List tvarN) :
    List ast_t → Action σ (Option ast.locs × Sum mlstring tvarN) (List typeSystem.t)
  | [] => st_ex_return []
  | t :: ts => do
    let t' ← type_name_check_sub l tenvT fvs t
    let ts' ← type_name_check_sub_list l tenvT fvs ts
    return t' :: ts'
end

private def formatTypeError (f : tvarN → mlstring)
    (m : Action σ (Option ast.locs × Sum mlstring tvarN) α) : Action σ Diagnostic α := fun s =>
  match m s with
  | (.M_success v, s') => (.M_success v, s')
  | (.M_failure (loc, .inl msg), s') => (.M_failure (loc, msg), s')
  | (.M_failure (loc, .inr tv), s') => (.M_failure (loc, f tv), s')

/- HOL4: (type_name_check_subst l err_string_f tenvT fvs (Atvar tv) =
    do
      guard (MEM tv fvs) l (err_string_f tv);
      return (Tvar tv)
    od) ∧
  (type_name_check_subst l f tenvT fvs (Attup ts) =
    do
      ts' <- type_name_check_subst_list l f tenvT fvs ts;
      return (Ttup ts')
    od) ∧
  (type_name_check_subst l f tenvT fvs (Atfun t1 t2) =
    do
      t1' <- type_name_check_subst l f tenvT fvs t1;
      t2' <- type_name_check_subst l f tenvT fvs t2;
      return (Tfn t1' t2');
    od) ∧
  (type_name_check_subst l f tenvT fvs (Atapp ts tc) =
    do
      ts' <- type_name_check_subst_list l f tenvT fvs ts;
      (tvs', t') <- lookup_st_ex l «type constructor» tc tenvT;
      guard (LENGTH tvs' = LENGTH ts) l
                 (concat [«Type constructor »; id_to_string tc; « given »;
                          toString (&LENGTH ts); « arguments, but expected »;
                          toString (&LENGTH tvs')]);
      return (type_subst (alist_to_fmap (ZIP (tvs', ts'))) t');
    od) ∧
  (type_name_check_subst_list l f tenvT fvs [] = return []) ∧
  (type_name_check_subst_list l f tenvT fvs (t::ts) =
    do
      t' <- type_name_check_subst l f tenvT fvs t;
      ts' <- type_name_check_subst_list l f tenvT fvs ts;
      return (t'::ts');
    od) -/
def type_name_check_subst (l : loc_err_info) (f : tvarN → mlstring) (tenvT : tenv_abbrev)
    (fvs : List tvarN) (t : ast_t) : Action σ Diagnostic typeSystem.t :=
  formatTypeError f (type_name_check_sub l tenvT fvs t)

/- HOL4: type_name_check_subst_list l f tenvT fvs [] = return [] -/
def type_name_check_subst_list (l : loc_err_info) (f : tvarN → mlstring) (tenvT : tenv_abbrev)
    (fvs : List tvarN) (ts : List ast_t) : Action σ Diagnostic (List typeSystem.t) :=
  formatTypeError f (type_name_check_sub_list l tenvT fvs ts)

/- HOL4: find_dup [] = NONE ∧
  find_dup (x::xs) = if MEM x xs then SOME x else find_dup xs -/
def find_dup {α : Type} : List α → Option α
  | [] => none
  | x :: xs => if x ∈ xs then some x else find_dup xs

/- HOL4: (check_dups l f [] = return ()) ∧
  (check_dups l f (h::t) =
     if MEM h t then
       failwith l (f h)
     else
       check_dups l f t) -/
def check_dups (l : loc_err_info) (f : α → β) : List α → Action σ (Option ast.locs × β) Unit
  | [] => st_ex_return ()
  | x :: xs => if x ∈ xs then failwith l (f x) else check_dups l f xs

/- HOL4: (check_ctor_types l tenvT tvs [] = return ()) ∧
  (check_ctor_types l tenvT tvs ((cn,ts)::ctors) =
    do
      type_name_check_subst_list l
            (\tv. concat [«Unbound type variable »; tv;
                          « in type definition with constructor »; cn])
            tenvT tvs ts;
      check_ctor_types l tenvT tvs ctors
    od) -/
def check_ctor_types (l : loc_err_info) (tenvT : tenv_abbrev) (tvs : List tvarN) :
    List (conN × List ast_t) → Action σ Diagnostic Unit
  | [] => st_ex_return ()
  | (cn, ts) :: ctors => do
    let _ ← type_name_check_subst_list l (fun tv => concat [mlit "Unbound type variable ", tv,
      mlit " in type definition with constructor ", cn]) tenvT tvs ts
    check_ctor_types l tenvT tvs ctors

/- HOL4: (check_ctors l tenvT [] = return ()) ∧
  (check_ctors l tenvT ((tvs,tn,ctors)::tds) =
    do
      check_dups l
                 (\n. concat [«Duplicate constructor »; n;
                              « in the definition of type »; tn])
                 (MAP FST ctors);
      check_dups l
                 (\n. concat [«Duplicate type variable binding »; n;
                              « in the definition of type »; tn])
                 tvs;
      check_ctor_types l tenvT tvs ctors;
      check_ctors l tenvT tds;
    od) -/
def check_ctors (l : loc_err_info) (tenvT : tenv_abbrev) : type_def → Action σ Diagnostic Unit
  | [] => st_ex_return ()
  | (tvs, tn, ctors) :: tds => do
    check_dups l (fun n => concat [mlit "Duplicate constructor ", n,
      mlit " in the definition of type ", tn]) (ctors.map Prod.fst)
    check_dups l (fun n => concat [mlit "Duplicate type variable binding ", n,
      mlit " in the definition of type ", tn]) tvs
    check_ctor_types l tenvT tvs ctors
    check_ctors l tenvT tds

/- HOL4: check_type_definition l tenvT tds =
    do
      check_dups l
                 (\n. concat [«Duplicate type constructor »; n;
                              « in a mutually recursive type definition»])
                 (MAP (FST o SND) tds);
      check_ctors l tenvT tds;
    od -/
def check_type_definition (l : loc_err_info) (tenvT : tenv_abbrev) (tds : type_def) :
    Action σ Diagnostic Unit := do
  check_dups l (fun n => concat [mlit "Duplicate type constructor ", n,
    mlit " in a mutually recursive type definition"]) (tds.map (fun d => d.2.1))
  check_ctors l tenvT tds

/- HOL4: (infer_p l ienv (Pvar n) =
    do t <- fresh_uvar;
       return (t, [(n,t)])
    od) ∧
  (infer_p l ienv Pany =
    do t <- fresh_uvar;
       return (t, [])
    od) ∧
  (infer_p l ienv (Plit (IntLit i)) =
    return (Infer_Tapp [] Tint_num, [])) ∧
  (infer_p l ienv (Plit (Char s)) =
    return (Infer_Tapp [] Tchar_num, [])) ∧
  (infer_p l ienv (Plit (StrLit s)) =
    return (Infer_Tapp [] Tstring_num, [])) ∧
  (infer_p l ienv (Plit (Word8 w)) =
    return (Infer_Tapp [] Tword8_num, [])) ∧
  (infer_p l ienv (Plit (Word64 w)) =
    return (Infer_Tapp [] Tword64_num, [])) ∧
  (infer_p l ienv (Plit (Float64 f)) =
    failwith l «Floats cannot be used in patterns» ) ∧
  (infer_p l ienv (Pcon cn_opt ps) =
    case cn_opt of
      | NONE =>
          do (ts,tenv) <- infer_ps l ienv ps;
             return (Infer_Tapp ts Ttup_num, tenv)
          od
      | SOME cn =>
          do (tvs',ts,tn) <- lookup_st_ex l «constructor» cn ienv.inf_c;
             (ts'',tenv) <- infer_ps l ienv ps;
             ts' <- n_fresh_uvar (LENGTH tvs');
             guard (LENGTH ts'' = LENGTH ts) l
                   (concat [«Constructor »; id_to_string cn; « given »;
                            toString (&LENGTH ts''); « arguments, but expected »;
                            toString (&LENGTH ts)]);
             () <- add_constraints l ts'' (MAP (infer_type_subst (ZIP(tvs',ts'))) ts);
             return (Infer_Tapp ts' tn, tenv)
          od) ∧
  (infer_p l ienv (Pref p) =
    do (t,tenv) <- infer_p l ienv p;
      return (Infer_Tapp [t] Tref_num, tenv)
    od) ∧
  (infer_p l ienv (Pas p v) =
    do (t,tenv) <- infer_p l ienv p;
      return (t, tenv++[(v,t)])
    od) ∧
  (infer_p l ienv (Ptannot p t) =
   do (t',tenv) <- infer_p l ienv p;
      t'' <- type_name_check_subst l
              (\tv. concat [«Type variable »; tv; « found in type annotation. »;
                            «Type variables are not supported in type annotations.»])
              ienv.inf_t [] t;
      () <- add_constraint l t' (infer_type_subst [] t'');
      return (t', tenv)
   od) ∧
  (infer_ps l ienv [] =
    return ([], [])) ∧
  (infer_ps l ienv (p::ps) =
    do (t, tenv) <- infer_p l ienv p;
       (ts, tenv') <- infer_ps l ienv ps;
       return (t::ts, tenv'++tenv)
    od) -/
mutual
def infer_p (l : loc_err_info) (ienv : inf_env) : pat → InferM (infer_t × List (varN × infer_t))
  | .Pvar n => do
    let t ← fresh_uvar
    return (t, [(n, t)])
  | .Pany => do return (← fresh_uvar, [])
  | .Plit (.IntLit _) => st_ex_return (.Infer_Tapp [] Tint_num, [])
  | .Plit (.Char _) => st_ex_return (.Infer_Tapp [] Tchar_num, [])
  | .Plit (.StrLit _) => st_ex_return (.Infer_Tapp [] Tstring_num, [])
  | .Plit (.Word8 _) => st_ex_return (.Infer_Tapp [] Tword8_num, [])
  | .Plit (.Word64 _) => st_ex_return (.Infer_Tapp [] Tword64_num, [])
  | .Plit (.Float64 _) => failwith l (mlit "Floats cannot be used in patterns")
  | .Pcon none ps => do
    let (ts, tenv) ← infer_ps l ienv ps
    return (.Infer_Tapp ts Ttup_num, tenv)
  | .Pcon (some cn) ps => do
    let (tvs', ts, tn) ← lookup_st_ex l (mlit "constructor") cn ienv.inf_c
    let (ts'', tenv) ← infer_ps l ienv ps
    let ts' ← n_fresh_uvar tvs'.length
    guard (ts''.length = ts.length) l (concat [mlit "Constructor ", id_to_string cn, mlit " given ",
      mlint.toString ts''.length, mlit " arguments, but expected ", mlint.toString ts.length])
    add_constraints l ts'' (ts.map (infer_type_subst (ZIP (tvs', ts'))))
    return (.Infer_Tapp ts' tn, tenv)
  | .Pref p => do
    let (t, tenv) ← infer_p l ienv p
    return (.Infer_Tapp [t] Tref_num, tenv)
  | .Pas p v => do
    let (t, tenv) ← infer_p l ienv p
    return (t, tenv ++ [(v, t)])
  | .Ptannot p ty => do
    let (t', tenv) ← infer_p l ienv p
    let t'' ← type_name_check_subst l (fun tv => concat [mlit "Type variable ", tv,
      mlit " found in type annotation. ", mlit "Type variables are not supported in type annotations."]) ienv.inf_t [] ty
    add_constraint l t' (infer_type_subst [] t'')
    return (t', tenv)

/- HOL4: infer_ps l ienv [] = return ([], []) -/
def infer_ps (l : loc_err_info) (ienv : inf_env) : List pat → InferM (List infer_t × List (varN × infer_t))
  | [] => st_ex_return ([], [])
  | p :: ps => do
    let (t, tenv) ← infer_p l ienv p
    let (ts, tenv') ← infer_ps l ienv ps
    return (t :: ts, tenv' ++ tenv)
end

/- HOL4: (word_tc W8 = Tword8_num) ∧
  (word_tc W64 = Tword64_num) -/
def word_tc : word_size → type_ident
  | .W8 => Tword8_num
  | .W64 => Tword64_num

/- HOL4: (op_to_string Equality = («Equality», 2)) ∧
  (op_to_string PolyCompare = («PolyCompare», 2)) ∧
  (op_to_string PtrEq = («PtrEq», 2)) ∧
  (op_to_string (Arith a ty) =
     («Arith»,
      case supported_arith a ty of SOME n => (n:num) | NONE => 0n)) ∧
  (op_to_string (UnsafeIndexArith _) = («UnsafeIndexArith», 2)) ∧
  (op_to_string (UnsafeIndexTest _) = («UnsafeIndexTest», 2)) ∧
  (op_to_string (FromTo _ _) = («FromTo», 1)) ∧
  (op_to_string (Test _ _) = («Test», 2)) ∧
  (op_to_string Opapp = («Opapp», 2)) ∧
  (op_to_string Opassign = («Opassign», 2)) ∧
  (op_to_string Opref = («Opref», 1)) ∧
  (op_to_string Opderef = («Opderef», 1)) ∧
  (op_to_string Aw8alloc = («Aw8alloc», 2)) ∧
  (op_to_string Aw8sub = («Aw8sub», 2)) ∧
  (op_to_string Aw8ScanEq = («Aw8ScanEq», 4)) ∧
  (op_to_string Aw8ScanNeq = («Aw8ScanNeq», 4)) ∧
  (op_to_string Aw8length = («Aw8length», 1)) ∧
  (op_to_string Aw8update = («Aw8update», 3)) ∧
  (op_to_string Aw8sub_unsafe = («Aw8sub_unsafe», 2)) ∧
  (op_to_string Aw8update_unsafe = («Aw8update_unsafe», 3)) ∧
  (op_to_string XorAw8Str_unsafe = («XorAw8Str_unsafe», 2)) ∧
  (op_to_string Aw8subBit = («Aw8subBit», 2)) ∧
  (op_to_string Aw8updateBit = («Aw8updateBit», 3)) ∧
  (op_to_string Aw8subBit_unsafe = («Aw8subBit_unsafe», 2)) ∧
  (op_to_string Aw8updateBit_unsafe = («Aw8updateBit_unsafe», 3)) ∧
  (op_to_string CopyStrStr = («CopyStrStr», 3)) ∧
  (op_to_string CopyStrAw8 = («CopyStrAw8», 5)) ∧
  (op_to_string CopyAw8Str = («CopyAw8Str», 3)) ∧
  (op_to_string CopyVecVec = («CopyVecVec», 3)) ∧
  (op_to_string CopyVecArr = («CopyVecArr», 5)) ∧
  (op_to_string CopyArrVec = («CopyArrVec», 3)) ∧
  (op_to_string CopyArrArr = («CopyArrArr», 5)) ∧
  (op_to_string CopyAw8Aw8 = («CopyAw8Aw8», 5)) ∧
  (op_to_string Strsub = («Strsub», 2)) ∧
  (op_to_string Implode = («Implode», 1)) ∧
  (op_to_string Explode = («Explode», 1)) ∧
  (op_to_string StrScanEq = («StrScanEq», 4)) ∧
  (op_to_string StrScanNeq = («StrScanNeq», 4)) ∧
  (op_to_string Strlen = («Strlen», 1)) ∧
  (op_to_string Strcat = («Strcat», 1)) ∧
  (op_to_string VfromList = («VfromList», 1)) ∧
  (op_to_string Vsub = («Vsub», 2)) ∧
  (op_to_string Vsub_unsafe = («Vsub_unsafe», 2)) ∧
  (op_to_string Strsub_unsafe = («Strsub_unsafe», 2)) ∧
  (op_to_string Vlength = («Vlength», 1)) ∧
  (op_to_string Aalloc = («Aalloc», 2)) ∧
  (op_to_string AallocEmpty = («AallocEmpty», 1)) ∧
  (op_to_string AallocFixed = («AallocFixed», 1)) ∧
  (op_to_string Asub = («Asub», 2)) ∧
  (op_to_string Alength = («Alength», 1)) ∧
  (op_to_string Aupdate = («Aupdate», 3)) ∧
  (op_to_string Asub_unsafe = («Asub_unsafe», 2)) ∧
  (op_to_string Aupdate_unsafe = («Aupdate_unsafe», 3)) ∧
  (op_to_string ConfigGC = («ConfigGC», 2)) ∧
  (op_to_string Eval = («Eval», 6)) ∧
  (op_to_string Env_id = («Env_id», 1)) ∧
  (op_to_string ListAppend = («ListAppend», 2)) ∧
  (op_to_string (FFI _) = («FFI», 2)) ∧
  (op_to_string (ThunkOp ForceThunk) = («ForceThunk», 1)) ∧
  (op_to_string (ThunkOp (AllocThunk _)) = («AllocThunk», 1)) ∧
  (op_to_string (ThunkOp (UpdateThunk _)) = («UpdateThunk», 2)) -/
def op_to_string : ast.op → mlstring × Nat
  | .Equality => (mlit "Equality", 2)
  | .PolyCompare => (mlit "PolyCompare", 2)
  | .PtrEq => (mlit "PtrEq", 2)
  | .Arith a ty => (mlit "Arith", (supported_arith a ty).getD 0)
  | .UnsafeIndexArith _ => (mlit "UnsafeIndexArith", 2)
  | .UnsafeIndexTest _ => (mlit "UnsafeIndexTest", 2)
  | .FromTo _ _ => (mlit "FromTo", 1)
  | .Test _ _ => (mlit "Test", 2)
  | .Opapp => (mlit "Opapp", 2)
  | .Opassign => (mlit "Opassign", 2)
  | .Opref => (mlit "Opref", 1)
  | .Opderef => (mlit "Opderef", 1)
  | .Aw8alloc => (mlit "Aw8alloc", 2)
  | .Aw8sub => (mlit "Aw8sub", 2)
  | .Aw8ScanEq => (mlit "Aw8ScanEq", 4)
  | .Aw8ScanNeq => (mlit "Aw8ScanNeq", 4)
  | .Aw8length => (mlit "Aw8length", 1)
  | .Aw8update => (mlit "Aw8update", 3)
  | .Aw8sub_unsafe => (mlit "Aw8sub_unsafe", 2)
  | .Aw8update_unsafe => (mlit "Aw8update_unsafe", 3)
  | .XorAw8Str_unsafe => (mlit "XorAw8Str_unsafe", 2)
  | .Aw8subBit => (mlit "Aw8subBit", 2)
  | .Aw8updateBit => (mlit "Aw8updateBit", 3)
  | .Aw8subBit_unsafe => (mlit "Aw8subBit_unsafe", 2)
  | .Aw8updateBit_unsafe => (mlit "Aw8updateBit_unsafe", 3)
  | .CopyStrStr => (mlit "CopyStrStr", 3)
  | .CopyStrAw8 => (mlit "CopyStrAw8", 5)
  | .CopyAw8Str => (mlit "CopyAw8Str", 3)
  | .CopyVecVec => (mlit "CopyVecVec", 3)
  | .CopyVecArr => (mlit "CopyVecArr", 5)
  | .CopyArrVec => (mlit "CopyArrVec", 3)
  | .CopyArrArr => (mlit "CopyArrArr", 5)
  | .CopyAw8Aw8 => (mlit "CopyAw8Aw8", 5)
  | .Strsub => (mlit "Strsub", 2)
  | .Implode => (mlit "Implode", 1)
  | .Explode => (mlit "Explode", 1)
  | .StrScanEq => (mlit "StrScanEq", 4)
  | .StrScanNeq => (mlit "StrScanNeq", 4)
  | .Strlen => (mlit "Strlen", 1)
  | .Strcat => (mlit "Strcat", 1)
  | .VfromList => (mlit "VfromList", 1)
  | .Vsub => (mlit "Vsub", 2)
  | .Vsub_unsafe => (mlit "Vsub_unsafe", 2)
  | .Strsub_unsafe => (mlit "Strsub_unsafe", 2)
  | .Vlength => (mlit "Vlength", 1)
  | .Aalloc => (mlit "Aalloc", 2)
  | .AallocEmpty => (mlit "AallocEmpty", 1)
  | .AallocFixed => (mlit "AallocFixed", 1)
  | .Asub => (mlit "Asub", 2)
  | .Alength => (mlit "Alength", 1)
  | .Aupdate => (mlit "Aupdate", 3)
  | .Asub_unsafe => (mlit "Asub_unsafe", 2)
  | .Aupdate_unsafe => (mlit "Aupdate_unsafe", 3)
  | .ConfigGC => (mlit "ConfigGC", 2)
  | .Eval => (mlit "Eval", 6)
  | .Env_id => (mlit "Env_id", 1)
  | .ListAppend => (mlit "ListAppend", 2)
  | .FFI _ => (mlit "FFI", 2)
  | .ThunkOp .ForceThunk => (mlit "ForceThunk", 1)
  | .ThunkOp (.AllocThunk _) => (mlit "AllocThunk", 1)
  | .ThunkOp (.UpdateThunk _) => (mlit "UpdateThunk", 2)

/- HOL4: Tem = “Infer_Tapp []” -/
abbrev Tem := Infer_Tapp []

/- HOL4: t_num_of BoolT       = Tbool_num   ∧
  t_num_of IntT        = Tint_num    ∧
  t_num_of CharT       = Tchar_num   ∧
  t_num_of StrT        = Tstring_num ∧
  t_num_of (WordT W8)  = Tword8_num  ∧
  t_num_of (WordT W64) = Tword64_num ∧
  t_num_of Float64T    = Tdouble_num -/
def t_num_of : prim_type → type_ident
  | .BoolT => Tbool_num
  | .IntT => Tint_num
  | .CharT => Tchar_num
  | .StrT => Tstring_num
  | .WordT w => word_tc w
  | .Float64T => Tdouble_num

/- HOL4: op_simple_constraints op =
  case op of
   | Arith a ty => (case supported_arith a ty of
                    | NONE => (F, [], Tem Tbool_num)
                    | SOME arity =>
                       (T, REPLICATE arity (Tem (t_num_of ty)), Tem (t_num_of ty)))
   | FromTo ty1 ty2 => (supported_conversion ty1 ty2,
                        [Tem (t_num_of ty1)],
                        Tem (t_num_of ty2))
   | Test test ty => (supported_test test ty,
                      [Tem (t_num_of ty); Tem (t_num_of ty)],
                      Tem Tbool_num)
   | Aw8alloc => (T, [Tem Tint_num; Tem Tword8_num], Tem Tword8array_num)
   | Aw8sub => (T, [Tem Tword8array_num; Tem Tint_num], Tem Tword8_num)
   | Aw8ScanEq => (T, [Tem Tint_num; Tem Tint_num; Tem Tword8_num; Tem Tword8array_num], Tem Tint_num)
   | Aw8ScanNeq => (T, [Tem Tint_num; Tem Tint_num; Tem Tword8_num; Tem Tword8array_num], Tem Tint_num)
   | Aw8length => (T, [Tem Tword8array_num], Tem Tint_num)
   | Aw8update => (T, [Tem Tword8array_num; Tem Tint_num; Tem Tword8_num],
        Tem Ttup_num)
   | Aw8subBit => (T, [Tem Tword8array_num; Tem Tint_num], Tem Tbool_num)
   | Aw8updateBit => (T, [Tem Tword8array_num; Tem Tint_num; Tem Tbool_num],
        Tem Ttup_num)
   | CopyStrStr => (T, [Tem Tstring_num; Tem Tint_num; Tem Tint_num],
        Tem Tstring_num)
   | CopyStrAw8 => (T, [Tem Tstring_num; Tem Tint_num; Tem Tint_num;
            Tem Tword8array_num; Tem Tint_num], Tem Ttup_num)
   | CopyAw8Str => (T, [Tem Tword8array_num; Tem Tint_num; Tem Tint_num],
        Tem Tstring_num)
   | CopyAw8Aw8 => (T, [Tem Tword8array_num; Tem Tint_num; Tem Tint_num;
            Tem Tword8array_num; Tem Tint_num], Tem Ttup_num)
   | Strsub => (T, [Tem Tstring_num; Tem Tint_num], Tem Tchar_num)
   | StrScanEq => (T, [Tem Tint_num; Tem Tint_num; Tem Tchar_num; Tem Tstring_num], Tem Tint_num)
   | StrScanNeq => (T, [Tem Tint_num; Tem Tint_num; Tem Tchar_num; Tem Tstring_num], Tem Tint_num)
   | Strlen => (T, [Tem Tstring_num], Tem Tint_num)
   | ConfigGC => (T, [Tem Tint_num; Tem Tint_num], Tem Ttup_num)
   | FFI _ => (T, [Tem Tstring_num; Tem Tword8array_num], Tem Ttup_num)
   | Implode => (T, [Infer_Tapp [Infer_Tapp [] Tchar_num] Tlist_num],
        Tem Tstring_num)
   | Explode => (T, [Tem Tstring_num], Infer_Tapp [Tem Tchar_num] Tlist_num)
   | Strcat => (T, [Infer_Tapp [Tem Tstring_num] Tlist_num], Tem Tstring_num)
   | _ => (F, [], Tem Tbool_num) -/
def op_simple_constraints : ast.op → Prop × List infer_t × infer_t
  | .Arith a ty =>
    match supported_arith a ty with
    | none => (False, [], Tem Tbool_num)
    | some arity => (True, REPLICATE arity (Tem (t_num_of ty)), Tem (t_num_of ty))
  | .FromTo t1 t2 => (supported_conversion t1 t2, [Tem (t_num_of t1)], Tem (t_num_of t2))
  | .Test test ty => (supported_test test ty, [Tem (t_num_of ty), Tem (t_num_of ty)], Tem Tbool_num)
  | .Aw8alloc => (True, [Tem Tint_num, Tem Tword8_num], Tem Tword8array_num)

  | .Aw8sub => (True, [Tem Tword8array_num, Tem Tint_num], Tem Tword8_num)

  | .Aw8ScanEq => (True, [Tem Tint_num, Tem Tint_num, Tem Tword8_num, Tem Tword8array_num], Tem Tint_num)

  | .Aw8ScanNeq => (True, [Tem Tint_num, Tem Tint_num, Tem Tword8_num, Tem Tword8array_num], Tem Tint_num)

  | .Aw8length => (True, [Tem Tword8array_num], Tem Tint_num)

  | .Aw8update => (True, [Tem Tword8array_num, Tem Tint_num, Tem Tword8_num],
        Tem Ttup_num)

  | .Aw8subBit => (True, [Tem Tword8array_num, Tem Tint_num], Tem Tbool_num)

  | .Aw8updateBit => (True, [Tem Tword8array_num, Tem Tint_num, Tem Tbool_num],
        Tem Ttup_num)

  | .CopyStrStr => (True, [Tem Tstring_num, Tem Tint_num, Tem Tint_num],
        Tem Tstring_num)

  | .CopyStrAw8 => (True, [Tem Tstring_num, Tem Tint_num, Tem Tint_num,
            Tem Tword8array_num, Tem Tint_num], Tem Ttup_num)

  | .CopyAw8Str => (True, [Tem Tword8array_num, Tem Tint_num, Tem Tint_num],
        Tem Tstring_num)

  | .CopyAw8Aw8 => (True, [Tem Tword8array_num, Tem Tint_num, Tem Tint_num,
            Tem Tword8array_num, Tem Tint_num], Tem Ttup_num)

  | .Strsub => (True, [Tem Tstring_num, Tem Tint_num], Tem Tchar_num)

  | .StrScanEq => (True, [Tem Tint_num, Tem Tint_num, Tem Tchar_num, Tem Tstring_num], Tem Tint_num)

  | .StrScanNeq => (True, [Tem Tint_num, Tem Tint_num, Tem Tchar_num, Tem Tstring_num], Tem Tint_num)

  | .Strlen => (True, [Tem Tstring_num], Tem Tint_num)

  | .ConfigGC => (True, [Tem Tint_num, Tem Tint_num], Tem Ttup_num)

  | .FFI _ => (True, [Tem Tstring_num, Tem Tword8array_num], Tem Ttup_num)

  | .Implode => (True, [Infer_Tapp [Infer_Tapp [] Tchar_num] Tlist_num],
        Tem Tstring_num)

  | .Explode => (True, [Tem Tstring_num], Infer_Tapp [Tem Tchar_num] Tlist_num)

  | .Strcat => (True, [Infer_Tapp [Tem Tstring_num] Tlist_num], Tem Tstring_num)

  | _ => (False, [], Tem Tbool_num)

/- HOL4: op_n_args_msg op n =
    let (ops, args) = op_to_string op in
    concat [«Primitive »; ops; « given »;
        toString (& n); « arguments, but expects »;
        toString (& args)] -/
def op_n_args_msg (op : ast.op) (n : Nat) : mlstring :=
  let (ops, args) := op_to_string op
  concat [mlit "Primitive ", ops, mlit " given ", mlint.toString n, mlit " arguments, but expects ",
    mlint.toString args]

/- HOL4: constrain_op l op ts s =
  let (simple, op_arg_ts, op_ret_t) = op_simple_constraints op in
  if simple then
    if LENGTH ts <> LENGTH op_arg_ts
    then failwith l (op_n_args_msg op (LENGTH ts)) s
    else do () <- add_constraints l ts (MAP I op_arg_ts);
      return op_ret_t
    od s
  else pmatch (op,ts) of
   | (Equality, [t1;t2]) =>
       do () <- add_constraint l t1 t2;
          return (Infer_Tapp [] Tbool_num)
       od s
   | (PolyCompare, [t1;t2]) =>
       do () <- add_constraint l t1 t2;
          return (Infer_Tapp [] Tint_num)
       od s
   | (PtrEq, [t1;t2]) =>
       do () <- add_constraint l t1 t2;
          return (Infer_Tapp [] Tbool_num)
       od s
   | (Opapp, [t1;t2]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [t2;uvar] Tfn_num);
          return uvar
       od s
   | (Opassign, [t1;t2]) =>
       do () <- add_constraint l t1 (Infer_Tapp [t2] Tref_num);
          return (Infer_Tapp [] Ttup_num)
       od s
   | (Opref, [t]) => return (Infer_Tapp [t] Tref_num) s
   | (Opderef, [t]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t (Infer_Tapp [uvar] Tref_num);
          return uvar
       od s
   | (CopyVecVec, [t1;t2;t3]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tvector_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t3 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [uvar] Tvector_num)
       od s
   | (CopyVecArr, [t1;t2;t3;t4;t5]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tvector_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t3 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t4 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t5 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [] Ttup_num)
       od s
   | (CopyArrVec, [t1;t2;t3]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t3 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [uvar] Tvector_num)
       od s
   | (CopyArrArr, [t1;t2;t3;t4;t5]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t3 (Infer_Tapp [] Tint_num);
          () <- add_constraint l t4 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t5 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [] Ttup_num)
       od s
   | (VfromList, [t]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t (Infer_Tapp [uvar] Tlist_num);
          return (Infer_Tapp [uvar] Tvector_num)
       od s
   | (Vsub, [t1;t2]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tvector_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          return uvar
       od s
   | (Vlength, [t]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t (Infer_Tapp [uvar] Tvector_num);
          return (Infer_Tapp [] Tint_num)
       od s
   | (Aalloc, [t1;t2]) =>
       do () <- add_constraint l t1 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [t2] Tarray_num)
       od s
   | (AallocEmpty, [t1]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [] Ttup_num);
          return (Infer_Tapp [uvar] Tarray_num)
       od s
   | (Asub, [t1;t2]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tarray_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          return uvar
       od s
   | (Alength, [t]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t (Infer_Tapp [uvar] Tarray_num);
          return (Infer_Tapp [] Tint_num)
       od s
   | (Aupdate, [t1;t2;t3]) =>
       do () <- add_constraint l t1 (Infer_Tapp [t3] Tarray_num);
          () <- add_constraint l t2 (Infer_Tapp [] Tint_num);
          return (Infer_Tapp [] Ttup_num)
       od s
   | (ListAppend, [t1;t2]) =>
       do uvar <- fresh_uvar;
          () <- add_constraint l t1 (Infer_Tapp [uvar] Tlist_num);
          () <- add_constraint l t2 (Infer_Tapp [uvar] Tlist_num);
          return (Infer_Tapp [uvar] Tlist_num)
       od s
   | (UnsafeIndexArith _, _) => failwith l («Unsafe ops do not have a type») s
   | (UnsafeIndexTest _, _) => failwith l («Unsafe ops do not have a type») s
   | (Vsub_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Strsub_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Asub_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aupdate_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aw8sub_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aw8update_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (XorAw8Str_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aw8subBit_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (Aw8updateBit_unsafe, _) => failwith l («Unsafe ops do not have a type») s
   | (AallocFixed, _) => failwith l («Unsafe ops do not have a type»)  s(* not actually unsafe *)
   | (Eval, _) => failwith l («Unsafe ops do not have a type») s
   | (Env_id, _) => failwith l («Unsafe ops do not have a type») s
   | (ThunkOp _, _) => failwith l («Thunk ops do not have a type») s
   | (Arith _ _, _) => failwith l («Type mismatch») s
   | (FromTo _ _, _) => failwith l («Type mismatch») s
   | (Test _ _, _) => failwith l («Type mismatch») s
   | _ => failwith l (op_n_args_msg op (LENGTH ts)) s -/
def constrain_op (l : loc_err_info) (op : ast.op) (ts : List infer_t) : InferM infer_t :=
  let (simple, args, ret) := op_simple_constraints op
  if simple then
    if ts.length ≠ args.length then failwith l (op_n_args_msg op ts.length)
    else st_ex_ignore_bind (add_constraints l ts args) (st_ex_return ret)
  else match op, ts with
  | .Equality, [t1, t2] => do
      add_constraint l t1 t2
      return (Infer_Tapp [] Tbool_num)
  | .PolyCompare, [t1, t2] => do
      add_constraint l t1 t2
      return (Infer_Tapp [] Tint_num)
  | .PtrEq, [t1, t2] => do
      add_constraint l t1 t2
      return (Infer_Tapp [] Tbool_num)
  | .Opapp, [t1, t2] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [t2,uvar] Tfn_num)
      return uvar
  | .Opassign, [t1, t2] => do
      add_constraint l t1 (Infer_Tapp [t2] Tref_num)
      return (Infer_Tapp [] Ttup_num)
  | .Opref, [t] => st_ex_return (Infer_Tapp [t] Tref_num)
  | .Opderef, [t] => do
      let uvar ← fresh_uvar
      add_constraint l t (Infer_Tapp [uvar] Tref_num)
      return uvar
  | .CopyVecVec, [t1, t2, t3] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [uvar] Tvector_num)
      add_constraint l t2 (Infer_Tapp [] Tint_num)
      add_constraint l t3 (Infer_Tapp [] Tint_num)
      return (Infer_Tapp [uvar] Tvector_num)
  | .CopyVecArr, [t1, t2, t3, t4, t5] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [uvar] Tvector_num)
      add_constraint l t2 (Infer_Tapp [] Tint_num)
      add_constraint l t3 (Infer_Tapp [] Tint_num)
      add_constraint l t4 (Infer_Tapp [uvar] Tarray_num)
      add_constraint l t5 (Infer_Tapp [] Tint_num)
      return (Infer_Tapp [] Ttup_num)
  | .CopyArrVec, [t1, t2, t3] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [uvar] Tarray_num)
      add_constraint l t2 (Infer_Tapp [] Tint_num)
      add_constraint l t3 (Infer_Tapp [] Tint_num)
      return (Infer_Tapp [uvar] Tvector_num)
  | .CopyArrArr, [t1, t2, t3, t4, t5] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [uvar] Tarray_num)
      add_constraint l t2 (Infer_Tapp [] Tint_num)
      add_constraint l t3 (Infer_Tapp [] Tint_num)
      add_constraint l t4 (Infer_Tapp [uvar] Tarray_num)
      add_constraint l t5 (Infer_Tapp [] Tint_num)
      return (Infer_Tapp [] Ttup_num)
  | .VfromList, [t] => do
      let uvar ← fresh_uvar
      add_constraint l t (Infer_Tapp [uvar] Tlist_num)
      return (Infer_Tapp [uvar] Tvector_num)
  | .Vsub, [t1, t2] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [uvar] Tvector_num)
      add_constraint l t2 (Infer_Tapp [] Tint_num)
      return uvar
  | .Vlength, [t] => do
      let uvar ← fresh_uvar
      add_constraint l t (Infer_Tapp [uvar] Tvector_num)
      return (Infer_Tapp [] Tint_num)
  | .Aalloc, [t1, t2] => do
      add_constraint l t1 (Infer_Tapp [] Tint_num)
      return (Infer_Tapp [t2] Tarray_num)
  | .AallocEmpty, [t1] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [] Ttup_num)
      return (Infer_Tapp [uvar] Tarray_num)
  | .Asub, [t1, t2] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [uvar] Tarray_num)
      add_constraint l t2 (Infer_Tapp [] Tint_num)
      return uvar
  | .Alength, [t] => do
      let uvar ← fresh_uvar
      add_constraint l t (Infer_Tapp [uvar] Tarray_num)
      return (Infer_Tapp [] Tint_num)
  | .Aupdate, [t1, t2, t3] => do
      add_constraint l t1 (Infer_Tapp [t3] Tarray_num)
      add_constraint l t2 (Infer_Tapp [] Tint_num)
      return (Infer_Tapp [] Ttup_num)
  | .ListAppend, [t1, t2] => do
      let uvar ← fresh_uvar
      add_constraint l t1 (Infer_Tapp [uvar] Tlist_num)
      add_constraint l t2 (Infer_Tapp [uvar] Tlist_num)
      return (Infer_Tapp [uvar] Tlist_num)
  | .UnsafeIndexArith _, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .UnsafeIndexTest _, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Vsub_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Strsub_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Asub_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Aupdate_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Aw8sub_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Aw8update_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .XorAw8Str_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Aw8subBit_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Aw8updateBit_unsafe, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .AallocFixed, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Eval, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .Env_id, _ => failwith l (mlit "Unsafe ops do not have a type")
  | .ThunkOp _, _ => failwith l (mlit "Thunk ops do not have a type")
  | .Arith _ _, _ => failwith l (mlit "Type mismatch")
  | .FromTo _ _, _ => failwith l (mlit "Type mismatch")
  | .Test _ _, _ => failwith l (mlit "Type mismatch")
  | _, _ => failwith l (op_n_args_msg op ts.length)

/- HOL4: ienv_con_arity ienv cn =
    case nsLookup ienv.inf_c cn of
    | NONE => 0
    | SOME (tvs,ts,tn) => LENGTH ts -/
def ienv_con_arity (ienv : inf_env) (cn : «namespace».id modN conN) : Nat :=
  match nsLookup ienv.inf_c cn with
  | none => 0
  | some (_, ts, _) => ts.length

/- HOL4: (infer_shape l ienv AnyA t = return ()) ∧
  (infer_shape l ienv (PrimA ty) t =
    add_constraint l t (Infer_Tapp [] (t_num_of ty))) ∧
  (infer_shape l ienv (ConsA cn) t =
    do (t', bindings) <-
         infer_p l ienv (Pcon (SOME cn) (REPLICATE (ienv_con_arity ienv cn) Pany));
       add_constraint l t t'
    od) ∧
  (infer_shape l ienv (TupleA sas) t =
    do ts <- n_fresh_uvar (LENGTH sas);
       () <- add_constraint l t (Infer_Tapp ts Ttup_num);
       infer_shapes l ienv sas ts
    od) ∧
  (infer_shape l ienv (ListA sa) t =
    do t1 <- fresh_uvar;
       () <- add_constraint l t (Infer_Tapp [t1] Tlist_num);
       infer_shape l ienv sa t1
    od) ∧
  (infer_shapes l ienv [] [] = return ()) ∧
  (infer_shapes l ienv (sa::sas) (t::ts) =
    do () <- infer_shape l ienv sa t;
       infer_shapes l ienv sas ts
    od) ∧
  (infer_shapes l ienv _ _ = failwith l «Shape assertion arity mismatch») -/
mutual
def infer_shape (l : loc_err_info) (ienv : inf_env) : shape_assert → infer_t → InferM Unit
  | .AnyA, _ => st_ex_return ()
  | .PrimA ty, t => add_constraint l t (Tem (t_num_of ty))
  | .ConsA cn, t => do
    let (t', _) ← infer_p l ienv (.Pcon (some cn) (REPLICATE (ienv_con_arity ienv cn) .Pany))
    add_constraint l t t'
  | .TupleA sas, t => do
    let ts ← n_fresh_uvar sas.length
    add_constraint l t (.Infer_Tapp ts Ttup_num)
    infer_shapes l ienv sas ts
  | .ListA sa, t => do
    let t1 ← fresh_uvar
    add_constraint l t (.Infer_Tapp [t1] Tlist_num)
    infer_shape l ienv sa t1

/- HOL4: infer_shapes l ienv [] [] = return () -/
def infer_shapes (l : loc_err_info) (ienv : inf_env) : List shape_assert → List infer_t → InferM Unit
  | [], [] => st_ex_return ()
  | sa :: sas, t :: ts => st_ex_ignore_bind (infer_shape l ienv sa t) (infer_shapes l ienv sas ts)
  | _, _ => failwith l (mlit "Shape assertion arity mismatch")
end

/- HOL4: extend_dec_ienv ienv' ienv =
     <| inf_v := nsAppend ienv'.inf_v ienv.inf_v;
        inf_c := nsAppend ienv'.inf_c ienv.inf_c;
        inf_t := nsAppend ienv'.inf_t ienv.inf_t |> -/
def extend_dec_ienv (a b : inf_env) : inf_env :=
  ⟨nsAppend a.inf_v b.inf_v, nsAppend a.inf_c b.inf_c, nsAppend a.inf_t b.inf_t⟩

/- HOL4: open_ienv path (ienv:inf_env) =
    case nsOpen path ienv.inf_v of
    | NONE => NONE
    | SOME env_v =>
      case nsOpen path ienv.inf_c of
      | NONE => NONE
      | SOME env_c =>
        case nsOpen path ienv.inf_t of
        | NONE => NONE
        | SOME env_t =>
          SOME <|inf_v := env_v; inf_c := env_c; inf_t := env_t|> -/
def open_ienv (path : List modN) (ienv : inf_env) : Option inf_env := do
  let v ← nsOpen path ienv.inf_v
  let c ← nsOpen path ienv.inf_c
  let t ← nsOpen path ienv.inf_t
  return ⟨v, c, t⟩

/- HOL4: mod_path_to_string [] = «» ∧
  mod_path_to_string (mn::path) =
    if NULL path then mn else concat [mn; «.»; mod_path_to_string path] -/
def mod_path_to_string : List modN → mlstring
  | [] => mlit ""
  | mn :: path => if path.isEmpty then mn else concat [mn, mlit ".", mod_path_to_string path]

/- HOL4: infer_open l path ienv =
    case open_ienv path ienv of
    | NONE =>
      failwith l (concat [«Undefined module: »; mod_path_to_string path])
    | SOME opened => return opened -/
def infer_open (l : loc_err_info) (path : List modN) (ienv : inf_env) : Action σ Diagnostic inf_env :=
  match open_ienv path ienv with
  | none => failwith l (concat [mlit "Undefined module: ", mod_path_to_string path])
  | some opened => st_ex_return opened

private def functionBindings (funs : List (varN × varN × exp)) (n : Nat) (ts : List infer_t) :
    «namespace» modN varN (Nat × infer_t) :=
  alist_to_ns (MAP2 (fun f t => (f.1, (n, t))) funs ts)

/- HOL4: (infer_e l ienv (Raise e) =
    do t2 <- infer_e l ienv e;
       () <- add_constraint l t2 (Infer_Tapp [] Texn_num);
       t1 <- fresh_uvar;
       return t1
    od) ∧
  (infer_e l ienv (Handle e pes) =
    if pes = [] then
      failwith l («No patterns in handle»)
    else
      do t1 <- infer_e l ienv e;
         () <- infer_pes l ienv pes (Infer_Tapp [] Texn_num) t1;
         return t1
      od) ∧
  (infer_e l ienv (Lit (IntLit i)) =
    return (Infer_Tapp [] Tint_num)) ∧
  (infer_e l ienv (Lit (Char c)) =
    return (Infer_Tapp [] Tchar_num)) ∧
  (infer_e l ienv (Lit (StrLit s)) =
    return (Infer_Tapp [] Tstring_num)) ∧
  (infer_e l ienv (Lit (Word8 w)) =
    return (Infer_Tapp [] Tword8_num)) ∧
  (infer_e l ienv (Lit (Word64 _)) =
    return (Infer_Tapp [] Tword64_num)) ∧
  (infer_e l ienv (Lit (Float64 _)) =
    return (Infer_Tapp [] Tdouble_num)) ∧
  (infer_e l ienv (Var id) =
    do (tvs,t) <- lookup_st_ex l «variable» id ienv.inf_v;
       uvs <- n_fresh_uvar tvs;
       return (infer_deBruijn_subst uvs t)
    od) ∧
  (infer_e l ienv (Con cn_opt es) =
    case cn_opt of
        NONE =>
         do ts <- infer_es l ienv es;
            return (Infer_Tapp ts Ttup_num)
         od
      | SOME cn =>
         do (tvs',ts,tn) <- lookup_st_ex l «constructor» cn ienv.inf_c;
            ts'' <- infer_es l ienv es;
            ts' <- n_fresh_uvar (LENGTH tvs');
             guard (LENGTH ts'' = LENGTH ts) l
                   (concat [«Constructor »; id_to_string cn; « given »;
                            toString (&LENGTH ts''); « arguments, but expected »;
                            toString (&LENGTH ts)]);
            () <- add_constraints l ts'' (MAP (infer_type_subst (ZIP(tvs',ts'))) ts);
            return (Infer_Tapp ts' tn)
         od) ∧
  (infer_e l ienv (Fun x e) =
    do t1 <- fresh_uvar;
       t2 <- infer_e l (ienv with inf_v := nsBind x (0,t1) ienv.inf_v) e;
       return (Infer_Tapp [t1;t2] Tfn_num)
    od) ∧
  (infer_e l ienv (App op es) =
    do ts <- infer_es l ienv es;
       t <- constrain_op l op ts;
       return t
    od) ∧
  (infer_e l ienv (Log log e1 e2) =
    do t1 <- infer_e l ienv e1;
       t2 <- infer_e l ienv e2;
       () <- add_constraint l t1 (Infer_Tapp [] Tbool_num);
       () <- add_constraint l t2 (Infer_Tapp [] Tbool_num);
       return (Infer_Tapp [] Tbool_num)
    od) ∧
  (infer_e l ienv (If e1 e2 e3) =
    do t1 <- infer_e l ienv e1;
       () <- add_constraint l t1 (Infer_Tapp [] Tbool_num);
       t2 <- infer_e l ienv e2;
       t3 <- infer_e l ienv e3;
       () <- add_constraint l t2 t3;
       return t2
    od) ∧
  (infer_e l ienv (Mat e pes) =
    if pes = [] then
      failwith l («No patterns in case»)
    else
      do t1 <- infer_e l ienv e;
         t2 <- fresh_uvar;
         () <- infer_pes l ienv pes t1 t2;
         return t2
    od) ∧
  (infer_e l ienv (Let x e1 e2) =
      do t1 <- infer_e l ienv e1;
         t2 <- infer_e l (ienv with inf_v := nsOptBind x (0,t1) ienv.inf_v) e2;
         return t2
      od) ∧
  (infer_e l ienv (Letrec funs e) =
    do
      check_dups l (\n. concat [«Duplicate function name »; n;
                                « in mutually recursive function definition»])
                   (MAP FST funs);
       uvars <- n_fresh_uvar (LENGTH funs);
       env' <- return (nsAppend (alist_to_ns (list$MAP2 (\(f,x,e) uvar. (f,(0,uvar))) funs uvars)) ienv.inf_v);
       funs_ts <- infer_funs l (ienv with inf_v:=env') funs;
       () <- add_constraints l uvars funs_ts;
       t <- infer_e l (ienv with inf_v:=env') e;
       return t
    od) ∧
  (infer_e l ienv (Tannot e t) =
    do t' <- infer_e l ienv e ;
       t'' <- type_name_check_subst l
              (\tv. concat [«Type variable »; tv; « found in type annotation. »;
                            «Type variables are not supported in type annotations.»])
              ienv.inf_t [] t;
       () <- add_constraint l t' (infer_type_subst [] t'');
       return t'
     od) ∧
  (infer_e l ienv (Lannot e new_l) =
    infer_e (l with loc := SOME new_l) ienv e) ∧
  (infer_e l ienv (Open path e) =
    do opened <- infer_open l path ienv;
       infer_e l (extend_dec_ienv opened ienv) e
    od) ∧
  (infer_e l ienv (Assert e sa) =
    do t <- infer_e l ienv e;
       () <- infer_shape l ienv sa t;
       return t
    od) ∧
  (infer_es l ienv [] =
    return []) ∧
  (infer_es l ienv (e::es) =
    do t <- infer_e l ienv e;
       ts <- infer_es l ienv es;
       return (t::ts)
    od) ∧
  (infer_pes l ienv [] t1 t2 =
     return ()) ∧
  (infer_pes l ienv ((p,e)::pes) t1 t2 =
    do (t1', env') <- infer_p l ienv p;
      check_dups l (\n. concat [«Duplicate variable »; n; « in pattern»])
                (MAP FST env');
       () <- add_constraint l t1 t1' ;
       t2' <- infer_e l (ienv with inf_v := nsAppend (alist_to_ns (MAP (\(n,t). (n,(0,t))) env')) ienv.inf_v) e;
       () <- add_constraint l t2 t2';
       () <- infer_pes l ienv pes t1 t2;
       return ()
    od) ∧
  (infer_funs l ienv [] = return []) ∧
  (infer_funs l ienv ((f, x, e)::funs) =
    do uvar <- fresh_uvar;
       t <- infer_e l (ienv with inf_v := nsBind x (0,uvar) ienv.inf_v) e;
       ts <- infer_funs l ienv funs;
       return (Infer_Tapp [uvar;t] Tfn_num::ts)
    od) -/
mutual
def infer_e (l : loc_err_info) (ienv : inf_env) : exp → InferM infer_t
  | .Raise e => do
    let t ← infer_e l ienv e
    add_constraint l t (Tem Texn_num)
    fresh_uvar
  | .Handle e pes => do
    if pes.isEmpty then failwith l (mlit "No patterns in handle") else
      let t ← infer_e l ienv e
      infer_pes l ienv pes (Tem Texn_num) t
      return t
  | .Lit (.IntLit _) => st_ex_return (Tem Tint_num)
  | .Lit (.Char _) => st_ex_return (Tem Tchar_num)
  | .Lit (.StrLit _) => st_ex_return (Tem Tstring_num)
  | .Lit (.Word8 _) => st_ex_return (Tem Tword8_num)
  | .Lit (.Word64 _) => st_ex_return (Tem Tword64_num)
  | .Lit (.Float64 _) => st_ex_return (Tem Tdouble_num)
  | .Ident i => do
    let (tvs, t) ← lookup_st_ex l (mlit "variable") i ienv.inf_v
    return infer_deBruijn_subst (← n_fresh_uvar tvs) t
  | .Con none es => do return .Infer_Tapp (← infer_es l ienv es) Ttup_num
  | .Con (some cn) es => do
    let (tvs', ts, tn) ← lookup_st_ex l (mlit "constructor") cn ienv.inf_c
    let ts'' ← infer_es l ienv es
    let ts' ← n_fresh_uvar tvs'.length
    guard (ts''.length = ts.length) l (concat [mlit "Constructor ", id_to_string cn, mlit " given ",
      mlint.toString ts''.length, mlit " arguments, but expected ", mlint.toString ts.length])
    add_constraints l ts'' (ts.map (infer_type_subst (ZIP (tvs', ts'))))
    return .Infer_Tapp ts' tn
  | .Fun x e => do
    let t1 ← fresh_uvar
    let t2 ← infer_e l { ienv with inf_v := nsBind x (0, t1) ienv.inf_v } e
    return .Infer_Tapp [t1, t2] Tfn_num
  | .App op es => do constrain_op l op (← infer_es l ienv es)
  | .Log _ e1 e2 => do
    let t1 ← infer_e l ienv e1
    let t2 ← infer_e l ienv e2
    add_constraint l t1 (Tem Tbool_num)
    add_constraint l t2 (Tem Tbool_num)
    return Tem Tbool_num
  | .If e1 e2 e3 => do
    let t1 ← infer_e l ienv e1
    add_constraint l t1 (Tem Tbool_num)
    let t2 ← infer_e l ienv e2
    let t3 ← infer_e l ienv e3
    add_constraint l t2 t3
    return t2
  | .Mat e pes => do
    if pes.isEmpty then failwith l (mlit "No patterns in case") else
      let t1 ← infer_e l ienv e
      let t2 ← fresh_uvar
      infer_pes l ienv pes t1 t2
      return t2
  | .Let x e1 e2 => do
    let t ← infer_e l ienv e1
    infer_e l { ienv with inf_v := nsOptBind x (0, t) ienv.inf_v } e2
  | .Letrec funs e => do
    check_dups l (fun n => concat [mlit "Duplicate function name ", n,
      mlit " in mutually recursive function definition"]) (funs.map Prod.fst)
    let uvars ← n_fresh_uvar funs.length
    let ienv' := { ienv with inf_v := nsAppend (functionBindings funs 0 uvars) ienv.inf_v }
    let funs_ts ← infer_funs l ienv' funs
    add_constraints l uvars funs_ts
    infer_e l ienv' e
  | .Tannot e t => do
    let t' ← infer_e l ienv e
    let t'' ← type_name_check_subst l (fun tv => concat [mlit "Type variable ", tv,
      mlit " found in type annotation. ", mlit "Type variables are not supported in type annotations."]) ienv.inf_t [] t
    add_constraint l t' (infer_type_subst [] t'')
    return t'
  | .Lannot e loc => infer_e { l with loc := some loc } ienv e
  | .Open path e => do
    let opened ← infer_open l path ienv
    infer_e l (extend_dec_ienv opened ienv) e
  | .Assert e sa => do
    let t ← infer_e l ienv e
    infer_shape l ienv sa t
    return t

/- HOL4: infer_es l ienv [] = return [] -/
def infer_es (l : loc_err_info) (ienv : inf_env) : List exp → InferM (List infer_t)
  | [] => st_ex_return []
  | e :: es => do
    let t ← infer_e l ienv e
    let ts ← infer_es l ienv es
    return t :: ts

/- HOL4: infer_pes l ienv [] t1 t2 = return () -/
def infer_pes (l : loc_err_info) (ienv : inf_env) : List (pat × exp) → infer_t → infer_t → InferM Unit
  | [], _, _ => st_ex_return ()
  | (p, e) :: pes, t1, t2 => do
    let (t1', env') ← infer_p l ienv p
    check_dups l (fun n => concat [mlit "Duplicate variable ", n, mlit " in pattern"]) (env'.map Prod.fst)
    add_constraint l t1 t1'
    let bindings := alist_to_ns (env'.map (fun (n, t) => (n, (0, t))))
    let t2' ← infer_e l { ienv with inf_v := nsAppend bindings ienv.inf_v } e
    add_constraint l t2 t2'
    infer_pes l ienv pes t1 t2

/- HOL4: infer_funs l ienv [] = return [] -/
def infer_funs (l : loc_err_info) (ienv : inf_env) : List (varN × varN × exp) → InferM (List infer_t)
  | [] => st_ex_return []
  | (_, x, e) :: funs => do
    let uvar ← fresh_uvar
    let t ← infer_e l { ienv with inf_v := nsBind x (0, uvar) ienv.inf_v } e
    let ts ← infer_funs l ienv funs
    return .Infer_Tapp [uvar, t] Tfn_num :: ts
end

/- HOL4: lift_ienv mn ienv =
    <| inf_v := nsLift mn ienv.inf_v;
       inf_c := nsLift mn ienv.inf_c;
       inf_t := nsLift mn ienv.inf_t |> -/
def lift_ienv (mn : modN) (ienv : inf_env) : inf_env :=
  ⟨nsLift mn ienv.inf_v, nsLift mn ienv.inf_c, nsLift mn ienv.inf_t⟩

/- HOL4: (infer_d ienv (Dlet locs p e) =
  do () <- init_state;
     n <- get_next_uvar;
     t1 <- infer_e <| loc := SOME locs; err := ienv.inf_t |> ienv e;
     (t2,env') <- infer_p <| loc := SOME locs; err := ienv.inf_t |> ienv p;
     check_dups <| loc := SOME locs; err := ienv.inf_t |>
                   (\n. concat [«Duplicate variable »; n;
                                « in the left-hand side of a definition»])
                (MAP FST env');
     () <- add_constraint <| loc := SOME locs; err := ienv.inf_t |> t1 t2;
     ts <- apply_subst_list (MAP SND env');
     (num_tvs, s, ts') <- return (generalise_list n 0 FEMPTY ts);
     () <- guard (num_tvs = 0 ∨ is_value e) <| loc := SOME locs; err := ienv.inf_t |>
                 («Value restriction violated»);
     return <| inf_v := alist_to_ns (ZIP (MAP FST env', MAP (\t. (num_tvs, t)) ts'));
               inf_c := nsEmpty;
               inf_t := nsEmpty |>
  od) ∧
(infer_d ienv (Dletrec locs funs) =
  do
    check_dups <| loc := SOME locs; err := ienv.inf_t |>
       (\n. concat [«Duplicate function name »; n;
            « a mutually recursive function definition»])
               (MAP FST funs);
     () <- init_state;
     next <- get_next_uvar;
     uvars <- n_fresh_uvar (LENGTH funs);
     env' <- return (nsAppend (alist_to_ns (list$MAP2 (\(f,x,e) uvar. (f,(0,uvar))) funs uvars)) ienv.inf_v);
     funs_ts <- infer_funs <| loc := SOME locs; err := ienv.inf_t |>
                           (ienv with inf_v:= env') funs;
     () <- add_constraints <| loc := SOME locs; err := ienv.inf_t |> uvars funs_ts;
     ts <- apply_subst_list uvars;
     (num_gen,s,ts') <- return (generalise_list next 0 FEMPTY ts);
     return <| inf_v := alist_to_ns (list$MAP2 (\(f,x,e) t. (f,(num_gen,t))) funs ts');
               inf_c := nsEmpty;
               inf_t := nsEmpty |>
  od) ∧
(infer_d ienv (Dtype locs tdefs) =
  do
     tids <- n_fresh_id (LENGTH tdefs);
     ienvT1 <- return (alist_to_ns (MAP2 (\ (tvs,tn,ctors) i . (tn, (tvs, Tapp (MAP Tvar tvs) i))) tdefs tids));
     ienvT2 <- return (nsAppend ienvT1 ienv.inf_t);
     check_type_definition <| loc := SOME locs; err := ienv.inf_t |> ienvT2 tdefs;
     return <| inf_v := nsEmpty;
               inf_c := build_ctor_tenv ienvT2 tdefs tids;
               inf_t := ienvT1 |>
  od) ∧
(infer_d ienv (Dtabbrev locs tvs tn t) =
  do
    check_dups <| loc := SOME locs; err := ienv.inf_t |>
       (\n. concat [«Duplicate type variable bindings for »;
                    n; « in type abbreviation »;
                    tn])
              tvs;
     t' <- type_name_check_subst <| loc := SOME locs; err := ienv.inf_t |>
            (\tv. concat [«Unbound type variable »; tv; « in type abbreviation »; tn])
            ienv.inf_t tvs t;
     return <| inf_v := nsEmpty;
               inf_c := nsEmpty;
               inf_t := nsSing tn (tvs,t') |>
  od) ∧
(infer_d ienv (Dexn locs cn ts) =
  do
    ts' <- type_name_check_subst_list <| loc := SOME locs; err := ienv.inf_t |>
            (\tv. concat [«Type variable »; tv; « found in declaration of exception »; cn;
                          «. Type variables are not allowed in exception declarations.»])
            ienv.inf_t [] ts;
    return <| inf_v := nsEmpty;
              inf_c := nsSing cn ([], ts', Texn_num);
              inf_t := nsEmpty |>
  od) ∧
(infer_d ienv (Dopen locs path) =
  infer_open <|loc := SOME locs; err := ienv.inf_t|> path ienv) ∧
(infer_d ienv (Denv n) =
  failwith <| loc := NONE; err := ienv.inf_t |>
    («Env declaration (Denv) is not supported.»)) ∧
(infer_d ienv (Dmod mn ds) =
  do ienv' <- infer_ds ienv ds;
     return (lift_ienv mn ienv')
  od) ∧
(infer_d ienv (Dlocal lds ds) =
  do ienv' <- infer_ds ienv lds;
    infer_ds (extend_dec_ienv ienv' ienv) ds
  od) ∧
(infer_ds ienv [] =
  return <| inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty |>) ∧
(infer_ds ienv (d::ds) =
  do
    ienv' <- infer_d ienv d;
    ienv'' <- infer_ds (extend_dec_ienv ienv' ienv) ds;
    return (extend_dec_ienv ienv'' ienv')
  od) -/
mutual
def infer_d (ienv : inf_env) : dec → InferM inf_env
  | .Dlet loc p e => do
    let l : loc_err_info := ⟨some loc, ienv.inf_t⟩
    init_state
    let n ← get_next_uvar
    let t1 ← infer_e l ienv e
    let (t2, bindings) ← infer_p l ienv p
    check_dups l (fun x => concat [mlit "Duplicate variable ", x,
      mlit " in the left-hand side of a definition"]) (bindings.map Prod.fst)
    add_constraint l t1 t2
    let ts ← apply_subst_list (bindings.map Prod.snd)
    let (num_tvs, _, ts') := generalise_list n 0 FEMPTY ts
    guard (num_tvs = 0 ∨ is_value e) l (mlit "Value restriction violated")
    return ⟨alist_to_ns (ZIP (bindings.map Prod.fst, ts'.map (fun t => (num_tvs, t)))), nsEmpty, nsEmpty⟩
  | .Dletrec loc funs => do
    let l : loc_err_info := ⟨some loc, ienv.inf_t⟩
    check_dups l (fun n => concat [mlit "Duplicate function name ", n,
      mlit " a mutually recursive function definition"]) (funs.map Prod.fst)
    init_state
    let next ← get_next_uvar
    let uvars ← n_fresh_uvar funs.length
    let v := nsAppend (functionBindings funs 0 uvars) ienv.inf_v
    let funs_ts ← infer_funs l { ienv with inf_v := v } funs
    add_constraints l uvars funs_ts
    let ts ← apply_subst_list uvars
    let (n, _, ts') := generalise_list next 0 FEMPTY ts
    return ⟨functionBindings funs n ts', nsEmpty, nsEmpty⟩
  | .Dtype loc tdefs => do
    let tids ← n_fresh_id tdefs.length
    let newTypes := alist_to_ns (MAP2 (fun (tvs, tn, _) i => (tn, (tvs, Tapp (tvs.map Tvar) i))) tdefs tids)
    let allTypes := nsAppend newTypes ienv.inf_t
    check_type_definition ⟨some loc, ienv.inf_t⟩ allTypes tdefs
    return ⟨nsEmpty, build_ctor_tenv allTypes tdefs tids, newTypes⟩
  | .Dtabbrev loc tvs tn t => do
    let l : loc_err_info := ⟨some loc, ienv.inf_t⟩
    check_dups l (fun n => concat [mlit "Duplicate type variable bindings for ", n,
      mlit " in type abbreviation ", tn]) tvs
    let t' ← type_name_check_subst l (fun tv => concat [mlit "Unbound type variable ", tv,
      mlit " in type abbreviation ", tn]) ienv.inf_t tvs t
    return ⟨nsEmpty, nsEmpty, nsSing tn (tvs, t')⟩
  | .Dexn loc cn ts => do
    let ts' ← type_name_check_subst_list ⟨some loc, ienv.inf_t⟩ (fun tv => concat [mlit "Type variable ", tv,
      mlit " found in declaration of exception ", cn, mlit ". Type variables are not allowed in exception declarations."])
      ienv.inf_t [] ts
    return ⟨nsEmpty, nsSing cn ([], ts', Texn_num), nsEmpty⟩
  | .Dopen loc path => infer_open ⟨some loc, ienv.inf_t⟩ path ienv
  | .Denv _ => failwith ⟨none, ienv.inf_t⟩ (mlit "Env declaration (Denv) is not supported.")
  | .Dmod mn ds => do return lift_ienv mn (← infer_ds ienv ds)
  | .Dlocal lds ds => do
    let env' ← infer_ds ienv lds
    infer_ds (extend_dec_ienv env' ienv) ds

/- HOL4: infer_ds ienv [] = return <| inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty |> -/
def infer_ds (ienv : inf_env) : List dec → InferM inf_env
  | [] => st_ex_return ⟨nsEmpty, nsEmpty, nsEmpty⟩
  | d :: ds => do
    let env' ← infer_d ienv d
    let env'' ← infer_ds (extend_dec_ienv env' ienv) ds
    return extend_dec_ienv env'' env'
end

/- HOL4: start_type_id = 15 -/
def start_type_id : Nat := 15

/- HOL4: infertype_prog ienv prog =
    case FST (infer_ds ienv prog (init_infer_state <| next_uvar := 0; subst := FEMPTY; next_id := start_type_id |>)) of
    | M_success new_ienv => M_success (extend_dec_ienv new_ienv ienv)
    | M_failure x => M_failure x -/
def infertype_prog (ienv : inf_env) (prog : List dec) : exc inf_env Diagnostic :=
  match (infer_ds ienv prog (init_infer_state ⟨0, FEMPTY, start_type_id⟩)).1 with
  | .M_success env => .M_success (extend_dec_ienv env ienv)
  | .M_failure x => .M_failure x

/- HOL4: infertype_prog_inc (ienv, next_id) prog =
  case infer_ds ienv prog (init_infer_state <| next_id := next_id |>) of
    (M_success new_ienv, st) =>
    (M_success (extend_dec_ienv new_ienv ienv, st.next_id))
  | (M_failure x, _) => M_failure x -/
def infertype_prog_inc (config : inf_env × Nat) (prog : List dec) : exc (inf_env × Nat) Diagnostic :=
  let (ienv, next_id) := config
  match infer_ds ienv prog ⟨0, FEMPTY, next_id⟩ with
  | (.M_success env, st) => .M_success (extend_dec_ienv env ienv, st.next_id)
  | (.M_failure x, _) => .M_failure x

/- HOL4: init_config : inf_env =
    <| inf_c := primTypes$prim_tenv.c;
       inf_v := nsEmpty;
       inf_t := primTypes$prim_tenv.t|> -/
def init_config : inf_env := ⟨nsEmpty, primTypes.prim_tenv.c, primTypes.prim_tenv.t⟩

/- HOL4: (infer_deBruijn_inc n (Infer_Tvar_db m) =
    Infer_Tvar_db (m + n)) ∧
  (infer_deBruijn_inc n (Infer_Tapp ts tn) =
    Infer_Tapp (MAP (infer_deBruijn_inc n) ts) tn) ∧
  (infer_deBruijn_inc n (Infer_Tuvar m) =
    Infer_Tuvar m) -/
def infer_deBruijn_inc (n : Nat) : infer_t → infer_t
  | .Infer_Tvar_db m => .Infer_Tvar_db (m + n)
  | .Infer_Tapp ts tn => .Infer_Tapp (ts.map (infer_deBruijn_inc n)) tn
  | .Infer_Tuvar m => .Infer_Tuvar m

/- HOL4: (infer_subst s (Infer_Tvar_db n) = Infer_Tvar_db n) ∧
  (infer_subst s (Infer_Tapp ts tc) = Infer_Tapp (MAP (infer_subst s) ts) tc) ∧
  (infer_subst s (Infer_Tuvar n) =
    case FLOOKUP s n of
        NONE => Infer_Tuvar n
      | SOME m => Infer_Tvar_db m) -/
def infer_subst (s : fmap Nat Nat) : infer_t → infer_t
  | .Infer_Tvar_db n => .Infer_Tvar_db n
  | .Infer_Tapp ts tc => .Infer_Tapp (ts.map (infer_subst s)) tc
  | .Infer_Tuvar n =>
    match FLOOKUP s n with
    | none => .Infer_Tuvar n
    | some m => .Infer_Tvar_db m

/- HOL4: (pure_add_constraints s [] s' = (s = s')) ∧
(pure_add_constraints s1 ((t1,t2)::rest) s' =
  ?s2. (t_unify s1 t1 t2 = SOME s2) ∧
       pure_add_constraints s2 rest s') -/
def pure_add_constraints (s : fmap Nat infer_t) : List (infer_t × infer_t) → fmap Nat infer_t → Prop
  | [], s' => s = s'
  | (t1, t2) :: rest, s' => ∃ s2, unify.t_unify s t1 t2 = some s2 ∧ pure_add_constraints s2 rest s'

/- HOL4: (check_t n uvars (Infer_Tuvar v) = (v ∈ uvars)) ∧
  (check_t n uvars (Infer_Tvar_db n') =
    (n' < n)) ∧
  (check_t n uvars (Infer_Tapp ts tc) = EVERY (check_t n uvars) ts) -/
def check_t (n : Nat) (uvars : set Nat) : infer_t → Prop
  | .Infer_Tuvar v => uvars v
  | .Infer_Tvar_db k => k < n
  | .Infer_Tapp ts _ => ∀ t ∈ ts, check_t n uvars t

/- HOL4: ienv_val_ok uvars env =
  nsAll (\x (tvs,t). check_t tvs uvars t) env -/
def ienv_val_ok {m v : Type} (uvars : set Nat) (env : «namespace» m v (Nat × infer_t)) : Prop :=
  nsAll (fun _ (tvs, t) => check_t tvs uvars t) env

/- HOL4: check_s tvs uvs s =
  !uv. uv ∈ FDOM s ⇒ check_t tvs uvs (s ' uv) -/
def check_s {κ : Type} (tvs : Nat) (uvs : set Nat) (s : fmap κ infer_t) : Prop :=
  ∀ uv, FDOM s uv → check_t tvs uvs (FAPPLY s uv)

/- HOL4: sub_completion tvs next_uvar s1 extra_constraints s2 =
  (pure_add_constraints s1 extra_constraints s2 ∧
   (count next_uvar SUBSET FDOM s2) ∧
   (!uv. uv ∈ FDOM s2 ⇒ check_t tvs {} (t_walkstar s2 (Infer_Tuvar uv)))) -/
def sub_completion (tvs next_uvar : Nat) (s1 : fmap Nat infer_t)
    (extra_constraints : List (infer_t × infer_t)) (s2 : fmap Nat infer_t) : Prop :=
  pure_add_constraints s1 extra_constraints s2 ∧ SUBSET (count next_uvar) (FDOM s2) ∧
    ∀ uv, FDOM s2 uv → check_t tvs EMPTY (unify.t_walkstar s2 (.Infer_Tuvar uv))

/- HOL4: alist_nub [] = [] /\
  alist_nub ((x,y)::xs) = (x,y) :: alist_nub (FILTER (\t. x <> FST t) xs) -/
def alist_nub {α β : Type} : List (α × β) → List (α × β)
  | [] => []
  | (x, y) :: xs => (x, y) :: alist_nub (xs.filter (fun t => decide (x ≠ t.1)))
termination_by xs => xs.length
decreasing_by
  simp only [List.length_cons, List.length_unattach]
  apply Nat.lt_succ_of_le
  simpa using List.length_filter_le (fun t => decide (x ≠ t.val.1)) xs.attach

/- HOL4: ns_nub (Bind xs ys) = Bind (alist_nub xs) (alist_nub (inner_ns_nubs ys)) ∧
  inner_ns_nubs [] = [] ∧
  inner_ns_nubs ((x,y)::tl) = (x, ns_nub y)::inner_ns_nubs tl -/
mutual
def ns_nub {m n v : Type} : «namespace» m n v → «namespace» m n v
  | .Bind xs ys => .Bind (alist_nub xs) (alist_nub (inner_ns_nubs ys))

/- HOL4: inner_ns_nubs ((x,y)::tl) = (x, ns_nub y)::inner_ns_nubs tl -/
def inner_ns_nubs {m n v : Type} : List (m × «namespace» m n v) → List (m × «namespace» m n v)
  | [] => []
  | (x, y) :: tl => (x, ns_nub y) :: inner_ns_nubs tl
end

/- HOL4: (ns_to_alist (Bind [] []) = []) /\
  (ns_to_alist (Bind [] ((n,x)::ms)) =
    MAP (\(x,y). (n ^ «.» ^ x,y)) (ns_to_alist x) ++
    ns_to_alist (Bind [] ms)) /\
  (ns_to_alist (Bind ((s,x)::xs) m) = (s,x) :: ns_to_alist (Bind xs m)) -/
def ns_to_alist {α : Type} : «namespace» mlstring mlstring α → List (mlstring × α)
  | .Bind [] [] => []
  | .Bind [] ((n, x) :: ms) =>
    (ns_to_alist x).map (fun (k, v) => (concat [n, mlit ".", k], v)) ++ ns_to_alist (.Bind [] ms)
  | .Bind ((s, x) :: xs) m => (s, x) :: ns_to_alist (.Bind xs m)
termination_by env => sizeOf env
decreasing_by all_goals hol_decr

/- HOL4: inf_env_to_types_string s =
    let l = ns_to_alist (ns_nub s.inf_v) in
    let xs = MAP (\(n,_,t). concat [n; «: »;
                                    inf_type_to_string s.inf_t t;
                                    «\n»;]) l in
       REVERSE xs -/
def inf_env_to_types_string (s : inf_env) : List mlstring :=
  let l := ns_to_alist (ns_nub s.inf_v)
  (l.map (fun (n, _, t) => concat [n, mlit ": ", inf_type_to_string s.inf_t t, mlit "\n"])).reverse

/- HOL4: ∀f $o n. loc_err_info $o n with loc updated_by f = loc_err_info (f $o) n -/
def loc_err_info.loc_fupd (f : Option ast.locs → Option ast.locs) (r : loc_err_info) : loc_err_info :=
  { r with loc := f r.loc }

/- HOL4: ∀f $o n. loc_err_info $o n with err updated_by f = loc_err_info $o (f n) -/
def loc_err_info.err_fupd (f : err_var → err_var) (r : loc_err_info) : loc_err_info :=
  { r with err := f r.err }

/- HOL4: ∀a0 a1 f. loc_err_info_CASE (loc_err_info a0 a1) f = f a0 a1 -/
def loc_err_info_CASE (r : loc_err_info) (f : Option ast.locs → err_var → α) : α := f r.loc r.err

/- HOL4: (∀a. loc_err_info_ABS (loc_err_info_REP a) = a) ∧ ∀r. (λx. T) r ⇔ loc_err_info_REP (loc_err_info_ABS r) = r -/
opaque loc_err_info_bij : HOL.Aux.DatatypeBijection (Option ast.locs × err_var) loc_err_info := {
  abs := fun (x0, x1) => ⟨x0, x1⟩
  rep := fun r => (r.loc, r.err)
  abs_rep := by intro r; cases r; rfl
  rep_abs := by rintro ⟨x0, x1⟩; rfl
}

/- HOL4: loc_err_info_ABS (loc_err_info_REP a) = a -/
def loc_err_info_ABS := loc_err_info_bij.abs

/- HOL4: loc_err_info_REP (loc_err_info_ABS r) = r -/
def loc_err_info_REP := loc_err_info_bij.rep

/- HOL4: loc_err_info_CONS = loc_err_info_ABS -/
abbrev loc_err_info_CONS := loc_err_info_ABS

/- HOL4: ∀f0 n f n0. infer_st n f n0 with next_uvar updated_by f0 = infer_st (f0 n) f n0 -/
def infer_st.next_uvar_fupd (f : Nat → Nat) (r : infer_st) : infer_st :=
  { r with next_uvar := f r.next_uvar }

/- HOL4: ∀f0 n f n0. infer_st n f n0 with subst updated_by f0 = infer_st n (f0 f) n0 -/
def infer_st.subst_fupd (f : fmap type_ident infer_t → fmap type_ident infer_t) (r : infer_st) : infer_st :=
  { r with subst := f r.subst }

/- HOL4: ∀f0 n f n0. infer_st n f n0 with next_id updated_by f0 = infer_st n f (f0 n0) -/
def infer_st.next_id_fupd (f : Nat → Nat) (r : infer_st) : infer_st :=
  { r with next_id := f r.next_id }

/- HOL4: ∀a0 a1 a2 f. infer_st_CASE (infer_st a0 a1 a2) f = f a0 a1 a2 -/
def infer_st_CASE (r : infer_st) (f : Nat → fmap type_ident infer_t → Nat → α) : α := f r.next_uvar r.subst r.next_id

/- HOL4: (∀a. infer_st_ABS (infer_st_REP a) = a) ∧ ∀r. (λx. T) r ⇔ infer_st_REP (infer_st_ABS r) = r -/
opaque infer_st_bij : HOL.Aux.DatatypeBijection (Nat × fmap type_ident infer_t × Nat) infer_st := {
  abs := fun (x0, x1, x2) => ⟨x0, x1, x2⟩
  rep := fun r => (r.next_uvar, r.subst, r.next_id)
  abs_rep := by intro r; cases r; rfl
  rep_abs := by rintro ⟨x0, x1, x2⟩; rfl
}

/- HOL4: infer_st_ABS (infer_st_REP a) = a -/
def infer_st_ABS := infer_st_bij.abs

/- HOL4: infer_st_REP (infer_st_ABS r) = r -/
def infer_st_REP := infer_st_bij.rep

/- HOL4: infer_st_CONS = infer_st_ABS -/
abbrev infer_st_CONS := infer_st_ABS

/- HOL4: ∀f n n0 n1. inf_env n n0 n1 with inf_v updated_by f = inf_env (f n) n0 n1 -/
def inf_env.inf_v_fupd (f : «namespace» modN varN (Nat × infer_t) → «namespace» modN varN (Nat × infer_t)) (r : inf_env) : inf_env :=
  { r with inf_v := f r.inf_v }

/- HOL4: ∀f n n0 n1. inf_env n n0 n1 with inf_c updated_by f = inf_env n (f n0) n1 -/
def inf_env.inf_c_fupd (f : tenv_ctor → tenv_ctor) (r : inf_env) : inf_env :=
  { r with inf_c := f r.inf_c }

/- HOL4: ∀f n n0 n1. inf_env n n0 n1 with inf_t updated_by f = inf_env n n0 (f n1) -/
def inf_env.inf_t_fupd (f : tenv_abbrev → tenv_abbrev) (r : inf_env) : inf_env :=
  { r with inf_t := f r.inf_t }

/- HOL4: ∀a0 a1 a2 f. inf_env_CASE (inf_env a0 a1 a2) f = f a0 a1 a2 -/
def inf_env_CASE (r : inf_env) (f : «namespace» modN varN (Nat × infer_t) → tenv_ctor → tenv_abbrev → α) : α := f r.inf_v r.inf_c r.inf_t

/- HOL4: (∀a. inf_env_ABS (inf_env_REP a) = a) ∧ ∀r. (λx. T) r ⇔ inf_env_REP (inf_env_ABS r) = r -/
opaque inf_env_bij : HOL.Aux.DatatypeBijection («namespace» modN varN (Nat × infer_t) × tenv_ctor × tenv_abbrev) inf_env := {
  abs := fun (x0, x1, x2) => ⟨x0, x1, x2⟩
  rep := fun r => (r.inf_v, r.inf_c, r.inf_t)
  abs_rep := by intro r; cases r; rfl
  rep_abs := by rintro ⟨x0, x1, x2⟩; rfl
}

/- HOL4: inf_env_ABS (inf_env_REP a) = a -/
def inf_env_ABS := inf_env_bij.abs

/- HOL4: inf_env_REP (inf_env_ABS r) = r -/
def inf_env_REP := inf_env_bij.rep

/- HOL4: inf_env_CONS = inf_env_ABS -/
abbrev inf_env_CONS := inf_env_ABS

/- HOL4: ∀a0 a1.
    loc_err_info_size (loc_err_info a0 a1) =
    1 +
    (option_size locs_size a0 +
     namespace_size mlstring_size mlstring_size (pair_size (list_size mlstring_size) t_size) a1) -/
def loc_err_info_size (r : loc_err_info) : Nat :=
  1 + (option_size ast.locs_size r.loc +
    namespace_size mlstring_size mlstring_size (pair_size (list_size mlstring_size) t_size) r.err)

/- HOL4: ∀a0 a1 a2. infer_st_size (infer_st a0 a1 a2) = 1 + (a0 + (fmap_size (λk. 0) (λv. 1 + infer_t_size v) a1 + a2)) -/
def infer_st_size (s : infer_st) : Nat :=
  1 + (s.next_uvar + (fmap_size (fun _ => 0) (fun v => 1 + infer_t_size v) s.subst + s.next_id))

/- HOL4: ∀a0 a1 a2.
    inf_env_size (inf_env a0 a1 a2) =
    1 +
    (namespace_size mlstring_size mlstring_size (pair_size (λx. x) infer_t_size) a0 +
     (namespace_size mlstring_size mlstring_size
        (pair_size (list_size mlstring_size) (pair_size (list_size t_size) (λx. x))) a1 +
      namespace_size mlstring_size mlstring_size (pair_size (list_size mlstring_size) t_size) a2)) -/
def inf_env_size (env : inf_env) : Nat :=
  1 + (namespace_size mlstring_size mlstring_size (pair_size (fun n => n) infer_t_size) env.inf_v +
    (namespace_size mlstring_size mlstring_size
      (pair_size (list_size mlstring_size) (pair_size (list_size t_size) (fun n => n))) env.inf_c +
     namespace_size mlstring_size mlstring_size (pair_size (list_size mlstring_size) t_size) env.inf_t))

open unify misc

set_option autoImplicit false

/- HOL4: (infer_type_subst s (Tvar tv) =
  case ALOOKUP s tv of
   | SOME t => t
   | NONE => Infer_Tvar_db 0) ∧ (infer_type_subst s (Tvar_db n) =
  Infer_Tvar_db n) ∧
(infer_type_subst s (Tapp ts tn) =
  Infer_Tapp (MAP (infer_type_subst s) ts) tn) -/
theorem infer_type_subst_alt :
    ∀ s tv n ts tn, infer_type_subst s (Tvar tv) = (match ALOOKUP s tv with
      | none => Infer_Tvar_db 0
      | some t => t) ∧ infer_type_subst s (Tvar_db n) = Infer_Tvar_db n ∧ infer_type_subst s (Tapp ts tn) =
      Infer_Tapp (MAP (infer_type_subst s) ts) tn := by
  intro s tv n ts tn
  refine ⟨?_, by simp [infer_type_subst], ?_⟩
  · cases h : ALOOKUP s tv <;> simp [infer_type_subst, h]
  · rw [infer_type_subst]
    congr 1
    induction ts <;> simp_all [infer_type_subst_list, MAP]

/- HOL4: (infer_deBruijn_subst s (Infer_Tvar_db n) =
  if n < LENGTH s then
    EL n s
  else
    Infer_Tvar_db (n - LENGTH s)) ∧
(infer_deBruijn_subst s (Infer_Tapp ts tn) =
  Infer_Tapp (MAP (infer_deBruijn_subst s) ts) tn) ∧
(infer_deBruijn_subst s (Infer_Tuvar n) =
  Infer_Tuvar n) -/
theorem infer_deBruijn_subst_alt :
    ∀ s n ts tn, infer_deBruijn_subst s (Infer_Tvar_db n) = (if n < LENGTH s then EL n s else Infer_Tvar_db (n
      - LENGTH s)) ∧ infer_deBruijn_subst s (Infer_Tapp ts tn) = Infer_Tapp (MAP (infer_deBruijn_subst s) ts)
      tn ∧ infer_deBruijn_subst s (Infer_Tuvar n) = Infer_Tuvar n := by
  intro s n ts tn
  refine ⟨by simp [infer_deBruijn_subst], ?_, by simp [infer_deBruijn_subst]⟩
  rw [infer_deBruijn_subst]
  congr 1
  induction ts <;> simp_all [infer_deBruijn_subst_list, MAP]

/- HOL4: st_ex_bind (guard b l x) g =
  λs. if b then g () s else (M_failure (l.loc,x),s) -/
theorem bind_guard {σ β α : Type} :
    ∀ b l x (g : Unit → M σ β (Option ast.locs × α)), st_ex_bind (guard b l x) g = (fun s => if b then g () s else
      (M_failure (l.loc, x), s)) := by
  intro b l x g
  by_cases h : b <;> simp [guard, h] <;> rfl

/- HOL4: st_ex_ignore_bind (guard b l x) g =
  λs. if b then g s else (M_failure (l.loc,x),s) -/
theorem ignore_bind_guard {σ β α : Type} :
    ∀ b l x (g : M σ β (Option ast.locs × α)), st_ex_ignore_bind (guard b l x) g = (fun s => if b then g s else
      (M_failure (l.loc, x), s)) := by
  intro b l x g
  by_cases h : b <;> simp [guard, h] <;> rfl

/- HOL4: monad_bind x f =
  (λs.
     case x s of
     | (M_success (y,z),s) => f (y,z) s
     | (M_failure x,s) => (M_failure x,s)) -/
theorem st_ex_bind_pair {σ α β ε γ : Type} :
    ∀ (x : M σ (α × β) ε) (f : (α × β) → M σ γ ε), st_ex_bind x f = (fun s => (match x s with
      | (M_success (y, z), s) => f (y, z) s
      | (M_failure x, s) => (M_failure x, s))) := by
  intro x f; funext s
  rcases h : x s with ⟨v, t⟩
  cases v <;> simp [st_ex_bind, h]

/- HOL4: monad_bind x f =
  (λs.
     case x s of
     | (M_success (y,z,q),s) => f (y,z,q) s
     | (M_failure x,s) => (M_failure x,s)) -/
theorem st_ex_bind_triple {σ α β γ ε δ : Type} :
    ∀ (x : M σ (α × β × γ) ε) (f : (α × β × γ) → M σ δ ε), st_ex_bind x f = (fun s => (match x s with
      | (M_success (y, z, q), s) => f (y, z, q) s
      | (M_failure x, s) => (M_failure x, s))) := by
  intro x f; funext s
  rcases h : x s with ⟨v, t⟩
  cases v <;> simp [st_ex_bind, h]

/- HOL4: (∀l tenvT fvs t f.
     type_name_check_subst l f tenvT fvs t =
     λs:'a. case type_name_check_sub l tenvT fvs t s of
         | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
         | (M_failure (x,INL r),s) => (M_failure (x,r),s)
         | (M_success y,s) => (M_success y,s)) ∧
  (∀l tenvT fvs t f.
     type_name_check_subst_list l f tenvT fvs t =
     λs:'a. case type_name_check_sub_list l tenvT fvs t s of
         | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
         | (M_failure (x,INL r),s) => (M_failure (x,r),s)
         | (M_success y,s) => (M_success y,s)) -/
theorem to_type_name_check_sub {σ : Type} :
    (∀ l tenvT fvs t f, type_name_check_subst l f tenvT fvs t = (fun (s : σ) => (match type_name_check_sub l tenvT
        fvs t s with
      | (M_success y, s) => (M_success y, s)
      | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
      | (M_failure (x, Sum.inr r), s) => (M_failure (x, f r), s)))) ∧ (∀ l tenvT fvs t f, type_name_check_subst_list
      l f tenvT fvs t = (fun (s : σ) => (match type_name_check_sub_list l tenvT fvs t s with
      | (M_success y, s) => (M_success y, s)
      | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
      | (M_failure (x, Sum.inr r), s) => (M_failure (x, f r), s)))) := by
  constructor <;> intro l tenvT fvs t f <;> funext s
  · rcases h : type_name_check_sub l tenvT fvs t s with ⟨v,st⟩
    rcases v with a | ⟨loc, msg⟩
    · simp [type_name_check_subst, formatTypeError, h]
    · cases msg <;> simp [type_name_check_subst, formatTypeError, h]
  · rcases h : type_name_check_sub_list l tenvT fvs t s with ⟨v,st⟩
    rcases v with a | ⟨loc, msg⟩
    · simp [type_name_check_subst_list, formatTypeError, h]
    · cases msg <;> simp [type_name_check_subst_list, formatTypeError, h]

/- HOL4: (st_ex_bind (type_name_check_subst l f tenvT fvs t) g =
   λs:'a. case type_name_check_sub l tenvT fvs t s of
          | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
          | (M_failure (x,INL r),s) => (M_failure (x,r),s)
          | (M_success y,s) => g y s) ∧
  (st_ex_bind (type_name_check_subst_list l f tenvT fvs ts) gs =
   λs:'a. case type_name_check_sub_list l tenvT fvs ts s of
          | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
          | (M_failure (x,INL r),s) => (M_failure (x,r),s)
          | (M_success y,s) => gs y s) -/
theorem bind_type_name_check_subst {σ α β : Type} :
    ∀ l f tenvT fvs t (g : typeSystem.t → M σ α Diagnostic) ts (gs : List typeSystem.t →
      M σ β Diagnostic), st_ex_bind (type_name_check_subst l f tenvT fvs t) g = (fun s => (match type_name_check_sub
        l tenvT fvs t s with
      | (M_success y, s) => g y s
      | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
      | (M_failure (x, Sum.inr r), s) => (M_failure (x, f r), s))) ∧ st_ex_bind (type_name_check_subst_list
      l f tenvT fvs ts) gs = (fun s => (match type_name_check_sub_list l tenvT fvs ts s with
      | (M_success y, s) => gs y s
      | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
      | (M_failure (x, Sum.inr r), s) => (M_failure (x, f r), s))) := by
  intro l f tenvT fvs t g ts gs
  constructor <;> funext s
  · rcases h : type_name_check_sub l tenvT fvs t s with ⟨v, st⟩
    rcases v with v | ⟨loc, msg⟩
    · simp [st_ex_bind, type_name_check_subst, formatTypeError, h]
    · cases msg <;> simp [st_ex_bind, type_name_check_subst, formatTypeError, h]
  · rcases h : type_name_check_sub_list l tenvT fvs ts s with ⟨v, st⟩
    rcases v with v | ⟨loc, msg⟩
    · simp [st_ex_bind, type_name_check_subst_list, formatTypeError, h]
    · cases msg <;> simp [st_ex_bind, type_name_check_subst_list, formatTypeError, h]

/- HOL4: (st_ex_ignore_bind (type_name_check_subst l f tenvT fvs t) g =
   λs:'a. case type_name_check_sub l tenvT fvs t s of
          | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
          | (M_failure (x,INL r),s) => (M_failure (x,r),s)
          | (M_success y,s) => g s) ∧
  (st_ex_ignore_bind (type_name_check_subst_list l f tenvT fvs ts) gs =
   λs:'a. case type_name_check_sub_list l tenvT fvs ts s of
          | (M_failure (x,INR r),s) => (M_failure (x,f r),s)
          | (M_failure (x,INL r),s) => (M_failure (x,r),s)
          | (M_success y,s) => gs s) -/
theorem ignore_bind_type_name_check_subst {σ α β : Type} :
    ∀ l f tenvT fvs t (g : M σ α Diagnostic) ts (gs : M σ β Diagnostic), st_ex_ignore_bind (type_name_check_subst
      l f tenvT fvs t) g = (fun s => (match type_name_check_sub l tenvT fvs t s with
      | (M_success y, s) => g s
      | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
      | (M_failure (x, Sum.inr r), s) => (M_failure (x, f r), s))) ∧ st_ex_ignore_bind (type_name_check_subst_list
      l f tenvT fvs ts) gs = (fun s => (match type_name_check_sub_list l tenvT fvs ts s with
      | (M_success y, s) => gs s
      | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
      | (M_failure (x, Sum.inr r), s) => (M_failure (x, f r), s))) := by
  intro l f tenvT fvs t g ts gs
  exact bind_type_name_check_subst l f tenvT fvs t (fun _ => g) ts (fun _ => gs)

/- HOL4: ∀xs.
    st_ex_ignore_bind (check_dups l f xs) g =
    λs. case find_dup xs of
        | NONE => g s
        | SOME x => (M_failure (l.loc, f x), s) -/
theorem check_dups_eq_find_dup {α β σ γ : Type} :
    ∀ l (f : α → β) (g : M σ γ (Option ast.locs × β)), ∀ xs, st_ex_ignore_bind (check_dups l f xs) g = (fun s =>
      (match find_dup xs with
      | none => g s
      | some x => (M_failure (l.loc, f x), s))) := by
  intro l f g xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [check_dups, find_dup, h, ih] <;> rfl

/- HOL4: (∀tvs tenvT l x. check_ctor_types l tenvT tvs [] x = (M_success (),x)) ∧
  ∀tvs ts tenvT l ctors cn x.
    check_ctor_types l tenvT tvs ((cn,ts)::ctors) x =
    case type_name_check_sub_list l tenvT tvs ts x of
      (M_success y,s) => check_ctor_types l tenvT tvs ctors s
    | (M_failure (x,INL r'),s) => (M_failure (x,r'),s)
    | (M_failure (x,INR tv),s) =>
      (M_failure (x,concat [«Unbound type variable »; tv; « in type definition with constructor »; cn]),s) -/
theorem check_ctor_types_expand {σ : Type} :
    (∀ tvs tenvT l (x : σ), check_ctor_types l tenvT tvs [] x = (M_success (), x)) ∧
      (∀ tvs ts tenvT l ctors cn (x : σ), check_ctor_types l tenvT tvs ((cn, ts) :: ctors) x = (match type_name_check_sub_list
        l tenvT tvs ts x with
      | (M_success y, s) => check_ctor_types l tenvT tvs ctors s
      | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
      | (M_failure (x, Sum.inr tv), s) => (M_failure (x, concat [(mlstring.mlit "Unbound type variable "),
        tv, (mlstring.mlit " in type definition with constructor "), cn]), s))) := by
  constructor
  · intros; rfl
  · intro tvs ts tenvT l ctors cn s
    rcases h : type_name_check_sub_list l tenvT tvs ts s with ⟨v, st⟩
    rcases v with v | ⟨loc, msg⟩
    · simp [check_ctor_types, Bind.bind, st_ex_bind, type_name_check_subst_list, formatTypeError, h]
    · cases msg <;> simp [check_ctor_types, Bind.bind, st_ex_bind, type_name_check_subst_list, formatTypeError, h]

/- HOL4: (∀tenvT l x. check_ctors l tenvT [] x = (M_success (),x)) ∧
  ∀tvs tn tenvT tds l ctors x.
    check_ctors l tenvT ((tvs,tn,ctors)::tds) x =
    case find_dup (MAP FST ctors) of
      NONE =>
        (case find_dup tvs of
           NONE =>
             (case check_ctor_types l tenvT tvs ctors x of
                (M_success y,s) => check_ctors l tenvT tds s
              | (M_failure x,s) => (M_failure x,s))
         | SOME n =>
           (M_failure (l.loc,concat [«Duplicate type variable binding »; n; « in the definition of type »; tn]),x))
    | SOME n => (M_failure (l.loc,concat [«Duplicate constructor »; n; « in the definition of type »; tn]),x) -/
theorem check_ctors_expand {σ : Type} :
    (∀ tenvT l (x : σ), check_ctors l tenvT [] x = (M_success (), x)) ∧ (∀ tvs tn tenvT tds l ctors (x : σ), check_ctors
      l tenvT ((tvs, tn, ctors) :: tds) x = (match find_dup (MAP Prod.fst ctors) with
      | none => (match find_dup tvs with
        | none => (match check_ctor_types l tenvT tvs ctors x with
          | (M_success y, s) => check_ctors l tenvT tds s
          | (M_failure x, s) => (M_failure x, s))
        | some n => (M_failure (l.loc, concat [(mlstring.mlit "Duplicate type variable binding "), n, (mlstring.mlit
          " in the definition of type "), tn]), x))
      | some n => (M_failure (l.loc, concat [(mlstring.mlit "Duplicate constructor "), n, (mlstring.mlit " in the definition of type "),
        tn]), x))) := by
  constructor
  · intros; rfl
  · intro tvs tn tenvT tds l ctors s
    rw [check_ctors]
    change st_ex_ignore_bind (check_dups l _ _) (st_ex_ignore_bind (check_dups l _ _) (st_ex_ignore_bind _ _)) s = _
    rw [check_dups_eq_find_dup, check_dups_eq_find_dup]
    simp only [MAP]
    repeat' first | rfl | (split <;> simp_all only [st_ex_ignore_bind, st_ex_bind])

/- HOL4: ∀l tenvT tds x.
    check_type_definition l tenvT tds x =
    case find_dup (MAP (FST ∘ SND) tds) of
      NONE => check_ctors l tenvT tds x
    | SOME n =>
      (M_failure (l.loc,concat [«Duplicate type constructor »; n; « in a mutually recursive type definition»]),x) -/
theorem check_type_definition_expand {σ : Type} :
    ∀ l tenvT tds (x : σ), check_type_definition l tenvT tds x = (match find_dup (MAP (Prod.fst ∘ Prod.snd) tds) with
      | none => check_ctors l tenvT tds x
      | some n => (M_failure (l.loc, concat [(mlstring.mlit "Duplicate type constructor "), n, (mlstring.mlit
        " in a mutually recursive type definition")]), x)) := by
  intro l tenvT tds s
  unfold check_type_definition
  change st_ex_ignore_bind (check_dups l _ _) _ s = _
  rw [check_dups_eq_find_dup]
  simp only [MAP, Function.comp_def]
  split <;> simp_all only

/- HOL4: (case x of NONE => y | SOME a => f a) s =
  (case x of NONE => y s | SOME a => f a s) -/
theorem option_case_rand {α β γ : Type} :
    ∀ (x : Option α) (y : β → γ) (f : α → β → γ) s, (match x with
      | none => y
      | some a => f a) s = (match x with
      | none => y s
      | some a => f a s) := by
  intro x y f s; cases x <;> rfl

/- HOL4: (∀n l ienv x.
     infer_p l ienv (Pvar n) x =
     case fresh_uvar x of (M_success t,s) => (M_success (t,[(n,t)]),s) | (M_failure x,s) => (M_failure x,s)) ∧
  (∀l ienv x.
     infer_p l ienv Pany x =
     case fresh_uvar x of (M_success t,s) => (M_success (t,[]),s) | (M_failure x,s) => (M_failure x,s)) ∧
  (∀l ienv i x. infer_p l ienv (Plit (IntLit i)) x = (M_success (Infer_Tapp [] Tint_num,[]),x)) ∧
  (∀s l ienv x. infer_p l ienv (Plit (Char s)) x = (M_success (Infer_Tapp [] Tchar_num,[]),x)) ∧
  (∀s l ienv x. infer_p l ienv (Plit (StrLit s)) x = (M_success (Infer_Tapp [] Tstring_num,[]),x)) ∧
  (∀w l ienv x. infer_p l ienv (Plit (Word8 w)) x = (M_success (Infer_Tapp [] Tword8_num,[]),x)) ∧
  (∀w l ienv x. infer_p l ienv (Plit (Word64 w)) x = (M_success (Infer_Tapp [] Tword64_num,[]),x)) ∧
  (∀l ienv f x. infer_p l ienv (Plit (Float64 f)) x = (M_failure (l.loc,«Floats cannot be used in patterns»),x)) ∧
  (∀ps l ienv cn_opt x.
     infer_p l ienv (Pcon cn_opt ps) x =
     case cn_opt of
       NONE =>
         (case infer_ps l ienv ps x of
            (M_success (y,z),s) => (M_success (Infer_Tapp y Ttup_num,z),s)
          | (M_failure x,s) => (M_failure x,s))
     | SOME cn =>
       case lookup_st_ex l «constructor» cn ienv.inf_c x of
         (M_success (y,z,q),s) =>
           (case infer_ps l ienv ps s of
              (M_success (y',z'),s) =>
                (case n_fresh_uvar (LENGTH y) s of
                   (M_success ts',s) =>
                     if LENGTH y' = LENGTH z then
                       case add_constraints l y' (MAP (infer_type_subst (ZIP (y,ts'))) z) s of
                         (M_success (),s) => (M_success (Infer_Tapp ts' q,z'),s)
                       | (M_failure x,s) => (M_failure x,s)
                     else
                       (M_failure
                          (l.loc,
                           concat
                             [«Constructor »; id_to_string cn; « given »; toString (LENGTH y');
                              « arguments, but expected »; toString (LENGTH z)]),s)
                 | (M_failure x,s) => (M_failure x,s))
            | (M_failure x,s) => (M_failure x,s))
       | (M_failure x,s) => (M_failure x,s)) ∧
  (∀p l ienv s.
     infer_p l ienv (Pref p) s =
     case infer_p l ienv p s of
       (M_success (y,z),s) => (M_success (Infer_Tapp [y] Tref_num,z),s)
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀v p l ienv s.
     infer_p l ienv (Pas p v) s =
     case infer_p l ienv p s of
       (M_success (y,z),s) => (M_success (y,z ++ [(v,y)]),s)
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀t p l ienv s.
     infer_p l ienv (Ptannot p t) s =
     case infer_p l ienv p s of
       (M_success (y,z),s) =>
         (case type_name_check_sub l ienv.inf_t [] t s of
            (M_success t'',s) =>
              (case add_constraint l y (infer_type_subst [] t'') s of
                 (M_success (),s) => (M_success (y,z),s)
               | (M_failure x,s) => (M_failure x,s))
          | (M_failure (x,INL r'),s) => (M_failure (x,r'),s)
          | (M_failure (x,INR tv),s) =>
            (M_failure
               (x,
                concat
                  [«Type variable »; tv; « found in type annotation. »;
                   «Type variables are not supported in type annotations.»]),s))
     | (M_failure x,s) => (M_failure x,s)) ∧ (∀l ienv x. infer_ps l ienv [] x = (M_success ([],[]),x)) ∧
  ∀ps p l ienv s.
    infer_ps l ienv (p::ps) s =
    case infer_p l ienv p s of
      (M_success (y,z),s) =>
        (case infer_ps l ienv ps s of
           (M_success (y',z'),s) => (M_success (y::y',z' ++ z),s)
         | (M_failure x,s) => (M_failure x,s))
    | (M_failure x,s) => (M_failure x,s) -/
theorem infer_p_expand :
    (∀ n l ienv x, infer_p l ienv (Pvar n) x = (match fresh_uvar x with
      | (M_success t, s) => (M_success (t, [(n, t)]), s)
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv x, infer_p l ienv Pany x = (match fresh_uvar x with
      | (M_success t, s) => (M_success (t, []), s)
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv i x, infer_p l ienv (Plit (IntLit i)) x = (M_success
      (Infer_Tapp [] Tint_num, []), x)) ∧ (∀ s l ienv x, infer_p l ienv (Plit (Char s)) x = (M_success (Infer_Tapp
      [] Tchar_num, []), x)) ∧ (∀ s l ienv x, infer_p l ienv (Plit (StrLit s)) x = (M_success (Infer_Tapp []
      Tstring_num, []), x)) ∧ (∀ w l ienv x, infer_p l ienv (Plit (Word8 w)) x = (M_success (Infer_Tapp []
      Tword8_num, []), x)) ∧ (∀ w l ienv x, infer_p l ienv (Plit (Word64 w)) x = (M_success (Infer_Tapp []
      Tword64_num, []), x)) ∧ (∀ l ienv f x, infer_p l ienv (Plit (Float64 f)) x = (M_failure (l.loc, (mlstring.mlit
      "Floats cannot be used in patterns")), x)) ∧ (∀ ps l ienv cn_opt x, infer_p l ienv (Pcon cn_opt ps) x
      = (match cn_opt with
      | none => (match infer_ps l ienv ps x with
        | (M_success (y, z), s) => (M_success (Infer_Tapp y Ttup_num, z), s)
        | (M_failure x, s) => (M_failure x, s))
      | some cn => (match lookup_st_ex l (mlstring.mlit "constructor") cn ienv.inf_c x with
        | (M_success (y, z, q), s) => (match infer_ps l ienv ps s with
          | (M_success (y', z'), s) => (match n_fresh_uvar (LENGTH y) s with
            | (M_success ts', s) => if LENGTH y' = LENGTH z then (match add_constraints l y' (MAP (infer_type_subst
                (ZIP (y, ts'))) z) s with
              | (M_success (), s) => (M_success (Infer_Tapp ts' q, z'), s)
              | (M_failure x, s) => (M_failure x, s)) else (M_failure (l.loc, concat [(mlstring.mlit "Constructor "),
              id_to_string cn, (mlstring.mlit " given "), mlint.toString (LENGTH y'), (mlstring.mlit " arguments, but expected "),
              mlint.toString (LENGTH z)]), s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s)))) ∧ (∀ p l ienv s, infer_p l ienv (Pref p) s = (match infer_p
        l ienv p s with
      | (M_success (y, z), s) => (M_success (Infer_Tapp [y] Tref_num, z), s)
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ v p l ienv s, infer_p l ienv (Pas p v) s = (match infer_p
        l ienv p s with
      | (M_success (y, z), s) => (M_success (y, z ++ [(v, y)]), s)
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ t p l ienv s, infer_p l ienv (Ptannot p t) s = (match infer_p
        l ienv p s with
      | (M_success (y, z), s) => (match type_name_check_sub l ienv.inf_t [] t s with
        | (M_success t'', s) => (match add_constraint l y (infer_type_subst [] t'') s with
          | (M_success (), s) => (M_success (y, z), s)
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
        | (M_failure (x, Sum.inr tv), s) => (M_failure (x, concat [(mlstring.mlit "Type variable "), tv, (mlstring.mlit
          " found in type annotation. "), (mlstring.mlit "Type variables are not supported in type annotations.")]),
          s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv x, infer_ps l ienv [] x = (M_success ([], []), x)) ∧
      (∀ ps p l ienv s, infer_ps l ienv (p :: ps) s = (match infer_p l ienv p s with
      | (M_success (y, z), s) => (match infer_ps l ienv ps s with
        | (M_success (y', z'), s) => (M_success (y :: y', z' ++ z), s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) := by
  repeat' apply And.intro
  all_goals intros
  all_goals try (rename_i cn_opt x; cases cn_opt : (cn_opt : Option _))
  all_goals simp only [infer_p, infer_ps, Bind.bind, Pure.pure, st_ex_bind, st_ex_return, LENGTH, MAP,
    type_name_check_subst, formatTypeError, guard, failwith]
  all_goals repeat' first | rfl | (split <;> simp_all only [st_ex_return, failwith])
  all_goals symm
  all_goals split <;> simp_all only [if_pos, if_neg, st_ex_return, failwith]
  all_goals repeat' first | rfl | (split <;> simp_all only)

/- HOL4: ∀l op ts s.
    constrain_op l op ts s =
    (let
       (simple,op_arg_ts,op_ret_t) = op_simple_constraints op
     in
       if simple then
         if LENGTH ts ≠ LENGTH op_arg_ts then failwith l (op_n_args_msg op (LENGTH ts)) s
         else st_ex_bind (add_constraints l ts (MAP I op_arg_ts)) (λ(). st_ex_return op_ret_t) s
       else
         case (op,ts) of
           (Arith v14 v15,v3) => failwith l «Type mismatch» s
         | (UnsafeIndexArith v16,v3) => failwith l «Unsafe ops do not have a type» s
         | (UnsafeIndexTest v17,v3) => failwith l «Unsafe ops do not have a type» s
         | (FromTo v18 v19,v3) => failwith l «Type mismatch» s
         | (Equality,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Equality,[t1]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Equality,[t1; t2]) => st_ex_bind (add_constraint l t1 t2) (λ(). st_ex_return (Infer_Tapp [] Tbool_num)) s
         | (Equality,t1::t2::v34::v35) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (PolyCompare,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (PolyCompare,[t1']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (PolyCompare,[t1'; t2']) =>
           st_ex_bind (add_constraint l t1' t2') (λ(). st_ex_return (Infer_Tapp [] Tint_num)) s
         | (PolyCompare,t1'::t2'::v46::v47) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (PtrEq,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (PtrEq,[t1'']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (PtrEq,[t1''; t2'']) =>
           st_ex_bind (add_constraint l t1'' t2'') (λ(). st_ex_return (Infer_Tapp [] Tbool_num)) s
         | (PtrEq,t1''::t2''::v58::v59) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Test v20 v21,v3) => failwith l «Type mismatch» s
         | (Opapp,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opapp,[t1'³']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opapp,[t1'³'; t2'³']) =>
           st_ex_bind fresh_uvar
             (λuvar. st_ex_bind (add_constraint l t1'³' (Infer_Tapp [t2'³'; uvar] Tfn_num)) (λ(). st_ex_return uvar)) s
         | (Opapp,t1'³'::t2'³'::v70::v71) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opassign,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opassign,[t1'⁴']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opassign,[t1'⁴'; t2'⁴']) =>
           st_ex_bind (add_constraint l t1'⁴' (Infer_Tapp [t2'⁴'] Tref_num))
             (λ(). st_ex_return (Infer_Tapp [] Ttup_num)) s
         | (Opassign,t1'⁴'::t2'⁴'::v82::v83) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opref,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opref,[t]) => st_ex_return (Infer_Tapp [t] Tref_num) s
         | (Opref,t::v90::v91) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opderef,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Opderef,[t']) =>
           st_ex_bind fresh_uvar
             (λuvar. st_ex_bind (add_constraint l t' (Infer_Tapp [uvar] Tref_num)) (λ(). st_ex_return uvar)) s
         | (Opderef,t'::v98::v99) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aw8alloc,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aw8sub,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aw8length,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aw8ScanEq,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aw8ScanNeq,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aw8update,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aw8subBit,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aw8updateBit,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyStrStr,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyStrAw8,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyAw8Str,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyAw8Aw8,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecVec,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecVec,[t1'⁵']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecVec,[t1'⁵'; t2'⁵']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecVec,[t1'⁵'; t2'⁵'; t3]) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t1'⁵' (Infer_Tapp [uvar] Tvector_num))
                  (λ().
                     st_ex_bind (add_constraint l t2'⁵' (Infer_Tapp [] Tint_num))
                       (λ().
                          st_ex_bind (add_constraint l t3 (Infer_Tapp [] Tint_num))
                            (λ(). st_ex_return (Infer_Tapp [uvar] Tvector_num))))) s
         | (CopyVecVec,t1'⁵'::t2'⁵'::t3::v114::v115) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecArr,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecArr,[t1'⁶']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecArr,[t1'⁶'; t2'⁶']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecArr,[t1'⁶'; t2'⁶'; t3']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecArr,[t1'⁶'; t2'⁶'; t3'; t4]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyVecArr,[t1'⁶'; t2'⁶'; t3'; t4; t5]) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t1'⁶' (Infer_Tapp [uvar] Tvector_num))
                  (λ().
                     st_ex_bind (add_constraint l t2'⁶' (Infer_Tapp [] Tint_num))
                       (λ().
                          st_ex_bind (add_constraint l t3' (Infer_Tapp [] Tint_num))
                            (λ().
                               st_ex_bind (add_constraint l t4 (Infer_Tapp [uvar] Tarray_num))
                                 (λ().
                                    st_ex_bind (add_constraint l t5 (Infer_Tapp [] Tint_num))
                                      (λ(). st_ex_return (Infer_Tapp [] Ttup_num))))))) s
         | (CopyVecArr,t1'⁶'::t2'⁶'::t3'::t4::t5::v138::v139) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrVec,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrVec,[t1'⁷']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrVec,[t1'⁷'; t2'⁷']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrVec,[t1'⁷'; t2'⁷'; t3'']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t1'⁷' (Infer_Tapp [uvar] Tarray_num))
                  (λ().
                     st_ex_bind (add_constraint l t2'⁷' (Infer_Tapp [] Tint_num))
                       (λ().
                          st_ex_bind (add_constraint l t3'' (Infer_Tapp [] Tint_num))
                            (λ(). st_ex_return (Infer_Tapp [uvar] Tvector_num))))) s
         | (CopyArrVec,t1'⁷'::t2'⁷'::t3''::v154::v155) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrArr,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrArr,[t1'⁸']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrArr,[t1'⁸'; t2'⁸']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrArr,[t1'⁸'; t2'⁸'; t3'³']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrArr,[t1'⁸'; t2'⁸'; t3'³'; t4']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (CopyArrArr,[t1'⁸'; t2'⁸'; t3'³'; t4'; t5']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t1'⁸' (Infer_Tapp [uvar] Tarray_num))
                  (λ().
                     st_ex_bind (add_constraint l t2'⁸' (Infer_Tapp [] Tint_num))
                       (λ().
                          st_ex_bind (add_constraint l t3'³' (Infer_Tapp [] Tint_num))
                            (λ().
                               st_ex_bind (add_constraint l t4' (Infer_Tapp [uvar] Tarray_num))
                                 (λ().
                                    st_ex_bind (add_constraint l t5' (Infer_Tapp [] Tint_num))
                                      (λ(). st_ex_return (Infer_Tapp [] Ttup_num))))))) s
         | (CopyArrArr,t1'⁸'::t2'⁸'::t3'³'::t4'::t5'::v178::v179) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (XorAw8Str_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (Implode,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Explode,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Strsub,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Strlen,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (StrScanEq,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (StrScanNeq,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Strcat,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (VfromList,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (VfromList,[t'']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t'' (Infer_Tapp [uvar] Tlist_num))
                  (λ(). st_ex_return (Infer_Tapp [uvar] Tvector_num))) s
         | (VfromList,t''::v186::v187) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Vsub,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Vsub,[t1'⁹']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Vsub,[t1'⁹'; t2'⁹']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t1'⁹' (Infer_Tapp [uvar] Tvector_num))
                  (λ(). st_ex_bind (add_constraint l t2'⁹' (Infer_Tapp [] Tint_num)) (λ(). st_ex_return uvar))) s
         | (Vsub,t1'⁹'::t2'⁹'::v198::v199) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Vlength,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Vlength,[t'³']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t'³' (Infer_Tapp [uvar] Tvector_num))
                  (λ(). st_ex_return (Infer_Tapp [] Tint_num))) s
         | (Vlength,t'³'::v206::v207) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aalloc,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aalloc,[t1'¹⁰']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aalloc,[t1'¹⁰'; t2'¹⁰']) =>
           st_ex_bind (add_constraint l t1'¹⁰' (Infer_Tapp [] Tint_num))
             (λ(). st_ex_return (Infer_Tapp [t2'¹⁰'] Tarray_num)) s
         | (Aalloc,t1'¹⁰'::t2'¹⁰'::v218::v219) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (AallocEmpty,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (AallocEmpty,[t1'¹¹']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t1'¹¹' (Infer_Tapp [] Ttup_num))
                  (λ(). st_ex_return (Infer_Tapp [uvar] Tarray_num))) s
         | (AallocEmpty,t1'¹¹'::v226::v227) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (AallocFixed,v3) => failwith l «Unsafe ops do not have a type» s
         | (Asub,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Asub,[t1'¹²']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Asub,[t1'¹²'; t2'¹¹']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t1'¹²' (Infer_Tapp [uvar] Tarray_num))
                  (λ(). st_ex_bind (add_constraint l t2'¹¹' (Infer_Tapp [] Tint_num)) (λ(). st_ex_return uvar))) s
         | (Asub,t1'¹²'::t2'¹¹'::v238::v239) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Alength,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Alength,[t'⁴']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t'⁴' (Infer_Tapp [uvar] Tarray_num))
                  (λ(). st_ex_return (Infer_Tapp [] Tint_num))) s
         | (Alength,t'⁴'::v246::v247) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aupdate,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aupdate,[t1'¹³']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aupdate,[t1'¹³'; t2'¹²']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Aupdate,[t1'¹³'; t2'¹²'; t3'⁴']) =>
           st_ex_bind (add_constraint l t1'¹³' (Infer_Tapp [t3'⁴'] Tarray_num))
             (λ().
                st_ex_bind (add_constraint l t2'¹²' (Infer_Tapp [] Tint_num))
                  (λ(). st_ex_return (Infer_Tapp [] Ttup_num))) s
         | (Aupdate,t1'¹³'::t2'¹²'::t3'⁴'::v262::v263) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Strsub_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (Vsub_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (Asub_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (Aupdate_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (Aw8sub_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (Aw8update_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (Aw8subBit_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (Aw8updateBit_unsafe,v3) => failwith l «Unsafe ops do not have a type» s
         | (ThunkOp v22,v3) => failwith l «Thunk ops do not have a type» s
         | (ListAppend,[]) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (ListAppend,[t1'¹⁴']) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (ListAppend,[t1'¹⁴'; t2'¹³']) =>
           st_ex_bind fresh_uvar
             (λuvar.
                st_ex_bind (add_constraint l t1'¹⁴' (Infer_Tapp [uvar] Tlist_num))
                  (λ().
                     st_ex_bind (add_constraint l t2'¹³' (Infer_Tapp [uvar] Tlist_num))
                       (λ(). st_ex_return (Infer_Tapp [uvar] Tlist_num)))) s
         | (ListAppend,t1'¹⁴'::t2'¹³'::v274::v275) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (ConfigGC,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (FFI v23,v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
         | (Eval,v3) => failwith l «Unsafe ops do not have a type» s
         | (Env_id,v3) => failwith l «Unsafe ops do not have a type» s) -/
theorem constrain_op_case_def :
    ∀ l op ts s, constrain_op l op ts s = (let (simple, op_arg_ts, op_ret_t) := op_simple_constraints op; if simple
      then if LENGTH ts ≠ LENGTH op_arg_ts then failwith l (op_n_args_msg op (LENGTH ts)) s else st_ex_bind
      (add_constraints l ts (MAP id op_arg_ts)) (fun ( ) => st_ex_return op_ret_t) s else (match (op, ts) with
      | (Arith v14 v15, v3) => failwith l (mlstring.mlit "Type mismatch") s
      | (UnsafeIndexArith v16, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (UnsafeIndexTest v17, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (FromTo v18 v19, v3) => failwith l (mlstring.mlit "Type mismatch") s
      | (Equality, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Equality, [t1]) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Equality, [t1, t2]) => st_ex_bind (add_constraint l t1 t2) (fun ( ) => st_ex_return (Infer_Tapp []
        Tbool_num)) s
      | (Equality, t1 :: t2 :: v34 :: v35) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (PolyCompare, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (PolyCompare, [t1']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (PolyCompare, [t1', t2']) => st_ex_bind (add_constraint l t1' t2') (fun ( ) => st_ex_return (Infer_Tapp
        [] Tint_num)) s
      | (PolyCompare, t1' :: t2' :: v46 :: v47) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (PtrEq, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (PtrEq, [t1'']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (PtrEq, [t1'', t2'']) => st_ex_bind (add_constraint l t1'' t2'') (fun ( ) => st_ex_return (Infer_Tapp
        [] Tbool_num)) s
      | (PtrEq, t1'' :: t2'' :: v58 :: v59) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Test v20 v21, v3) => failwith l (mlstring.mlit "Type mismatch") s
      | (Opapp, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opapp, [t1'3']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opapp, [t1'3', t2'3']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t1'3' (Infer_Tapp
        [t2'3', uvar] Tfn_num)) (fun ( ) => st_ex_return uvar)) s
      | (Opapp, t1'3' :: t2'3' :: v70 :: v71) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opassign, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opassign, [t1'4']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opassign, [t1'4', t2'4']) => st_ex_bind (add_constraint l t1'4' (Infer_Tapp [t2'4'] Tref_num)) (fun
        ( ) => st_ex_return (Infer_Tapp [] Ttup_num)) s
      | (Opassign, t1'4' :: t2'4' :: v82 :: v83) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opref, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opref, [t]) => st_ex_return (Infer_Tapp [t] Tref_num) s
      | (Opref, t :: v90 :: v91) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opderef, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Opderef, [t']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t' (Infer_Tapp [uvar]
        Tref_num)) (fun ( ) => st_ex_return uvar)) s
      | (Opderef, t' :: v98 :: v99) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aw8alloc, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aw8sub, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aw8length, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aw8ScanEq, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aw8ScanNeq, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aw8update, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aw8subBit, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aw8updateBit, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyStrStr, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyStrAw8, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyAw8Str, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyAw8Aw8, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecVec, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecVec, [t1'5']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecVec, [t1'5', t2'5']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecVec, [t1'5', t2'5', t3]) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l
        t1'5' (Infer_Tapp [uvar] Tvector_num)) (fun ( ) => st_ex_bind (add_constraint l t2'5' (Infer_Tapp []
        Tint_num)) (fun ( ) => st_ex_bind (add_constraint l t3 (Infer_Tapp [] Tint_num)) (fun ( ) => st_ex_return
        (Infer_Tapp [uvar] Tvector_num))))) s
      | (CopyVecVec, t1'5' :: t2'5' :: t3 :: v114 :: v115) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecArr, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecArr, [t1'6']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecArr, [t1'6', t2'6']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecArr, [t1'6', t2'6', t3']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecArr, [t1'6', t2'6', t3', t4]) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyVecArr, [t1'6', t2'6', t3', t4, t5]) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint
        l t1'6' (Infer_Tapp [uvar] Tvector_num)) (fun ( ) => st_ex_bind (add_constraint l t2'6' (Infer_Tapp
        [] Tint_num)) (fun ( ) => st_ex_bind (add_constraint l t3' (Infer_Tapp [] Tint_num)) (fun ( ) => st_ex_bind
        (add_constraint l t4 (Infer_Tapp [uvar] Tarray_num)) (fun ( ) => st_ex_bind (add_constraint l t5 (Infer_Tapp
        [] Tint_num)) (fun ( ) => st_ex_return (Infer_Tapp [] Ttup_num))))))) s
      | (CopyVecArr, t1'6' :: t2'6' :: t3' :: t4 :: t5 :: v138 :: v139) => failwith l (op_n_args_msg op (LENGTH
        ts)) s
      | (CopyArrVec, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrVec, [t1'7']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrVec, [t1'7', t2'7']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrVec, [t1'7', t2'7', t3'']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint
        l t1'7' (Infer_Tapp [uvar] Tarray_num)) (fun ( ) => st_ex_bind (add_constraint l t2'7' (Infer_Tapp
        [] Tint_num)) (fun ( ) => st_ex_bind (add_constraint l t3'' (Infer_Tapp [] Tint_num)) (fun ( ) => st_ex_return
        (Infer_Tapp [uvar] Tvector_num))))) s
      | (CopyArrVec, t1'7' :: t2'7' :: t3'' :: v154 :: v155) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrArr, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrArr, [t1'8']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrArr, [t1'8', t2'8']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrArr, [t1'8', t2'8', t3'3']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrArr, [t1'8', t2'8', t3'3', t4']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (CopyArrArr, [t1'8', t2'8', t3'3', t4', t5']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint
        l t1'8' (Infer_Tapp [uvar] Tarray_num)) (fun ( ) => st_ex_bind (add_constraint l t2'8' (Infer_Tapp
        [] Tint_num)) (fun ( ) => st_ex_bind (add_constraint l t3'3' (Infer_Tapp [] Tint_num)) (fun ( ) =>
        st_ex_bind (add_constraint l t4' (Infer_Tapp [uvar] Tarray_num)) (fun ( ) => st_ex_bind (add_constraint
        l t5' (Infer_Tapp [] Tint_num)) (fun ( ) => st_ex_return (Infer_Tapp [] Ttup_num))))))) s
      | (CopyArrArr, t1'8' :: t2'8' :: t3'3' :: t4' :: t5' :: v178 :: v179) => failwith l (op_n_args_msg op
        (LENGTH ts)) s
      | (XorAw8Str_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Implode, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Explode, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Strsub, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Strlen, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (StrScanEq, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (StrScanNeq, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Strcat, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (VfromList, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (VfromList, [t'']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t'' (Infer_Tapp
        [uvar] Tlist_num)) (fun ( ) => st_ex_return (Infer_Tapp [uvar] Tvector_num))) s
      | (VfromList, t'' :: v186 :: v187) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Vsub, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Vsub, [t1'9']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Vsub, [t1'9', t2'9']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t1'9' (Infer_Tapp
        [uvar] Tvector_num)) (fun ( ) => st_ex_bind (add_constraint l t2'9' (Infer_Tapp [] Tint_num)) (fun
        ( ) => st_ex_return uvar))) s
      | (Vsub, t1'9' :: t2'9' :: v198 :: v199) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Vlength, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Vlength, [t'3']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t'3' (Infer_Tapp
        [uvar] Tvector_num)) (fun ( ) => st_ex_return (Infer_Tapp [] Tint_num))) s
      | (Vlength, t'3' :: v206 :: v207) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aalloc, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aalloc, [t1'10']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aalloc, [t1'10', t2'10']) => st_ex_bind (add_constraint l t1'10' (Infer_Tapp [] Tint_num)) (fun (
        ) => st_ex_return (Infer_Tapp [t2'10'] Tarray_num)) s
      | (Aalloc, t1'10' :: t2'10' :: v218 :: v219) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (AallocEmpty, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (AallocEmpty, [t1'11']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t1'11' (Infer_Tapp
        [] Ttup_num)) (fun ( ) => st_ex_return (Infer_Tapp [uvar] Tarray_num))) s
      | (AallocEmpty, t1'11' :: v226 :: v227) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (AallocFixed, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Asub, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Asub, [t1'12']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Asub, [t1'12', t2'11']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t1'12'
        (Infer_Tapp [uvar] Tarray_num)) (fun ( ) => st_ex_bind (add_constraint l t2'11' (Infer_Tapp [] Tint_num))
        (fun ( ) => st_ex_return uvar))) s
      | (Asub, t1'12' :: t2'11' :: v238 :: v239) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Alength, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Alength, [t'4']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t'4' (Infer_Tapp
        [uvar] Tarray_num)) (fun ( ) => st_ex_return (Infer_Tapp [] Tint_num))) s
      | (Alength, t'4' :: v246 :: v247) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aupdate, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aupdate, [t1'13']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aupdate, [t1'13', t2'12']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Aupdate, [t1'13', t2'12', t3'4']) => st_ex_bind (add_constraint l t1'13' (Infer_Tapp [t3'4'] Tarray_num))
        (fun ( ) => st_ex_bind (add_constraint l t2'12' (Infer_Tapp [] Tint_num)) (fun ( ) => st_ex_return
        (Infer_Tapp [] Ttup_num))) s
      | (Aupdate, t1'13' :: t2'12' :: t3'4' :: v262 :: v263) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Strsub_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Vsub_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Asub_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Aupdate_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Aw8sub_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Aw8update_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Aw8subBit_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Aw8updateBit_unsafe, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (ThunkOp v22, v3) => failwith l (mlstring.mlit "Thunk ops do not have a type") s
      | (ListAppend, []) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (ListAppend, [t1'14']) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (ListAppend, [t1'14', t2'13']) => st_ex_bind fresh_uvar (fun uvar => st_ex_bind (add_constraint l t1'14'
        (Infer_Tapp [uvar] Tlist_num)) (fun ( ) => st_ex_bind (add_constraint l t2'13' (Infer_Tapp [uvar] Tlist_num))
        (fun ( ) => st_ex_return (Infer_Tapp [uvar] Tlist_num)))) s
      | (ListAppend, t1'14' :: t2'13' :: v274 :: v275) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (ConfigGC, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (FFI v23, v3) => failwith l (op_n_args_msg op (LENGTH ts)) s
      | (Eval, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | (Env_id, v3) => failwith l (mlstring.mlit "Unsafe ops do not have a type") s)) := by
  set_option maxRecDepth 4096 in
  set_option maxHeartbeats 3000000 in
  intro l op ts st
  unfold constrain_op
  rcases he : op_simple_constraints op with ⟨simple,args,ret⟩
  dsimp only
  by_cases hs : simple
  · by_cases hlen : ts.length = args.length <;> simp [hs,hlen,LENGTH,MAP,st_ex_ignore_bind,st_ex_bind,st_ex_return]
    all_goals split <;> rfl
  · simp only [if_neg hs]
    cases op <;> first | rfl | skip
    all_goals first | rfl | cases ts with
      | nil => rfl
      | cons a ts => first | rfl | cases ts with
        | nil => rfl
        | cons b ts => first | rfl | cases ts with
          | nil => rfl
          | cons c ts => first | rfl | cases ts with
            | nil => rfl
            | cons d ts => first | rfl | cases ts with
              | nil => rfl
              | cons e ts => cases ts <;> rfl

/- HOL4: ∀l op ts s.
    constrain_op l op ts s =
    (let
       (simple,op_arg_ts,op_ret_t) = op_simple_constraints op
     in
       if simple then
         if LENGTH ts ≠ LENGTH op_arg_ts then failwith l (op_n_args_msg op (LENGTH ts)) s
         else
           case add_constraints l ts op_arg_ts s of
             (M_success (),s) => (M_success op_ret_t,s)
           | (M_failure x,s) => (M_failure x,s)
       else
         case op of
           Arith v14 v15 => failwith l «Type mismatch» s
         | UnsafeIndexArith v16 => failwith l «Unsafe ops do not have a type» s
         | UnsafeIndexTest v17 => failwith l «Unsafe ops do not have a type» s
         | FromTo v18 v19 => failwith l «Type mismatch» s
         | Equality =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1; t2] =>
              (case add_constraint l t1 t2 s of
                 (M_success (),s) => (M_success (Infer_Tapp [] Tbool_num),s)
               | (M_failure x,s) => (M_failure x,s))
            | t1::t2::v34::v35 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | PolyCompare =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'; t2'] =>
              (case add_constraint l t1' t2' s of
                 (M_success (),s) => (M_success (Infer_Tapp [] Tint_num),s)
               | (M_failure x,s) => (M_failure x,s))
            | t1'::t2'::v46::v47 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | PtrEq =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1''] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1''; t2''] =>
              (case add_constraint l t1'' t2'' s of
                 (M_success (),s) => (M_success (Infer_Tapp [] Tbool_num),s)
               | (M_failure x,s) => (M_failure x,s))
            | t1''::t2''::v58::v59 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Test v20 v21 => failwith l «Type mismatch» s
         | Opapp =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'³'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'³'; t2'³'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'³' (Infer_Tapp [t2'³'; uvar] Tfn_num) s of
                      (M_success (),s) => (M_success uvar,s)
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'³'::t2'³'::v70::v71 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Opassign =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁴'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁴'; t2'⁴'] =>
              (case add_constraint l t1'⁴' (Infer_Tapp [t2'⁴'] Tref_num) s of
                 (M_success (),s) => (M_success (Infer_Tapp [] Ttup_num),s)
               | (M_failure x,s) => (M_failure x,s))
            | t1'⁴'::t2'⁴'::v82::v83 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Opref =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t] => (M_success (Infer_Tapp [t] Tref_num),s)
            | t::v90::v91 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Opderef =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t' (Infer_Tapp [uvar] Tref_num) s of
                      (M_success (),s) => (M_success uvar,s)
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t'::v98::v99 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Aw8alloc => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Aw8sub => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Aw8length => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Aw8ScanEq => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Aw8ScanNeq => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Aw8update => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Aw8subBit => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Aw8updateBit => failwith l (op_n_args_msg op (LENGTH ts)) s
         | CopyStrStr => failwith l (op_n_args_msg op (LENGTH ts)) s
         | CopyStrAw8 => failwith l (op_n_args_msg op (LENGTH ts)) s
         | CopyAw8Str => failwith l (op_n_args_msg op (LENGTH ts)) s
         | CopyAw8Aw8 => failwith l (op_n_args_msg op (LENGTH ts)) s
         | CopyVecVec =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁵'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁵'; t2'⁵'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁵'; t2'⁵'; t3] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'⁵' (Infer_Tapp [uvar] Tvector_num) s of
                      (M_success (),s) =>
                        (case add_constraint l t2'⁵' (Infer_Tapp [] Tint_num) s of
                           (M_success (),s) =>
                             (case add_constraint l t3 (Infer_Tapp [] Tint_num) s of
                                (M_success (),s) => (M_success (Infer_Tapp [uvar] Tvector_num),s)
                              | (M_failure x,s) => (M_failure x,s))
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'⁵'::t2'⁵'::t3::v114::v115 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | CopyVecArr =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁶'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁶'; t2'⁶'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁶'; t2'⁶'; t3'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁶'; t2'⁶'; t3'; t4] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁶'; t2'⁶'; t3'; t4; t5] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'⁶' (Infer_Tapp [uvar] Tvector_num) s of
                      (M_success (),s) =>
                        (case add_constraint l t2'⁶' (Infer_Tapp [] Tint_num) s of
                           (M_success (),s) =>
                             (case add_constraint l t3' (Infer_Tapp [] Tint_num) s of
                                (M_success (),s) =>
                                  (case add_constraint l t4 (Infer_Tapp [uvar] Tarray_num) s of
                                     (M_success (),s) =>
                                       (case add_constraint l t5 (Infer_Tapp [] Tint_num) s of
                                          (M_success (),s) => (M_success (Infer_Tapp [] Ttup_num),s)
                                        | (M_failure x,s) => (M_failure x,s))
                                   | (M_failure x,s) => (M_failure x,s))
                              | (M_failure x,s) => (M_failure x,s))
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'⁶'::t2'⁶'::t3'::t4::t5::v138::v139 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | CopyArrVec =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁷'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁷'; t2'⁷'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁷'; t2'⁷'; t3''] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'⁷' (Infer_Tapp [uvar] Tarray_num) s of
                      (M_success (),s) =>
                        (case add_constraint l t2'⁷' (Infer_Tapp [] Tint_num) s of
                           (M_success (),s) =>
                             (case add_constraint l t3'' (Infer_Tapp [] Tint_num) s of
                                (M_success (),s) => (M_success (Infer_Tapp [uvar] Tvector_num),s)
                              | (M_failure x,s) => (M_failure x,s))
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'⁷'::t2'⁷'::t3''::v154::v155 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | CopyArrArr =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁸'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁸'; t2'⁸'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁸'; t2'⁸'; t3'³'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁸'; t2'⁸'; t3'³'; t4'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁸'; t2'⁸'; t3'³'; t4'; t5'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'⁸' (Infer_Tapp [uvar] Tarray_num) s of
                      (M_success (),s) =>
                        (case add_constraint l t2'⁸' (Infer_Tapp [] Tint_num) s of
                           (M_success (),s) =>
                             (case add_constraint l t3'³' (Infer_Tapp [] Tint_num) s of
                                (M_success (),s) =>
                                  (case add_constraint l t4' (Infer_Tapp [uvar] Tarray_num) s of
                                     (M_success (),s) =>
                                       (case add_constraint l t5' (Infer_Tapp [] Tint_num) s of
                                          (M_success (),s) => (M_success (Infer_Tapp [] Ttup_num),s)
                                        | (M_failure x,s) => (M_failure x,s))
                                   | (M_failure x,s) => (M_failure x,s))
                              | (M_failure x,s) => (M_failure x,s))
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'⁸'::t2'⁸'::t3'³'::t4'::t5'::v178::v179 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | XorAw8Str_unsafe => failwith l «Unsafe ops do not have a type» s
         | Implode => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Explode => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Strsub => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Strlen => failwith l (op_n_args_msg op (LENGTH ts)) s
         | StrScanEq => failwith l (op_n_args_msg op (LENGTH ts)) s
         | StrScanNeq => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Strcat => failwith l (op_n_args_msg op (LENGTH ts)) s
         | VfromList =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t''] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t'' (Infer_Tapp [uvar] Tlist_num) s of
                      (M_success (),s) => (M_success (Infer_Tapp [uvar] Tvector_num),s)
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t''::v186::v187 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Vsub =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁹'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'⁹'; t2'⁹'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'⁹' (Infer_Tapp [uvar] Tvector_num) s of
                      (M_success (),s) =>
                        (case add_constraint l t2'⁹' (Infer_Tapp [] Tint_num) s of
                           (M_success (),s) => (M_success uvar,s)
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'⁹'::t2'⁹'::v198::v199 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Vlength =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t'³'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t'³' (Infer_Tapp [uvar] Tvector_num) s of
                      (M_success (),s) => (M_success (Infer_Tapp [] Tint_num),s)
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t'³'::v206::v207 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Aalloc =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹⁰'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹⁰'; t2'¹⁰'] =>
              (case add_constraint l t1'¹⁰' (Infer_Tapp [] Tint_num) s of
                 (M_success (),s) => (M_success (Infer_Tapp [t2'¹⁰'] Tarray_num),s)
               | (M_failure x,s) => (M_failure x,s))
            | t1'¹⁰'::t2'¹⁰'::v218::v219 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | AallocEmpty =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹¹'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'¹¹' (Infer_Tapp [] Ttup_num) s of
                      (M_success (),s) => (M_success (Infer_Tapp [uvar] Tarray_num),s)
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'¹¹'::v226::v227 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | AallocFixed => failwith l «Unsafe ops do not have a type» s
         | Asub =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹²'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹²'; t2'¹¹'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'¹²' (Infer_Tapp [uvar] Tarray_num) s of
                      (M_success (),s) =>
                        (case add_constraint l t2'¹¹' (Infer_Tapp [] Tint_num) s of
                           (M_success (),s) => (M_success uvar,s)
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'¹²'::t2'¹¹'::v238::v239 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Alength =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t'⁴'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t'⁴' (Infer_Tapp [uvar] Tarray_num) s of
                      (M_success (),s) => (M_success (Infer_Tapp [] Tint_num),s)
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t'⁴'::v246::v247 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Aupdate =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹³'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹³'; t2'¹²'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹³'; t2'¹²'; t3'⁴'] =>
              (case add_constraint l t1'¹³' (Infer_Tapp [t3'⁴'] Tarray_num) s of
                 (M_success (),s) =>
                   (case add_constraint l t2'¹²' (Infer_Tapp [] Tint_num) s of
                      (M_success (),s) => (M_success (Infer_Tapp [] Ttup_num),s)
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'¹³'::t2'¹²'::t3'⁴'::v262::v263 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | Strsub_unsafe => failwith l «Unsafe ops do not have a type» s
         | Vsub_unsafe => failwith l «Unsafe ops do not have a type» s
         | Asub_unsafe => failwith l «Unsafe ops do not have a type» s
         | Aupdate_unsafe => failwith l «Unsafe ops do not have a type» s
         | Aw8sub_unsafe => failwith l «Unsafe ops do not have a type» s
         | Aw8update_unsafe => failwith l «Unsafe ops do not have a type» s
         | Aw8subBit_unsafe => failwith l «Unsafe ops do not have a type» s
         | Aw8updateBit_unsafe => failwith l «Unsafe ops do not have a type» s
         | ThunkOp v22 => failwith l «Thunk ops do not have a type» s
         | ListAppend =>
           (case ts of
              [] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹⁴'] => failwith l (op_n_args_msg op (LENGTH ts)) s
            | [t1'¹⁴'; t2'¹³'] =>
              (case fresh_uvar s of
                 (M_success uvar,s) =>
                   (case add_constraint l t1'¹⁴' (Infer_Tapp [uvar] Tlist_num) s of
                      (M_success (),s) =>
                        (case add_constraint l t2'¹³' (Infer_Tapp [uvar] Tlist_num) s of
                           (M_success (),s) => (M_success (Infer_Tapp [uvar] Tlist_num),s)
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
            | t1'¹⁴'::t2'¹³'::v274::v275 => failwith l (op_n_args_msg op (LENGTH ts)) s)
         | ConfigGC => failwith l (op_n_args_msg op (LENGTH ts)) s
         | FFI v23 => failwith l (op_n_args_msg op (LENGTH ts)) s
         | Eval => failwith l «Unsafe ops do not have a type» s
         | Env_id => failwith l «Unsafe ops do not have a type» s) -/
theorem constrain_op_expand :
    ∀ l op ts s, constrain_op l op ts s = (let (simple, op_arg_ts, op_ret_t) := op_simple_constraints op; if simple
      then if LENGTH ts ≠ LENGTH op_arg_ts then failwith l (op_n_args_msg op (LENGTH ts)) s else (match add_constraints
        l ts op_arg_ts s with
      | (M_success (), s) => (M_success op_ret_t, s)
      | (M_failure x, s) => (M_failure x, s)) else (match op with
      | Arith v14 v15 => failwith l (mlstring.mlit "Type mismatch") s
      | UnsafeIndexArith v16 => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | UnsafeIndexTest v17 => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | FromTo v18 v19 => failwith l (mlstring.mlit "Type mismatch") s
      | Equality => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1, t2] => (match add_constraint l t1 t2 s with
          | (M_success (), s) => (M_success (Infer_Tapp [] Tbool_num), s)
          | (M_failure x, s) => (M_failure x, s))
        | t1 :: t2 :: v34 :: v35 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | PolyCompare => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1', t2'] => (match add_constraint l t1' t2' s with
          | (M_success (), s) => (M_success (Infer_Tapp [] Tint_num), s)
          | (M_failure x, s) => (M_failure x, s))
        | t1' :: t2' :: v46 :: v47 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | PtrEq => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1''] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'', t2''] => (match add_constraint l t1'' t2'' s with
          | (M_success (), s) => (M_success (Infer_Tapp [] Tbool_num), s)
          | (M_failure x, s) => (M_failure x, s))
        | t1'' :: t2'' :: v58 :: v59 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Test v20 v21 => failwith l (mlstring.mlit "Type mismatch") s
      | Opapp => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'3'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'3', t2'3'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'3' (Infer_Tapp [t2'3', uvar] Tfn_num) s with
            | (M_success (), s) => (M_success uvar, s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'3' :: t2'3' :: v70 :: v71 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Opassign => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'4'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'4', t2'4'] => (match add_constraint l t1'4' (Infer_Tapp [t2'4'] Tref_num) s with
          | (M_success (), s) => (M_success (Infer_Tapp [] Ttup_num), s)
          | (M_failure x, s) => (M_failure x, s))
        | t1'4' :: t2'4' :: v82 :: v83 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Opref => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t] => (M_success (Infer_Tapp [t] Tref_num), s)
        | t :: v90 :: v91 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Opderef => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t' (Infer_Tapp [uvar] Tref_num) s with
            | (M_success (), s) => (M_success uvar, s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t' :: v98 :: v99 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Aw8alloc => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Aw8sub => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Aw8length => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Aw8ScanEq => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Aw8ScanNeq => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Aw8update => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Aw8subBit => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Aw8updateBit => failwith l (op_n_args_msg op (LENGTH ts)) s
      | CopyStrStr => failwith l (op_n_args_msg op (LENGTH ts)) s
      | CopyStrAw8 => failwith l (op_n_args_msg op (LENGTH ts)) s
      | CopyAw8Str => failwith l (op_n_args_msg op (LENGTH ts)) s
      | CopyAw8Aw8 => failwith l (op_n_args_msg op (LENGTH ts)) s
      | CopyVecVec => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'5'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'5', t2'5'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'5', t2'5', t3] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'5' (Infer_Tapp [uvar] Tvector_num) s with
            | (M_success (), s) => (match add_constraint l t2'5' (Infer_Tapp [] Tint_num) s with
              | (M_success (), s) => (match add_constraint l t3 (Infer_Tapp [] Tint_num) s with
                | (M_success (), s) => (M_success (Infer_Tapp [uvar] Tvector_num), s)
                | (M_failure x, s) => (M_failure x, s))
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'5' :: t2'5' :: t3 :: v114 :: v115 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | CopyVecArr => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'6'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'6', t2'6'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'6', t2'6', t3'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'6', t2'6', t3', t4] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'6', t2'6', t3', t4, t5] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'6' (Infer_Tapp [uvar] Tvector_num) s with
            | (M_success (), s) => (match add_constraint l t2'6' (Infer_Tapp [] Tint_num) s with
              | (M_success (), s) => (match add_constraint l t3' (Infer_Tapp [] Tint_num) s with
                | (M_success (), s) => (match add_constraint l t4 (Infer_Tapp [uvar] Tarray_num) s with
                  | (M_success (), s) => (match add_constraint l t5 (Infer_Tapp [] Tint_num) s with
                    | (M_success (), s) => (M_success (Infer_Tapp [] Ttup_num), s)
                    | (M_failure x, s) => (M_failure x, s))
                  | (M_failure x, s) => (M_failure x, s))
                | (M_failure x, s) => (M_failure x, s))
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'6' :: t2'6' :: t3' :: t4 :: t5 :: v138 :: v139 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | CopyArrVec => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'7'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'7', t2'7'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'7', t2'7', t3''] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'7' (Infer_Tapp [uvar] Tarray_num) s with
            | (M_success (), s) => (match add_constraint l t2'7' (Infer_Tapp [] Tint_num) s with
              | (M_success (), s) => (match add_constraint l t3'' (Infer_Tapp [] Tint_num) s with
                | (M_success (), s) => (M_success (Infer_Tapp [uvar] Tvector_num), s)
                | (M_failure x, s) => (M_failure x, s))
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'7' :: t2'7' :: t3'' :: v154 :: v155 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | CopyArrArr => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'8'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'8', t2'8'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'8', t2'8', t3'3'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'8', t2'8', t3'3', t4'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'8', t2'8', t3'3', t4', t5'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'8' (Infer_Tapp [uvar] Tarray_num) s with
            | (M_success (), s) => (match add_constraint l t2'8' (Infer_Tapp [] Tint_num) s with
              | (M_success (), s) => (match add_constraint l t3'3' (Infer_Tapp [] Tint_num) s with
                | (M_success (), s) => (match add_constraint l t4' (Infer_Tapp [uvar] Tarray_num) s with
                  | (M_success (), s) => (match add_constraint l t5' (Infer_Tapp [] Tint_num) s with
                    | (M_success (), s) => (M_success (Infer_Tapp [] Ttup_num), s)
                    | (M_failure x, s) => (M_failure x, s))
                  | (M_failure x, s) => (M_failure x, s))
                | (M_failure x, s) => (M_failure x, s))
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'8' :: t2'8' :: t3'3' :: t4' :: t5' :: v178 :: v179 => failwith l (op_n_args_msg op (LENGTH ts))
          s)
      | XorAw8Str_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Implode => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Explode => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Strsub => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Strlen => failwith l (op_n_args_msg op (LENGTH ts)) s
      | StrScanEq => failwith l (op_n_args_msg op (LENGTH ts)) s
      | StrScanNeq => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Strcat => failwith l (op_n_args_msg op (LENGTH ts)) s
      | VfromList => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t''] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t'' (Infer_Tapp [uvar] Tlist_num) s with
            | (M_success (), s) => (M_success (Infer_Tapp [uvar] Tvector_num), s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t'' :: v186 :: v187 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Vsub => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'9'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'9', t2'9'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'9' (Infer_Tapp [uvar] Tvector_num) s with
            | (M_success (), s) => (match add_constraint l t2'9' (Infer_Tapp [] Tint_num) s with
              | (M_success (), s) => (M_success uvar, s)
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'9' :: t2'9' :: v198 :: v199 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Vlength => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t'3'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t'3' (Infer_Tapp [uvar] Tvector_num) s with
            | (M_success (), s) => (M_success (Infer_Tapp [] Tint_num), s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t'3' :: v206 :: v207 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Aalloc => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'10'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'10', t2'10'] => (match add_constraint l t1'10' (Infer_Tapp [] Tint_num) s with
          | (M_success (), s) => (M_success (Infer_Tapp [t2'10'] Tarray_num), s)
          | (M_failure x, s) => (M_failure x, s))
        | t1'10' :: t2'10' :: v218 :: v219 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | AallocEmpty => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'11'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'11' (Infer_Tapp [] Ttup_num) s with
            | (M_success (), s) => (M_success (Infer_Tapp [uvar] Tarray_num), s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'11' :: v226 :: v227 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | AallocFixed => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Asub => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'12'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'12', t2'11'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'12' (Infer_Tapp [uvar] Tarray_num) s with
            | (M_success (), s) => (match add_constraint l t2'11' (Infer_Tapp [] Tint_num) s with
              | (M_success (), s) => (M_success uvar, s)
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'12' :: t2'11' :: v238 :: v239 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Alength => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t'4'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t'4' (Infer_Tapp [uvar] Tarray_num) s with
            | (M_success (), s) => (M_success (Infer_Tapp [] Tint_num), s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t'4' :: v246 :: v247 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Aupdate => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'13'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'13', t2'12'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'13', t2'12', t3'4'] => (match add_constraint l t1'13' (Infer_Tapp [t3'4'] Tarray_num) s with
          | (M_success (), s) => (match add_constraint l t2'12' (Infer_Tapp [] Tint_num) s with
            | (M_success (), s) => (M_success (Infer_Tapp [] Ttup_num), s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'13' :: t2'12' :: t3'4' :: v262 :: v263 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | Strsub_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Vsub_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Asub_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Aupdate_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Aw8sub_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Aw8update_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Aw8subBit_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Aw8updateBit_unsafe => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | ThunkOp v22 => failwith l (mlstring.mlit "Thunk ops do not have a type") s
      | ListAppend => (match ts with
        | [] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'14'] => failwith l (op_n_args_msg op (LENGTH ts)) s
        | [t1'14', t2'13'] => (match fresh_uvar s with
          | (M_success uvar, s) => (match add_constraint l t1'14' (Infer_Tapp [uvar] Tlist_num) s with
            | (M_success (), s) => (match add_constraint l t2'13' (Infer_Tapp [uvar] Tlist_num) s with
              | (M_success (), s) => (M_success (Infer_Tapp [uvar] Tlist_num), s)
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | t1'14' :: t2'13' :: v274 :: v275 => failwith l (op_n_args_msg op (LENGTH ts)) s)
      | ConfigGC => failwith l (op_n_args_msg op (LENGTH ts)) s
      | FFI v23 => failwith l (op_n_args_msg op (LENGTH ts)) s
      | Eval => failwith l (mlstring.mlit "Unsafe ops do not have a type") s
      | Env_id => failwith l (mlstring.mlit "Unsafe ops do not have a type") s)) := by
  set_option maxRecDepth 4096 in
  set_option maxHeartbeats 3000000 in
  intro l op ts st
  unfold constrain_op
  rcases he : op_simple_constraints op with ⟨simple,args,ret⟩
  dsimp only
  by_cases hs : simple
  · by_cases hlen : ts.length = args.length <;> simp [hs,hlen,LENGTH,MAP,st_ex_ignore_bind,st_ex_bind,st_ex_return]
    all_goals rcases h : add_constraints l ts args st with ⟨u,s⟩; cases u <;> simp [h]
  · simp only [if_neg hs]
    cases op <;> try rfl
    all_goals first | rfl | cases ts with
      | nil => (first | rfl | (simp only [Bind.bind, Pure.pure, st_ex_bind, st_ex_return, st_ex_ignore_bind]; repeat' first | rfl | (split <;> try (simp_all only))))
      | cons a ts => first | rfl | cases ts with
        | nil => (first | rfl | (simp only [Bind.bind, Pure.pure, st_ex_bind, st_ex_return, st_ex_ignore_bind]; repeat' first | rfl | (split <;> try (simp_all only))))
        | cons b ts => first | rfl | cases ts with
          | nil => (first | rfl | (simp only [Bind.bind, Pure.pure, st_ex_bind, st_ex_return, st_ex_ignore_bind]; repeat' first | rfl | (split <;> try (simp_all only))))
          | cons c ts => first | rfl | cases ts with
            | nil => (first | rfl | (simp only [Bind.bind, Pure.pure, st_ex_bind, st_ex_return, st_ex_ignore_bind]; repeat' first | rfl | (split <;> try (simp_all only))))
            | cons d ts => first | rfl | cases ts with
              | nil => (first | rfl | (simp only [Bind.bind, Pure.pure, st_ex_bind, st_ex_return, st_ex_ignore_bind]; repeat' first | rfl | (split <;> try (simp_all only))))
              | cons e ts => cases ts <;> (first | rfl | (simp only [Bind.bind, Pure.pure, st_ex_bind, st_ex_return, st_ex_ignore_bind]; repeat' first | rfl | (split <;> try (simp_all only))))

/- HOL4: st_ex_bind f g s = (M_failure r, s') <=>
  (f s = (M_failure r, s') \/
    (?x st. f s = (M_success x, st) /\ g x st = (M_failure r, s'))) -/
theorem st_ex_bind_failure {σ α ε β : Type} :
    ∀ (f : M σ α ε) (g : α → M σ β ε) s r s', st_ex_bind f g s = (M_failure r, s') ↔
      f s = (M_failure r, s') ∨ (∃ x st, f s = (M_success x, st) ∧ g x st = (M_failure r, s')) := by
  intro f g s r s'
  rcases h : f s with ⟨v, st⟩
  cases v <;> simp [st_ex_bind, h]
  grind

/- HOL4: ∀l op args s l' s' msg.
    LENGTH args = SND (op_to_string op) ∧
    constrain_op l op args s = (M_failure (l',msg), s')
    ⇒
    IS_PREFIX (explode msg) "Type mismatch" ∨
    IS_PREFIX (explode msg) "Unsafe" ∨
    IS_PREFIX (explode msg) "Thunk" -/
set_option maxHeartbeats 4000000 in
theorem constrain_op_error_msg_sanity :
    ∀ l op args s l' s' msg, LENGTH args = Prod.snd (op_to_string op) ∧ constrain_op l op args s = (M_failure (l',
      msg), s') → HOL.isPREFIX (HOL.lit "Type mismatch") (explode msg) ∨ HOL.isPREFIX (HOL.lit "Unsafe") (explode
      msg) ∨ HOL.isPREFIX (HOL.lit "Thunk") (explode msg) := by
  let Good (msg : mlstring) := HOL.isPREFIX (HOL.lit "Type mismatch") (explode msg) ∨ HOL.isPREFIX (HOL.lit "Unsafe") (explode msg) ∨ HOL.isPREFIX (HOL.lit "Thunk") (explode msg)
  let Safe {α : Type} (f : InferM α) := ∀ s loc msg sf, f s = (M_failure (loc,msg),sf) → Good msg
  have pureOk {α : Type} (x : α) : Safe (st_ex_return x) := by
    intro s l m sf h; cases h
  have bindOk {α β : Type} {f : InferM α} {g : α → InferM β} (hf : Safe f) (hg : ∀ x, Safe (g x)) : Safe (st_ex_bind f g) := by
    intro s l m sf h
    rcases (st_ex_bind_failure _ _ _ _ _).1 h with h | ⟨x,st,_,h⟩
    · exact hf _ _ _ _ h
    · exact hg x _ _ _ _ h
  have fresh : Safe (fresh_uvar : InferM infer_t) := by intro s l m sf h; cases h
  have fail (l : loc_err_info) (m : mlstring) (h : Good m) {α : Type} : Safe (failwith l m : InferM α) := by
    rintro st loc msg sf eq; cases eq; exact h
  have mismatch (tail : List mlstring) : Good (concat (mlit "Type mismatch between " :: tail)) := by
    left
    rw [concat,explode_thm]
    change HOL.isPREFIX (HOL.lit "Type mismatch") (HOL.lit "Type mismatch between " ++ _)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have add (l : loc_err_info) (t u) : Safe (add_constraint l t u) := by
    intro s loc msg sf h
    unfold add_constraint at h
    split at h <;> cases h
    exact mismatch _
  have adds (l : loc_err_info) (xs ys : List infer_t) (hl : xs.length = ys.length) : Safe (add_constraints l xs ys) := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all only [List.length_nil,List.length_cons,Nat.zero_ne_add_one]
             exact pureOk ()
    | cons x xs ih =>
      cases ys with
      | nil => simp at hl
      | cons y ys => exact bindOk (add _ _ _) (fun _ => ih _ (by simpa using hl))
  have len1 (xs : List infer_t) (hl : xs.length = 1) : ∃ x0, xs = [x0] := by
    cases xs with | nil => simp_all | cons x0 xs =>
      cases xs <;> simp_all
  have len2 (xs : List infer_t) (hl : xs.length = 2) : ∃ x0 x1, xs = [x0,x1] := by
    cases xs with | nil => simp_all | cons x0 xs =>
      cases xs with | nil => simp_all | cons x1 xs =>
        cases xs <;> simp_all
  have len3 (xs : List infer_t) (hl : xs.length = 3) : ∃ x0 x1 x2, xs = [x0,x1,x2] := by
    cases xs with | nil => simp_all | cons x0 xs =>
      cases xs with | nil => simp_all | cons x1 xs =>
        cases xs with | nil => simp_all | cons x2 xs =>
          cases xs <;> simp_all
  have len4 (xs : List infer_t) (hl : xs.length = 4) : ∃ x0 x1 x2 x3, xs = [x0,x1,x2,x3] := by
    cases xs with | nil => simp_all | cons x0 xs =>
      cases xs with | nil => simp_all | cons x1 xs =>
        cases xs with | nil => simp_all | cons x2 xs =>
          cases xs with | nil => simp_all | cons x3 xs =>
            cases xs <;> simp_all
  have len5 (xs : List infer_t) (hl : xs.length = 5) : ∃ x0 x1 x2 x3 x4, xs = [x0,x1,x2,x3,x4] := by
    cases xs with | nil => simp_all | cons x0 xs =>
      cases xs with | nil => simp_all | cons x1 xs =>
        cases xs with | nil => simp_all | cons x2 xs =>
          cases xs with | nil => simp_all | cons x3 xs =>
            cases xs with | nil => simp_all | cons x4 xs =>
              cases xs <;> simp_all
  intro l op xs s loc sf msg h
  obtain ⟨len,err⟩ := h
  apply (show Safe (constrain_op l op xs) from ?_) s loc msg sf err
  clear err s sf loc msg
  unfold constrain_op
  rcases he : op_simple_constraints op with ⟨simple,args,ret⟩
  dsimp only
  by_cases hs : simple
  · have ar : args.length = (op_to_string op).2 := by
      cases op <;> simp [op_simple_constraints,op_to_string] at he ⊢ <;>
        first | (obtain ⟨h1,rfl,rfl⟩ := he; first | rfl | simp_all) | skip
      split at he <;> simp_all [Aux.REPLICATE_eq] <;> obtain ⟨rfl,_⟩ := he <;> simp
    have len' : xs.length = args.length := len.trans ar.symm
    rw [if_pos hs,if_neg (not_not_intro len')]
    exact bindOk (adds l _ _ len') (fun _ => pureOk _)
  · simp only [if_neg hs]
    have unsafeMsg : Good (mlit "Unsafe ops do not have a type") := by right; left; rw [mlit,explode_implode]; repeat' constructor
    have thunkMsg : Good (mlit "Thunk ops do not have a type") := by right; right; rw [mlit,explode_implode]; repeat' constructor
    have typeMsg : Good (mlit "Type mismatch") := by left; rw [mlit,explode_implode]; repeat' constructor
    cases op
    all_goals try (exfalso; apply hs; rw [← show (op_simple_constraints _).1 = simple from congrArg Prod.fst he]; exact trivial)
    all_goals try dsimp only
    all_goals try (apply fail; assumption)
    all_goals simp only [op_to_string,LENGTH] at len
    all_goals first
      | (guard_hyp len : xs.length = 1; obtain ⟨_,rfl⟩ := len1 xs len)
      | (guard_hyp len : xs.length = 2; obtain ⟨_,_,rfl⟩ := len2 xs len)
      | (guard_hyp len : xs.length = 3; obtain ⟨_,_,_,rfl⟩ := len3 xs len)
      | (guard_hyp len : xs.length = 4; obtain ⟨_,_,_,_,rfl⟩ := len4 xs len)
      | (guard_hyp len : xs.length = 5; obtain ⟨_,_,_,_,_,rfl⟩ := len5 xs len)
    all_goals try dsimp only
    all_goals repeat' first | apply pureOk | apply fresh | apply add | (apply bindOk <;> try intro)

/- HOL4: f = g ⇔ ∀s. f s = g s -/
theorem FUN_EQ_THM_state {α β : Type} :
    ∀ (f : α → β) g, f = g ↔ (∀ s, f s = g s) := by
  exact fun _ _ => ⟨congrFun, funext⟩

/- HOL4: (∀l ienv e s.
     infer_e l ienv (Raise e) s =
     case infer_e l ienv e s of
       (M_success t2,s) =>
         (case add_constraint l t2 (Infer_Tapp [] Texn_num) s of
            (M_success (),s) =>
              (case fresh_uvar s of (M_success t1,s) => (M_success t1,s) | (M_failure x,s) => (M_failure x,s))
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀pes l ienv e s.
     infer_e l ienv (Handle e pes) s =
     if pes = [] then (M_failure (l.loc,«No patterns in handle»),s)
     else
       case infer_e l ienv e s of
         (M_success t1,s) =>
           (case infer_pes l ienv pes (Infer_Tapp [] Texn_num) t1 s of
              (M_success (),s) => (M_success t1,s)
            | (M_failure x,s) => (M_failure x,s))
       | (M_failure x,s) => (M_failure x,s)) ∧
  (∀l ienv i s. infer_e l ienv (Lit (IntLit i)) s = (M_success (Infer_Tapp [] Tint_num),s)) ∧
  (∀l ienv c s. infer_e l ienv (Lit (Char c)) s = (M_success (Infer_Tapp [] Tchar_num),s)) ∧
  (∀s l ienv s'. infer_e l ienv (Lit (StrLit s)) s' = (M_success (Infer_Tapp [] Tstring_num),s')) ∧
  (∀w l ienv s. infer_e l ienv (Lit (Word8 w)) s = (M_success (Infer_Tapp [] Tword8_num),s)) ∧
  (∀v0 l ienv s. infer_e l ienv (Lit (Word64 v0)) s = (M_success (Infer_Tapp [] Tword64_num),s)) ∧
  (∀v1 l ienv s. infer_e l ienv (Lit (Float64 v1)) s = (M_success (Infer_Tapp [] Tdouble_num),s)) ∧
  (∀l ienv id s.
     infer_e l ienv (Var id) s =
     case lookup_st_ex l «variable» id ienv.inf_v s of
       (M_success (y,z),s) =>
         (case n_fresh_uvar y s of
            (M_success uvs,s) => (M_success (infer_deBruijn_subst uvs z),s)
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀l ienv es cn_opt s.
     infer_e l ienv (Con cn_opt es) s =
     case cn_opt of
       NONE =>
         (case infer_es l ienv es s of
            (M_success ts,s) => (M_success (Infer_Tapp ts Ttup_num),s)
          | (M_failure x,s) => (M_failure x,s))
     | SOME cn =>
       case lookup_st_ex l «constructor» cn ienv.inf_c s of
         (M_success (y,z,q),s) =>
           (case infer_es l ienv es s of
              (M_success ts'',s) =>
                (case n_fresh_uvar (LENGTH y) s of
                   (M_success ts',s) =>
                     if LENGTH ts'' = LENGTH z then
                       case add_constraints l ts'' (MAP (infer_type_subst (ZIP (y,ts'))) z) s of
                         (M_success (),s) => (M_success (Infer_Tapp ts' q),s)
                       | (M_failure x,s) => (M_failure x,s)
                     else
                       (M_failure
                          (l.loc,
                           concat
                             [«Constructor »; id_to_string cn; « given »; toString (LENGTH ts'');
                              « arguments, but expected »; toString (LENGTH z)]),s)
                 | (M_failure x,s) => (M_failure x,s))
            | (M_failure x,s) => (M_failure x,s))
       | (M_failure x,s) => (M_failure x,s)) ∧
  (∀x l ienv e s.
     infer_e l ienv (Fun x e) s =
     case fresh_uvar s of
       (M_success t1,s) =>
         (case infer_e l (ienv with inf_v := nsBind x (0,t1) ienv.inf_v) e s of
            (M_success t2,s) => (M_success (Infer_Tapp [t1; t2] Tfn_num),s)
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀op l ienv es s.
     infer_e l ienv (App op es) s =
     case infer_es l ienv es s of
       (M_success ts,s) =>
         (case constrain_op l op ts s of (M_success t,s) => (M_success t,s) | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀log l ienv e2 e1 s.
     infer_e l ienv (Log log e1 e2) s =
     case infer_e l ienv e1 s of
       (M_success t1,s) =>
         (case infer_e l ienv e2 s of
            (M_success t2,s) =>
              (case add_constraint l t1 (Infer_Tapp [] Tbool_num) s of
                 (M_success (),s) =>
                   (case add_constraint l t2 (Infer_Tapp [] Tbool_num) s of
                      (M_success (),s) => (M_success (Infer_Tapp [] Tbool_num),s)
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀l ienv e3 e2 e1 s.
     infer_e l ienv (If e1 e2 e3) s =
     case infer_e l ienv e1 s of
       (M_success t1,s) =>
         (case add_constraint l t1 (Infer_Tapp [] Tbool_num) s of
            (M_success (),s) =>
              (case infer_e l ienv e2 s of
                 (M_success t2,s) =>
                   (case infer_e l ienv e3 s of
                      (M_success t3,s) =>
                        (case add_constraint l t2 t3 s of
                           (M_success (),s) => (M_success t2,s)
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀pes l ienv e s.
     infer_e l ienv (Mat e pes) s =
     if pes = [] then (M_failure (l.loc,«No patterns in case»),s)
     else
       case infer_e l ienv e s of
         (M_success t1,s) =>
           (case fresh_uvar s of
              (M_success t2,s) =>
                (case infer_pes l ienv pes t1 t2 s of
                   (M_success (),s) => (M_success t2,s)
                 | (M_failure x,s) => (M_failure x,s))
            | (M_failure x,s) => (M_failure x,s))
       | (M_failure x,s) => (M_failure x,s)) ∧
  (∀x l ienv e2 e1 s.
     infer_e l ienv (Let x e1 e2) s =
     case infer_e l ienv e1 s of
       (M_success t1,s) =>
         (case infer_e l (ienv with inf_v := nsOptBind x (0,t1) ienv.inf_v) e2 s of
            (M_success t2,s) => (M_success t2,s)
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀l ienv funs e s.
     infer_e l ienv (Letrec funs e) s =
     case find_dup (MAP FST funs) of
       NONE =>
         (case n_fresh_uvar (LENGTH funs) s of
            (M_success uvars,s) =>
              (case
                 infer_funs l
                   (ienv with inf_v := nsAppend (alist_to_ns (MAP2 (λ(f,x,e) uvar. (f,0,uvar)) funs uvars)) ienv.inf_v)
                   funs s
               of
                 (M_success funs_ts,s) =>
                   (case add_constraints l uvars funs_ts s of
                      (M_success (),s) =>
                        (case
                           infer_e l
                             (ienv with
                              inf_v := nsAppend (alist_to_ns (MAP2 (λ(f,x,e) uvar. (f,0,uvar)) funs uvars)) ienv.inf_v)
                             e s
                         of
                           (M_success t,s) => (M_success t,s)
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
          | (M_failure x,s) => (M_failure x,s))
     | SOME n =>
       (M_failure (l.loc,concat [«Duplicate function name »; n; « in mutually recursive function definition»]),s)) ∧
  (∀t l ienv e s.
     infer_e l ienv (Tannot e t) s =
     case infer_e l ienv e s of
       (M_success t',s) =>
         (case type_name_check_sub l ienv.inf_t [] t s of
            (M_success t'',s) =>
              (case add_constraint l t' (infer_type_subst [] t'') s of
                 (M_success (),s) => (M_success t',s)
               | (M_failure x,s) => (M_failure x,s))
          | (M_failure (x,INL r'),s) => (M_failure (x,r'),s)
          | (M_failure (x,INR tv),s) =>
            (M_failure
               (x,
                concat
                  [«Type variable »; tv; « found in type annotation. »;
                   «Type variables are not supported in type annotations.»]),s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀new_l l ienv e s. infer_e l ienv (Lannot e new_l) s = infer_e (l with loc := SOME new_l) ienv e s) ∧
  (∀path l ienv e s.
     infer_e l ienv (Open path e) s =
     case infer_open l path ienv s of
       (M_success opened,s) => infer_e l (extend_dec_ienv opened ienv) e s
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀sa l ienv e s.
     infer_e l ienv (Assert e sa) s =
     case infer_e l ienv e s of
       (M_success t,s) =>
         (case infer_shape l ienv sa t s of (M_success (),s) => (M_success t,s) | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧ (∀l ienv s. infer_es l ienv [] s = (M_success [],s)) ∧
  (∀l ienv es e s.
     infer_es l ienv (e::es) s =
     case infer_e l ienv e s of
       (M_success t,s) =>
         (case infer_es l ienv es s of (M_success ts,s) => (M_success (t::ts),s) | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧ (∀t2 t1 l ienv s. infer_pes l ienv [] t1 t2 s = (M_success (),s)) ∧
  (∀t2 t1 pes p l ienv e s.
     infer_pes l ienv ((p,e)::pes) t1 t2 s =
     case infer_p l ienv p s of
       (M_success (y,z),s) =>
         (case find_dup (MAP FST z) of
            NONE =>
              (case add_constraint l t1 y s of
                 (M_success (),s) =>
                   (case
                      infer_e l (ienv with inf_v := nsAppend (alist_to_ns (MAP (λ(n,t). (n,0,t)) z)) ienv.inf_v) e s
                    of
                      (M_success t2',s) =>
                        (case add_constraint l t2 t2' s of
                           (M_success (),s) =>
                             (case infer_pes l ienv pes t1 t2 s of
                                (M_success (),s) => (M_success (),s)
                              | (M_failure x,s) => (M_failure x,s))
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
          | SOME n => (M_failure (l.loc,concat [«Duplicate variable »; n; « in pattern»]),s))
     | (M_failure x,s) => (M_failure x,s)) ∧ (∀l ienv s. infer_funs l ienv [] s = (M_success [],s)) ∧
  ∀x l ienv funs f e s.
    infer_funs l ienv ((f,x,e)::funs) s =
    case fresh_uvar s of
      (M_success uvar,s) =>
        (case infer_e l (ienv with inf_v := nsBind x (0,uvar) ienv.inf_v) e s of
           (M_success t,s) =>
             (case infer_funs l ienv funs s of
                (M_success ts,s) => (M_success (Infer_Tapp [uvar; t] Tfn_num::ts),s)
              | (M_failure x,s) => (M_failure x,s))
         | (M_failure x,s) => (M_failure x,s))
    | (M_failure x,s) => (M_failure x,s) -/
theorem infer_e_expand :
    (∀ l ienv e s, infer_e l ienv (Raise e) s = (match infer_e l ienv e s with
      | (M_success t2, s) => (match add_constraint l t2 (Infer_Tapp [] Texn_num) s with
        | (M_success (), s) => (match fresh_uvar s with
          | (M_success t1, s) => (M_success t1, s)
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ pes l ienv e s, infer_e l ienv (Handle e pes) s = (if pes
      = [] then (M_failure (l.loc, (mlstring.mlit "No patterns in handle")), s) else (match infer_e l ienv
        e s with
      | (M_success t1, s) => (match infer_pes l ienv pes (Infer_Tapp [] Texn_num) t1 s with
        | (M_success (), s) => (M_success t1, s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s)))) ∧ (∀ l ienv i s, infer_e l ienv (Lit (IntLit i)) s = (M_success
      (Infer_Tapp [] Tint_num), s)) ∧ (∀ l ienv c s, infer_e l ienv (Lit (Char c)) s = (M_success (Infer_Tapp
      [] Tchar_num), s)) ∧ (∀ s l ienv s', infer_e l ienv (Lit (StrLit s)) s' = (M_success (Infer_Tapp [] Tstring_num),
      s')) ∧ (∀ w l ienv s, infer_e l ienv (Lit (Word8 w)) s = (M_success (Infer_Tapp [] Tword8_num), s)) ∧
      (∀ v0 l ienv s, infer_e l ienv (Lit (Word64 v0)) s = (M_success (Infer_Tapp [] Tword64_num), s)) ∧
      (∀ v1 l ienv s, infer_e l ienv (Lit (Float64 v1)) s = (M_success (Infer_Tapp [] Tdouble_num), s)) ∧
      (∀ l ienv id s, infer_e l ienv (Var id) s = (match lookup_st_ex l (mlstring.mlit "variable") id ienv.inf_v
        s with
      | (M_success (y, z), s) => (match n_fresh_uvar y s with
        | (M_success uvs, s) => (M_success (infer_deBruijn_subst uvs z), s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv es cn_opt s, infer_e l ienv (Con cn_opt es) s =
      (match cn_opt with
      | none => (match infer_es l ienv es s with
        | (M_success ts, s) => (M_success (Infer_Tapp ts Ttup_num), s)
        | (M_failure x, s) => (M_failure x, s))
      | some cn => (match lookup_st_ex l (mlstring.mlit "constructor") cn ienv.inf_c s with
        | (M_success (y, z, q), s) => (match infer_es l ienv es s with
          | (M_success ts'', s) => (match n_fresh_uvar (LENGTH y) s with
            | (M_success ts', s) => if LENGTH ts'' = LENGTH z then (match add_constraints l ts'' (MAP (infer_type_subst
                (ZIP (y, ts'))) z) s with
              | (M_success (), s) => (M_success (Infer_Tapp ts' q), s)
              | (M_failure x, s) => (M_failure x, s)) else (M_failure (l.loc, concat [(mlstring.mlit "Constructor "),
              id_to_string cn, (mlstring.mlit " given "), mlint.toString (LENGTH ts''), (mlstring.mlit " arguments, but expected "),
              mlint.toString (LENGTH z)]), s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s)))) ∧ (∀ x l ienv e s, infer_e l ienv (Fun x e) s = (match fresh_uvar
        s with
      | (M_success t1, s) => (match infer_e l { ienv with inf_v := nsBind x (0, t1) ienv.inf_v } e s with
        | (M_success t2, s) => (M_success (Infer_Tapp [t1, t2] Tfn_num), s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ op l ienv es s, infer_e l ienv (App op es) s = (match infer_es
        l ienv es s with
      | (M_success ts, s) => (match constrain_op l op ts s with
        | (M_success t, s) => (M_success t, s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ log l ienv e2 e1 s, infer_e l ienv (Log log e1 e2) s =
      (match infer_e l ienv e1 s with
      | (M_success t1, s) => (match infer_e l ienv e2 s with
        | (M_success t2, s) => (match add_constraint l t1 (Infer_Tapp [] Tbool_num) s with
          | (M_success (), s) => (match add_constraint l t2 (Infer_Tapp [] Tbool_num) s with
            | (M_success (), s) => (M_success (Infer_Tapp [] Tbool_num), s)
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv e3 e2 e1 s, infer_e l ienv (If e1 e2 e3) s = (match
        infer_e l ienv e1 s with
      | (M_success t1, s) => (match add_constraint l t1 (Infer_Tapp [] Tbool_num) s with
        | (M_success (), s) => (match infer_e l ienv e2 s with
          | (M_success t2, s) => (match infer_e l ienv e3 s with
            | (M_success t3, s) => (match add_constraint l t2 t3 s with
              | (M_success (), s) => (M_success t2, s)
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ pes l ienv e s, infer_e l ienv (Mat e pes) s = (if pes
      = [] then (M_failure (l.loc, (mlstring.mlit "No patterns in case")), s) else (match infer_e l ienv e
        s with
      | (M_success t1, s) => (match fresh_uvar s with
        | (M_success t2, s) => (match infer_pes l ienv pes t1 t2 s with
          | (M_success (), s) => (M_success t2, s)
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s)))) ∧ (∀ x l ienv e2 e1 s, infer_e l ienv (Let x e1 e2) s = (match
        infer_e l ienv e1 s with
      | (M_success t1, s) => (match infer_e l { ienv with inf_v := nsOptBind x (0, t1) ienv.inf_v } e2 s with
        | (M_success t2, s) => (M_success t2, s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv funs e s, infer_e l ienv (Letrec funs e) s = (match
        find_dup (MAP Prod.fst funs) with
      | none => (match n_fresh_uvar (LENGTH funs) s with
        | (M_success uvars, s) => (match infer_funs l { ienv with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f, x, e) uvar => (f, 0, uvar)) funs uvars)) ienv.inf_v }
            funs s with
          | (M_success funs_ts, s) => (match add_constraints l uvars funs_ts s with
            | (M_success (), s) => (match infer_e l { ienv with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f, x, e) uvar => (f, 0, uvar)) funs uvars)) ienv.inf_v }
                e s with
              | (M_success t, s) => (M_success t, s)
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s))
      | some n => (M_failure (l.loc, concat [(mlstring.mlit "Duplicate function name "), n, (mlstring.mlit
        " in mutually recursive function definition")]), s))) ∧ (∀ t l ienv e s, infer_e l ienv (Tannot e t)
      s = (match infer_e l ienv e s with
      | (M_success t', s) => (match type_name_check_sub l ienv.inf_t [] t s with
        | (M_success t'', s) => (match add_constraint l t' (infer_type_subst [] t'') s with
          | (M_success (), s) => (M_success t', s)
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
        | (M_failure (x, Sum.inr tv), s) => (M_failure (x, concat [(mlstring.mlit "Type variable "), tv, (mlstring.mlit
          " found in type annotation. "), (mlstring.mlit "Type variables are not supported in type annotations.")]),
          s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ new_l l ienv e s, infer_e l ienv (Lannot e new_l) s = infer_e
      { l with loc := some new_l } ienv e s) ∧ (∀ path l ienv e s, infer_e l ienv (Open path e) s = (match
        infer_open l path ienv s with
      | (M_success opened, s) => infer_e l (extend_dec_ienv opened ienv) e s
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ sa l ienv e s, infer_e l ienv (Assert e sa) s = (match
        infer_e l ienv e s with
      | (M_success t, s) => (match infer_shape l ienv sa t s with
        | (M_success (), s) => (M_success t, s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv s, infer_es l ienv [] s = (M_success [], s)) ∧
      (∀ l ienv es e s, infer_es l ienv (e :: es) s = (match infer_e l ienv e s with
      | (M_success t, s) => (match infer_es l ienv es s with
        | (M_success ts, s) => (M_success (t :: ts), s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ t2 t1 l ienv s, infer_pes l ienv [] t1 t2 s = (M_success
      (), s)) ∧ (∀ t2 t1 pes p l ienv e s, infer_pes l ienv ((p, e) :: pes) t1 t2 s = (match infer_p l ienv
        p s with
      | (M_success (y, z), s) => (match find_dup (MAP Prod.fst z) with
        | none => (match add_constraint l t1 y s with
          | (M_success (), s) => (match infer_e l { ienv with inf_v := nsAppend (alist_to_ns (MAP (fun (n, t) => (n, 0, t)) z)) ienv.inf_v }
              e s with
            | (M_success t2', s) => (match add_constraint l t2 t2' s with
              | (M_success (), s) => (match infer_pes l ienv pes t1 t2 s with
                | (M_success (), s) => (M_success (), s)
                | (M_failure x, s) => (M_failure x, s))
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | some n => (M_failure (l.loc, concat [(mlstring.mlit "Duplicate variable "), n, (mlstring.mlit " in pattern")]),
          s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv s, infer_funs l ienv [] s = (M_success [], s)) ∧
      (∀ x l ienv funs f e s, infer_funs l ienv ((f, x, e) :: funs) s = (match fresh_uvar s with
      | (M_success uvar, s) => (match infer_e l { ienv with inf_v := nsBind x (0, uvar) ienv.inf_v } e s with
        | (M_success t, s) => (match infer_funs l ienv funs s with
          | (M_success ts, s) => (M_success (Infer_Tapp [uvar, t] Tfn_num :: ts), s)
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) := by
  have dup {α β σ : Type} (l : loc_err_info) (f : α → β) (xs : List α) (s : σ) :
      check_dups l f xs s = (match find_dup xs with
        | none => (M_success (), s)
        | some x => (M_failure (l.loc, f x), s)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : x ∈ xs <;> simp [check_dups,find_dup,h,ih] <;> rfl
  set_option maxHeartbeats 3000000 in
  repeat' apply And.intro
  all_goals intros
  all_goals try (rename_i cn_opt s; cases cn_opt : (cn_opt : Option _))
  all_goals simp only [infer_e,infer_es,infer_pes,infer_funs, Bind.bind, Pure.pure, st_ex_bind, st_ex_return,
    LENGTH, MAP, type_name_check_subst, type_name_check_subst_list, formatTypeError, guard, failwith,
    functionBindings, dup, List.isEmpty_iff, Tem]
  all_goals symm
  all_goals repeat' first | rfl | (split <;> try simp_all only [if_pos, if_neg, st_ex_return, failwith,
    dup, List.isEmpty_iff])
  all_goals simp_all only [st_ex_bind, st_ex_return, failwith, if_pos, if_neg]

/- HOL4: (∀t l ienv s. infer_shape l ienv AnyA t s = (M_success (),s)) ∧
  (∀ty t l ienv s. infer_shape l ienv (PrimA ty) t s = add_constraint l t (Infer_Tapp [] (t_num_of ty)) s) ∧
  (∀t l ienv cn s.
     infer_shape l ienv (ConsA cn) t s =
     case infer_p l ienv (Pcon (SOME cn) (REPLICATE (ienv_con_arity ienv cn) Pany)) s of
       (M_success (y,z),s) => add_constraint l t y s
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀t sas l ienv s.
     infer_shape l ienv (TupleA sas) t s =
     case n_fresh_uvar (LENGTH sas) s of
       (M_success ts,s) =>
         (case add_constraint l t (Infer_Tapp ts Ttup_num) s of
            (M_success (),s) => infer_shapes l ienv sas ts s
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀t sa l ienv s.
     infer_shape l ienv (ListA sa) t s =
     case fresh_uvar s of
       (M_success t1,s) =>
         (case add_constraint l t (Infer_Tapp [t1] Tlist_num) s of
            (M_success (),s) => infer_shape l ienv sa t1 s
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧ (∀l ienv s. infer_shapes l ienv [] [] s = (M_success (),s)) ∧
  (∀ts t sas sa l ienv s.
     infer_shapes l ienv (sa::sas) (t::ts) s =
     case infer_shape l ienv sa t s of
       (M_success (),s) => infer_shapes l ienv sas ts s
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀v24 v23 l ienv s. infer_shapes l ienv [] (v23::v24) s = (M_failure (l.loc,«Shape assertion arity mismatch»),s)) ∧
  ∀v20 v19 l ienv s. infer_shapes l ienv (v19::v20) [] s = (M_failure (l.loc,«Shape assertion arity mismatch»),s) -/
theorem infer_shape_expand :
    (∀ t l ienv s, infer_shape l ienv AnyA t s = (M_success (), s)) ∧ (∀ ty t l ienv s, infer_shape l ienv (PrimA
      ty) t s = add_constraint l t (Infer_Tapp [] (t_num_of ty)) s) ∧ (∀ t l ienv cn s, infer_shape l ienv
      (ConsA cn) t s = (match infer_p l ienv (Pcon (some cn) (REPLICATE (ienv_con_arity ienv cn) Pany)) s with
      | (M_success (y, z), s) => add_constraint l t y s
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ t sas l ienv s, infer_shape l ienv (TupleA sas) t s = (match
        n_fresh_uvar (LENGTH sas) s with
      | (M_success ts, s) => (match add_constraint l t (Infer_Tapp ts Ttup_num) s with
        | (M_success (), s) => infer_shapes l ienv sas ts s
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ t sa l ienv s, infer_shape l ienv (ListA sa) t s = (match
        fresh_uvar s with
      | (M_success t1, s) => (match add_constraint l t (Infer_Tapp [t1] Tlist_num) s with
        | (M_success (), s) => infer_shape l ienv sa t1 s
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ l ienv s, infer_shapes l ienv [] [] s = (M_success (),
      s)) ∧ (∀ ts t sas sa l ienv s, infer_shapes l ienv (sa :: sas) (t :: ts) s = (match infer_shape l ienv
        sa t s with
      | (M_success (), s) => infer_shapes l ienv sas ts s
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ v24 v23 l ienv s, infer_shapes l ienv [] (v23 :: v24) s
      = (M_failure (l.loc, (mlstring.mlit "Shape assertion arity mismatch")), s)) ∧
      (∀ v20 v19 l ienv s, infer_shapes l ienv (v19 :: v20) [] s = (M_failure (l.loc, (mlstring.mlit "Shape assertion arity mismatch")),
      s)) := by
  repeat' apply And.intro
  all_goals intros
  all_goals first | rfl | simp only [infer_shape, infer_shapes, Bind.bind, st_ex_bind, st_ex_ignore_bind, st_ex_return, LENGTH, failwith]
  all_goals repeat' first | rfl | (split <;> simp_all only)

/- HOL4: open_ienv path ienv = SOME opened ⇒
  nsOpen path ienv.inf_v = SOME opened.inf_v ∧
  nsOpen path ienv.inf_c = SOME opened.inf_c ∧
  nsOpen path ienv.inf_t = SOME opened.inf_t -/
theorem open_ienv_success_components :
    ∀ path ienv opened, open_ienv path ienv = some opened → nsOpen path ienv.inf_v = some opened.inf_v ∧
      nsOpen path ienv.inf_c = some opened.inf_c ∧ nsOpen path ienv.inf_t = some opened.inf_t := by
  intro path ienv opened h
  cases hv : nsOpen path ienv.inf_v <;> cases hc : nsOpen path ienv.inf_c <;>
    cases ht : nsOpen path ienv.inf_t <;> simp_all [open_ienv]
  cases h; exact ⟨rfl,rfl,rfl⟩

/- HOL4: infer_open l path ienv st = (M_success opened,st') ⇔
  open_ienv path ienv = SOME opened ∧ st' = st -/
theorem infer_open_success {σ : Type} :
    ∀ l path ienv (st : σ) opened st', infer_open l path ienv st = (M_success opened, st') ↔
      open_ienv path ienv = some opened ∧ st' = st := by
  intro l path ienv st opened st'
  cases h : open_ienv path ienv <;> simp [infer_open, h, st_ex_return, failwith, eq_comm]

/- HOL4: open_ienv path ienv = NONE ⇒
  infer_open l path ienv st =
    (M_failure
       (l.loc,concat [«Undefined module: »; mod_path_to_string path]),st) -/
theorem infer_open_missing {σ : Type} :
    ∀ path ienv l (st : σ), open_ienv path ienv = none → infer_open l path ienv st = (M_failure (l.loc, concat
      [(mlstring.mlit "Undefined module: "), mod_path_to_string path]), st) := by
  intro path ienv l st h
  simp [infer_open, h, failwith]

/- HOL4: (∀p locs ienv e x.
     infer_d ienv (Dlet locs p e) x =
     case init_state x of
       (M_success (),s) =>
         (case get_next_uvar s of
            (M_success n,s) =>
              (case infer_e <|loc := SOME locs; err := ienv.inf_t|> ienv e s of
                 (M_success t1,s) =>
                   (case infer_p <|loc := SOME locs; err := ienv.inf_t|> ienv p s of
                      (M_success (y,z),s) =>
                        (case find_dup (MAP FST z) of
                           NONE =>
                             (case add_constraint <|loc := SOME locs; err := ienv.inf_t|> t1 y s of
                                (M_success (),s) =>
                                  (case apply_subst_list (MAP SND z) s of
                                     (M_success ts,s) =>
                                       (case generalise_list n 0 FEMPTY ts of
                                          (y,z',q) =>
                                            if y = 0 ∨ is_value e then
                                              (M_success
                                                 <|inf_v := alist_to_ns (ZIP (MAP FST z,MAP (λt. (y,t)) q));
                                                   inf_c := nsEmpty; inf_t := nsEmpty|>,s)
                                            else (M_failure (SOME locs,«Value restriction violated»),s))
                                   | (M_failure x,s) => (M_failure x,s))
                              | (M_failure x,s) => (M_failure x,s))
                         | SOME n =>
                           (M_failure
                              (SOME locs,concat [«Duplicate variable »; n; « in the left-hand side of a definition»]),s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀locs ienv funs s.
     infer_d ienv (Dletrec locs funs) s =
     case find_dup (MAP FST funs) of
       NONE =>
         (case init_state s of
            (M_success (),s) =>
              (case get_next_uvar s of
                 (M_success next,s) =>
                   (case n_fresh_uvar (LENGTH funs) s of
                      (M_success uvars,s) =>
                        (case
                           infer_funs <|loc := SOME locs; err := ienv.inf_t|>
                             (ienv with
                              inf_v := nsAppend (alist_to_ns (MAP2 (λ(f,x,e) uvar. (f,0,uvar)) funs uvars)) ienv.inf_v)
                             funs s
                         of
                           (M_success funs_ts,s) =>
                             (case add_constraints <|loc := SOME locs; err := ienv.inf_t|> uvars funs_ts s of
                                (M_success (),s) =>
                                  (case apply_subst_list uvars s of
                                     (M_success ts,s) =>
                                       (case generalise_list next 0 FEMPTY ts of
                                          (y,z,q) =>
                                            (M_success
                                               <|inf_v := alist_to_ns (MAP2 (λ(f,x,e) t. (f,y,t)) funs q);
                                                 inf_c := nsEmpty; inf_t := nsEmpty|>,s))
                                   | (M_failure x,s) => (M_failure x,s))
                              | (M_failure x,s) => (M_failure x,s))
                         | (M_failure x,s) => (M_failure x,s))
                    | (M_failure x,s) => (M_failure x,s))
               | (M_failure x,s) => (M_failure x,s))
          | (M_failure x,s) => (M_failure x,s))
     | SOME n =>
       (M_failure (SOME locs,concat [«Duplicate function name »; n; « a mutually recursive function definition»]),s)) ∧
  (∀tdefs locs ienv x.
     infer_d ienv (Dtype locs tdefs) x =
     case n_fresh_id (LENGTH tdefs) x of
       (M_success tids,s) =>
         (case
            check_type_definition <|loc := SOME locs; err := ienv.inf_t|>
              (nsAppend (alist_to_ns (MAP2 (λ(tvs,tn,ctors) i. (tn,tvs,Tapp (MAP Tvar tvs) i)) tdefs tids)) ienv.inf_t)
              tdefs s
          of
            (M_success y,s) =>
              (M_success
                 <|inf_v := nsEmpty;
                   inf_c :=
                     build_ctor_tenv
                       (nsAppend (alist_to_ns (MAP2 (λ(tvs,tn,ctors) i. (tn,tvs,Tapp (MAP Tvar tvs) i)) tdefs tids))
                          ienv.inf_t) tdefs tids;
                   inf_t := alist_to_ns (MAP2 (λ(tvs,tn,ctors) i. (tn,tvs,Tapp (MAP Tvar tvs) i)) tdefs tids)|>,s)
          | (M_failure x,s) => (M_failure x,s))
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀tvs tn t locs ienv s.
     infer_d ienv (Dtabbrev locs tvs tn t) s =
     case find_dup tvs of
       NONE =>
         (case type_name_check_sub <|loc := SOME locs; err := ienv.inf_t|> ienv.inf_t tvs t s of
            (M_success t',s) => (M_success <|inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsSing tn (tvs,t')|>,s)
          | (M_failure (x,INL r'),s) => (M_failure (x,r'),s)
          | (M_failure (x,INR tv),s) =>
            (M_failure (x,concat [«Unbound type variable »; tv; « in type abbreviation »; tn]),s))
     | SOME n =>
       (M_failure (SOME locs,concat [«Duplicate type variable bindings for »; n; « in type abbreviation »; tn]),s)) ∧
  (∀ts locs ienv cn s.
     infer_d ienv (Dexn locs cn ts) s =
     case type_name_check_sub_list <|loc := SOME locs; err := ienv.inf_t|> ienv.inf_t [] ts s of
       (M_success ts',s) => (M_success <|inf_v := nsEmpty; inf_c := nsSing cn ([],ts',Texn_num); inf_t := nsEmpty|>,s)
     | (M_failure (x,INL r'),s) => (M_failure (x,r'),s)
     | (M_failure (x,INR tv),s) =>
       (M_failure
          (x,
           concat
             [«Type variable »; tv; « found in declaration of exception »; cn;
              «. Type variables are not allowed in exception declarations.»]),s)) ∧
  (∀path locs ienv x. infer_d ienv (Dopen locs path) x = infer_open <|loc := SOME locs; err := ienv.inf_t|> path ienv x) ∧
  (∀n ienv x. infer_d ienv (Denv n) x = (M_failure (NONE,«Env declaration (Denv) is not supported.»),x)) ∧
  (∀mn ienv ds x.
     infer_d ienv (Dmod mn ds) x =
     case infer_ds ienv ds x of
       (M_success ienv',s) => (M_success (lift_ienv mn ienv'),s)
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀lds ienv ds x.
     infer_d ienv (Dlocal lds ds) x =
     case infer_ds ienv lds x of
       (M_success ienv',s) => infer_ds (extend_dec_ienv ienv' ienv) ds s
     | (M_failure x,s) => (M_failure x,s)) ∧
  (∀ienv x. infer_ds ienv [] x = (M_success <|inf_v := nsEmpty; inf_c := nsEmpty; inf_t := nsEmpty|>,x)) ∧
  ∀ienv ds d x.
    infer_ds ienv (d::ds) x =
    case infer_d ienv d x of
      (M_success ienv'',s) =>
        (case infer_ds (extend_dec_ienv ienv'' ienv) ds s of
           (M_success ienv'³',s) => (M_success (extend_dec_ienv ienv'³' ienv''),s)
         | (M_failure x,s) => (M_failure x,s))
    | (M_failure x,s) => (M_failure x,s) -/
theorem infer_d_expand :
    (∀ p locs ienv e x, infer_d ienv (Dlet locs p e) x = (match init_state x with
      | (M_success (), s) => (match get_next_uvar s with
        | (M_success n, s) => (match infer_e { loc := some locs, err := ienv.inf_t } ienv e s with
          | (M_success t1, s) => (match infer_p { loc := some locs, err := ienv.inf_t } ienv p s with
            | (M_success (y, z), s) => (match find_dup (MAP Prod.fst z) with
              | none => (match add_constraint { loc := some locs, err := ienv.inf_t } t1 y s with
                | (M_success (), s) => (match apply_subst_list (MAP Prod.snd z) s with
                  | (M_success ts, s) => (match generalise_list n 0 FEMPTY ts with
                    | (y, z', q) => if y = 0 ∨ is_value e then (M_success { inf_v := alist_to_ns (ZIP (MAP Prod.fst z, MAP (fun t => (y, t)) q)), inf_c := nsEmpty, inf_t := nsEmpty },
                      s) else (M_failure (some locs, (mlstring.mlit "Value restriction violated")), s))
                  | (M_failure x, s) => (M_failure x, s))
                | (M_failure x, s) => (M_failure x, s))
              | some n => (M_failure (some locs, concat [(mlstring.mlit "Duplicate variable "), n, (mlstring.mlit
                " in the left-hand side of a definition")]), s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ locs ienv funs s, infer_d ienv (Dletrec locs funs) s =
      (match find_dup (MAP Prod.fst funs) with
      | none => (match init_state s with
        | (M_success (), s) => (match get_next_uvar s with
          | (M_success next, s) => (match n_fresh_uvar (LENGTH funs) s with
            | (M_success uvars, s) => (match infer_funs { loc := some locs, err := ienv.inf_t } { ienv with inf_v := nsAppend (alist_to_ns (MAP2 (fun (f, x, e) uvar => (f, 0, uvar)) funs uvars)) ienv.inf_v }
                funs s with
              | (M_success funs_ts, s) => (match add_constraints { loc := some locs, err := ienv.inf_t } uvars
                  funs_ts s with
                | (M_success (), s) => (match apply_subst_list uvars s with
                  | (M_success ts, s) => (match generalise_list next 0 FEMPTY ts with
                    | (y, z, q) => (M_success { inf_v := alist_to_ns (MAP2 (fun (f, x, e) t => (f, y, t)) funs q), inf_c := nsEmpty, inf_t := nsEmpty },
                      s))
                  | (M_failure x, s) => (M_failure x, s))
                | (M_failure x, s) => (M_failure x, s))
              | (M_failure x, s) => (M_failure x, s))
            | (M_failure x, s) => (M_failure x, s))
          | (M_failure x, s) => (M_failure x, s))
        | (M_failure x, s) => (M_failure x, s))
      | some n => (M_failure (some locs, concat [(mlstring.mlit "Duplicate function name "), n, (mlstring.mlit
        " a mutually recursive function definition")]), s))) ∧ (∀ tdefs locs ienv x, infer_d ienv (Dtype locs
      tdefs) x = (match n_fresh_id (LENGTH tdefs) x with
      | (M_success tids, s) => (match check_type_definition { loc := some locs, err := ienv.inf_t } (nsAppend
          (alist_to_ns (MAP2 (fun (tvs, tn, ctors) i => (tn, tvs, Tapp (MAP Tvar tvs) i)) tdefs tids)) ienv.inf_t)
          tdefs s with
        | (M_success y, s) => (M_success { inf_v := nsEmpty, inf_c := build_ctor_tenv (nsAppend (alist_to_ns (MAP2 (fun (tvs, tn, ctors) i => (tn, tvs, Tapp (MAP Tvar tvs) i)) tdefs tids)) ienv.inf_t) tdefs tids, inf_t := alist_to_ns (MAP2 (fun (tvs, tn, ctors) i => (tn, tvs, Tapp (MAP Tvar tvs) i)) tdefs tids) },
          s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ tvs tn t locs ienv s, infer_d ienv (Dtabbrev locs tvs tn
      t) s = (match find_dup tvs with
      | none => (match type_name_check_sub { loc := some locs, err := ienv.inf_t } ienv.inf_t tvs t s with
        | (M_success t', s) => (M_success { inf_v := nsEmpty, inf_c := nsEmpty, inf_t := nsSing tn (tvs, t') },
          s)
        | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
        | (M_failure (x, Sum.inr tv), s) => (M_failure (x, concat [(mlstring.mlit "Unbound type variable "),
          tv, (mlstring.mlit " in type abbreviation "), tn]), s))
      | some n => (M_failure (some locs, concat [(mlstring.mlit "Duplicate type variable bindings for "), n,
        (mlstring.mlit " in type abbreviation "), tn]), s))) ∧ (∀ ts locs ienv cn s, infer_d ienv (Dexn locs
      cn ts) s = (match type_name_check_sub_list { loc := some locs, err := ienv.inf_t } ienv.inf_t [] ts s with
      | (M_success ts', s) => (M_success { inf_v := nsEmpty, inf_c := nsSing cn ([], ts', Texn_num), inf_t := nsEmpty },
        s)
      | (M_failure (x, Sum.inl r'), s) => (M_failure (x, r'), s)
      | (M_failure (x, Sum.inr tv), s) => (M_failure (x, concat [(mlstring.mlit "Type variable "), tv, (mlstring.mlit
        " found in declaration of exception "), cn, (mlstring.mlit ". Type variables are not allowed in exception declarations.")]),
        s))) ∧ (∀ path locs ienv x, infer_d ienv (Dopen locs path) x = infer_open { loc := some locs, err := ienv.inf_t }
      path ienv x) ∧ (∀ n ienv x, infer_d ienv (Denv n) x = (M_failure (none, (mlstring.mlit "Env declaration (Denv) is not supported.")),
      x)) ∧ (∀ mn ienv ds x, infer_d ienv (Dmod mn ds) x = (match infer_ds ienv ds x with
      | (M_success ienv', s) => (M_success (lift_ienv mn ienv'), s)
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ lds ienv ds x, infer_d ienv (Dlocal lds ds) x = (match
        infer_ds ienv lds x with
      | (M_success ienv', s) => infer_ds (extend_dec_ienv ienv' ienv) ds s
      | (M_failure x, s) => (M_failure x, s))) ∧ (∀ ienv x, infer_ds ienv [] x = (M_success { inf_v := nsEmpty, inf_c := nsEmpty, inf_t := nsEmpty },
      x)) ∧ (∀ ienv ds d x, infer_ds ienv (d :: ds) x = (match infer_d ienv d x with
      | (M_success ienv'', s) => (match infer_ds (extend_dec_ienv ienv'' ienv) ds s with
        | (M_success ienv'3', s) => (M_success (extend_dec_ienv ienv'3' ienv''), s)
        | (M_failure x, s) => (M_failure x, s))
      | (M_failure x, s) => (M_failure x, s))) := by
  have dup {α β σ : Type} (l : loc_err_info) (f : α → β) (xs : List α) (s : σ) :
      check_dups l f xs s = (match find_dup xs with
        | none => (M_success (), s)
        | some x => (M_failure (l.loc, f x), s)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : x ∈ xs <;> simp [check_dups,find_dup,h,ih] <;> rfl
  set_option maxHeartbeats 3000000 in
  repeat' apply And.intro
  all_goals intros
  all_goals simp only [infer_d,infer_ds, Bind.bind, Pure.pure, st_ex_bind, st_ex_return,
    LENGTH, MAP, type_name_check_subst, type_name_check_subst_list, formatTypeError, guard, failwith,
    functionBindings, dup, List.isEmpty_iff, Tem]
  all_goals symm
  all_goals repeat' first | rfl | (split <;> try simp_all only [if_pos, if_neg, st_ex_return, failwith,
    dup, List.isEmpty_iff])

end infer
