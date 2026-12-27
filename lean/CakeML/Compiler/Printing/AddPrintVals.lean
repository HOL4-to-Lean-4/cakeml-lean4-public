import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Printing.TypeDecToPP

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace addPrintVals
open HOL
open ast (App Apps Atapp Atfun Attup Dlet Ident Lit NoLocs Opapp Pany StrLit ast_t dec exp locs op pat)
open infer (extend_dec_ienv inf_env ns_nub)
open infer_t (Infer_Tapp Infer_Tuvar Infer_Tvar_db add_parens commas infer_t ty_var_name)
open mlint (toString)
open mlstring (concat implode mlstring)
open sptree (insert lookup toSortedAList)
open typeDecToPP (id_to_str pp_of_ast_t pp_prefix)
open typeSystem (Tapp Tfn_num Ttup_num Tvar Tvar_db t)

/- HOL4: (∀mods locs. nsContents (Bind locs mods) = MAP (λ(x,y). (Short x,y)) locs ++ nssContents mods) ∧ nssContents [] = [] ∧
  ∀rest ns mn. nssContents ((mn,ns)::rest) = MAP (λ(x,y). (Long mn x,y)) (nsContents ns) ++ nssContents rest -/
mutual
def nsContents {α β γ : Type} : «namespace».namespace α β γ → List («namespace».id α β × γ)
  | «namespace».Bind locs mods =>
    APPEND (MAP (fun (x, y) => («namespace».Short x, y)) locs) (nssContents mods)
def nssContents {α β γ : Type} : List (α × «namespace».namespace α β γ) → List («namespace».id α β × γ)
  | [] => []
  | (mn, ns) :: rest =>
    APPEND (MAP (fun (x, y) => («namespace».Long mn x, y)) (nsContents ns)) (nssContents rest)
end

structure type_names where
  id_map : spt (List («namespace».id mlstring mlstring))
  pp_fixes : «namespace».namespace mlstring mlstring (Option («namespace».id mlstring mlstring))
  deriving Inhabited

/- HOL4: empty_type_names = <|id_map := LN; pp_fixes := nsEmpty|> -/
def empty_type_names : type_names := { pp_fixes := «namespace».nsEmpty, id_map := LN : type_names }

/- HOL4: ∀nm id id_map.
    add_type_name nm id id_map =
    (let prev = case lookup id id_map of NONE => [] | SOME nms => nms in insert id (nm::prev) id_map) -/
def add_type_name {α : Type} (nm : α) (id : Nat) (id_map : spt (List α)) : spt (List α) :=
  let prev :=
    match lookup id id_map with
    | none => []
    | some nms => nms;
  sptree.insert id (nm :: prev) id_map

/- HOL4: t_info_id (xs,Tapp ts id) = (if ts = MAP Tvar xs then SOME id else NONE) ∧ t_info_id (v,Tvar v4) = NONE ∧
  t_info_id (v,Tvar_db v5) = NONE -/
def t_info_id : List mlstring × t → Option Nat
  | (xs, Tapp ts id) => if ts = MAP Tvar xs then some id else none
  | (v, Tvar v4) => none
  | (v, Tvar_db v5) => none

/- HOL4: ∀ienv tn.
    update_type_names ienv tn =
    (let
       new = MAP (λ(x,y). (x,t_info_id y)) (nsContents ienv.inf_t)
     in
       tn with
       id_map :=
         FOLDR (λ(nm,opt_id) id_map. case opt_id of NONE => id_map | SOME id => add_type_name nm id id_map) tn.id_map
           new) -/
def update_type_names (ienv : inf_env) (tn : type_names) : type_names :=
  let new := MAP (fun (x, y) => (x, t_info_id y)) (nsContents (inf_env.inf_t ienv));
  { tn with
    id_map :=
      FOLDR
        (fun (nm, opt_id) => fun id_map =>
          match opt_id with
          | none => id_map
          | some id => add_type_name nm id id_map)
        (type_names.id_map tn) new }

/- HOL4: (∀x n f.
     strip_tapp_fun (Infer_Tapp [x; f] n) =
     if n = Tfn_num then (let (ys,t) = strip_tapp_fun f in (x::ys,t)) else ([],Infer_Tapp [x; f] n)) ∧
  (∀v. strip_tapp_fun (Infer_Tvar_db v) = ([],Infer_Tvar_db v)) ∧
  (∀v2. strip_tapp_fun (Infer_Tapp [] v2) = ([],Infer_Tapp [] v2)) ∧
  (∀v8 v2. strip_tapp_fun (Infer_Tapp [v8] v2) = ([],Infer_Tapp [v8] v2)) ∧
  (∀v8 v2 v17 v16 v12. strip_tapp_fun (Infer_Tapp (v8::v12::v16::v17) v2) = ([],Infer_Tapp (v8::v12::v16::v17) v2)) ∧
  ∀v3. strip_tapp_fun (Infer_Tuvar v3) = ([],Infer_Tuvar v3) -/
def strip_tapp_fun : infer_t → List infer_t × infer_t
  | Infer_Tapp [x, f] n =>
    if n = Tfn_num then
      let (ys, t) := strip_tapp_fun f;
      (x :: ys, t)
    else ([], Infer_Tapp [x, f] n)
  | Infer_Tvar_db v => ([], Infer_Tvar_db v)
  | Infer_Tapp [] v2 => ([], Infer_Tapp [] v2)
  | Infer_Tapp [v8] v2 => ([], Infer_Tapp [v8] v2)
  | Infer_Tapp (v8 :: v12 :: v16 :: v17) v2 => ([], Infer_Tapp (v8 :: v12 :: v16 :: v17) v2)
  | Infer_Tuvar v3 => ([], Infer_Tuvar v3)

/- HOL4: ∀ienv id nm.
    tn_current ienv id nm ⇔
    case nsLookup ienv.inf_v (pp_prefix nm) of
      NONE => F
    | SOME (v1,t) =>
      (let
         (params,_0' ) = strip_tapp_fun t
       in
         if NULL params then F
         else case LAST params of Infer_Tvar_db v4 => T | Infer_Tapp v5 id2 => id2 = id | Infer_Tuvar v7 => F) -/
def tn_current (ienv : inf_env) (id : Nat) (nm : «namespace».id mlstring mlstring) : Prop :=
  match «namespace».nsLookup (inf_env.inf_v ienv) (pp_prefix nm) with
  | none => False
  | some v =>
    match v with
    | (_, t) =>
      let (params, _) := strip_tapp_fun t;
      if NULL params then False
      else
        match LAST params with
        | .Infer_Tvar_db _ => True
        | .Infer_Tapp _ id2 => id2 = id
        | .Infer_Tuvar _ => False

/- HOL4: (∀nm x ns. add_to_namespace (Short nm) x ns = nsBind nm x ns) ∧
  ∀mnm id x ns.
    add_to_namespace (Long mnm id) x ns =
    (let
       m = case nsLookupMod ns [mnm] of NONE => nsEmpty | SOME m => m
     in
       nsAppend (nsLift mnm (add_to_namespace id x m)) ns) -/
def add_to_namespace {α β γ : Type} : «namespace».id α β → γ → «namespace».namespace α β γ → «namespace».namespace α β γ
  | «namespace».Short nm, x, ns => «namespace».nsBind nm x ns
  | «namespace».Long mnm id, x, ns =>
    let m :=
      match «namespace».nsLookupMod ns [mnm] with
      | none => «namespace».nsEmpty
      | some m => m;
    «namespace».nsAppend («namespace».nsLift mnm (add_to_namespace id x m)) ns

/- HOL4: (∀e. mk_namespace_aux e [] = e) ∧
  ∀x l id e. mk_namespace_aux e ((id,x)::l) = add_to_namespace id x (mk_namespace_aux e l) -/
def mk_namespace_aux {α β γ : Type} : «namespace».namespace α β γ → List («namespace».id α β × γ) → «namespace».namespace α β γ
  | e, [] => e
  | e, (id, x) :: l => add_to_namespace id x (mk_namespace_aux e l)

/- HOL4: ∀xs. mk_namespace xs = mk_namespace_aux nsEmpty xs -/
def mk_namespace {α β γ : Type} (xs : List («namespace».id α β × γ)) : «namespace».namespace α β γ :=
  mk_namespace_aux «namespace».nsEmpty xs

/- HOL4: FIND_SND = OPTION_MAP SND ∘ INDEX_FIND 0 SND -/
def FIND_SND {α : Type} : List (α × Prop) → Option (α × Prop) := OPTION_MAP Prod.snd ∘ INDEX_FIND 0 Prod.snd

/- HOL4: ∀ienv tn.
    tn_setup_fixes ienv tn =
    (let
       info = MAP (λ(i,ns). MAP (λn. (n,tn_current ienv i n)) ns) (toSortedAList tn.id_map);
       fixes =
         FLAT
           (MAP
              (λns.
                 (let
                    not_ok = MAP FST (FILTER ($¬ ∘ SND) ns)
                  in
                    if NULL not_ok then []
                    else (let fst_ok = OPTION_MAP FST (FIND_SND ns) in MAP (λnm. (nm,fst_ok)) not_ok))) info)
     in
       tn with pp_fixes := mk_namespace fixes) -/
def tn_setup_fixes (ienv : inf_env) (tn : type_names) : type_names :=
  let info := MAP (fun (i, ns) => MAP (fun n => (n, tn_current ienv i n)) ns) (toSortedAList (type_names.id_map tn));
  let fixes :=
    FLAT
      (MAP
        (fun ns =>
          let not_ok := MAP Prod.fst (FILTER ((fun x => ¬x) ∘ Prod.snd) ns);
          if NULL not_ok then []
          else
            let fst_ok := OPTION_MAP Prod.fst (FIND_SND ns);
            MAP (fun nm => (nm, fst_ok)) not_ok)
        info);
  { tn with pp_fixes := mk_namespace fixes }

/- HOL4: ∀ienv. init_type_names ienv = tn_setup_fixes ienv (update_type_names ienv empty_type_names) -/
def init_type_names (ienv : inf_env) : type_names :=
  tn_setup_fixes ienv (update_type_names ienv empty_type_names)

/- HOL4: ∀ienv id. FIND_tn_current ienv id = OPTION_MAP SND ∘ INDEX_FIND 0 (tn_current ienv id) -/
def FIND_tn_current (ienv : inf_env) (id : Nat) : List («namespace».id mlstring mlstring) → Option («namespace».id mlstring mlstring) :=
  OPTION_MAP Prod.snd ∘ INDEX_FIND 0 (tn_current ienv id)

/- HOL4: ∀ienv tn id.
    get_tn_ok ienv tn id =
    do
      ids <- lookup id tn.id_map;
      case (ids,FIND_tn_current ienv id ids) of
        ([],NONE) => NONE
      | (id::v5,NONE) => (case nsLookup tn.pp_fixes id of NONE => NONE | SOME v => SOME id)
      | (v1,SOME current_id) => SOME current_id
    od -/
def get_tn_ok (ienv : inf_env) (tn : type_names) (id : Nat) : Option («namespace».id mlstring mlstring) :=
  OPTION_BIND (lookup id (type_names.id_map tn)) fun ids =>
    match (ids, FIND_tn_current ienv id ids) with
    | (v1, v2) =>
      match v2 with
      | none =>
        (match v1 with
        | [] => none
        | id :: _ =>
          match «namespace».nsLookup (type_names.pp_fixes tn) id with
          | none => none
          | some _ => some id)
      | some current_id => some current_id

/- HOL4: (∀v0 tn ienv.
     inf_t_to_ast_t_mono ienv tn (Infer_Tuvar v0) = SOME (Atapp [] (Long «PrettyPrinter» (Short «default_type»)))) ∧
  (∀v1 tn ienv.
     inf_t_to_ast_t_mono ienv tn (Infer_Tvar_db v1) = SOME (Atapp [] (Long «PrettyPrinter» (Short «default_type»)))) ∧
  (∀ts tn ti ienv.
     inf_t_to_ast_t_mono ienv tn (Infer_Tapp ts ti) =
     do
       ts' <- inf_t_to_ast_t_mono_map ienv tn ts;
       if ti = Tfn_num then
         case ts' of [] => NONE | [t1] => NONE | [t1; t2] => SOME (Atfun t1 t2) | t1::t2::v10::v11 => NONE
       else if ti = Ttup_num then SOME (Attup ts')
       else do nm <- get_tn_ok ienv tn ti; SOME (Atapp ts' nm) od
     od) ∧ (∀tn ienv. inf_t_to_ast_t_mono_map ienv tn [] = SOME []) ∧
  ∀tn tl ienv h.
    inf_t_to_ast_t_mono_map ienv tn (h::tl) =
    case inf_t_to_ast_t_mono ienv tn h of
      NONE => NONE
    | SOME h' => case inf_t_to_ast_t_mono_map ienv tn tl of NONE => NONE | SOME tl' => SOME (h'::tl') -/
mutual
def inf_t_to_ast_t_mono : inf_env → type_names → infer_t → Option ast_t
  | ienv, tn, Infer_Tuvar v0 =>
    some (Atapp [] («namespace».Long (implode (lit "PrettyPrinter")) («namespace».Short (implode (lit "default_type")))))
  | ienv, tn, Infer_Tvar_db v1 =>
    some (Atapp [] («namespace».Long (implode (lit "PrettyPrinter")) («namespace».Short (implode (lit "default_type")))))
  | ienv, tn, Infer_Tapp ts ti =>
    OPTION_BIND (inf_t_to_ast_t_mono_map ienv tn ts) fun ts' =>
      if ti = Tfn_num then
        match ts' with
        | [] => none
        | t1 :: v3 =>
          match v3 with
          | [] => none
          | t2 :: v7 =>
            match v7 with
            | [] => some (Atfun t1 t2)
            | _ :: _ => none
      else if ti = Ttup_num then some (Attup ts') else OPTION_BIND (get_tn_ok ienv tn ti) fun nm => some (Atapp ts' nm)
def inf_t_to_ast_t_mono_map : inf_env → type_names → List infer_t → Option (List ast_t)
  | ienv, tn, [] => some []
  | ienv, tn, h :: tl =>
    match inf_t_to_ast_t_mono ienv tn h with
    | none => none
    | some h' =>
      match inf_t_to_ast_t_mono_map ienv tn tl with
      | none => none
      | some tl' => some (h' :: tl')
end

/- HOL4: ∀tn ti.
    type_con_name tn ti =
    case lookup ti tn.id_map of
      NONE => «undeclared»
    | SOME [] => «undeclared»
    | SOME (v3::v4) => id_to_n (LAST (v3::v4)) -/
def type_con_name (tn : type_names) (ti : Nat) : mlstring :=
  match lookup ti (type_names.id_map tn) with
  | none => implode (lit "undeclared")
  | some v =>
    match v with
    | [] => implode (lit "undeclared")
    | v3 :: v4 => «namespace».id_to_n (LAST (v3 :: v4))

/- HOL4: (∀tn n. inf_type_to_string tn (Infer_Tuvar n) = (concat [« »; toString (&n)],0)) ∧
  (∀tn n. inf_type_to_string tn (Infer_Tvar_db n) = (concat [ty_var_name n],0)) ∧
  (∀ts tn ti.
     inf_type_to_string tn (Infer_Tapp ts ti) =
     if ti = Tfn_num then
       case ts of
         [] => («<bad function type>»,0)
       | [t1] => («<bad function type>»,0)
       | [t1; t2] =>
         (concat [add_parens 2 (inf_type_to_string tn t1); « -> »; add_parens 3 (inf_type_to_string tn t2)],3)
       | t1::t2::v10::v11 => («<bad function type>»,0)
     else if ti = Ttup_num then
       case ts of
         [] => («unit»,0)
       | [t] => inf_type_to_string tn t
       | t::v6::v7 => (concat (commas « * » (MAP (add_parens 1) (inf_type_to_string_list tn ts))),2)
     else
       case ts of
         [] => (type_con_name tn ti,0)
       | [t] => (concat [add_parens 1 (inf_type_to_string tn t); « »; type_con_name tn ti],1)
       | t::v6::v7 =>
         (concat
            ([«(»] ++ commas «,» (MAP (add_parens 5) (inf_type_to_string_list tn ts)) ++ [«) »; type_con_name tn ti]),1)) ∧
  (∀tn. inf_type_to_string_list tn [] = []) ∧
  ∀ts tn t. inf_type_to_string_list tn (t::ts) = inf_type_to_string tn t::inf_type_to_string_list tn ts -/
mutual
def inf_type_to_string : type_names → infer_t → mlstring × Nat
  | tn, Infer_Tuvar n => (concat [implode (lit " "), mlint.toString (int_of_num n)], 0)
  | tn, Infer_Tvar_db n => (concat [ty_var_name n], 0)
  | tn, Infer_Tapp ts ti =>
    if ti = Tfn_num then
      match hm : ts with
      | [] => (implode (lit "<bad function type>"), 0)
      | t1 :: v3 =>
        match hm : v3 with
        | [] => (implode (lit "<bad function type>"), 0)
        | t2 :: v7 =>
          match hm : v7 with
          | [] =>
            (concat
                [add_parens 2 (inf_type_to_string tn t1), implode (lit " -> "), add_parens 3 (inf_type_to_string tn t2)],
              3)
          | _ :: _ => (implode (lit "<bad function type>"), 0)
    else
      if ti = Ttup_num then
        match hm : ts with
        | [] => (implode (lit "unit"), 0)
        | t :: v3 =>
          match hm : v3 with
          | [] => inf_type_to_string tn t
          | _ :: _ => (concat (commas (implode (lit " * ")) (MAP (add_parens 1) (inf_type_to_string_list tn ts))), 2)
      else
        match hm : ts with
        | [] => (type_con_name tn ti, 0)
        | t :: v3 =>
          match hm : v3 with
          | [] => (concat [add_parens 1 (inf_type_to_string tn t), implode (lit " "), type_con_name tn ti], 1)
          | _ :: _ =>
            (concat
                (APPEND
                  (APPEND [implode (lit "(")]
                    (commas (implode (lit ",")) (MAP (add_parens 5) (inf_type_to_string_list tn ts))))
                  [implode (lit ") "), type_con_name tn ti]),
              1)
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
def inf_type_to_string_list : type_names → List infer_t → List (mlstring × Nat)
  | tn, [] => []
  | tn, t :: ts => inf_type_to_string tn t :: inf_type_to_string_list tn ts
  termination_by _ x => sizeOf x
  decreasing_by all_goals hol_decreasing
end

/- HOL4: ∀tn t. inf_t_to_s tn t = FST (inf_type_to_string tn t) -/
def inf_t_to_s (tn : type_names) (t : infer_t) : mlstring := Prod.fst (inf_type_to_string tn t)

/- HOL4: ∀ienv tn nm inf_t.
    print_of_val_opts ienv tn (nm,inf_t) =
    (let
       nm_str = id_to_str nm;
       idl = Lit (StrLit nm_str);
       tstr = Lit (StrLit (inf_t_to_s tn inf_t));
       pp_hidden =
         Dlet NoLocs Pany
           (App Opapp [Var (Short «print_pp»); Apps (Var (Long «PrettyPrinter» (Short «val_hidden_type»))) [idl; tstr]]);
       pp_val =
         case inf_t_to_ast_t_mono ienv tn inf_t of
           NONE => []
         | SOME ast_t =>
           [Dlet NoLocs Pany
              (App Opapp
                 [Var (Short «print_pp»);
                  Apps (Var (Long «PrettyPrinter» (Short «val_eq»))) [idl; pp_of_ast_t tn.pp_fixes ast_t; Var nm; tstr]])]
     in
       (nm_str,pp_val ++ [pp_hidden])) -/
def print_of_val_opts : inf_env → type_names → «namespace».id mlstring mlstring × infer_t → mlstring × List dec
  | ienv, tn, (nm, inf_t) =>
    let nm_str := id_to_str nm;
    let idl := Lit (StrLit nm_str);
    let tstr := Lit (StrLit (inf_t_to_s tn inf_t));
    let pp_hidden :=
      Dlet NoLocs Pany
        (App Opapp
          [Ident («namespace».Short (implode (lit "print_pp"))),
            Apps
              (Ident
                («namespace».Long (implode (lit "PrettyPrinter")) («namespace».Short (implode (lit "val_hidden_type")))))
              [idl, tstr]]);
    let pp_val :=
      match inf_t_to_ast_t_mono ienv tn inf_t with
      | none => []
      | some ast_t =>
        [Dlet NoLocs Pany
            (App Opapp
              [Ident («namespace».Short (implode (lit "print_pp"))),
                Apps
                  (Ident («namespace».Long (implode (lit "PrettyPrinter")) («namespace».Short (implode (lit "val_eq")))))
                  [idl, pp_of_ast_t (type_names.pp_fixes tn) ast_t, Ident nm, tstr]])];
    (nm_str, APPEND pp_val [pp_hidden])

/- HOL4: ∀tn prev_ienv decs_ienv.
    val_prints tn prev_ienv decs_ienv =
    (let
       tn2 = update_type_names decs_ienv tn;
       full_ienv = extend_dec_ienv decs_ienv prev_ienv;
       prints =
         MAP (print_of_val_opts full_ienv tn2) (MAP (λ(x,y). (x,SND y)) (REVERSE (nsContents (ns_nub decs_ienv.inf_v))))
     in
       (prints,tn2)) -/
def val_prints (tn : type_names) (prev_ienv : inf_env) (decs_ienv : inf_env) : List (mlstring × List dec) × type_names :=
  let tn2 := update_type_names decs_ienv tn;
  let full_ienv := extend_dec_ienv decs_ienv prev_ienv;
  let prints :=
    MAP (print_of_val_opts full_ienv tn2)
      (MAP (fun (x, y) => (x, Prod.snd y)) (REVERSE (nsContents (ns_nub (inf_env.inf_v decs_ienv)))));
  (prints, tn2)

end addPrintVals
