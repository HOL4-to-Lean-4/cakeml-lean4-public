/-
  Translation of CakeML `semantics/cmlPtreeConversionScript.sml` (milestone 1).
  Everything of HOL4 theory `cmlPtreeConversion` is in namespace `cmlPtreeConversion`.
  Ancestors: gram tokenUtils ast namespace[qualified].

  The HOL4 option-monad syntax is written out with the constants it stands for (as in the saved
  definitions): `do x <- m; r od` = `OPTION_BIND m (fun x => r)`,
  `do assert b; r od` = `OPTION_IGNORE_BIND (OPTION_GUARD b) r`, `return` = `some`,
  `fail` = `none`, `m1 ++ m2` = `OPTION_CHOICE m1 m2` (left associative), `f ' x` =
  `OPTION_BIND x f`, `lift` = `OPTION_MAP`, `lift2` = `OPTION_MAP2`.
  Parse-tree constructors are written `grammar.Lf` / `grammar.Nd`, the grammar symbol constructor
  `TOK` as `grammar.TOK`. Functions that are polymorphic in HOL4 (in the location type of the
  parse trees, or in the module-name type of the result) are polymorphic here too.
-/
import CakeML.Semantics.Gram
import CakeML.Semantics.TokenUtils
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace cmlPtreeConversion
open HOL tokens mlstring gram tokenUtils ast «namespace»

/- HOL4: Datatype:
  PCstate0 = <| fixities : mlstring |-> num option ;
                ctr_arities : (mlstring, mlstring) id |-> num |> -/
structure PCstate0 where
  fixities : fmap mlstring (Option Nat)
  ctr_arities : fmap («namespace».id mlstring mlstring) Nat

instance : Nonempty PCstate0 := ⟨⟨FEMPTY, FEMPTY⟩⟩

/- HOL4: Type M = ``:PCstate0 list -> ('a # PCstate0 list) option`` -/
abbrev M (α : Type) : Type := List PCstate0 → Option (α × List PCstate0)

/- HOL4: Definition to_locs_def:
  to_locs (location$Locs (POSN r1 c1) (POSN r2 c2)) =
    ast$Locs (&r1,&c1) (&r2,&c2) ∧
  to_locs _ = NoLocs -/
def to_locs : location.locs → ast.locs
  | location.Locs (location.POSN r1 c1) (location.POSN r2 c2) =>
    ast.Locs ((r1 : Int), (c1 : Int)) ((r2 : Int), (c2 : Int))
  | _ => NoLocs

/- HOL4: Definition empty_PCstate0_def:
  empty_PCstate0 = <| fixities := FEMPTY ; ctr_arities := FEMPTY |> -/
def empty_PCstate0 : PCstate0 := { fixities := FEMPTY, ctr_arities := FEMPTY }

/- HOL4: Definition mpushPC_scope_def:
  mpushPC_scope : unit M = λpcs. SOME ((), empty_PCstate0 :: pcs) -/
def mpushPC_scope : M Unit := fun pcs => some ((), empty_PCstate0 :: pcs)

/- HOL4: Definition fixity_lookup_def:
  fixity_lookup nm pcs =
    case pcs of
        [] => NONE
      | pc0 :: rest =>
          case FLOOKUP pc0.fixities nm of
              NONE => fixity_lookup nm rest
            | SOME NONE => NONE
            | SOME r => r -/
def fixity_lookup (nm : mlstring) : List PCstate0 → Option Nat
  | [] => none
  | pc0 :: rest =>
    match FLOOKUP pc0.fixities nm with
    | none => fixity_lookup nm rest
    | some none => none
    | some r => r

/- HOL4: Definition mfixity_lookup_def:
  mfixity_lookup nm : num M =
    λpcs. OPTION_MAP (λr. (r, pcs)) (fixity_lookup nm pcs) -/
def mfixity_lookup (nm : mlstring) : M Nat :=
  fun pcs => OPTION_MAP (fun r => (r, pcs)) (fixity_lookup nm pcs)

/- HOL4: Definition mFUPD_HD_def:
  mFUPD_HD f pcs =
    case pcs of
        [] => NONE
      | h :: t => SOME((), f h :: t) -/
def mFUPD_HD {α : Type} (f : α → α) (pcs : List α) : Option (Unit × List α) :=
  match pcs with
  | [] => none
  | h :: t => some ((), f h :: t)

/- HOL4: Definition msetfix_def:
  msetfix nm fix : unit M =
    mFUPD_HD (λs0. s0 with fixities updated_by (λfm. fm |+ (nm, fix))) -/
def msetfix (nm : mlstring) (fix : Option Nat) : M Unit :=
  mFUPD_HD (fun s0 => { s0 with fixities := (fun fm => FUPDATE fm (nm, fix)) s0.fixities })

/- HOL4: Definition mpop_anonscope_def:
  mpopscope : unit M = λpcs.
    case pcs of
      [] => NONE
    | _ :: t => SOME((), t)
  (the theorem is named mpop_anonscope_def, the constant is mpopscope) -/
def mpopscope : M Unit := fun pcs =>
  match pcs with
  | [] => none
  | _ :: t => some ((), t)

/- HOL4: Definition mpop_namedscope_def:
  mpop_namedscope (s : mlstring) : unit M = λpcs.
    case pcs of
      [] => NONE
    | [_] => NONE
    | curr :: next :: rest => SOME((), next :: rest) -/
def mpop_namedscope (s : mlstring) : M Unit := fun pcs =>
  match pcs with
  | [] => none
  | [_] => none
  | curr :: next :: rest => some ((), next :: rest)

/- HOL4: Overload lift[local] = ``option$OPTION_MAP``  (local; written OPTION_MAP) -/

/- HOL4: Definition ifM_def:
  ifM bM tM eM =
    do
       b <- bM;
       if b then tM else eM
    od -/
def ifM {α : Type} (bM : Option Prop) (tM eM : Option α) : Option α :=
  OPTION_BIND bM (fun b => if b then tM else eM)

/- HOL4: Definition mk_binop_def:
  mk_binop a_op a1 a2 =
    if a_op = Short «::» then Con (SOME (Short «::»)) [a1; a2]
    else App Opapp [App Opapp [Var a_op; a1]; a2] -/
def mk_binop (a_op : «namespace».id modN varN) (a1 a2 : exp) : exp :=
  if a_op = Short (mlit "::") then Con (some (Short (mlit "::"))) [a1, a2]
  else App Opapp [App Opapp [Var a_op, a1], a2]

/- HOL4: Overload "'"[local] = ``λf a. OPTION_BIND a f``;  (local; written OPTION_BIND) -/

/- HOL4: Definition tokcheck_def:
  tokcheck pt tok <=> (destTOK ' (destLf pt) = SOME tok) -/
def tokcheck {α β γ : Type} (pt : grammar.parsetree α β γ) (tok : α) : Prop :=
  OPTION_BIND (destLf pt) destTOK = some tok

/- HOL4: Definition ptree_UQTyop_def:
  ptree_UQTyop (Lf _) = NONE ∧
  ptree_UQTyop (Nd nt args) =
    if FST nt <> mkNT nUQTyOp then NONE
    else
      case args of
          [pt] =>
          do
            lf <- destLf pt;
            tk <- destTOK lf;
            destSymbolT tk ++ destAlphaT tk
          od
        | _ => NONE -/
def ptree_UQTyop {γ : Type} : grammar.parsetree token MMLnonT γ → Option mlstring
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nUQTyOp then none
    else
      match args with
      | [pt] =>
        OPTION_BIND (destLf pt) (fun lf =>
          OPTION_BIND (destTOK lf) (fun tk => OPTION_CHOICE (destSymbolT tk) (destAlphaT tk)))
      | _ => none

/- HOL4: Definition ptree_TyvarN_def:
  ptree_TyvarN (Lf _) = NONE ∧
  ptree_TyvarN (Nd nt args) =
    if FST nt <> mkNT nTyvarN then NONE
    else
      case args of
          [tyv] => destTyvarPT tyv
        | _ => NONE -/
def ptree_TyvarN {γ : Type} : grammar.parsetree token MMLnonT γ → Option mlstring
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nTyvarN then none
    else
      match args with
      | [tyv] => destTyvarPT tyv
      | _ => none

/- HOL4: Definition Long_Short_def:
  Long_Short End (s: mlstring) = Short s ∧
  Long_Short (Mod x xs) s = Long x (Long_Short xs s) -/
def Long_Short : path → mlstring → «namespace».id mlstring mlstring
  | .End, s => Short s
  | .Mod x xs, s => Long x (Long_Short xs s)

/- HOL4: Definition ptree_Tyop_def:
  ptree_Tyop (Lf _) = NONE ∧
  ptree_Tyop (Nd nt args) =
    if FST nt <> mkNT nTyOp then NONE
    else
      case args of
          [pt] =>
          do
            (xs,s) <- destLongidT ' (destTOK ' (destLf pt));
            SOME(Long_Short xs s)
          od ++
          do
            nm <- ptree_UQTyop pt;
            SOME(Short nm)
          od
        | _ => NONE -/
def ptree_Tyop {γ : Type} : grammar.parsetree token MMLnonT γ → Option («namespace».id mlstring mlstring)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nTyOp then none
    else
      match args with
      | [pt] =>
        OPTION_CHOICE
          (OPTION_BIND (OPTION_BIND (OPTION_BIND (destLf pt) destTOK) destLongidT)
            (fun (xs, s) => some (Long_Short xs s)))
          (OPTION_BIND (ptree_UQTyop pt) (fun nm => some (Short nm)))
      | _ => none

/- HOL4: Definition tokcheckl_def:
  tokcheckl pts toks <=>
    case (pts,toks) of
      ([],[]) => T
    | (pt::prest, tok::tokrest) => tokcheck pt tok ∧ tokcheckl prest tokrest
    | _ => F -/
def tokcheckl {α β γ : Type} : List (grammar.parsetree α β γ) → List α → Prop
  | [], [] => True
  | pt :: prest, tok :: tokrest => tokcheck pt tok ∧ tokcheckl prest tokrest
  | _, _ => False

/- HOL4: Definition ptree_linfix_def:
  ptree_linfix topnt opn elnt (pt : mlptree) =
    case pt of
        Lf _ => NONE
      | Nd nt args =>
        if FST nt = mkNT topnt then
          case args of
              [pt] => do e <- elnt pt; SOME [e] od
            | [x; op_pt; pt] => do
                assert(tokcheck op_pt opn);
                front <- ptree_linfix topnt opn elnt x;
                last <- elnt pt;
                SOME(front ++ [last])
              od
            | _ => NONE
        else NONE -/
def ptree_linfix {α : Type} (topnt : MMLnonT) (opn : token) (elnt : mlptree → Option α) :
    mlptree → Option (List α)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 = mkNT topnt then
      match args with
      | [pt] => OPTION_BIND (elnt pt) (fun e => some [e])
      | [x, op_pt, pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck op_pt opn))
          (OPTION_BIND (ptree_linfix topnt opn elnt x) (fun front =>
            OPTION_BIND (elnt pt) (fun last => some (front ++ [last]))))
      | _ => none
    else none

/- HOL4: Definition tuplify_def:
  tuplify [] = NONE ∧
  tuplify [ty] = SOME ty ∧
  tuplify tys = SOME(Attup tys) -/
def tuplify : List ast_t → Option ast_t
  | [] => none
  | [ty] => some ty
  | tys => some (Attup tys)

/- HOL4: Definition ptree_Type_def:
  (ptree_Type nt (Lf _) : ast_t option = NONE) ∧
  (ptree_Type nm (Nd nt args) =
     if FST nt <> mkNT nm then NONE
     else if nm = nType then
       case args of
          [dt] =>
          do
            tys <- ptree_PType dt;
            tuplify tys
          od
        | [dt;arrowt;rt] =>
              do
                assert(tokcheck arrowt ArrowT);
                dtys <- ptree_PType dt;
                dty <- tuplify dtys;
                rty <- ptree_Type nType rt;
                SOME(Atfun dty rty)
              od
            | _ => NONE
     else if nm = nDType then
       case args of
           [pt] => ptree_Type nTbase pt
         | [dt; opn] => do
                          dty <- ptree_Type nDType dt;
                          opname <- ptree_Tyop opn;
                          SOME(Atapp [dty] opname)
                        od
         | _ => NONE
     else if nm = nTbase then
       case args of
           [pt] =>
                OPTION_MAP Atvar (destTyvarPT pt) ++
                OPTION_MAP (Atapp []) (ptree_Tyop pt)
         | [lpart; t; rpart] =>
              do
                assert(tokcheck lpart LparT ∧ tokcheck rpart RparT);
                ptree_Type nType t
              od
         | [lpart; tl; rpart; opn] =>
           do
              assert(tokcheck lpart LparT ∧ tokcheck rpart RparT);
              tylist <- ptree_Typelist2 tl;
              opname <- ptree_Tyop opn;
              SOME(Atapp tylist opname)
           od
         | _ => NONE
     else NONE) ∧
  (ptree_Typelist2 ptree : ast_t list option =
     case ptree of
       Lf _ => NONE
     | Nd nt args =>
       if FST nt <> mkNT nTypeList2 then NONE
       else
         case args of
           | [dt; commat; tl'] =>
             do
               assert(tokcheck commat CommaT);
               ty <- ptree_Type nType dt;
               tylist <- ptree_TypeList1 tl';
               SOME(ty::tylist)
             od
           | _ => NONE) ∧
  (ptree_TypeList1 ptree : ast_t list option =
    case ptree of
        Lf _ => NONE
      | Nd nt args =>
        if FST nt <> mkNT nTypeList1 then NONE
        else
          case args of
              [dt] =>
              do
                ty <- ptree_Type nType dt;
                SOME([ty])
              od
            | [dt; commat; tl] =>
              do
                assert(tokcheck commat CommaT);
                ty <- ptree_Type nType dt;
                tl <- ptree_TypeList1 tl;
                SOME(ty::tl)
              od
            | _ => NONE) ∧
  (ptree_PType ptree : ast_t list option =
     case ptree of
         Lf _ => NONE
       | Nd nt args =>
         if FST nt <> mkNT nPType then NONE
         else
           case args of
               [dty_pt] =>
               do
                 dty <- ptree_Type nDType dty_pt;
                 SOME [dty]
               od
             | [dty_pt; st; pty_pt] =>
               do
                 assert (tokcheck st StarT);
                 dty <- ptree_Type nDType dty_pt;
                 ptys <- ptree_PType pty_pt;
                 SOME(dty::ptys)
               od
             | _ => NONE) -/
mutual
def ptree_Type {γ : Type} : MMLnonT → grammar.parsetree token MMLnonT γ → Option ast_t
  | _, grammar.Lf _ => none
  | nm, grammar.Nd nt args =>
    if nt.1 ≠ mkNT nm then none
    else if nm = nType then
      match args with
      | [dt] => OPTION_BIND (ptree_PType dt) (fun tys => tuplify tys)
      | [dt, arrowt, rt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck arrowt ArrowT))
          (OPTION_BIND (ptree_PType dt) (fun dtys =>
            OPTION_BIND (tuplify dtys) (fun dty =>
              OPTION_BIND (ptree_Type nType rt) (fun rty => some (Atfun dty rty)))))
      | _ => none
    else if nm = nDType then
      match args with
      | [pt] => ptree_Type nTbase pt
      | [dt, opn] =>
        OPTION_BIND (ptree_Type nDType dt) (fun dty =>
          OPTION_BIND (ptree_Tyop opn) (fun opname => some (Atapp [dty] opname)))
      | _ => none
    else if nm = nTbase then
      match args with
      | [pt] => OPTION_CHOICE (OPTION_MAP Atvar (destTyvarPT pt)) (OPTION_MAP (Atapp []) (ptree_Tyop pt))
      | [lpart, t, rpart] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck lpart LparT ∧ tokcheck rpart RparT))
          (ptree_Type nType t)
      | [lpart, tl, rpart, opn] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck lpart LparT ∧ tokcheck rpart RparT))
          (OPTION_BIND (ptree_Typelist2 tl) (fun tylist =>
            OPTION_BIND (ptree_Tyop opn) (fun opname => some (Atapp tylist opname))))
      | _ => none
    else none

def ptree_Typelist2 {γ : Type} : grammar.parsetree token MMLnonT γ → Option (List ast_t)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nTypeList2 then none
    else
      match args with
      | [dt, commat, tl'] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck commat CommaT))
          (OPTION_BIND (ptree_Type nType dt) (fun ty =>
            OPTION_BIND (ptree_TypeList1 tl') (fun tylist => some (ty :: tylist))))
      | _ => none

def ptree_TypeList1 {γ : Type} : grammar.parsetree token MMLnonT γ → Option (List ast_t)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nTypeList1 then none
    else
      match args with
      | [dt] => OPTION_BIND (ptree_Type nType dt) (fun ty => some [ty])
      | [dt, commat, tl] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck commat CommaT))
          (OPTION_BIND (ptree_Type nType dt) (fun ty =>
            OPTION_BIND (ptree_TypeList1 tl) (fun tl => some (ty :: tl))))
      | _ => none

def ptree_PType {γ : Type} : grammar.parsetree token MMLnonT γ → Option (List ast_t)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nPType then none
    else
      match args with
      | [dty_pt] => OPTION_BIND (ptree_Type nDType dty_pt) (fun dty => some [dty])
      | [dty_pt, st, pty_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck st StarT))
          (OPTION_BIND (ptree_Type nDType dty_pt) (fun dty =>
            OPTION_BIND (ptree_PType pty_pt) (fun ptys => some (dty :: ptys))))
      | _ => none
end

/- HOL4: Definition ptree_TypeName_def:
  ptree_TypeName ptree : (tvarN list # typeN) option =
    case ptree of
      Lf _ => NONE
    | Nd nt args =>
      if FST nt = mkNT nTypeName then
        case args of
          [opt] => do opn <- ptree_UQTyop opt ; SOME([], opn) od
        | [sym; opt] => do tyvn <- destTyvarPT sym ;
                           opn <- ptree_UQTyop opt ;
                           return ([tyvn], opn)
                        od
        | [lp; tyvl; rp; opt] =>
          do
            assert (tokcheck lp LparT ∧ tokcheck rp RparT);
            tyvnms <- ptree_linfix nTyVarList CommaT ptree_TyvarN tyvl;
            opn <- ptree_UQTyop opt;
            return(tyvnms, opn)
          od
        | _ => NONE
      else NONE -/
def ptree_TypeName (ptree : mlptree) : Option (List tvarN × typeN) :=
  match ptree with
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 = mkNT nTypeName then
      match args with
      | [opt] => OPTION_BIND (ptree_UQTyop opt) (fun opn => some ([], opn))
      | [sym, opt] =>
        OPTION_BIND (destTyvarPT sym) (fun tyvn =>
          OPTION_BIND (ptree_UQTyop opt) (fun opn => some ([tyvn], opn)))
      | [lp, tyvl, rp, opt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck lp LparT ∧ tokcheck rp RparT))
          (OPTION_BIND (ptree_linfix nTyVarList CommaT ptree_TyvarN tyvl) (fun tyvnms =>
            OPTION_BIND (ptree_UQTyop opt) (fun opn => some (tyvnms, opn))))
      | _ => none
    else none

/- HOL4: Definition ptree_UQConstructorName_def:
  ptree_UQConstructorName (Lf _) = NONE ∧
  ptree_UQConstructorName (Nd nm args) =
    if FST nm <> mkNT nUQConstructorName then NONE
    else
      case args of
          [pt] => destAlphaT ' (destTOK ' (destLf pt))
        | _ => NONE -/
def ptree_UQConstructorName {γ : Type} : grammar.parsetree token MMLnonT γ → Option mlstring
  | grammar.Lf _ => none
  | grammar.Nd nm args =>
    if nm.1 ≠ mkNT nUQConstructorName then none
    else
      match args with
      | [pt] => OPTION_BIND (OPTION_BIND (destLf pt) destTOK) destAlphaT
      | _ => none

/- HOL4: Definition ptree_ConstructorName_def:
  ptree_ConstructorName ast =
    case ast of
        Lf _ => NONE
      | Nd nt args =>
        if FST nt <> mkNT nConstructorName then NONE
        else
          case args of
              [pt] =>
              do
                s <- ptree_UQConstructorName pt;
                SOME (Short s)
              od ++
              do
                (xs,s) <- destLongidT ' (destTOK ' (destLf pt));
                SOME (Long_Short xs s)
              od
            | _ => NONE -/
def ptree_ConstructorName {γ : Type} (ast : grammar.parsetree token MMLnonT γ) :
    Option («namespace».id mlstring mlstring) :=
  match ast with
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nConstructorName then none
    else
      match args with
      | [pt] =>
        OPTION_CHOICE
          (OPTION_BIND (ptree_UQConstructorName pt) (fun s => some (Short s)))
          (OPTION_BIND (OPTION_BIND (OPTION_BIND (destLf pt) destTOK) destLongidT)
            (fun (xs, s) => some (Long_Short xs s)))
      | _ => none

/- HOL4: Definition detuplify_def:
  detuplify (Attup args) = args ∧
  detuplify ty = [ty] -/
def detuplify : ast_t → List ast_t
  | Attup args => args
  | ty => [ty]

/- HOL4: Theorem detuplify_pmatch:
  ∀ty.
    detuplify ty =
    pmatch ty of
      Attup args => args
    | ty => [ty]
  (PMATCH is written as a Lean match: first matching row.) -/
theorem detuplify_pmatch :
    ∀ (ty : ast_t), detuplify ty = (match ty with | Attup args => args | ty => [ty]) := by
  intro ty
  cases ty <;> rfl

/- HOL4: Definition ptree_PTbase_def:
  ptree_PTbase ast =
    case ast of
        Lf _ => fail
      | Nd nt args =>
        if FST nt = mkNT nPTbase then
          case args of
              [pt] =>
                OPTION_MAP Atvar (destTyvarPT pt) ++
                OPTION_MAP (Atapp []) (ptree_Tyop pt)
            | [lpart; t; rpart] =>
              do
                assert(tokcheck lpart LparT ∧ tokcheck rpart RparT);
                ptree_Type nType t
              od
            | _ => fail
        else fail -/
def ptree_PTbase {γ : Type} (ast : grammar.parsetree token MMLnonT γ) : Option ast_t :=
  match ast with
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 = mkNT nPTbase then
      match args with
      | [pt] => OPTION_CHOICE (OPTION_MAP Atvar (destTyvarPT pt)) (OPTION_MAP (Atapp []) (ptree_Tyop pt))
      | [lpart, t, rpart] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck lpart LparT ∧ tokcheck rpart RparT))
          (ptree_Type nType t)
      | _ => none
    else none

/- HOL4: Definition ptree_TbaseList_def:
  ptree_TbaseList ast =
    case ast of
        Lf _ => fail
      | Nd nt args =>
        if FST nt = mkNT nTbaseList then
          case args of
              [] => return []
            | [ptb_pt;rest_pt] => do
                b <- ptree_PTbase ptb_pt ;
                rest <- ptree_TbaseList rest_pt ;
                return (b::rest)
              od
            | _ => fail
        else fail -/
def ptree_TbaseList {γ : Type} : grammar.parsetree token MMLnonT γ → Option (List ast_t)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 = mkNT nTbaseList then
      match args with
      | [] => some []
      | [ptb_pt, rest_pt] =>
        OPTION_BIND (ptree_PTbase ptb_pt) (fun b =>
          OPTION_BIND (ptree_TbaseList rest_pt) (fun rest => some (b :: rest)))
      | _ => none
    else none

/- HOL4: Definition ptree_Dconstructor_def:
  ptree_Dconstructor ast =
    case ast of
        Lf x => NONE
      | Nd nt args =>
        if FST nt = mkNT nDconstructor then
          case args of
              [] => NONE
            | t::ts =>
              do
                 cname <- ptree_UQConstructorName t;
                 types <- case ts of
                               [blist] =>
                               do
                                 args <- ptree_TbaseList blist ;
                                 return args
                               od
                             | _ => NONE;
                 SOME(cname, types)
              od
        else NONE -/
def ptree_Dconstructor {γ : Type} (ast : grammar.parsetree token MMLnonT γ) :
    Option (conN × List ast_t) :=
  match ast with
  | grammar.Lf x => none
  | grammar.Nd nt args =>
    if nt.1 = mkNT nDconstructor then
      match args with
      | [] => none
      | t :: ts =>
        OPTION_BIND (ptree_UQConstructorName t) (fun cname =>
          OPTION_BIND
            (match ts with
             | [blist] => OPTION_BIND (ptree_TbaseList blist) (fun args => some args)
             | _ => none)
            (fun types => some (cname, types)))
    else none

/- HOL4: Definition ptree_DtypeDecl_def:
  ptree_DtypeDecl (pt : mlptree) =
    case pt of
        Lf _ => NONE
      | Nd nt args =>
        if FST nt = mkNT nDtypeDecl then
          case args of
              [tynm_pt; eqt; dtc_pt] => do
                assert(tokcheck eqt EqualsT);
                tynm <- ptree_TypeName tynm_pt;
                dtc <- ptree_linfix nDtypeCons BarT ptree_Dconstructor dtc_pt;
                SOME(FST tynm,SND tynm,dtc)
              od
            | _ => NONE
        else NONE -/
def ptree_DtypeDecl (pt : mlptree) : Option (List tvarN × typeN × List (conN × List ast_t)) :=
  match pt with
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 = mkNT nDtypeDecl then
      match args with
      | [tynm_pt, eqt, dtc_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eqt EqualsT))
          (OPTION_BIND (ptree_TypeName tynm_pt) (fun tynm =>
            OPTION_BIND (ptree_linfix nDtypeCons BarT ptree_Dconstructor dtc_pt) (fun dtc =>
              some (tynm.1, tynm.2, dtc))))
      | _ => none
    else none

/- HOL4: Definition ptree_TypeDec_def:
  ptree_TypeDec ptree : type_def option =
    case ptree of
      Lf _ => NONE
    | Nd nt args =>
      if FST nt = mkNT nTypeDec then
        case args of
            [datatype_pt; pt] => do
              assert(tokcheck datatype_pt DatatypeT);
              ptree_linfix nDtypeDecls AndT ptree_DtypeDecl pt
            od
          | _ => NONE
      else NONE -/
def ptree_TypeDec (ptree : mlptree) : Option type_def :=
  match ptree with
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 = mkNT nTypeDec then
      match args with
      | [datatype_pt, pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck datatype_pt DatatypeT))
          (ptree_linfix nDtypeDecls AndT ptree_DtypeDecl pt)
      | _ => none
    else none

/- HOL4: Definition ptree_TypeAbbrevDec_def:
  ptree_TypeAbbrevDec ptree : dec option =
    case ptree of
      Lf _ => NONE
    | Nd nt args =>
      if FST nt = mkNT nTypeAbbrevDec then
        case args of
          [typetok; tynm ; eqtok ; typ_pt] => do
            assert(tokcheck typetok TypeT ∧ tokcheck eqtok EqualsT) ;
            (vars, nm) <- ptree_TypeName tynm;
            typ <- ptree_Type nType typ_pt;
            SOME(Dtabbrev (to_locs (SND nt)) vars nm typ)
          od
        | _ => NONE
      else NONE -/
def ptree_TypeAbbrevDec (ptree : mlptree) : Option dec :=
  match ptree with
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 = mkNT nTypeAbbrevDec then
      match args with
      | [typetok, tynm, eqtok, typ_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck typetok TypeT ∧ tokcheck eqtok EqualsT))
          (OPTION_BIND (ptree_TypeName tynm) (fun (vars, nm) =>
            OPTION_BIND (ptree_Type nType typ_pt) (fun typ =>
              some (Dtabbrev (to_locs nt.2) vars nm typ))))
      | _ => none
    else none

/- HOL4: Definition singleSymP_def:
  singleSymP P [pt] = do s <- destSymbolT ' (destTOK ' (destLf pt)) ;
                        assert (P s);
                        return (Short s)
                     od ∧
  singleSymP _ _ = NONE -/
def singleSymP {α β γ : Type} (P : mlstring → Prop) :
    List (grammar.parsetree token β γ) → Option («namespace».id α mlstring)
  | [pt] =>
    OPTION_BIND (OPTION_BIND (OPTION_BIND (destLf pt) destTOK) destSymbolT) (fun s =>
      OPTION_IGNORE_BIND (OPTION_GUARD (P s)) (some (Short s)))
  | _ => none

/- HOL4: Definition ptree_Op_def:
  ptree_Op (Lf _) = NONE ∧
  ptree_Op (Nd nt subs) =
    if FST nt = mkNT nMultOps then
      if tokcheckl subs [StarT] then SOME (Short «*»)
      else if tokcheckl subs [AlphaT «mod»] then SOME (Short «mod»)
      else if tokcheckl subs [AlphaT «div»] then SOME (Short «div»)
      else singleSymP (validMultSym ∘ explode) subs
    else if FST nt = mkNT nAddOps then singleSymP (validAddSym ∘ explode) subs
    else if FST nt = mkNT nListOps then singleSymP (validListSym ∘ explode) subs
    else if FST nt = mkNT nRelOps then
      singleSymP (validRelSym ∘ explode) subs ++
      do assert(tokcheckl subs [EqualsT]); return(Short «=») od
    else if FST nt = mkNT nCompOps then
      if tokcheckl subs [SymbolT «:=»] then SOME (Short «:=»)
      else if tokcheckl subs [AlphaT «o»] then SOME (Short «o»)
      else NONE
    else NONE -/
def ptree_Op {α γ : Type} : grammar.parsetree token MMLnonT γ → Option («namespace».id α mlstring)
  | grammar.Lf _ => none
  | grammar.Nd nt subs =>
    if nt.1 = mkNT nMultOps then
      if tokcheckl subs [StarT] then some (Short (mlit "*"))
      else if tokcheckl subs [AlphaT (mlit "mod")] then some (Short (mlit "mod"))
      else if tokcheckl subs [AlphaT (mlit "div")] then some (Short (mlit "div"))
      else singleSymP (validMultSym ∘ explode) subs
    else if nt.1 = mkNT nAddOps then singleSymP (validAddSym ∘ explode) subs
    else if nt.1 = mkNT nListOps then singleSymP (validListSym ∘ explode) subs
    else if nt.1 = mkNT nRelOps then
      OPTION_CHOICE (singleSymP (validRelSym ∘ explode) subs)
        (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl subs [EqualsT])) (some (Short (mlit "="))))
    else if nt.1 = mkNT nCompOps then
      if tokcheckl subs [SymbolT (mlit ":=")] then some (Short (mlit ":="))
      else if tokcheckl subs [AlphaT (mlit "o")] then some (Short (mlit "o"))
      else none
    else none

/- HOL4: Definition ptree_V_def:
  ptree_V (Lf _) = NONE ∧
  ptree_V (Nd nt subs) =
       do
         assert (FST nt = mkNT nV) ;
         case subs of
            [pt] => do t <- destTOK ' (destLf pt) ;
                       destAlphaT t ++ destSymbolT t
                    od
          | _ => NONE
       od -/
def ptree_V {γ : Type} : grammar.parsetree token MMLnonT γ → Option mlstring
  | grammar.Lf _ => none
  | grammar.Nd nt subs =>
    OPTION_IGNORE_BIND (OPTION_GUARD (nt.1 = mkNT nV))
      (match subs with
       | [pt] =>
         OPTION_BIND (OPTION_BIND (destLf pt) destTOK) (fun t =>
           OPTION_CHOICE (destAlphaT t) (destSymbolT t))
       | _ => none)

/- HOL4: Definition ptree_FQV_def:
  ptree_FQV (Lf _) = NONE ∧
  ptree_FQV (Nd nt args) =
    if FST nt <> mkNT nFQV then NONE
    else
      case args of
          [pt] => OPTION_MAP Short (ptree_V pt) ++
                  do
                    (xs,s) <- destLongidT ' (destTOK ' (destLf pt));
                    SOME(Long_Short xs s)
                  od
        | _ => NONE -/
def ptree_FQV {γ : Type} : grammar.parsetree token MMLnonT γ → Option («namespace».id mlstring mlstring)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nFQV then none
    else
      match args with
      | [pt] =>
        OPTION_CHOICE (OPTION_MAP Short (ptree_V pt))
          (OPTION_BIND (OPTION_BIND (OPTION_BIND (destLf pt) destTOK) destLongidT)
            (fun (xs, s) => some (Long_Short xs s)))
      | _ => none

/- HOL4: Definition isSymbolicConstructor_def:
  isSymbolicConstructor s =
    return (s = "::") -/
def isSymbolicConstructor (s : string) : Option Prop := some (s = HOL.lit "::")

/- HOL4: Definition isConstructor_def:
  isConstructor s =
    do
      ifM (isSymbolicConstructor s)
        (return T)
        (return (case oHD s of NONE => F | SOME c => isAlpha c ∧ isUpper c))
    od -/
def isConstructor (s : string) : Option Prop :=
  ifM (isSymbolicConstructor s) (some True)
    (some (match oHD s with
           | none => False
           | some c => isAlpha c ∧ isUpper c))

/- HOL4: Definition EtoPat_def:
  (EtoPat (Con x args) = if NULL args then SOME (Pcon x []) else NONE) ∧
  (EtoPat (Var (Short n)) = SOME (Pvar n)) ∧
  (EtoPat (Var (Long str n)) = SOME (Pcon (SOME (Long str n)) [])) ∧
  (EtoPat _ = NONE) -/
def EtoPat : exp → Option pat
  | Con x args => if NULL args then some (Pcon x []) else none
  | Ident (Short n) => some (Pvar n)
  | Ident (Long str n) => some (Pcon (some (Long str n)) [])
  | _ => none

/- HOL4: Definition ptree_OpID_def:
  ptree_OpID (Lf _) = NONE ∧
  ptree_OpID (Nd nt subs) =
    if FST nt ≠ mkNT nOpID then NONE
    else
      case subs of
          [Lf (TK tk, _)] =>
          do
              s <- destAlphaT tk ;
              ifM (isConstructor (explode s))
                  (return (Con (SOME (Short s)) []))
                  (return (Var (Short s)))
          od ++
          do
              s <- destSymbolT tk ;
              ifM (isSymbolicConstructor (explode s))
                  (return (Con (SOME (Short s)) []))
                  (return (Var (Short s)))
          od ++
          do
              (path,s) <- destLongidT tk ;
              ifM (isConstructor (explode s))
                  (return (Con (SOME (Long_Short path s)) []))
                  (return (Var (Long_Short path s)))
          od ++
          (if tk = StarT then
             ifM (isSymbolicConstructor "*")
                 (return (Con (SOME (Short «*»)) []))
                 (return (Var (Short «*»)))
           else if tk = EqualsT then return (Var (Short «=»))
           else NONE)
        | _ => NONE -/
def ptree_OpID {γ : Type} : grammar.parsetree token MMLnonT γ → Option exp
  | grammar.Lf _ => none
  | grammar.Nd nt subs =>
    if nt.1 ≠ mkNT nOpID then none
    else
      match subs with
      | [grammar.Lf (grammar.TOK tk, _)] =>
        OPTION_CHOICE
          (OPTION_CHOICE
            (OPTION_CHOICE
              (OPTION_BIND (destAlphaT tk) (fun s =>
                ifM (isConstructor (explode s)) (some (Con (some (Short s)) [])) (some (Var (Short s)))))
              (OPTION_BIND (destSymbolT tk) (fun s =>
                ifM (isSymbolicConstructor (explode s)) (some (Con (some (Short s)) []))
                  (some (Var (Short s))))))
            (OPTION_BIND (destLongidT tk) (fun (path, s) =>
              ifM (isConstructor (explode s)) (some (Con (some (Long_Short path s)) []))
                (some (Var (Long_Short path s))))))
          (if tk = StarT then
             ifM (isSymbolicConstructor (HOL.lit "*")) (some (Con (some (Short (mlit "*"))) []))
               (some (Var (Short (mlit "*"))))
           else if tk = EqualsT then some (Var (Short (mlit "=")))
           else none)
      | _ => none

/- HOL4: Definition Papply_def:
  Papply pat arg =
    case pat of
      Pcon cn args => Pcon cn (args ++ [arg])
    | _ => pat -/
def Papply (pat : pat) (arg : ast.pat) : ast.pat :=
  match pat with
  | Pcon cn args => Pcon cn (args ++ [arg])
  | _ => pat

/- HOL4: val maybe_handleRef_def = PmatchHeuristics.with_classic_heuristic Define ‘
  maybe_handleRef (Pcon (SOME (Short «Ref»)) [pat]) = Pref pat ∧
  maybe_handleRef p = p’
  Lean: a string literal cannot be a pattern, so the first clause tests the name. -/
def maybe_handleRef : pat → pat
  | Pcon (some (Short s)) [pat] => if s = mlit "Ref" then Pref pat else Pcon (some (Short s)) [pat]
  | p => p

/- HOL4: Definition ptree_Pattern_def[nocompute]:
  (ptree_Pattern nt (Lf _) = NONE) ∧
  (ptree_Pattern nt (Nd nm args) =
    if mkNT nt <> FST nm then NONE
    else if FST nm = mkNT nPbase then
      case args of
          [vic] =>
          ptree_Pattern nPtuple vic ++
          do
             cname <- ptree_ConstructorName vic;
             SOME(Pcon (SOME cname) [])
          od ++
          do vname <- ptree_V vic; SOME(Pvar vname) od ++
          do
            lf <- destLf vic;
            t <- destTOK lf;
            (do i <- destIntT t ; return (Plit (IntLit i)) od ++
             do s <- destStringT t ; return (Plit (StrLit s)) od ++
             do c <- destCharT t ; return (Plit (Char c)) od)
          od ++
          do assert(tokcheck vic UnderbarT) ; return Pany od
        | [lb; rb] =>
          if tokcheckl args [LbrackT; RbrackT] then
            SOME(Pcon (SOME (Short «[]»)) [])
          else if tokcheckl [lb] [OpT] then
            do e <- ptree_OpID rb ; EtoPat e od
          else NONE
        | [lb; plistpt; rb] =>
          do
            assert (tokcheckl [lb;rb] [LbrackT; RbrackT]);
            plist <- ptree_Plist plistpt;
            SOME (FOLDR (λp a. Pcon (SOME (Short «::»)) [p; a])
                        (Pcon (SOME (Short «[]»)) [])
                        plist)
          od
        | _ => NONE
    else if FST nm = mkNT nPConApp then
      case args of
        [cn] =>
        do
          cname <- ptree_ConstructorName cn ;
          return (Pcon (SOME cname) [])
        od
      | [capp_pt; base_pt] =>
        do
          capp <- ptree_Pattern nPConApp capp_pt ;
          base <- ptree_Pattern nPbase base_pt ;
          return (Papply capp base)
        od
      | _ => fail
    else if FST nm = mkNT nPapp then
      case args of
          [pb] => ptree_Pattern nPbase pb
        | [capp_pt; ppt] =>
          do
            capp <- ptree_Pattern nPConApp capp_pt;
            b <- ptree_Pattern nPbase ppt;
            return (maybe_handleRef (Papply capp b))
          od
        | _ => NONE
    else if FST nm = mkNT nPcons then
      case args of
          [papt] => ptree_Pattern nPapp papt
        | [papt; cons_t; pcons_pt] =>
          do
            assert (tokcheck cons_t (SymbolT «::»));
            pa <- ptree_Pattern nPapp papt;
            patt <- ptree_Pattern nPcons pcons_pt;
            SOME(Pcon (SOME (Short «::»)) [pa; patt])
          od
        | _ => NONE
    else if FST nm = mkNT nPas then
      case args of
          [papt] => ptree_Pattern nPcons papt
        | [vt; as_t; papt] =>
          do
            assert (tokcheck as_t AsT);
            pa <- ptree_Pattern nPcons papt;
            vtt <- ptree_V vt;
            SOME(Pas pa vtt)
          od
        | _ => fail
    else if FST nm = mkNT nPattern then
      case args of
          [pas] => ptree_Pattern nPas pas
        | [pas_pt; colon_t; type_pt] =>
          do
            assert (tokcheck colon_t ColonT);
            pc <- ptree_Pattern nPas pas_pt;
            ty <- ptree_Type nType type_pt;
            return (Ptannot pc ty)
          od
        | _ => fail
    else if FST nm = mkNT nPtuple then
      case args of
          [lp; rp] => do assert (tokcheckl [lp;rp] [LparT; RparT]);
                         return (Pcon NONE [])
                      od
        | [lp; pl_pt; rp] =>
          do
            assert (tokcheckl [lp;rp] [LparT; RparT]);
            pl <- ptree_Plist pl_pt;
            case pl of
                [] => NONE
              | [p] => SOME p
              | _ => SOME (Pcon NONE pl)
          od
        | _ => NONE
    else NONE) ∧

  (ptree_Plist (Lf _) = NONE) ∧
  (ptree_Plist (Nd nm args) =
     if FST nm <> mkNT nPatternList then NONE
     else
       case args of
           [p_pt] =>
           do
             p <- ptree_Pattern nPattern p_pt;
             SOME [p]
           od
         | [p; ct; pl] =>
           do
             assert (tokcheck ct CommaT);
             hdpat <- ptree_Pattern nPattern p;
             tlpats <- ptree_Plist pl;
             SOME(hdpat::tlpats)
           od
         | _ => NONE) -/
mutual
def ptree_Pattern {γ : Type} : MMLnonT → grammar.parsetree token MMLnonT γ → Option pat
  | _, grammar.Lf _ => none
  | nt, grammar.Nd nm args =>
    if mkNT nt ≠ nm.1 then none
    else if nm.1 = mkNT nPbase then
      match args with
      | [vic] =>
        OPTION_CHOICE
          (OPTION_CHOICE
            (OPTION_CHOICE
              (OPTION_CHOICE
                (ptree_Pattern nPtuple vic)
                (OPTION_BIND (ptree_ConstructorName vic) (fun cname => some (Pcon (some cname) []))))
              (OPTION_BIND (ptree_V vic) (fun vname => some (Pvar vname))))
            (OPTION_BIND (destLf vic) (fun lf =>
              OPTION_BIND (destTOK lf) (fun t =>
                OPTION_CHOICE
                  (OPTION_CHOICE
                    (OPTION_BIND (destIntT t) (fun i => some (Plit (IntLit i))))
                    (OPTION_BIND (destStringT t) (fun s => some (Plit (StrLit s)))))
                  (OPTION_BIND (destCharT t) (fun c => some (Plit (ast.Char c))))))))
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck vic UnderbarT)) (some Pany))
      | [lb, rb] =>
        if tokcheckl args [LbrackT, RbrackT] then some (Pcon (some (Short (mlit "[]"))) [])
        else if tokcheckl [lb] [OpT] then OPTION_BIND (ptree_OpID rb) (fun e => EtoPat e)
        else none
      | [lb, plistpt, rb] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lb, rb] [LbrackT, RbrackT]))
          (OPTION_BIND (ptree_Plist plistpt) (fun plist =>
            some (FOLDR (fun p a => Pcon (some (Short (mlit "::"))) [p, a])
                        (Pcon (some (Short (mlit "[]"))) [])
                        plist)))
      | _ => none
    else if nm.1 = mkNT nPConApp then
      match args with
      | [cn] => OPTION_BIND (ptree_ConstructorName cn) (fun cname => some (Pcon (some cname) []))
      | [capp_pt, base_pt] =>
        OPTION_BIND (ptree_Pattern nPConApp capp_pt) (fun capp =>
          OPTION_BIND (ptree_Pattern nPbase base_pt) (fun base => some (Papply capp base)))
      | _ => none
    else if nm.1 = mkNT nPapp then
      match args with
      | [pb] => ptree_Pattern nPbase pb
      | [capp_pt, ppt] =>
        OPTION_BIND (ptree_Pattern nPConApp capp_pt) (fun capp =>
          OPTION_BIND (ptree_Pattern nPbase ppt) (fun b => some (maybe_handleRef (Papply capp b))))
      | _ => none
    else if nm.1 = mkNT nPcons then
      match args with
      | [papt] => ptree_Pattern nPapp papt
      | [papt, cons_t, pcons_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck cons_t (SymbolT (mlit "::"))))
          (OPTION_BIND (ptree_Pattern nPapp papt) (fun pa =>
            OPTION_BIND (ptree_Pattern nPcons pcons_pt) (fun patt =>
              some (Pcon (some (Short (mlit "::"))) [pa, patt]))))
      | _ => none
    else if nm.1 = mkNT nPas then
      match args with
      | [papt] => ptree_Pattern nPcons papt
      | [vt, as_t, papt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck as_t AsT))
          (OPTION_BIND (ptree_Pattern nPcons papt) (fun pa =>
            OPTION_BIND (ptree_V vt) (fun vtt => some (Pas pa vtt))))
      | _ => none
    else if nm.1 = mkNT nPattern then
      match args with
      | [pas] => ptree_Pattern nPas pas
      | [pas_pt, colon_t, type_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon_t ColonT))
          (OPTION_BIND (ptree_Pattern nPas pas_pt) (fun pc =>
            OPTION_BIND (ptree_Type nType type_pt) (fun ty => some (Ptannot pc ty))))
      | _ => none
    else if nm.1 = mkNT nPtuple then
      match args with
      | [lp, rp] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp, rp] [LparT, RparT])) (some (Pcon none []))
      | [lp, pl_pt, rp] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp, rp] [LparT, RparT]))
          (OPTION_BIND (ptree_Plist pl_pt) (fun pl =>
            match pl with
            | [] => none
            | [p] => some p
            | _ => some (Pcon none pl)))
      | _ => none
    else none

def ptree_Plist {γ : Type} : grammar.parsetree token MMLnonT γ → Option (List pat)
  | grammar.Lf _ => none
  | grammar.Nd nm args =>
    if nm.1 ≠ mkNT nPatternList then none
    else
      match args with
      | [p_pt] => OPTION_BIND (ptree_Pattern nPattern p_pt) (fun p => some [p])
      | [p, ct, pl] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
          (OPTION_BIND (ptree_Pattern nPattern p) (fun hdpat =>
            OPTION_BIND (ptree_Plist pl) (fun tlpats => some (hdpat :: tlpats))))
      | _ => none
end

/- HOL4: Theorem ptree_Pattern_pevaled[compute] (derived in the source by partially evaluating
  ptree_Pattern_def on `Nd nm args` for nPattern, nPapp, nPcons, nPas, nPbase, nPConApp and
  nPtuple; the derivation is not quoted here). The stored statement (hol4/export), with
  free variables l, nm, args:
  (ptree_Pattern nPattern (Lf l) = NONE ∧
   ptree_Pattern nPattern (Nd nm args) =
   if FST nm ≠ mkNT nPattern then NONE
   else
     case args of
       [] => NONE
     | [pas] => ptree_Pattern nPas pas
     | [pas; colon_t] => NONE
     | [pas; colon_t; type_pt] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon_t ColonT))
         (OPTION_BIND (ptree_Pattern nPas pas) (λpc. OPTION_BIND (ptree_Type nType type_pt) (λty. SOME (Ptannot pc ty))))
     | pas::colon_t::type_pt::v14::v15 => NONE) ∧
  (ptree_Pattern nPapp (Lf l) = NONE ∧
   ptree_Pattern nPapp (Nd nm args) =
   if FST nm ≠ mkNT nPapp then NONE
   else
     case args of
       [] => NONE
     | [pb] => ptree_Pattern nPbase pb
     | [pb; ppt] =>
       OPTION_BIND (ptree_Pattern nPConApp pb)
         (λcapp. OPTION_BIND (ptree_Pattern nPbase ppt) (λb. SOME (maybe_handleRef (Papply capp b))))
     | pb::ppt::v10::v11 => NONE) ∧
  (ptree_Pattern nPcons (Lf l) = NONE ∧
   ptree_Pattern nPcons (Nd nm args) =
   if FST nm ≠ mkNT nPcons then NONE
   else
     case args of
       [] => NONE
     | [papt] => ptree_Pattern nPapp papt
     | [papt; cons_t] => NONE
     | [papt; cons_t; pcons_pt] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck cons_t (SymbolT «::»)))
         (OPTION_BIND (ptree_Pattern nPapp papt)
            (λpa. OPTION_BIND (ptree_Pattern nPcons pcons_pt) (λpatt. SOME (Pcon (SOME (Short «::»)) [pa; patt]))))
     | papt::cons_t::pcons_pt::v14::v15 => NONE) ∧
  (ptree_Pattern nPas (Lf l) = NONE ∧
   ptree_Pattern nPas (Nd nm args) =
   if FST nm ≠ mkNT nPas then NONE
   else
     case args of
       [] => NONE
     | [papt] => ptree_Pattern nPcons papt
     | [papt; as_t] => NONE
     | [papt; as_t; papt'] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck as_t AsT))
         (OPTION_BIND (ptree_Pattern nPcons papt') (λpa. OPTION_BIND (ptree_V papt) (λvtt. SOME (Pas pa vtt))))
     | papt::as_t::papt'::v14::v15 => NONE) ∧
  (ptree_Pattern nPbase (Lf l) = NONE ∧
   ptree_Pattern nPbase (Nd nm args) =
   if FST nm ≠ mkNT nPbase then NONE
   else
     case args of
       [] => NONE
     | [vic] =>
       OPTION_CHOICE
         (OPTION_CHOICE
            (OPTION_CHOICE
               (OPTION_CHOICE (ptree_Pattern nPtuple vic)
                  (OPTION_BIND (ptree_ConstructorName vic) (λcname. SOME (Pcon (SOME cname) []))))
               (OPTION_BIND (ptree_V vic) (λvname. SOME (Pvar vname))))
            (OPTION_BIND (destLf vic)
               (λlf.
                  OPTION_BIND (destTOK lf)
                    (λt.
                       OPTION_CHOICE
                         (OPTION_CHOICE (OPTION_BIND (destIntT t) (λi. SOME (Plit (IntLit i))))
                            (OPTION_BIND (destStringT t) (λs. SOME (Plit (StrLit s)))))
                         (OPTION_BIND (destCharT t) (λc. SOME (Plit (Char c))))))))
         (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck vic UnderbarT)) (SOME Pany))
     | [vic; rb] =>
       if tokcheckl args [LbrackT; RbrackT] then SOME (Pcon (SOME (Short «[]»)) [])
       else if tokcheckl [vic] [OpT] then OPTION_BIND (ptree_OpID rb) (λe. EtoPat e)
       else NONE
     | [vic; rb; rb'] =>
       OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [vic; rb'] [LbrackT; RbrackT]))
         (OPTION_BIND (ptree_Plist rb)
            (λplist. SOME (FOLDR (λp a. Pcon (SOME (Short «::»)) [p; a]) (Pcon (SOME (Short «[]»)) []) plist)))
     | vic::rb::rb'::v14::v15 => NONE) ∧
  (ptree_Pattern nPConApp (Lf l) = NONE ∧
   ptree_Pattern nPConApp (Nd nm args) =
   if FST nm ≠ mkNT nPConApp then NONE
   else
     case args of
       [] => NONE
     | [cn] => OPTION_BIND (ptree_ConstructorName cn) (λcname. SOME (Pcon (SOME cname) []))
     | [cn; base_pt] =>
       OPTION_BIND (ptree_Pattern nPConApp cn)
         (λcapp. OPTION_BIND (ptree_Pattern nPbase base_pt) (λbase. SOME (Papply capp base)))
     | cn::base_pt::v10::v11 => NONE) ∧ ptree_Pattern nPtuple (Lf l) = NONE ∧
  ptree_Pattern nPtuple (Nd nm args) =
  if FST nm ≠ mkNT nPtuple then NONE
  else
    case args of
      [] => NONE
    | [lp] => NONE
    | [lp; rp] => OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp; rp] [LparT; RparT])) (SOME (Pcon NONE []))
    | [lp; rp; rp'] =>
      OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp; rp'] [LparT; RparT]))
        (OPTION_BIND (ptree_Plist rp) (λpl. case pl of [] => NONE | [p] => SOME p | p::v6::v7 => SOME (Pcon NONE pl)))
    | lp::rp::rp'::v17::v18 => NONE -/
set_option maxHeartbeats 4000000 in
theorem ptree_Pattern_pevaled (l : grammar.symbol token MMLnonT × location.locs) (nm : NT × location.locs)
    (args : List (grammar.parsetree token MMLnonT location.locs)) :
    (ptree_Pattern nPattern (grammar.Lf l) = none ∧
      ptree_Pattern nPattern (grammar.Nd nm args) =
        if nm.1 ≠ mkNT nPattern then none
        else
          match args with
          | [] => none
          | [pas] => ptree_Pattern nPas pas
          | [pas, colon_t] => none
          | [pas, colon_t, type_pt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon_t ColonT))
              (OPTION_BIND (ptree_Pattern nPas pas) (fun pc =>
                OPTION_BIND (ptree_Type nType type_pt) (fun ty => some (Ptannot pc ty))))
          | pas :: colon_t :: type_pt :: v14 :: v15 => none) ∧
    (ptree_Pattern nPapp (grammar.Lf l) = none ∧
      ptree_Pattern nPapp (grammar.Nd nm args) =
        if nm.1 ≠ mkNT nPapp then none
        else
          match args with
          | [] => none
          | [pb] => ptree_Pattern nPbase pb
          | [pb, ppt] =>
            OPTION_BIND (ptree_Pattern nPConApp pb) (fun capp =>
              OPTION_BIND (ptree_Pattern nPbase ppt) (fun b => some (maybe_handleRef (Papply capp b))))
          | pb :: ppt :: v10 :: v11 => none) ∧
    (ptree_Pattern nPcons (grammar.Lf l) = none ∧
      ptree_Pattern nPcons (grammar.Nd nm args) =
        if nm.1 ≠ mkNT nPcons then none
        else
          match args with
          | [] => none
          | [papt] => ptree_Pattern nPapp papt
          | [papt, cons_t] => none
          | [papt, cons_t, pcons_pt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck cons_t (SymbolT (mlit "::"))))
              (OPTION_BIND (ptree_Pattern nPapp papt) (fun pa =>
                OPTION_BIND (ptree_Pattern nPcons pcons_pt) (fun patt =>
                  some (Pcon (some (Short (mlit "::"))) [pa, patt]))))
          | papt :: cons_t :: pcons_pt :: v14 :: v15 => none) ∧
    (ptree_Pattern nPas (grammar.Lf l) = none ∧
      ptree_Pattern nPas (grammar.Nd nm args) =
        if nm.1 ≠ mkNT nPas then none
        else
          match args with
          | [] => none
          | [papt] => ptree_Pattern nPcons papt
          | [papt, as_t] => none
          | [papt, as_t, papt'] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck as_t AsT))
              (OPTION_BIND (ptree_Pattern nPcons papt') (fun pa =>
                OPTION_BIND (ptree_V papt) (fun vtt => some (Pas pa vtt))))
          | papt :: as_t :: papt' :: v14 :: v15 => none) ∧
    (ptree_Pattern nPbase (grammar.Lf l) = none ∧
      ptree_Pattern nPbase (grammar.Nd nm args) =
        if nm.1 ≠ mkNT nPbase then none
        else
          match args with
          | [] => none
          | [vic] =>
            OPTION_CHOICE
              (OPTION_CHOICE
                (OPTION_CHOICE
                  (OPTION_CHOICE (ptree_Pattern nPtuple vic)
                    (OPTION_BIND (ptree_ConstructorName vic) (fun cname => some (Pcon (some cname) []))))
                  (OPTION_BIND (ptree_V vic) (fun vname => some (Pvar vname))))
                (OPTION_BIND (destLf vic) (fun lf =>
                  OPTION_BIND (destTOK lf) (fun t =>
                    OPTION_CHOICE
                      (OPTION_CHOICE (OPTION_BIND (destIntT t) (fun i => some (Plit (IntLit i))))
                        (OPTION_BIND (destStringT t) (fun s => some (Plit (StrLit s)))))
                      (OPTION_BIND (destCharT t) (fun c => some (Plit (ast.Char c))))))))
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck vic UnderbarT)) (some Pany))
          | [vic, rb] =>
            if tokcheckl args [LbrackT, RbrackT] then some (Pcon (some (Short (mlit "[]"))) [])
            else if tokcheckl [vic] [OpT] then OPTION_BIND (ptree_OpID rb) (fun e => EtoPat e)
            else none
          | [vic, rb, rb'] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [vic, rb'] [LbrackT, RbrackT]))
              (OPTION_BIND (ptree_Plist rb) (fun plist =>
                some (FOLDR (fun p a => Pcon (some (Short (mlit "::"))) [p, a])
                  (Pcon (some (Short (mlit "[]"))) []) plist)))
          | vic :: rb :: rb' :: v14 :: v15 => none) ∧
    (ptree_Pattern nPConApp (grammar.Lf l) = none ∧
      ptree_Pattern nPConApp (grammar.Nd nm args) =
        if nm.1 ≠ mkNT nPConApp then none
        else
          match args with
          | [] => none
          | [cn] => OPTION_BIND (ptree_ConstructorName cn) (fun cname => some (Pcon (some cname) []))
          | [cn, base_pt] =>
            OPTION_BIND (ptree_Pattern nPConApp cn) (fun capp =>
              OPTION_BIND (ptree_Pattern nPbase base_pt) (fun base => some (Papply capp base)))
          | cn :: base_pt :: v10 :: v11 => none) ∧
    ptree_Pattern nPtuple (grammar.Lf l) = none ∧
    ptree_Pattern nPtuple (grammar.Nd nm args) =
      if nm.1 ≠ mkNT nPtuple then none
      else
        match args with
        | [] => none
        | [lp] => none
        | [lp, rp] => OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp, rp] [LparT, RparT])) (some (Pcon none []))
        | [lp, rp, rp'] =>
          OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp, rp'] [LparT, RparT]))
            (OPTION_BIND (ptree_Plist rp) (fun pl =>
              match pl with
              | [] => none
              | [p] => some p
              | p :: v6 :: v7 => some (Pcon none pl)))
        | lp :: rp :: rp' :: v17 :: v18 => none := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  all_goals (rw [ptree_Pattern.eq_def]; try simp only)
  all_goals (
    split
    · next h => rw [if_pos (fun e => h e.symm)]
    · next h =>
      have h' := (Classical.not_not.mp h).symm
      rw [if_neg (Classical.not_not.mpr h')]
      simp only [h', Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
      try (congr 1; congr 1; funext pl; rcases pl with _ | ⟨p, _ | ⟨q, r⟩⟩ <;> rfl))

/- HOL4: Theorem ptree_Plist_thm[compute] (derived in the source from the last two conjuncts of
  ptree_Pattern_def; the derivation is not quoted here). The stored statement (hol4/export):
  (∀nm args.
     ptree_Plist (Nd nm args) =
     if FST nm ≠ mkNT nPatternList then NONE
     else
       case args of
         [] => NONE
       | [p_pt] => OPTION_BIND (ptree_Pattern nPattern p_pt) (λp. SOME [p])
       | [p_pt; ct] => NONE
       | [p_pt; ct; pl] =>
         OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
           (OPTION_BIND (ptree_Pattern nPattern p_pt)
              (λhdpat. OPTION_BIND (ptree_Plist pl) (λtlpats. SOME (hdpat::tlpats))))
       | p_pt::ct::pl::v14::v15 => NONE) ∧ ∀v1. ptree_Plist (Lf v1) = NONE -/
theorem ptree_Plist_thm {γ : Type} :
    (∀ (nm : NT × γ) (args : List (grammar.parsetree token MMLnonT γ)),
      ptree_Plist (grammar.Nd nm args) =
        if nm.1 ≠ mkNT nPatternList then none
        else
          match args with
          | [] => none
          | [p_pt] => OPTION_BIND (ptree_Pattern nPattern p_pt) (fun p => some [p])
          | [p_pt, ct] => none
          | [p_pt, ct, pl] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
              (OPTION_BIND (ptree_Pattern nPattern p_pt) (fun hdpat =>
                OPTION_BIND (ptree_Plist pl) (fun tlpats => some (hdpat :: tlpats))))
          | p_pt :: ct :: pl :: v14 :: v15 => none) ∧
    ∀ (v1 : grammar.symbol token MMLnonT × γ), ptree_Plist (grammar.Lf v1) = none := by
  constructor
  · intro nm args
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp only [ptree_Plist] <;> rfl
  · intro v1; simp only [ptree_Plist]

/- HOL4: Definition ptree_PbaseList1_def:
  (ptree_PbaseList1 (Lf _) = NONE) ∧
  (ptree_PbaseList1 (Nd nm args) =
     if FST nm <> mkNT nPbaseList1 then NONE
     else
       case args of
           [p_pt] => lift SINGL (ptree_Pattern nPbase p_pt)
         | [p_pt; pl_pt] =>
               lift2 CONS
                     (ptree_Pattern nPbase p_pt)
                     (ptree_PbaseList1 pl_pt)
         | _ => NONE) -/
def ptree_PbaseList1 {γ : Type} : grammar.parsetree token MMLnonT γ → Option (List pat)
  | grammar.Lf _ => none
  | grammar.Nd nm args =>
    if nm.1 ≠ mkNT nPbaseList1 then none
    else
      match args with
      | [p_pt] => OPTION_MAP (fun x => [x]) (ptree_Pattern nPbase p_pt)
      | [p_pt, pl_pt] => OPTION_MAP2 List.cons (ptree_Pattern nPbase p_pt) (ptree_PbaseList1 pl_pt)
      | _ => none

/- HOL4: Definition Eseq_encode_def:
  (Eseq_encode [] = NONE) ∧
  (Eseq_encode [e] = SOME e) ∧
  (Eseq_encode (e::es) =
   do
     body <- Eseq_encode es;
     SOME(Let NONE e body)
   od) -/
def Eseq_encode : List exp → Option exp
  | [] => none
  | [e] => some e
  | e :: es => OPTION_BIND (Eseq_encode es) (fun body => some (Let none e body))

/- HOL4: Definition dest_Conk_def:
  (dest_Conk (Con x y) k v = k x y) /\
  (dest_Conk _ k v = v) -/
def dest_Conk {α : Type} : exp → (Option («namespace».id modN conN) → List exp → α) → α → α
  | Con x y, k, v => k x y
  | _, k, v => v

/- HOL4: Definition destFFIop_def[simp]:
  (destFFIop (FFI s) = SOME s) ∧
  (destFFIop _ = NONE) -/
def destFFIop : op → Option mlstring
  | FFI s => some s
  | _ => none

/- HOL4: Definition strip_loc_expr_def:
 (strip_loc_expr (Lannot e l) =
    case (strip_loc_expr e) of
      (e0, _) => (e0, SOME l)) ∧
 (strip_loc_expr e = (e, NONE)) -/
def strip_loc_expr : exp → exp × Option locs
  | Lannot e l =>
    match strip_loc_expr e with
    | (e0, _) => (e0, some l)
  | e => (e, none)

/- HOL4: Definition merge_locsopt_def:
  merge_locsopt (SOME (Locs l1 _)) (SOME (Locs _ l2)) = SOME (Locs l1 l2) ∧
  merge_locsopt _ _ = NONE -/
def merge_locsopt : Option locs → Option locs → Option locs
  | some (Locs l1 _), some (Locs _ l2) => some (Locs l1 l2)
  | _, _ => none

/- HOL4: Definition optLannot_def:
  optLannot NONE e = e ∧
  optLannot (SOME l) e = Lannot e l -/
def optLannot : Option locs → exp → exp
  | none, e => e
  | some l, e => Lannot e l

/- HOL4: Definition mkAst_App_def:
  mkAst_App a1 a2 =
    let (a10, loc1) = strip_loc_expr a1
    in
      dest_Conk a10
        (λnm_opt args.
          if nm_opt = SOME (Short «Ref») ∧ NULL args then App Opref [a2]
          else
            let (a2', loc2) = strip_loc_expr a2
            in
              optLannot (merge_locsopt loc1 loc2) (Con nm_opt (args ++ [a2'])))
        (case a10 of
           App opn args =>
             (case (destFFIop opn) of
                NONE => App Opapp [a1;a2]
              | SOME s => App opn (args ++ [a2]))
         | _ => App Opapp [a1;a2]) -/
def mkAst_App (a1 a2 : exp) : exp :=
  match strip_loc_expr a1 with
  | (a10, loc1) =>
    dest_Conk a10
      (fun nm_opt args =>
        if nm_opt = some (Short (mlit "Ref")) ∧ NULL args then App Opref [a2]
        else
          match strip_loc_expr a2 with
          | (a2', loc2) => optLannot (merge_locsopt loc1 loc2) (Con nm_opt (args ++ [a2'])))
      (match a10 with
       | App opn args =>
         (match destFFIop opn with
          | none => App Opapp [a1, a2]
          | some s => App opn (args ++ [a2]))
       | _ => App Opapp [a1, a2])

/- HOL4: Definition dePat_def:
  (dePat (Pvar v) b = (v, b)) ∧
  (dePat p b = («», Mat (Var (Short «»)) [(p, b)])) -/
def dePat : pat → exp → varN × exp
  | Pvar v, b => (v, b)
  | p, b => (mlit "", Mat (Var (Short (mlit ""))) [(p, b)])

/- HOL4: Definition mkFun_def:
  mkFun p b = UNCURRY Fun (dePat p b) -/
def mkFun (p : pat) (b : exp) : exp := UNCURRY Fun (dePat p b)

/- HOL4: Definition ptree_Eliteral_def:
  ptree_Eliteral (Lf _) = NONE ∧
  ptree_Eliteral (Nd nt subs) =
    do
      assert (LENGTH subs = 1 ∧ FST nt = mkNT nEliteral);
      lf <- destLf (HD subs);
      t <- destTOK lf;
      (do i <- destIntT t ; return (Lit (IntLit i)) od ++
       do c <- destCharT t ; return (Lit (Char c)) od ++
       do s <- destStringT t ; return (Lit (StrLit s)) od ++
       do n <- destWordT t ; return (Lit (Word64 (n2w n))) od ++
       do s <- destFFIT t ; return (App (FFI s) []) od)
    od
  Lean: `HD` needs a nonempty element type (HD [] is unspecified), hence `[Inhabited γ]`. -/
def ptree_Eliteral {γ : Type} [Inhabited γ] : grammar.parsetree token MMLnonT γ → Option exp
  | grammar.Lf _ => none
  | grammar.Nd nt subs =>
    OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH subs = 1 ∧ nt.1 = mkNT nEliteral))
      (OPTION_BIND (destLf (HD subs)) (fun lf =>
        OPTION_BIND (destTOK lf) (fun t =>
          OPTION_CHOICE
            (OPTION_CHOICE
              (OPTION_CHOICE
                (OPTION_CHOICE
                  (OPTION_BIND (destIntT t) (fun i => some (Lit (IntLit i))))
                  (OPTION_BIND (destCharT t) (fun c => some (Lit (ast.Char c)))))
                (OPTION_BIND (destStringT t) (fun s => some (Lit (StrLit s)))))
              (OPTION_BIND (destWordT t) (fun n => some (Lit (Word64 (n2w n))))))
            (OPTION_BIND (destFFIT t) (fun s => some (App (FFI s) []))))))

/- HOL4: Definition bind_loc_def:
  bind_loc (Lannot e l) l' = Lannot e l /\
  bind_loc e l = Lannot e l -/
def bind_loc : exp → locs → exp
  | Lannot e l, l' => Lannot e l
  | e, l => Lannot e l

/- HOL4: Definition letFromPat_def:
  letFromPat p rhs body =
    case p of
      Pany => Let NONE rhs body
    | Pvar v => Let (SOME v) rhs body
    | _ => Mat rhs [(p,body)] -/
def letFromPat (p : pat) (rhs body : exp) : exp :=
  match p with
  | Pany => Let none rhs body
  | Pvar v => Let (some v) rhs body
  | _ => Mat rhs [(p, body)]

/- HOL4: Definition ptree_StructName_def:
  ptree_StructName (Lf _) = NONE ∧
  ptree_StructName (Nd nm args) =
    if FST nm <> mkNT nStructName then NONE
    else
      case args of
          [pt] => destAlphaT ' (destTOK ' (destLf pt))
        | _ => NONE -/
def ptree_StructName {γ : Type} : grammar.parsetree token MMLnonT γ → Option mlstring
  | grammar.Lf _ => none
  | grammar.Nd nm args =>
    if nm.1 ≠ mkNT nStructName then none
    else
      match args with
      | [pt] => OPTION_BIND (OPTION_BIND (destLf pt) destTOK) destAlphaT
      | _ => none

/- HOL4: Definition path_to_mods_def:
  path_to_mods End = [] ∧
  path_to_mods (Mod mn path) = mn::path_to_mods path -/
def path_to_mods : path → List mlstring
  | .End => []
  | .Mod mn path => mn :: path_to_mods path

/- HOL4: Definition ptree_ModPath_def:
  ptree_ModPath (Lf _) = NONE ∧
  ptree_ModPath (Nd nm args) =
    if FST nm ≠ mkNT nModPath then NONE
    else
      case args of
        [pt] =>
          OPTION_MAP (λmn. [mn]) (ptree_StructName pt) ++
          do
            tk <- destTOK ' (destLf pt);
            (path,mn) <- destLongidT tk;
            return (path_to_mods path ++ [mn])
          od
      | _ => NONE -/
def ptree_ModPath {γ : Type} : grammar.parsetree token MMLnonT γ → Option (List mlstring)
  | grammar.Lf _ => none
  | grammar.Nd nm args =>
    if nm.1 ≠ mkNT nModPath then none
    else
      match args with
      | [pt] =>
        OPTION_CHOICE (OPTION_MAP (fun mn => [mn]) (ptree_StructName pt))
          (OPTION_BIND (OPTION_BIND (destLf pt) destTOK) (fun tk =>
            OPTION_BIND (destLongidT tk) (fun (path, mn) => some (path_to_mods path ++ [mn]))))
      | _ => none

/- HOL4: Datatype:
  let_dec = LetVal pat exp
          | LetFun ((varN # varN # exp) list)
          | LetOpen locs (modN list) -/
inductive let_dec where
  | LetVal : pat → exp → let_dec
  | LetFun : List (varN × varN × exp) → let_dec
  | LetOpen : locs → List modN → let_dec

export let_dec (LetVal LetFun LetOpen)

instance : Inhabited let_dec := ⟨LetFun []⟩

/- HOL4: Definition let_dec_exp_def:
  let_dec_exp (LetVal p rhs) body = letFromPat p rhs body ∧
  let_dec_exp (LetFun funs) body = Letrec funs body ∧
  let_dec_exp (LetOpen locs path) body = Lannot (Open path body) locs -/
def let_dec_exp : let_dec → exp → exp
  | LetVal p rhs, body => letFromPat p rhs body
  | LetFun funs, body => Letrec funs body
  | LetOpen lcs path, body => Lannot (Open path body) lcs

/- HOL4: Definition ptree_Expr_def[nocompute]:
  ptree_Expr ent (Lf _) = NONE ∧
  ptree_Expr ent (Nd (nt,loc) subs) =
  do
  e <- (if mkNT ent = nt then
      if nt = mkNT nEbase then
        case subs of
            [lpart; pt; rpart] =>
              if tokcheck lpart LparT then
                do
                  assert (tokcheck rpart RparT);
                  eseq <- ptree_Eseq pt;
                  Eseq_encode eseq
                od
              else
                do
                  assert(tokcheckl [lpart;rpart][LbrackT; RbrackT]);
                  elist <- ptree_Exprlist nElist1 pt;
                  SOME(FOLDR (λe acc. Con (SOME (Short «::»)) [e; acc])
                             (Con (SOME (Short «[]»)) [])
                         elist)
                od
          | [single] =>
              ptree_Eliteral single ++
              do
                s <- ptree_FQV single;
                SOME (Var s)
              od ++
              do cname <- ptree_ConstructorName single;
                 SOME (Con (SOME cname) [])
              od ++
              ptree_Expr nEtuple single
          | [lp;rp] => if tokcheckl [lp;rp][LparT;RparT] then
                         SOME (Con NONE [])
                       else if tokcheckl [lp;rp] [LbrackT; RbrackT] then
                         SOME (Con (SOME (Short «[]»)) [])
                       else if tokcheck lp OpT then
                         ptree_OpID rp
                       else
                         NONE
          | [lett;letdecs_pt;intok;ept;endt] =>
            do
              assert(tokcheckl [lett; intok; endt] [LetT; InT; EndT]);
              letdecs <- ptree_LetDecs letdecs_pt;
              eseq <- ptree_Eseq ept;
              e <- Eseq_encode eseq;
              SOME (FOLDR let_dec_exp e letdecs)
            od
          | _ => NONE
      else if nt = mkNT nEapp then
        case subs of
            [t1; t2] => do
                          a1 <- ptree_Expr nEapp t1;
                          a2 <- ptree_Expr nEbase t2;
                          SOME(mkAst_App a1 a2)
                        od
          | [t] => ptree_Expr nEbase t
          | _ => NONE
      else if nt = mkNT nEtuple then
        case subs of
            [lpart; el2; rpart] =>
            do
              assert (tokcheckl [lpart; rpart] [LparT; RparT]);
              es <- ptree_Exprlist nElist2 el2;
              SOME(Con NONE es)
            od
          | _ => NONE
      else if nt = mkNT nEmult then
        case subs of
          [t1; opt; t2] => do (* s will be *, /, div, or mod *)
            a1 <- ptree_Expr nEmult t1;
            a_op <- ptree_Op opt;
            a2 <- ptree_Expr nEapp t2;
            return(mk_binop a_op a1 a2)
          od
        | [t] => ptree_Expr nEapp t
        | _ => NONE
      else if nt = mkNT nEadd then
        case subs of
            [t1;opt;t2] => do
              a1 <- ptree_Expr nEadd t1;
              a_op <- ptree_Op opt;
              a2 <- ptree_Expr nEmult t2;
              return (mk_binop a_op a1 a2)
            od
          | [t] => ptree_Expr nEmult t
          | _ => NONE
      else if nt = mkNT nElistop then
        case subs of
            [t1;opt;t2] => do
              a1 <- ptree_Expr nEadd t1;
              a_op <- ptree_Op opt;
              a2 <- ptree_Expr nElistop t2;
              return (mk_binop a_op a1 a2)
            od
          | [t] => ptree_Expr nEadd t
          | _ => NONE
      else if nt = mkNT nErel then
        case subs of
            [t1;opt;t2] => do
              a1 <- ptree_Expr nErel t1;
              a_op <- ptree_Op opt;
              a2 <- ptree_Expr nElistop t2;
              return (mk_binop a_op a1 a2)
            od
          | [t] => ptree_Expr nElistop t
          | _ => NONE
      else if nt = mkNT nEcomp then
        case subs of
            [t1;opt;t2] => do
              a1 <- ptree_Expr nEcomp t1;
              a_op <- ptree_Op opt;
              a2 <- ptree_Expr nErel t2;
              return (mk_binop a_op a1 a2)
            od
          | [t] => ptree_Expr nErel t
          | _ => NONE
      else if nt = mkNT nEbefore then
        case subs of
          [t1;opt;t2] => do
            assert(tokcheck opt (AlphaT «before»));
            a1 <- ptree_Expr nEbefore t1;
            a2 <- ptree_Expr nEcomp t2;
            return (mk_binop (Short «before») a1 a2)
          od
        | [t] => ptree_Expr nEcomp t
        | _ => NONE
      else if nt = mkNT nEtyped then
        case subs of
          [e_pt; colon; ty_pt] => do
            assert(tokcheck colon ColonT);
            e <- ptree_Expr nEbefore e_pt;
            ty <- ptree_Type nType ty_pt;
            return (Tannot e ty)
          od
        | [t] => ptree_Expr nEbefore t
        | _ => NONE
      else if nt = mkNT nElogicAND then
        case subs of
            [t1;andt;t2] => do
              assert(tokcheck andt AndalsoT);
              a1 <- ptree_Expr nElogicAND t1;
              a2 <- ptree_Expr nEtyped t2;
              SOME(Log Andalso a1 a2)
            od
          | [t] => ptree_Expr nEtyped t
          | _ => NONE
      else if nt = mkNT nElogicOR then
        case subs of
            [t1;ort;t2] => do
              assert(tokcheck ort OrelseT);
              a1 <- ptree_Expr nElogicOR t1;
              a2 <- ptree_Expr nElogicAND t2;
              SOME (Log Orelse a1 a2)
            od
          | [t] => ptree_Expr nElogicAND t
          | _ => NONE
      else if nt = mkNT nEhandle then
        case subs of
            [pt] => ptree_Expr nElogicOR pt
          | [e1pt; handlet; ent] =>
            do
              assert(tokcheck handlet HandleT);
              e <- ptree_Expr nElogicOR e1pt;
              pes <- ptree_PEs ent;
              SOME(Handle e pes)
            od
          | _ => NONE
      else if nt = mkNT nE then
        case subs of
          | [t] => ptree_Expr nEhandle t
          | [raiset; ept] =>
            do
              assert(tokcheck raiset RaiseT);
              e <- ptree_Expr nE ept;
              SOME(Raise e)
            od
          | [fnt; pnt; arrowt; ent] =>
            do
              assert (tokcheckl [fnt; arrowt] [FnT; DarrowT]);
              p <- ptree_Pattern nPattern pnt;
              e <- ptree_Expr nE ent;
              SOME(mkFun p e)
            od ++ do
              assert (tokcheckl [fnt; arrowt] [CaseT; OfT]);
              e <- ptree_Expr nE pnt;
              pes <- ptree_PEs ent;
              SOME(Mat e pes)
            od
          | [ift;g;thent;te;elset;ee] => do
              assert(tokcheckl [ift;thent;elset] [IfT; ThenT; ElseT]);
              a1 <- ptree_Expr nE g;
              a2 <- ptree_Expr nE te;
              a3 <- ptree_Expr nE ee;
              SOME(If a1 a2 a3)
            od
          | _ => NONE
      else NONE
    else NONE);
    SOME(bind_loc e (to_locs loc))
  od  ∧
  (ptree_Exprlist nm ast =
     case ast of
         Lf _ => NONE
       | Nd (nt,_) subs =>
         if nt = mkNT nElist1 then
           case subs of
               [sing] => do e <- ptree_Expr nE sing; SOME [e] od
             | [e;ct;el1] =>
               do
                 assert(tokcheck ct CommaT);
                 front <- ptree_Expr nE e;
                 back <- ptree_Exprlist nElist1 el1 ;
                 SOME(front::back)
               od
             | _ => NONE
         else if nt = mkNT nElist2 then
           case subs of
               [e;ct;el1] =>
               do
                 assert(tokcheck ct CommaT);
                 front <- ptree_Expr nE e;
                 back <- ptree_Exprlist nElist1 el1 ;
                 SOME(front::back)
               od
             | _ => NONE
         else NONE) ∧
  ptree_AndFDecls ast =
    (case ast of
        Lf _ => NONE
      | Nd (nt,_) subs =>
        if nt = mkNT nAndFDecls then
          case subs of
              [single] => do fdec <- ptree_FDecl single; SOME ([fdec]) od
            | [fdecspt;andt;fdecpt] =>
              do
                assert(tokcheck andt AndT);
                fdecs <- ptree_AndFDecls fdecspt;
                fdec <- ptree_FDecl fdecpt;
                SOME(fdecs ++ [fdec])
              od
            | _ => NONE
        else NONE) ∧
  (ptree_FDecl ast =
    case ast of
        Lf _ => NONE
      | Nd (nt,_) subs =>
        if nt = mkNT nFDecl then
          case subs of
              [fname_pt; pats_pt; eqt; body_pt] =>
              do
                assert(tokcheck eqt EqualsT);
                fname <- ptree_V fname_pt;
                ps <- ptree_PbaseList1 pats_pt;
                p1 <- oHD ps;
                body0 <- ptree_Expr nE body_pt;
                SOME(fname,dePat p1 (FOLDR mkFun body0 (TL ps)))
              od
          | [fname_pt; pats_pt; colont; typept; eqt; body_pt] =>
              do
                assert(tokcheckl [colont; eqt] [ColonT; EqualsT]);
                fname <- ptree_V fname_pt;
                ps <- ptree_PbaseList1 pats_pt;
                p1 <- oHD ps;
                body0 <- ptree_Expr nE body_pt;
                ty <- ptree_Type nType typept;
                SOME(fname,dePat p1 (FOLDR mkFun (Tannot body0 ty) (TL ps)))
              od
          | _ => NONE
        else NONE) ∧
  (ptree_LetDecs ptree =
    case ptree of
        Lf _ => NONE
      | Nd (nt,_) args =>
        if nt <> mkNT nLetDecs then NONE
        else
          case args of
              [] => SOME []
            | [ld_pt; lds_pt] =>
              if tokcheck ld_pt SemicolonT then ptree_LetDecs lds_pt
              else
                do
                  ld <- ptree_LetDec ld_pt;
                  lds <- ptree_LetDecs lds_pt;
                  SOME (ld::lds)
                od
            | _ => NONE) ∧
  (ptree_LetDec ptree =
    case ptree of
        Lf _ => NONE
      | Nd (nt,locs) args =>
        if nt <> mkNT nLetDec then NONE
        else
          case args of
              [funtok; andfdecls_pt] =>
              do
                assert (tokcheck funtok FunT);
                fds <- ptree_AndFDecls andfdecls_pt;
                SOME (LetFun fds)
              od ++
              do
                assert (tokcheck funtok OpenT);
                path <- ptree_ModPath andfdecls_pt;
                SOME (LetOpen (to_locs locs) path)
              od
            | [valtok; p_pt; eqtok; e_pt] =>
              do
                assert(tokcheckl [valtok;eqtok] [ValT; EqualsT]);
                p <- ptree_Pattern nPattern p_pt;
                e <- ptree_Expr nE e_pt;
                SOME (LetVal p e)
              od
            | _ => NONE) ∧
  (ptree_PEs (Lf _) = NONE : (pat # exp) list option) ∧
  (ptree_PEs (Nd (nt,_) args) =
    if nt <> mkNT nPEs then NONE
    else
      case args of
          [pattern_pt; arrow_pt; pe_pt] =>
          do
            assert(tokcheck arrow_pt DarrowT);
            pat <- ptree_Pattern nPattern pattern_pt;
            (e, pes) <- ptree_PE pe_pt ;
            SOME((pat,e)::pes)
          od
        | _ => NONE) ∧
  (ptree_PE (Lf _) = NONE) ∧
  (ptree_PE (Nd (nt,_) args) =
     if nt <> mkNT nPE then NONE
     else
       case args of
           [eorraise_pt; pesfx_pt] =>
           do
             assert (tokcheck eorraise_pt RaiseT);
             (e, pes) <- ptree_PE pesfx_pt;
             SOME (Raise e, pes)
           od ++
           do
             e <- ptree_Expr nElogicOR eorraise_pt;
             (handlep, pes) <- ptree_PEsfx pesfx_pt;
             SOME (if handlep then (Handle e pes, [])
                   else (e, pes))
           od
         | [fncase_tok; epat_pt; arrowof_tok; last_pt] =>
           do
             assert (tokcheckl [fncase_tok; arrowof_tok] [FnT; DarrowT]);
             pat <- ptree_Pattern nPattern epat_pt;
             e <- ptree_Expr nE last_pt;
             SOME (mkFun pat e, [])
           od ++
           do
             assert (tokcheckl [fncase_tok; arrowof_tok] [CaseT; OfT]);
             e <- ptree_Expr nE epat_pt;
             pes <- ptree_PEs last_pt;
             SOME (Mat e pes, [])
           od
         | [iftok; ge_pt; thentok; then_pt; elsetok; else_pt] =>
           do
             assert (tokcheckl [iftok; thentok; elsetok] [IfT; ThenT; ElseT]);
             ge <- ptree_Expr nE ge_pt;
             te <- ptree_Expr nE then_pt;
             (ee,rest) <- ptree_PE else_pt;
             SOME (If ge te ee, rest)
           od
         | _ => NONE) ∧
  (ptree_PEsfx (Lf _) : (bool # (pat # exp) list) option = NONE) ∧
  (ptree_PEsfx (Nd (nt,_) args) =
     if nt <> mkNT nPEsfx then NONE
     else
       case args of
           [] => SOME (F, [])
         | [handlebar_tok; pes_pt] =>
           do
             assert (tokcheck handlebar_tok HandleT);
             pes <- ptree_PEs pes_pt;
             SOME (T, pes)
           od ++
           do
             assert (tokcheck handlebar_tok BarT);
             pes <- ptree_PEs pes_pt;
             SOME (F, pes)
           od
         | _ => NONE) ∧
  (ptree_Eseq (Lf _) = NONE) ∧
  (ptree_Eseq (Nd (nt,_) args) =
    if nt <> mkNT nEseq then NONE
    else
      case args of
          [single] =>
          do
            e <- ptree_Expr nE single;
            SOME[e]
          od
        | [e_pt; semi; seq_pt] =>
          do
            assert(tokcheck semi SemicolonT);
            e <- ptree_Expr nE e_pt;
            seq <- ptree_Eseq seq_pt;
            SOME(e::seq)
          od
        | _ => NONE) -/
mutual
def ptree_Expr : MMLnonT → mlptree → Option exp
  | ent, grammar.Lf _ => none
  | ent, grammar.Nd (nt, loc) subs =>
    OPTION_BIND
      (if mkNT ent = nt then
        if nt = mkNT nEbase then
          match subs with
          | [lpart, pt, rpart] =>
            if tokcheck lpart LparT then
              OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck rpart RparT))
                (OPTION_BIND (ptree_Eseq pt) (fun eseq => Eseq_encode eseq))
            else
              OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart, rpart] [LbrackT, RbrackT]))
                (OPTION_BIND (ptree_Exprlist nElist1 pt) (fun elist =>
                  some (FOLDR (fun e acc => Con (some (Short (mlit "::"))) [e, acc])
                              (Con (some (Short (mlit "[]"))) [])
                              elist)))
          | [single] =>
            OPTION_CHOICE
              (OPTION_CHOICE
                (OPTION_CHOICE
                  (ptree_Eliteral single)
                  (OPTION_BIND (ptree_FQV single) (fun s => some (Var s))))
                (OPTION_BIND (ptree_ConstructorName single) (fun cname => some (Con (some cname) []))))
              (ptree_Expr nEtuple single)
          | [lp, rp] =>
            if tokcheckl [lp, rp] [LparT, RparT] then some (Con none [])
            else if tokcheckl [lp, rp] [LbrackT, RbrackT] then some (Con (some (Short (mlit "[]"))) [])
            else if tokcheck lp OpT then ptree_OpID rp
            else none
          | [lett, letdecs_pt, intok, ept, endt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lett, intok, endt] [LetT, InT, EndT]))
              (OPTION_BIND (ptree_LetDecs letdecs_pt) (fun letdecs =>
                OPTION_BIND (ptree_Eseq ept) (fun eseq =>
                  OPTION_BIND (Eseq_encode eseq) (fun e => some (FOLDR let_dec_exp e letdecs)))))
          | _ => none
        else if nt = mkNT nEapp then
          match subs with
          | [t1, t2] =>
            OPTION_BIND (ptree_Expr nEapp t1) (fun a1 =>
              OPTION_BIND (ptree_Expr nEbase t2) (fun a2 => some (mkAst_App a1 a2)))
          | [t] => ptree_Expr nEbase t
          | _ => none
        else if nt = mkNT nEtuple then
          match subs with
          | [lpart, el2, rpart] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart, rpart] [LparT, RparT]))
              (OPTION_BIND (ptree_Exprlist nElist2 el2) (fun es => some (Con none es)))
          | _ => none
        else if nt = mkNT nEmult then
          match subs with
          | [t1, opt, t2] =>
            OPTION_BIND (ptree_Expr nEmult t1) (fun a1 =>
              OPTION_BIND (ptree_Op opt) (fun a_op =>
                OPTION_BIND (ptree_Expr nEapp t2) (fun a2 => some (mk_binop a_op a1 a2))))
          | [t] => ptree_Expr nEapp t
          | _ => none
        else if nt = mkNT nEadd then
          match subs with
          | [t1, opt, t2] =>
            OPTION_BIND (ptree_Expr nEadd t1) (fun a1 =>
              OPTION_BIND (ptree_Op opt) (fun a_op =>
                OPTION_BIND (ptree_Expr nEmult t2) (fun a2 => some (mk_binop a_op a1 a2))))
          | [t] => ptree_Expr nEmult t
          | _ => none
        else if nt = mkNT nElistop then
          match subs with
          | [t1, opt, t2] =>
            OPTION_BIND (ptree_Expr nEadd t1) (fun a1 =>
              OPTION_BIND (ptree_Op opt) (fun a_op =>
                OPTION_BIND (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
          | [t] => ptree_Expr nEadd t
          | _ => none
        else if nt = mkNT nErel then
          match subs with
          | [t1, opt, t2] =>
            OPTION_BIND (ptree_Expr nErel t1) (fun a1 =>
              OPTION_BIND (ptree_Op opt) (fun a_op =>
                OPTION_BIND (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
          | [t] => ptree_Expr nElistop t
          | _ => none
        else if nt = mkNT nEcomp then
          match subs with
          | [t1, opt, t2] =>
            OPTION_BIND (ptree_Expr nEcomp t1) (fun a1 =>
              OPTION_BIND (ptree_Op opt) (fun a_op =>
                OPTION_BIND (ptree_Expr nErel t2) (fun a2 => some (mk_binop a_op a1 a2))))
          | [t] => ptree_Expr nErel t
          | _ => none
        else if nt = mkNT nEbefore then
          match subs with
          | [t1, opt, t2] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck opt (AlphaT (mlit "before"))))
              (OPTION_BIND (ptree_Expr nEbefore t1) (fun a1 =>
                OPTION_BIND (ptree_Expr nEcomp t2) (fun a2 =>
                  some (mk_binop (Short (mlit "before")) a1 a2))))
          | [t] => ptree_Expr nEcomp t
          | _ => none
        else if nt = mkNT nEtyped then
          match subs with
          | [e_pt, colon, ty_pt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon ColonT))
              (OPTION_BIND (ptree_Expr nEbefore e_pt) (fun e =>
                OPTION_BIND (ptree_Type nType ty_pt) (fun ty => some (Tannot e ty))))
          | [t] => ptree_Expr nEbefore t
          | _ => none
        else if nt = mkNT nElogicAND then
          match subs with
          | [t1, andt, t2] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndalsoT))
              (OPTION_BIND (ptree_Expr nElogicAND t1) (fun a1 =>
                OPTION_BIND (ptree_Expr nEtyped t2) (fun a2 => some (Log Andalso a1 a2))))
          | [t] => ptree_Expr nEtyped t
          | _ => none
        else if nt = mkNT nElogicOR then
          match subs with
          | [t1, ort, t2] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ort OrelseT))
              (OPTION_BIND (ptree_Expr nElogicOR t1) (fun a1 =>
                OPTION_BIND (ptree_Expr nElogicAND t2) (fun a2 => some (Log Orelse a1 a2))))
          | [t] => ptree_Expr nElogicAND t
          | _ => none
        else if nt = mkNT nEhandle then
          match subs with
          | [pt] => ptree_Expr nElogicOR pt
          | [e1pt, handlet, ent] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlet HandleT))
              (OPTION_BIND (ptree_Expr nElogicOR e1pt) (fun e =>
                OPTION_BIND (ptree_PEs ent) (fun pes => some (Handle e pes))))
          | _ => none
        else if nt = mkNT nE then
          match subs with
          | [t] => ptree_Expr nEhandle t
          | [raiset, ept] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck raiset RaiseT))
              (OPTION_BIND (ptree_Expr nE ept) (fun e => some (Raise e)))
          | [fnt, pnt, arrowt, ent] =>
            OPTION_CHOICE
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fnt, arrowt] [FnT, DarrowT]))
                (OPTION_BIND (ptree_Pattern nPattern pnt) (fun p =>
                  OPTION_BIND (ptree_Expr nE ent) (fun e => some (mkFun p e)))))
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fnt, arrowt] [CaseT, OfT]))
                (OPTION_BIND (ptree_Expr nE pnt) (fun e =>
                  OPTION_BIND (ptree_PEs ent) (fun pes => some (Mat e pes)))))
          | [ift, g, thent, te, elset, ee] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [ift, thent, elset] [IfT, ThenT, ElseT]))
              (OPTION_BIND (ptree_Expr nE g) (fun a1 =>
                OPTION_BIND (ptree_Expr nE te) (fun a2 =>
                  OPTION_BIND (ptree_Expr nE ee) (fun a3 => some (If a1 a2 a3)))))
          | _ => none
        else none
      else none)
      (fun e => some (bind_loc e (to_locs loc)))

def ptree_Exprlist : MMLnonT → mlptree → Option (List exp)
  | nm, grammar.Lf _ => none
  | nm, grammar.Nd (nt, _) subs =>
    if nt = mkNT nElist1 then
      match subs with
      | [sing] => OPTION_BIND (ptree_Expr nE sing) (fun e => some [e])
      | [e, ct, el1] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
          (OPTION_BIND (ptree_Expr nE e) (fun front =>
            OPTION_BIND (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
      | _ => none
    else if nt = mkNT nElist2 then
      match subs with
      | [e, ct, el1] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
          (OPTION_BIND (ptree_Expr nE e) (fun front =>
            OPTION_BIND (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
      | _ => none
    else none

def ptree_AndFDecls : mlptree → Option (List (varN × varN × exp))
  | grammar.Lf _ => none
  | grammar.Nd (nt, _) subs =>
    if nt = mkNT nAndFDecls then
      match subs with
      | [single] => OPTION_BIND (ptree_FDecl single) (fun fdec => some [fdec])
      | [fdecspt, andt, fdecpt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndT))
          (OPTION_BIND (ptree_AndFDecls fdecspt) (fun fdecs =>
            OPTION_BIND (ptree_FDecl fdecpt) (fun fdec => some (fdecs ++ [fdec]))))
      | _ => none
    else none

def ptree_FDecl : mlptree → Option (varN × varN × exp)
  | grammar.Lf _ => none
  | grammar.Nd (nt, _) subs =>
    if nt = mkNT nFDecl then
      match subs with
      | [fname_pt, pats_pt, eqt, body_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eqt EqualsT))
          (OPTION_BIND (ptree_V fname_pt) (fun fname =>
            OPTION_BIND (ptree_PbaseList1 pats_pt) (fun ps =>
              OPTION_BIND (oHD ps) (fun p1 =>
                OPTION_BIND (ptree_Expr nE body_pt) (fun body0 =>
                  some (fname, dePat p1 (FOLDR mkFun body0 (TL ps))))))))
      | [fname_pt, pats_pt, colont, typept, eqt, body_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [colont, eqt] [ColonT, EqualsT]))
          (OPTION_BIND (ptree_V fname_pt) (fun fname =>
            OPTION_BIND (ptree_PbaseList1 pats_pt) (fun ps =>
              OPTION_BIND (oHD ps) (fun p1 =>
                OPTION_BIND (ptree_Expr nE body_pt) (fun body0 =>
                  OPTION_BIND (ptree_Type nType typept) (fun ty =>
                    some (fname, dePat p1 (FOLDR mkFun (Tannot body0 ty) (TL ps)))))))))
      | _ => none
    else none

def ptree_LetDecs : mlptree → Option (List let_dec)
  | grammar.Lf _ => none
  | grammar.Nd (nt, _) args =>
    if nt ≠ mkNT nLetDecs then none
    else
      match args with
      | [] => some []
      | [ld_pt, lds_pt] =>
        if tokcheck ld_pt SemicolonT then ptree_LetDecs lds_pt
        else
          OPTION_BIND (ptree_LetDec ld_pt) (fun ld =>
            OPTION_BIND (ptree_LetDecs lds_pt) (fun lds => some (ld :: lds)))
      | _ => none

def ptree_LetDec : mlptree → Option let_dec
  | grammar.Lf _ => none
  | grammar.Nd (nt, lcs) args =>
    if nt ≠ mkNT nLetDec then none
    else
      match args with
      | [funtok, andfdecls_pt] =>
        OPTION_CHOICE
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok FunT))
            (OPTION_BIND (ptree_AndFDecls andfdecls_pt) (fun fds => some (LetFun fds))))
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok OpenT))
            (OPTION_BIND (ptree_ModPath andfdecls_pt) (fun path => some (LetOpen (to_locs lcs) path))))
      | [valtok, p_pt, eqtok, e_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [valtok, eqtok] [ValT, EqualsT]))
          (OPTION_BIND (ptree_Pattern nPattern p_pt) (fun p =>
            OPTION_BIND (ptree_Expr nE e_pt) (fun e => some (LetVal p e))))
      | _ => none

def ptree_PEs : mlptree → Option (List (pat × exp))
  | grammar.Lf _ => none
  | grammar.Nd (nt, _) args =>
    if nt ≠ mkNT nPEs then none
    else
      match args with
      | [pattern_pt, arrow_pt, pe_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck arrow_pt DarrowT))
          (OPTION_BIND (ptree_Pattern nPattern pattern_pt) (fun pat =>
            OPTION_BIND (ptree_PE pe_pt) (fun (e, pes) => some ((pat, e) :: pes))))
      | _ => none

def ptree_PE : mlptree → Option (exp × List (pat × exp))
  | grammar.Lf _ => none
  | grammar.Nd (nt, _) args =>
    if nt ≠ mkNT nPE then none
    else
      match args with
      | [eorraise_pt, pesfx_pt] =>
        OPTION_CHOICE
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eorraise_pt RaiseT))
            (OPTION_BIND (ptree_PE pesfx_pt) (fun (e, pes) => some (Raise e, pes))))
          (OPTION_BIND (ptree_Expr nElogicOR eorraise_pt) (fun e =>
            OPTION_BIND (ptree_PEsfx pesfx_pt) (fun (handlep, pes) =>
              some (if handlep then (Handle e pes, []) else (e, pes)))))
      | [fncase_tok, epat_pt, arrowof_tok, last_pt] =>
        OPTION_CHOICE
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fncase_tok, arrowof_tok] [FnT, DarrowT]))
            (OPTION_BIND (ptree_Pattern nPattern epat_pt) (fun pat =>
              OPTION_BIND (ptree_Expr nE last_pt) (fun e => some (mkFun pat e, [])))))
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fncase_tok, arrowof_tok] [CaseT, OfT]))
            (OPTION_BIND (ptree_Expr nE epat_pt) (fun e =>
              OPTION_BIND (ptree_PEs last_pt) (fun pes => some (Mat e pes, [])))))
      | [iftok, ge_pt, thentok, then_pt, elsetok, else_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [iftok, thentok, elsetok] [IfT, ThenT, ElseT]))
          (OPTION_BIND (ptree_Expr nE ge_pt) (fun ge =>
            OPTION_BIND (ptree_Expr nE then_pt) (fun te =>
              OPTION_BIND (ptree_PE else_pt) (fun (ee, rest) => some (If ge te ee, rest)))))
      | _ => none

def ptree_PEsfx : mlptree → Option (Prop × List (pat × exp))
  | grammar.Lf _ => none
  | grammar.Nd (nt, _) args =>
    if nt ≠ mkNT nPEsfx then none
    else
      match args with
      | [] => some (False, [])
      | [handlebar_tok, pes_pt] =>
        OPTION_CHOICE
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok HandleT))
            (OPTION_BIND (ptree_PEs pes_pt) (fun pes => some (True, pes))))
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok BarT))
            (OPTION_BIND (ptree_PEs pes_pt) (fun pes => some (False, pes))))
      | _ => none

def ptree_Eseq : mlptree → Option (List exp)
  | grammar.Lf _ => none
  | grammar.Nd (nt, _) args =>
    if nt ≠ mkNT nEseq then none
    else
      match args with
      | [single] => OPTION_BIND (ptree_Expr nE single) (fun e => some [e])
      | [e_pt, semi, seq_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck semi SemicolonT))
          (OPTION_BIND (ptree_Expr nE e_pt) (fun e =>
            OPTION_BIND (ptree_Eseq seq_pt) (fun seq => some (e :: seq))))
      | _ => none
end

/- HOL4: Theorem dumb1[local]:
  COND (p = q) t e = COND (q = p) t e -/
theorem dumb1 {α β : Type} (p q : α) (t e : β) :
    (if p = q then t else e) = (if q = p then t else e) := by
  by_cases h : p = q
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

/- HOL4: Theorem dumb2[local]:
  COND gd t NONE = OPTION_IGNORE_BIND (assert gd) t
  (assert is the option-monad OPTION_GUARD) -/
theorem dumb2 {α : Type} (gd : Prop) (t : Option α) :
    (if gd then t else none) = OPTION_IGNORE_BIND (OPTION_GUARD gd) t := by
  by_cases h : gd <;> simp [h, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND]

theorem Aux.ite_none {α : Type} (gd : Prop) [Decidable gd] (t : Option α) :
    (if gd then t else none) = OPTION_IGNORE_BIND (OPTION_GUARD gd) t := by
  by_cases h : gd <;> simp [h, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND]

theorem Aux.ite_eq_comm {α β : Type} (a b : α) (t e : β) [Decidable (a = b)] [Decidable (b = a)] :
    (if a = b then t else e) = (if b = a then t else e) := by
  by_cases h : a = b
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem Aux.guard_pos {α : Type} (g : Prop) (x : Option α) (h : g) :
    OPTION_IGNORE_BIND (OPTION_GUARD g) x = x := by
  simp [h, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND]

theorem Aux.guard_neg {α : Type} (g : Prop) (x : Option α) (h : ¬ g) :
    OPTION_IGNORE_BIND (OPTION_GUARD g) x = none := by
  simp [h, OPTION_IGNORE_BIND, OPTION_GUARD, OPTION_BIND]

theorem Aux.guard_true {α : Type} (x : Option α) : OPTION_IGNORE_BIND (OPTION_GUARD True) x = x :=
  Aux.guard_pos _ _ trivial

theorem Aux.guard_false {α : Type} (x : Option α) : OPTION_IGNORE_BIND (OPTION_GUARD False) x = none :=
  Aux.guard_neg _ _ id

theorem Aux.guard_congr {α : Type} (g : Prop) (x y : Option α) (h : g → x = y) :
    OPTION_IGNORE_BIND (OPTION_GUARD g) x = OPTION_IGNORE_BIND (OPTION_GUARD g) y := by
  by_cases hg : g
  · rw [h hg]
  · rw [Aux.guard_neg _ _ hg, Aux.guard_neg _ _ hg]

/- HOL4: Theorem ptree_Expr_def'[local] (derived in the source from ptree_Expr_def by rewriting
  once with dumb1, simplifying, and rewriting with dumb2; the derivation is not quoted here).
  The statement is computed and is not in hol4/export (local theorem). Written as
  ptree_Expr_def (quoted above the mutual definition) with the two rewrites applied:
  dumb1 once at the outermost equality condition of each clause (mkNT ent = nt becomes
  nt = mkNT ent, nt = mkNT nElist1 becomes mkNT nElist1 = nt, nt = mkNT nAndFDecls becomes
  mkNT nAndFDecls = nt, nt = mkNT nFDecl becomes mkNT nFDecl = nt), and dumb2 everywhere
  (if g then t else NONE becomes OPTION_IGNORE_BIND (OPTION_GUARD g) t). The exact syntactic
  form after the simplification step may differ; the meaning is that of the defining equations. -/
theorem ptree_Expr_def' :
    (∀ (ent : MMLnonT) (x : grammar.symbol token MMLnonT × location.locs),
      ptree_Expr ent (grammar.Lf x) = none) ∧
    (∀ (ent : MMLnonT) (nt : NT) (loc : location.locs) (subs : List mlptree),
      ptree_Expr ent (grammar.Nd (nt, loc) subs) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT ent))
            (if nt = mkNT nEbase then
              match subs with
              | [lpart, pt, rpart] =>
                if tokcheck lpart LparT then
                  OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck rpart RparT))
                    (OPTION_BIND (ptree_Eseq pt) (fun eseq => Eseq_encode eseq))
                else
                  OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart, rpart] [LbrackT, RbrackT]))
                    (OPTION_BIND (ptree_Exprlist nElist1 pt) (fun elist =>
                      some (FOLDR (fun e acc => Con (some (Short (mlit "::"))) [e, acc])
                                  (Con (some (Short (mlit "[]"))) [])
                                  elist)))
              | [single] =>
                OPTION_CHOICE
                  (OPTION_CHOICE
                    (OPTION_CHOICE
                      (ptree_Eliteral single)
                      (OPTION_BIND (ptree_FQV single) (fun s => some (Var s))))
                    (OPTION_BIND (ptree_ConstructorName single) (fun cname => some (Con (some cname) []))))
                  (ptree_Expr nEtuple single)
              | [lp, rp] =>
                if tokcheckl [lp, rp] [LparT, RparT] then some (Con none [])
                else if tokcheckl [lp, rp] [LbrackT, RbrackT] then some (Con (some (Short (mlit "[]"))) [])
                else OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck lp OpT)) (ptree_OpID rp)
              | [lett, letdecs_pt, intok, ept, endt] =>
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lett, intok, endt] [LetT, InT, EndT]))
                  (OPTION_BIND (ptree_LetDecs letdecs_pt) (fun letdecs =>
                    OPTION_BIND (ptree_Eseq ept) (fun eseq =>
                      OPTION_BIND (Eseq_encode eseq) (fun e => some (FOLDR let_dec_exp e letdecs)))))
              | _ => none
            else if nt = mkNT nEapp then
              match subs with
              | [t1, t2] =>
                OPTION_BIND (ptree_Expr nEapp t1) (fun a1 =>
                  OPTION_BIND (ptree_Expr nEbase t2) (fun a2 => some (mkAst_App a1 a2)))
              | [t] => ptree_Expr nEbase t
              | _ => none
            else if nt = mkNT nEtuple then
              match subs with
              | [lpart, el2, rpart] =>
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart, rpart] [LparT, RparT]))
                  (OPTION_BIND (ptree_Exprlist nElist2 el2) (fun es => some (Con none es)))
              | _ => none
            else if nt = mkNT nEmult then
              match subs with
              | [t1, opt, t2] =>
                OPTION_BIND (ptree_Expr nEmult t1) (fun a1 =>
                  OPTION_BIND (ptree_Op opt) (fun a_op =>
                    OPTION_BIND (ptree_Expr nEapp t2) (fun a2 => some (mk_binop a_op a1 a2))))
              | [t] => ptree_Expr nEapp t
              | _ => none
            else if nt = mkNT nEadd then
              match subs with
              | [t1, opt, t2] =>
                OPTION_BIND (ptree_Expr nEadd t1) (fun a1 =>
                  OPTION_BIND (ptree_Op opt) (fun a_op =>
                    OPTION_BIND (ptree_Expr nEmult t2) (fun a2 => some (mk_binop a_op a1 a2))))
              | [t] => ptree_Expr nEmult t
              | _ => none
            else if nt = mkNT nElistop then
              match subs with
              | [t1, opt, t2] =>
                OPTION_BIND (ptree_Expr nEadd t1) (fun a1 =>
                  OPTION_BIND (ptree_Op opt) (fun a_op =>
                    OPTION_BIND (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
              | [t] => ptree_Expr nEadd t
              | _ => none
            else if nt = mkNT nErel then
              match subs with
              | [t1, opt, t2] =>
                OPTION_BIND (ptree_Expr nErel t1) (fun a1 =>
                  OPTION_BIND (ptree_Op opt) (fun a_op =>
                    OPTION_BIND (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
              | [t] => ptree_Expr nElistop t
              | _ => none
            else if nt = mkNT nEcomp then
              match subs with
              | [t1, opt, t2] =>
                OPTION_BIND (ptree_Expr nEcomp t1) (fun a1 =>
                  OPTION_BIND (ptree_Op opt) (fun a_op =>
                    OPTION_BIND (ptree_Expr nErel t2) (fun a2 => some (mk_binop a_op a1 a2))))
              | [t] => ptree_Expr nErel t
              | _ => none
            else if nt = mkNT nEbefore then
              match subs with
              | [t1, opt, t2] =>
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck opt (AlphaT (mlit "before"))))
                  (OPTION_BIND (ptree_Expr nEbefore t1) (fun a1 =>
                    OPTION_BIND (ptree_Expr nEcomp t2) (fun a2 =>
                      some (mk_binop (Short (mlit "before")) a1 a2))))
              | [t] => ptree_Expr nEcomp t
              | _ => none
            else if nt = mkNT nEtyped then
              match subs with
              | [e_pt, colon, ty_pt] =>
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon ColonT))
                  (OPTION_BIND (ptree_Expr nEbefore e_pt) (fun e =>
                    OPTION_BIND (ptree_Type nType ty_pt) (fun ty => some (Tannot e ty))))
              | [t] => ptree_Expr nEbefore t
              | _ => none
            else if nt = mkNT nElogicAND then
              match subs with
              | [t1, andt, t2] =>
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndalsoT))
                  (OPTION_BIND (ptree_Expr nElogicAND t1) (fun a1 =>
                    OPTION_BIND (ptree_Expr nEtyped t2) (fun a2 => some (Log Andalso a1 a2))))
              | [t] => ptree_Expr nEtyped t
              | _ => none
            else if nt = mkNT nElogicOR then
              match subs with
              | [t1, ort, t2] =>
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ort OrelseT))
                  (OPTION_BIND (ptree_Expr nElogicOR t1) (fun a1 =>
                    OPTION_BIND (ptree_Expr nElogicAND t2) (fun a2 => some (Log Orelse a1 a2))))
              | [t] => ptree_Expr nElogicAND t
              | _ => none
            else if nt = mkNT nEhandle then
              match subs with
              | [pt] => ptree_Expr nElogicOR pt
              | [e1pt, handlet, ent] =>
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlet HandleT))
                  (OPTION_BIND (ptree_Expr nElogicOR e1pt) (fun e =>
                    OPTION_BIND (ptree_PEs ent) (fun pes => some (Handle e pes))))
              | _ => none
            else
              OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nE))
                (match subs with
                 | [t] => ptree_Expr nEhandle t
                 | [raiset, ept] =>
                   OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck raiset RaiseT))
                     (OPTION_BIND (ptree_Expr nE ept) (fun e => some (Raise e)))
                 | [fnt, pnt, arrowt, ent] =>
                   OPTION_CHOICE
                     (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fnt, arrowt] [FnT, DarrowT]))
                       (OPTION_BIND (ptree_Pattern nPattern pnt) (fun p =>
                         OPTION_BIND (ptree_Expr nE ent) (fun e => some (mkFun p e)))))
                     (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fnt, arrowt] [CaseT, OfT]))
                       (OPTION_BIND (ptree_Expr nE pnt) (fun e =>
                         OPTION_BIND (ptree_PEs ent) (fun pes => some (Mat e pes)))))
                 | [ift, g, thent, te, elset, ee] =>
                   OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [ift, thent, elset] [IfT, ThenT, ElseT]))
                     (OPTION_BIND (ptree_Expr nE g) (fun a1 =>
                       OPTION_BIND (ptree_Expr nE te) (fun a2 =>
                         OPTION_BIND (ptree_Expr nE ee) (fun a3 => some (If a1 a2 a3)))))
                 | _ => none)))
          (fun e => some (bind_loc e (to_locs loc)))) ∧
    (∀ (nm : MMLnonT) (ast : mlptree),
      ptree_Exprlist nm ast =
        match ast with
        | grammar.Lf _ => none
        | grammar.Nd (nt, _) subs =>
          if mkNT nElist1 = nt then
            match subs with
            | [sing] => OPTION_BIND (ptree_Expr nE sing) (fun e => some [e])
            | [e, ct, el1] =>
              OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
                (OPTION_BIND (ptree_Expr nE e) (fun front =>
                  OPTION_BIND (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
            | _ => none
          else
            OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElist2))
              (match subs with
               | [e, ct, el1] =>
                 OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
                   (OPTION_BIND (ptree_Expr nE e) (fun front =>
                     OPTION_BIND (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
               | _ => none)) ∧
    (∀ (ast : mlptree),
      ptree_AndFDecls ast =
        match ast with
        | grammar.Lf _ => none
        | grammar.Nd (nt, _) subs =>
          OPTION_IGNORE_BIND (OPTION_GUARD (mkNT nAndFDecls = nt))
            (match subs with
             | [single] => OPTION_BIND (ptree_FDecl single) (fun fdec => some [fdec])
             | [fdecspt, andt, fdecpt] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndT))
                 (OPTION_BIND (ptree_AndFDecls fdecspt) (fun fdecs =>
                   OPTION_BIND (ptree_FDecl fdecpt) (fun fdec => some (fdecs ++ [fdec]))))
             | _ => none)) ∧
    (∀ (ast : mlptree),
      ptree_FDecl ast =
        match ast with
        | grammar.Lf _ => none
        | grammar.Nd (nt, _) subs =>
          OPTION_IGNORE_BIND (OPTION_GUARD (mkNT nFDecl = nt))
            (match subs with
             | [fname_pt, pats_pt, eqt, body_pt] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eqt EqualsT))
                 (OPTION_BIND (ptree_V fname_pt) (fun fname =>
                   OPTION_BIND (ptree_PbaseList1 pats_pt) (fun ps =>
                     OPTION_BIND (oHD ps) (fun p1 =>
                       OPTION_BIND (ptree_Expr nE body_pt) (fun body0 =>
                         some (fname, dePat p1 (FOLDR mkFun body0 (TL ps))))))))
             | [fname_pt, pats_pt, colont, typept, eqt, body_pt] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [colont, eqt] [ColonT, EqualsT]))
                 (OPTION_BIND (ptree_V fname_pt) (fun fname =>
                   OPTION_BIND (ptree_PbaseList1 pats_pt) (fun ps =>
                     OPTION_BIND (oHD ps) (fun p1 =>
                       OPTION_BIND (ptree_Expr nE body_pt) (fun body0 =>
                         OPTION_BIND (ptree_Type nType typept) (fun ty =>
                           some (fname, dePat p1 (FOLDR mkFun (Tannot body0 ty) (TL ps)))))))))
             | _ => none)) ∧
    (∀ (ptree : mlptree),
      ptree_LetDecs ptree =
        match ptree with
        | grammar.Lf _ => none
        | grammar.Nd (nt, _) args =>
          if nt ≠ mkNT nLetDecs then none
          else
            match args with
            | [] => some []
            | [ld_pt, lds_pt] =>
              if tokcheck ld_pt SemicolonT then ptree_LetDecs lds_pt
              else
                OPTION_BIND (ptree_LetDec ld_pt) (fun ld =>
                  OPTION_BIND (ptree_LetDecs lds_pt) (fun lds => some (ld :: lds)))
            | _ => none) ∧
    (∀ (ptree : mlptree),
      ptree_LetDec ptree =
        match ptree with
        | grammar.Lf _ => none
        | grammar.Nd (nt, lcs) args =>
          if nt ≠ mkNT nLetDec then none
          else
            match args with
            | [funtok, andfdecls_pt] =>
              OPTION_CHOICE
                (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok FunT))
                  (OPTION_BIND (ptree_AndFDecls andfdecls_pt) (fun fds => some (LetFun fds))))
                (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok OpenT))
                  (OPTION_BIND (ptree_ModPath andfdecls_pt) (fun path => some (LetOpen (to_locs lcs) path))))
            | [valtok, p_pt, eqtok, e_pt] =>
              OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [valtok, eqtok] [ValT, EqualsT]))
                (OPTION_BIND (ptree_Pattern nPattern p_pt) (fun p =>
                  OPTION_BIND (ptree_Expr nE e_pt) (fun e => some (LetVal p e))))
            | _ => none) ∧
    (∀ (x : grammar.symbol token MMLnonT × location.locs), ptree_PEs (grammar.Lf x) = none) ∧
    (∀ (nt : NT) (x : location.locs) (args : List mlptree),
      ptree_PEs (grammar.Nd (nt, x) args) =
        if nt ≠ mkNT nPEs then none
        else
          match args with
          | [pattern_pt, arrow_pt, pe_pt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck arrow_pt DarrowT))
              (OPTION_BIND (ptree_Pattern nPattern pattern_pt) (fun pat =>
                OPTION_BIND (ptree_PE pe_pt) (fun (e, pes) => some ((pat, e) :: pes))))
          | _ => none) ∧
    (∀ (x : grammar.symbol token MMLnonT × location.locs), ptree_PE (grammar.Lf x) = none) ∧
    (∀ (nt : NT) (x : location.locs) (args : List mlptree),
      ptree_PE (grammar.Nd (nt, x) args) =
        if nt ≠ mkNT nPE then none
        else
          match args with
          | [eorraise_pt, pesfx_pt] =>
            OPTION_CHOICE
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eorraise_pt RaiseT))
                (OPTION_BIND (ptree_PE pesfx_pt) (fun (e, pes) => some (Raise e, pes))))
              (OPTION_BIND (ptree_Expr nElogicOR eorraise_pt) (fun e =>
                OPTION_BIND (ptree_PEsfx pesfx_pt) (fun (handlep, pes) =>
                  some (if handlep then (Handle e pes, []) else (e, pes)))))
          | [fncase_tok, epat_pt, arrowof_tok, last_pt] =>
            OPTION_CHOICE
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fncase_tok, arrowof_tok] [FnT, DarrowT]))
                (OPTION_BIND (ptree_Pattern nPattern epat_pt) (fun pat =>
                  OPTION_BIND (ptree_Expr nE last_pt) (fun e => some (mkFun pat e, [])))))
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fncase_tok, arrowof_tok] [CaseT, OfT]))
                (OPTION_BIND (ptree_Expr nE epat_pt) (fun e =>
                  OPTION_BIND (ptree_PEs last_pt) (fun pes => some (Mat e pes, [])))))
          | [iftok, ge_pt, thentok, then_pt, elsetok, else_pt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [iftok, thentok, elsetok] [IfT, ThenT, ElseT]))
              (OPTION_BIND (ptree_Expr nE ge_pt) (fun ge =>
                OPTION_BIND (ptree_Expr nE then_pt) (fun te =>
                  OPTION_BIND (ptree_PE else_pt) (fun (ee, rest) => some (If ge te ee, rest)))))
          | _ => none) ∧
    (∀ (x : grammar.symbol token MMLnonT × location.locs), ptree_PEsfx (grammar.Lf x) = none) ∧
    (∀ (nt : NT) (x : location.locs) (args : List mlptree),
      ptree_PEsfx (grammar.Nd (nt, x) args) =
        if nt ≠ mkNT nPEsfx then none
        else
          match args with
          | [] => some (False, [])
          | [handlebar_tok, pes_pt] =>
            OPTION_CHOICE
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok HandleT))
                (OPTION_BIND (ptree_PEs pes_pt) (fun pes => some (True, pes))))
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok BarT))
                (OPTION_BIND (ptree_PEs pes_pt) (fun pes => some (False, pes))))
          | _ => none) ∧
    (∀ (x : grammar.symbol token MMLnonT × location.locs), ptree_Eseq (grammar.Lf x) = none) ∧
    (∀ (nt : NT) (x : location.locs) (args : List mlptree),
      ptree_Eseq (grammar.Nd (nt, x) args) =
        if nt ≠ mkNT nEseq then none
        else
          match args with
          | [single] => OPTION_BIND (ptree_Expr nE single) (fun e => some [e])
          | [e_pt, semi, seq_pt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck semi SemicolonT))
              (OPTION_BIND (ptree_Expr nE e_pt) (fun e =>
                OPTION_BIND (ptree_Eseq seq_pt) (fun seq => some (e :: seq))))
          | _ => none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ent x; rw [ptree_Expr.eq_def]
  · intro ent nt loc subs
    rw [ptree_Expr.eq_def ent]
    simp only
    rw [Aux.ite_none (mkNT ent = nt), eq_comm (a := mkNT ent) (b := nt)]
    congr 1; congr 1
    rcases subs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [Aux.ite_none]
  · intro nm ast
    cases ast with
    | Lf x => rw [ptree_Exprlist.eq_def]
    | Nd p subs =>
      obtain ⟨nt, v⟩ := p
      rw [ptree_Exprlist.eq_def nm]
      simp only
      rw [Aux.ite_eq_comm nt (mkNT nElist1)]
      rcases subs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp only [Aux.ite_none]
  · intro ast
    cases ast with
    | Lf x => rw [ptree_AndFDecls.eq_def]
    | Nd p subs =>
      obtain ⟨nt, v⟩ := p
      rw [ptree_AndFDecls.eq_def]
      simp only
      rw [Aux.ite_none (nt = mkNT nAndFDecls), eq_comm (a := nt)]
  · intro ast
    cases ast with
    | Lf x => rw [ptree_FDecl.eq_def]
    | Nd p subs =>
      obtain ⟨nt, v⟩ := p
      rw [ptree_FDecl.eq_def]
      simp only
      rw [Aux.ite_none (nt = mkNT nFDecl), eq_comm (a := nt)]
  · intro ast
    cases ast with
    | Lf x => rw [ptree_LetDecs.eq_def]
    | Nd p subs =>
      obtain ⟨nt, v⟩ := p
      rw [ptree_LetDecs.eq_def]
  · intro ast
    cases ast with
    | Lf x => rw [ptree_LetDec.eq_def]
    | Nd p subs =>
      obtain ⟨nt, v⟩ := p
      rw [ptree_LetDec.eq_def]
  · intro x; rw [ptree_PEs.eq_def]
  · intro nt x args
    rw [ptree_PEs.eq_def]
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl
  · intro x; rw [ptree_PE.eq_def]
  · intro nt x args
    rw [ptree_PE.eq_def]
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;> rfl
  · intro x; rw [ptree_PEsfx.eq_def]
  · intro nt x args
    rw [ptree_PEsfx.eq_def]
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> rfl
  · intro x; rw [ptree_Eseq.eq_def]
  · intro nt x args
    rw [ptree_Eseq.eq_def]
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl

/- HOL4: Theorem ptree_Expr_pevaled[compute] (derived in the source by partially evaluating
  ptree_Expr_def' on `Nd (nt,l) args` for nEbase, nEtuple, nElist2, nElist1, nEapp, nEmult,
  nEadd, nElistop, nErel, nEcomp, nEbefore, nEtyped, nElogicAND, nElogicOR, nEhandle and nE;
  the derivation is not quoted here). The stored statement is the 32-conjunct theorem cmlPtreeConversion.ptree_Expr_pevaled in
  hol4/export/cmlPtreeConversion.txt; the Lean statement follows it conjunct by conjunct.
  HOL4 uses the name l for two different free variables: l : (token,MMLnonT) symbol # locs in
  `Lf l` and l : locs in `Nd (nt,l) args` (HOL4 variables are name plus type). In Lean they are
  `lf` and `l`. -/
theorem ptree_Expr_pevaled (lf : grammar.symbol token MMLnonT × location.locs) (nt : NT)
    (l : location.locs) (args : List mlptree) :
    (ptree_Expr nEbase (grammar.Lf lf) = none ∧
      ptree_Expr nEbase (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEbase))
            (match args with
             | [] => none
             | [lpart] =>
               OPTION_CHOICE
                 (OPTION_CHOICE
                   (OPTION_CHOICE (ptree_Eliteral lpart) (OPTION_BIND (ptree_FQV lpart) (fun s => some (Var s))))
                   (OPTION_BIND (ptree_ConstructorName lpart) (fun cname => some (Con (some cname) []))))
                 (ptree_Expr nEtuple lpart)
             | [lpart, pt] =>
               if tokcheckl [lpart, pt] [LparT, RparT] then some (Con none [])
               else if tokcheckl [lpart, pt] [LbrackT, RbrackT] then some (Con (some (Short (mlit "[]"))) [])
               else OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck lpart OpT)) (ptree_OpID pt)
             | [lpart, pt, rpart] =>
               if tokcheck lpart LparT then
                 OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck rpart RparT))
                   (OPTION_BIND (ptree_Eseq pt) (fun eseq => Eseq_encode eseq))
               else
                 OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart, rpart] [LbrackT, RbrackT]))
                   (OPTION_BIND (ptree_Exprlist nElist1 pt) (fun elist =>
                     some (FOLDR (fun e acc => Con (some (Short (mlit "::"))) [e, acc])
                       (Con (some (Short (mlit "[]"))) []) elist)))
             | [lpart, pt, rpart, ept] => none
             | [lpart, pt, rpart, ept, endt] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart, rpart, endt] [LetT, InT, EndT]))
                 (OPTION_BIND (ptree_LetDecs pt) (fun letdecs =>
                   OPTION_BIND (ptree_Eseq ept) (fun eseq =>
                     OPTION_BIND (Eseq_encode eseq) (fun e => some (FOLDR let_dec_exp e letdecs)))))
             | lpart :: pt :: rpart :: ept :: endt :: v22 :: v23 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nEtuple (grammar.Lf lf) = none ∧
      ptree_Expr nEtuple (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEtuple))
            (match args with
             | [] => none
             | [lpart] => none
             | [lpart, el2] => none
             | [lpart, el2, rpart] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart, rpart] [LparT, RparT]))
                 (OPTION_BIND (ptree_Exprlist nElist2 el2) (fun es => some (Con none es)))
             | lpart :: el2 :: rpart :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nElist2 (grammar.Lf lf) = none ∧
      ptree_Expr nElist2 (grammar.Nd (nt, l) args) =
        OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElist2)) none)
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nElist1 (grammar.Lf lf) = none ∧
      ptree_Expr nElist1 (grammar.Nd (nt, l) args) =
        OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElist1)) none)
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nEapp (grammar.Lf lf) = none ∧
      ptree_Expr nEapp (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEapp))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nEbase t1
             | [t1, t2] =>
               OPTION_BIND (ptree_Expr nEapp t1) (fun a1 =>
                 OPTION_BIND (ptree_Expr nEbase t2) (fun a2 => some (mkAst_App a1 a2)))
             | t1 :: t2 :: v10 :: v11 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nEmult (grammar.Lf lf) = none ∧
      ptree_Expr nEmult (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEmult))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nEapp t1
             | [t1, opt] => none
             | [t1, opt, t2] =>
               OPTION_BIND (ptree_Expr nEmult t1) (fun a1 =>
                 OPTION_BIND (ptree_Op opt) (fun a_op =>
                   OPTION_BIND (ptree_Expr nEapp t2) (fun a2 => some (mk_binop a_op a1 a2))))
             | t1 :: opt :: t2 :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nEadd (grammar.Lf lf) = none ∧
      ptree_Expr nEadd (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEadd))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nEmult t1
             | [t1, opt] => none
             | [t1, opt, t2] =>
               OPTION_BIND (ptree_Expr nEadd t1) (fun a1 =>
                 OPTION_BIND (ptree_Op opt) (fun a_op =>
                   OPTION_BIND (ptree_Expr nEmult t2) (fun a2 => some (mk_binop a_op a1 a2))))
             | t1 :: opt :: t2 :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nElistop (grammar.Lf lf) = none ∧
      ptree_Expr nElistop (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElistop))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nEadd t1
             | [t1, opt] => none
             | [t1, opt, t2] =>
               OPTION_BIND (ptree_Expr nEadd t1) (fun a1 =>
                 OPTION_BIND (ptree_Op opt) (fun a_op =>
                   OPTION_BIND (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
             | t1 :: opt :: t2 :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nErel (grammar.Lf lf) = none ∧
      ptree_Expr nErel (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nErel))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nElistop t1
             | [t1, opt] => none
             | [t1, opt, t2] =>
               OPTION_BIND (ptree_Expr nErel t1) (fun a1 =>
                 OPTION_BIND (ptree_Op opt) (fun a_op =>
                   OPTION_BIND (ptree_Expr nElistop t2) (fun a2 => some (mk_binop a_op a1 a2))))
             | t1 :: opt :: t2 :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nEcomp (grammar.Lf lf) = none ∧
      ptree_Expr nEcomp (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEcomp))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nErel t1
             | [t1, opt] => none
             | [t1, opt, t2] =>
               OPTION_BIND (ptree_Expr nEcomp t1) (fun a1 =>
                 OPTION_BIND (ptree_Op opt) (fun a_op =>
                   OPTION_BIND (ptree_Expr nErel t2) (fun a2 => some (mk_binop a_op a1 a2))))
             | t1 :: opt :: t2 :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nEbefore (grammar.Lf lf) = none ∧
      ptree_Expr nEbefore (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEbefore))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nEcomp t1
             | [t1, opt] => none
             | [t1, opt, t2] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck opt (AlphaT (mlit "before"))))
                 (OPTION_BIND (ptree_Expr nEbefore t1) (fun a1 =>
                   OPTION_BIND (ptree_Expr nEcomp t2) (fun a2 =>
                     some (mk_binop (Short (mlit "before")) a1 a2))))
             | t1 :: opt :: t2 :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nEtyped (grammar.Lf lf) = none ∧
      ptree_Expr nEtyped (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEtyped))
            (match args with
             | [] => none
             | [e_pt] => ptree_Expr nEbefore e_pt
             | [e_pt, colon] => none
             | [e_pt, colon, ty_pt] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck colon ColonT))
                 (OPTION_BIND (ptree_Expr nEbefore e_pt) (fun e =>
                   OPTION_BIND (ptree_Type nType ty_pt) (fun ty => some (Tannot e ty))))
             | e_pt :: colon :: ty_pt :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nElogicAND (grammar.Lf lf) = none ∧
      ptree_Expr nElogicAND (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElogicAND))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nEtyped t1
             | [t1, andt] => none
             | [t1, andt, t2] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndalsoT))
                 (OPTION_BIND (ptree_Expr nElogicAND t1) (fun a1 =>
                   OPTION_BIND (ptree_Expr nEtyped t2) (fun a2 => some (Log Andalso a1 a2))))
             | t1 :: andt :: t2 :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nElogicOR (grammar.Lf lf) = none ∧
      ptree_Expr nElogicOR (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nElogicOR))
            (match args with
             | [] => none
             | [t1] => ptree_Expr nElogicAND t1
             | [t1, ort] => none
             | [t1, ort, t2] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ort OrelseT))
                 (OPTION_BIND (ptree_Expr nElogicOR t1) (fun a1 =>
                   OPTION_BIND (ptree_Expr nElogicAND t2) (fun a2 => some (Log Orelse a1 a2))))
             | t1 :: ort :: t2 :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    (ptree_Expr nEhandle (grammar.Lf lf) = none ∧
      ptree_Expr nEhandle (grammar.Nd (nt, l) args) =
        OPTION_BIND
          (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nEhandle))
            (match args with
             | [] => none
             | [pt] => ptree_Expr nElogicOR pt
             | [pt, handlet] => none
             | [pt, handlet, ent'] =>
               OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlet HandleT))
                 (OPTION_BIND (ptree_Expr nElogicOR pt) (fun e =>
                   OPTION_BIND (ptree_PEs ent') (fun pes => some (Handle e pes))))
             | pt :: handlet :: ent' :: v14 :: v15 => none))
          (fun e => some (bind_loc e (to_locs l)))) ∧
    ptree_Expr nE (grammar.Lf lf) = none ∧
    ptree_Expr nE (grammar.Nd (nt, l) args) =
      OPTION_BIND
        (OPTION_IGNORE_BIND (OPTION_GUARD (nt = mkNT nE))
          (match args with
           | [] => none
           | [t] => ptree_Expr nEhandle t
           | [t, ept] =>
             OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck t RaiseT))
               (OPTION_BIND (ptree_Expr nE ept) (fun e => some (Raise e)))
           | [t, ept, arrowt] => none
           | [t, ept, arrowt, ent'] =>
             OPTION_CHOICE
               (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t, arrowt] [FnT, DarrowT]))
                 (OPTION_BIND (ptree_Pattern nPattern ept) (fun p =>
                   OPTION_BIND (ptree_Expr nE ent') (fun e => some (mkFun p e)))))
               (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t, arrowt] [CaseT, OfT]))
                 (OPTION_BIND (ptree_Expr nE ept) (fun e =>
                   OPTION_BIND (ptree_PEs ent') (fun pes => some (Mat e pes)))))
           | [t, ept, arrowt, ent', elset] => none
           | [t, ept, arrowt, ent', elset, ee] =>
             OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t, arrowt, elset] [IfT, ThenT, ElseT]))
               (OPTION_BIND (ptree_Expr nE ept) (fun a1 =>
                 OPTION_BIND (ptree_Expr nE ent') (fun a2 =>
                   OPTION_BIND (ptree_Expr nE ee) (fun a3 => some (If a1 a2 a3)))))
           | t :: ept :: arrowt :: ent' :: elset :: ee :: v26 :: v27 => none))
        (fun e => some (bind_loc e (to_locs l))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | exact ptree_Expr_def'.1 _ _
    | (rw [ptree_Expr_def'.2.1]
       congr 1
       apply Aux.guard_congr
       intro h
       subst h
       simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, Aux.guard_true, Aux.guard_false]
       all_goals (rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;> rfl))

/- HOL4: Theorem ptree_Expr_others[compute] (derived in the source from the conjuncts of
  ptree_Expr_def after the first two; the derivation is not quoted here). The stored statement is cmlPtreeConversion.ptree_Expr_others in hol4/export (the clauses of
  ptree_Exprlist, ptree_AndFDecls, ptree_FDecl, ptree_LetDecs, ptree_LetDec, ptree_PEs, ptree_PE,
  ptree_PEsfx and ptree_Eseq, as HOL4 prints them); the Lean statement follows it conjunct by
  conjunct. HOL4 prints the tests nt = mkNT nElist1 etc. as patterns `Nd (mkNT nElist1,v5) ...`;
  in Lean they are the constructor patterns `Nd (Sum.inl nElist1, v5) ...` (mkNT = INL). -/
theorem ptree_Expr_others :
    (∀ (nm : MMLnonT) (ast : mlptree),
      ptree_Exprlist nm ast =
        match ast with
        | grammar.Lf v => none
        | grammar.Nd (Sum.inl nElist1, v5) [] => none
        | grammar.Nd (Sum.inl nElist1, v5) [sing] => OPTION_BIND (ptree_Expr nE sing) (fun e => some [e])
        | grammar.Nd (Sum.inl nElist1, v5) [sing, ct] => none
        | grammar.Nd (Sum.inl nElist1, v5) [sing, ct, el1] =>
          OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
            (OPTION_BIND (ptree_Expr nE sing) (fun front =>
              OPTION_BIND (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
        | grammar.Nd (Sum.inl nElist1, v5) (sing :: ct :: el1 :: v14 :: v15) => none
        | grammar.Nd (Sum.inl nElist2, v5) [] => none
        | grammar.Nd (Sum.inl nElist2, v5) [e] => none
        | grammar.Nd (Sum.inl nElist2, v5) [e, ct] => none
        | grammar.Nd (Sum.inl nElist2, v5) [e, ct, el1] =>
          OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck ct CommaT))
            (OPTION_BIND (ptree_Expr nE e) (fun front =>
              OPTION_BIND (ptree_Exprlist nElist1 el1) (fun back => some (front :: back))))
        | grammar.Nd (Sum.inl nElist2, v5) (e :: ct :: el1 :: v14 :: v15) => none
        | grammar.Nd (nt, v5) subs => none) ∧
    (∀ (ast : mlptree),
      ptree_AndFDecls ast =
        match ast with
        | grammar.Lf v => none
        | grammar.Nd (Sum.inl nAndFDecls, v5) [] => none
        | grammar.Nd (Sum.inl nAndFDecls, v5) [single] =>
          OPTION_BIND (ptree_FDecl single) (fun fdec => some [fdec])
        | grammar.Nd (Sum.inl nAndFDecls, v5) [single, andt] => none
        | grammar.Nd (Sum.inl nAndFDecls, v5) [single, andt, fdecpt] =>
          OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck andt AndT))
            (OPTION_BIND (ptree_AndFDecls single) (fun fdecs =>
              OPTION_BIND (ptree_FDecl fdecpt) (fun fdec => some (fdecs ++ [fdec]))))
        | grammar.Nd (Sum.inl nAndFDecls, v5) (single :: andt :: fdecpt :: v14 :: v15) => none
        | grammar.Nd (nt, v5) subs => none) ∧
    (∀ (ast : mlptree),
      ptree_FDecl ast =
        match ast with
        | grammar.Lf v => none
        | grammar.Nd (Sum.inl nFDecl, v5) [] => none
        | grammar.Nd (Sum.inl nFDecl, v5) [fname_pt] => none
        | grammar.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt] => none
        | grammar.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt] => none
        | grammar.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt] =>
          OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eqt EqualsT))
            (OPTION_BIND (ptree_V fname_pt) (fun fname =>
              OPTION_BIND (ptree_PbaseList1 pats_pt) (fun ps =>
                OPTION_BIND (oHD ps) (fun p1 =>
                  OPTION_BIND (ptree_Expr nE body_pt) (fun body0 =>
                    some (fname, dePat p1 (FOLDR mkFun body0 (TL ps))))))))
        | grammar.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt, eqt'] => none
        | grammar.Nd (Sum.inl nFDecl, v5) [fname_pt, pats_pt, eqt, body_pt, eqt', body_pt'] =>
          OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eqt, eqt'] [ColonT, EqualsT]))
            (OPTION_BIND (ptree_V fname_pt) (fun fname =>
              OPTION_BIND (ptree_PbaseList1 pats_pt) (fun ps =>
                OPTION_BIND (oHD ps) (fun p1 =>
                  OPTION_BIND (ptree_Expr nE body_pt') (fun body0 =>
                    OPTION_BIND (ptree_Type nType body_pt) (fun ty =>
                      some (fname, dePat p1 (FOLDR mkFun (Tannot body0 ty) (TL ps)))))))))
        | grammar.Nd (Sum.inl nFDecl, v5)
            (fname_pt :: pats_pt :: eqt :: body_pt :: eqt' :: body_pt' :: v26 :: v27) => none
        | grammar.Nd (nt, v5) subs => none) ∧
    (∀ (ptree : mlptree),
      ptree_LetDecs ptree =
        match ptree with
        | grammar.Lf v => none
        | grammar.Nd (nt, v5) args =>
          if nt ≠ mkNT nLetDecs then none
          else
            match args with
            | [] => some []
            | [ld_pt] => none
            | [ld_pt, lds_pt] =>
              if tokcheck ld_pt SemicolonT then ptree_LetDecs lds_pt
              else
                OPTION_BIND (ptree_LetDec ld_pt) (fun ld =>
                  OPTION_BIND (ptree_LetDecs lds_pt) (fun lds => some (ld :: lds)))
            | ld_pt :: lds_pt :: v10 :: v11 => none) ∧
    (∀ (ptree : mlptree),
      ptree_LetDec ptree =
        match ptree with
        | grammar.Lf v => none
        | grammar.Nd (nt, lcs) args =>
          if nt ≠ mkNT nLetDec then none
          else
            match args with
            | [] => none
            | [funtok] => none
            | [funtok, andfdecls_pt] =>
              OPTION_CHOICE
                (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok FunT))
                  (OPTION_BIND (ptree_AndFDecls andfdecls_pt) (fun fds => some (LetFun fds))))
                (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok OpenT))
                  (OPTION_BIND (ptree_ModPath andfdecls_pt) (fun path => some (LetOpen (to_locs lcs) path))))
            | [funtok, andfdecls_pt, eqtok] => none
            | [funtok, andfdecls_pt, eqtok, e_pt] =>
              OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [funtok, eqtok] [ValT, EqualsT]))
                (OPTION_BIND (ptree_Pattern nPattern andfdecls_pt) (fun p =>
                  OPTION_BIND (ptree_Expr nE e_pt) (fun e => some (LetVal p e))))
            | funtok :: andfdecls_pt :: eqtok :: e_pt :: v18 :: v19 => none) ∧
    (∀ (v1 : grammar.symbol token MMLnonT × location.locs), ptree_PEs (grammar.Lf v1) = none) ∧
    (∀ (v2 : location.locs) (nt : NT) (args : List mlptree),
      ptree_PEs (grammar.Nd (nt, v2) args) =
        if nt ≠ mkNT nPEs then none
        else
          match args with
          | [] => none
          | [pattern_pt] => none
          | [pattern_pt, arrow_pt] => none
          | [pattern_pt, arrow_pt, pe_pt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck arrow_pt DarrowT))
              (OPTION_BIND (ptree_Pattern nPattern pattern_pt) (fun pat =>
                OPTION_BIND (ptree_PE pe_pt) (fun (e, pes) => some ((pat, e) :: pes))))
          | pattern_pt :: arrow_pt :: pe_pt :: v14 :: v15 => none) ∧
    (∀ (v3 : grammar.symbol token MMLnonT × location.locs), ptree_PE (grammar.Lf v3) = none) ∧
    (∀ (v4 : location.locs) (nt : NT) (args : List mlptree),
      ptree_PE (grammar.Nd (nt, v4) args) =
        if nt ≠ mkNT nPE then none
        else
          match args with
          | [] => none
          | [eorraise_pt] => none
          | [eorraise_pt, pesfx_pt] =>
            OPTION_CHOICE
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eorraise_pt RaiseT))
                (OPTION_BIND (ptree_PE pesfx_pt) (fun (e, pes) => some (Raise e, pes))))
              (OPTION_BIND (ptree_Expr nElogicOR eorraise_pt) (fun e =>
                OPTION_BIND (ptree_PEsfx pesfx_pt) (fun (handlep, pes) =>
                  some (if handlep then (Handle e pes, []) else (e, pes)))))
          | [eorraise_pt, pesfx_pt, arrowof_tok] => none
          | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt] =>
            OPTION_CHOICE
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok] [FnT, DarrowT]))
                (OPTION_BIND (ptree_Pattern nPattern pesfx_pt) (fun pat =>
                  OPTION_BIND (ptree_Expr nE last_pt) (fun e => some (mkFun pat e, [])))))
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok] [CaseT, OfT]))
                (OPTION_BIND (ptree_Expr nE pesfx_pt) (fun e =>
                  OPTION_BIND (ptree_PEs last_pt) (fun pes => some (Mat e pes, [])))))
          | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt, elsetok] => none
          | [eorraise_pt, pesfx_pt, arrowof_tok, last_pt, elsetok, else_pt] =>
            OPTION_IGNORE_BIND
              (OPTION_GUARD (tokcheckl [eorraise_pt, arrowof_tok, elsetok] [IfT, ThenT, ElseT]))
              (OPTION_BIND (ptree_Expr nE pesfx_pt) (fun ge =>
                OPTION_BIND (ptree_Expr nE last_pt) (fun te =>
                  OPTION_BIND (ptree_PE else_pt) (fun (ee, rest) => some (If ge te ee, rest)))))
          | eorraise_pt :: pesfx_pt :: arrowof_tok :: last_pt :: elsetok :: else_pt :: v26 :: v27 => none) ∧
    (∀ (v5 : grammar.symbol token MMLnonT × location.locs), ptree_PEsfx (grammar.Lf v5) = none) ∧
    (∀ (v6 : location.locs) (nt : NT) (args : List mlptree),
      ptree_PEsfx (grammar.Nd (nt, v6) args) =
        if nt ≠ mkNT nPEsfx then none
        else
          match args with
          | [] => some (False, [])
          | [handlebar_tok] => none
          | [handlebar_tok, pes_pt] =>
            OPTION_CHOICE
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok HandleT))
                (OPTION_BIND (ptree_PEs pes_pt) (fun pes => some (True, pes))))
              (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck handlebar_tok BarT))
                (OPTION_BIND (ptree_PEs pes_pt) (fun pes => some (False, pes))))
          | handlebar_tok :: pes_pt :: v10 :: v11 => none) ∧
    (∀ (v7 : grammar.symbol token MMLnonT × location.locs), ptree_Eseq (grammar.Lf v7) = none) ∧
    ∀ (v8 : location.locs) (nt : NT) (args : List mlptree),
      ptree_Eseq (grammar.Nd (nt, v8) args) =
        if nt ≠ mkNT nEseq then none
        else
          match args with
          | [] => none
          | [single] => OPTION_BIND (ptree_Expr nE single) (fun e => some [e])
          | [single, semi] => none
          | [single, semi, seq_pt] =>
            OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck semi SemicolonT))
              (OPTION_BIND (ptree_Expr nE single) (fun e =>
                OPTION_BIND (ptree_Eseq seq_pt) (fun seq => some (e :: seq))))
          | single :: semi :: seq_pt :: v14 :: v15 => none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nm ast
    rw [ptree_Exprlist.eq_def]
    cases ast with
    | Lf v => rfl
    | Nd p subs =>
      obtain ⟨nt, v5⟩ := p
      simp only
      cases nt with
      | inr k => simp only [reduceCtorEq, ↓reduceIte]
      | inl n =>
        cases n
        all_goals simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
        all_goals (rcases subs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl)
  · intro ast
    rw [ptree_AndFDecls.eq_def]
    cases ast with
    | Lf v => rfl
    | Nd p subs =>
      obtain ⟨nt, v5⟩ := p
      simp only
      cases nt with
      | inr k => simp only [reduceCtorEq, ↓reduceIte]
      | inl n =>
        cases n
        all_goals simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
        all_goals (rcases subs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl)
  · intro ast
    rw [ptree_FDecl.eq_def]
    cases ast with
    | Lf v => rfl
    | Nd p subs =>
      obtain ⟨nt, v5⟩ := p
      simp only
      cases nt with
      | inr k => simp only [reduceCtorEq, ↓reduceIte]
      | inl n =>
        cases n
        all_goals simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
        all_goals (rcases subs with
          _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;> rfl)
  · intro ast
    rw [ptree_LetDecs.eq_def]
    cases ast with
    | Lf v => rfl
    | Nd p subs =>
      obtain ⟨nt, v5⟩ := p
      simp only
      rcases subs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> rfl
  · intro ast
    rw [ptree_LetDec.eq_def]
    cases ast with
    | Lf v => rfl
    | Nd p subs =>
      obtain ⟨nt, v5⟩ := p
      simp only
      rcases subs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> rfl
  · intro x; rw [ptree_PEs.eq_def]
  · intro x nt args
    rw [ptree_PEs.eq_def]
    simp only
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl
  · intro x; rw [ptree_PE.eq_def]
  · intro x nt args
    rw [ptree_PE.eq_def]
    simp only
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;> rfl
  · intro x; rw [ptree_PEsfx.eq_def]
  · intro x nt args
    rw [ptree_PEsfx.eq_def]
    simp only
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> rfl
  · intro x; rw [ptree_Eseq.eq_def]
  · intro x nt args
    rw [ptree_Eseq.eq_def]
    simp only
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl

/- HOL4: Theorem ptree_ModPath_StructName:
  ptree_StructName pt = SOME mn ⇒
  ptree_ModPath (Nd (mkNT nModPath,loc) [pt]) = SOME [mn] -/
theorem ptree_ModPath_StructName {γ : Type} (pt : grammar.parsetree token MMLnonT γ) (mn : mlstring)
    (loc : γ) :
    ptree_StructName pt = some mn → ptree_ModPath (grammar.Nd (mkNT nModPath, loc) [pt]) = some [mn] := by
  intro h
  simp [ptree_ModPath, h, OPTION_MAP, OPTION_CHOICE]

/- HOL4: Theorem ptree_ModPath_LongidT[simp]:
  ptree_ModPath (Nd (mkNT nModPath,loc) [Lf (TOK (LongidT p n),locs)]) =
    SOME (path_to_mods p ++ [n]) -/
theorem ptree_ModPath_LongidT {γ : Type} (loc : γ) (p : path) (n : mlstring) (locs : γ) :
    ptree_ModPath (grammar.Nd (mkNT nModPath, loc) [grammar.Lf (grammar.TOK (LongidT p n), locs)]) =
      some (path_to_mods p ++ [n]) := by
  simp [ptree_ModPath, ptree_StructName, OPTION_MAP, OPTION_CHOICE, OPTION_BIND, destLf,
    tokenUtils.destTOK, destLongidT]

/- HOL4: Theorem ptree_ModPath_nonempty:
  ptree_ModPath pt = SOME path ⇒ path ≠ [] -/
theorem ptree_ModPath_nonempty {γ : Type} (pt : grammar.parsetree token MMLnonT γ) (path : List mlstring) :
    ptree_ModPath pt = some path → path ≠ [] := by
  intro h
  cases pt with
  | Lf _ => simp [ptree_ModPath] at h
  | Nd nm args =>
    simp only [ptree_ModPath] at h
    by_cases hn : nm.1 ≠ mkNT nModPath
    · rw [if_pos hn] at h; cases h
    · rw [if_neg hn] at h
      rcases args with _ | ⟨pt, _ | ⟨b, rest⟩⟩
      · simp at h
      rotate_left
      · simp at h
      · simp only at h
        cases hs : ptree_StructName pt with
        | some mn =>
          rw [hs] at h; simp only [OPTION_MAP, OPTION_CHOICE] at h; cases h; simp
        | none =>
          rw [hs] at h; simp only [OPTION_MAP, OPTION_CHOICE] at h
          cases h1 : OPTION_BIND (destLf pt) tokenUtils.destTOK with
          | none => rw [h1] at h; cases h
          | some tk =>
            rw [h1] at h; simp only [OPTION_BIND] at h
            cases h2 : destLongidT tk with
            | none => rw [h2] at h; cases h
            | some pr =>
              rw [h2] at h; obtain ⟨a, b⟩ := pr; simp only at h; cases h; simp

/- HOL4: Definition ptree_OptTypEqn_def:
  ptree_OptTypEqn (Lf _) = NONE : ast_t option option ∧
  ptree_OptTypEqn (Nd nt args) =
    if FST nt <> mkNT nOptTypEqn then NONE
    else
      case args of
          [] => SOME NONE
        | [eqtok; typ_pt] =>
          do
            assert (tokcheck eqtok EqualsT);
            typ <- ptree_Type nType typ_pt;
            SOME (SOME typ)
          od
        | _ => NONE -/
def ptree_OptTypEqn {γ : Type} : grammar.parsetree token MMLnonT γ → Option (Option ast_t)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nOptTypEqn then none
    else
      match args with
      | [] => some none
      | [eqtok, typ_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck eqtok EqualsT))
          (OPTION_BIND (ptree_Type nType typ_pt) (fun typ => some (some typ)))
      | _ => none

/- HOL4: Definition ptree_SpecLine_def:
  ptree_SpecLine (Lf _) = NONE ∧
  ptree_SpecLine (Nd nt args) =
    if FST nt <> mkNT nSpecLine then NONE
    else
      case args of
          [td_pt] =>
          do
            td <- ptree_TypeDec td_pt;
            SOME () (* (Stype td) *)
          od
        | [exntok; dcon_pt] =>
          do
            assert (tokcheck exntok ExceptionT);
            (nm,tys) <- ptree_Dconstructor dcon_pt;
            SOME() (* (Sexn nm tys) *)
          od
        | [typetok; tynm_pt; opteqn_pt] =>
          do
            assert(tokcheck typetok TypeT);
            (vs,nm) <- ptree_TypeName tynm_pt;
            opteqn <- ptree_OptTypEqn opteqn_pt;
            SOME() (* (case opteqn of
                     NONE => Stype_opq vs nm
                   | SOME ty => Stabbrev vs nm ty) *)
          od
        | [valtok; vname_pt; coltok; type_pt] =>
          do
            assert(tokcheckl [valtok;coltok] [ValT; ColonT]);
            vname <- ptree_V vname_pt;
            ty <- ptree_Type nType type_pt;
            SOME() (* (SDefinition vname ty)*)
          od
        | _ => NONE -/
def ptree_SpecLine : mlptree → Option Unit
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nSpecLine then none
    else
      match args with
      | [td_pt] => OPTION_BIND (ptree_TypeDec td_pt) (fun td => some ())
      | [exntok, dcon_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck exntok ExceptionT))
          (OPTION_BIND (ptree_Dconstructor dcon_pt) (fun (nm, tys) => some ()))
      | [typetok, tynm_pt, opteqn_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck typetok TypeT))
          (OPTION_BIND (ptree_TypeName tynm_pt) (fun (vs, nm) =>
            OPTION_BIND (ptree_OptTypEqn opteqn_pt) (fun opteqn => some ())))
      | [valtok, vname_pt, coltok, type_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [valtok, coltok] [ValT, ColonT]))
          (OPTION_BIND (ptree_V vname_pt) (fun vname =>
            OPTION_BIND (ptree_Type nType type_pt) (fun ty => some ())))
      | _ => none

/- HOL4: Definition ptree_SpeclineList_def:
  ptree_SpeclineList (Lf _) = NONE ∧
  ptree_SpeclineList (Nd nt args) =
    if FST nt <> mkNT nSpecLineList then NONE
    else
      case args of
          [] => SOME () (* [] *)
        | [sl_pt; sll_pt] =>
          if tokcheck sl_pt SemicolonT then ptree_SpeclineList sll_pt
          else
            do
              sl <- ptree_SpecLine sl_pt;
              sll <- ptree_SpeclineList sll_pt;
              SOME () (* (sl::sll) *)
            od
        | _ => NONE -/
def ptree_SpeclineList : mlptree → Option Unit
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nSpecLineList then none
    else
      match args with
      | [] => some ()
      | [sl_pt, sll_pt] =>
        if tokcheck sl_pt SemicolonT then ptree_SpeclineList sll_pt
        else
          OPTION_BIND (ptree_SpecLine sl_pt) (fun sl =>
            OPTION_BIND (ptree_SpeclineList sll_pt) (fun sll => some ()))
      | _ => none

/- HOL4: Definition ptree_SignatureValue_def:
  ptree_SignatureValue (Lf _) = NONE ∧
  ptree_SignatureValue (Nd nt args) =
    if FST nt <> mkNT nSignatureValue then NONE
    else
      case args of
          [sigtok; sll_pt; endtok] =>
          do
            assert(tokcheckl [sigtok; endtok] [SigT; EndT]);
            ptree_SpeclineList sll_pt
          od
        | _ => NONE -/
def ptree_SignatureValue : mlptree → Option Unit
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nSignatureValue then none
    else
      match args with
      | [sigtok, sll_pt, endtok] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [sigtok, endtok] [SigT, EndT]))
          (ptree_SpeclineList sll_pt)
      | _ => none

/- HOL4: Definition ptree_Decl_def:
  (ptree_Decl pt : dec option =
    case pt of
       Lf _ => NONE
     | Nd (nt,locs) args =>
       if nt <> mkNT nDecl then NONE
       else
         case args of
             [dt] =>
             do
               tydec <- ptree_TypeDec dt;
               SOME (Dtype (to_locs locs) tydec)
             od ++ ptree_TypeAbbrevDec dt ++ ptree_Structure dt
           | [funtok; fdecls] =>
             do
               assert(tokcheck funtok FunT);
               fdecs <- ptree_AndFDecls fdecls;
               SOME (Dletrec (to_locs locs) fdecs)
             od ++
             do
               assert (tokcheck funtok ExceptionT);
               (enm, etys) <- ptree_Dconstructor fdecls;
               SOME (Dexn (to_locs locs) enm etys)
             od ++
             do
               assert (tokcheck funtok OpenT);
               path <- ptree_ModPath fdecls;
               SOME (Dopen (to_locs locs) path)
             od
           | [valtok; patpt; eqtok; ept] =>
             do
               assert (tokcheckl [valtok; eqtok] [ValT; EqualsT]);
               pat <- ptree_Pattern nPattern patpt;
               e <- ptree_Expr nE ept;
               SOME (Dlet (to_locs locs) pat e)
             od
           | [localtok; decls1_pt; intok; decls2_pt; endtok] =>
             do
               assert (tokcheckl [localtok; intok; endtok] [LocalT; InT; EndT]);
               decls1 <- ptree_Decls decls1_pt;
               decls2 <- ptree_Decls decls2_pt;
               return (Dlocal decls1 decls2)
             od
           | _ => NONE) /\
  ptree_Decls (Lf _) = NONE ∧
  (ptree_Decls (Nd (nt,_) args) =
    if nt <> mkNT nDecls then NONE
    else
      case args of
          [] => SOME []
        | [d_pt; ds_pt] =>
          if tokcheck d_pt SemicolonT then ptree_Decls ds_pt
          else
            do
              d <- ptree_Decl d_pt;
              ds <- ptree_Decls ds_pt;
              SOME(d::ds)
            od
        | _ => NONE) ∧
  ptree_Structure (Lf _) = NONE ∧
  ptree_Structure (Nd nt args) =
    if FST nt <> mkNT nStructure then NONE
    else
      case args of
          [structuretok; sname_pt; asc_opt; eqtok; structtok; ds_pt; endtok] =>
          do
            assert(tokcheckl [structtok; structuretok; eqtok;   endtok]
                             [StructT;   StructureT;   EqualsT; EndT]);
            sname <- ptree_StructName sname_pt;
            asc <- case asc_opt of
                       Lf _ => NONE
                     | Nd nt args =>
                         if FST nt <> mkNT nOptionalSignatureAscription then
                           NONE
                         else
                           case args of
                               [] => SOME NONE
                             | [sealtok; sig_pt] =>
                               do
                                 assert(tokcheck sealtok SealT);
                                 sigv <- ptree_SignatureValue sig_pt;
                                 SOME (SOME sigv)
                               od
                             | _ => NONE;
            ds <- ptree_Decls ds_pt;
            SOME(Dmod sname (*asc*) ds)
          od
        | _ => NONE -/
mutual
def ptree_Decl : mlptree → Option dec
  | grammar.Lf _ => none
  | grammar.Nd (nt, lcs) args =>
    if nt ≠ mkNT nDecl then none
    else
      match args with
      | [dt] =>
        OPTION_CHOICE
          (OPTION_CHOICE
            (OPTION_BIND (ptree_TypeDec dt) (fun tydec => some (Dtype (to_locs lcs) tydec)))
            (ptree_TypeAbbrevDec dt))
          (ptree_Structure dt)
      | [funtok, fdecls] =>
        OPTION_CHOICE
          (OPTION_CHOICE
            (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok FunT))
              (OPTION_BIND (ptree_AndFDecls fdecls) (fun fdecs => some (Dletrec (to_locs lcs) fdecs))))
            (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok ExceptionT))
              (OPTION_BIND (ptree_Dconstructor fdecls) (fun (enm, etys) =>
                some (Dexn (to_locs lcs) enm etys)))))
          (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck funtok OpenT))
            (OPTION_BIND (ptree_ModPath fdecls) (fun path => some (Dopen (to_locs lcs) path))))
      | [valtok, patpt, eqtok, ept] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [valtok, eqtok] [ValT, EqualsT]))
          (OPTION_BIND (ptree_Pattern nPattern patpt) (fun pat =>
            OPTION_BIND (ptree_Expr nE ept) (fun e => some (Dlet (to_locs lcs) pat e))))
      | [localtok, decls1_pt, intok, decls2_pt, endtok] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [localtok, intok, endtok] [LocalT, InT, EndT]))
          (OPTION_BIND (ptree_Decls decls1_pt) (fun decls1 =>
            OPTION_BIND (ptree_Decls decls2_pt) (fun decls2 => some (Dlocal decls1 decls2))))
      | _ => none

def ptree_Decls : mlptree → Option (List dec)
  | grammar.Lf _ => none
  | grammar.Nd (nt, _) args =>
    if nt ≠ mkNT nDecls then none
    else
      match args with
      | [] => some []
      | [d_pt, ds_pt] =>
        if tokcheck d_pt SemicolonT then ptree_Decls ds_pt
        else
          OPTION_BIND (ptree_Decl d_pt) (fun d =>
            OPTION_BIND (ptree_Decls ds_pt) (fun ds => some (d :: ds)))
      | _ => none

def ptree_Structure : mlptree → Option dec
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nStructure then none
    else
      match args with
      | [structuretok, sname_pt, asc_opt, eqtok, structtok, ds_pt, endtok] =>
        OPTION_IGNORE_BIND
          (OPTION_GUARD (tokcheckl [structtok, structuretok, eqtok, endtok]
                                   [StructT, StructureT, EqualsT, EndT]))
          (OPTION_BIND (ptree_StructName sname_pt) (fun sname =>
            OPTION_BIND
              (match asc_opt with
               | grammar.Lf _ => none
               | grammar.Nd nt args =>
                 if nt.1 ≠ mkNT nOptionalSignatureAscription then none
                 else
                   match args with
                   | [] => some none
                   | [sealtok, sig_pt] =>
                     OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck sealtok SealT))
                       (OPTION_BIND (ptree_SignatureValue sig_pt) (fun sigv => some (some sigv)))
                   | _ => none)
              (fun asc =>
                OPTION_BIND (ptree_Decls ds_pt) (fun ds => some (Dmod sname ds)))))
      | _ => none
end

/- HOL4: Definition ptree_TopLevelDecs_def:
  ptree_TopLevelDecs (Lf _) = fail ∧
  (ptree_TopLevelDecs (Nd nt args) =
     if FST nt <> mkNT nTopLevelDecs then fail
     else
       case args of
           [] => return []
         | [td_pt; tds_pt] =>
           if tokcheck td_pt SemicolonT then ptree_TopLevelDecs tds_pt
           else
             do
               td <- ptree_Decl td_pt;
               tds <- ptree_NonETopLevelDecs tds_pt;
               return(td::tds)
             od
         | [e_pt; semitok; tds_pt] =>
           do
             assert (tokcheck semitok SemicolonT);
             e <- ptree_Expr nE e_pt;
             tds <- ptree_TopLevelDecs tds_pt;
             return (Dlet (to_locs (SND nt)) (Pvar «it») e :: tds)
           od
         | _ => NONE) ∧
  (ptree_NonETopLevelDecs (Lf _) = fail) ∧
  (ptree_NonETopLevelDecs (Nd nt args) =
     if FST nt <> mkNT nNonETopLevelDecs then fail
     else
       case args of
         [] => return []
       | [pt1 ; pt2] =>
         if tokcheck pt1 SemicolonT then ptree_TopLevelDecs pt2
         else
           do
             td <- ptree_Decl pt1 ;
             tds <- ptree_NonETopLevelDecs pt2 ;
             return (td :: tds)
           od
       | _ => fail) -/
mutual
def ptree_TopLevelDecs : mlptree → Option (List dec)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nTopLevelDecs then none
    else
      match args with
      | [] => some []
      | [td_pt, tds_pt] =>
        if tokcheck td_pt SemicolonT then ptree_TopLevelDecs tds_pt
        else
          OPTION_BIND (ptree_Decl td_pt) (fun td =>
            OPTION_BIND (ptree_NonETopLevelDecs tds_pt) (fun tds => some (td :: tds)))
      | [e_pt, semitok, tds_pt] =>
        OPTION_IGNORE_BIND (OPTION_GUARD (tokcheck semitok SemicolonT))
          (OPTION_BIND (ptree_Expr nE e_pt) (fun e =>
            OPTION_BIND (ptree_TopLevelDecs tds_pt) (fun tds =>
              some (Dlet (to_locs nt.2) (Pvar (mlit "it")) e :: tds))))
      | _ => none

def ptree_NonETopLevelDecs : mlptree → Option (List dec)
  | grammar.Lf _ => none
  | grammar.Nd nt args =>
    if nt.1 ≠ mkNT nNonETopLevelDecs then none
    else
      match args with
      | [] => some []
      | [pt1, pt2] =>
        if tokcheck pt1 SemicolonT then ptree_TopLevelDecs pt2
        else
          OPTION_BIND (ptree_Decl pt1) (fun td =>
            OPTION_BIND (ptree_NonETopLevelDecs pt2) (fun tds => some (td :: tds)))
      | _ => none
end

end cmlPtreeConversion

end
